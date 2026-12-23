/-
The ribbons of the pants with a given triple of exponents.
-/
import Canon.Lemmas.CGP.Pants.SigmaDiagram
import Canon.Lemmas.RibbonGraph.EraseRibbons

/-!
# The ribbons of the drawing of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`

The sphere `Ŝ_i` has a point coloured by `σ^i` only for `i ≠ 0`.  So of the six ribbons of the
drawing for non-zero exponents the pants keeps those coloured by `V_0` and those whose exponent
is not zero; the coupon is then coloured on the remaining legs by the canonical isomorphism,
read without the factors `σ^0`.

## Main definitions

* `CGP.Pants.Keeping r k l j h`: a choice of these ribbons, with the colour of the coupon.
* `CGP.Pants.Keeping.full`, `CGP.Pants.Keeping.rightLeg`, `CGP.Pants.Keeping.leftLeg`,
  `CGP.Pants.Keeping.lowerLegs`, `CGP.Pants.Keeping.noLegs`: the choices for the five patterns
  of vanishing exponents.
-/

open scoped Manifold ContDiff
open RibbonGraphB Set CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Pants

/-- The exponents of the six ribbons of the drawing, with `1` for the three ribbons coloured by
`V_0`, which are always kept. -/
def sigmaExponent (k l j : ℤ) (ρ : Fin 6) : ℤ :=
  ![1, 1, 1, k, l, j] ρ

variable (r : ℕ) [NeZero r]

/-- The ribbons of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j` among those of the drawing for non-zero
exponents: those of non-zero exponent, and the colour of the coupon on their legs. -/
structure Keeping (k l j : ℤ) (h : j = k + l) where
  /-- The kept ribbons and legs. -/
  kept : (sigmaDiagram r k l j h).Restriction
  exists_ι_eq_iff (ρ : Fin 6) : (∃ i, kept.ι i = ρ) ↔ sigmaExponent k l j ρ ≠ 0
  /-- The colour of the coupon. -/
  coupon (c : Fin 1) :
    kept.graph.baseColour (fun i => sigmaColour r k l j (kept.ι i)) c false ⟶
      kept.graph.baseColour (fun i => sigmaColour r k l j (kept.ι i)) c true

namespace Keeping

variable {r} {k l j : ℤ} {h : j = k + l}

/-- The diagram of the kept ribbons. -/
def diagram (K : Keeping r k l j h) : Diagram (K.kept.face false) (K.kept.face true) :=
  K.kept.diagram K.coupon

/-- A ribbon of non-zero exponent is kept. -/
theorem exists_ι_eq (K : Keeping r k l j h) {ρ : Fin 6} (hρ : sigmaExponent k l j ρ ≠ 0) :
    ∃ i, K.kept.ι i = ρ :=
  (K.exists_ι_eq_iff ρ).2 hρ

/-- The points of the drawing of the kept ribbons are points of the drawing. -/
theorem support_subset (K : Keeping r k l j h) :
    K.diagram.support ⊆ (sigmaDiagram r k l j h).support :=
  K.kept.support_subset K.coupon

/-- The three ribbons coloured by `V_0` belong to the drawing of the kept ribbons. -/
theorem strand_mem_support (K : Keeping r k l j h) (ρ : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : strand ρ s ∈ K.diagram.support := by
  have h1 : sigmaExponent k l j (Fin.castLE (by norm_num) ρ) ≠ 0 := by
    fin_cases ρ <;> simp [sigmaExponent, Fin.castLE]
  obtain ⟨i, hi⟩ := K.exists_ι_eq h1
  refine Or.inl (mem_iUnion.2 ⟨i, s, hs, ?_⟩)
  show sigmaStrand (K.kept.ι i) s = strand ρ s
  rw [hi]
  fin_cases ρ <;> rfl

/-- A ribbon which ends at a point of a face of the kept ribbons has non-zero exponent. -/
theorem exponent_ne_zero_of_mem_face (K : Keeping r k l j h) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} (ha : a ∈ (K.kept.face top).pts)
    {ρ : Fin 6} {e : Bool} (hρ : sigmaStrand ρ (level e) = (a.1.1, a.1.2, level top)) :
    sigmaExponent k l j ρ ≠ 0 := by
  obtain ⟨-, i, e', he'⟩ := ha
  have hI : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  exact (K.exists_ι_eq_iff ρ).1 ⟨i, (sigmaStrand_injOn (hI e') (hI e) (he'.trans hρ.symm)).1⟩

/-- A point of a face where a ribbon of non-zero exponent ends is a point of the face of the kept
ribbons. -/
theorem mem_face (K : Keeping r k l j h) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    (ha : a ∈ (if top then sigmaTop r j else sigmaBottom r k l).pts) {ρ : Fin 6} {e : Bool}
    (hne : sigmaExponent k l j ρ ≠ 0)
    (hρ : sigmaStrand ρ (level e) = (a.1.1, a.1.2, level top)) : a ∈ (K.kept.face top).pts := by
  obtain ⟨i, hi⟩ := K.exists_ι_eq hne
  refine ⟨ha, i, e, ?_⟩
  show sigmaStrand (K.kept.ι i) (level e) = _
  rw [hi, hρ]

/-- The ends of the six ribbons on the two faces. -/
theorem sigmaStrand_ends :
    sigmaStrand 0 (level false) = (1 / 8, 1 / 2, level false) ∧
      sigmaStrand 1 (level true) = (3 / 8, 1 / 2, level false) ∧
      sigmaStrand 1 (level false) = (5 / 8, 1 / 2, level false) ∧
      sigmaStrand 2 (level false) = (7 / 8, 1 / 2, level false) ∧
      sigmaStrand 3 (level false) = (1 / 4, 1 / 8, level false) ∧
      sigmaStrand 4 (level false) = (3 / 4, 1 / 8, level false) ∧
      sigmaStrand 0 (level true) = (1 / 8, 1 / 2, level true) ∧
      sigmaStrand 2 (level true) = (7 / 8, 1 / 2, level true) ∧
      sigmaStrand 5 (level true) = (1 / 2, 1 / 8, level true) := by
  have e0 : smoothStep (1 / 3) (2 / 3) 0 = 0 := smoothStep_of_le (by norm_num) (by norm_num)
  refine ⟨rfl, capArc_one, capArc_zero, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · show sigmaArcL 0 = _
    rw [sigmaArcL, e0]
    norm_num [level]
  · show sigmaArcR 0 = _
    rw [sigmaArcR, e0]
    norm_num [level]
  · show sigmaArcT 1 = _
    norm_num [sigmaArcT, level]

variable (r)

/-- For non-zero exponents all six ribbons are kept. -/
def full (k l j : ℤ) (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0) (hj : j ≠ 0) :
    Keeping r k l j h where
  kept :=
    { num := 6
      ι := id
      ι_injective := Function.injective_id
      legs := fun _ top => sigmaLegs top
      legs_sublist := fun _ top => by cases top <;> exact List.Sublist.refl _
      mem_legs := id }
  exists_ι_eq_iff ρ := by
    refine iff_of_true ⟨ρ, rfl⟩ ?_
    fin_cases ρ <;> simp [sigmaExponent, hk, hl, hj]
  coupon := sigmaCouponColour r k l j h

/-- For `k = 0 ≠ l` the left leg is absent. -/
def rightLeg (l : ℤ) (hl : l ≠ 0) : Keeping r 0 l l (zero_add l).symm where
  kept :=
    { num := 5
      ι := (![0, 1, 2, 4, 5] : Fin 5 → Fin 6)
      ι_injective := (by decide : Function.Injective (![0, 1, 2, 4, 5] : Fin 5 → Fin 6))
      legs := fun _ top => if top then [((4 : Fin 5), false)] else [((3 : Fin 5), true)]
      legs_sublist := fun _ top => by
        cases top
        · exact List.Sublist.cons _ (List.Sublist.refl _)
        · exact List.Sublist.refl _
      mem_legs := fun {c top b} hb => by
        have key : ∀ (top : Bool) (b : Fin 5 × Bool),
            ((![0, 1, 2, 4, 5] : Fin 5 → Fin 6) b.1, b.2) ∈ sigmaLegs top →
              b ∈ (if top then [((4 : Fin 5), false)] else [((3 : Fin 5), true)]) := by decide
        exact key top b hb }
  exists_ι_eq_iff ρ := by
    refine ((by decide : ∀ ρ : Fin 6,
      (∃ i, (![0, 1, 2, 4, 5] : Fin 5 → Fin 6) i = ρ) ↔ ρ ≠ 3) ρ).trans ?_
    fin_cases ρ <;> simp [sigmaExponent, hl]
  coupon _ := 𝟙 (sigmaModule r l)

/-- For `l = 0 ≠ k` the right leg is absent. -/
def leftLeg (k : ℤ) (hk : k ≠ 0) : Keeping r k 0 k (add_zero k).symm where
  kept :=
    { num := 5
      ι := (![0, 1, 2, 3, 5] : Fin 5 → Fin 6)
      ι_injective := (by decide : Function.Injective (![0, 1, 2, 3, 5] : Fin 5 → Fin 6))
      legs := fun _ top => if top then [((4 : Fin 5), false)] else [((3 : Fin 5), true)]
      legs_sublist := fun _ top => by
        cases top
        · exact List.Sublist.cons_cons _ (List.nil_sublist _)
        · exact List.Sublist.refl _
      mem_legs := fun {c top b} hb => by
        have key : ∀ (top : Bool) (b : Fin 5 × Bool),
            ((![0, 1, 2, 3, 5] : Fin 5 → Fin 6) b.1, b.2) ∈ sigmaLegs top →
              b ∈ (if top then [((4 : Fin 5), false)] else [((3 : Fin 5), true)]) := by decide
        exact key top b hb }
  exists_ι_eq_iff ρ := by
    refine ((by decide : ∀ ρ : Fin 6,
      (∃ i, (![0, 1, 2, 3, 5] : Fin 5 → Fin 6) i = ρ) ↔ ρ ≠ 4) ρ).trans ?_
    fin_cases ρ <;> simp [sigmaExponent, hk]
  coupon _ := 𝟙 (sigmaModule r k)

/-- For `j = 0` and non-zero `k` and `l` the upper leg is absent. -/
def lowerLegs (k l : ℤ) (h : 0 = k + l) (hk : k ≠ 0) (hl : l ≠ 0) : Keeping r k l 0 h where
  kept :=
    { num := 5
      ι := (![0, 1, 2, 3, 4] : Fin 5 → Fin 6)
      ι_injective := (by decide : Function.Injective (![0, 1, 2, 3, 4] : Fin 5 → Fin 6))
      legs := fun _ top => if top then [] else [((3 : Fin 5), true), ((4 : Fin 5), true)]
      legs_sublist := fun _ top => by
        cases top
        · exact List.Sublist.refl _
        · exact List.nil_sublist _
      mem_legs := fun {c top b} hb => by
        have key : ∀ (top : Bool) (b : Fin 5 × Bool),
            ((![0, 1, 2, 3, 4] : Fin 5 → Fin 6) b.1, b.2) ∈ sigmaLegs top →
              b ∈ (if top then [] else [((3 : Fin 5), true), ((4 : Fin 5), true)]) := by decide
        exact key top b hb }
  exists_ι_eq_iff ρ := by
    refine ((by decide : ∀ ρ : Fin 6,
      (∃ i, (![0, 1, 2, 3, 4] : Fin 5 → Fin 6) i = ρ) ↔ ρ ≠ 5) ρ).trans ?_
    fin_cases ρ <;> simp [sigmaExponent, hk, hl]
  coupon _ := (WeightModuleB.sigmaTensorIso k l 0 h).hom ≫ (WeightModuleB.sigmaUnitIso 0 rfl).inv

/-- For `k = l = 0` no leg is left. -/
def noLegs : Keeping r 0 0 0 (zero_add 0).symm where
  kept :=
    { num := 3
      ι := (![0, 1, 2] : Fin 3 → Fin 6)
      ι_injective := (by decide : Function.Injective (![0, 1, 2] : Fin 3 → Fin 6))
      legs := fun _ _ => []
      legs_sublist := fun _ _ => List.nil_sublist _
      mem_legs := fun {c top b} hb => by
        have key : ∀ (top : Bool) (b : Fin 3 × Bool),
            ((![0, 1, 2] : Fin 3 → Fin 6) b.1, b.2) ∈ sigmaLegs top → False := by decide
        exact (key top b hb).elim }
  exists_ι_eq_iff ρ := by
    refine ((by decide : ∀ ρ : Fin 6,
      (∃ i, (![0, 1, 2] : Fin 3 → Fin 6) i = ρ) ↔ (ρ : ℕ) < 3) ρ).trans ?_
    fin_cases ρ <;> simp [sigmaExponent]
  coupon _ := 𝟙 (𝟙_ (WeightModuleB r))

end Keeping

end CGP.Pants
