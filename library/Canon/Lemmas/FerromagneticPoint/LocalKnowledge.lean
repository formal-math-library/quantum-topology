/-
What is told near a region.
-/
import Canon.Lemmas.FerromagneticPoint.ToldRegions
import Canon.Lemmas.FerromagneticPoint.TorusLayers

/-!
# What is known in a region depends on the region only

If the relative signs of the spins are told outside a region, then what is known in the region
depends only on the bonds of the region.  So how well the relative sign of two spins far from each
other is known, when the others are told outside two boxes around them, depends neither on the place
of the spins nor on the size of the torus.

## Main definitions

* `AdditionalLemmas.RandomBond.twoTold`: how well the relative sign of the centres of two boxes is known.

## Main results

* `AdditionalLemmas.RandomBond.toldSign_eq_twoTold`: two spins on a torus.
* `AdditionalLemmas.RandomBond.antitone_twoTold`: less is known if less is told.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Group

variable {A G H₀ : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H₀] [Fintype A]
  [Fintype G] [Fintype H₀] {ω : A → ℝ} {d : G →+ A} {H : AddSubgroup G} {χ : G → ℝ}

/-- What is told about a sign, as a function of the errors. -/
theorem toldSquare_eq_sum (hχ : ∀ x g, χ (x + g) = χ x * χ g) (hχ' : ∀ x, χ x ^ 2 = 1)
    (θ : H₀ →+ G) (hθ : Function.Injective θ) (hH : ∀ x, x ∈ H ↔ ∃ g, θ g = x) :
    toldSquare ω d H χ = ∑ z, ω z * posteriorMean ω (d.comp θ) (fun g => χ (θ g)) z ^ 2 := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ f : G → ℝ, ∑ h : H, f h = ∑ g, f (θ g) := fun f =>
    (Fintype.sum_bijective (fun g => (⟨θ g, (hH _).2 ⟨g, rfl⟩⟩ : H))
      ⟨fun a b h => hθ (congrArg Subtype.val h), fun ⟨x, hx⟩ =>
        ((hH x).1 hx).imp fun g hg => Subtype.ext hg⟩ _ _ fun g => rfl).symm
  have h1 : ∀ t x, toldMean ω d H χ t x ^ 2 =
      posteriorMean ω (d.comp θ) (fun g => χ (θ g)) (t + d x) ^ 2 := fun t x => by
    rw [toldMean, e fun h => ω (t + d (x + h)) * χ (x + h), e fun h => ω (t + d (x + h)),
      posteriorMean]
    simp only [hχ, map_add, mul_left_comm _ (χ x), ← mul_sum, mul_div_assoc, mul_pow, hχ', one_mul,
      add_assoc, AddMonoidHom.comp_apply]
  rw [toldSquare, sum_comm, div_eq_iff hG]
  simp only [h1]
  have h2 : ∀ x, ∑ t, ω (t + d x) * posteriorMean ω (d.comp θ) (fun g => χ (θ g)) (t + d x) ^ 2 =
      ∑ z, ω z * posteriorMean ω (d.comp θ) (fun g => χ (θ g)) z ^ 2 := fun x =>
    Equiv.sum_comp (Equiv.addRight (d x)) fun z =>
      ω z * posteriorMean ω (d.comp θ) (fun g => χ (θ g)) z ^ 2
  simp only [h2, sum_const, card_univ, nsmul_eq_mul]
  ring

end Group

section Noise

variable {E E₀ : Type*} [Fintype E] [Fintype E₀] {p : E → ℝ} {ι : E₀ → E}

omit [Fintype E₀] in
/-- The bonds of a part and the others are independent. -/
theorem noise_eq_mul [Fintype E₀] (hι : Function.Injective ι) (p : E → ℝ) (c : E → ZMod 2) :
    noise p c = noise (p ∘ ι) (c ∘ ι) *
      noise (fun i : {e // e ∉ Set.range ι} => p i) fun i => c i := by
  rw [noise, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range ι)]
  refine congrArg (· * _) ?_
  convert (Equiv.prod_comp (Equiv.ofInjective ι hι)
    fun i : {e // e ∈ Set.range ι} => if c i = 0 then 1 - p i else p i).symm
  rfl

/-- The mean of a function that looks at some bonds only. -/
theorem sum_noise_comp (hι : Function.Injective ι) (p : E → ℝ) (F : (E₀ → ZMod 2) → ℝ) :
    ∑ c, noise p c * F (c ∘ ι) = ∑ c, noise (p ∘ ι) c * F c := by
  have h : ∑ c, noise (p ∘ ι) c * F c = ∑ z : (E₀ → ZMod 2) × ({e // e ∉ Set.range ι} → ZMod 2),
      noise (p ∘ ι) z.1 * noise (fun i : {e // e ∉ Set.range ι} => p i) z.2 * F z.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    simp only [mul_right_comm _ _ (F c), ← mul_sum, sum_noise, mul_one]
  rw [h]
  refine Fintype.sum_equiv ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range ι) fun _ => ZMod 2).trans
    (Equiv.prodCongr ((Equiv.ofInjective ι hι).symm.arrowCongr (Equiv.refl _)) (Equiv.refl _))) _ _
      fun c => ?_
  rw [noise_eq_mul hι]
  rfl

/-- The posterior mean looks only at the bonds that the truth can change. -/
theorem posteriorMean_comp (hp : ∀ e, 0 < p e ∧ p e < 1) (hι : Function.Injective ι) {H : Type*}
    [AddCommGroup H] [Fintype H] {d : H →+ (E → ZMod 2)} {d₀ : H →+ (E₀ → ZMod 2)}
    (h : ∀ g e, d g (ι e) = d₀ g e) (h' : ∀ g, ∀ e ∉ Set.range ι, d g e = 0) (f : H → ℝ)
    (c : E → ZMod 2) :
    posteriorMean (noise p) d f c = posteriorMean (noise (p ∘ ι)) d₀ f (c ∘ ι) := by
  have h1 : ∀ g, noise p (c + d g) = noise (fun i : {e // e ∉ Set.range ι} => p i) (fun i => c i) *
      noise (p ∘ ι) (c ∘ ι + d₀ g) := fun g => by
    rw [noise_eq_mul hι, mul_comm]
    refine congrArg₂ (· * ·) (congrArg _ (funext fun i => ?_)) (congrArg _ (funext fun e => ?_))
    · rw [Pi.add_apply, h' g i i.2, add_zero]
    · exact congrArg (c (ι e) + ·) (h g e)
  simp only [posteriorMean, h1, mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _
    (noise_pos (p := fun i : {e // e ∉ Set.range ι} => p i) (fun i => hp i) _).ne'

/-- The mean square of the posterior mean of `f`. -/
noncomputable def meanKnowledge {H₀ : Type*} [AddCommGroup H₀] [Fintype H₀] (p : E → ℝ)
    (d : H₀ →+ (E → ZMod 2)) (f : H₀ → ℝ) : ℝ :=
  ∑ c, noise p c * posteriorMean (noise p) d f c ^ 2

/-- What is told about a sign is local: it can be computed in a part of the network. -/
theorem toldSquare_eq_comp {V H₀ : Type*} [Fintype V] [AddCommGroup H₀] [Fintype H₀]
    {ends : E → V × V} (hp : ∀ e, 0 < p e ∧ p e < 1) {H : AddSubgroup (V → ZMod 2)}
    {χ : (V → ZMod 2) → ℝ} (hχ : ∀ x g, χ (x + g) = χ x * χ g) (hχ' : ∀ x, χ x ^ 2 = 1)
    {θ : H₀ →+ (V → ZMod 2)} (hθ : Function.Injective θ) (hH : ∀ x, x ∈ H ↔ ∃ g, θ g = x)
    {d₀ : H₀ →+ (E₀ → ZMod 2)} (hι : Function.Injective ι)
    (h : ∀ g e, cut ends (θ g) (ι e) = d₀ g e)
    (h' : ∀ g, ∀ e ∉ Set.range ι, cut ends (θ g) e = 0) :
    toldSquare (noise p) (cut ends) H χ = meanKnowledge (p ∘ ι) d₀ fun g => χ (θ g) := by
  rw [toldSquare_eq_sum hχ hχ' θ hθ hH, meanKnowledge, ← sum_noise_comp hι]
  refine sum_congr rfl fun c _ => ?_
  rw [posteriorMean_comp hp hι (d := (cut ends).comp θ) h h']

end Noise

section Boxes

/-- The points of the square box with the half side `R` around the origin. -/
abbrev Cell (R : ℕ) : Type := ↥(Icc (-(R : ℤ), -(R : ℤ)) ((R : ℤ), (R : ℤ)))

/-- A configuration in a box, zero elsewhere. -/
noncomputable def extendCell (R : ℕ) : (Cell R → ZMod 2) →+ (ℤ × ℤ → ZMod 2) where
  toFun g z := if h : z ∈ Icc (-(R : ℤ), -(R : ℤ)) ((R : ℤ), (R : ℤ)) then g ⟨z, h⟩ else 0
  map_zero' := by ext z; simp
  map_add' g h := by ext z; simp only [Pi.add_apply]; split_ifs <;> simp

/-- The values in the box. -/
theorem extendCell_coe {R : ℕ} (z : Cell R) (g : Cell R → ZMod 2) : extendCell R g z = g z :=
  dif_pos z.2

/-- The points of a box. -/
theorem mem_cell {R : ℕ} {z : ℤ × ℤ} :
    z ∈ Icc (-(R : ℤ), -(R : ℤ)) ((R : ℤ), (R : ℤ)) ↔ z.1.natAbs ≤ R ∧ z.2.natAbs ≤ R := by
  rw [mem_Icc, Prod.le_def, Prod.le_def]
  omega

variable {L : ℕ} [NeZero L] {R : ℕ}

/-- The place of a face, seen from the face `c`. -/
def seenFrom (c w : ZMod L × ZMod L) : ℤ × ℤ := ((w - c).1.valMinAbs, (w - c).2.valMinAbs)

/-- A point near `c`. -/
theorem seenFrom_add (c : ZMod L × ZMod L) {z : ℤ × ℤ} (h1 : 2 * z.1.natAbs < L)
    (h2 : 2 * z.2.natAbs < L) : seenFrom c (c + ((z.1 : ZMod L), (z.2 : ZMod L))) = z := by
  rw [seenFrom, add_sub_cancel_left]
  exact Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)
    ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)

omit [NeZero L] in
/-- Places and faces correspond. -/
theorem add_seenFrom (c w : ZMod L × ZMod L) :
    c + (((seenFrom c w).1 : ZMod L), ((seenFrom c w).2 : ZMod L)) = w := by
  refine Prod.ext ?_ ?_ <;> simp [seenFrom]

omit [NeZero L] in
/-- Distances are subadditive. -/
theorem radius_add_le (v w : ZMod L × ZMod L) : radius (v + w) ≤ radius v + radius w := by
  have h : ∀ a b : ZMod L, (a + b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs :=
    fun a b => (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)
  exact max_le ((h _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero L] in
/-- Distances are symmetric. -/
theorem radius_neg (v : ZMod L × ZMod L) : radius (-v) = radius v :=
  congrArg₂ max (ZMod.natAbs_valMinAbs_neg _) (ZMod.natAbs_valMinAbs_neg _)

omit [NeZero L] in
/-- The faces of a box. -/
theorem seenFrom_mem {c w : ZMod L × ZMod L} :
    seenFrom c w ∈ Icc (-(R : ℤ), -(R : ℤ)) ((R : ℤ), (R : ℤ)) ↔ radius (w - c) ≤ R :=
  mem_cell.trans max_le_iff.symm

omit [NeZero L] in
/-- Nothing outside the box. -/
theorem extendCell_eq_zero {c w : ZMod L × ZMod L} (h : R < radius (w - c)) (g : Cell R → ZMod 2) :
    extendCell R g (seenFrom c w) = 0 :=
  dif_neg fun h' => h.not_ge (seenFrom_mem.1 h')

/-- The centres of the two boxes. -/
def centre (v : ZMod L × ZMod L) (b : Bool) : ZMod L × ZMod L := cond b v 0

/-- Configurations in two boxes around `0` and `v`. -/
noncomputable def placeTwo (R : ℕ) (v : ZMod L × ZMod L) :
    (Bool → Cell R → ZMod 2) →+ (ZMod L × ZMod L → ZMod 2) where
  toFun g w := ∑ b, extendCell R (g b) (seenFrom (centre v b) w)
  map_zero' := by ext w; simp
  map_add' g h := by ext w; simp only [Pi.add_apply, map_add, sum_add_distrib]

/-- The bonds in two boxes at which a configuration changes. -/
noncomputable def cutTwo (R : ℕ) :
    (Bool → Cell R → ZMod 2) →+ (Bool × Cell (R + 1) × Fin 2 → ZMod 2) where
  toFun g e := extendCell R (g e.1) e.2.1 +
    extendCell R (g e.1) ((e.2.1 : ℤ × ℤ) - ![(0, 1), (1, 0)] e.2.2)
  map_zero' := by ext e; simp
  map_add' g h := by
    ext e
    simp only [Pi.add_apply, map_add]
    ring

/-- The bonds in two boxes around `0` and `v`. -/
def bondTwo (R : ℕ) (v : ZMod L × ZMod L) (e : Bool × Cell (R + 1) × Fin 2) :
    ZMod L × ZMod L × Fin 2 :=
  ((centre v e.1).1 + (e.2.1 : ℤ × ℤ).1, (centre v e.1).2 + (e.2.1 : ℤ × ℤ).2, e.2.2)

/-- How well the relative sign of the centres of two boxes far from each other is known, when the
relative signs outside the boxes are told. -/
noncomputable def twoTold (q : ℝ) (R : ℕ) : ℝ :=
  meanKnowledge (fun _ => q) (cutTwo R) fun g =>
    if extendCell R (g false) 0 = extendCell R (g true) 0 then 1 else -1

variable {v : ZMod L × ZMod L}

omit [NeZero L] in
/-- The two boxes are far from each other. -/
theorem lt_radius (hv : 2 * R + 4 ≤ radius v) {b b' : Bool} (hb : b ≠ b') {w : ZMod L × ZMod L}
    (hw : radius (w - centre v b) ≤ R + 2) : R + 1 < radius (w - centre v b') := by
  have h1 : radius (centre v b' - centre v b) = radius v := by
    cases b <;> cases b' <;> simp [centre, radius_neg] at hb ⊢
  have h2 := radius_add_le (w - centre v b) (-(w - centre v b'))
  rw [radius_neg, neg_sub, sub_add_sub_cancel', h1] at h2
  omega

/-- The torus is large. -/
theorem lt_size (hv : 2 * R + 4 ≤ radius v) : 2 * (R + 2) < L := by
  have h := max_le (ZMod.natAbs_valMinAbs_le v.1) (ZMod.natAbs_valMinAbs_le v.2)
  change radius v ≤ L / 2 at h
  omega

/-- A place near a centre. -/
theorem radius_add_sub (hv : 2 * R + 4 ≤ radius v) (c : ZMod L × ZMod L) {z : ℤ × ℤ}
    (h1 : z.1.natAbs ≤ R + 2) (h2 : z.2.natAbs ≤ R + 2) :
    radius (c + ((z.1 : ZMod L), (z.2 : ZMod L)) - c) ≤ R + 2 := by
  have := lt_size hv
  rw [← seenFrom_mem, seenFrom_add _ (by omega) (by omega), mem_cell]
  exact ⟨h1, h2⟩

/-- The configuration near a centre. -/
theorem placeTwo_add (hv : 2 * R + 4 ≤ radius v) (g : Bool → Cell R → ZMod 2) (b : Bool) {z : ℤ × ℤ}
    (h1 : z.1.natAbs ≤ R + 2) (h2 : z.2.natAbs ≤ R + 2) :
    placeTwo R v g (centre v b + ((z.1 : ZMod L), (z.2 : ZMod L))) = extendCell R (g b) z := by
  have := lt_size hv
  refine (sum_eq_single (f := fun b => extendCell R (g b) (seenFrom (centre v b) _)) b
    (fun b' _ hb => ?_) fun h => (h (mem_univ b)).elim).trans ?_
  · exact extendCell_eq_zero ((Nat.lt_succ_self R).trans
      (lt_radius hv hb.symm (radius_add_sub hv _ h1 h2))) _
  · rw [seenFrom_add _ (by omega) (by omega)]

omit [NeZero L] in
/-- The configuration away from the centres. -/
theorem placeTwo_eq_zero {w : ZMod L × ZMod L} (hw : ∀ b, R < radius (w - centre v b))
    (g : Bool → Cell R → ZMod 2) : placeTwo R v g w = 0 :=
  show ∑ b, extendCell R (g b) (seenFrom (centre v b) w) = 0 from
    sum_eq_zero fun b _ => extendCell_eq_zero (hw b) _

/-- **What is told about two spins far from each other depends neither on their places nor on the
size of the torus.** -/
theorem toldSign_eq_twoTold {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hv : 2 * R + 4 ≤ radius v) :
    toldSign (ToricCode.edgeFaces L) (fun _ => q) ({w | radius w ≤ R} ∪ {w | radius (w - v) ≤ R})
      0 v = twoTold q R := by
  have hL := lt_size hv
  have hz : ∀ z : Cell R, (z : ℤ × ℤ).1.natAbs ≤ R ∧ (z : ℤ × ℤ).2.natAbs ≤ R := fun z =>
    mem_cell.1 z.2
  have hz' : ∀ z : Cell (R + 1), (z : ℤ × ℤ).1.natAbs ≤ R + 1 ∧ (z : ℤ × ℤ).2.natAbs ≤ R + 1 :=
    fun z => mem_cell.1 z.2
  refine (toldSquare_eq_comp (fun _ => ⟨h0, h1⟩) (relativeSign_add 0 v) (relativeSign_sq 0 v)
    (θ := placeTwo R v) (fun g g' h => ?_) (fun x => ⟨fun hx => ?_, ?_⟩) (d₀ := cutTwo R)
      (ι := bondTwo R v) (fun e e' h => ?_) (fun g e => ?_) fun g e he => ?_).trans ?_
  · ext b z
    have h2 := congrFun h (centre v b + (((z : ℤ × ℤ).1 : ZMod L), ((z : ℤ × ℤ).2 : ZMod L)))
    rw [placeTwo_add hv _ _ (by have := hz z; omega) (by have := hz z; omega),
      placeTwo_add hv _ _ (by have := hz z; omega) (by have := hz z; omega)] at h2
    rwa [extendCell_coe, extendCell_coe] at h2
  · -- every configuration in the boxes
    refine ⟨fun b z => x (centre v b + (((z : ℤ × ℤ).1 : ZMod L), ((z : ℤ × ℤ).2 : ZMod L))),
      funext fun w => ?_⟩
    by_cases hw : ∃ b, radius (w - centre v b) ≤ R
    · obtain ⟨b, hb⟩ := hw
      have h2 := mem_cell.1 (seenFrom_mem.2 hb)
      conv_lhs => rw [← add_seenFrom (centre v b) w]
      rw [placeTwo_add hv _ _ (by omega) (by omega)]
      refine (extendCell_coe ⟨_, seenFrom_mem.2 hb⟩ _).trans ?_
      exact congrArg x (add_seenFrom _ _)
    · push Not at hw
      rw [placeTwo_eq_zero hw]
      refine (hx w ?_).symm
      rintro (h | h)
      · exact (hw false).not_ge (by rwa [centre, cond_false, sub_zero])
      · exact (hw true).not_ge h
  · rintro ⟨g, rfl⟩ w hw
    refine placeTwo_eq_zero (fun b => ?_) g
    by_contra! h
    cases b
    · exact hw (.inl (by rwa [centre, cond_false, sub_zero] at h))
    · exact hw (.inr h)
  · -- the bonds of the boxes are different
    obtain ⟨b, z, k⟩ := e
    obtain ⟨b', z', k'⟩ := e'
    simp only [bondTwo, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    replace h2 : centre v b + (((z : ℤ × ℤ).1 : ZMod L), ((z : ℤ × ℤ).2 : ZMod L)) =
        centre v b' + (((z' : ℤ × ℤ).1 : ZMod L), ((z' : ℤ × ℤ).2 : ZMod L)) := Prod.ext h1 h2
    have h4 := hz' z
    have h5 := hz' z'
    by_cases hb : b = b'
    · subst hb
      have h6 := congrArg (seenFrom (centre v b)) h2
      rw [seenFrom_add _ (by omega) (by omega), seenFrom_add _ (by omega) (by omega)] at h6
      rw [Subtype.ext h6, h3]
    · have h6 := lt_radius hv hb (radius_add_sub hv _ (by omega) (by omega) : radius (centre v b +
        (((z : ℤ × ℤ).1 : ZMod L), ((z : ℤ × ℤ).2 : ZMod L)) - centre v b) ≤ R + 2)
      rw [h2] at h6
      refine (h6.not_ge (seenFrom_mem.1 ?_)).elim
      rw [seenFrom_add _ (by omega) (by omega)]
      exact z'.2
  · -- the same bonds change
    obtain ⟨b, z, k⟩ := e
    have h2 := hz' z
    have h3 := placeTwo_add hv g b (z := z) (by omega) (by omega)
    have h4 := placeTwo_add hv g b (z := (z : ℤ × ℤ) - ![(0, 1), (1, 0)] k)
      (by fin_cases k <;> simp <;> omega) (by fin_cases k <;> simp <;> omega)
    refine (cut_apply _ _ _).trans (congrArg₂ (· + ·) (.trans ?_ h3) (.trans ?_ h4))
    · fin_cases k <;> rfl
    · refine congrArg (placeTwo R v g) ?_
      fin_cases k <;> refine Prod.ext ?_ ?_ <;>
        simp [bondTwo, ToricCode.edgeFaces, add_sub_assoc]
  · have h2 : ∀ b, R + 1 < radius ((ToricCode.edgeFaces L e).1 - centre v b) := fun b => by
      by_contra! h
      refine he ⟨(b, ⟨_, seenFrom_mem.2 h⟩, e.2.2), ?_⟩
      have h3 := add_seenFrom (centre v b) (ToricCode.edgeFaces L e).1
      obtain ⟨x, y, k⟩ := e
      have h4 : (ToricCode.edgeFaces L (x, y, k)).1 = (x, y) := by fin_cases k <;> rfl
      rw [h4] at h3
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h3
      simp only [bondTwo, h4, Prod.mk.injEq, and_true]
      exact ⟨h5, h6⟩
    rw [cut_apply, placeTwo_eq_zero fun b => (Nat.lt_succ_self R).trans (h2 b),
      placeTwo_eq_zero fun b => ?_, add_zero]
    have := h2 b
    have := radius_edgeFaces (centre v b) e
    omega
  · have h4 : (fun g => relativeSign 0 v (placeTwo R v g)) = fun g : Bool → Cell R → ZMod 2 =>
        if extendCell R (g false) 0 = extendCell R (g true) 0 then 1 else -1 := funext fun g => by
      have h2 := placeTwo_add hv g false (z := 0) (by simp) (by simp)
      have h3 := placeTwo_add hv g true (z := 0) (by simp) (by simp)
      simp only [centre, cond_false, cond_true, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
        Prod.mk_zero_zero, add_zero] at h2 h3
      rw [relativeSign, h2, h3]
    rw [h4]
    rfl

/-- Knowledge decreases with the region outside of which the relative signs are told. -/
theorem toldSign_anti {V E : Type*} [Fintype V] [Fintype E] {ends : E → V × V} {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1) {U U' : Set V} (hU : U ⊆ U') (u v : V) :
    toldSign ends p U' u v ≤ toldSign ends p U u v := by
  have h := sum_sub_sq (d := cut ends) (χ := relativeSign u v) (noise_pos hp)
    (H := supportedIn U) (H' := supportedIn U') fun σ hσ w hw => hσ w fun h => hw (hU h)
  refine sub_nonneg.1 (h.symm.trans_ge (div_nonneg (sum_nonneg fun t _ => sum_nonneg fun x _ =>
    mul_nonneg (noise_pos hp _).le (sq_nonneg _)) (Nat.cast_nonneg _)))

/-- What is told about two spins far from each other decreases with the radius of the boxes around
them, outside of which the relative signs are told. -/
theorem antitone_twoTold {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : Antitone (twoTold q) := by
  intro R R' h
  obtain ⟨L, hL, v, hv⟩ :
      ∃ (L : ℕ) (_ : NeZero L) (v : ZMod L × ZMod L), 2 * R' + 4 ≤ radius v := by
    refine ⟨4 * R' + 9, ⟨by omega⟩, ((2 * R' + 4 : ℤ), 0), le_max_of_le_left ?_⟩
    rw [(ZMod.valMinAbs_spec _ (2 * R' + 4 : ℤ)).2 ⟨rfl, by constructor <;> push_cast <;> omega⟩]
    omega
  rw [← toldSign_eq_twoTold h0 h1 hv, ← toldSign_eq_twoTold h0 h1 (v := v) (R := R) (by omega)]
  exact toldSign_anti (fun _ => ⟨h0, h1⟩) (Set.union_subset_union (fun w hw => le_trans hw h)
    fun w hw => le_trans hw h) _ _

/-- What is told is not negative. -/
theorem twoTold_nonneg {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (R : ℕ) : 0 ≤ twoTold q R :=
  sum_nonneg fun _ _ => mul_nonneg (noise_pos (fun _ => ⟨h0, h1⟩) _).le (sq_nonneg _)

end Boxes

end AdditionalLemmas.RandomBond
