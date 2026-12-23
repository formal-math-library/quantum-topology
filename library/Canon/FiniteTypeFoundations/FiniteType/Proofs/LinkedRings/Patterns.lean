/-
Braids absorbed over patterns of clasped pairs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.LastBand
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Removable

/-!
# Absorption over patterns

A pattern of level zero is an identity; the next one clasps one of a new pair of dual bands with
the top of a pattern and bends that top down.  A pure braid is absorbed over a level when at the
last band it may be removed above every pattern of the level.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.IsPattern`: the patterns.
* `FiniteTypeFoundations.LinkedRings.absorbed`: the absorbed braids.

## Main results

* `FiniteTypeFoundations.LinkedRings.mem_absorbed_succ`: from a commutator to the next level.
* `FiniteTypeFoundations.LinkedRings.commutator_mem_absorbed`: from the next level to a commutator.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup)
open Canon.BraidGroup (toPerm natGen inclusion doubleLast doublingExcess)
open scoped commutatorElement

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- A new dual pair, one of it clasped with the bundle `t`. -/
def claspPair (p t : C) : t ⟶ ((ᘁp : C) ⊗ p) ⊗ t :=
  (λ_ t).inv ≫ η_ (ᘁp : C) p ▷ t ⊗≫ (ᘁp : C) ◁ Pivotal.monodromy p t ⊗≫ 𝟙 (((ᘁp : C) ⊗ p) ⊗ t)

/-- The next pattern: a pair clasped with the top, which is bent down. -/
def patternNext (p : C) {s t : C} (V : s ⟶ t) : s ⊗ (ᘁt : C) ⟶ (ᘁp : C) ⊗ p :=
  (V ≫ claspPair p t) ▷ (ᘁt : C) ⊗≫ ((ᘁp : C) ⊗ p) ◁ ε_ (ᘁt : C) t ≫ (ρ_ _).hom

/-- The patterns of each level. -/
inductive IsPattern : ℕ → ∀ {s t : C}, (s ⟶ t) → Prop
  | zero (a : C) : IsPattern 0 (𝟙 a)
  | succ {j : ℕ} {s t : C} {V : s ⟶ t} (h : IsPattern j V) (p : C) :
      IsPattern (j + 1) (patternNext p V)

variable (Ψ) in
/-- The pure braids absorbed over the patterns of level `j`. -/
def absorbed (j M : ℕ) : Subgroup (BraidGroup (M + 1)) where
  carrier := {z | toPerm z = 1 ∧ ∀ L : List C, L.length = M → ∀ (s t : C) (V : s ⟶ t),
    IsPattern j V → SlotEq Ψ (prodList L ◁ V ≫ lastMap z L t) (prodList L ◁ V)}
  one_mem' := ⟨map_one _, fun L hL s t V _ => .of_eq (by rw [lastMap_one hL, Category.comp_id])⟩
  mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, hx.1, hy.1, mul_one], fun L hL s t V hV => by
    rw [lastMap_mul hx.1 hy.1 hL, ← Category.assoc]
    exact ((hy.2 L hL s t V hV).comp_right _).trans (hx.2 L hL s t V hV)⟩
  inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], fun L hL s t V hV => by
    have h := ((hx.2 L hL s t V hV).comp_right (lastMap x⁻¹ L t)).symm
    rwa [Category.assoc, (lastMap_comp_inv hx.1 hL t).1, Category.comp_id] at h⟩

theorem toPerm_of_mem_absorbed {j M : ℕ} {z : BraidGroup (M + 1)} (h : z ∈ absorbed Ψ j M) :
    toPerm z = 1 :=
  h.1

/-- A removable braid is absorbed over the identities. -/
theorem removable_le_absorbed_zero (M : ℕ) : removable Ψ (M + 1) ≤ absorbed Ψ 0 M := by
  rintro z ⟨hz, he⟩
  refine ⟨hz, fun L hL s t V hV => ?_⟩
  cases hV
  refine ((((he (L ++ [s]) (by simp [hL])).comp_right _).comp_left _).comp_left _).trans
    (.of_eq ?_)
  simp

/-- A braid absorbed over the identities is removable. -/
theorem absorbed_zero_le_removable (M : ℕ) : absorbed Ψ 0 M ≤ removable Ψ (M + 1) := by
  rintro z ⟨hz, he⟩
  refine ⟨hz, fun L' hL' => ?_⟩
  obtain ⟨L, a, rfl⟩ := (List.eq_nil_or_concat' L').resolve_left (by rintro rfl; simp at hL')
  have h := ((he L (by simpa using hL') a a _ (.zero a)).comp_left (lastIso L a).hom).comp_right
    (lastIso L a).inv
  simpa [lastMap] using h

variable {j M : ℕ}

/-- A pure braid carries absorbed braids to absorbed braids. -/
theorem conj_mem_absorbed {z k : BraidGroup (M + 1)} (hz : z ∈ absorbed Ψ j M)
    (hk : toPerm k = 1) : k * z * k⁻¹ ∈ absorbed Ψ j M := by
  obtain ⟨hz, he⟩ := hz
  refine ⟨by simp [hz, hk], fun L hL s t V hV => ?_⟩
  have hki : toPerm k⁻¹ = 1 := by rw [map_inv, hk, inv_one]
  have e : lastMap (k * z * k⁻¹) L t = lastMap k⁻¹ L t ≫ lastMap z L t ≫ lastMap k L t := by
    rw [lastMap_mul (by simp [hk, hz]) hki hL, lastMap_mul hk hz hL]
  refine (SlotEq.of_eq ?_).trans
    ((((he L hL s t V hV).comp_right (lastMap k L t)).comp_left (lastMap k⁻¹ L s)).trans
      (.of_eq ?_))
  · rw [e, ← Category.assoc, ← lastMap_naturality hki hL]
    simp
  · rw [← lastMap_naturality hk hL, ← Category.assoc, (lastMap_comp_inv hk hL s).2,
      Category.id_comp]

/-- A braid away from the last band carries absorbed braids to absorbed braids. -/
theorem conj_inclusion_mem_absorbed {z : BraidGroup (M + 1)} (hz : z ∈ absorbed Ψ j M)
    (b : BraidGroup M) :
    inclusion M.le_succ b * z * (inclusion M.le_succ b)⁻¹ ∈ absorbed Ψ j M := by
  obtain ⟨hz, he⟩ := hz
  refine ⟨by simp [hz], fun L hL s t V hV => ?_⟩
  obtain ⟨N, f, g, hN, hfg, e⟩ := exists_lastMap_conj (C := C) b hz hL
  refine (SlotEq.of_eq ?_).trans
    ((((he N hN s t V hV).comp_right (g ▷ t)).comp_left (f ▷ s)).trans (.of_eq ?_))
  · rw [e, ← Category.assoc, whisker_exchange]
    simp
  · rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, hfg, id_whiskerRight,
      Category.id_comp]

/-! ### From a commutator to the next level -/

/-- A braid at a place of the two bands before the last, read on their product. -/
private def atTwo (z : BraidGroup (M + 3)) (L : List C) (e p t : C) :
    (prodList L ⊗ (e ⊗ p)) ⊗ t ⟶ (prodList L ⊗ (e ⊗ p)) ⊗ t :=
  (lastTwoIso L e p).inv ▷ t ≫ lastMap z (L ++ [e] ++ [p]) t ≫ (lastTwoIso L e p).hom ▷ t

variable {L : List C}

omit [LeftRigidCategory C] in
private theorem atTwo_mul {x y : BraidGroup (M + 3)} (hx : toPerm x = 1) (hy : toPerm y = 1)
    (hL : L.length = M) (e p t : C) :
    atTwo (x * y) L e p t = atTwo y L e p t ≫ atTwo x L e p t := by
  simp [atTwo, lastMap_mul hx hy (L := L ++ [e] ++ [p]) (by simp [hL])]

omit [LeftRigidCategory C] in
private theorem atTwo_double {z : BraidGroup (M + 1)} (hz : toPerm z = 1)
    (hd : toPerm (doubleLast M z) = 1) (hL : L.length = M) (e p t : C) :
    atTwo (inclusion (M + 2).le_succ (doubleLast M z)) L e p t = lastMap z L (e ⊗ p) ▷ t := by
  have h := lastMap_doubleLast hz hL e p
  rw [atTwo, lastMap_inclusion hd (L := L ++ [e] ++ [p]) (by simp [hL]),
    ← comp_whiskerRight, ← comp_whiskerRight]
  congr 1
  have h' := congrArg (fun u => (lastIso (L ++ [e]) p).hom ≫ u ≫ (lastIso (L ++ [e]) p).inv) h
  simp [lastMap] at h'
  simp [h', lastTwoIso, lastMap]

omit [LeftRigidCategory C] in
private theorem atTwo_clasp (hL : L.length = M) (e p t : C) :
    atTwo (natGen (M + 3) (M + 1) ^ 2) L e p t =
      𝟙 _ ⊗≫ prodList L ◁ (e ◁ Pivotal.monodromy p t) ⊗≫ 𝟙 _ := by
  subst hL
  have h := lastMap_clasp (L ++ [e]) p t
  rw [List.length_append, List.length_singleton] at h
  rw [atTwo, h]
  simp only [lastTwoIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ ((lastIso L e).inv ▷ (p ⊗ t) ≫ (prodList (L ++ [e]) ◁ Pivotal.monodromy p t ≫
        (lastIso L e).hom ▷ (p ⊗ t))) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange, inv_hom_whiskerRight_assoc]; monoidal

/-- **A braid is absorbed over the next level when the commutator of its double with the next
clasp is absorbed.** -/
theorem mem_absorbed_succ {z : BraidGroup (M + 1)} (hz : toPerm z = 1)
    (hd : toPerm (doubleLast M z) = 1)
    (hdel : ∀ L : List C, L.length = M → lastMap z L (𝟙_ C) = 𝟙 _)
    (h : ⁅inclusion (M + 2).le_succ (doubleLast M z), natGen (M + 3) (M + 1) ^ 2⁆ ∈
      absorbed Ψ j (M + 2)) :
    z ∈ absorbed Ψ (j + 1) M := by
  set A := natGen (M + 3) (M + 1) ^ 2 with hAdef
  set B := inclusion (M + 2).le_succ (doubleLast M z) with hBdef
  have hA : toPerm A = 1 := Canon.BraidGroup.toPerm_natGen_sq _ _
  have hB : toPerm B = 1 := Canon.BraidGroup.toPerm_inclusion _ _ hd
  have hc : A⁻¹ * B * A * B⁻¹ ∈ absorbed Ψ j (M + 2) := by
    have := conj_mem_absorbed h (k := A⁻¹) (by rw [map_inv, hA, inv_one])
    convert this using 1
    simp only [commutatorElement_def]
    group
  refine ⟨hz, fun L hL s' t' V' hV' => ?_⟩
  cases hV' with
  | @succ _ s t V hV p =>
  set e : C := (ᘁp : C)
  set X := prodList L
  let cup : X ⟶ X ⊗ (e ⊗ p) := (ρ_ X).inv ≫ X ◁ η_ e p
  have hcup : cup ≫ lastMap z L (e ⊗ p) = cup := by
    rw [Category.assoc, ← lastMap_naturality hz hL, hdel L hL, Category.id_comp]
  let W : X ⊗ s ⟶ (X ⊗ (e ⊗ p)) ⊗ t := cup ▷ s ≫ (X ⊗ (e ⊗ p)) ◁ V
  let Bm := atTwo B L e p t
  let Am := atTwo A L e p t
  have hBm : Bm = lastMap z L (e ⊗ p) ▷ t := atTwo_double hz hd hL e p t
  have hWB : W ≫ Bm = W := by
    rw [hBm, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, hcup]
  have hii : ∀ x : BraidGroup (M + 3), toPerm x = 1 →
      atTwo x L e p t ≫ atTwo x⁻¹ L e p t = 𝟙 _ ∧ atTwo x⁻¹ L e p t ≫ atTwo x L e p t = 𝟙 _ := by
    intro x hx
    have := lastMap_comp_inv hx (L := L ++ [e] ++ [p]) (by simp [hL]) t
    simp [atTwo, reassoc_of% this.1, reassoc_of% this.2]
  have hWB' : W ≫ atTwo B⁻¹ L e p t = W := by
    calc _ = (W ≫ Bm) ≫ atTwo B⁻¹ L e p t := by rw [hWB]
      _ = W := by rw [Category.assoc, (hii B hB).1, Category.comp_id]
  have key : SlotEq Ψ (W ≫ Am ≫ Bm) (W ≫ Am) := by
    have h₀ := hc.2 (L ++ [e] ++ [p]) (by simp [hL]) s t V hV
    have h₁ := ((h₀.comp_left ((cup ≫ (lastTwoIso L e p).inv) ▷ s)).comp_right
      ((lastTwoIso L e p).hom ▷ t)).comp_right Am
    refine ((SlotEq.of_eq ?_).trans h₁).trans (.of_eq ?_)
    · have e₁ : atTwo (A⁻¹ * B * A * B⁻¹) L e p t =
          atTwo B⁻¹ L e p t ≫ Am ≫ Bm ≫ atTwo A⁻¹ L e p t := by
        rw [atTwo_mul (by simp [hA, hB]) (by simp [hB]) hL,
          atTwo_mul (by simp [hA, hB]) hA hL, atTwo_mul (by simp [hA]) hB hL]
      calc W ≫ Am ≫ Bm = W ≫ atTwo (A⁻¹ * B * A * B⁻¹) L e p t ≫ Am := by
            have hAA : atTwo A⁻¹ L e p t ≫ Am = 𝟙 _ := (hii A hA).2
            rw [e₁]
            simp only [Category.assoc, hAA, Category.comp_id, reassoc_of% hWB']
        _ = _ := by
            simp only [W, atTwo, Category.assoc, comp_whiskerRight]
            rw [whisker_exchange_assoc]
    · simp only [W, Category.assoc, comp_whiskerRight]
      rw [← whisker_exchange_assoc]
      simp
  -- the bundle is bent down
  let bend : ((X ⊗ (e ⊗ p)) ⊗ t) ⊗ (ᘁt : C) ⟶ X ⊗ (e ⊗ p) :=
    𝟙 _ ⊗≫ (X ⊗ (e ⊗ p)) ◁ ε_ (ᘁt : C) t ≫ (ρ_ _).hom
  let pre : X ⊗ (s ⊗ (ᘁt : C)) ⟶ (X ⊗ s) ⊗ (ᘁt : C) := (α_ X s (ᘁt : C)).inv
  refine ((SlotEq.of_eq ?_).trans
      (((key.whiskerRight (ᘁt : C)).comp_right bend).comp_left pre)).trans
    (.of_eq ?_)
  all_goals
    have hAm : Am = 𝟙 _ ⊗≫ X ◁ (e ◁ Pivotal.monodromy p t) ⊗≫ 𝟙 _ := atTwo_clasp hL e p t
    have hW : W = 𝟙 _ ⊗≫ X ◁ (V ≫ (λ_ t).inv ≫ η_ e p ▷ t) ⊗≫ 𝟙 _ := by
      calc W = 𝟙 _ ⊗≫ X ◁ ((η_ e p ▷ s) ≫ (e ⊗ p) ◁ V) ⊗≫ 𝟙 _ := by
            simp only [W, cup]; monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
  · calc prodList L ◁ patternNext p V ≫ lastMap z L (e ⊗ p)
        = pre ≫ ((W ≫ Am) ▷ (ᘁt : C)) ⊗≫ ((X ⊗ (e ⊗ p)) ◁ ε_ (ᘁt : C) t ≫
            lastMap z L (e ⊗ p) ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
          rw [hW, hAm]
          simp only [patternNext, claspPair, pre, X, e]
          monoidal
      _ = _ := by
          rw [whisker_exchange, hBm]
          simp only [bend]
          monoidal
  · rw [hW, hAm]
    simp only [patternNext, claspPair, pre, bend, X, e]
    monoidal

/-! ### From the next level to a commutator -/

omit [BraidedCategory C] in
/-- A bundle bent down is straightened by a pair below. -/
theorem SlotEq.unbend {P B s t : C} {W : s ⟶ B ⊗ t} {u : P ⊗ B ⟶ P ⊗ B}
    (h : SlotEq Ψ (P ◁ (W ▷ (ᘁt : C) ⊗≫ B ◁ ε_ (ᘁt : C) t ≫ (ρ_ B).hom) ≫ u)
      (P ◁ (W ▷ (ᘁt : C) ⊗≫ B ◁ ε_ (ᘁt : C) t ≫ (ρ_ B).hom))) :
    SlotEq Ψ ((P ◁ W ≫ (α_ P B t).inv) ≫ u ▷ t) (P ◁ W ≫ (α_ P B t).inv) := by
  let bot : P ⊗ s ⟶ (P ⊗ (s ⊗ (ᘁt : C))) ⊗ t :=
    P ◁ ((ρ_ s).inv ≫ s ◁ η_ (ᘁt : C) t) ⊗≫ 𝟙 _
  have hz : bot ≫ (P ◁ (W ▷ (ᘁt : C) ⊗≫ B ◁ ε_ (ᘁt : C) t ≫ (ρ_ B).hom)) ▷ t =
      P ◁ W ≫ (α_ P B t).inv := by
    calc _ = 𝟙 _ ⊗≫ P ◁ ((s ◁ η_ (ᘁt : C) t) ≫ W ▷ ((ᘁt : C) ⊗ t)) ⊗≫
          P ◁ (B ◁ (ε_ (ᘁt : C) t ▷ t)) ⊗≫ 𝟙 _ := by simp only [bot]; monoidal
      _ = 𝟙 _ ⊗≫ P ◁ W ⊗≫ P ◁ (B ◁ (t ◁ η_ (ᘁt : C) t ⊗≫ ε_ (ᘁt : C) t ▷ t)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have h' := (h.whiskerRight t).comp_left bot
  rw [comp_whiskerRight, ← Category.assoc, hz] at h'
  exact h'

/-- A braid at the last band, read on the product of the other bands with their last. -/
private def atOne (z : BraidGroup (M + 2)) (L : List C) (p t : C) :
    (prodList L ⊗ p) ⊗ t ⟶ (prodList L ⊗ p) ⊗ t :=
  (lastIso L p).inv ▷ t ≫ lastMap z (L ++ [p]) t ≫ (lastIso L p).hom ▷ t

omit [LeftRigidCategory C] in
private theorem atOne_mul {x y : BraidGroup (M + 2)} (hx : toPerm x = 1) (hy : toPerm y = 1)
    (hL : L.length = M) (p t : C) :
    atOne (x * y) L p t = atOne y L p t ≫ atOne x L p t := by
  simp [atOne, lastMap_mul hx hy (L := L ++ [p]) (by simp [hL])]

omit [LeftRigidCategory C] in
private theorem atOne_inclusion {y : BraidGroup (M + 1)} (hy : toPerm y = 1) (hL : L.length = M)
    (p t : C) : atOne (inclusion (M + 1).le_succ y) L p t = lastMap y L p ▷ t := by
  rw [atOne, lastMap_inclusion hy (L := L ++ [p]) (by simp [hL]), ← comp_whiskerRight,
    ← comp_whiskerRight]
  rfl

omit [LeftRigidCategory C] in
private theorem atOne_double {y : BraidGroup (M + 1)} (hy : toPerm y = 1) (hL : L.length = M)
    (p t : C) : atOne (doubleLast M y) L p t =
      (α_ _ p t).hom ≫ lastMap y L (p ⊗ t) ≫ (α_ _ p t).inv := by
  simp [atOne, lastMap_doubleLast hy hL]

/-- **A commutator with the clasp is absorbed when the excess of doubling is absorbed over the
next level.** -/
theorem commutator_mem_absorbed {y : BraidGroup (M + 1)} (hy : toPerm y = 1)
    (h : doublingExcess M y ∈ absorbed Ψ (j + 1) (M + 1)) :
    ⁅inclusion (M + 1).le_succ y, natGen (M + 2) M ^ 2⁆ ∈ absorbed Ψ j (M + 1) := by
  set Y := inclusion (M + 1).le_succ y with hYdef
  set A := natGen (M + 2) M ^ 2 with hAdef
  have hA : toPerm A = 1 := Canon.BraidGroup.toPerm_natGen_sq _ _
  have hY : toPerm Y = 1 := Canon.BraidGroup.toPerm_inclusion _ _ hy
  suffices hc : Y⁻¹ * A⁻¹ * Y * A ∈ absorbed Ψ j (M + 1) by
    have := conj_mem_absorbed hc (k := Y * A) (by rw [map_mul, hY, hA, mul_one])
    convert this using 1
    simp only [commutatorElement_def]
    group
  refine ⟨by simp [hY, hA], fun L' hL' s t V hV => ?_⟩
  obtain ⟨L, p, rfl⟩ := (List.eq_nil_or_concat' L').resolve_left (by rintro rfl; simp at hL')
  have hL : L.length = M := by simpa using hL'
  set e : C := (ᘁp : C)
  set X := prodList L
  set ι := lastIso L p
  let C₀ : (X ⊗ p) ⊗ s ⟶ ((X ⊗ p) ⊗ (e ⊗ p)) ⊗ t :=
    (X ⊗ p) ◁ (V ≫ claspPair p t) ≫ (α_ _ _ _).inv
  let E := atOne (doublingExcess M y) L p (e ⊗ p)
  let K : (X ⊗ p) ⊗ (e ⊗ p) ⟶ X ⊗ p :=
    (α_ X p (e ⊗ p)).hom ≫ X ◁ ((α_ p e p).inv ≫ ε_ e p ▷ p ≫ (λ_ p).hom)
  let Am := atOne A L p t
  let Ym := fun a : C => lastMap y L p ▷ a
  -- the excess over the next pattern, straightened
  have hE : SlotEq Ψ (C₀ ≫ E ▷ t) C₀ := by
    refine SlotEq.unbend (u := E) ?_
    have h₀ := ((h.2 (L ++ [p]) hL' _ _ _ (hV.succ p)).comp_left
      (ι.inv ▷ (s ⊗ (ᘁt : C)))).comp_right (ι.hom ▷ (e ⊗ p))
    refine ((SlotEq.of_eq ?_).trans h₀).trans (.of_eq ?_)
    · simp only [E, atOne, ι, e, patternNext, Category.assoc]
      rw [← whisker_exchange_assoc]
      monoidal
    · simp only [e, patternNext, Category.assoc]
      rw [whisker_exchange, inv_hom_whiskerRight_assoc]
      monoidal
  -- the pair of the pattern closes up to the clasp
  have hC : C₀ ≫ K ▷ t = (X ⊗ p) ◁ V ≫ Am := by
    have hm : Am = 𝟙 _ ⊗≫ X ◁ Pivotal.monodromy p t ⊗≫ 𝟙 _ := by
      simp only [Am, atOne, hAdef]
      rw [← hL, lastMap_clasp L p t]
      simp only [Category.assoc, inv_hom_whiskerRight_assoc, ← comp_whiskerRight,
        Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
      monoidal
    rw [hm]
    calc _ = 𝟙 _ ⊗≫ (X ⊗ p) ◁ V ⊗≫ X ◁ (p ◁ η_ e p ▷ t) ⊗≫
          X ◁ ((p ⊗ e) ◁ Pivotal.monodromy p t ≫ ε_ e p ▷ (p ⊗ t)) ⊗≫ 𝟙 _ := by
          simp only [C₀, K, claspPair, e]; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ p) ◁ V ⊗≫ X ◁ ((p ◁ η_ e p ⊗≫ ε_ e p ▷ p) ▷ t) ⊗≫
          X ◁ Pivotal.monodromy p t ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  -- the double at the pair is the braid after it closes
  have hK : Ym (e ⊗ p) ≫ E ≫ K = K ≫ lastMap y L p := by
    have hd : atOne (doubleLast M y) L p (e ⊗ p) = Ym (e ⊗ p) ≫ E := by
      rw [show doubleLast M y = doublingExcess M y * Y by
          rw [doublingExcess, hYdef, inv_mul_cancel_right],
        atOne_mul h.1 hY hL, atOne_inclusion hy hL]
    rw [← Category.assoc, ← hd, atOne_double hy hL]
    simp only [K, X, Category.assoc, Iso.inv_hom_id_assoc]
    rw [lastMap_naturality hy hL]
  have hV' : ∀ a b (g : a ⟶ b), (X ⊗ p) ◁ g ≫ Ym b = Ym a ≫ (X ⊗ p) ◁ g :=
    fun a b g => whisker_exchange _ g
  have hCY : C₀ ≫ Ym (e ⊗ p) ▷ t = Ym s ≫ C₀ := by
    calc _ = (X ⊗ p) ◁ (V ≫ claspPair p t) ≫ Ym ((e ⊗ p) ⊗ t) ≫ (α_ _ _ _).inv := by
          simp only [C₀, Ym]; monoidal
      _ = _ := by
          rw [← Category.assoc, hV', Category.assoc]
  have key : SlotEq Ψ ((X ⊗ p) ◁ V ≫ Am ≫ Ym t) ((X ⊗ p) ◁ V ≫ Ym t ≫ Am) := by
    refine ((SlotEq.of_eq ?_).trans ((hE.comp_left (Ym s)).comp_right (K ▷ t))).trans (.of_eq ?_)
    · rw [← Category.assoc, ← hC, Category.assoc]
      simp only [Ym]
      rw [← comp_whiskerRight, ← hK, comp_whiskerRight, comp_whiskerRight, reassoc_of% hCY]
      simp only [Ym, Category.assoc]
    · rw [Category.assoc, hC, ← Category.assoc, ← hV', Category.assoc]
  have h₁ := (key.comp_right (atOne A⁻¹ L p t ≫ atOne Y⁻¹ L p t)).comp_left (ι.hom ▷ s)
    |>.comp_right (ι.inv ▷ t)
  have hii : ∀ x : BraidGroup (M + 2), toPerm x = 1 →
      atOne x L p t ≫ atOne x⁻¹ L p t = 𝟙 _ := by
    intro x hx
    have := (lastMap_comp_inv hx hL' t).1
    simp [atOne, reassoc_of% this]
  have hY' : Ym t = atOne Y L p t := (atOne_inclusion hy hL p t).symm
  refine ((SlotEq.of_eq ?_).trans h₁).trans (.of_eq ?_)
  · have e₁ : atOne (Y⁻¹ * A⁻¹ * Y * A) L p t =
        Am ≫ Ym t ≫ atOne A⁻¹ L p t ≫ atOne Y⁻¹ L p t := by
      rw [atOne_mul (by simp [hA, hY]) hA hL, atOne_mul (by simp [hA, hY]) hY hL,
        atOne_mul (by simp [hY]) (by simp [hA]) hL, hY']
    calc prodList (L ++ [p]) ◁ V ≫ lastMap (Y⁻¹ * A⁻¹ * Y * A) (L ++ [p]) t
        = (ι.hom ▷ s ≫ (X ⊗ p) ◁ V) ≫ atOne (Y⁻¹ * A⁻¹ * Y * A) L p t ≫ ι.inv ▷ t := by
          rw [← whisker_exchange]
          simp [atOne, ι]
      _ = _ := by rw [e₁]; simp only [Category.assoc]
  · simp only [Category.assoc]
    rw [reassoc_of% (hii A hA), hY', reassoc_of% (hii Y hY), whisker_exchange]
    simp [ι]

end FiniteTypeFoundations.LinkedRings

end
