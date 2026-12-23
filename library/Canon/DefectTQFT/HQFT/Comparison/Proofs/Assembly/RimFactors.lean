/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SlitSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees

/-!
# The weight of the rim by coupons

For a choice of a summand at every arc the weight of the rim is a product over the coupons, of the
factor of the coupon and those of its arcs.  On a space placed into the manifold of the filling
each reads only points of its own part over the sides and middles of the triangles of its coupon.

## Main results

* `FurtherProofs.HQFTComparison.exists_rimFactors`: the weight as a sum of products by parts.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

/-- The index of a side of a triangle at a coupon. -/
abbrev SideIndex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) : Type :=
  Bool × Fin (Γ.size c) × Fin 4 × Fin 3

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  (P : Filling (Crossing.structure' hγ.anchor cr) φ) (κ : Choices hγ R dec P)

open scoped Classical in
/-- The factor of a coupon and of the arcs that start at it, for labels on the manifold that have
the chosen values at the slits of the arcs that end at it. -/
def partFactor (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ) (c : Fin P.graph.coupons) : k :=
  (∏ j, if χ (cellSide P.graph c true j 1 0 1) =
        upperAt hγ R dec P κ (sideArc P.graph c true j) ∧
      χ (cellSide P.graph c true j 2 1 2) = lowerAt hγ R dec P κ (sideArc P.graph c true j)
    then (1 : k) else 0) *
    ((∏ j, arcFactor hγ R dec P κ χ ⟨c, j⟩) * couponFactor hγ R dec P κ χ s c)

theorem sum_prod_partFactor (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ) :
    rimWeight hγ R dec P χ s = ∑ κ, ∏ c, partFactor hγ R dec P κ χ s c := by
  classical
  refine Finset.sum_congr rfl fun κ _ => ?_
  let q : P.graph.Arc → k := fun a =>
    if χ (slitSide P.graph a true) = upperAt hγ R dec P κ a ∧
      χ (slitSide P.graph a false) = lowerAt hγ R dec P κ a then 1 else 0
  simp only [partFactor, Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [show (∏ c, ∏ j, if χ (cellSide P.graph c true j 1 0 1) =
          upperAt hγ R dec P κ (sideArc P.graph c true j) ∧
        χ (cellSide P.graph c true j 2 1 2) = lowerAt hγ R dec P κ (sideArc P.graph c true j)
      then (1 : k) else 0) = ∏ a, q a from ?_, ← Finset.univ_sigma_univ]
  · rw [Finset.prod_sigma, Finset.prod_sigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [q, arcFactor]
    split <;> simp
  · rw [← Equiv.prod_comp P.graph.perm.symm q, ← Finset.univ_sigma_univ, Finset.prod_sigma]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [cellSide_slit_perm P.graph c j]
    rfl

/-- **A factor reads the sides and middles of the triangles of its coupon only.** -/
theorem partFactor_congr {χ χ' : P.bare.W → R.Label} {s s' : P.bare.W → ℕ}
    (c : Fin P.graph.coupons)
    (hχ : ∀ b j m (l : Fin 3), χ (cellSide P.graph c b j m (l.succAbove 0) (l.succAbove 1)) =
      χ' (cellSide P.graph c b j m (l.succAbove 0) (l.succAbove 1)))
    (hs : ∀ b j m, s (cellMiddle P.graph c b j m) = s' (cellMiddle P.graph c b j m)) :
    partFactor hγ R dec P κ χ s c = partFactor hγ R dec P κ χ' s' c := by
  classical
  have hside : ∀ b j m (l l' : Fin 3), l < l' →
      χ (cellSide P.graph c b j m l l') = χ' (cellSide P.graph c b j m l l') := by
    intro b j m l l' hl
    obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 3, i.succAbove 0 = l ∧ i.succAbove 1 = l' := by
      revert l l'
      decide
    exact hχ b j m i
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) ?_)
  · simp only [hside true j 1 0 1 (by decide), hside true j 2 1 2 (by decide)]
  · have hup := hside false j 1 0 1 (by decide)
    have hdown := hside false j 2 1 2 (by decide)
    simp only [arcFactor, slitSide, cond_true, cond_false, hup, hdown]
    exact if_congr Iff.rfl rfl rfl
  have hcells : ∀ b, sheetCells P.graph c b χ s = sheetCells P.graph c b χ' s' := fun b => by
    simp only [sheetCells, hs, hside b _ 0 1 2 (by decide), hside b _ 0 0 1 (by decide),
      hside b _ 3 1 2 (by decide), hside b _ 3 0 1 (by decide), hside b _ 3 0 2 (by decide)]
  set F := couponDegrees hγ R dec P κ χ c ∪ couponDegrees hγ R dec P κ χ' c with hFdef
  have hFmem : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F := fun a =>
    ⟨Finset.mem_union_left _ (slit_mem_couponDegrees hγ R dec P κ χ c a).1,
      Finset.mem_union_left _ (slit_mem_couponDegrees hγ R dec P κ χ c a).2⟩
  have hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hmem : ∀ b j m (l l' : Fin 3), l < l' →
      (χ (cellSide P.graph c b j m l l')).1 ∈ F := fun b j m l l' _ =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl (Or.inl (Or.inr ⟨(b, j, m, l, l'), Finset.mem_univ _, rfl⟩)))))
  have hmem' : ∀ b j m (l l' : Fin 3), l < l' →
      (χ' (cellSide P.graph c b j m l l')).1 ∈ F := fun b j m l l' h => by
    rw [← hside b j m l l' h]; exact hmem b j m l l' h
  set j₀ : R.FinLabel F := lowerIn hγ R dec P κ F hFmem ⟨c, 0, P.graph.size_pos c⟩
  rw [couponFactor_eq hγ R dec κ F hFmem c hin χ s hmem j₀,
    couponFactor_eq hγ R dec κ F hFmem c hin χ' s' hmem' j₀, hcells false]
  refine congrArg (· * _) ?_
  simp only [couponPairing, firstSide, lastSide, hside _ _ _ 0 2 (by decide : (0 : Fin 3) < 2)]
  have hfin : ∀ b, sheetCells P.graph c b (fun p => finLabel R F j₀ (χ p)) s =
      sheetCells P.graph c b (fun p => finLabel R F j₀ (χ' p)) s' := fun b => by
    simp only [sheetCells, hs, hside b _ 0 1 2 (by decide), hside b _ 0 0 1 (by decide),
      hside b _ 3 1 2 (by decide), hside b _ 3 0 1 (by decide), hside b _ 3 0 2 (by decide)]
  rw [hfin true, hfin false]

/-- **The weight of the rim by parts.**  On a space placed into the manifold over parts `Y c` it is
a sum over the choices of products of factors of the parts, each reading only its points over the
sides and middles of its coupon.  Where these depend only on the points of the space the factor is
a value of `partFactor`. -/
theorem exists_rimFactors {M : Type*} {g : M → P.bare.W} (hg : Injective g)
    {Y : Fin P.graph.coupons → Type*} (j : ∀ c, Y c → M)
    (side : ∀ c, SideIndex P.graph c → Y c)
    (mid : ∀ c, Bool × Fin (P.graph.size c) × Fin 4 → Y c)
    (hside : ∀ c b i m l, g (j c (side c (b, i, m, l))) =
      cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1))
    (hmid : ∀ c b i m, g (j c (mid c (b, i, m))) = cellMiddle P.graph c b i m)
    (J₀ : M → R.Label) :
    ∃ f : Choices hγ R dec P → ∀ c, (Y c → R.Label) → (Y c → ℕ) → k,
      (∀ κ c ⦃χ χ' : Y c → R.Label⦄ ⦃s s' : Y c → ℕ⦄,
        (∀ i, χ (side c i) = χ' (side c i)) → (∀ i, s (mid c i) = s' (mid c i)) →
        f κ c χ s = f κ c χ' s') ∧
      (∀ κ c χ s, (∀ i i', j c (side c i) = j c (side c i') → χ (side c i) = χ (side c i')) →
        (∀ i i', j c (mid c i) = j c (mid c i') → s (mid c i) = s (mid c i')) →
        ∃ (χ' : P.bare.W → R.Label) (s' : P.bare.W → ℕ),
          (∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
            χ (side c (b, i, m, l))) ∧
          (∀ b i m, s' (cellMiddle P.graph c b i m) = s (mid c (b, i, m))) ∧
          f κ c χ s = partFactor hγ R dec P κ χ' s' c) ∧
      ∀ (χ : M → R.Label) (s : M → ℕ) (a : P.bare.W → R.Label) (b : P.bare.W → ℕ),
        rimWeight hγ R dec P (extend g χ a) (extend g s b) =
          ∑ κ, ∏ c, f κ c (χ ∘ j c) (s ∘ j c) := by
  classical
  -- the labels on the manifold that a part gives
  let up : ∀ c, (Y c → R.Label) → P.bare.W → R.Label := fun c χ y =>
    if h : ∃ i : SideIndex P.graph c, cellSide P.graph c i.1 i.2.1 i.2.2.1
        (i.2.2.2.succAbove 0) (i.2.2.2.succAbove 1) = y then χ (side c h.choose)
    else J₀ (j c (side c (false, ⟨0, P.graph.size_pos c⟩, 0, 0)))
  let up' : ∀ c, (Y c → ℕ) → P.bare.W → ℕ := fun c s y =>
    if h : ∃ i : Bool × Fin (P.graph.size c) × Fin 4, cellMiddle P.graph c i.1 i.2.1 i.2.2 = y
    then s (mid c h.choose) else 0
  refine ⟨fun κ c χ s => partFactor hγ R dec P κ (up c χ) (up' c s) c, ?_, ?_, ?_⟩
  · intro κ c χ χ' s s' h h'
    refine partFactor_congr hγ R dec P κ c (fun b i m l => ?_) fun b i m => ?_
    · simp only [up]
      split <;> simp only [h]
    · simp only [up']
      split <;> simp only [h']
  · intro κ c χ s h h'
    refine ⟨up c χ, up' c s, fun b i m l => ?_, fun b i m => ?_, rfl⟩
    · have hex : ∃ i' : SideIndex P.graph c, cellSide P.graph c i'.1 i'.2.1 i'.2.2.1
          (i'.2.2.2.succAbove 0) (i'.2.2.2.succAbove 1) =
          cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1) := ⟨(b, i, m, l), rfl⟩
      simp only [up, dif_pos hex]
      exact h _ _ (hg ((hside c ..).trans (hex.choose_spec.trans (hside c b i m l).symm)))
    · have hex : ∃ i' : Bool × Fin (P.graph.size c) × Fin 4,
          cellMiddle P.graph c i'.1 i'.2.1 i'.2.2 = cellMiddle P.graph c b i m :=
        ⟨(b, i, m), rfl⟩
      simp only [up', dif_pos hex]
      exact h' _ _ (hg ((hmid c ..).trans (hex.choose_spec.trans (hmid c b i m).symm)))
  · intro χ s a b
    rw [sum_prod_partFactor]
    refine Finset.sum_congr rfl fun κ _ => Finset.prod_congr rfl fun c _ => ?_
    refine partFactor_congr hγ R dec P κ c (fun b' i m l => ?_) fun b' i m => ?_
    · have hex : ∃ i' : SideIndex P.graph c, cellSide P.graph c i'.1 i'.2.1 i'.2.2.1
          (i'.2.2.2.succAbove 0) (i'.2.2.2.succAbove 1) =
          cellSide P.graph c b' i m (l.succAbove 0) (l.succAbove 1) := ⟨(b', i, m, l), rfl⟩
      simp only [up, dif_pos hex, comp_apply]
      conv_lhs => rw [← hex.choose_spec, ← hside c]
      exact hg.extend_apply χ a _
    · have hex : ∃ i' : Bool × Fin (P.graph.size c) × Fin 4,
          cellMiddle P.graph c i'.1 i'.2.1 i'.2.2 = cellMiddle P.graph c b' i m :=
        ⟨(b', i, m), rfl⟩
      simp only [up', dif_pos hex, comp_apply]
      conv_lhs => rw [← hex.choose_spec, ← hmid c]
      exact hg.extend_apply s b _

end FurtherProofs.HQFTComparison

end
