/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightImage

/-!
# The rims are natural

The factor of a coupon does not depend on the finite set of degrees in which it is taken, so the
factors follow images of graphs.  Hence the weight follows images, is the product of the weights
of the two parts of a disjoint union and is one without a graph: the rims are natural.

## Main results

* `FurtherProofs.HQFTComparison.rimWeight_image`, `rimWeight_union`: the weights.
* `FurtherProofs.HQFTComparison.isNaturalRim_graphRim`: the rims are natural.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple

section Images

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P P' Q : Filling S φ} {i : P.bare.W → Q.bare.W} {j : P'.bare.W → Q.bare.W}

theorem arcImage_injective (F : P.GraphImage Q i) : Function.Injective (arcImage F) := by
  rintro ⟨c, l⟩ ⟨c', l'⟩ h
  obtain rfl := F.index_injective (congrArg Sigma.fst h)
  simpa [arcImage, Fin.ext_iff] using h

/-- The coupons of a disjoint union are those of the two parts. -/
theorem bijective_index (F : P.GraphImage Q i) (F' : P'.GraphImage Q j)
    (h : IsCompl (range F.index) (range F'.index)) : Bijective (Sum.elim F.index F'.index) := by
  refine ⟨Function.Injective.sumElim F.index_injective F'.index_injective fun a b e =>
    disjoint_left.1 h.disjoint (mem_range_self a) (e ▸ mem_range_self b), fun c => ?_⟩
  have hc : c ∈ range F.index ⊔ range F'.index := h.sup_eq_top.symm ▸ mem_univ c
  rcases hc with ⟨a, rfl⟩ | ⟨a, rfl⟩
  exacts [⟨.inl a, rfl⟩, ⟨.inr a, rfl⟩]

end Images

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)

variable {P P' Q : Filling (Crossing.structure' hγ.anchor cr) φ} {i : P.bare.W → Q.bare.W}
  {j : P'.bare.W → Q.bare.W}

open scoped Classical in
/-- The factor of an arc follows images of graphs. -/
theorem arcFactor_image (F : P.GraphImage Q i) (κ : Choices hγ R dec Q) (χ : Q.bare.W → R.Label)
    (a : P.graph.Arc) : arcFactor hγ R dec Q κ χ (arcImage F a) =
      arcFactor hγ R dec P (restrictChoices hγ R dec F κ) (χ ∘ i) a := by
  obtain ⟨h, h'⟩ := upperAt_restrictChoices hγ R dec F κ a
  rw [arcFactor, arcFactor]
  refine if_congr (and_congr ?_ ?_) (by rw [h, h']) rfl <;>
    rw [slitSide_image, comp_apply]
  exacts [by rw [h], by rw [h']]

theorem mem_couponDegrees (κ : Choices hγ R dec P) (χ : P.bare.W → R.Label)
    (c : Fin P.graph.coupons) :
    (∀ l, (P.colouring.inElem c l)⁻¹ ∈ couponDegrees hγ R dec P κ χ c) ∧
      ∀ b a m l l', (χ (cellSide P.graph c b a m l l')).1 ∈ couponDegrees hγ R dec P κ χ c := by
  classical
  refine ⟨fun l => ?_, fun b a m l l' => ?_⟩ <;>
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(b, a, m, l, l'), Finset.mem_univ _, rfl⟩)))

/-- The factor of a coupon follows images of graphs. -/
theorem couponFactor_image (F : P.GraphImage Q i) (κ : Choices hγ R dec Q)
    (χ : Q.bare.W → R.Label) (s : Q.bare.W → ℕ) (c : Fin P.graph.coupons) :
    couponFactor hγ R dec Q κ χ s (F.index c) =
      couponFactor hγ R dec P (restrictChoices hγ R dec F κ) (χ ∘ i) (s ∘ i) c := by
  classical
  set κ' := restrictChoices hγ R dec F κ
  set E := couponDegrees hγ R dec Q κ χ (F.index c) ∪ couponDegrees hγ R dec P κ' (χ ∘ i) c
  have hQ := slit_mem_couponDegrees hγ R dec Q κ χ (F.index c)
  have hP := slit_mem_couponDegrees hγ R dec P κ' (χ ∘ i) c
  have hE : ∀ a, (upperAt hγ R dec Q κ a).1 ∈ E ∧ (lowerAt hγ R dec Q κ a).1 ∈ E := fun a =>
    ⟨Finset.mem_union_left _ (hQ a).1, Finset.mem_union_left _ (hQ a).2⟩
  have hE' : ∀ a, (upperAt hγ R dec P κ' a).1 ∈ E ∧ (lowerAt hγ R dec P κ' a).1 ∈ E := fun a =>
    ⟨Finset.mem_union_right _ (hP a).1, Finset.mem_union_right _ (hP a).2⟩
  set j₀ := lowerIn hγ R dec Q κ E hE ⟨F.index c, 0, Q.graph.size_pos _⟩
  rw [couponFactor_eq hγ R dec κ E hE (F.index c)
      (fun a => Finset.mem_union_left _ ((mem_couponDegrees hγ R dec κ χ _).1 a)) χ s
      (fun b a m l l' _ => Finset.mem_union_left _
        ((mem_couponDegrees hγ R dec κ χ _).2 b a m l l')) j₀,
    couponFactor_eq hγ R dec κ' E hE' c
      (fun a => Finset.mem_union_right _ ((mem_couponDegrees hγ R dec κ' _ c).1 a)) (χ ∘ i) (s ∘ i)
      (fun b a m l l' _ => Finset.mem_union_right _
        ((mem_couponDegrees hγ R dec κ' _ c).2 b a m l l')) j₀,
    sheetCells_image F c false]
  exact congrArg (· * _) (couponPairing_image hγ R dec F κ E hE hE'
    (fun p => finLabel R E j₀ (χ p)) s c)

/-- **The weight follows images of graphs.** -/
theorem rimWeight_image (F : P.GraphImage Q i) (hF : Bijective F.index)
    (χ : Q.bare.W → R.Label) (s : Q.bare.W → ℕ) :
    rimWeight hγ R dec Q χ s = rimWeight hγ R dec P (χ ∘ i) (s ∘ i) := by
  classical
  let e : P.graph.Arc ≃ Q.graph.Arc := Equiv.ofBijective (arcImage F)
    ⟨arcImage_injective F, fun a => exists_arcImage F a (hF.2 a.1)⟩
  let f : Choices hγ R dec Q ≃ Choices hγ R dec P :=
    (Equiv.piCongrLeft (fun a => (arcSplit hγ R dec Q a).ι) e).symm.trans
      (Equiv.piCongrRight fun a => Equiv.cast (splitType_image hγ R dec F a))
  refine Fintype.sum_equiv f _ _ fun κ => ?_
  rw [show f κ = restrictChoices hγ R dec F κ from rfl]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← e.prod_comp]
    exact Finset.prod_congr rfl fun a _ => arcFactor_image hγ R dec F κ χ a
  · rw [← (Equiv.ofBijective F.index hF).prod_comp]
    exact Finset.prod_congr rfl fun c _ => couponFactor_image hγ R dec F κ χ s c

/-- **The weight of a disjoint union is the product of those of the parts.** -/
theorem rimWeight_union (F : P.GraphImage Q i) (F' : P'.GraphImage Q j)
    (h : IsCompl (range F.index) (range F'.index)) (χ : Q.bare.W → R.Label)
    (s : Q.bare.W → ℕ) :
    rimWeight hγ R dec Q χ s =
      rimWeight hγ R dec P (χ ∘ i) (s ∘ i) * rimWeight hγ R dec P' (χ ∘ j) (s ∘ j) := by
  classical
  obtain ⟨hinj, hsurj⟩ := bijective_index F F' h
  let e : P.graph.Arc ⊕ P'.graph.Arc ≃ Q.graph.Arc :=
    Equiv.ofBijective (Sum.elim (arcImage F) (arcImage F'))
      ⟨Function.Injective.sumElim (arcImage_injective F) (arcImage_injective F')
          fun a b ab => Sum.inl_ne_inr (hinj (congrArg Sigma.fst ab :
            Sum.elim F.index F'.index (.inl a.1) = Sum.elim F.index F'.index (.inr b.1))),
        fun a => by
          obtain ⟨c | c, hc⟩ := hsurj a.1
          · exact (exists_arcImage F a ⟨c, hc⟩).elim fun a' h' => ⟨.inl a', h'⟩
          · exact (exists_arcImage F' a ⟨c, hc⟩).elim fun a' h' => ⟨.inr a', h'⟩⟩
  let f : Choices hγ R dec Q ≃ Choices hγ R dec P × Choices hγ R dec P' :=
    (Equiv.piCongrLeft (fun a => (arcSplit hγ R dec Q a).ι) e).symm.trans
      ((Equiv.sumPiEquivProdPi fun a => (arcSplit hγ R dec Q (e a)).ι).trans
        (Equiv.prodCongr (Equiv.piCongrRight fun a => Equiv.cast (splitType_image hγ R dec F a))
          (Equiv.piCongrRight fun a => Equiv.cast (splitType_image hγ R dec F' a))))
  rw [rimWeight, rimWeight, rimWeight, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv f _ _ fun κ => ?_
  rw [show f κ = (restrictChoices hγ R dec F κ, restrictChoices hγ R dec F' κ) from rfl,
    ← e.prod_comp, ← (Equiv.ofBijective _ ⟨hinj, hsurj⟩).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_sum_type, mul_mul_mul_comm]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => arcFactor_image hγ R dec F κ χ a)
      (Finset.prod_congr rfl fun c _ => couponFactor_image hγ R dec F κ χ s c))
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => arcFactor_image hγ R dec F' κ χ a)
      (Finset.prod_congr rfl fun c _ => couponFactor_image hγ R dec F' κ χ s c))

variable [PathConnectedSpace X]

/-- **The rims are natural.** -/
theorem isNaturalRim_graphRim : IsNaturalRim (φ := φ) (graphRim hγ R dec) where
  image P Q i F _ _ hF :=
    ⟨rimImage_graphRim hγ R dec F,
      fun t => exists_face_eq_image hγ R dec F t (hF.2 _),
      rimWeight_image hγ R dec F hF⟩
  union P P' Q i j F F' _ _ _ _ _ h :=
    ⟨rimImage_graphRim hγ R dec F, rimImage_graphRim hγ R dec F',
      fun t => by
        obtain ⟨c | c, hc⟩ :=
          (bijective_index F F' h).2 ((Fintype.equivFin (RimIndex Q.graph)).symm t).1
        · exact .inl (exists_face_eq_image hγ R dec F t ⟨c, hc⟩)
        · exact .inr (exists_face_eq_image hγ R dec F' t ⟨c, hc⟩),
      rimWeight_union hγ R dec F F' h⟩
  weight_empty P hP χ s := by
    classical
    have : IsEmpty (Fin P.graph.coupons) := ⟨fun c => hP.false (P.graph.coupon c (0, 0, 0))⟩
    have : IsEmpty P.graph.Arc := ⟨fun a => isEmptyElim a.1⟩
    show rimWeight hγ R dec P χ s = 1
    simp [rimWeight]

end FurtherProofs.HQFTComparison

end
