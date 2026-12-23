import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau.Core
import Canon.Models.VectFdCalabiYau

universe w v

namespace CalabiYauCoreSanity

open CategoryTheory Bicategory Limits VectFdCalabiYau

/-- The printed sentence on 1-morphisms (p. 18): a 1-cell of `CY` is a 1-morphism of the
bigroupoid exactly when its functor is an equivalence of categories.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem printed_oneMorphisms {K : Type w} [Field K] {C D : CalabiYauCat.{w, v} K} (F : C ⟶ D) :
    (equivalenceClass (CalabiYauCat.{w, v} K)).mem F ↔
      (CalabiYauCat.Hom.functor F).IsEquivalence :=
  CalabiYauCat.mem_equivalenceClass_iff F

/-- The printed sentence on 2-morphisms (p. 18), as existence only: between two 1-cells of the
bigroupoid there is a 2-cell exactly when their functors are naturally isomorphic.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem printed_twoMorphisms {K : Type w} [Field K]
    {C D : UnderlyingTwoGroupoid (CalabiYauCat.{w, v} K)} (F G : C ⟶ D) :
    Nonempty (F ⟶ G) ↔
      Nonempty (CalabiYauCat.Hom.functor F.of.1 ≅ CalabiYauCat.Hom.functor G.of.1) := by
  constructor
  · rintro ⟨α⟩
    exact ⟨{ hom := α.iso.hom.hom.toNatTrans
             inv := α.iso.inv.hom.toNatTrans
             hom_inv_id := congrArg (fun t => t.hom.toNatTrans) α.iso.hom_inv_id
             inv_hom_id := congrArg (fun t => t.hom.toNatTrans) α.iso.inv_hom_id }⟩
  · rintro ⟨e⟩
    exact ⟨⟨PredicateSubbicategory.isoMk
      (PredicateSubbicategory.isoMk (InducedBicategory.isoMk
        (Cat.Hom.isoMk (C := C.as.as.cat.carrier) (D := D.as.as.cat.carrier) e)))⟩⟩

/-- Every 1-morphism of the bigroupoid has a full underlying functor (an equivalence is full);
the standing definition asks only a quasi-inverse inside `CY`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem full_of_core {K : Type w} [Field K]
    {C D : UnderlyingTwoGroupoid (CalabiYauCat.{w, v} K)} (F : C ⟶ D) :
    (CalabiYauCat.Hom.functor F.of.1).Full := by
  have := CalabiYauCat.isEquivalence_of_mem_equivalenceClass F.of.2
  infer_instance

/-- The doubling functor `X ↦ X ⊞ X` is a Calabi–Yau functor from `Vect^fd_ℚ` with trace `2 tr`
to `Vect^fd_ℚ` with trace `tr`: `tr(f ⊞ f) = 2 tr(f)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18,
Definition 4.5.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem doubling_isCalabiYauFunctor :
    CalabiYauCategory.IsCalabiYauFunctor (vectFdScaled ℚ 2 two_ne_zero)
      (vectFdScaled ℚ 1 one_ne_zero) (doubling (vectFdScaled ℚ 1 one_ne_zero)) := by
  refine ⟨doubling_additive _, doubling_linear _, fun X f => ?_⟩
  rw [trace_doubling_map]
  change (1 : ℚ) • fdTrace X f + (1 : ℚ) • fdTrace X f = (2 : ℚ) • fdTrace X f
  rw [one_smul, two_smul]

/-- The doubling functor is no equivalence of categories: were it one, the line `ℚ` (trace of
its identity `1`) would be isomorphic to some `Y ⊞ Y`, whose identity has trace `2 dim Y`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem doubling_not_isEquivalence :
    ¬ (doubling (vectFdScaled ℚ 1 one_ne_zero)).IsEquivalence := by
  intro hE
  obtain ⟨_, _, htr⟩ := doubling_isCalabiYauFunctor
  let F := doubling (vectFdScaled ℚ 1 one_ne_zero)
  let L : FGModuleCat.{0} ℚ := fdUnit
  let Y : FGModuleCat.{0} ℚ := F.objPreimage L
  let e : F.obj Y ≅ L := F.objObjPreimageIso L
  have h1 := htr Y (𝟙 Y)
  have h2 : (vectFdScaled ℚ 1 one_ne_zero).trace (F.obj Y) (𝟙 (F.obj Y)) =
      (vectFdScaled ℚ 1 one_ne_zero).trace L (𝟙 L) := by
    rw [← e.hom_inv_id, CalabiYauCategory.trace_comp_comm, e.inv_hom_id]
  rw [F.map_id] at h1
  rw [h1, vectFdScaled_trace_id, vectFdScaled_trace_id] at h2
  have hL : Module.finrank ℚ L = 1 := by
    change Module.finrank ℚ (ULift.{0} ℚ) = 1
    simp
  rw [hL] at h2
  push_cast at h2
  have h3 : ((2 * Module.finrank ℚ Y : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
    push_cast
    linarith
  have h4 := Nat.cast_injective h3
  omega

/-- The doubling functor, a 1-cell of `CY`, is no 1-cell of the bigroupoid: a Calabi–Yau functor
need not be a 1-morphism.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem doublingCell_not_mem :
    ¬ (equivalenceClass (CalabiYauCat.{0, 0} ℚ)).mem
      (⟨InducedBicategory.mkHom (doubling (vectFdScaled ℚ 1 one_ne_zero)).toCatHom,
        doubling_isCalabiYauFunctor⟩ :
        (⟨vectFdScaled ℚ 2 two_ne_zero⟩ : CalabiYauCat.{0, 0} ℚ) ⟶
          ⟨vectFdScaled ℚ 1 one_ne_zero⟩) :=
  fun h => doubling_not_isEquivalence ((CalabiYauCat.mem_equivalenceClass_iff _).mp h)

/-- The identity functor of `Vect^fd_ℚ`, an equivalence of categories, is no Calabi–Yau functor
from the trace `tr` to the trace `2 tr` (on the line: `2 ≠ 1`), so an equivalence of the
underlying categories need not be a 1-morphism.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18,
Definition 4.5.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem id_not_isCalabiYauFunctor :
    ¬ CalabiYauCategory.IsCalabiYauFunctor (vectFdScaled ℚ 1 one_ne_zero)
      (vectFdScaled ℚ 2 two_ne_zero) (𝟭 (FGModuleCat.{0} ℚ)) := by
  rintro ⟨_, _, h⟩
  have h1 := h (fdUnit : FGModuleCat.{0} ℚ) (𝟙 _)
  change (vectFdScaled ℚ 2 two_ne_zero).trace fdUnit (𝟙 fdUnit) =
    (vectFdScaled ℚ 1 one_ne_zero).trace fdUnit (𝟙 fdUnit) at h1
  have hL : Module.finrank ℚ (fdUnit : FGModuleCat.{0} ℚ) = 1 := by
    change Module.finrank ℚ (ULift.{0} ℚ) = 1
    simp
  rw [vectFdScaled_trace_id, vectFdScaled_trace_id, hL] at h1
  norm_num at h1

/-- A concrete 1-cell of the bigroupoid through the comparison lemma: the identity functor of
`Vect^fd_ℚ` with trace `2 tr`, an equivalence, lies in `equivalenceClass (CalabiYauCat ℚ)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem id_mem_of_isEquivalence :
    (equivalenceClass (CalabiYauCat.{0, 0} ℚ)).mem
      (𝟙 (⟨vectFdScaled ℚ 2 two_ne_zero⟩ : CalabiYauCat.{0, 0} ℚ)) := by
  have : (CalabiYauCat.Hom.functor
      (𝟙 (⟨vectFdScaled ℚ 2 two_ne_zero⟩ : CalabiYauCat.{0, 0} ℚ))).IsEquivalence :=
    inferInstanceAs (𝟭 (FGModuleCat.{0} ℚ)).IsEquivalence
  exact CalabiYauCat.mem_equivalenceClass_of_isEquivalence _

/-- The quasi-inverse that Mathlib chooses for the identity functor of `Vect^fd_ℚ` (built by
choice of preimages, not literally the identity) preserves the trace `2 tr`: at `ℚ²` the trace
of the image of the identity is `2 · dim ℚ² = 4`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem inverse_trace_id_ratSq :
    (vectFdScaled ℚ 2 two_ne_zero).trace _
      ((𝟭 (FGModuleCat.{0} ℚ)).asEquivalence.inverse.map
        (𝟙 (FGModuleCat.of ℚ (ℚ × ℚ)))) = 4 := by
  obtain ⟨_, _, h⟩ := CalabiYauCategory.IsCalabiYauFunctor.inverse
    (C := vectFdScaled ℚ 2 two_ne_zero) (D := vectFdScaled ℚ 2 two_ne_zero)
    (𝟭 (FGModuleCat.{0} ℚ)).asEquivalence
    ⟨inferInstanceAs (𝟭 (FGModuleCat.{0} ℚ)).Additive,
      inferInstanceAs ((𝟭 (FGModuleCat.{0} ℚ)).Linear ℚ), fun _ _ => rfl⟩
  rw [h, vectFdScaled_trace_id]
  have h2 : Module.finrank ℚ (FGModuleCat.of ℚ (ℚ × ℚ)) = 2 := by
    change Module.finrank ℚ (ℚ × ℚ) = 2
    simp [Module.finrank_prod, Module.finrank_self]
  rw [h2]
  norm_num

end CalabiYauCoreSanity
