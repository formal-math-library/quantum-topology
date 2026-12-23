/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.CircleCore.Scalars.UnitScalars
import Canon.Lemmas.CircleCore.States.CircleComparisons
import Canon.Lemmas.CircleCore.Uniqueness.Braided
import Canon.Lemmas.CircleCore.Uniqueness.Linear
import Canon.Lemmas.CircleCore.Uniqueness.Refine
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.HoPullback
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.MultiplesTransport

/-!
# The value at the bounding circle

Two complex linear braided categories that a framed theory assigns to the bounding circle are
equivalent: two strict models of the theory have a common refinement, both categories are values of
the refinement, and the values of one strict theory are equivalent. Conversely every category
equivalent to a value is a value. The category of double loops at the value at the point is one.

## Main results

* `AdditionalLemmas.CircleCore.isBraidedEquivalent_of_isCircleValue`: the value is unique.
* `HigherFusion.FusEmbedding.IsCircleValue.of_isBraidedEquivalent`: equivalent categories.
* `AdditionalLemmas.CircleCore.isCircleValue_imageTheory`: the category of double loops at the point is
  the value at the bounding circle.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open HigherFusion.FusEmbedding.IsCircleValue (IsLinear)
open FurtherTheory.FusionLoops.HigherFusion (IsUnitMultiple.conj IsUnitMultiple.map)
open AdditionalLemmas.Discs

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- A theory is determined by its image under an inclusion of targets. -/
theorem imageTheory_injective {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)
    [Mono ι] : Function.Injective (imageTheory ι) := fun _ _ h =>
  Subtype.ext (funext fun n => funext fun σ =>
    have : Mono ((ι.app σ.right.1).app σ.right.2) := inferInstance
    (cancel_mono ((ι.app σ.right.1).app σ.right.2)).1
      (congrFun (congrFun (congrArg Subtype.val h) n) σ))

/-- A levelwise weak equivalence is an equivalence on the 3-morphisms between given 1-morphisms. -/
theorem isEquivalence_map_twoHomImage {X Y : NUpleSimplicialSpace.{0} 3} {k : X ⟶ Y}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (h : ∀ K, IsWeakEquivalence (k.app K)) (sY : IsNFoldSegal Y) {x y : X.Obj}
    (f f' : (X.homSpace x y).Obj) : (hoCat.map (twoHomImage k f f')).IsEquivalence :=
  isEquivalence_hoCat_map_of_target _
    (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (kanComplex_homSpace_obj kX _ _)
      (kanComplex_homSpace_obj kY _ _) (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl kX kY h))
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj kX _ _) _ _)
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj kY _ _) _ _)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      ((sY.homSpace _ _).homSpace _ _))

variable {C Q R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj} {i : E.part ⟶ Q}
  {g : PBordFrGamma 3 3 ⟶ Q} {p : Q ⟶ R}

/-- The target of a strict model of a theory in the fully dualizable part is a symmetric monoidal
3-category. -/
theorem IsStrictModel.isSymmetricMonoidalComplete (h : IsStrictModel T i g) :
    IsSymmetricMonoidalComplete Q :=
  FurtherTheory.FusionLoops.CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise i
    (FurtherTheory.FusionLoops.HigherFusion.FusEmbedding.part_complete E) h.kanComplex
      h.weakEquivalence

variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B]

/-- Linear functors on the 2-morphisms of a target stay so after a change of the target. -/
theorem isLinear_restrict {x y : (Q.obj (1 : ℕ)).Obj} {f f' : ((Q.obj (1 : ℕ)).homSpace x y).Obj}
    {V : hoCat (((R.obj (1 : ℕ)).homSpace _ _).homSpace _ _) ⥤ B} (hV : IsLinear E (i ≫ p) V) :
    IsLinear E i (hoCat.map (twoHomImage (p.app (1 : ℕ)) f f') ⋙ V) := by
  intro z a φ s t η θ hφ hθ
  have e := hoCat.map_comp (closedTwoMap (i.app (0 : ℕ)) (i.app (1 : ℕ))
      (i.naturality (SegalGamma.unitHom (1 : ℕ))))
    (closedTwoMap (p.app (0 : ℕ)) (p.app (1 : ℕ)) (p.naturality (SegalGamma.unitHom (1 : ℕ))))
  rw [closedTwoMap_comp _ _ _ _ _ _ ((i ≫ p).naturality _)] at e
  have h := IsUnitMultiple.conj (IsUnitMultiple.map p hθ) (eqToIso (Functor.congr_obj e a))
  have e' := Functor.congr_hom e φ
  simp only [Functor.comp_map] at e'
  simp only [eqToIso.hom, eqToIso.inv] at h
  rw [← e'] at h
  exact hV z φ _ _ hφ h

variable [MonoidalCategory B] [BraidedCategory B] {B' : Type*} [Category* B'] [Preadditive B']
  [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B']

/-- A linear braided category that a strict model assigns to the circle is the value of every
refinement of the model. -/
theorem exists_linear_comparisons (h : IsStrictModel T i g) (h' : IsStrictModel T (i ≫ p) (g ≫ p))
    (S : (Fill g circle).Obj) {c : Comparisons (g ≫ p) B} (hc : IsLinear E (i ≫ p) c.functor) :
    ∃ d : Comparisons g B, IsLinear E i d.functor := by
  obtain ⟨d, V, hV, hd⟩ := exists_comparisons_of_comp p h.point
    (isEquivalence_map_twoHomImage (h.kanComplex _) (h'.kanComplex _)
      (h.isWeakEquivalence_app h' rfl (1 : ℕ)) (h'.isSymmetricMonoidalComplete.2 (1 : ℕ)).1) S c
        (P := IsLinear E (i ≫ p)) hc
  exact ⟨d, by rw [hd]; exact isLinear_restrict hV⟩

/-- Two linear values of one strict theory have multiples of states in common. -/
theorem exists_common_multiple (hQ : IsSymmetricMonoidalComplete Q) {c : Comparisons g B}
    (hc : IsLinear E i c.functor) {c' : Comparisons g B'} (hc' : IsLinear E i c'.functor)
    [(hoCat.map c.state).Full] (z : ℂ) {s t : hoCat (Fill g circle)} (η : s ⟶ t) :
    ∃ θ : s ⟶ t, c.value.map θ = z • c.value.map η ∧ c'.value.map θ = z • c'.value.map η := by
  obtain ⟨θ', a, φ, hφ, h⟩ := exists_isUnitMultiple_map E i hQ z ((hoCat.map c.state).map η)
  obtain ⟨θ, rfl⟩ := (hoCat.map c.state).map_surjective θ'
  refine ⟨θ, hc z φ _ _ hφ h, hc' z φ _ _ hφ ?_⟩
  exact strict_induction (n := 1) (X := Q.obj (1 : ℕ)) (W := Fill g circle) s.1
    (fun k => SSet.Subcomplex.ι _)
    (motive := fun {u v f f'} w => IsUnitMultiple ((hoCat.map (closedTwoMap (i.app (0 : ℕ))
      (i.app (1 : ℕ)) (i.naturality _))).map φ) ((hoCat.map w).map η) ((hoCat.map w).map θ))
    c'.state_app c.state_app h

/-- **The value at the bounding circle is unique**: two complex linear braided categories that a
theory assigns to the circle are equivalent. -/
theorem isBraidedEquivalent_of_isCircleValue [HasBinaryProducts B]
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (h : E.IsCircleValue F B)
    (h' : E.IsCircleValue F B') : TensorCat.IsBraidedEquivalent ℂ B B' := by
  obtain ⟨T, R, j, f, c, hT, hm, hc⟩ := h
  obtain ⟨T', R', j', f', c', rfl, hm', hc'⟩ := h'
  have : Mono E.partι := by
    simpa [NatTrans.mono_iff_mono_app, mono_iff_injective] using fun m K => (E.isPart.2.1.1 m K).1
  obtain rfl := imageTheory_injective E.partι hT
  obtain ⟨Q, i, g, p, p', hg, -, -, rfl, rfl, rfl, rfl⟩ := hm.exists_refinement hm'
  have hQ := hg.isSymmetricMonoidalComplete
  obtain ⟨S⟩ := DiscFamily.nonempty_states (f := g) hg.point hg.fibrant hQ.1
  obtain ⟨d, hd⟩ := exists_linear_comparisons hg hm S hc
  obtain ⟨d', hd'⟩ := exists_linear_comparisons hg hm' S hc'
  obtain ⟨H, _, _, ⟨e⟩⟩ := exists_braided hg.point hg.fibrant hQ.1 d d'
  have := d.isEquivalence
  have := d.isEquivalence_value hg.point hg.fibrant hQ.1 S
  have := d'.isEquivalence_value hg.point hg.fibrant hQ.1 S
  have := Functor.Full.of_comp_faithful (hoCat.map d.state) d.functor
  exact isBraidedEquivalent_of_map_smul (H := H)
    (map_smul_of_iso e fun z {_ _} η => exists_common_multiple hQ hd hd' z η)

/-- A braided category equivalent to a value at the bounding circle is a value there. -/
theorem _root_.HigherFusion.FusEmbedding.IsCircleValue.of_isBraidedEquivalent
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (h : E.IsCircleValue F B)
    (e : TensorCat.IsBraidedEquivalent ℂ B B') : E.IsCircleValue F B' := by
  obtain ⟨T, R, j, f, c, hT, hm, hc⟩ := h
  obtain ⟨H, _, ⟨_, _, -⟩, _⟩ := e
  exact ⟨T, R, j, f, c.comp H, hT, hm, fun z _ φ _ _ η θ hφ hθ =>
    (congrArg H.map (hc z φ η θ hφ hθ)).trans (H.map_smul _ _)⟩

variable (E) in
/-- **The value at the bounding circle is the category of double loops at the point**, for a theory
with values in the fully dualizable part. -/
theorem isCircleValue_imageTheory {y : (E.part.obj (1 : ℕ)).Obj}
    (hy : IsEquivalentObj (E.part.obj (1 : ℕ)) y
      ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T)) (hB : E.IsLoopCategory B y) :
    E.IsCircleValue (imageTheory E.partι T) B :=
  let ⟨R, j, f, c, h, hc⟩ := exists_comparisons_of_isLoopCategory E hy hB
  ⟨T, R, j, f, c, rfl, h, fun z _ φ _ _ η θ hφ hθ =>
    hc z η θ (isModelMultiple_iff.2 ⟨_, φ, hφ, hθ⟩)⟩

end AdditionalLemmas.CircleCore

end
