import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Naturality
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalInitial
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite

/-!
# The Yoneda lemma with its naturality

Let `j` be a Yoneda embedding of an infinity-category `C` in which the simplices with prescribed
vertices form small sets, and `χ` an identification of the twisted arrows of `C` with the values of
the representable presheaves.  The maps from `j c` to
`G` are then equivalent to the values `G c`, naturally in `c` and in `G`, by a map that agrees
with `χ` on the arrows of `C`.  At a fixed `c` the image of the identity is a universal arrow to
evaluation, hence an initial element of the values at `c`, and this determines the equivalence.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2; *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `InfinityFoundations.exists_isYonedaEvaluation_of_hasSmallSimplices`
* `InfinityFoundations.exists_isYonedaEvaluation`: the same for a small infinity-category.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}}

/-- The base change of classified fibrations is over the map of bases. -/
theorem classifiedFibration.baseChange_proj {B B' : SSet.{w + 1}} (G : B' ⟶ B)
    (F : B ⟶ kanComplexNerve.{w}) :
    classifiedFibration.baseChange G F ≫ classifiedFibration.proj F =
      classifiedFibration.proj (G ≫ F) ≫ G :=
  pullback.lift_fst _ _ _

variable [SSet.Quasicategory C] {j : C ⟶ presheaves.{w} C}

/-- **The Yoneda lemma with its naturality.**  For a Yoneda embedding `j` of an infinity-category
with few simplices on prescribed vertices and an identification `χ` of the twisted arrows with the
values of the representable presheaves there is a Yoneda evaluation, and it is an equivalence over
the base. -/
theorem exists_isYonedaEvaluation_of_hasSmallSimplices (hC : HasSmallSimplices.{w} C)
    (hj : IsYonedaEmbedding j)
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    (hχ : IsEquivalenceOver C.twistedDiagonal (classifiedFibration.proj (adjointFunctor j)) χ) :
    ∃ φ, IsYonedaEvaluation j χ φ ∧ IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation C)) φ := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (presheaves.{w} C) := inferInstance
  let π : altSlice (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
      kanComplexNerve.{w}) ⟶ kanComplexNerve.{w} := pointedSpacesProjection
  let q := classifiedFibration.proj (evaluation C)
  let e := χ ≫ classifiedFibration.baseChange (C.op ◁ j) (evaluation C)
  have hev : IsPullback (pullback.snd (evaluation C) π) q π (evaluation C) :=
    (IsPullback.of_hasPullback _ _).flip
  have hq : leftFibrations q :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hev
      (altSlice.leftFibrations_forget _)
  have he : e ≫ q = C.twistedDiagonal ≫ (C.op ◁ j) := by
    refine (Category.assoc χ _ _).trans ?_
    exact (congrArg (χ ≫ ·) (classifiedFibration.baseChange_proj _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hχ.1))
  suffices h : ∃ φ, IsEquivalenceOver (mapsFromRepresentables.proj j) q φ ∧
      AreNaturallyEquivalentOver q (mapsFromRepresentables.ofArrows j ≫ φ) e from
    let ⟨φ, h₁, h₂⟩ := h; ⟨φ, ⟨h₁.1, h₂⟩, h₁⟩
  refine TwistedArrow.exists_isEquivalenceOver_of_isStronglyInitial j hq e he fun c v hv ↦ ?_
  obtain ⟨hm, hi⟩ := isStronglyInitial_classified_target hj.1 hχ c
  obtain ⟨η, hη, hu⟩ := exists_universalArrow_evalAt_of_isStronglyInitial hm hi
    (hC.op.hasColimitsAlong_point c) fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ
  let a : presheaves.{w} C ⟶ C.op ⊗ presheaves.{w} C := lift (SSet.const c) (𝟙 _)
  have sq : IsPullback (pullback.fst q a ≫ pullback.snd (evaluation C) π) (pullback.snd q a) π
      (evalAt kanComplexNerve.{w} c) :=
    (IsPullback.of_hasPullback q a).paste_horiz hev
  -- the vertex lies over `j c`
  have hd : (pullback.snd q a).app _ v = j.app _ (opObjEquiv c) := by
    have h₁ : a.app _ ((pullback.snd q a).app _ v) =
        (C.op ◁ j).app _ (C.twistedDiagonal.app _ (TwistedArrow.idArrow (opObjEquiv c))) := by
      refine (congrArg (fun f : pullback q a ⟶ _ ↦ f.app _ v) pullback.condition.symm).trans ?_
      exact (congrArg (q.app _) hv).trans
        (congrArg (fun f : edgewiseSubdivision.obj C ⟶ _ ↦ f.app _ _) he)
    exact congrArg Prod.snd (h₁.trans (congrArg _ (TwistedArrow.twistedDiagonal_idArrow _)))
  obtain ⟨η', hη', hu'⟩ : ∃ η' : SSet.Edge kanComplexNerve.point
      ((evalAt kanComplexNerve.{w} c).app _ ((pullback.snd q a).app _ v)),
      η'.edge = η.edge ∧ IsUniversalArrow (evalAt kanComplexNerve.{w} c) η' :=
    hd.symm ▸ ⟨η, rfl, hu⟩
  refine isStronglyInitial_of_isUniversalArrow sq ?_ hu'
  -- the arrow at the vertex is that of the image of the identity
  have ht : (pullback.fst q a ≫ pullback.snd (evaluation C) π).app _ v =
      (χ ≫ pullback.snd _ _).app _ (TwistedArrow.idArrow (opObjEquiv c)) := by
    refine (congrArg ((pullback.snd (evaluation C) π).app _) hv).trans ?_
    have : classifiedFibration.baseChange (C.op ◁ j) (evaluation C) ≫
        pullback.snd (evaluation C) π = pullback.snd (adjointFunctor j) π :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact congrArg (fun f : edgewiseSubdivision.obj C ⟶ _ ↦ f.app _ _)
      (congrArg (χ ≫ ·) this)
  rw [hη', altSlice.family, lift_whiskerRight_assoc, SSet.const_comp, ht]
  exact ((SSet.yonedaEquiv.apply_symm_apply _).symm.trans (congrArg _ hη.symm)).trans
    (congrArg _ (altSliceUnder.edge_eq_eval _))

/-- The Yoneda lemma with its naturality for a small infinity-category. -/
theorem exists_isYonedaEvaluation [∀ n, Small.{w} (C.obj n)] (hj : IsYonedaEmbedding j)
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    (hχ : IsEquivalenceOver C.twistedDiagonal (classifiedFibration.proj (adjointFunctor j)) χ) :
    ∃ φ, IsYonedaEvaluation j χ φ ∧ IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation C)) φ :=
  exists_isYonedaEvaluation_of_hasSmallSimplices hasSmallSimplices_of_small hj hχ

end InfinityFoundations
