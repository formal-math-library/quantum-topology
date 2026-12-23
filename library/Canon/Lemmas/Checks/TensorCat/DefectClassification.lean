/-
Surface defects up to invertible bimodule categories are not classified by bimodule categories.
-/
import Canon.Lemmas.Checks.TensorCat.DefectBimodules
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular
import Canon.Lemmas.TensorCat.SurfaceDefects.DualDefect
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecGBimoduleEnd
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.SphericalFusion

/-!
# The classification of surface defects needs monoidal equivalences

Surface defects between the theories of two Drinfeld centres are classified by bimodule categories
when two of them count as equivalent by a monoidal equivalence of their fusion categories.  With any
invertible bimodule category allowed in its place all defects become equivalent.  But for a
nontrivial finite abelian group `G`, such as the group with two elements, the `G`-graded vector
spaces have two bimodule categories to the vector spaces: the vector spaces, and themselves.

## Main results

* `Checks.DefectClassification.isIdentified`: an invertible bimodule category identifies any two
  surface defects.
* `Checks.DefectClassification.exists_isIdentified_not_isEquivalent`: the duals of two bimodule
  categories that are not equivalent are identified by an invertible bimodule category.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FurtherTheory groupCohomology

namespace Checks.DefectClassification

section Identified

variable {k : Type w} [Field k] {X : Type*} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalCategory X] [BraidedCategory X] {Y : Type*} [Category.{v} Y] [Preadditive Y]
  [Linear k Y] [MonoidalCategory Y] [BraidedCategory Y]

/-- An invertible bimodule category `M` over their fusion categories identifies two surface defects:
acting on it through the trivialisation of the one from the left is acting through that of the other
from the right. -/
def IsIdentified (S T : SurfaceDefect.{w, v, v} k X Y) : Prop :=
  ∃ (M : FinBimodCat k S.wall T.wall) (N : FinBimodCat k T.wall S.wall),
    Nonempty (FinBimodCat.Composite M N (FinBimodCat.regular S.wall)) ∧
    Nonempty (FinBimodCat.Composite N M (FinBimodCat.regular T.wall)) ∧
    ∃ e : S.functor ⋙ M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
        T.functor ⋙ M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat,
      NatTrans.IsMonoidal e.hom

/-- **Any two surface defects are identified by an invertible bimodule category.** -/
theorem isIdentified [IsAlgClosed k] [CharZero k] (S T : SurfaceDefect.{w, v, v} k X Y) :
    IsIdentified S T :=
  DefectBimodules.exists_invertible_identification S T

end Identified

/-- The small copy of a symmetric fusion category has a spherical structure. -/
theorem exists_isSphericalFusion {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)
    [IsFusion k C.carrier] [SymmetricCategory C.carrier] :
    ∃ (_ : RigidCategory (smallTensorCat C).carrier)
      (_ : PivotalCategoryB (smallTensorCat C).carrier),
      IsSphericalFusion k (smallTensorCat C).carrier := by
  have := CentreAutoequivalence.isFusion_smallTensorCat (C := C)
  let E := (smallUp C).asEquivalence
  let _ : E.functor.Monoidal := (inferInstance : (smallUp C).Monoidal)
  let _ := E.inverseMonoidal
  let _ : SymmetricCategory (smallTensorCat C).carrier :=
    SymmetricCategory.ofFullyFaithful E.inverse
  let _ := IsMultitensor.rigidCategory k (smallTensorCat C).carrier
  have h := isRibbon_refl_of_symmetric (C := (smallTensorCat C).carrier)
  let _ := twistPivotal _ h.1
  exact ⟨inferInstance, inferInstance,
    { leftTrace_eq_rightTrace := (isSpherical_twistPivotal h).leftTrace_eq_rightTrace }⟩

variable (k : Type) [Field k] (G : Type) [CommGroup G] [Finite G]

/-- The `G`-graded vector spaces. -/
abbrev graded : FinTensorCat.{0, 0, 1} k :=
  FinTensorCat.vecG k (1 : mulCocycles₃ G kˣ)

/-- The vector spaces as a bimodule category from the `G`-graded vector spaces to themselves. -/
abbrev forgetful :
    FinBimodCat k (smallTensorCat (graded k G)) (smallTensorCat (FinTensorCat.vect k)) :=
  smallBimodCat (VecG.forgetBimodule k G)

/-- The `G`-graded vector spaces as a bimodule category from themselves to the vector spaces. -/
abbrev regular :
    FinBimodCat k (smallTensorCat (graded k G)) (smallTensorCat (FinTensorCat.vect k)) :=
  smallBimodCat (FusionFieldTheory.regularVect (graded k G))

variable {k} in
/-- There is a nonzero map between any two nonzero vector spaces. -/
theorem exists_hom_ne_zero {V W : FGModuleCat.{0} k} (hV : ¬ IsZero V) (hW : ¬ IsZero W) :
    ∃ f : V ⟶ W, f ≠ 0 := by
  have key : ∀ {U : FGModuleCat.{0} k}, ¬ IsZero U → ∃ u : U, u ≠ 0 := fun {U} hU => by
    by_contra! h
    exact hU ((IsZero.iff_id_eq_zero U).2 (FGModuleCat.hom_ext (LinearMap.ext h)))
  obtain ⟨v, hv⟩ := key hV
  obtain ⟨w, hw⟩ := key hW
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  exact ⟨FGModuleCat.ofHom (φ.smulRight w), fun h =>
    smul_ne_zero hφ hw (congrArg (fun f : V ⟶ W => f.hom.hom v) h)⟩

/-- The bimodule category of vector spaces is indecomposable. -/
theorem isIndecomposable_forgetful : (forgetful k G).IsIndecomposable := by
  let U := smallBimodUp (VecG.forgetBimodule k G)
  refine ⟨⟨U.obj (𝟙_ (FGModuleCat.{0} k)), fun h => ?_⟩, fun P Q _ _ _ _ _ hPQ _ => ?_⟩
  · exact one_ne_zero (congrArg (fun f : 𝟙_ (FGModuleCat.{0} k) ⟶ 𝟙_ (FGModuleCat.{0} k) =>
      f.hom.hom (1 : k)) (congrArg ULift.down ((IsZero.iff_id_eq_zero _).1 h)))
  · by_contra! h
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h
    obtain ⟨f, hf⟩ := exists_hom_ne_zero (V := ULift.down p) (W := ULift.down q)
      (fun h => hp' (U.map_isZero h)) fun h => hq' (U.map_isZero h)
    exact hf (congrArg ULift.down (hPQ p q hp hq ⟨f⟩))

/-- The bimodule category of graded vector spaces is indecomposable. -/
theorem isIndecomposable_regular : (regular k G).IsIndecomposable := by
  have : IsFusion k (graded k G).carrier := VecG.isFusion
  have := CentreAutoequivalence.isFusion_smallTensorCat (C := graded k G)
  have h : IsIndecomposableAction (smallTensorCat (graded k G)).carrier
    (smallTensorCat (graded k G)).carrier := isIndecomposableAction_regular k _
  exact ⟨h.1, fun P Q hP _ hQ _ => h.2 P Q hP hQ⟩

variable {G} in
omit [Finite G] in
/-- The vector spaces are not equivalent to those graded by a nontrivial group. -/
theorem not_isEquivalence [Nontrivial G]
    (E : FGModuleCat.{0} k ⥤ VecG k (1 : mulCocycles₃ G kˣ)) : ¬ E.IsEquivalence := fun _ => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let e (a : G) := E.objObjPreimageIso (VecG.single k _ a)
  have h (a : G) : ¬ IsZero (E.objPreimage (VecG.single k _ a)) := fun h =>
    Simple.not_isZero (VecG.single k _ a) ((E.map_isZero h).of_iso (e a).symm)
  obtain ⟨f, hf⟩ := exists_hom_ne_zero (h 1) (h g)
  refine hf (E.map_injective ?_)
  rw [E.map_zero, ← cancel_mono (e g).hom, ← cancel_epi (e 1).inv]
  exact (VecG.single_hom_eq_zero hg.symm _).trans (VecG.single_hom_eq_zero hg.symm _).symm

/-- The two bimodule categories are not equivalent. -/
theorem not_isEquivalent [Nontrivial G] : ¬ (forgetful k G).IsEquivalent (regular k G) := by
  rintro ⟨F, hF⟩
  let U := smallBimodUp (FusionFieldTheory.regularVect (graded k G))
  let V := smallBimodUp (VecG.forgetBimodule k G)
  let E := F.toFunctor ⋙ U.inv
  have : E.IsEquivalence := Functor.isEquivalence_trans F.toFunctor U.inv
  have h := Functor.isEquivalence_trans V E
  exact not_isEquivalence k (V ⋙ E) h

/-- The trivial braiding of graded vector spaces is symmetric. -/
@[instance_reducible]
def symmetric : SymmetricCategory (graded k G).carrier :=
  let _ : BraidedCategory (graded k G).carrier := inferInstanceAs
    (BraidedCategory (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))))
  { symmetry X Y := (VecG.centralize_iff (ζ := (1 : mulAbelianCocycles₃ G kˣ)) X Y).2
      fun _ _ => by simp }

/-- **With any invertible bimodule category allowed the classification of surface defects fails.**
The `G`-graded vector spaces and the vector spaces are spherical fusion categories.  They have two
indecomposable semisimple bimodule categories `M` and `N` that are not equivalent, with duals that
are identified by an invertible bimodule category. -/
theorem exists_isIdentified_not_isEquivalent [IsAlgClosed k] [CharZero k] [Nontrivial G] :
    ∃ A B : FinTensorCat.{0, 1, 1} k,
      (∃ (_ : RigidCategory A.carrier) (_ : PivotalCategoryB A.carrier),
        IsSphericalFusion k A.carrier) ∧
      (∃ (_ : RigidCategory B.carrier) (_ : PivotalCategoryB B.carrier),
        IsSphericalFusion k B.carrier) ∧
      ∃ (M N : FinBimodCat k A B)
        (S T : SurfaceDefect.{0, 1, 1} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier)),
        IsSemisimple M.carrier ∧ M.IsIndecomposable ∧ IsSemisimple N.carrier ∧
          N.IsIndecomposable ∧ S.IsDualOf M ∧ T.IsDualOf N ∧ IsIdentified S T ∧
            ¬ M.IsEquivalent N := by
  have : IsFusion k (graded k G).carrier := VecG.isFusion
  have := CentreAutoequivalence.isFusion_smallTensorCat (C := graded k G)
  have : IsFusion k (FinTensorCat.vect k).carrier := fgModuleCat_isFusion
  have := CentreAutoequivalence.isFusion_smallTensorCat (C := FinTensorCat.vect k)
  have h₁ : IsSemisimple (forgetful k G).carrier :=
    inferInstanceAs (IsSemisimple (smallTensorCat (FinTensorCat.vect k)).carrier)
  have h₂ : IsSemisimple (regular k G).carrier :=
    inferInstanceAs (IsSemisimple (smallTensorCat (graded k G)).carrier)
  obtain ⟨S, hS⟩ := (isIndecomposable_forgetful k G).exists_isDualOf
  obtain ⟨T, hT⟩ := (isIndecomposable_regular k G).exists_isDualOf
  let _ := symmetric k G
  let _ : SymmetricCategory (FinTensorCat.vect k).carrier :=
    inferInstanceAs (SymmetricCategory (FGModuleCat.{0} k))
  exact ⟨_, _, exists_isSphericalFusion (graded k G),
    exists_isSphericalFusion (FinTensorCat.vect k), _, _, S, T, h₁, isIndecomposable_forgetful k G,
    h₂, isIndecomposable_regular k G, hS, hT, isIdentified S T, not_isEquivalent k G⟩

end Checks.DefectClassification
