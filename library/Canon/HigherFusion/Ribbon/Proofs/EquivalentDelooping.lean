import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.AlongPull
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.TruncationRigid
import Canon.Lemmas.HigherFusion.Ribbon.TruncationExists
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.FusionFieldTheory.Components.Basic
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Extensions with an equivalent delooping

An extension to rotated pictures can be read over any 2-monoidal Segal space with adjoints that is
levelwise weakly equivalent to its delooping.  The truncations are equivalent as braided categories
and the loops of the full turn correspond.

## Main definitions

* `HigherFusion.RotatedPictureExtension.replace`: the extension over the other delooping.

## Main results

* `HigherFusion.RotatedPictureExtension.map_endHom_heq`: the paths of the full turn correspond.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

/-- Morphisms of equal paths between equal objects. -/
theorem homOfPath_heq {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x x' y y' : X.Obj}
    {q q' : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (hx : x = x') (hy : y = y') (hq : q = q')
    {h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x)}
    {h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)}
    {h₀' : intervalVertex 0 ≫ q' = SSet.const (X.objZero x')}
    {h₁' : intervalVertex 1 ≫ q' = SSet.const (X.objZero y')} :
    HEq (hoCat.homOfPath q h₀ h₁) (hoCat.homOfPath q' h₀' h₁') := by
  subst hx hy hq
  rfl

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension) {T : NUpleSimplicialSpace.{0} 3} (φ : C.Y ⟶ T)
  (hφ : ∀ K, IsWeakEquivalence (φ.app K)) (hT : IsKMonoidal 2 0 T) (hA : HasAdjoints T)

/-- The extension over an equivalent delooping. -/
def replace : RotatedPictureExtension where
  Y := T
  isPresentation := ⟨hT.1.1, hT.2 1 rfl, T, 𝟙 T,
    isDwyerKanEquivalence_id_hom T, hT, hA⟩
  G := C.G
  kanComplex := C.kanComplex
  comparison := (coherentNat.postcomp _ (Functor.whiskerLeft BoxCell.toIndex.op φ)).app (op ⦋0⦌)
    C.comparison
  isWeakEquivalence_comparison J := FusionFieldTheory.component_postcomp _ _ J ▸
    (C.isWeakEquivalence_comparison J).comp (hφ _)

/-- A value of the comparison, mapped and read as an object of the truncation. -/
theorem squareObjects_replace (y : (C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0)))) _⦋0⦌) :
    (C.replace φ hφ hT hA).squareObjects.app (op ⦋0⦌) ((φ.app _).app (op ⦋0⦌) y) =
      objMap ((firstDirectionMap φ ⦋1⦌).app (op ⦋1⦌)) (C.squareObjects.app (op ⦋0⦌) y) :=
  (congrArg (fun g => g.app (op ⦋0⦌) y) (φ.naturality (eqToHom toIndex_squareBox.symm).op)).symm

/-- The object of a value is the image of its object. -/
theorem objectClass_replace (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    (C.replace φ hφ hT hA).objectClass a = (truncationMap φ).obj (C.objectClass a) :=
  congrArg hoCat.mk (C.squareObjects_replace φ hφ hT hA _)

/-- The paths of the full turn are the images of those of the extension. -/
theorem endPath_replace (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    C.endPath a v ≫ ((NUpleSimplicialSpace.curryMap ((firstDirectionMap φ ⦋1⦌).app
      (op ⦋1⦌))).app (op ⦋0⦌)).app (op (zeroIndex 0)) = (C.replace φ hφ hT hA).endPath a v := by
  let D := C.replace φ hφ hT hA
  let f : C.truncationSpace ⟶ D.truncationSpace := (firstDirectionMap φ ⦋1⦌).app (op ⦋1⦌)
  let z := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  have hs : C.squareObjects ≫ f.app _ = φ.app _ ≫ D.squareObjects :=
    φ.naturality (eqToHom toIndex_squareBox.symm).op
  have hz : C.truncationSpace.map z ≫ f.app _ = f.app _ ≫ D.truncationSpace.map z :=
    f.naturality z
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (C.squareObjects ≫ ·) hz).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.truncationSpace.map z) hs).trans (Category.assoc _ _ _)))))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.squareObjects ≫ D.truncationSpace.map z)
    (Category.assoc _ _ _))

/-- **The morphisms of the full turn correspond.** -/
theorem map_endHom_heq (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    HEq ((truncationMap φ).map (C.endHom a v)) ((C.replace φ hφ hT hA).endHom a v) := by
  obtain ⟨g₀, g₁, h⟩ := FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq
    ((firstDirectionMap φ ⦋1⦌).app (op ⦋1⦌)) (C.endPath a v) (C.intervalVertex_zero_endPath a v)
    (C.intervalVertex_one_endPath a v)
  exact (heq_of_eq h).trans (homOfPath_heq (C.squareObjects_replace φ hφ hT hA _).symm
    (C.squareObjects_replace φ hφ hT hA _).symm (C.endPath_replace φ hφ hT hA a v))

/-- **The truncations are equivalent as ribbon categories.** -/
theorem exists_fullTurnTwistComparisons_replace [MonoidalCategory (BraidedTruncation C.Y)]
    [BraidedCategory (BraidedTruncation C.Y)] [RigidCategory (BraidedTruncation C.Y)]
    {θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (hθ : TensorCat.IsRibbon θ)
    (B : C.FullTurnTwistComparisons θ) :
    ∃ (_ : MonoidalCategory (BraidedTruncation (C.replace φ hφ hT hA).Y))
      (_ : BraidedCategory (BraidedTruncation (C.replace φ hφ hT hA).Y))
      (_ : RigidCategory (BraidedTruncation (C.replace φ hφ hT hA).Y))
      (θ' : 𝟭 (BraidedTruncation (C.replace φ hφ hT hA).Y) ≅ 𝟭 _)
      (K : BraidedTruncation C.Y ⥤ BraidedTruncation (C.replace φ hφ hT hA).Y) (_ : K.Braided),
      Nonempty ((C.replace φ hφ hT hA).FullTurnTwistComparisons θ') ∧ K.IsEquivalence ∧
        TensorCat.IsRibbonFunctor K θ θ' := by
  let D := C.replace φ hφ hT hA
  obtain ⟨m, b, ⟨B'⟩⟩ := exists_braidedTruncationComparisons D.isPresentation.1
    D.isPresentation.2.1
  obtain ⟨r⟩ := nonempty_rigidCategory_braidedTruncation D.isPresentation.1 D.isPresentation.2.1
    hA B'
  let K : BraidedTruncation C.Y ⥤ BraidedTruncation D.Y := truncationMap φ
  obtain ⟨k⟩ : Nonempty K.Braided := nonempty_braided_truncationMap (Y' := D.Y) φ C.isPresentation.1
    C.isPresentation.2.1 B.braided B'
  have hK : K.IsEquivalence := BraidedDualizability.FFT.isEquivalence_hoCatMap _ (fun _ => hφ _)
    (fun _ => C.isPresentation.1.kanComplex_level _) (fun _ => hT.1.1.kanComplex_level _)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      ((C.isPresentation.1.curry_obj ⦋1⦌).curry_obj ⦋1⦌))
  obtain ⟨θ', h⟩ := TensorCat.exists_preservesTwist_of_isEquivalence K θ
  have aux : ∀ {x x' y y' : BraidedTruncation D.Y} (_ : x' = x) (_ : y' = y) {f g : x ⟶ y}
      {f' g' : x' ⟶ y'}, HEq f f' → HEq g g' → f ≫ θ'.hom.app y = g → f' ≫ θ'.hom.app y' = g' := by
    rintro _ _ _ _ rfl rfl f g _ _ ⟨⟩ ⟨⟩ h
    exact h
  refine ⟨m, b, r, θ', K, k, ⟨⟨B', fun a => ?_⟩⟩, hK, hθ, TensorCat.IsRibbon.map_of_essSurj K h hθ,
    h⟩
  exact aux (congrArg hoCat.mk (C.squareObjects_replace φ hφ hT hA _))
    (C.objectClass_replace φ hφ hT hA a) (C.map_endHom_heq φ hφ hT hA a 0)
    (C.map_endHom_heq φ hφ hT hA a 1) ((congrArg (_ ≫ ·) (h _).symm).trans
      ((K.map_comp _ _).symm.trans (congrArg K.map (B.twist_eq a))))

end RotatedPictureExtension

end HigherFusion

end
