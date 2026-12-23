import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Functorial
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunLine
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistMap
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunVolume
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPairing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackTwist
import Canon.Lemmas.Comodule.Biproduct

/-!
# The twist formula for a representation plus its contragredient

In characteristic zero the determinant of the bundle of `V ⊕ V^∨` is trivial on families of
`G`-bundles, so the natural twist isomorphisms give
`[D((V ⊕ V^∨) ⊗ θ)] [D(O)]^(2n) = [D(V ⊕ V^∨)] [D(θ)]^(2n)`
for a line bundle `θ` on the curve and `n = dim V`: the Weil pairing of a trivial bundle with `θ`
has trivial class.

## Main definitions

* `ClassicalLanglands.Bun.detDoubleIso`: the determinant of the bundle of `V ⊕ V^∨` is trivial.
* `ClassicalLanglands.Bun.IsTensorSquare`, `IsDetSquare`, `IsDetTensorSquare`: maps out of tensor
  products and determinants that commute with comparison maps.

## Main results

* `ClassicalLanglands.Bun.repClass_twist`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DetCohomology TensorProduct

namespace ClassicalLanglands.Bun

open Scheme.Modules (tensorPullback tensorMap unitPullback structureModule detMap detIso)
open CurveBridge (exists_frame_fin)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

section Det

variable [CharZero k]

/-- The volume trivialises the determinant of the bundle of `V ⊕ V^∨` twisted by the structure
sheaf. -/
def detDoubleIso (V : FDComod.{u, u} k H)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.det (twistedBundle (FDComod.prod V (FDComod.dual V)) (structureModule C.left) a)
        (Module.finrank k V + Module.finrank k V) ≅ structureModule (Total C.hom a.base) :=
  let bc := FDComod.prodBicone V (FDComod.dual V)
  detIso (twistUnitIso (FDComod.prod V (FDComod.dual V)) a) _ ≪≫
    @asIso _ _ _ _ (detVolumeMap (FDComod.dualEvalPairing V) (FDComod.pairTensor_dual V)
        bc.fst bc.snd a)
      (isIso_detVolumeMap (FDComod.dualEvalPairing V) (FDComod.pairTensor_dual V) bc.fst bc.snd
        (FDComod.bijective_dualEvalPairing V) bc.inl bc.inr bc.inl_fst bc.inl_snd bc.inr_fst
        bc.inr_snd
        (FDComod.hom_ext (FDComod.inl_comp_fst_add_inr_comp_snd V (FDComod.dual V))) a)

/-- The trivialisation of the determinant commutes with the comparison maps of families. -/
theorem detDoubleIso_natural (V : FDComod.{u, u} k H) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (detDoubleIso V b).hom ≫
        unitPullback (totalMap C.hom φ.base) =
      Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
        detMap (twistedBundleComparison (FDComod.prod V (FDComod.dual V))
          (structureModule C.left) φ) _ ≫
          (detDoubleIso V a).hom := by
  simp -implicitDefEqProofs only [detDoubleIso, Iso.trans_hom, Scheme.Modules.detIso_hom]
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (detVolumeMap_natural _ _ _ _ φ)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Scheme.Modules.detPullback_natural _ _ _)).trans ?_)
  rw [Category.assoc, ← Category.assoc (detMap _ _), ← Scheme.Modules.detMap_comp,
    twistUnitIso_natural, Scheme.Modules.detMap_comp, Category.assoc]
  rfl

end Det

section Twist

variable [CharZero k]

/-- The determinant goes to the twisted trivial line, compatibly with the comparisons. -/
theorem detDoubleIso_lineUnitIso_natural (V : FDComod.{u, u} k H) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
          (detDoubleIso V b ≪≫ lineUnitIso b).hom ≫
        twistedBundleComparison (trivialLineRep k H) (structureModule C.left) φ =
      Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
        detMap (twistedBundleComparison (FDComod.prod V (FDComod.dual V))
          (structureModule C.left) φ) _ ≫
          (detDoubleIso V a ≪≫ lineUnitIso a).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc, lineUnitIso_natural,
    ← Category.assoc, detDoubleIso_natural, Category.assoc, Category.assoc]

/-- The determinant drops out of the tensor product with a line, compatibly with the
comparisons. -/
theorem detDoubleIso_tensor_natural (V : FDComod.{u, u} k H) (θ : C.left.Modules) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
          (Scheme.Modules.tensorTrivLeftIso (detDoubleIso V b)
            (twistedBundle (trivialLineRep k H) θ b)).hom ≫
        twistedBundleComparison (trivialLineRep k H) θ φ =
      tensorPullback (totalMap C.hom φ.base) _ _ ≫
        tensorMap (Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
          detMap (twistedBundleComparison (FDComod.prod V (FDComod.dual V))
            (structureModule C.left) φ) _)
          (twistedBundleComparison (trivialLineRep k H) θ φ) ≫
          (Scheme.Modules.tensorTrivLeftIso (detDoubleIso V a)
            (twistedBundle (trivialLineRep k H) θ a)).hom :=
  Scheme.Modules.map_tensorTrivLeftIso _ _ _ _ _
    ((detDoubleIso_natural V φ).trans (Category.assoc _ _ _).symm)

end Twist

/-- Maps out of tensor products commute with the comparison maps along `q`. -/
structure IsTensorSquare {X Y : Scheme.{u}} (q : X ⟶ Y) {E L M : Y.Modules} {E' L' M' : X.Modules}
    (c : (Scheme.Modules.pullback q).obj E ⟶ E') (l : (Scheme.Modules.pullback q).obj L ⟶ L')
    (m : (Scheme.Modules.pullback q).obj M ⟶ M') (e : Scheme.Modules.tensorObj E L ≅ M)
    (e' : Scheme.Modules.tensorObj E' L' ≅ M') : Prop where
  w : (Scheme.Modules.pullback q).map e.hom ≫ m = tensorPullback q E L ≫ tensorMap c l ≫ e'.hom

/-- Maps out of determinants commute with the comparison maps along `q`. -/
structure IsDetSquare {X Y : Scheme.{u}} (q : X ⟶ Y) (r : ℕ) {E M : Y.Modules} {E' M' : X.Modules}
    (c : (Scheme.Modules.pullback q).obj E ⟶ E') (m : (Scheme.Modules.pullback q).obj M ⟶ M')
    (e : Scheme.Modules.det E r ≅ M) (e' : Scheme.Modules.det E' r ≅ M') : Prop where
  w : (Scheme.Modules.pullback q).map e.hom ≫ m =
    Scheme.Modules.detPullback q E r ≫ detMap c r ≫ e'.hom

/-- Maps out of tensor products with determinants commute with the comparison maps along `q`. -/
structure IsDetTensorSquare {X Y : Scheme.{u}} (q : X ⟶ Y) (r : ℕ) {E L M : Y.Modules}
    {E' L' M' : X.Modules} (c : (Scheme.Modules.pullback q).obj E ⟶ E')
    (l : (Scheme.Modules.pullback q).obj L ⟶ L') (m : (Scheme.Modules.pullback q).obj M ⟶ M')
    (e : Scheme.Modules.tensorObj (Scheme.Modules.det E r) L ≅ M)
    (e' : Scheme.Modules.tensorObj (Scheme.Modules.det E' r) L' ≅ M') : Prop where
  w : (Scheme.Modules.pullback q).map e.hom ≫ m = tensorPullback q _ L ≫
    tensorMap (Scheme.Modules.detPullback q E r ≫ detMap c r) l ≫ e'.hom

variable [IsSmoothProjectiveCurve C.hom]

/-- The twist formula for the classes of `V ⊕ V^∨` and the trivial line. -/
theorem repClass_twist [CharZero k] {O θ : C.left.Modules} (eO : O = structureModule C.left)
    (hO : O.IsVectorBundle) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) {τ}
    (hτ : IsNaturalTwist C.hom τ) (V : FDComod.{u, u} k H) :
    repClass C hθ.isVectorBundle (FDComod.prod V (FDComod.dual V)) *
        repClass C hO (FDComod.trivialRep (k := k) H k) ^ (2 * Module.finrank k V) =
      repClass C hO (FDComod.prod V (FDComod.dual V)) *
        repClass C hθ.isVectorBundle (FDComod.trivialRep (k := k) H k) ^
          (2 * Module.finrank k V) := by
  subst eO
  let W := FDComod.prod V (FDComod.dual V)
  let r := Module.finrank k V + Module.finrank k V
  have hW : Module.finrank k W = r :=
    (Module.finrank_prod (R := k) (M := V) (M' := Module.Dual k V)).trans
      (congrArg (Module.finrank k V + ·) Subspace.dual_finrank_eq)
  let E := repFamily W (C := C) hO
  let L := repFamily (trivialLineRep k H) (C := C) hθ.isVectorBundle
  have hline : ∀ y : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      ((Scheme.Modules.pullback (X := Total C.hom y.base)
        (pullback.fst C.hom y.base.hom)).obj θ).IsInvertible := fun y => by
    refine Scheme.Modules.IsInvertible.pullback
      (Scheme.Modules.isInvertible_of_frames fun x => ?_) _
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hθ x
    exact ⟨U, hx, e 0, by convert he using 1; funext i; rw [Subsingleton.elim i 0]⟩
  have hrank : ∀ y, Scheme.Modules.IsLocallyFreeOfRank r (E.obj y) := fun y =>
    ((congrArg (fun n => Scheme.Modules.IsLocallyFreeOfRank n _) hW).mp
      (isLocallyFreeOfRank_associatedBundle y W)).of_iso (twistUnitIso W y).symm
  let tensorIso := fun y => Scheme.Modules.tensorMapIso (twistUnitIso W y) (lineTwistIso θ y)
  let detLineIso := fun y : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) =>
    detDoubleIso V y ≪≫ lineUnitIso y
  let detTensorIso := fun y => Scheme.Modules.tensorTrivLeftIso (detDoubleIso V y) (L.obj y)
  have hP := StackFamily.detClass_mul_of_isNaturalTwist (detBaseChangeData C.hom) hτ
    (fun φ _ hE _ hβ => eq_detBaseChangeData_map φ hE hβ) r E L
    (repFamily W (C := C) hθ.isVectorBundle) (repFamily (trivialLineRep k H) (C := C) hO) L
    (repFamily (trivialLineRep k H) (C := C) hO) hrank
    (fun {a b} g => (hrank a).of_iso (E.map g).symm)
    (fun y => (hline y).of_iso (lineTwistIso θ y).symm)
    (fun y => (E.prop y).tensorObj (L.prop y))
    (fun y => (hrank y).isInvertible_det.isVectorBundle)
    (fun y => (hrank y).isInvertible_det.isVectorBundle.tensorObj (L.prop y))
    (fun y => Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule ⊤⟩)
    tensorIso detLineIso detTensorIso lineUnitIso
    -- The squares are compared by their sides, which the kernel does faster than by composites.
    (fun g => by
      have h := IsTensorSquare.mk (tensorTwistIso_natural W θ g)
      refine IsTensorSquare.w ?_
      exact h)
    (fun g => by
      have h := IsDetSquare.mk (detDoubleIso_lineUnitIso_natural V g)
      rw [Scheme.Modules.detIso_hom]
      refine IsDetSquare.w ?_
      exact h)
    (fun g => by
      have h := IsDetTensorSquare.mk (detDoubleIso_tensor_natural V θ g)
      rw [Scheme.Modules.detIso_hom]
      refine IsDetTensorSquare.w ?_
      exact h)
    (fun g => lineUnitIso_natural g)
  rw [two_mul]
  refine hP.trans ?_
  simp -implicitDefEqProofs [repClass, E, L, r, W]

end ClassicalLanglands.Bun
