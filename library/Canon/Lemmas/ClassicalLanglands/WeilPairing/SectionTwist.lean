import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.Twist
import Canon.Lemmas.ClassicalLanglands.WeilPairing.Section
import Canon.Lemmas.ClassicalLanglands.WeilPairing.SectionSequence

/-!
# The determinant of cohomology of a family twisted along a section

Let `E` be a family of line bundles on a smooth projective curve `X` over a stack, `s` a family of
points of `X` and `I` the family of the ideals of the sections. Then the determinant of cohomology
of `E` is that of `E ⊗ I` times the inverse image of `E` along the sections, by an isomorphism
natural in the points of the stack.

## Main statements

* `AlgebraicGeometry.DetCohomology.detClass_eq_twist_mul_fibre`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y) (M : Y.Modules) {I : Y.Modules} (ι : I ≅ idealModule i)

/-- The restriction of a module to the source of a map. -/
abbrev restrictHom : M ⟶ (pushforward i).obj ((pullback i).obj M) :=
  (pullbackPushforwardAdjunction i).homEquiv _ _ (𝟙 _)

variable {i}

/-- The map `M ⊗ I → M` for a module `I` isomorphic to the ideal sheaf of `i`. -/
def idealTwistHom : tensorObj M I ⟶ M :=
  tensorMap (𝟙 M) ι.hom ≫ twistHom i M

theorem idealTwistHom_comp_restrictHom : idealTwistHom M ι ≫ restrictHom i M = 0 := by
  refine (Category.assoc _ _ _).trans ((congrArg (tensorMap (𝟙 M) ι.hom ≫ ·) ?_).trans comp_zero)
  exact (congrArg (twistHom i M ≫ ·) ((pullbackPushforwardAdjunction i).homEquiv_id M)).trans
    (twistHom_comp_unit i M)

/-- The function on `Y` of a section of a module isomorphic to the ideal sheaf. -/
theorem idealTwistHom_tmul {U : Y.Opens} (m : Γ(M, U)) (a : Γ(I, U)) :
    (idealTwistHom M ι).app U (tmul m a) =
      (show Γ(Y, U) from (ι.hom ≫ idealModuleι i).app U a) • m :=
  (congrArg ((twistHom i M).app U)
    (ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) ι.hom m a)).trans
      (twistHom_tmul i M m (ι.hom.app U a))

/-- Maps of inverse images compatible with the inclusions of the ideal sheaves are compatible with
the maps `M ⊗ I → M`. -/
theorem map_idealTwistHom_comp {Z' Y' : Scheme.{u}} {i' : Z' ⟶ Y'} {M' I' : Y'.Modules}
    (ι' : I' ≅ idealModule i') (g : Y' ⟶ Y) (u : (pullback g).obj M ⟶ M')
    {v : (pullback g).obj I ⟶ I'} (hv : IsPullbackSquare g (ι.hom ≫ idealModuleι i)
      (ι'.hom ≫ idealModuleι i') v (unitPullback g)) :
    (pullback g).map (idealTwistHom M ι) ≫ u =
      (tensorPullback g M I ≫ tensorMap u v) ≫ idealTwistHom M' ι' := by
  refine pullback_tensor_hom_ext fun U m a => ?_
  have e : (ι'.hom ≫ idealModuleι i').app (g ⁻¹ᵁ U) (v.app _ (pullbackSec g I U a)) =
      g.app U (show Γ(Y, U) from (ι.hom ≫ idealModuleι i).app U a) :=
    congr(($hv).app (g ⁻¹ᵁ U) (pullbackSec g I U a)).symm.trans
      ((pullback_map_comp_pullbackSec g _ (unitPullback g) a).trans (unitPullback_pullbackSec g _))
  refine (pullback_map_comp_pullbackSec g _ u _).trans ?_
  rw [idealTwistHom_tmul, pullbackSec_smul, Hom.app_smul, ← e, comp_app_apply, comp_app_apply,
    tensorPullback_pullbackSec, ClassicalLanglands.CurveBridge.tensorMap_app_tmul]
  exact (idealTwistHom_tmul M' ι' _ _).symm

/-- The sequence `M ⊗ I → M → i_* i^* M`. -/
abbrev idealTwistSequence : ShortComplex Y.Modules :=
  ShortComplex.mk (idealTwistHom M ι) (restrictHom i M) (idealTwistHom_comp_restrictHom M ι)

/-- The sequence of the ideal sheaf is that of a module isomorphic to it. -/
def twistSequenceIso : idealTwistSequence M ι ≅ twistSequence i M :=
  ShortComplex.isoMk (S₁ := idealTwistSequence M ι) (S₂ := twistSequence i M)
    (tensorMapIso (Iso.refl M) ι) (Iso.refl M)
    (Iso.refl ((pushforward i).obj ((pullback i).obj M))) (by
      rw [tensorMapIso_hom]
      exact (Category.comp_id (idealTwistHom M ι)).symm)
    (by
      show 𝟙 M ≫ (pullbackPushforwardAdjunction i).unit.app M = restrictHom i M ≫ 𝟙 _
      rw [Category.comp_id, restrictHom, Adjunction.homEquiv_id]
      exact Category.id_comp _)

theorem shortExact_idealTwistSequence [IsClosedImmersion i] (hM : M.IsInvertible)
    (hI : (idealModule i).IsInvertible) : (idealTwistSequence M ι).ShortExact :=
  ShortComplex.shortExact_of_iso (twistSequenceIso M ι).symm (shortExact_twistSequence hM hI)

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology
open Scheme.Modules hiding pullback
open ClassicalLanglands.Picard

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f]

/-- Over affine opens of the base the sequence `M ⊗ I → M → i_* i^* M` is exact. -/
theorem isShortExact_cechMap_idealTwist {S : Over (Spec (.of k))} {i : S.left ⟶ Total f S}
    {M I : (Total f S).Modules} (hi : i ≫ pullback.snd f S.hom = 𝟙 _) (hM : M.IsInvertible)
    (hMI : (tensorObj M I).IsVectorBundle) (ι : I ≅ idealModule i) (V : S.left.affineOpens) :
    IsShortExact (cechMap V.1 (idealTwistHom M ι)) (cechMap V.1 (restrictHom i M)) := by
  have := isClosedImmersion_section hi
  have := hM.isQuasicoherent
  have := (hM.pullback i).isQuasicoherent
  have := hMI.isQuasicoherent
  have : ((Scheme.Modules.pushforward i).obj
    ((Scheme.Modules.pullback i).obj M)).IsQuasicoherent := isQuasicoherent_pushforward_obj i
  obtain ⟨C⟩ := nonempty_twoChartCover f
  exact isShortExact_cechMap
    (shortExact_idealTwistSequence M ι hM (isInvertible_idealModule_section hi)) V.2
    (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩) (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) C.sup_eq_top

variable {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}

/-- The comparison maps of the determinants of a family are the base change maps. -/
theorem BundleFamily.isDetBaseChangeTo_detModule (F : BundleFamily f π) {a b : Y} (g : a ⟶ b) :
    IsDetBaseChangeTo (π.map g) (F.obj b) (F.map g).hom
      ((F.detModule (detBaseChangeData f)).map g) :=
  ⟨F.map g, _, rfl, isDetBaseChange_curveBaseChange _ (F.prop b), rfl⟩

/-- **Twisting a family along a section.** For the ideals `I` of a family `s` of points of the
curve, the determinant of cohomology of a family `E` of line bundles is that of `E ⊗ I` times the
inverse image of `E` along `s`. -/
theorem detClass_eq_twist_mul_fibre (s : StackSection f π) (E I : BundleFamily f π)
    (hE : ∀ y, (E.obj y).IsInvertible) (hN : (s.fibre E).IsLineBundle)
    (ι : ∀ y, I.obj y ≅ idealModule (s.obj y))
    (hι : ∀ {a b : Y} (g : a ⟶ b), IsPullbackSquare (totalMap f (π.map g))
      ((ι b).hom ≫ idealModuleι (s.obj b)) ((ι a).hom ≫ idealModuleι (s.obj a)) (I.map g).hom
      (unitPullback (totalMap f (π.map g)))) :
    E.detClass (detBaseChangeData f) =
      (E.tensor I).detClass (detBaseChangeData f) * hN.class := by
  choose θ hθ using fun y => exists_sectionIso (s.comp_snd y)
    (idealTwistHom_comp_restrictHom (E.obj y) (ι y))
    (isShortExact_cechMap_idealTwist (s.comp_snd y) (hE y) ((E.tensor I).prop y) (ι y))
    (exists_resolution_curve ((E.tensor I).prop y)) ((hE y).pullback (s.obj y))
  refine StackModule.IsLineBundle.class_eq_mul (E.isLineBundle_detModule (detBaseChangeData f))
    ((E.tensor I).isLineBundle_detModule (detBaseChangeData f)) hN
    (StackModule.isoOfSquare
      (L := ((E.tensor I).detModule (detBaseChangeData f)).tensor (s.fibre E))
      (M := E.detModule (detBaseChangeData f)) θ fun {a b} g => ?_).symm
  have : (Scheme.Modules.pullback (totalMap f (π.map g))).PreservesZeroMorphisms := inferInstance
  have : IsIso (squareMap (s.comp_totalMap g).symm (E.map g).hom) := isIso_squareMap _ _
  exact sectionIso_baseChange (f := f) (S := π.obj b) (S' := π.obj a) (i := s.obj b) (i' := s.obj a)
    (a := idealTwistHom (E.obj b) (ι b)) (b := restrictHom (s.obj b) (E.obj b))
    (a' := idealTwistHom (E.obj a) (ι a)) (b' := restrictHom (s.obj a) (E.obj a))
    (isShortExact_cechMap_idealTwist (s.comp_snd b) (hE b) ((E.tensor I).prop b) (ι b))
    (exists_resolution_curve ((E.tensor I).prop b)) ((hE b).pullback (s.obj b)) (π.map g)
    (s.comp_snd a) (s.comp_totalMap g) (squareMap (s.comp_totalMap g).symm (E.map g).hom)
    ((E.tensor I).map g) (E.map g)
    (map_idealTwistHom_comp (E.obj b) (ι b) (ι a) (totalMap f (π.map g)) (E.map g).hom (hι g))
    (homEquiv_comp_pushSquareMap (s.comp_totalMap g).symm (E.map g).hom _ (s.comp_totalMap g)
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
    (isQuasiIso_pullback_curve ((E.tensor I).prop b) (π.map g))
    (isShortExact_cechMap_idealTwist (s.comp_snd a) (hE a) ((E.tensor I).prop a) (ι a))
    (hθ b) (hθ a) ((E.tensor I).isDetBaseChangeTo_detModule g) (E.isDetBaseChangeTo_detModule g)

end DetCohomology

end AlgebraicGeometry
