import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBun

/-!
# Classes of determinants along induction from a Borel subgroup

On `Bun_B` with its induced bundles, the determinant class of a representation of `G` is that of
its restriction to `B`, and that of a representation of `B` trivial on the unipotent radical is
that of its restriction to the maximal torus.

## Main definitions

* `HopfAlgebra.BorelTorus.groupHom`, `HopfAlgebra.BorelTorus.borelHom`,
  `HopfAlgebra.BorelTorus.torusHom`: inverse image of classes along the three maps out of `Bun_B`.

## Main results

* `HopfAlgebra.BorelTorus.groupClass_eq_borelClass`,
  `HopfAlgebra.BorelTorus.borelClass_eq_torusHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DetCohomology TensorProduct

namespace HopfAlgebra.BorelTorus

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  (C : Over (Spec (CommRingCat.of k)))

/-- The homomorphism of classes along `Bun_B → Bun_T`. -/
def torusHom := Units.map
  (StackModule.IsoClass.pullback (π := Bun.toBase)
    (BunInduced.toBunTorus : BunInduced P C ⥤ Bun C P.torusGroup))

/-- The homomorphism of classes along `Bun_B → Bun_G`. -/
def groupHom :
    (StackModule.IsoClass (Bun.toBase : Bun C P.ambientGroup ⥤ _))ˣ →*
      (StackModule.IsoClass ((BunInduced.toBunTorus : BunInduced P C ⥤ _) ⋙ Bun.toBase))ˣ :=
  Units.map (StackModule.IsoClass.pullback (π := Bun.toBase)
    (BunInduced.toBunGroupOverTorus : BunInduced P C ⥤ _))

/-- The homomorphism of classes along the forgetful map. -/
def borelHom :
    (StackModule.IsoClass (Bun.toBase : Bun C P.borelGroup ⥤ _))ˣ →*
      (StackModule.IsoClass ((BunInduced.toBunTorus : BunInduced P C ⥤ _) ⋙ Bun.toBase))ˣ :=
  Units.map (StackModule.IsoClass.pullback (π := Bun.toBase)
    (BunInduced.toBorelOverTorus : BunInduced P C ⥤ _))

variable {C} in
/-- The inverse images to `Bun_B` of the classes of a constant line on `Bun_G` and on `Bun_T`
agree. -/
theorem groupHom_constClass {M : (Spec (CommRingCat.of k)).Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank 1 M) :
    groupHom P C (StackModule.constClass _ hM) = torusHom P C (StackModule.constClass _ hM) := by
  have hG : groupHom P C (StackModule.constClass _ hM) =
      StackModule.constClass ((BunInduced.toBunTorus : BunInduced P C ⥤ _) ⋙ Bun.toBase) hM :=
    StackModule.constClass_pullbackAlong hM BunInduced.toBunGroupOverTorus rfl
  have hT : torusHom P C (StackModule.constClass _ hM) =
      StackModule.constClass ((BunInduced.toBunTorus : BunInduced P C ⥤ _) ⋙ Bun.toBase) hM :=
    StackModule.constClass_pullbackAlong hM BunInduced.toBunTorus rfl
  exact hG.trans hT.symm

variable [IsSmoothProjectiveCurve C.hom] {L : C.left.Modules} (hL : L.IsVectorBundle)

/-- On `Bun_B` the class of a representation of `G` is that of its restriction to `B`. -/
theorem groupClass_eq_borelClass (V : FDComod.{u, u} k H) :
    groupHom P C (Bun.repClass C hL V) =
      borelHom P C (Bun.repClass C hL (BunInduced.borelRestrict V P)) := by
  refine ((Bun.repFamily V hL).detClass_pullback (detBaseChangeData C.hom)
    (BunInduced.toBunGroupOverTorus (P := P) (C := C))).symm.trans ?_
  refine Eq.trans ?_ ((Bun.repFamily (BunInduced.borelRestrict V P) hL).detClass_pullback
    (detBaseChangeData C.hom) (BunInduced.toBorelOverTorus (P := P) (C := C)))
  refine StackFamily.detClass_eq_of_square _ _ _ (BunInduced.groupBundleIso V L)
    fun {a b} f => ?_
  show Scheme.Modules.IsPullbackSquare _ _ _
    ((Bun.repFamily V hL).map (BunInduced.toBunGroupOverTorus.map f)).hom
    ((Bun.repFamily (BunInduced.borelRestrict V P) hL).map
      (BunInduced.toBorelOverTorus.map f)).hom
  rw [Bun.repFamily_map_hom, Bun.repFamily_map_hom]
  exact BunInduced.groupBundleIso_natural V L f

/-- On `Bun_B` the class of a representation of `B` trivial on the unipotent radical is that of
its restriction to `T`, for functions on `B` detected on `T × N`. -/
theorem borelClass_eq_torusHom (hP : Function.Injective P.torusRadical)
    (W : FDComod.{u, u} k (H ⧸ P.borel))
    (hW : ∀ w : W, P.radicalRestriction.toCoalgHom.toLinearMap.lTensor W (W.coact w) =
      w ⊗ₜ[k] 1) :
    borelHom P C (Bun.repClass C hL W) =
      torusHom P C (Bun.repClass C hL (W.restrict P.torusRestriction.toCoalgHom)) := by
  refine Eq.symm (((Bun.repFamily (W.restrict P.torusRestriction.toCoalgHom) hL).detClass_pullback
    (detBaseChangeData C.hom) (BunInduced.toBunTorus (P := P) (C := C))).symm.trans ?_)
  refine Eq.trans ?_ ((Bun.repFamily W hL).detClass_pullback
    (detBaseChangeData C.hom) (BunInduced.toBorelOverTorus (P := P) (C := C)))
  refine StackFamily.detClass_eq_of_square _ _ _ (BunInduced.torusBundleIso L W hW hP)
    fun {a b} f => ?_
  show Scheme.Modules.IsPullbackSquare _ _ _
    ((Bun.repFamily (W.restrict P.torusRestriction.toCoalgHom) hL).map
      (BunInduced.toBunTorus.map f)).hom
    ((Bun.repFamily W hL).map (BunInduced.toBorelOverTorus.map f)).hom
  rw [Bun.repFamily_map_hom, Bun.repFamily_map_hom]
  exact BunInduced.torusBundleIso_natural L W hW hP f

end HopfAlgebra.BorelTorus
