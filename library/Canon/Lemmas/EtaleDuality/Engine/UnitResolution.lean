import Canon.Lemmas.EtaleDuality.Engine.FlasqueSheaf
import Canon.Lemmas.EtaleDuality.Engine.UnitSheaf
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.RightResolution
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Acyclic

/-!
# A resolution of the sheaf of the maps to the units

Let `ℓ` be a prime that is invertible in `k`, and `κ` a finite ring of characteristic `ℓ`. The
additive maps from `κ` to the units have a resolution by sheaves with natural retractions on the
affine étale schemes over a scheme over `k`.

## Main definitions

* `EtaleDuality.affineResolution`: the resolution.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry StatementNotions.EtaleCohomology
open StatementNotions.WebsterWilliamson

noncomputable section

namespace EtaleDuality

open AffineEtale

variable {k : Type u} [CommRing k] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of k))

section Units

variable (J : UnitsResolution.{u, u} k)

/-- The units on an affine étale scheme in the first term of the resolution. -/
def unitHom (U : Z.AffineEtale) :
    Additive Γ(Spec (ring U), ⊤)ˣ →+ (J.X 0).obj ((functions π).obj (op U)) :=
  letI := functionAlgebra π U
  (J.ε (ring U)).comp
    (MonoidHom.toAdditive (Units.map ((Scheme.ΓSpecIso (ring U)).hom.hom : _ →* _)))

theorem unitHom_injective (U : Z.AffineEtale) : Function.Injective (unitHom π J U) := by
  let := functionAlgebra π U
  exact (J.ε_injective (ring U)).comp
    (Units.mapEquiv (Scheme.ΓSpecIso (ring U)).commRingCatIsoToRingEquiv.toMulEquiv).injective

theorem exists_unitHom_eq {U : Z.AffineEtale} (x : (J.X 0).obj ((functions π).obj (op U)))
    (hx : (J.differential 0).app _ x = 0) : ∃ a, unitHom π J U a = x := by
  let := functionAlgebra π U
  obtain ⟨a, ha⟩ := (J.d_eq_zero_iff (R := ring U) x).1 hx
  obtain ⟨b, hb⟩ := (Units.mapEquiv
    (Scheme.ΓSpecIso (ring U)).commRingCatIsoToRingEquiv.toMulEquiv).surjective a.toMul
  exact ⟨.ofMul b, (congrArg (J.ε (ring U)) (congrArg Additive.ofMul hb)).trans ha⟩

theorem differential_unitHom {U : Z.AffineEtale} (a : Additive Γ(Spec (ring U), ⊤)ˣ) :
    (J.differential 0).app _ (unitHom π J U a) = 0 := by
  let := functionAlgebra π U
  exact (J.d_eq_zero_iff (R := ring U) _).2 ⟨_, rfl⟩

variable {J} in
theorem unitHom_naturality {U V : Z.AffineEtale} (f : U ⟶ V) (a : Additive Γ(Spec (ring V), ⊤)ˣ) :
    (J.X 0).map ((functions π).map f.op) (unitHom π J V a) = unitHom π J U
      (MonoidHom.toAdditive (Units.map ((Spec.map (ringMap f)).appTop.hom : _ →* _)) a) := by
  let := functionAlgebra π U
  let := functionAlgebra π V
  refine (J.map_ε (functionMap π f) _).trans (congrArg (J.ε (ring U)) (Units.ext ?_))
  exact congr($(Scheme.ΓSpecIso_naturality (ringMap f)) a.toMul).symm

end Units

variable (κ : Type u) [CommRing κ] (J : UnitsResolution.{u, u} k)

/-- The maps to the units in the first term of the resolution. -/
def unitsToFlasque :
    (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).inverse.obj (unitSheaf κ Z) ⟶
      flasqueSheaf π κ J.toFlasqueComplex 0 :=
  ⟨{ app U := ModuleCat.ofHom (HomModule.map κ (unitHom π J U.unop))
     naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ HomModule.ext fun _ ↦
      (unitHom_naturality π f.unop _).symm) }⟩

instance : Mono (unitsToFlasque π κ J) :=
  mono_of_injective fun U _ _ h ↦ HomModule.ext fun a ↦ unitHom_injective π J U.unop
    (congrArg (fun z : HomModule κ ((J.X 0).obj ((functions π).obj U)) ↦ z a) h)

variable {ℓ : ℕ} [Fact ℓ.Prime] (hk : IsUnit (ℓ : k)) [Finite κ] [Algebra (ZMod ℓ) κ]

include hk in
/-- The resolution is exact in positive degrees. -/
theorem exact_flasqueDifferential_unitsResolution (n : ℕ) : (ShortComplex.mk _ _
    (flasqueDifferential_comp π κ J.toFlasqueComplex n)).Exact := by
  refine exact_flasqueDifferential (ℓ := ℓ) π J.toFlasqueComplex κ fun U B _ _ _ _ hB ↦ ?_
  have := hB.hasEtaleSections
  exact J.isTorsionAcyclic_of_hasEtaleSections (Fact.out : ℓ.Prime).ne_zero
    (by simpa using hk.map (algebraMap k B)) n

/-- The resolution of the maps to the units by sheaves with natural retractions. -/
def affineResolution : RightResolution
    ((Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).inverse.obj (unitSheaf κ Z)) where
  X n := flasqueSheaf π κ J.toFlasqueComplex n
  d n := flasqueDifferential π κ J.toFlasqueComplex n
  ι := unitsToFlasque π κ J
  ι_d := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    HomModule.ext fun _ ↦ differential_unitHom π J _)))
  d_d n := flasqueDifferential_comp π κ J.toFlasqueComplex n
  mono_ι := inferInstance
  exact_ι := exact_of_locally _ fun U x hx ↦ ⟨⊤, GrothendieckTopology.top_mem _ _, fun V f _ ↦ by
    let x' : HomModule κ ((J.X 0).obj ((functions π).obj (op U))) := x
    obtain ⟨y, hy⟩ := HomModule.exists_map_eq (unitHom_injective π J U) x' fun a ↦
      exists_unitHom_eq π J (x' a)
        (congrArg (fun z : HomModule κ ((J.X 1).obj ((functions π).obj (op U))) ↦ z a) hx)
    let M := (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{u} κ)).inverse.obj (unitSheaf κ Z)
    let y' : M.obj.obj (op U) := y
    exact ⟨M.obj.map f.op y', (ConcreteCategory.congr_hom ((unitsToFlasque π κ J).hom.naturality
      f.op) y').trans (congrArg ((flasqueSheaf π κ J.toFlasqueComplex 0).obj.map f.op) hy)⟩⟩
  exact_d := exact_flasqueDifferential_unitsResolution π κ J hk

end EtaleDuality
