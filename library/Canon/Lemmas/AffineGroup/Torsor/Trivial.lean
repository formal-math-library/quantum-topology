/-
The trivial torsor over the base field and the maps out of it.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.RingTheory.HopfAlgebra.Points

/-!
# Maps out of the trivial torsor

A Hopf algebra `H` over a field `k` is a torsor algebra over `k`.  A map from it to a torsor over
`B` is a trivialisation of that torsor: the trivialisations are the points of the torsor over `B`,
and the group of `B`-points of `Spec H` permutes them simply transitively by translation on the
left, commuting with the action.

## Main definitions

* `HopfAlgebra.AffineTorsor.unit`: the torsor `Spec H` over `Spec k`.
* `HopfAlgebra.AffineTorsor.translateLeft`: translation of a trivialisation.

## Main results

* `HopfAlgebra.AffineTorsor.existsUnique_translateLeft_eq`: translation is simply transitive.
-/

noncomputable section

open Coalgebra TensorProduct WithConv RightComodule

universe u

namespace HopfAlgebra

section Points

variable {k H R S T : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The value of a moved point. -/
@[simp]
theorem coe_pointsMap (f : R →ₐ[k] S) (g : Points k H R) :
    (pointsMap k H f g : WithConv (H →ₐ[k] S)) =
      toConv (f.comp (g : WithConv (H →ₐ[k] R)).ofConv) :=
  rfl

/-- Moving points is functorial. -/
theorem pointsMap_pointsMap_apply (g : S →ₐ[k] T) (f : R →ₐ[k] S) (x : Points k H R) :
    pointsMap k H g (pointsMap k H f x) = pointsMap k H (g.comp f) x :=
  rfl

/-- The point of an algebra map is that map. -/
@[simp]
theorem Points.coe_ofAlgHom (f : H →ₐ[k] R) :
    (Points.ofAlgHom k H f : WithConv (H →ₐ[k] R)) = toConv f :=
  rfl

/-- The point of the algebra map of a point is that point. -/
theorem Points.ofAlgHom_ofConv (u : Points k H R) :
    Points.ofAlgHom k H (u : WithConv (H →ₐ[k] R)).ofConv = u :=
  Units.ext rfl

/-- Moving the point of an algebra map composes. -/
@[simp]
theorem pointsMap_ofAlgHom (g : R →ₐ[k] S) (f : H →ₐ[k] R) :
    pointsMap k H g (Points.ofAlgHom k H f) = Points.ofAlgHom k H (g.comp f) :=
  rfl

end Points

end HopfAlgebra

namespace RightComodule.IsAlgebraCoaction

variable {k H A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- An algebra map out of `H` intertwines the regular coaction when, as a point of the group, the
coaction moves it by the universal point. -/
theorem isEquivariant_self_iff (hP : P.IsAlgebraCoaction) (φ : H →ₐ[k] A) :
    (RightComodule.self k H).IsEquivariant P φ.toLinearMap ↔
      HopfAlgebra.Points.ofAlgHom k H (hP.algHom.comp φ) =
        HopfAlgebra.pointsMap k H Algebra.TensorProduct.includeLeft
            (HopfAlgebra.Points.ofAlgHom k H φ) *
          HopfAlgebra.Points.ofAlgHom k H Algebra.TensorProduct.includeRight := by
  have key : ∀ h : H, ((toConv ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).comp φ) *
      toConv Algebra.TensorProduct.includeRight).ofConv) h =
      φ.toLinearMap.rTensor H (comul h) := fun h ↦ by
    rw [AlgHom.convMul_apply]
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [Units.ext_iff, Units.val_mul, HopfAlgebra.pointsMap_ofAlgHom,
    HopfAlgebra.Points.coe_ofAlgHom, HopfAlgebra.Points.coe_ofAlgHom,
    HopfAlgebra.Points.coe_ofAlgHom]
  constructor
  · intro h
    refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
    rw [key]
    exact (h.apply x).symm
  · intro h
    refine LinearMap.ext fun x ↦ ?_
    have e := congrArg (fun u : WithConv (H →ₐ[k] A ⊗[k] H) ↦ u.ofConv x) h
    simp only [key] at e
    exact e.symm

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The regular coaction is by algebra maps. -/
theorem isAlgebraCoaction_regular : (RightComodule.self k H).IsAlgebraCoaction :=
  ⟨Bialgebra.comul_one, Bialgebra.comul_mul⟩

variable (k H) in
/-- A Hopf algebra is a torsor algebra over the ground field. -/
theorem isTorsor_regular : (isAlgebraCoaction_regular k H).IsTorsor k := by
  have hinv : (RightComodule.self k H).IsInvariantOver k := fun c ↦ by
    rw [mem_invariants]
    show comul (algebraMap k H c) = algebraMap k H c ⊗ₜ 1
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply]
  have : Nontrivial H := nontrivial_of_ne (1 : H) 0 fun h ↦ one_ne_zero <|
    (Bialgebra.counit_one (R := k) (A := H)).symm.trans ((congrArg _ h).trans (map_zero _))
  refine ⟨hinv, inferInstance, ?_⟩
  let L : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let Φ : H ⊗[k] H →ₐ[k] H ⊗[k] H := (isAlgebraCoaction_regular k H).relShear hinv
  let g : Points k H (H ⊗[k] H) :=
    (Points.ofAlgHom k H L)⁻¹ * Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  let Ψ : H ⊗[k] H →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.lift L (g : WithConv (H →ₐ[k] H ⊗[k] H)).ofConv fun _ _ ↦ Commute.all _ _
  have hΨR : Points.ofAlgHom k H (Ψ.comp Algebra.TensorProduct.includeRight) = g := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
    simp [Ψ, L]
  have hΨL : Ψ.comp L = L := AlgHom.ext fun x ↦ by simp [Ψ, L]
  have hΦL : Φ.comp L = L := AlgHom.ext fun x ↦ by
    simp [Φ, L, (isAlgebraCoaction_regular k H).coact_one]
  have hmul : Points.ofAlgHom k H (Φ.comp Algebra.TensorProduct.includeRight) =
      Points.ofAlgHom k H L * Points.ofAlgHom k H Algebra.TensorProduct.includeRight := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
    rw [Units.val_mul, Points.coe_ofAlgHom, Points.coe_ofAlgHom, Points.coe_ofAlgHom,
      AlgHom.convMul_apply]
    simp [Φ, L, RightComodule.self, ← Algebra.TensorProduct.one_def]
  have h₁ : Φ.comp Ψ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (by rw [AlgHom.comp_assoc, hΨL, hΦL, AlgHom.id_comp]) ?_
    have e : Points.ofAlgHom k H ((Φ.comp Ψ).comp Algebra.TensorProduct.includeRight) =
        Points.ofAlgHom k H Algebra.TensorProduct.includeRight := by
      rw [AlgHom.comp_assoc, ← pointsMap_ofAlgHom, hΨR, map_mul, map_inv, pointsMap_ofAlgHom,
        pointsMap_ofAlgHom, hΦL, hmul, inv_mul_cancel_left]
    exact congrArg (fun u : Points k H (H ⊗[k] H) ↦ (u : WithConv (H →ₐ[k] H ⊗[k] H)).ofConv) e
  have h₂ : Ψ.comp Φ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (by rw [AlgHom.comp_assoc, hΦL, hΨL, AlgHom.id_comp]) ?_
    have e : Points.ofAlgHom k H ((Ψ.comp Φ).comp Algebra.TensorProduct.includeRight) =
        Points.ofAlgHom k H Algebra.TensorProduct.includeRight := by
      rw [AlgHom.comp_assoc, ← pointsMap_ofAlgHom, hmul, map_mul, pointsMap_ofAlgHom,
        pointsMap_ofAlgHom, hΨL, hΨR, mul_inv_cancel_left]
    exact congrArg (fun u : Points k H (H ⊗[k] H) ↦ (u : WithConv (H →ₐ[k] H ⊗[k] H)).ofConv) e
  exact Function.bijective_iff_has_inverse.mpr
    ⟨Ψ, fun z ↦ DFunLike.congr_fun h₂ z, fun z ↦ DFunLike.congr_fun h₁ z⟩

namespace AffineTorsor

variable (k H) in
/-- The group as a torsor over the ground field. -/
abbrev unit : AffineTorsor k H k where
  A := H
  coaction := RightComodule.self k H
  isAlgebraCoaction := isAlgebraCoaction_regular k H
  isTorsor := isTorsor_regular k H

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The functions of the base inside those of a torsor. -/
abbrev baseMap (U : AffineTorsor k H B) : B →ₐ[k] U.A :=
  IsScalarTower.toAlgHom k B U.A

/-- The point of the group given by a trivialisation. -/
abbrev homPoint {U : AffineTorsor k H B} (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    Points k H U.A :=
  Points.ofAlgHom k H φ.toAlgHom

/-- Trivialisations with the same point are equal. -/
theorem homPoint_injective (U : AffineTorsor k H B) :
    Function.Injective (homPoint (U := U)) := fun _ _ h ↦
  Hom.ext (congrArg (fun u : Points k H U.A ↦ (u : WithConv (H →ₐ[k] U.A)).ofConv) h)

/-- The coaction moves the point of a trivialisation by the universal point. -/
theorem algHom_homPoint {U : AffineTorsor k H B} (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    pointsMap k H U.isAlgebraCoaction.algHom (homPoint φ) =
      pointsMap k H Algebra.TensorProduct.includeLeft (homPoint φ) *
        Points.ofAlgHom k H Algebra.TensorProduct.includeRight :=
  (U.isAlgebraCoaction.isEquivariant_self_iff φ.toAlgHom).mp φ.isEquivariant

/-- The coaction fixes the points of the base. -/
theorem algHom_pointsMap_baseMap (U : AffineTorsor k H B) (g : Points k H B) :
    pointsMap k H U.isAlgebraCoaction.algHom (pointsMap k H U.baseMap g) =
      pointsMap k H Algebra.TensorProduct.includeLeft (pointsMap k H U.baseMap g) := by
  rw [pointsMap_pointsMap_apply, pointsMap_pointsMap_apply]
  refine congrArg (fun f ↦ pointsMap k H f g) (AlgHom.ext fun b ↦ ?_)
  exact mem_invariants.mp (U.isTorsor.isInvariantOver b)

/-- Translation of a trivialisation by a point of the group over the base. -/
def translateLeft {U : AffineTorsor k H B} (g : Points k H B)
    (φ : Hom (Algebra.ofId k B) (unit k H) U) : Hom (Algebra.ofId k B) (unit k H) U where
  toAlgHom := ((pointsMap k H U.baseMap g * homPoint φ : Points k H U.A) :
    WithConv (H →ₐ[k] U.A)).ofConv
  isEquivariant := by
    rw [U.isAlgebraCoaction.isEquivariant_self_iff]
    rw [← pointsMap_ofAlgHom, Points.ofAlgHom_ofConv, map_mul, map_mul, algHom_homPoint,
      algHom_pointsMap_baseMap, mul_assoc]
  map_algebraMap c := (AlgHom.commutes _ c).trans (IsScalarTower.algebraMap_apply k B U.A c)

/-- The point of a translated trivialisation. -/
@[simp]
theorem homPoint_translateLeft {U : AffineTorsor k H B} (g : Points k H B)
    (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    homPoint (translateLeft g φ) = pointsMap k H U.baseMap g * homPoint φ :=
  Points.ofAlgHom_ofConv (pointsMap k H U.baseMap g * homPoint φ)

/-- Translation by the unit. -/
@[simp]
theorem translateLeft_one {U : AffineTorsor k H B} (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    translateLeft 1 φ = φ :=
  homPoint_injective U (by rw [homPoint_translateLeft, map_one, one_mul])

/-- Translations compose. -/
theorem translateLeft_translateLeft {U : AffineTorsor k H B} (g g' : Points k H B)
    (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    translateLeft g (translateLeft g' φ) = translateLeft (g * g') φ :=
  homPoint_injective U (by simp [mul_assoc])

/-- The functions on the base are among those of a torsor. -/
theorem injective_baseMap (U : AffineTorsor k H B) : Function.Injective U.baseMap :=
  haveI := U.isTorsor.faithfullyFlat
  fun _ _ h ↦ (FaithfulSMul.algebraMap_injective B U.A) h

/-- Any two trivialisations differ by exactly one translation. -/
theorem existsUnique_translateLeft_eq {U : AffineTorsor k H B}
    (φ ψ : Hom (Algebra.ofId k B) (unit k H) U) : ∃! g, translateLeft g φ = ψ := by
  set c : Points k H U.A := homPoint ψ * (homPoint φ)⁻¹ with hc
  have hfix : pointsMap k H U.isAlgebraCoaction.algHom c =
      pointsMap k H Algebra.TensorProduct.includeLeft c := by
    rw [hc, map_mul, map_inv, algHom_homPoint, algHom_homPoint, map_mul, map_inv, mul_inv_rev,
      mul_assoc, mul_inv_cancel_left]
  have hmem : ∀ x, (c : WithConv (H →ₐ[k] U.A)).ofConv x ∈ U.coaction.invariants := fun x ↦ by
    rw [mem_invariants]
    exact congrArg (fun u : Points k H (U.A ⊗[k] H) ↦
      (u : WithConv (H →ₐ[k] U.A ⊗[k] H)).ofConv x) hfix
  let e : B ≃ₐ[k] U.baseMap.range := AlgEquiv.ofInjective _ U.injective_baseMap
  let g₀ : H →ₐ[k] B := e.symm.toAlgHom.comp ((c : WithConv (H →ₐ[k] U.A)).ofConv.codRestrict
    U.baseMap.range fun x ↦ U.isTorsor.mem_range_algebraMap (hmem x))
  have hg₀ : pointsMap k H U.baseMap (Points.ofAlgHom k H g₀) = c := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
    exact congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨Points.ofAlgHom k H g₀, homPoint_injective U ?_, fun g' hg' ↦ ?_⟩
  · rw [homPoint_translateLeft, hg₀, hc, inv_mul_cancel_right]
  · have e' : pointsMap k H U.baseMap g' = c := by
      rw [hc, ← hg', homPoint_translateLeft, mul_inv_cancel_right]
    rw [← hg₀] at e'
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ U.injective_baseMap ?_))
    exact congrArg (fun u : Points k H U.A ↦ (u : WithConv (H →ₐ[k] U.A)).ofConv x) e'

end AffineTorsor

end HopfAlgebra
