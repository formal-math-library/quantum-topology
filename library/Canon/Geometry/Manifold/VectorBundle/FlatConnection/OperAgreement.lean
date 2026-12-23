import Canon.Geometry.Manifold.VectorBundle.FlatConnection.Basic
import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [Module.Invertible A (Derivation R A A)]

/-- Over a curve, a Koszul connection is the same as a `ModuleConnection` of `Oper.Basic`
(rt-def-gl-n-oper): `R`-linearity of `∇_ξ` is forced by the Leibniz rule.
See more: Frenkel, Langlands correspondence for loop groups, Equation (1.2-1), p. 26.
Catalogue: rt-def-flat-connection. -/
def KoszulConnection.equivModuleConnection :
    KoszulConnection R A M ≃ ModuleConnection R A M where
  toFun K :=
    { toFun := fun ξ m => K.toLinearMap ξ m
      add_left := fun ξ η m => by rw [map_add, LinearMap.add_apply]
      smul_left := fun a ξ m => by rw [map_smul, LinearMap.smul_apply]
      add_right := fun ξ m m' => map_add _ m m'
      leibniz := K.leibniz }
  invFun C :=
    { toLinearMap :=
        { toFun := fun ξ =>
            { toFun := C.toFun ξ
              map_add' := C.add_right ξ
              map_smul' := fun r m => by
                rw [RingHom.id_apply, ← algebraMap_smul A r m, C.leibniz,
                  Derivation.map_algebraMap, zero_smul, add_zero, algebraMap_smul] }
          map_add' := fun ξ η => LinearMap.ext fun m => C.add_left ξ η m
          map_smul' := fun a ξ => LinearMap.ext fun m => C.smul_left a ξ m }
      leibniz := C.leibniz }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a curve, a `z`-splitting of an Atiyah anchor is the same as an `HConnection` of
`Oper.Basic` (rt-def-connection-g-torsor, rt-def-h-oper-h-connection): one carrier.
See more: Donagi–Pantev, Langlands duality for Hitchin systems, §2, unnumbered, p. 13.
Catalogue: rt-def-lambda-connection. -/
def AtiyahSplitting.equivHConnection {L : Type*} [AddCommGroup L] [Module A L]
    (σ : L →ₗ[A] Derivation R A A) (z : R) :
    AtiyahSplitting σ z ≃ HConnection σ z where
  toFun s :=
    { toLinearMap := s.toLinearMap
      anchor_comp := LinearMap.ext fun ξ => by
        rw [LinearMap.comp_apply, s.anchor_apply, LinearMap.smul_apply, LinearMap.id_apply,
          algebraMap_smul] }
  invFun h :=
    { toLinearMap := h.toLinearMap
      anchor_apply := fun ξ => by
        rw [← LinearMap.comp_apply, h.anchor_comp, LinearMap.smul_apply, LinearMap.id_apply,
          algebraMap_smul] }
  left_inv _ := rfl
  right_inv _ := rfl
