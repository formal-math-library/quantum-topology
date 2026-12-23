import Canon.AlgebraicGeometry.IndCoh.ShiftedTangent
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace AlgebraicGeometry

namespace ShiftedSymmetricAlgebra

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- `Sym_R(M[-n]) → Sym_R(N[-n])` induced by a linear map `f : M → N` of coordinates.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
noncomputable def map (n : ℤ) (f : M →ₗ[R] N) :
    ShiftedSymmetricAlgebra R M n →ₐ[R] ShiftedSymmetricAlgebra R N n :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R ((ι R N n).comp f), by
    rintro _ _ (⟨m, m'⟩ | ⟨m, hm⟩)
    · have h := RingQuot.mkAlgHom_rel R (Rel.comm (R := R) (n := n) (f m) (f m'))
      rw [map_mul, map_zsmul, map_mul] at h
      simpa only [map_zsmul, map_mul, TensorAlgebra.lift_ι_apply, LinearMap.comp_apply, ι,
        AlgHom.toLinearMap_apply] using h
    · have h := RingQuot.mkAlgHom_rel R (Rel.sq (R := R) (f m) hm)
      rw [map_mul, map_zero] at h
      simpa only [map_mul, map_zero, TensorAlgebra.lift_ι_apply, LinearMap.comp_apply, ι,
        AlgHom.toLinearMap_apply] using h⟩

/-- The augmentation `Sym_R(M[-n]) → R`, every coordinate to `0` (the origin).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
noncomputable def augmentation (n : ℤ) : ShiftedSymmetricAlgebra R M n →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R 0, by
    rintro _ _ (⟨m, m'⟩ | ⟨m, -⟩) <;>
      simp only [map_mul, map_zsmul, TensorAlgebra.lift_ι_apply, LinearMap.zero_apply,
        mul_zero, smul_zero, map_zero]⟩

end ShiftedSymmetricAlgebra

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (v : A →ₐ[k] k)

/-- The Koszul model `T_vV[-1]` of the group DG scheme `G_{pt/V} = pt ×_V pt` at a point `v` of
`V = Spec A`, by its ring of functions `Sym(T_v^*V[1])` (`T_v^*V = 𝔪_v/𝔪_v²` in degree `-1`).
For `A` smooth at `v` (the source's `V` smooth) it is the ring of `pt ×^L_V pt`, `k ⊗^L_A k`; for
singular `A` it is not (e.g. `A = k[x]/(x²)`: `k ⊗^L_A k` is unbounded).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
abbrev PointSelfIntersection : Type u :=
  ShiftedSymmetricAlgebra k (RingHom.ker v).Cotangent (-1)

namespace PointSelfIntersection

/-- The coordinates `T_v^*V → 𝒪(G_{pt/V})`, of degree `-1`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
noncomputable abbrev coord : (RingHom.ker v).Cotangent →ₗ[k] PointSelfIntersection k A v :=
  ShiftedSymmetricAlgebra.ι k _ _

/-- The diagonal `Δ_pt : pt → G_{pt/V}`, the unit of the group, on functions: the augmentation.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
noncomputable def diagonal : PointSelfIntersection k A v →ₐ[k] k :=
  ShiftedSymmetricAlgebra.augmentation _

/-- The unit object `(Δ_pt)_*(k)` of `IndCoh(G_{pt/V})`: `k` as a module through `Δ_pt^*`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
noncomputable def unitObject : ModuleCat.{u} (PointSelfIntersection k A v) :=
  (ModuleCat.restrictScalars (diagonal k A v).toRingHom).obj (ModuleCat.of k k)

/-- The group law `mult : G × G → G` on functions, `𝒪(T_vV[-1]) → 𝒪((T_vV ⊕ T_vV)[-1])`, the
diagonal `φ ↦ (φ, φ)` on coordinates (`φ(x + y) = φ(x) + φ(y)`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.1, unnumbered.
Catalogue: rt-con-group-dg-scheme-g-pt-v-diagonal-map-unit-object. -/
noncomputable def mul : PointSelfIntersection k A v →ₐ[k]
    ShiftedSymmetricAlgebra k ((RingHom.ker v).Cotangent × (RingHom.ker v).Cotangent) (-1) :=
  ShiftedSymmetricAlgebra.map (-1) (LinearMap.prod LinearMap.id LinearMap.id)

end PointSelfIntersection

namespace AffineGroupScheme

variable (H : Type u) [CommRing H]

/-- `T^IndCoh(G/pt)` for `G = Spec H`: the left-invariant derivations `D` (`Δ ∘ D = (1 ⊗ D) ∘ Δ`),
a Lie subalgebra of `Der_k(H)`; `D ↦ ε ∘ D` identifies it with `D^Serre(T^*(G)) = (𝔪_e/𝔪_e²)^*`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §G.1.3, unnumbered.
Catalogue: rt-con-indcoh-lie-algebra-t-indcoh. -/
def indCohTangent [Bialgebra k H] : LieSubalgebra k (Derivation k H H) where
  carrier := {D | ∀ x, Coalgebra.comul (R := k) (D x) =
    (D : H →ₗ[k] H).lTensor H (Coalgebra.comul x)}
  add_mem' {D₁ D₂} h₁ h₂ x := by
    simp only [Derivation.coe_add_linearMap, LinearMap.lTensor_add,
      Derivation.add_apply, map_add, LinearMap.add_apply, h₁ x, h₂ x]
  zero_mem' x := by
    simp only [Derivation.coe_zero_linearMap, LinearMap.lTensor_zero,
      Derivation.zero_apply, map_zero, LinearMap.zero_apply]
  smul_mem' c D h x := by
    simp only [Derivation.coe_smul_linearMap, LinearMap.lTensor_smul,
      Derivation.smul_apply, map_smul, LinearMap.smul_apply, h x]
  lie_mem' {D₁ D₂} h₁ h₂ x := by
    rw [Derivation.commutator_coe_linear_map, LieRing.of_associative_ring_bracket,
      LinearMap.lTensor_sub, LinearMap.lTensor_mul, LinearMap.lTensor_mul,
      Derivation.commutator_apply, map_sub, h₁, h₂, h₂, h₁]
    simp only [LinearMap.sub_apply, Module.End.mul_apply]

variable [HopfAlgebra k H]

/-- The conjugation coaction `f ↦ Σ f₍₁₎ S(f₍₃₎) ⊗ f₍₂₎` of `G` on `𝒪(G)`,
`ρ(f)(g, h) = f(g h g⁻¹)`: a left coaction, `(Δ ⊗ 1) ∘ ρ = (1 ⊗ ρ) ∘ ρ`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.2.1, unnumbered.
Catalogue: rt-con-dg-stack-pt-pt. -/
noncomputable def conjCoaction : H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)).rTensor H ∘ₗ
    (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H H).toLinearMap.lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
    (Coalgebra.comul (R := k) (A := H)).rTensor H ∘ₗ Coalgebra.comul

/-- The DG stack `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ = ǧ[-1]/Ǧ` (`Ǧ = Spec H`, `ǧ^* = 𝔪_e/𝔪_e²`): a coaction of
`H` on `𝒪(ǧ[-1]) = Sym(ǧ^*[1])`, counital and coassociative (a left comodule), coadjoint on
coordinates: for `x ∈ 𝔪_e` and `y ∈ H ⊗ 𝔪_e` with image the conjugation coaction
`Σ x₍₁₎ S(x₍₃₎) ⊗ x₍₂₎` of `x` (`h ↦ g h g⁻¹`), `[x] ↦ y mod H ⊗ 𝔪_e²`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.2.1, unnumbered.
Catalogue: rt-con-dg-stack-pt-pt. -/
structure AdjointSelfIntersection where
  /-- `Ǧ × ǧ[-1] → ǧ[-1]` on functions. -/
  coact : PointSelfIntersection k H (Bialgebra.counitAlgHom k H) →ₐ[k]
    H ⊗[k] PointSelfIntersection k H (Bialgebra.counitAlgHom k H)
  coact_counit : (Coalgebra.counit (R := k) (A := H)).rTensor _ ∘ₗ coact.toLinearMap =
    (TensorProduct.lid k _).symm.toLinearMap
  coact_coassoc : (TensorProduct.assoc k H H _).toLinearMap ∘ₗ
      (Coalgebra.comul (R := k) (A := H)).rTensor _ ∘ₗ coact.toLinearMap =
    coact.toLinearMap.lTensor H ∘ₗ coact.toLinearMap
  coact_coord (x : RingHom.ker (Bialgebra.counitAlgHom k H))
    (y : H ⊗[k] RingHom.ker (Bialgebra.counitAlgHom k H))
    (hy : ((RingHom.ker (Bialgebra.counitAlgHom k H)).subtype.restrictScalars k).lTensor H y =
      conjCoaction k H x) :
    coact (PointSelfIntersection.coord k H _ ((RingHom.ker _).toCotangent x)) =
      (PointSelfIntersection.coord k H _ ∘ₗ
        (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent.restrictScalars k).lTensor H y

end AffineGroupScheme

end AlgebraicGeometry
