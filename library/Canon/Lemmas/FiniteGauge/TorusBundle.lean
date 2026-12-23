/-
Principal bundles over the three-dimensional torus: the value of the cochain of a bundle on the
cube, bundles with given transports along the coordinate loops, and an example of order 27.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.FiniteGauge.TorusAction
import Canon.Lemmas.Triangulation.LensSpace

/-!
# Principal bundles over the three-dimensional torus

The cube, cut into six simplices, is a fundamental cycle of the torus `ℝ³ / ℤ³`.  The cochain of
a principal bundle with a choice of a point in every fibre has on it the value
`∏ π, ω (g (π 0), g (π 1), g (π 2)) ^ sign π`, where `g j` is the transport of the bundle along
the `j`-th coordinate loop.  For a commutative group all triples `g` occur.  For the group
`(ℤ / 3)³`, the cocycle `ζ ^ (a₁ b₂ c₃)` and the three generators the value is `ζ`, a primitive
third root of unity.

## Main results

* `FiniteGauge.PrincipalBundleB.toMul_linearCombination_charCochain_cubeCycle`: the value on the
  cube.
* `FiniteGauge.PrincipalBundleB.exists_transport_coordLoop_eq`: a bundle with given transports
  along the coordinate loops.
* `FiniteGauge.isMulCocycle₃_toCircle_mul`, `FiniteGauge.prod_toCircle_mul_generators`: the
  example of order `27`.
-/

universe v

namespace FiniteGauge

open Manifold

namespace PrincipalBundleB

/-- **The value of the cochain of a bundle over the torus on the cube.**  For a principal bundle
over the torus `ℝ³ / ℤ³` and a choice of a point in every fibre, the value of the cochain of a
function `ω` of three group elements on the cube is the product, over the six orders `π` of the
three coordinate loops, of `ω` of the transports along the loops in the order `π`, with the sign
of `π` as exponent. -/
theorem toMul_linearCombination_charCochain_cubeCycle {Γ : Type v} [Group Γ]
    (P : PrincipalBundleB Γ (FlatTorus 3)) (S : ∀ p, P.proj ⁻¹' {p}) (ω : Γ → Γ → Γ → Circle) :
    Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) (FlatTorus.cubeCycle 3)) =
      ∏ π : Equiv.Perm (Fin 3),
        ω (P.transport S (FlatTorus.coordLoop (π 0))) (P.transport S (FlatTorus.coordLoop (π 1)))
          (P.transport S (FlatTorus.coordLoop (π 2))) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) :=
  (P.toPathTransport S).chainPhase_cochain₃_cubeCycle ω

/-- **Bundles over the torus with given transports.**  For three elements `g₀`, `g₁`, `g₂` of a
commutative group there are a principal bundle over the torus `ℝ³ / ℤ³` and a choice of a point
in every fibre for which the transports along the three coordinate loops are `g₀`, `g₁`,
`g₂`. -/
theorem exists_transport_coordLoop_eq {Γ : Type} [CommGroup Γ] (g : Fin 3 → Γ) :
    ∃ (P : PrincipalBundleB Γ (FlatTorus 3)) (S : ∀ p, P.proj ⁻¹' {p}),
      ∀ j, P.transport S (FlatTorus.coordLoop j) = g j := by
  have := FlatTorus.pathConnectedSpace 3
  have : LocallyPathConnectedSpace (FlatTorus 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)
  have hS : SemilocallySimplyConnected (FlatTorus 3) :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq (0 : FlatTorus 3)
    ((FlatTorus.homEquiv 3 Γ).symm fun j => (g j)⁻¹)
  obtain ⟨P, S, hP⟩ := PrincipalBundleB.exists_toPathTransport_eq hS τ
  refine ⟨P, S, fun j => ?_⟩
  have h1 := (PathTransport.eq_holonomyHom_iff τ _).1 hτ.symm (FlatTorus.coordLoop j)
  rw [← FlatTorus.homEquiv_apply, Equiv.apply_symm_apply] at h1
  rw [← P.toPathTransport_toFun, hP]
  exact inv_injective h1.symm

end PrincipalBundleB

/-- The function `ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` of three elements of the group `(ℤ / 3)³`, with
`ζ = exp (2 * π * I / 3)`, is a `3`-cocycle: it is additive in each argument. -/
theorem isMulCocycle₃_toCircle_mul :
    groupCohomology.IsMulCocycle₃B fun a b c : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) =>
      ZMod.toCircle (a.toAdd.1 * b.toAdd.2.1 * c.toAdd.2.2) := by
  intro a b c e
  simp only [toAdd_mul, ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- For the cocycle `ζ ^ (a₁ b₂ c₃)` of the group `(ℤ / 3)³` and its three generators, the
product over the six orders of the generators of the values of the cocycle, with the signs of
the orders as exponents, is `ζ`: only the identity contributes. -/
theorem prod_toCircle_mul_generators :
    ∏ π : Equiv.Perm (Fin 3),
      ZMod.toCircle ((if π 0 = 0 then 1 else 0 : ZMod 3) * (if π 1 = 1 then 1 else 0) *
        (if π 2 = 2 then 1 else 0)) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) =
      ZMod.toCircle (1 : ZMod 3) := by
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin 3))) (f : Equiv.Perm (Fin 3) → ZMod 3),
      ZMod.toCircle (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.toCircle (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  have e : (∏ π : Equiv.Perm (Fin 3),
      ZMod.toCircle ((if π 0 = 0 then 1 else 0 : ZMod 3) * (if π 1 = 1 then 1 else 0) *
        (if π 2 = 2 then 1 else 0)) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ)) =
      ZMod.toCircle (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        ((if π 0 = 0 then 1 else 0 : ZMod 3) * (if π 1 = 1 then 1 else 0) *
          (if π 2 = 2 then 1 else 0))) := by
    rw [hsum]
    refine Finset.prod_congr rfl fun π _ => ?_
    rw [AddChar.map_zsmul_eq_zpow]
  have e' : (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      ((if π 0 = 0 then 1 else 0 : ZMod 3) * (if π 1 = 1 then 1 else 0) *
        (if π 2 = 2 then 1 else 0))) = (1 : ZMod 3) := by
    decide +kernel
  rw [e, e']

end FiniteGauge
