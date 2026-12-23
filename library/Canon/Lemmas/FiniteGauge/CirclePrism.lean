/-
The transgression of a cocycle of degree two along the circle, for a commutative group.
-/
import Canon.Lemmas.FiniteGauge.BundleAut
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.FiniteGauge.CircleInvariant
import Canon.Lemmas.FiniteGauge.CircleLoop

/-!
# The transgression of a cocycle of degree two along the circle

Let `h` be the transport of a bundle once around the circle `ℝ / ℤ` and `g` a constant gauge
transformation that commutes with the transports. The prism cochain of a function `α` of two
group elements has on the fundamental cycle the value `α (g, h) / α (h, g)`.  For a commutative
group every `g` gives an automorphism of the bundle, so the line bundle of the cocycle is
degenerate at the bundles with `α (g, h) ≠ α (h, g)` for some `g`.

## Main results

* `PathTransport.chainPhase_prism_cubeCycle_one`: the value of the prism cochain on the circle.
* `FiniteGauge.bundleLineFunctor.exists_flatCircle_map_ne_id`: a bundle over the circle with an
  automorphism that moves its line.
* `FiniteGauge.kleinCocycle`: a cocycle of degree two of the Klein group that is not symmetric.
-/

open AlgebraicTopology CategoryTheory Simplicial SingularSimplex groupCohomology

noncomputable section

namespace PathTransport

open Manifold Manifold.FlatTorus

variable {G : Type*} [Group G]

/-- **Transgression to the circle**: the prism cochain of a function `α` of two group elements
and a constant gauge transformation `g` has on the fundamental cycle of the circle the value
`α (g, g⁻¹ h g) / α (h, g)`, where `h` is the transport once around the circle. -/
theorem chainPhase_prism_cubeCycle_one (τ : PathTransport (FlatTorus 1) G)
    (α : (Fin 2 → G) → Circle) (g : G) :
    FiniteGauge.chainPhase (τ.prism α fun _ => g) (cubeCycle 1) =
      α ![g, g⁻¹ * τ.toFun (coordLoop 0) * g] / α ![τ.toFun (coordLoop 0), g] := by
  set s := affineSimplex (projMap 1) (cubeVertex (1 : Equiv.Perm (Fin 1))) with hs
  have he : τ.edgeValue s 0 1 = τ.toFun (coordLoop 0) :=
    τ.edgeValue_affineSimplex_cubeVertex 1 0
  have h0 : τ.prismLabel (fun _ => g) s 0 = ![g, g⁻¹ * τ.toFun (coordLoop 0) * g] := by
    funext k
    fin_cases k <;> simp [prismLabel, Fin.predAbove, ← he]
  have h1 : τ.prismLabel (fun _ => g) s 1 = ![τ.toFun (coordLoop 0), g] := by
    funext k
    fin_cases k <;> simp [prismLabel, Fin.predAbove, ← he]
  unfold FiniteGauge.chainPhase cubeCycle
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), map_zsmul, Equiv.Perm.sign_one,
    Units.val_one, one_smul, affineChain, Finsupp.linearCombination_single, one_smul, prism,
    Fin.sum_univ_two, ← hs, h0, h1]
  simp [div_eq_mul_inv]

end PathTransport

namespace FiniteGauge

open BordismB Manifold Manifold.FlatTorus

universe v

variable {Γ : Type v} [CommGroup Γ]

/-- A constant gauge transformation fixes every path transport in a commutative group. -/
theorem gauge_const_eq_self {X : Type} [TopologicalSpace X] (τ : PathTransport X Γ) (g : Γ) :
    τ.gauge (fun _ => g) = τ :=
  PathTransport.ext' fun {x y} γ => by
    rw [PathTransport.gauge_toFun, inv_mul_cancel_comm]

namespace bundleLineFunctor

variable {α : (Fin 2 → Γ) → Circle} (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α)

include hα in
/-- Over the circle a bundle with transport `h` once around has, for every `g`, an automorphism
that multiplies its line by a scalar other than one when `α (g, h) ≠ α (h, g)`. -/
theorem exists_hom_map_ne_id (Q : PrincipalBundleB Γ flatCircle.carrier)
    (S : ∀ x, Q.proj ⁻¹' {x}) (g : Γ)
    (hne : α ![g, (Q.toPathTransport S).toFun (coordLoop (0 : Fin 1))] ≠
      α ![(Q.toPathTransport S).toFun (coordLoop (0 : Fin 1)), g]) :
    ∃ φ : Q ⟶ Q, (bundleLineFunctor α hα flatCircle).map φ ≠
      𝟙 ((bundleLineFunctor α hα flatCircle).obj Q) := by
  have : LocallyPathConnectedSpace flatCircle.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) flatCircle.carrier
  obtain ⟨a, ha⟩ := Q.exists_aut_gaugeDiff_mapPoints_eq S (fun _ => g)
    (gauge_const_eq_self _ g)
  refine ⟨a.hom, fun h => hne ?_⟩
  let y : FundamentalCycle flatCircle := ⟨cubeCycle 1, isFundamentalCycle_cubeCycle 0⟩
  obtain ⟨l, hl⟩ := nerveBundleLine.exists_apply_eq_of (hα := hα) (Q := Q) S y 1
  have h1 := congrArg (fun e : nerveBundleLine α hα Q ≃ₗᵢ[ℂ] nerveBundleLine α hα Q =>
    e l (a.hom.mapPoints S) y) h
  replace h1 : l ((inv a.hom).mapPoints (a.hom.mapPoints S)) y = l (a.hom.mapPoints S) y := h1
  rw [PrincipalBundleB.mapPoints_inv_mapPoints a.hom S, nerveBundleLine.apply_points l S
    (a.hom.mapPoints S) y, hl, ha, mul_one] at h1
  have h2 : FiniteGauge.chainPhase ((Q.toPathTransport S).prism α fun _ => g) (cubeCycle 1) = 1 :=
    Circle.ext (h1.symm.trans Circle.coe_one.symm)
  have h3 := (PathTransport.chainPhase_prism_cubeCycle_one (Q.toPathTransport S) α g).symm.trans h2
  rw [inv_mul_cancel_comm] at h3
  exact div_eq_one.1 h3

include hα in
/-- For `α (g, h) ≠ α (h, g)` some bundle over the circle has an automorphism that moves its
line. -/
theorem exists_flatCircle_map_ne_id [Finite Γ] {g h : Γ} (hne : α ![g, h] ≠ α ![h, g]) :
    ∃ (Q : PrincipalBundleB Γ flatCircle.carrier) (φ : Q ⟶ Q),
      (bundleLineFunctor α hα flatCircle).map φ ≠
        𝟙 ((bundleLineFunctor α hα flatCircle).obj Q) := by
  have : PathConnectedSpace (FlatTorus 1) := pathConnectedSpace 1
  have : LocallyPathConnectedSpace flatCircle.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) flatCircle.carrier
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq (0 : FlatTorus 1)
    ((loopEquiv Γ).symm h⁻¹)
  have hloop : τ.toFun (coordLoop (0 : Fin 1)) = h := by
    have h1 : loopEquiv Γ (τ.holonomyHom 0) = h⁻¹ := by rw [hτ, Equiv.apply_symm_apply]
    rw [loopEquiv_apply, PathTransport.holonomyHom_mk] at h1
    exact inv_injective h1
  have : LocallyPathConnectedSpace (FlatTorus 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) (FlatTorus 1)
  obtain ⟨Q, S, hS⟩ := PrincipalBundleB.exists_toPathTransport_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) (FlatTorus 1)) τ
  refine ⟨Q, exists_hom_map_ne_id hα Q S g ?_⟩
  have e : (Q.toPathTransport S).toFun (coordLoop (0 : Fin 1)) = h :=
    (congrArg (fun t : PathTransport (FlatTorus 1) Γ => t.toFun (coordLoop (0 : Fin 1))) hS).trans
      hloop
  exact fun e' => hne (((congrArg (fun x => α ![g, x]) e).symm.trans e').trans
    (congrArg (fun x => α ![x, g]) e))

end bundleLineFunctor

/-- The pairing `(a, b) ↦ -1` if the first sign of `a` and the second sign of `b` are negative,
and `1` otherwise, on the Klein group of pairs of signs. -/
def kleinPairing (a b : ℤˣ × ℤˣ) : ℤˣ :=
  if a.1 = -1 ∧ b.2 = -1 then -1 else 1

/-- A sign as a point of the circle. -/
def signToCircle : ℤˣ →* Circle where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> ext <;> simp

/-- The cocycle of degree two of the Klein group given by the pairing `kleinPairing`: it
represents the class of the Heisenberg extension, the discrete torsion. -/
def kleinCocycle (f : Fin 2 → ℤˣ × ℤˣ) : Circle :=
  signToCircle (kleinPairing (f 0) (f 1))

/-- The function `kleinCocycle` is a cocycle. -/
theorem isMulCocycleOf_kleinCocycle :
    IsMulCocycleOf (1 : ℤˣ × ℤˣ →* MulAut Circle) kleinCocycle := by
  have hl : ∀ a b c, kleinPairing (a * b) c = kleinPairing a c * kleinPairing b c := by decide
  have hr : ∀ a b c, kleinPairing a (b * c) = kleinPairing a b * kleinPairing a c := by decide
  intro f
  simp [mulCoboundaryOf, Fin.prod_univ_three, Fin.contractNth, kleinCocycle, hl, hr, mul_assoc,
    mul_comm, mul_left_comm]

/-- The cocycle is not symmetric: it separates the two generators in one order only. -/
theorem kleinCocycle_swap_ne :
    kleinCocycle ![(-1, 1), (1, -1)] ≠ kleinCocycle ![(1, -1), (-1, 1)] := by
  intro h
  have h1 := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num [kleinCocycle, kleinPairing, signToCircle] at h1

end FiniteGauge
