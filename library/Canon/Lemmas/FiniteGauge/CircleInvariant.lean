/-
The action of a flat bundle on a torus of any dimension, and the sum over the flat bundles on
the circle.
-/
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.FiniteGauge.TorusAction

/-!
# Flat bundles on the circle

The unit cube is a fundamental cycle of the torus `ℝᵈ / ℤᵈ`, and the edges of its simplices are
the coordinate loops.  So the value on the cube of the cochain of a path transport and a
function `α` of `d` group elements is the product, over the `d!` orders of the coordinate loops,
of the values of `α` at the transports along the loops, with the signs of the permutations as
exponents.

On the circle, `d = 1`, the value is `α` at the transport along the loop.  The homomorphisms
from the fundamental group of the circle to a group `G` are the elements of `G`, so the sum over
the flat `G`-bundles of the action of a cocycle `α` of degree one, a homomorphism from `G` to
the circle group, is `|G|⁻¹ ∑ α g`: it is `1` for the trivial homomorphism and `0` for every
other one.

## Main results

* `PathTransport.chainPhase_cochain_cubeCycle`: the value on the cube, in every dimension.
* `Manifold.FlatTorus.loopEquiv`: the homomorphisms from the fundamental group of the circle.
* `FiniteGauge.bundleIntegral_chainPhase_cochain_cubeCycle_one`: the sum over the flat bundles
  on the circle.
* `FiniteGauge.finsum_coe_eq_zero_of_ne_one`: the values of a non-trivial homomorphism to the
  circle group add up to `0`.
-/

open AlgebraicTopology CategoryTheory Simplicial SingularSimplex groupCohomology

namespace PathTransport

open Manifold Manifold.FlatTorus

variable {G : Type*} [Group G] {d : ℕ}

/-- **The action of a flat bundle on a torus**, in every dimension.  The value of the cochain
of a path transport and a function `α` of `d` group elements on the cube, the fundamental cycle
of the torus `ℝᵈ / ℤᵈ`, is the product over the simplices of the cube of the values of `α` at
the transports along the coordinate loops in the order of the simplex, with the signs of the
permutations as exponents. -/
theorem chainPhase_cochain_cubeCycle (τ : PathTransport (FlatTorus d) G)
    (α : (Fin d → G) → Circle) :
    FiniteGauge.chainPhase (τ.cochain α) (cubeCycle d) =
      ∏ π : Equiv.Perm (Fin d),
        α (fun k => τ.toFun (coordLoop (π k))) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  unfold FiniteGauge.chainPhase cubeCycle
  rw [map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun π _ => ?_
  rw [map_zsmul, toMul_zsmul, affineChain, Finsupp.linearCombination_single, one_smul,
    cochain_apply, toMul_ofMul]
  congr 2
  funext k
  exact τ.edgeValue_affineSimplex_cubeVertex π k

/-- **The action of a flat bundle on the circle**: the value of the cochain of a path transport
and a function `α` of one group element on the fundamental cycle of the circle `ℝ / ℤ` is the
value of `α` at the transport once around the circle. -/
theorem chainPhase_cochain_cubeCycle_one (τ : PathTransport (FlatTorus 1) G)
    (α : (Fin 1 → G) → Circle) :
    FiniteGauge.chainPhase (τ.cochain α) (cubeCycle 1) = α fun _ => τ.toFun (coordLoop 0) := by
  rw [chainPhase_cochain_cubeCycle, Fintype.prod_subsingleton _ (1 : Equiv.Perm (Fin 1)),
    Equiv.Perm.sign_one, Units.val_one, zpow_one]
  exact congrArg α (funext fun k =>
    congrArg (fun j => τ.toFun (coordLoop j)) (Subsingleton.elim _ _))

end PathTransport

namespace Manifold

namespace FlatTorus

variable (G : Type*) [Group G]

/-- **The homomorphisms from the fundamental group of the circle to a group** are the elements
of the group: a homomorphism goes to its value on the class of the loop once around the
circle. -/
noncomputable def loopEquiv : (FundamentalGroup (FlatTorus 1) 0 →* G) ≃ G :=
  (((windingEquiv 1).trans
    (MulEquiv.funUnique (Fin 1) (Multiplicative ℤ))).monoidHomCongrLeftEquiv).trans
      (zpowersHom G).symm

variable {G}

/-- The element of a homomorphism from the fundamental group of the circle is its value on the
class of the loop once around the circle. -/
theorem loopEquiv_apply (γ : FundamentalGroup (FlatTorus 1) 0 →* G) :
    loopEquiv G γ =
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (0 : Fin 1)))) := by
  have h : ((windingEquiv 1).trans (MulEquiv.funUnique (Fin 1) (Multiplicative ℤ)))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (0 : Fin 1)))) =
      Multiplicative.ofAdd (1 : ℤ) := by
    rw [MulEquiv.trans_apply, windingEquiv_coordLoop]
    exact Pi.mulSingle_eq_same (M := fun _ : Fin 1 => Multiplicative ℤ) 0
      (Multiplicative.ofAdd (1 : ℤ))
  change γ (((windingEquiv 1).trans (MulEquiv.funUnique (Fin 1) (Multiplicative ℤ))).symm
    (Multiplicative.ofAdd (1 : ℤ))) = _
  rw [← h, MulEquiv.symm_apply_apply]

end FlatTorus

end Manifold

namespace FiniteGauge

open Manifold Manifold.FlatTorus

variable {G : Type*} [Group G] {α : (Fin 1 → G) → Circle}

/-- **The sum over the flat bundles on the circle.**  For a cocycle `α` of degree one of a
finite group `G`, the integral of the action on the fundamental cycle of the circle over all
flat `G`-bundles, each with the mass `1 / #Aut`, is `|G|⁻¹ ∑ α g`: the flat bundles are the
elements of `G`, the transports once around the circle, up to conjugation. -/
theorem bundleIntegral_chainPhase_cochain_cubeCycle_one [Finite G]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    bundleIntegral (∅ : Set (FlatTorus 1)) Set.univ
        (fun ρ : PathTransport (FlatTorus 1) G =>
          (chainPhase (ρ.cochain α) (cubeCycle 1) : ℂ)) =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, (α (fun _ => g) : ℂ) := by
  have := pathConnectedSpace 1
  have : Finite (FundamentalGroup (FlatTorus 1) 0 →* G) := Finite.of_equiv G (loopEquiv G).symm
  choose t ht using fun γ : FundamentalGroup (FlatTorus 1) 0 →* G =>
    PathTransport.exists_holonomyHom_eq 0 γ
  rw [bundleIntegral_univ_eq_finsum_holonomy 0 _ (fun ρ k => by
    rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα ρ k (singularChainBoundary_cubeCycle 0)])
    t ht]
  congr 1
  have key : ∀ γ : FundamentalGroup (FlatTorus 1) 0 →* G,
      (chainPhase ((t γ).cochain α) (cubeCycle 1) : ℂ) =
        (fun g : G => (α (fun _ => g⁻¹) : ℂ)) (loopEquiv G γ) := by
    intro γ
    have h : (t γ).toFun (coordLoop (0 : Fin 1)) = (loopEquiv G γ)⁻¹ := by
      rw [loopEquiv_apply, ← congrArg (fun φ : FundamentalGroup (FlatTorus 1) 0 →* G =>
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (0 : Fin 1)))))
        (ht γ)]
      rw [PathTransport.holonomyHom_mk, inv_inv]
    rw [(t γ).chainPhase_cochain_cubeCycle_one α, h]
  rw [finsum_congr key, finsum_comp_equiv (loopEquiv G)
    (f := fun g : G => (α (fun _ => g⁻¹) : ℂ))]
  exact finsum_comp_equiv (Equiv.inv G) (f := fun g : G => (α (fun _ => g) : ℂ))

/-- **The values of a homomorphism to the circle group which is not trivial add up to `0`**:
for a cocycle `α` of degree one with `α g₀ ≠ 1`, the sum `∑ α g` is its own multiple by
`α g₀`. -/
theorem finsum_coe_eq_zero_of_ne_one (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {g₀ : G}
    (hg : α (fun _ => g₀) ≠ 1) : ∑ᶠ g : G, (α (fun _ => g) : ℂ) = 0 := by
  have hα' : α = fun g : Fin 1 → G => α (fun _ => g 0) :=
    funext fun g => congrArg α (funext fun i => by rw [Subsingleton.elim i 0])
  have hmul : ∀ a b : G, α (fun _ => a * b) = α (fun _ => a) * α fun _ => b :=
    (isMulCocycleOf_one_degree_one_iff fun g : G => α fun _ => g).1 (hα' ▸ hα)
  have h1 : ∑ᶠ g : G, (α (fun _ => g) : ℂ) =
      (α (fun _ => g₀) : ℂ) * ∑ᶠ g : G, (α (fun _ => g) : ℂ) := by
    rw [mul_finsum, ← finsum_comp_equiv (Equiv.mulLeft g₀) (f := fun g : G => (α (fun _ => g) : ℂ))]
    exact finsum_congr fun g => by rw [Equiv.coe_mulLeft, hmul, Circle.coe_mul]
  by_contra h0
  have h2 : (α (fun _ => g₀) : ℂ) = 1 := by
    have h3 : (α (fun _ => g₀) : ℂ) * ∑ᶠ g : G, (α (fun _ => g) : ℂ) =
        1 * ∑ᶠ g : G, (α (fun _ => g) : ℂ) := by rw [one_mul, ← h1]
    exact mul_right_cancel₀ h0 h3
  exact hg (Circle.ext (by rw [h2, Circle.coe_one]))

end FiniteGauge
