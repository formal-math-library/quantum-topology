/-
The action of a flat bundle on the three-dimensional torus, and a cocycle of the elementary
abelian group of order eight for which the twisted sum over the flat bundles is not the untwisted
one.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Covering.SimplicialEdgeValue
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.Manifold.SphereTriangulation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Flat bundles on the three-dimensional torus

The unit cube, cut into six simplices, is a fundamental cycle of the torus `ℝ³ / ℤ³`.  The edges
of the simplex that belongs to a permutation `π` are the coordinate loops in the directions
`π 0`, `π 1`, `π 2`, so the value of the cochain of a path transport and a function `α` of three
group elements on the cube is the product of the values of `α` at the transports along the three
coordinate loops, over the six orders of the loops, with the signs of the permutations as
exponents.

For the group `(ℤ / 2)³` and the cocycle `α (a, b, c) = (-1) ^ (a₁ b₂ c₃)` this value is `-1`
when the transports along the three loops generate the group and `1` otherwise, and the sum over
the `512` homomorphisms from the fundamental group is `176`, not `512`.

## Main results

* `PathTransport.chainPhase_cochain₃_cubeCycle`, and
  `PathTransport.chainPhase_cochain₃_cubeCycle_of_holonomy`: the value on the cube.
* `FiniteGauge.TrilinearCocycle.cocycle`: the cocycle `(-1) ^ (a₁ b₂ c₃)`.
* `FiniteGauge.TrilinearCocycle.finsum_prod_cocycle`: the twisted sum is `176`.
* `BordismB.closedFlatTorus m`: the torus `ℝ^(m + 1) / ℤ^(m + 1)` as a bordism between empty
  manifolds.
* `BordismB.isFundamentalCycle_cubeCycle_closedFlatTorus`: the cube is a fundamental cycle of it.
* `FiniteGauge.bundleIntegral_univ_one_flatTorus`: the mass of the flat bundles on a torus.
-/

open AlgebraicTopology CategoryTheory Simplicial SingularSimplex
open scoped unitInterval

namespace SingularSimplex

/-- The affine map with vertices `p` sends the straight path of the standard simplex from the
vertex `i` to the vertex `j` to the segment from `p i` to `p j`. -/
theorem affine_stdVertexPath {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {n : ℕ} (p : Fin (n + 1) → E) (i j : Fin (n + 1))
    (t : I) :
    affine p (stdVertexPath i j t) = (1 - (t : ℝ)) • p i + (t : ℝ) • p j := by
  have hc := coe_map_stdVertexPath (id : Fin (n + 1) → Fin (n + 1)) i j t
  rw [stdSimplex.map_id_apply] at hc
  rw [affine_apply]
  simp only [hc, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, id]

end SingularSimplex

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- Consecutive vertices of the simplex of the cube that belongs to `π` differ by the vector
`e_{π k}` of the standard basis. -/
theorem cubeVertex_succ (π : Equiv.Perm (Fin d)) (k : Fin d) :
    cubeVertex π k.succ = cubeVertex π k.castSucc + EuclideanSpace.single (π k) (1 : ℝ) := by
  ext j
  rw [PiLp.add_apply, cubeVertex_apply, cubeVertex_apply, PiLp.single_apply,
    Fin.val_succ, Fin.val_castSucc]
  by_cases h : j = π k
  · subst h
    simp
  · have h' : π.symm j ≠ k := fun e => h (by rw [← e, Equiv.apply_symm_apply])
    have h'' : ((π.symm j : Fin d) : ℕ) ≠ (k : ℕ) := fun e => h' (Fin.ext e)
    rw [if_neg h, add_zero]
    by_cases h1 : ((π.symm j : Fin d) : ℕ) < (k : ℕ)
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- The vertices of the simplices of the cube go to the neutral element of the torus. -/
theorem proj_cubeVertex (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    proj (cubeVertex π k) = 0 := by
  induction k using Fin.induction with
  | zero =>
    have h : cubeVertex π 0 = 0 := by
      ext j
      rw [cubeVertex_apply]
      simp
    rw [h, proj_zero]
  | succ k ih => rw [cubeVertex_succ, proj_add_single_one, ih]

/-- **The edges of the cube are the coordinate loops.**  The edge from the vertex `k` to the
vertex `k + 1` of the simplex of the cube that belongs to `π`, read in the torus, is the
coordinate loop in the direction `π k`. -/
theorem vertexPath_affineSimplex_cubeVertex (π : Equiv.Perm (Fin d)) (k : Fin d) (t : I) :
    vertexPath (affineSimplex (projMap d) (cubeVertex π)) k.castSucc k.succ t =
      proj ((t : ℝ) • EuclideanSpace.single (π k) (1 : ℝ)) := by
  change toMap (affineSimplex (projMap d) (cubeVertex π)) (stdVertexPath k.castSucc k.succ t) = _
  rw [affineSimplex, toMap_ofMap, ContinuousMap.comp_apply, affine_stdVertexPath,
    cubeVertex_succ]
  have e : (1 - (t : ℝ)) • cubeVertex π k.castSucc +
      (t : ℝ) • (cubeVertex π k.castSucc + EuclideanSpace.single (π k) (1 : ℝ)) =
      cubeVertex π k.castSucc + (t : ℝ) • EuclideanSpace.single (π k) (1 : ℝ) := by
    rw [smul_add, sub_smul, one_smul]
    abel
  rw [e]
  change proj _ = _
  rw [proj_add, proj_cubeVertex, zero_add]

end FlatTorus

end Manifold

namespace PathTransport

open Manifold Manifold.FlatTorus

variable {G : Type*} [Group G] {d : ℕ}

/-- The transport along an edge of a simplex of the cube, read in the torus, is the transport
along the coordinate loop in the direction of the edge. -/
theorem edgeValue_affineSimplex_cubeVertex (τ : PathTransport (FlatTorus d) G)
    (π : Equiv.Perm (Fin d)) (k : Fin d) :
    τ.edgeValue (affineSimplex (projMap d) (cubeVertex π)) k.castSucc k.succ =
      τ.toFun (coordLoop (π k)) :=
  τ.toFun_congr _ _ fun t => vertexPath_affineSimplex_cubeVertex π k t

/-- **The action of a flat bundle on the three-dimensional torus.**  The value of the cochain
of a path transport and a function `α` of three group elements on the cube, the fundamental
cycle of the torus, is the product over the six simplices of the cube of the values of `α` at
the transports along the three coordinate loops in the order of the simplex, with the signs of
the permutations as exponents. -/
theorem chainPhase_cochain₃_cubeCycle (τ : PathTransport (FlatTorus 3) G)
    (α : G → G → G → Circle) :
    FiniteGauge.chainPhase (τ.cochain₃ α) (cubeCycle 3) =
      ∏ π : Equiv.Perm (Fin 3), α (τ.toFun (coordLoop (π 0))) (τ.toFun (coordLoop (π 1)))
        (τ.toFun (coordLoop (π 2))) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  unfold FiniteGauge.chainPhase cubeCycle
  rw [map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun π _ => ?_
  rw [map_zsmul, toMul_zsmul, affineChain, Finsupp.linearCombination_single, one_smul,
    cochain₃_apply, toMul_ofMul]
  have h0 := τ.edgeValue_affineSimplex_cubeVertex π 0
  have h1 := τ.edgeValue_affineSimplex_cubeVertex π 1
  have h2 := τ.edgeValue_affineSimplex_cubeVertex π 2
  change τ.edgeValue _ 0 1 = _ at h0
  change τ.edgeValue _ 1 2 = _ at h1
  change τ.edgeValue _ 2 3 = _ at h2
  rw [h0, h1, h2]

/-- The action of a flat bundle on the three-dimensional torus in terms of its holonomy `γ`: the
transports along the coordinate loops are the inverses of the values of `γ` on their classes. -/
theorem chainPhase_cochain₃_cubeCycle_of_holonomy (τ : PathTransport (FlatTorus 3) G)
    (γ : FundamentalGroup (FlatTorus 3) 0 →* G)
    (hτ : ∀ p : Path (0 : FlatTorus 3) 0,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹)
    (α : G → G → G → Circle) :
    FiniteGauge.chainPhase (τ.cochain₃ α) (cubeCycle 3) =
      ∏ π : Equiv.Perm (Fin 3),
        α (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 0)))))⁻¹
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 1)))))⁻¹
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 2)))))⁻¹ ^
            ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [chainPhase_cochain₃_cubeCycle]
  simp only [hτ, inv_inv]

end PathTransport

namespace FiniteGauge

namespace TrilinearCocycle

/-- The exponent `a₁ b₂ c₃` of the cocycle of the elementary abelian group of order eight, a
trilinear function of three triples of integers modulo two. -/
def exponent (a b c : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 :=
  a.1 * b.2.1 * c.2.2

/-- The exponent is an additive `3`-cocycle. -/
theorem exponent_add (a b c e : ZMod 2 × ZMod 2 × ZMod 2) :
    exponent (a + b) c e + exponent a b (c + e) =
      exponent a b c + exponent a (b + c) e + exponent b c e := by
  simp only [exponent, Prod.fst_add, Prod.snd_add]
  ring

/-- The `3`-cocycle `α (a, b, c) = (-1) ^ (a₁ b₂ c₃)` of the elementary abelian group of order
eight with values in the circle group. -/
noncomputable def cocycle (a b c : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) : Circle :=
  ZMod.toCircle (exponent a.toAdd b.toAdd c.toAdd)

/-- The function `cocycle` satisfies the `3`-cocycle equation. -/
theorem isMulCocycle₃_cocycle : groupCohomology.IsMulCocycle₃B cocycle := by
  intro a b c e
  simp only [cocycle, toAdd_mul, ← AddChar.map_add_eq_mul]
  rw [exponent_add]

/-- The character of the integers modulo two with values in the circle: `1` at `0` and `-1` at
`1`. -/
theorem coe_toCircle (x : ZMod 2) :
    ((ZMod.toCircle x : Circle) : ℂ) = if x = 0 then 1 else -1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl
  · rw [if_pos rfl, AddChar.map_zero_eq_one, Circle.coe_one]
  · rw [if_neg (by decide), ZMod.toCircle_apply, ZMod.val_one]
    have e : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_mul_I]

/-- The character of the integers modulo two sends sums to products. -/
theorem toCircle_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ZMod.toCircle (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.toCircle (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The exponents of the cocycle on the six simplices of the cube, for the `512` triples of
elements of the group: the sum of the signs `(-1) ^ exponent` is `176`. -/
theorem sum_ite_sum_exponent :
    ∑ g : Fin 3 → Multiplicative (ZMod 2 × ZMod 2 × ZMod 2),
      (if (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        exponent (g (π 0))⁻¹.toAdd (g (π 1))⁻¹.toAdd (g (π 2))⁻¹.toAdd) = 0
        then (1 : ℤ) else -1) = 176 := by
  decide +kernel

open Manifold Manifold.FlatTorus

/-- **The twisted sum over the flat bundles on the three-dimensional torus.**  For the cocycle
`(-1) ^ (a₁ b₂ c₃)` of the elementary abelian group of order eight, the sum over the `512`
homomorphisms `γ` of the fundamental group of the torus of the actions, the products over the
six simplices of the cube of the values of the cocycle at the inverses of the values of `γ` on
the coordinate loops, is `176`: the action is `-1` on the `168` surjective homomorphisms and `1`
on the others. -/
theorem finsum_prod_cocycle :
    ∑ᶠ γ : FundamentalGroup (FlatTorus 3) 0 →* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2),
      ((∏ π : Equiv.Perm (Fin 3),
        cocycle (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 0)))))⁻¹
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 1)))))⁻¹
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 2)))))⁻¹ ^
            ((Equiv.Perm.sign π : ℤˣ) : ℤ) : Circle) : ℂ) = 176 := by
  have key : ∀ g : Fin 3 → Multiplicative (ZMod 2 × ZMod 2 × ZMod 2),
      ((∏ π : Equiv.Perm (Fin 3), cocycle (g (π 0))⁻¹ (g (π 1))⁻¹ (g (π 2))⁻¹ ^
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) : Circle) : ℂ) =
      ((if (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        exponent (g (π 0))⁻¹.toAdd (g (π 1))⁻¹.toAdd (g (π 2))⁻¹.toAdd) = 0
        then (1 : ℤ) else -1 : ℤ) : ℂ) := by
    intro g
    have e : (∏ π : Equiv.Perm (Fin 3), cocycle (g (π 0))⁻¹ (g (π 1))⁻¹ (g (π 2))⁻¹ ^
        ((Equiv.Perm.sign π : ℤˣ) : ℤ)) =
        ZMod.toCircle (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
          exponent (g (π 0))⁻¹.toAdd (g (π 1))⁻¹.toAdd (g (π 2))⁻¹.toAdd) := by
      rw [toCircle_sum]
      refine Finset.prod_congr rfl fun π _ => ?_
      rw [AddChar.map_zsmul_eq_zpow]
      rfl
    rw [e, coe_toCircle]
    split_ifs <;> simp
  have h := finsum_comp_equiv (homEquiv 3 (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)))
    (f := fun g => ((∏ π : Equiv.Perm (Fin 3), cocycle (g (π 0))⁻¹ (g (π 1))⁻¹ (g (π 2))⁻¹ ^
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) : Circle) : ℂ))
  refine h.trans ?_
  rw [finsum_eq_sum_of_fintype]
  simp only [key]
  rw [← Int.cast_sum, sum_ite_sum_exponent]
  norm_num

end TrilinearCocycle

end FiniteGauge

namespace BordismB

open Opposite
open scoped Manifold

/-- The torus `ℝ^(m + 1) / ℤ^(m + 1)` with its standard orientation, a closed manifold of
dimension `m + 1`, as a bordism from the empty manifold to itself.  The torus is charted over the
half-space through `Manifold.OverHalfSpace`. -/
noncomputable def closedFlatTorus (m : ℕ) :
    BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) :=
  ofClosed (Manifold.OverHalfSpace (m + 1) (Manifold.FlatTorus (m + 1)))
    (Manifold.OverHalfSpace.orientation (m + 1) (Manifold.FlatTorus.orientation (m + 1)))

/-- The cube, the sum of the simplices of its standard subdivision with their signs, is a
fundamental cycle of the torus `ℝ^(m + 1) / ℤ^(m + 1)` charted over the half-space. -/
theorem isFundamentalCycle_cubeCycle_closedFlatTorus (m : ℕ) :
    Manifold.IsFundamentalCycle (closedFlatTorus m).orientation
      (show singularChain (closedFlatTorus m).carrier (m + 1) from
        Manifold.FlatTorus.cubeCycle (m + 1)) := by
  have h1 := (Manifold.FlatTorus.isFundamentalCycle_cubeCycle m).overHalfSpace
  have hid : ∀ s : (TopCat.toSSet.obj (TopCat.of (Manifold.FlatTorus (m + 1)))) _⦋m + 1⦌,
      ((TopCat.toSSet.map (TopCat.ofHom
        (Manifold.ModelChange.homeomorph (EuclideanHalfSpace.expChart (m + 1))
          (Manifold.FlatTorus (m + 1))
          (Manifold.chartAt_mem_source_expChart (m + 1) (Manifold.FlatTorus (m + 1))) :
            C(Manifold.FlatTorus (m + 1),
              Manifold.OverHalfSpace (m + 1) (Manifold.FlatTorus (m + 1)))))).app
                (op ⦋m + 1⦌)) s =
        (show (TopCat.toSSet.obj (TopCat.of
          (Manifold.OverHalfSpace (m + 1) (Manifold.FlatTorus (m + 1))))) _⦋m + 1⦌ from s) :=
    fun s => rfl
  rw [Finsupp.lmapDomain_apply,
    (Finsupp.mapDomain_congr fun s _ => hid s).trans Finsupp.mapDomain_id] at h1
  exact h1

end BordismB

namespace FiniteGauge

/-- **The mass of the flat bundles on a torus.**  For a finite commutative group `A`, the
integral of the constant `1` over all flat `A`-bundles on the torus `ℝᵈ / ℤᵈ`, each with the
mass `1 / #Aut`, is `|A|ᵈ / |A|`: the homomorphisms from `ℤᵈ` to `A`, divided by the order of
`A`. -/
theorem bundleIntegral_univ_one_flatTorus (d : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    bundleIntegral (∅ : Set (Manifold.FlatTorus d)) Set.univ
        (fun _ : PathTransport (Manifold.FlatTorus d) A => (1 : ℂ)) =
      (Nat.card A : ℂ)⁻¹ * (Nat.card A : ℂ) ^ d := by
  have := Manifold.FlatTorus.pathConnectedSpace d
  have hcard := Manifold.FlatTorus.card_monoidHom_fundamentalGroup (d := d) A 0
  have : Finite (FundamentalGroup (Manifold.FlatTorus d) 0 →* A) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ Nat.card_pos.ne')
  choose t ht using fun γ : FundamentalGroup (Manifold.FlatTorus d) 0 →* A =>
    PathTransport.exists_holonomyHom_eq 0 γ
  rw [bundleIntegral_univ_eq_finsum_holonomy 0 _ (fun _ _ => rfl) t ht, finsum_one_eq_natCard,
    hcard, Nat.cast_pow]

end FiniteGauge
