/-
The cap product of a fundamental cycle with the turns across a connected surface.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Checks.DualSurface.Crossings
import Canon.Lemmas.Checks.Manifold3.TurnCocycle
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# The cap product with the turns across a surface

Let a map `f` of a closed oriented 3-manifold to the circle pass through `-1` exactly on a surface
`S`, once along each line of a two-sided collar.  If the 2-cycles of `S` are homologous to the
multiples of one cycle `g`, then the cap product of a fundamental cycle with the turns of `f` is
homologous to `g` or to `-g`.

## Main results

* `Checks.SurfaceDuality.exists_boundary_eq_capChain_sub`: the cap product.
-/

open AlgebraicTopology Set Topology SingularSimplex SpinorCocycle Checks.DualSurface
open scoped Real Manifold

noncomputable section

namespace Checks.SurfaceDuality

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {μ : singularChain M 3}
  {S : Set M} {c : ↥S × ℝ → M} {g : singularChain S 2}

/-- **The cap product with the turns across a surface.**  It is homologous to the generating cycle
of the surface or to its negative. -/
theorem exists_boundary_eq_capChain_sub (hμ : Manifold.IsFundamentalCycle o μ)
    (hc : IsTwoSidedCollar c) (hSc : IsClosed S) (hS : S.Nonempty)
    (hg : singularChainBoundary S 2 g = 0)
    (hgen : ∀ z : singularChain S 2, singularChainBoundary S 2 z = 0 →
      ∃ (m : ℤ) (d : singularChain S 3), singularChainBoundary S 3 d = z - m • g)
    (f : C(M, Circle)) (hf : ∀ x, x ∉ S → f x ≠ Circle.exp π)
    (hfc : ∀ s r, f (c (s, r)) = Circle.exp (π + 2 * Real.arctan r)) :
    ∃ (m : ℤ) (a : singularChain M 3), (m = 1 ∨ m = -1) ∧ singularChainBoundary M 3 a =
      capChain 2 1 3 (factorCochain fun y => (f y : ℂ)) μ -
        m • singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ g := by
  let C : C(↥S × ℝ, M) := ⟨c, hc.isOpenEmbedding.continuous⟩
  let K : Set (↥S × ℝ) := univ ×ˢ {0}
  have hK : C '' K = S := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hc.apply_mem_iff.2 hp.2
    · exact fun hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, hc.apply_zero _⟩
  have hμ0 : singularChainBoundary M 3 μ = 0 := hμ.boundary_eq_zero
  obtain ⟨b, hb, hμb⟩ := exists_homologousRel_singularChainPush (f := C) hc.isOpenEmbedding
    (K := K) (hK.symm ▸ hSc) μ (by rw [hμ0]; exact zero_mem _)
  obtain ⟨m, hm⟩ := exists_homologousRel_prism hg hgen hb
  set Q := singularChainPush 3 C (AlgebraicTopology.prismOperator (slab S) 2 g) with hQ
  have h1 : HomologousRel Sᶜ μ (m • Q) := by
    have h := hμb.trans (hm.singularChainPush_compl (f := C) hc.isOpenEmbedding.injective).symm
    rwa [hK, map_zsmul] at h
  -- the multiple is a unit, as the cycle is a generator at each point
  have hm1 : m = 1 ∨ m = -1 := by
    obtain ⟨x, hx⟩ := hS
    have hint : (𝓡 3).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    have hxS : Sᶜ ⊆ ({x}ᶜ : Set M) := compl_subset_compl.2 (singleton_subset_iff.2 hx)
    have hQ0 : singularChainBoundary M 3 Q ∈ singularChainsIn M {x}ᶜ 2 := by
      rw [hQ, singularChainBoundary_singularChainPush, boundary_prism hg, map_sub,
        ← singularChainPush_comp, ← singularChainPush_comp]
      refine sub_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun s => hxS ?_) _)
        (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun s => hxS ?_) _)
      · exact fun h => one_ne_zero (hc.apply_mem_iff.1 h)
      · exact fun h => neg_ne_zero.2 one_ne_zero (hc.apply_mem_iff.1 h)
    have hμx : Manifold.IsLocalCycleAt o μ x := hμ.2.2 x hint
    obtain ⟨k, hk⟩ := hμx.exists_homologousRel_zsmul hμ.1 hint hQ0
    have h2 := (h1.mono hxS).trans (hk.zsmul m).symm
    have h3 := h2.symm.add (HomologousRel.refl _ (-μ))
    have h4 : m * k - 1 = 0 := by
      by_contra hne
      refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero hμ.1 hint hμx hne ?_
      convert h3 using 1
      · module
      · module
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k (sub_eq_zero.1 h4))
  set θ : singularCochain M ℤ 1 := factorCochain fun y => (f y : ℂ) with hθ
  have hθ0 : singularCoboundary ℤ M ℤ 1 θ = 0 := singularCoboundary_factorCochain f
  obtain ⟨w, u, hu, hw⟩ := h1
  -- off the surface there are no turns
  have hcu : capChain 2 1 3 θ u = 0 := by
    refine capChain_eq_zero_of_mem_singularChainsIn 2 1 3 (S := Sᶜ) θ (funext fun τ => ?_) hu
    exact factorCochain_eq_zero f fun t => hf _ (toMap τ t).2
  have hcw := capChain_singularChainBoundary 2 1 4 rfl θ hθ0 w
  -- the cap product of the prism
  obtain ⟨a, ha⟩ := exists_boundary_eq_capChain_prism hg
  have hcQ : capChain 2 1 3 θ Q = singularChainPush 2 C (capChain 2 1 3
      (singularCoboundary ℤ (↥S × ℝ) ℤ 0 (side S)) (prismOperator (slab S) 2 g)) := by
    rw [hQ, capChain_singularChainPush]
    refine congrArg (fun φ => singularChainPush 2 C (capChain 2 1 3 φ _)) ?_
    exact factorCochain_eq_singularCoboundary_side (f.comp C) hfc
  -- the copy at the height one is moved to the surface
  let H : C(unitInterval × ↥S, M) := ⟨fun p => c (p.2, p.1), hc.isOpenEmbedding.continuous.comp
    (by fun_prop)⟩
  have hH := singularChainBoundary_prismOperator_succ H 1 g
  rw [hg, map_zero, sub_zero, show homotopySlice H 1 = C.comp (level S 1) from rfl,
    show homotopySlice H 0 = ⟨Subtype.val, continuous_subtype_val⟩ from
      ContinuousMap.ext fun s => hc.apply_zero s, singularChainPush_comp] at hH
  have hCa := singularChainBoundary_singularChainPush 3 C a
  rw [ha, map_sub] at hCa
  refine ⟨m, m • (singularChainPush 3 C a + prismOperator H 2 g) - capChain 3 1 4 θ w, hm1, ?_⟩
  rw [map_sub, map_zsmul, map_add, hCa]
  refine (congrArg₂ (fun x y => m • (_ + x) - y) hH hcw.symm).trans ?_
  rw [hw, map_sub, map_sub, map_zsmul]
  rw [show capChain 2 1 (4 - 1) θ Q = _ from hcQ, show capChain 2 1 (4 - 1) θ u = 0 from hcu]
  simp only [Nat.reduceSub]
  module

end Checks.SurfaceDuality
