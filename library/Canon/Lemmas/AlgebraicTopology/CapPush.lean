/-
Cap products of chains under push-forwards, and cocycles that vanish on loops.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.PathChain

/-!
# Cap products under push-forwards

The cap product of a cochain with a push-forward is the push-forward of the cap product with
the pull-back, so it vanishes when the cochain vanishes on the simplices of a set that carries
the chain.  A one-cocycle that vanishes on the loops at one point is a coboundary, of a function
that is constant on every path-connected set on whose simplices the cocycle vanishes.

## Main results

* `AlgebraicTopology.capChain_singularChainPush`: naturality.
* `AlgebraicTopology.exists_singularCoboundary_zero_eq_of_apply_loop_eq_zero`: cocycles that
  vanish on loops.
* `AlgebraicTopology.exists_singularChainBoundary_eq_capChain_of_apply_loop_eq_zero`: their cap
  products with relative cycles bound.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Hurewicz

/-- The two singular simplices of a path are equal. -/
theorem pathSimplex_eq_ofPath {X : Type u} [TopologicalSpace X] {a b : X} (γ : Path a b) :
    pathSimplex γ = SingularSimplex.ofPath γ := by
  refine SingularSimplex.ext_toMap fun z => ?_
  rw [SingularSimplex.toMap_ofPath, pathSimplex_eq]
  exact Path.extend_apply γ (SingularSimplex.coord_one_mem z)

end Hurewicz

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cap product with a push-forward is the push-forward of the cap product with the
pull-back. -/
theorem capChain_singularChainPush (p q n : ℕ) (f : C(X, Y)) (α : singularCochain Y ℤ q)
    (μ : singularChain X n) :
    capChain p q n α (singularChainPush n f μ) =
      singularChainPush p f (capChain p q n (singularCochainMap ℤ ℤ q f α) μ) := by
  refine LinearMap.congr_fun (f := (capChain p q n α).comp (singularChainPush n f))
    (g := (singularChainPush p f).comp (capChain p q n (singularCochainMap ℤ ℤ q f α))) ?_ μ
  refine Finsupp.lhom_ext fun s r => ?_
  simp only [LinearMap.comp_apply, singularChainPush_single, capChain,
    Finsupp.linearCombination_single, map_zsmul]
  congr 1

/-- A cochain that pulls back to zero on a subspace has zero cap product with the chains carried
by it. -/
theorem capChain_eq_zero_of_mem_singularChainsIn (p q n : ℕ) {S : Set X}
    (α : singularCochain X ℤ q)
    (hα : singularCochainMap ℤ ℤ q ((ContinuousMap.id X).restrict S) α = 0)
    {μ : singularChain X n} (hμ : μ ∈ singularChainsIn X S n) : capChain p q n α μ = 0 := by
  rw [singularChainsIn_eq_range_singularChainPush] at hμ
  obtain ⟨ν, rfl⟩ := hμ
  rw [capChain_singularChainPush, hα, capChain_zero_left, map_zero]

/-- A one-cocycle that vanishes on the loops at one point of a path-connected space is the
coboundary of a function. -/
theorem exists_singularCoboundary_zero_eq_of_apply_loop_eq_zero [PathConnectedSpace X] (x : X)
    {φ : singularCochain X ℤ 1} (hφ : singularCoboundary ℤ X ℤ 1 φ = 0)
    (h : ∀ γ : Path x x, φ (Hurewicz.pathSimplex γ) = 0) :
    ∃ f : singularCochain X ℤ 0, singularCoboundary ℤ X ℤ 0 f = φ := by
  let φ' : singularCocyclesB ℤ X ℤ 1 := ⟨φ, mem_singularCocycles_iff.2 hφ⟩
  have h0 : singularCohomologyOneEquivHom ℤ X ℤ x (Submodule.Quotient.mk φ') = 0 := by
    refine AddMonoidHom.ext fun g => ?_
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g.toMul)
    obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g :=
      congrArg FundamentalGroup.fromPath hγ
    rw [singularCohomologyOneEquivHom_mk, ← Hurewicz.pathSimplex_eq_ofPath]
    exact h γ
  have h1 := (singularCohomologyOneEquivHom ℤ X ℤ x).map_eq_zero_iff.1 h0
  exact mem_singularCoboundaries_succ_iff.1 ((Submodule.Quotient.mk_eq_zero
    ((singularCoboundariesB ℤ X ℤ 1).submoduleOf (singularCocyclesB ℤ X ℤ 1))).1 h1)

/-- Let `φ` be a one-cocycle that vanishes on the simplices of a path-connected set `S` and on
the loops at a point of `S`.  Its cap product with a two-chain with boundary in `S` is a
boundary. -/
theorem exists_singularChainBoundary_eq_capChain_of_apply_loop_eq_zero [PathConnectedSpace X]
    {S : Set X} (hS : IsPathConnected S) {x : X} (hx : x ∈ S) {φ : singularCochain X ℤ 1}
    (hφ : singularCoboundary ℤ X ℤ 1 φ = 0)
    (hφS : singularCochainMap ℤ ℤ 1 ((ContinuousMap.id X).restrict S) φ = 0)
    (h : ∀ γ : Path x x, φ (Hurewicz.pathSimplex γ) = 0) {μ : singularChain X 2}
    (hμ : singularChainBoundary X 2 μ ∈ singularChainsIn X S 1) :
    ∃ a : singularChain X 2, singularChainBoundary X 2 a = capChain 1 1 2 φ μ := by
  obtain ⟨f, hf⟩ := exists_singularCoboundary_zero_eq_of_apply_loop_eq_zero x hφ h
  let c : ℤ := f (SingularSimplex.vertexAt x)
  let g : singularCochain X ℤ 0 := f - fun _ => c
  have hg : singularCoboundary ℤ X ℤ 0 g = φ := by
    rw [map_sub, hf, sub_eq_self]
    funext σ
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two]
    simp
  have hgS : singularCochainMap ℤ ℤ 0 ((ContinuousMap.id X).restrict S) g = 0 := by
    funext τ
    let y' : S := TopCat.toSSetObj₀Equiv (X := TopCat.of S) τ
    have hy : (TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋0⦌) τ =
        SingularSimplex.vertexAt (y' : X) := by
      refine SingularSimplex.ext_toMap fun z => ?_
      conv_lhs => rw [← SingularSimplex.vertexAt_toSSetObj₀Equiv τ]
      rfl
    change g _ = 0
    rw [hy]
    obtain ⟨γ, hγ⟩ := hS.joinedIn x hx y' y'.2
    let γ' : Path (⟨x, hx⟩ : S) y' :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have h0 : φ (SingularSimplex.ofPath γ) = 0 := by
      rw [show SingularSimplex.ofPath γ =
        (TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋1⦌)
          (SingularSimplex.ofPath γ') from by
          rw [SingularSimplex.toSSet_map_ofPath]
          rfl]
      exact congrFun hφS _
    rw [← hf, singularCoboundary_apply_eq_sum, Fin.sum_univ_two,
      SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath] at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at h0
    simp only [g, c, Pi.sub_apply]
    linarith
  refine ⟨capChain 2 0 2 g μ, ?_⟩
  have hzero : capChain 1 0 1 g (singularChainBoundary X 2 μ) = 0 :=
    capChain_eq_zero_of_mem_singularChainsIn 1 0 1 g hgS hμ
  have hb : singularChainBoundary X 2 (capChain 2 0 2 g μ) =
      capChain 1 0 1 g (singularChainBoundary X 2 μ) +
        (-1 : ℤ) ^ 2 • capChain 1 1 2 (singularCoboundary ℤ X ℤ 0 g) μ :=
    singularChainBoundary_capChain 1 0 2 rfl g μ
  rw [hb, hzero, hg, zero_add, show ((-1 : ℤ) ^ 2) = 1 from by norm_num, one_zsmul]

end AlgebraicTopology
