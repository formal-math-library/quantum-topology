/-
Singular one-chains carried by a subset, with prescribed boundary.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.SingularHomology.PointChains
import Canon.Lemmas.SingularHomology.SurfaceClassPieces

/-!
# Chains carried by a subset

## Main definitions

* `AlgebraicTopology.carriedChains`: the singular chains carried by a subset.

## Main results

* `AlgebraicTopology.exists_chain_of_finsum_eq_zero`: in a path-connected subset, a function with
  finite support and sum zero is the boundary of a chain which depends only on the function.
-/

universe u

open CategoryTheory Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {V W : Set X} {n : ℕ}

/-- The integral singular chains of `X`. -/
abbrev intChains (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)

/-- The singular `n`-chains of `X` carried by the subset `V`. -/
def carriedChains (V : Set X) (n : ℕ) : Submodule ℤ ((intChains X).X n) :=
  LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).f n).hom

/-- The chain of a simplex in `V` is carried by `V`. -/
theorem simplexChain_mem_carriedChains {σ : C(stdSimplex ℝ (Fin (n + 1)), X)} (h : range σ ⊆ V) :
    simplexChain σ ∈ carriedChains V n :=
  ⟨simplexChain ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, by fun_prop⟩, map_simplexChain _ _⟩

/-- The carried chains are spanned by the simplices. -/
theorem carriedChains_le {N : Submodule ℤ ((intChains X).X n)}
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), range σ ⊆ V → simplexChain σ ∈ N) :
    carriedChains V n ≤ N := by
  rintro _ ⟨c, rfl⟩
  induction (simplexChainBasis (↥V) n).mem_span c using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    rw [simplexChainBasis_apply]
    erw [map_simplexChain]
    exact h _ (by rintro _ ⟨t, rfl⟩; exact (σ t).2)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul]
    exact N.smul_mem a hx

/-- The chains carried by a subset are carried by every larger subset. -/
theorem carriedChains_mono (h : V ⊆ W) : carriedChains V n ≤ carriedChains W n :=
  carriedChains_le fun _ hσ => simplexChain_mem_carriedChains (hσ.trans h)

/-- The map of the chains of a subset is injective. -/
theorem carriedChains_map_injective (V : Set X) (n : ℕ) :
    Function.Injective ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).f n).hom := by
  obtain ⟨ρ, hρ, -⟩ := exists_linearMap_simplexChain_lift
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)) Topology.IsEmbedding.subtypeVal n
  have h : ρ.comp ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).f n).hom = LinearMap.id :=
    simplexChain_linearMap_ext fun σ => by
      rw [LinearMap.comp_apply, map_simplexChain, hρ]
      rfl
  exact Function.LeftInverse.injective fun c => LinearMap.congr_fun h c

/-- In a contractible subset every one-cycle bounds. -/
theorem mem_range_of_mem_carriedChains [ContractibleSpace V] {c : (intChains X).X 1}
    (h : c ∈ carriedChains V 1) (hc : ((intChains X).d 1 0).hom c = 0) :
    c ∈ LinearMap.range ((intChains X).d 2 1).hom := by
  obtain ⟨ζ, rfl⟩ := h
  refine exists_d_eq_map_of_contractibleSpace _ ζ (carriedChains_map_injective V 0 ?_)
  have h := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).comm 1 0
  rw [map_zero]
  exact (congrArg (fun f => f.hom ζ) h).symm.trans hc

/-- The chain of a point. -/
abbrev pointChain (x : X) : (intChains X).X 0 :=
  simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) x)

/-- In a path-connected subset `V`, every integer function with finite support in `V` and with sum
zero is the boundary of a chain carried by `V`, and this chain may be chosen as a function of the
integer function. -/
theorem exists_chain_of_finsum_eq_zero (hV : IsPathConnected V) :
    ∃ F : (X → ℤ) → (intChains X).X 1, ∀ d : X → ℤ, (Function.support d).Finite →
      Function.support d ⊆ V → ∑ᶠ x, d x = 0 →
        F d ∈ carriedChains V 1 ∧ ((intChains X).d 1 0).hom (F d) = ∑ᶠ x, d x • pointChain x := by
  have := isPathConnected_iff_pathConnectedSpace.1 hV
  obtain ⟨p, hp⟩ := hV.nonempty
  have h : ∀ x : X, ∃ γ : C(stdSimplex ℝ (Fin 2), X), x ∈ V → range γ ⊆ V ∧
      γ (stdSimplex.vertex 0) = p ∧ γ (stdSimplex.vertex 1) = x := fun x => by
    by_cases hx : x ∈ V
    · obtain ⟨γ, hγ⟩ := exists_simplex_joining V hp hx
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨ContinuousMap.const _ p, fun h => (hx h).elim⟩
  choose γ hγ using h
  refine ⟨fun d => ∑ᶠ x, d x • simplexChain (γ x), fun d hd hdV h0 => ?_⟩
  have hsub : ∀ {A : Type u} [AddCommGroup A] (g : X → A),
      (Function.support fun x => d x • g x) ⊆ hd.toFinset := fun g x hx => by
    rw [hd.coe_toFinset]
    exact fun h => hx (by simp [h])
  beta_reduce
  rw [finsum_eq_sum_of_support_subset _ (hsub _), finsum_eq_sum_of_support_subset _ (hsub _)]
  rw [finsum_eq_sum_of_support_subset d (s := hd.toFinset) (by rw [hd.coe_toFinset])] at h0
  refine ⟨Submodule.sum_mem _ fun x hx => zsmul_mem
    (simplexChain_mem_carriedChains (hγ x (hdV (hd.mem_toFinset.1 hx))).1) _, ?_⟩
  rw [map_sum]
  have h1 : ∀ x ∈ hd.toFinset, ((intChains X).d 1 0).hom (d x • simplexChain (γ x)) =
      d x • pointChain x - d x • pointChain p := fun x hx => by
    obtain ⟨-, h2, h3⟩ := hγ x (hdV (hd.mem_toFinset.1 hx))
    rw [map_zsmul, d_simplexChain_one, h2, h3, zsmul_sub]
  have h2 : ∑ x ∈ hd.toFinset, d x • pointChain p = 0 := by
    have h3 := map_sum (zmultiplesHom ((intChains X).X 0) (pointChain p)) d hd.toFinset
    rw [h0, map_zero] at h3
    exact h3.symm
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, h2, sub_zero]

end AlgebraicTopology
