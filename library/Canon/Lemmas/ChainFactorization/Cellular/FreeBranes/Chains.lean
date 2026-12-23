/-
The chains of surfaces with branes in a given set.
-/
import Canon.ChainFactorization.CellularUnion
import Canon.Lemmas.ChainFactorization.Cellular.CellKinds
import Canon.Lemmas.ChainFactorization.Cellular.FreeBranes.Gluing

/-!
# Surfaces with branes in a given set

The surfaces that have a brane outside a given set form an ideal of the category of surfaces, and
the others are closed under composition.  So the projection to their chains respects composition
and unions.

## Main definitions

* `ChainFactorization.branesProj`: the projection.

## Main results

* `ChainFactorization.glueChain_branesProj`: it respects composition.
* `ChainFactorization.unionChains_branesProj`: it respects unions.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CellList

variable {L : Type u} {α β γ α' β' : OpenClosedBoundary L} {S : Set L}

theorem isCellKind_branes (S : Set L) : IsCellKind fun l : CellList α β => itemBranes l ⊆ S :=
  fun _ _ _ _ hl h hc => by simp only [itemBranes_relation hl h hc]

variable (K : Type w) [Field K] (d : ℤ) in
/-- The projection to the chains of the surfaces with branes in `S`. -/
def branesProj (S : Set L) : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β :=
  (isCellKind_branes S).proj K d

variable {K : Type w} [Field K] {d : ℤ}

theorem branesProj_chainClass {l : CellList α β} (hl : l.IsNodal) (h : itemBranes l ⊆ S) :
    branesProj K d S (chainClass K d l) = chainClass K d l :=
  (isCellKind_branes S).proj_chainClass hl h

theorem branesProj_chainClass_of_not {l : CellList α β} (hl : l.IsNodal)
    (h : ¬ itemBranes l ⊆ S) : branesProj K d S (chainClass K d l) = 0 :=
  (isCellKind_branes S).proj_chainClass_of_not hl h

theorem branesProj_branesProj (T : Set L) (x : SurfaceChains K d α β) :
    branesProj K d S (branesProj K d T x) = branesProj K d (S ∩ T) x := by
  refine LinearMap.congr_fun (f := branesProj K d S ∘ₗ branesProj K d T)
    (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply]
  by_cases hT : itemBranes l ⊆ T
  · rw [branesProj_chainClass hl hT]
    by_cases hS : itemBranes l ⊆ S
    · rw [branesProj_chainClass hl hS, branesProj_chainClass hl (Set.subset_inter hS hT)]
    · rw [branesProj_chainClass_of_not hl hS, branesProj_chainClass_of_not hl fun h =>
        hS (h.trans Set.inter_subset_left)]
  · rw [branesProj_chainClass_of_not hl hT, map_zero, branesProj_chainClass_of_not hl fun h =>
      hT (h.trans Set.inter_subset_right)]

variable [CharZero K]

theorem boundaryChain_branesProj (x : SurfaceChains K d α β) :
    boundaryChain K d α β (branesProj K d S x) = branesProj K d S (boundaryChain K d α β x) :=
  (isCellKind_branes S).boundaryChain_proj
    (fun _ ht => by rw [itemBranes_boundaryTerms ht]) x

/-- **The projection respects composition.** -/
theorem glueChain_branesProj (x : SurfaceChains K d α β) (y : SurfaceChains K d β γ) :
    glueChain K d α β γ (branesProj K d S x) (branesProj K d S y) =
      branesProj K d S (glueChain K d α β γ x y) :=
  (isCellKind_branes S).glueChain_proj (isCellKind_branes S) (isCellKind_branes S)
    (fun hl hr ht => by rw [itemBranes_glueTerms hl hr d ht, Set.union_subset_iff]) x y

omit [CharZero K] in
/-- **The projection respects unions.** -/
theorem unionChains_branesProj (x : SurfaceChains K d α β) (y : SurfaceChains K d α' β') :
    unionChains K d α β α' β' (branesProj K d S x) (branesProj K d S y) =
      branesProj K d S (unionChains K d α β α' β' x y) := by
  refine LinearMap.congr_fun₂
    (f := (unionChains K d α β α' β').compl₁₂ (branesProj K d S) (branesProj K d S))
    (g := (unionChains K d α β α' β').compr₂ (branesProj K d S))
    (surfaceChains_ext fun l hl => surfaceChains_ext fun r hr => ?_) x y
  rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, unionChains_chainClass]
  have h := itemBranes_disjointUnion l r
  have hn := hl.disjointUnion hr
  by_cases h₁ : itemBranes l ⊆ S
  · by_cases h₂ : itemBranes r ⊆ S
    · rw [branesProj_chainClass hl h₁, branesProj_chainClass hr h₂, unionChains_chainClass,
        branesProj_chainClass hn (h ▸ Set.union_subset h₁ h₂)]
    · rw [branesProj_chainClass_of_not hr h₂, map_zero, branesProj_chainClass_of_not hn fun h' =>
        h₂ (Set.subset_union_right.trans (h ▸ h'))]
  · rw [branesProj_chainClass_of_not hl h₁, map_zero, LinearMap.zero_apply,
      branesProj_chainClass_of_not hn fun h' => h₁ (Set.subset_union_left.trans (h ▸ h'))]

end ChainFactorization

end
