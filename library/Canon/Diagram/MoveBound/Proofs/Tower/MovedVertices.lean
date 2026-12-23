/-
Straightening with moved vertices.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Support

/-!
# Straightening with moved vertices

For a map `φ` of the points of hyperbolic space a singular simplex is sent to the straight simplex
on the images of its vertices.  Geodesic cones give a chain homotopy to the identity which stays
in any straight convex set that holds a simplex and the images of its vertices, and which descends
to a quotient when `φ` commutes with the group.

## Main definitions

* `LowDimensionalTopology.Tower.straightenTo`: the straight simplex on the moved vertices.
* `LowDimensionalTopology.Tower.homotopyTo`: the homotopy.

## Main results

* `LowDimensionalTopology.Tower.sbdry_homotopyTo`: the homotopy identity.
* `LowDimensionalTopology.Tower.homotopyTo_single_mem`: the homotopy stays in convex sets.
-/

open Finsupp Hyperbolic SingularSubdivision Manifold3.Straighten Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable (φ : UpperHalfSpace → UpperHalfSpace) {n : ℕ}

/-- The straight simplex on the images of the vertices of a singular simplex. -/
def straightenTo (σ : C(Splx n, UpperHalfSpace)) : C(Splx n, UpperHalfSpace) :=
  straightSimplex fun i => φ (σ (stdSimplex.vertex i))

/-- Moving the vertices commutes with the faces. -/
theorem straightenTo_comp_face (σ : C(Splx (n + 1), UpperHalfSpace)) (i : Fin (n + 2)) :
    (straightenTo φ σ).comp (face n i) = straightenTo φ (σ.comp (face n i)) := by
  refine ContinuousMap.ext fun t => (straightPoint_map i.succAbove _ t).trans ?_
  exact congrArg (straightPoint · t)
    (funext fun j => congrArg (φ ∘ σ) (stdSimplex.map_vertex i.succAbove j).symm)

/-- Moving the vertices commutes with an isometry that commutes with the map of points. -/
theorem comp_straightenTo {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : ∀ p, φ (g p) = g (φ p))
    (σ : C(Splx n, UpperHalfSpace)) :
    (isometryMap g).comp (straightenTo φ σ) = straightenTo φ ((isometryMap g).comp σ) :=
  ContinuousMap.ext fun t => (straightPoint_isometryEquiv g _ t).symm.trans
    (congrArg (straightPoint · t) (funext fun _ => (hg _).symm))

/-- Moving the vertices, on chains. -/
def straightenToChain (n : ℕ) : SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace n :=
  lmapDomain ℤ ℤ (straightenTo φ)

/-- Moving the vertices of one simplex. -/
theorem straightenToChain_single (σ : C(Splx n, UpperHalfSpace)) (a : ℤ) :
    straightenToChain φ n (single σ a) = single (straightenTo φ σ) a := by
  simp [straightenToChain, lmapDomain_apply, mapDomain_single]

/-- Moving the vertices is a chain map. -/
theorem sbdry_straightenToChain (c : SChain UpperHalfSpace (n + 1)) :
    sbdry UpperHalfSpace n (straightenToChain φ (n + 1) c) =
      straightenToChain φ n (sbdry UpperHalfSpace n c) := by
  suffices h : sbdry UpperHalfSpace n ∘ₗ straightenToChain φ (n + 1) =
      straightenToChain φ n ∘ₗ sbdry UpperHalfSpace n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, straightenToChain_single, sbdry_single, map_sum, map_smul,
    straightenTo_comp_face]

/-- Moving the vertices on chains commutes with isometries that commute with the map. -/
theorem push_straightenToChain {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ p, φ (g p) = g (φ p)) (c : SChain UpperHalfSpace n) :
    push (isometryMap g) n (straightenToChain φ n c) =
      straightenToChain φ n (push (isometryMap g) n c) := by
  suffices h : push (isometryMap g) n ∘ₗ straightenToChain φ n =
      straightenToChain φ n ∘ₗ push (isometryMap g) n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, straightenToChain_single, push_single, comp_straightenTo φ hg]

/-- The homotopy from the identity to moving the vertices: on a point the segment to its image,
on a simplex of positive degree the cone from its first vertex over what the lower degrees
leave. -/
def homotopyTo : ∀ n, SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace (n + 1)
  | 0 => Finsupp.linearCombination ℤ fun σ : C(Splx 0, UpperHalfSpace) =>
      coneChain (σ (stdSimplex.vertex 0)) 0 (single (straightenTo φ σ) 1)
  | n + 1 => Finsupp.linearCombination ℤ fun σ : C(Splx (n + 1), UpperHalfSpace) =>
      coneChain (σ (stdSimplex.vertex 0)) (n + 1) (single (straightenTo φ σ) 1 - single σ 1 -
        homotopyTo n (sbdry UpperHalfSpace n (single σ 1)))

/-- The homotopy on a point. -/
theorem homotopyTo_single_zero (σ : C(Splx 0, UpperHalfSpace)) :
    homotopyTo φ 0 (single σ 1) =
      coneChain (σ (stdSimplex.vertex 0)) 0 (single (straightenTo φ σ) 1) := by
  simp [homotopyTo]

/-- The homotopy on one simplex of positive degree. -/
theorem homotopyTo_single (σ : C(Splx (n + 1), UpperHalfSpace)) :
    homotopyTo φ (n + 1) (single σ 1) = coneChain (σ (stdSimplex.vertex 0)) (n + 1)
      (single (straightenTo φ σ) 1 - single σ 1 -
        homotopyTo φ n (sbdry UpperHalfSpace n (single σ 1))) := by
  simp [homotopyTo]

/-- A point as a simplex is determined by the point. -/
theorem eq_of_vertex_zero {σ τ : C(Splx 0, UpperHalfSpace)}
    (h : σ (stdSimplex.vertex 0) = τ (stdSimplex.vertex 0)) : σ = τ :=
  ContinuousMap.ext fun t => by
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    exact h

/-- The homotopy from a point to its image. -/
theorem sbdry_homotopyTo_zero (c : SChain UpperHalfSpace 0) :
    sbdry UpperHalfSpace 0 (homotopyTo φ 0 c) = straightenToChain φ 0 c - c := by
  suffices h : sbdry UpperHalfSpace 0 ∘ₗ homotopyTo φ 0 =
      straightenToChain φ 0 - LinearMap.id from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  have h1 : (cone (σ (stdSimplex.vertex 0)) (straightenTo φ σ)).comp (face 0 1) = σ := by
    refine eq_of_vertex_zero ?_
    rw [ContinuousMap.comp_apply, cone_apply]
    have hw : coneWeights (face 0 1 (stdSimplex.vertex 0)) = stdSimplex.vertex 0 := by
      rw [show face 0 1 (stdSimplex.vertex 0) = (stdSimplex.vertex 0 : Splx 1) from
        stdSimplex.map_vertex (Fin.succAbove 1) 0]
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i <;> simp [coneWeights]
    rw [hw, straightPoint_vertex]
    rfl
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, homotopyTo_single_zero,
    coneChain_single, straightenToChain_single, sbdry_single]
  simp [h1, cone_comp_face_zero, sub_eq_add_neg]

/-- **The homotopy identity**: `∂ P + P ∂` is moving the vertices minus the identity. -/
theorem sbdry_homotopyTo (c : SChain UpperHalfSpace (n + 1)) :
    sbdry UpperHalfSpace (n + 1) (homotopyTo φ (n + 1) c) +
        homotopyTo φ n (sbdry UpperHalfSpace n c) =
      straightenToChain φ (n + 1) c - c := by
  suffices h : sbdry UpperHalfSpace (n + 1) ∘ₗ homotopyTo φ (n + 1) +
      homotopyTo φ n ∘ₗ sbdry UpperHalfSpace n = straightenToChain φ (n + 1) - LinearMap.id from
    LinearMap.congr_fun h c
  induction n with
  | zero =>
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      homotopyTo_single, sbdry_coneChain, straightenToChain_single]
    have hcycle : sbdry UpperHalfSpace 0 (single (straightenTo φ σ) 1 - single σ 1 -
        homotopyTo φ 0 (sbdry UpperHalfSpace 0 (single σ 1))) = 0 := by
      rw [map_sub, map_sub, ← straightenToChain_single, sbdry_straightenToChain,
        sbdry_homotopyTo_zero, sub_self]
    rw [hcycle, map_zero, sub_zero, sub_add_cancel]
  | succ n ih =>
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      homotopyTo_single (n := n + 1), sbdry_coneChain, straightenToChain_single]
    have hprev : ∀ d, sbdry UpperHalfSpace (n + 1) (homotopyTo φ (n + 1) d) +
        homotopyTo φ n (sbdry UpperHalfSpace n d) = straightenToChain φ (n + 1) d - d :=
      fun d => LinearMap.congr_fun (ih d) d
    have hcycle : sbdry UpperHalfSpace (n + 1) (single (straightenTo φ σ) 1 - single σ 1 -
        homotopyTo φ (n + 1) (sbdry UpperHalfSpace (n + 1) (single σ 1))) = 0 := by
      have h := hprev (sbdry UpperHalfSpace (n + 1) (single σ 1))
      rw [sbdry_sbdry, map_zero, add_zero] at h
      rw [map_sub, map_sub, ← straightenToChain_single, sbdry_straightenToChain, h, sub_self]
    rw [hcycle, map_zero, sub_zero, sub_add_cancel]

/-- The homotopy commutes with isometries that commute with the map. -/
theorem push_homotopyTo {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : ∀ p, φ (g p) = g (φ p)) :
    ∀ {n : ℕ} (c : SChain UpperHalfSpace n),
      push (isometryMap g) (n + 1) (homotopyTo φ n c) = homotopyTo φ n (push (isometryMap g) n c)
  | 0, c => by
    suffices h : push (isometryMap g) 1 ∘ₗ homotopyTo φ 0 =
        homotopyTo φ 0 ∘ₗ push (isometryMap g) 0 from LinearMap.congr_fun h c
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.comp_apply, homotopyTo_single_zero, push_single, push_coneChain,
      comp_straightenTo φ hg]
    rfl
  | n + 1, c => by
    suffices h : push (isometryMap g) (n + 2) ∘ₗ homotopyTo φ (n + 1) =
        homotopyTo φ (n + 1) ∘ₗ push (isometryMap g) (n + 1) from LinearMap.congr_fun h c
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.comp_apply, homotopyTo_single, push_single, push_coneChain, map_sub,
      push_homotopyTo hg, push_sbdry, comp_straightenTo φ hg]
    rfl

/-- The homotopy of a simplex stays in a straight convex set that holds it and the images of its
vertices. -/
theorem homotopyTo_single_mem {K : Set UpperHalfSpace} (hK : IsStraightConvex K) :
    ∀ {n : ℕ} {σ : C(Splx n, UpperHalfSpace)}, range σ ⊆ K →
      (∀ i, φ (σ (stdSimplex.vertex i)) ∈ K) →
      homotopyTo φ n (single σ 1) ∈ chainsIn K (n + 1)
  | 0, σ, hσ, hv => by
    rw [homotopyTo_single_zero, coneChain_single]
    exact single_mem_chainsIn (range_cone_subset hK (hσ (mem_range_self _))
      (range_subset_iff.2 fun t => hK _ hv t)) 1
  | n + 1, σ, hσ, hv => by
    have hcone : ∀ τ : C(Splx (n + 1), UpperHalfSpace), range τ ⊆ K →
        coneChain (σ (stdSimplex.vertex 0)) (n + 1) (single τ 1) ∈ chainsIn K (n + 1 + 1) :=
      fun τ hτ => by
        rw [coneChain_single]
        exact single_mem_chainsIn (range_cone_subset hK (hσ (mem_range_self _)) hτ) 1
    rw [homotopyTo_single, map_sub, map_sub]
    refine Submodule.sub_mem _ (Submodule.sub_mem _
      (hcone _ (range_subset_iff.2 fun t => hK _ hv t))
      (hcone σ hσ)) (map_mem_of_mem_chainsIn hcone ?_)
    simp only [sbdry_single, map_sum, map_zsmul]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (homotopyTo_single_mem hK (range_comp_subset hσ _) fun j => ?_)
    rw [ContinuousMap.comp_apply,
      show face n i (stdSimplex.vertex j) = stdSimplex.vertex (i.succAbove j) from
        stdSimplex.map_vertex i.succAbove j]
    exact hv _

end LowDimensionalTopology.Tower
