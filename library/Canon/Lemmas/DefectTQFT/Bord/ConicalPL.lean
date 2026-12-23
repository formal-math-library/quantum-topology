/-
Cones on piecewise linear maps.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cone
import Canon.Lemmas.DefectTQFT.Bord.StarEmbedding
import Canon.Lemmas.DefectTQFT.Bord.TopIso

/-!
# Cones on piecewise linear maps

A map of labelled complexes that is, near a point, the cone on a piecewise linear map of links is
piecewise linear there.

## Main results

* `DefectTQFT.StratifiedComplex.IsConicalNear.isPLAt`: near a point of the open star.
* `DefectTQFT.StratifiedComplex.IsConicalAt.isPLAt`: near the vertex.
-/

open Set Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v v' : ℕ}

/-- The cone on an affine map is affine. -/
theorem exists_affine_ray (v v' : ℕ) (g : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) :
    ∃ f : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ), ∀ z, z v = 0 → ∀ r, f (ray v r z) = ray v' r (g z) := by
  let d : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.id - (LinearMap.proj v).smulRight (Pi.single v 1)
  let e (y : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := (LinearMap.proj v).smulRight y
  refine ⟨(e (Pi.single v' 1 - g 0) + g.linear.comp d).toAffineMap + AffineMap.const ℝ _ (g 0),
    fun z hz r => ?_⟩
  have h1 : d (ray v r z) = r • z := by
    funext k
    by_cases hk : k = v
    · simp [d, hk, ray_self hz, hz]
    · simp [d, hk, ray_of_ne hk]
  have h2 : g z = g.linear z + g 0 := congrFun g.decomp z
  simp only [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.add_apply,
    LinearMap.comp_apply, AffineMap.const_apply, h1, map_smul]
  rw [show e (Pi.single v' 1 - g 0) (ray v r z) = (1 - r) • (Pi.single v' 1 - g 0) by
    simp [e, ray_self hz], ray, h2]
  module

/-- Near a point of the open star, the cone on a piecewise linear map is piecewise linear. -/
theorem IsConicalNear.isPLAt {f : P.Space → Q.Space} {φ : (P.link v).Space → (Q.link v').Space}
    {z : (P.link v).Space} {t : I} (h : IsConicalNear f v v' φ z t) (hφ : IsPLAt φ z) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : IsPLAt f (rayPoint z t) := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hφ
  choose F hF using exists_affine_ray v v'
  refine ⟨{x | ∃ a ∈ A.image F, (f x).1 = a x.1}, ?_, A.image F, fun _ h => h⟩
  rw [← map_rayPoint_nhds h0 h1, mem_map]
  filter_upwards [h, continuous_fst.continuousAt.preimage_mem_nhds hu] with q hq hqu
  obtain ⟨a, ha, e⟩ := hA _ hqu
  refine ⟨F a, Finset.mem_image_of_mem F ha, ?_⟩
  show (f (rayPoint q.1 q.2)).1 = _
  rw [hq]
  exact (congrArg (ray v' q.2) e).trans (hF a _ (apply_eq_zero_of_link q.1) _).symm

/-- Near the vertex, the cone on a piecewise linear map is piecewise linear. -/
theorem IsConicalAt.isPLAt {f : P.Space → Q.Space} {φ : (P.link v).Space → (Q.link v').Space}
    {s : ℝ} (hs : 0 < s) (h : IsConicalAt f v v' s φ) (hφ : ∀ z, IsPLAt φ z) {x : P.Space}
    (hx : x.1 = Pi.single v 1) (hfx : (f x).1 = Pi.single v' 1) : IsPLAt f x := by
  classical
  obtain ⟨A, hA⟩ := exists_global_selection _ hφ
  choose F hF using exists_affine_ray v v'
  have hs' : 0 < min s 1 := lt_min hs one_pos
  refine ⟨{y | 1 - min s 1 < y.1 v}, (isOpen_lt continuous_const ((continuous_apply v).comp
    continuous_subtype_val)).mem_nhds ?_, (insert 0 A).image F, fun y hy => ?_⟩
  · show 1 - min s 1 < x.1 v
    rw [hx, Pi.single_eq_same]
    linarith
  · by_cases h1 : y.1 v = 1
    · refine ⟨F 0, Finset.mem_image_of_mem F (Finset.mem_insert_self _ _), ?_⟩
      have hy' : y = x := Subtype.ext ((val_eq_single_of_apply_eq_one h1).trans hx.symm)
      have := hF 0 0 rfl 0
      rw [ray_zero, ray_zero] at this
      rw [hy', Function.comp_apply, hfx, hx, this]
    · have hy' : 1 - min s 1 < y.1 v := hy
      obtain ⟨z, r, -, -, hr, rfl⟩ := exists_rayPoint_eq y (by linarith [min_le_right s 1]) h1
      obtain ⟨a, ha, e⟩ := hA z
      refine ⟨F a, Finset.mem_image_of_mem F (Finset.mem_insert_of_mem ha), ?_⟩
      rw [Function.comp_apply, h z r (by linarith [min_le_left s 1])]
      exact (congrArg (ray v' r) e).trans (hF a _ (apply_eq_zero_of_link z) _).symm

end DefectTQFT.StratifiedComplex
