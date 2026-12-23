/-
Pushing one vertex of the triangulated torus around a coordinate loop.
-/
import Canon.Lemmas.EulerStructure.TorusDisplacement
import Canon.Lemmas.EulerStructure.TorusGridIndex
import Canon.Lemmas.EulerStructure.TorusGridWinding
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Pushing a vertex of the triangulated torus around the coordinate loops

A homeomorphism of the torus which fixes the barycentres of the grid, and whose lift to the plane
moves the vertex at the origin by the integer vector `k` and no other barycentre, carries the
data of Turaev's correspondence to data whose Euler chain has a displacement larger by `k`.

## Main results

* `Manifold.FlatTorus.exists_push`: these homeomorphisms.
* `Manifold.exists_eulerChain_displacement`: data of the correspondence of every displacement.
-/

open scoped Manifold
open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex
  CategoryTheory

noncomputable section

namespace Manifold.FlatTorus

/-- The height of the curve along which a vertex is pushed: `0` at the vertex and `1 / 36` away
from a neighbourhood of it. -/
def pushProfile (a : AddCircle (1 : ℝ)) : ℝ := min ‖a‖ (1 / 18) / 2

/-- The amount of the push at the height `a` above the curve: `1` on it and `0` at the distance
`1 / 36` and farther. -/
def pushAmount (a : AddCircle (1 : ℝ)) : ℝ := max 0 (1 - 36 * ‖a‖)

/-- Pushing `k` times around the curve of height `pushProfile` in the direction `i`. -/
def pushMap (i : Fin 2) (k : ℤ) (q : FlatTorus 2) : FlatTorus 2 :=
  fun l => if l = i
    then q i + (((k : ℝ) * pushAmount (q (i + 1) - (pushProfile (q i) : ℝ)) : ℝ) :
      AddCircle (1 : ℝ))
    else (pushProfile (q i + (((k : ℝ) * pushAmount (q (i + 1) - (pushProfile (q i) : ℝ)) : ℝ) :
      AddCircle (1 : ℝ))) : ℝ) + (q (i + 1) - (pushProfile (q i) : ℝ))

/-- The lift of `pushMap i k` to the plane which fixes the points away from the curve. -/
def pushLift (i : Fin 2) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun l => if l = i
    then x i + (k : ℝ) * pushAmount ((x (i + 1) - pushProfile (x i) : ℝ) : AddCircle (1 : ℝ))
    else pushProfile ((x i + (k : ℝ) * pushAmount
      ((x (i + 1) - pushProfile (x i) : ℝ) : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) +
      (x (i + 1) - pushProfile (x i))

/-- The height of the curve depends continuously on the point. -/
theorem continuous_pushProfile : Continuous pushProfile :=
  (continuous_norm.min continuous_const).div_const 2

/-- The amount of the push depends continuously on the height. -/
theorem continuous_pushAmount : Continuous pushAmount :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm))

/-- The two indices of the coordinates of the plane are `i` and `i + 1`. -/
theorem eq_add_one_of_ne {i l : Fin 2} (h : ¬ l = i) : l = i + 1 := by
  revert h
  revert i l
  decide

/-- The push is continuous. -/
theorem continuous_pushMap (i : Fin 2) (k : ℤ) : Continuous (pushMap i k) := by
  have hq : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.continuous_mk' _
  have hs : Continuous fun q : FlatTorus 2 =>
      q (i + 1) - ((pushProfile (q i) : ℝ) : AddCircle (1 : ℝ)) :=
    (continuous_apply _).sub (hq.comp (continuous_pushProfile.comp (continuous_apply i)))
  have hb : Continuous fun q : FlatTorus 2 => q i +
      (((k : ℝ) * pushAmount (q (i + 1) - (pushProfile (q i) : ℝ)) : ℝ) : AddCircle (1 : ℝ)) :=
    (continuous_apply i).add (hq.comp (continuous_const.mul (continuous_pushAmount.comp hs)))
  refine continuous_pi fun l => ?_
  by_cases h : l = i
  · simpa [pushMap, h] using hb
  · simp only [pushMap, if_neg h]
    exact (hq.comp (continuous_pushProfile.comp hb)).add hs

/-- The push in the opposite sense undoes the push. -/
theorem pushMap_neg_pushMap (i : Fin 2) (k : ℤ) (q : FlatTorus 2) :
    pushMap i (-k) (pushMap i k q) = q := by
  funext l
  by_cases h : l = i
  · subst h
    simp [pushMap]
  · obtain rfl := eq_add_one_of_ne h
    simp [pushMap]

/-- The push as a homeomorphism of the torus. -/
def pushHomeomorph (i : Fin 2) (k : ℤ) : FlatTorus 2 ≃ₜ FlatTorus 2 where
  toFun := pushMap i k
  invFun := pushMap i (-k)
  left_inv := pushMap_neg_pushMap i k
  right_inv q := by simpa using pushMap_neg_pushMap i (-k) q
  continuous_toFun := continuous_pushMap i k
  continuous_invFun := continuous_pushMap i (-k)

/-- The lift covers the push. -/
theorem proj_pushLift (i : Fin 2) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    proj (pushLift i k x) = pushMap i k (proj x) := by
  funext l
  show ((pushLift i k x l : ℝ) : AddCircle (1 : ℝ)) = _
  by_cases h : l = i
  · simp [pushLift, pushMap, h, proj]
  · simp [pushLift, pushMap, h, proj]

/-- The lift of the push is continuous. -/
theorem continuous_pushLift (i : Fin 2) (k : ℤ) : Continuous (pushLift i k) := by
  have hq : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.continuous_mk' _
  have hx : ∀ l : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => x l := fun l =>
    (EuclideanSpace.proj l).continuous
  have hs : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x (i + 1) - pushProfile (x i) :=
    (hx _).sub (continuous_pushProfile.comp (hq.comp (hx i)))
  have hb : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x i + (k : ℝ) *
      pushAmount ((x (i + 1) - pushProfile (x i) : ℝ) : AddCircle (1 : ℝ)) :=
    (hx i).add (continuous_const.mul (continuous_pushAmount.comp (hq.comp hs)))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
  by_cases h : l = i
  · simp only [if_pos h]
    exact hb
  · simp only [if_neg h]
    exact (continuous_pushProfile.comp (hq.comp hb)).add hs

/-- A point of the circle which is no integer multiple of the whole turn, but has a multiple of
`1 / m` as coordinate, has distance at least `1 / m` from zero. -/
theorem inv_le_norm_coe {x : ℝ} {m : ℕ} {N : ℤ} (hm : 0 < m) (hN : (m : ℝ) * x = N)
    (hx : (x : AddCircle (1 : ℝ)) ≠ 0) : (1 : ℝ) / m ≤ ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : N - (m : ℤ) * round x ≠ 0 := fun h0 => hx ((AddCircle.coe_eq_zero_iff _).2
    ⟨round x, by
      have h2 : (N : ℝ) = m * round x := by exact_mod_cast sub_eq_zero.1 h0
      rw [zsmul_eq_mul, mul_one]
      exact mul_left_cancel₀ hm'.ne' (by rw [hN, h2])⟩)
  rw [div_le_iff₀ hm', mul_comm, ← abs_of_pos hm', ← abs_mul, mul_sub, hN]
  calc (1 : ℝ) ≤ |((N - (m : ℤ) * round x : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs h1
    _ = _ := by push_cast; ring_nf

open Classical in
/-- On the points with coordinates in `(1 / 18) ℤ` the lift of the push only moves the lifts of
the origin, by the vector `k e i`. -/
theorem pushLift_eq (i : Fin 2) (k : ℤ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ l, ∃ N : ℤ, 18 * x l = N) :
    pushLift i k x = x + if proj x = proj 0 then EuclideanSpace.single i (k : ℝ) else 0 := by
  obtain ⟨N, hN⟩ := hx i
  obtain ⟨N', hN'⟩ := hx (i + 1)
  have hzero : proj x = proj 0 ↔ (x i : AddCircle (1 : ℝ)) = 0 ∧
      (x (i + 1) : AddCircle (1 : ℝ)) = 0 := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => funext fun l => ?_⟩
    · simpa [proj] using congrFun h i
    · simpa [proj] using congrFun h (i + 1)
    · by_cases hl : l = i
      · subst hl
        simpa [proj] using h.1
      · obtain rfl := eq_add_one_of_ne hl
        simpa [proj] using h.2
  have hamount : pushAmount ((x (i + 1) - pushProfile (x i) : ℝ) : AddCircle (1 : ℝ)) =
      if proj x = proj 0 then 1 else 0 := by
    by_cases h0 : (x i : AddCircle (1 : ℝ)) = 0
    · by_cases h1 : (x (i + 1) : AddCircle (1 : ℝ)) = 0
      · rw [if_pos (hzero.2 ⟨h0, h1⟩), h0]
        simp [pushProfile, pushAmount, h1]
      · rw [if_neg fun h => h1 (hzero.1 h).2, h0]
        have h2 := inv_le_norm_coe (m := 18) (by norm_num) (by exact_mod_cast hN') h1
        norm_num at h2
        refine max_eq_left ?_
        have : pushProfile (0 : AddCircle (1 : ℝ)) = 0 := by simp [pushProfile]
        rw [this, sub_zero]
        linarith
    · rw [if_neg fun h => h0 (hzero.1 h).1]
      have h2 := inv_le_norm_coe (m := 18) (by norm_num) (by exact_mod_cast hN) h0
      norm_num at h2
      have h3 : pushProfile (x i) = 1 / 36 := by
        rw [pushProfile, min_eq_right (by linarith)]
        norm_num
      have h4 : ((x (i + 1) - pushProfile (x i) : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h => by
        obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff _).1 h
        rw [zsmul_eq_mul, mul_one, h3] at hj
        have h5 : (2 : ℝ) * (N' - 18 * j) = 1 := by linarith
        have h6 : (2 * (N' - 18 * j) : ℤ) = 1 := by exact_mod_cast h5
        omega
      have h5 := inv_le_norm_coe (m := 36) (N := 2 * N' - 1) (by norm_num)
        (by push_cast; rw [h3]; linarith) h4
      norm_num at h5
      rw [← AddCircle.coe_sub] at h5
      exact max_eq_left (by linarith)
  have hco : ((x i + (k : ℝ) * pushAmount
      ((x (i + 1) - pushProfile (x i) : ℝ) : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
        (x i : AddCircle (1 : ℝ)) := by
    rw [hamount, AddCircle.coe_add]
    split_ifs with h
    · rw [add_eq_left, mul_one]
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩
    · simp
  ext l
  by_cases h : l = i
  · subst h
    show (if l = l then _ else _) = _
    rw [if_pos rfl, hamount]
    split_ifs <;> simp
  · obtain rfl := eq_add_one_of_ne h
    show (if i + 1 = i then _ else _) = _
    rw [if_neg h, hco]
    split_ifs <;> simp [h]

open Classical in
/-- **Pushes of the vertex at the origin.**  For every integer vector `k` a homeomorphism of the
torus has a lift to the plane which, on the points with coordinates in `(1 / 18) ℤ`, moves the
lifts of the origin by `k` and fixes the others. -/
theorem exists_push (k : Fin 2 → ℤ) :
    ∃ (Φ : FlatTorus 2 ≃ₜ FlatTorus 2)
      (Ψ : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2))),
      (∀ x, proj (Ψ x) = Φ (proj x)) ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        (∀ l, ∃ N : ℤ, 18 * x l = N) → Φ (proj x) = proj x ∧
          Ψ x = x + if proj x = proj 0 then WithLp.toLp 2 (fun l => (k l : ℝ)) else 0 := by
  refine ⟨(pushHomeomorph 0 (k 0)).trans (pushHomeomorph 1 (k 1)),
    ⟨pushLift 1 (k 1) ∘ pushLift 0 (k 0),
      (continuous_pushLift 1 _).comp (continuous_pushLift 0 _)⟩,
    fun x => by
      show proj (pushLift 1 (k 1) (pushLift 0 (k 0) x)) =
        pushMap 1 (k 1) (pushMap 0 (k 0) (proj x))
      rw [proj_pushLift, proj_pushLift], fun x hx => ?_⟩
  have e0 := pushLift_eq 0 (k 0) hx
  have hp : proj (pushLift 0 (k 0) x) = proj x := by
    rw [e0]
    split_ifs
    · exact proj_eq_proj_iff.2 fun l =>
        ⟨-(Pi.single 0 (k 0) : Fin 2 → ℤ) l, by fin_cases l <;> simp⟩
    · rw [add_zero]
  have hx' : ∀ l, ∃ N : ℤ, 18 * pushLift 0 (k 0) x l = N := fun l => by
    obtain ⟨N, hN⟩ := hx l
    obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 hp l
    exact ⟨N - 18 * m, by push_cast; linarith⟩
  have e1 := pushLift_eq 1 (k 1) hx'
  rw [hp, e0] at e1
  have e : pushLift 1 (k 1) (pushLift 0 (k 0) x) =
      x + if proj x = proj 0 then WithLp.toLp 2 (fun l => (k l : ℝ)) else 0 := by
    rw [e0, e1]
    split_ifs
    · ext l
      fin_cases l <;> simp
    · simp
  refine ⟨?_, e⟩
  show pushMap 1 (k 1) (pushMap 0 (k 0) (proj x)) = _
  rw [← proj_pushLift, ← proj_pushLift, e]
  split_ifs with h
  · exact proj_eq_proj_iff.2 fun l => ⟨-k l, by simp⟩
  · rw [add_zero]

end Manifold.FlatTorus

namespace Manifold

open FlatTorus

attribute [local instance] torusGridCW finite_torusGridCW

/-- The vertex `gridVertex 0 0` of the grid is the image of the origin. -/
theorem barycentre_singleton_zero (hs : ({gridVertex 0 0} : Finset (Fin 9)) ∈ torusGrid.faces) :
    torusGridTriangulation.barycentre {gridVertex 0 0} hs = proj 0 := by
  let y : torusGrid.stdRealization := torusGridTriangulation.barycentreCoord {gridVertex 0 0} hs
  have hy : ∀ k, (y.1 : Fin 9 → ℝ) k = if k = gridVertex 0 0 then 1 else 0 := fun k => by
    show (if k ∈ ({gridVertex 0 0} : Finset (Fin 9)) then _ else (0 : ℝ)) = _
    simp only [Finset.mem_singleton]
    split_ifs
    · exact inv_eq_one.2 (Nat.cast_eq_one.2 (Finset.card_singleton _))
    · rfl
  refine (torusGridToTorus_eq y (i := 0) (j := 0) ?_ ?_).trans ?_
  · simp [gridColWeight, hy, gridVertex]
  · simp [gridRowWeight, hy, gridVertex]
  · congr 1
    ext l
    fin_cases l
    · show gridAffine 0 0 y.1 0 = 0
      rw [gridAffine_apply_zero]
      simp [gridColWeight, hy, gridVertex]
    · show gridAffine 0 0 y.1 1 = 0
      rw [gridAffine_apply_one]
      simp [gridRowWeight, hy, gridVertex]

/-- A lift of a barycentre of the grid has coordinates in `(1 / 18) ℤ`. -/
theorem exists_int_of_proj_eq_barycentre {s : Finset (Fin 9)} (hs : s ∈ torusGrid.faces)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : proj x = torusGridTriangulation.barycentre s hs)
    (l : Fin 2) : ∃ N : ℤ, 18 * x l = N :=
  exists_int_of_torusGridSingularCoeff_eq_zero
    (by rw [hx]; exact torusGridSingularCoeff_barycentre s hs) l

/-- **Data of the correspondence of every displacement.**  For every integer vector `k` there
are an Euler chain through the barycentres of the grid, a disc which carries it and a field
without zeros which agrees outside the disc with the singular field, such that the displacement
of the chain is a fixed vector plus `k`. -/
theorem exists_eulerChain_displacement
    {D : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 →ₗ[ℤ]
        EuclideanSpace ℝ (Fin 2)} (hD : IsDisplacement D) :
    ∃ d₀ : EuclideanSpace ℝ (Fin 2), ∀ k : Fin 2 → ℤ, ∃ (ξ : EulerChain (FlatTorus 2))
      (φ : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)
      (c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ j, ξ.point j = torusGridTriangulation.barycentre j.2.down.1 j.2.down.2.1) ∧
      IsOpenEmbedding φ ∧
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1), FlatTorus 2)))).f 1).hom ζ =
          ξ.chain) ∧
      Continuous c ∧ (∀ x, c x ≠ 0) ∧
      (∀ x, x ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → c x = torusGridSingularCoeff x) ∧
      D ξ.chain = d₀ + WithLp.toLp 2 (fun l => (k l : ℝ)) := by
  classical
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 19 / 36
  have hφ := isOpenEmbedding_squareChart c₀
  obtain ⟨U, hU, hU0, hUV⟩ := SmoothEulerStructure.exists_continuous_ne_zero_of_ne_zero_on_frame
    continuous_torusGridSingularCoeff c₀ (r := 12 / 25) (by norm_num) (by norm_num)
    fun x h1 h2 => torusGridSingularCoeff_ne_zero_of_frame h1 h2
  have hB : ∀ (s : Finset (Fin 9)) (hs : s ∈ torusGrid.faces),
      torusGridTriangulation.barycentre s hs ∈
        squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro s hs
    by_contra hq
    obtain ⟨x, hxq, hx⟩ := exists_proj_eq_of_abs_le c₀ (torusGridTriangulation.barycentre s hs)
    rw [← hxq] at hq
    have h : ∃ i, 12 / 25 ≤ |x i - c₀ i| := by
      by_contra hne
      push Not at hne
      exact hq (proj_mem_squareChart_image_ball hne)
    exact torusGridSingularCoeff_ne_zero_of_frame hx h
      (by rw [hxq]; exact torusGridSingularCoeff_barycentre s hs)
  have hP : PathConnectedSpace ↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        (nonempty_ball.2 one_pos)).image hφ.continuous)
  obtain ⟨ξ₀, hξ₀, ζ₀, hζ₀⟩ := torusGridTriangulation.exists_eulerChain_barycentre
    signedCellSum_one_torusGridCW _ hB
  -- the lift of the square chart and the displacement
  obtain ⟨ψ, hψ⟩ := exists_lift ⟨squareChart c₀, hφ.continuous⟩
  have hψ' : ∀ x, proj (ψ x) = squareChart c₀ x := hψ
  let h := hφ.isEmbedding.toHomeomorph
  let Ψ₀ : C(↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun y => ψ (h.symm ⟨y.1, image_subset_range _ _ y.2⟩),
      ψ.continuous.comp (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hΨ₀ : ∀ y, proj (Ψ₀ y) = y.1 := fun y => (hψ' _).trans
    (congrArg Subtype.val (h.apply_symm_apply ⟨y.1, image_subset_range _ _ y.2⟩))
  let p : {s : Finset (Fin 9) // s ∈ torusGrid.faces} →
      ↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun s => ⟨_, hB s.1 s.2⟩
  have hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom ξ₀.chain =
        ∑ s, ((-1 : ℤ) ^ (s.1.card - 1)) •
          simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p s).1) := by
    rw [ξ₀.d_chain, TriangulationB.signedCellSum_eq_finsum_faces]
    refine (finsum_eq_sum_of_fintype (α := {s : Finset (Fin 9) // s ∈ torusGrid.faces})
      _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [hξ₀]
    rfl
  refine ⟨∑ s, ((-1 : ℤ) ^ (s.1.card - 1)) • Ψ₀ (p s), fun k => ?_⟩
  obtain ⟨Φ, Ψ, hΨ, hfix⟩ := exists_push k
  have hpt : ∀ (s : Finset (Fin 9)) (hs : s ∈ torusGrid.faces),
      Φ (torusGridTriangulation.barycentre s hs) = torusGridTriangulation.barycentre s hs := by
    intro s hs
    obtain ⟨x, hx⟩ := proj_surjective (torusGridTriangulation.barycentre s hs)
    rw [← hx]
    exact (hfix x (exists_int_of_proj_eq_barycentre hs hx)).1
  -- the field
  have hΦc : Continuous fun q => torusGridSingularCoeff (Φ q) :=
    continuous_torusGridSingularCoeff.comp Φ.continuous
  have hfr : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c₀ i| ≤ 1 / 2) →
      (∃ i, 12 / 25 ≤ |x i - c₀ i|) → torusGridSingularCoeff (Φ (proj x)) ≠ 0 := by
    intro x h1 h2 h0
    obtain ⟨s, hs, hq⟩ := exists_barycentre_of_torusGridSingularCoeff_eq_zero h0
    rw [← hpt s hs] at hq
    refine torusGridSingularCoeff_ne_zero_of_frame h1 h2 ?_
    rw [Φ.injective hq]
    exact torusGridSingularCoeff_barycentre s hs
  obtain ⟨U', hU', hU'0, hU'V⟩ := SmoothEulerStructure.exists_continuous_ne_zero_of_ne_zero_on_frame
    hΦc c₀ (r := 12 / 25) (by norm_num) (by norm_num) hfr
  -- the chain
  let Φc : C(FlatTorus 2, FlatTorus 2) := ⟨Φ, Φ.continuous⟩
  let M := (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom Φc))
  let ξ : EulerChain (FlatTorus 2) :=
    { chain := (M.f 1).hom ξ₀.chain
      point := ξ₀.point
      point_mem := ξ₀.point_mem
      d_chain := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, M.comm 1 0, ModuleCat.hom_comp,
          LinearMap.comp_apply, ξ₀.d_chain, ← AddMonoidHom.coe_coe, map_signedCellSum]
        congr 1
        funext j
        show (M.f 0).hom (simplexChain _) = _
        rw [map_simplexChain]
        congr 1
        ext w
        show Φ (ξ₀.point j) = ξ₀.point j
        rw [hξ₀]
        exact hpt _ _ }
  have hφ' : IsOpenEmbedding (Φ ∘ squareChart c₀) := Φ.isOpenEmbedding.comp hφ
  have hres : ∀ y : ↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Φ y.1 ∈ (Φ ∘ squareChart c₀) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun y => by
    rw [image_comp]
    exact mem_image_of_mem Φ y.2
  let res : C(↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ↥((Φ ∘ squareChart c₀) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨fun y => ⟨Φ y.1, hres y⟩, (Φ.continuous.comp continuous_subtype_val).subtype_mk hres⟩
  have hζ : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥((Φ ∘ squareChart c₀) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
            FlatTorus 2)))).f 1).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom res)).f 1).hom ζ₀) = ξ.chain := by
    show _ = (M.f 1).hom ξ₀.chain
    rw [← hζ₀, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
    refine LinearMap.congr_fun (simplexChain_linearMap_ext fun τ => ?_) ζ₀
    simp only [LinearMap.comp_apply, M, map_simplexChain]
    rfl
  refine ⟨ξ, Φ ∘ squareChart c₀, U' ∘ Φ.symm, hξ₀, hφ', ⟨_, hζ⟩, hU'.comp Φ.symm.continuous,
    fun x => hU'0 _, fun q hq => ?_, ?_⟩
  · obtain ⟨x, hx, hx1⟩ := exists_proj_eq_of_abs_le c₀ (Φ.symm q)
    have h2 : ∃ i, 12 / 25 ≤ |x i - c₀ i| := by
      by_contra hne
      push Not at hne
      obtain ⟨y, hy, hyx⟩ := proj_mem_squareChart_image_ball hne
      refine hq ⟨y, hy, ?_⟩
      show Φ (squareChart c₀ y) = q
      rw [hyx, hx, Φ.apply_symm_apply]
    show U' (Φ.symm q) = _
    rw [← hx, hU'V x hx1 h2]
    show torusGridSingularCoeff (Φ (proj x)) = _
    rw [hx, Φ.apply_symm_apply]
  · have hpre : ∀ y : ↥((Φ ∘ squareChart c₀) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        Φ.symm y.1 ∈ squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun y => by
      obtain ⟨z, hz, hzy⟩ := y.2
      exact ⟨z, hz, by rw [← hzy, Function.comp_apply, Φ.symm_apply_apply]⟩
    let pre : C(↥((Φ ∘ squareChart c₀) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      ⟨fun y => ⟨Φ.symm y.1, hpre y⟩,
        (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk hpre⟩
    rw [← hζ, hD.map_eq_sum _ (Ψ.comp (Ψ₀.comp pre))
      (fun y => by
        show proj (Ψ (Ψ₀ (pre y))) = y.1
        rw [hΨ, hΨ₀]
        exact Φ.apply_symm_apply _)
      _ (fun s => (-1 : ℤ) ^ (s.1.card - 1)) (fun s => res (p s))]
    · have hval : ∀ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces},
          (Ψ.comp (Ψ₀.comp pre)) (res (p s)) = Ψ₀ (p s) +
            if s.1 = {gridVertex 0 0} then WithLp.toLp 2 (fun l => (k l : ℝ)) else 0 := by
        intro s
        have e : pre (res (p s)) = p s := Subtype.ext (Φ.symm_apply_apply _)
        show Ψ (Ψ₀ (pre (res (p s)))) = _
        rw [e, (hfix _ (exists_int_of_proj_eq_barycentre s.2 (hΨ₀ (p s)))).2]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [hΨ₀]
        refine ⟨fun h0 => ?_, fun h0 => ?_⟩
        · have hs0 : ({gridVertex 0 0} : Finset (Fin 9)) ∈ torusGrid.faces := by decide
          have h1 : torusGridTriangulation.barycentre s.1 s.2 =
              torusGridTriangulation.barycentre _ hs0 :=
            h0.trans (barycentre_singleton_zero hs0).symm
          have h2 := congrArg Subtype.val (torusGridHomeomorph.injective h1)
          refine Finset.ext fun i => ?_
          have h3 : (if i ∈ s.1 then ((s.1.card : ℝ))⁻¹ else 0) =
              if i ∈ ({gridVertex 0 0} : Finset (Fin 9)) then
                (((({gridVertex 0 0} : Finset (Fin 9)).card : ℕ) : ℝ))⁻¹ else 0 := congrFun h2 i
          constructor <;> intro hi <;> by_contra hi'
          · rw [if_pos hi, if_neg hi'] at h3
            exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne') h3
          · rw [if_pos hi, if_neg hi'] at h3
            exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne') h3.symm
        · obtain ⟨s, hs⟩ := s
          obtain rfl : s = {gridVertex 0 0} := h0
          exact barycentre_singleton_zero hs
      simp only [hval, smul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨{gridVertex 0 0}, by decide⟩]
      · simp
      · intro s _ hs
        rw [if_neg fun h0 => hs (Subtype.ext h0), smul_zero]
      · exact fun h0 => absurd (Finset.mem_univ _) h0
    · rw [hζ, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, M.comm 1 0, ModuleCat.hom_comp,
        LinearMap.comp_apply, hd, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_zsmul, map_simplexChain]
      rfl

end Manifold
