/-
Functions with one pole and no lower terms on a compact Riemann surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PoleOrderBasis.Torus
import Canon.Lemmas.ComplementaryLemmas.TorusState.Coordinates

/-!
# Functions with one pole and no lower terms

On a compact Riemann surface with handles there are coordinates `t` at every point `Q` in which the
functions that are holomorphic off `Q` have no basis of members `t^(-n)` plus a regular part.

## Main results

* `ComplementaryLemmas.PoleOrderBasis.exists_coordinates_not_exact`: such coordinates.
* `ComplementaryLemmas.PoleOrderBasis.exists_torus_coordinates_not_exact`: such coordinates on a torus.
-/

open Filter Module RiemannSurface Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComplementaryLemmas.PoleOrderBasis

/-- The coordinate `2 z / (1 + z)` of the plane. -/
def moebius : OpenPartialHomeomorph ℂ ℂ where
  toFun z := 2 * z / (1 + z)
  invFun w := w / (2 - w)
  source := {z | 1 + z ≠ 0}
  target := {w | 2 - w ≠ 0}
  map_source' z (hz : 1 + z ≠ 0) := by
    change 2 - 2 * z / (1 + z) ≠ 0
    rw [show 2 - 2 * z / (1 + z) = 2 / (1 + z) by field_simp; ring]
    exact div_ne_zero two_ne_zero hz
  map_target' w (hw : 2 - w ≠ 0) := by
    change 1 + w / (2 - w) ≠ 0
    rw [show 1 + w / (2 - w) = 2 / (2 - w) by field_simp; ring]
    exact div_ne_zero two_ne_zero hw
  left_inv' z (hz : 1 + z ≠ 0) := by
    rw [show 2 - 2 * z / (1 + z) = 2 / (1 + z) by field_simp; ring]
    field_simp
  right_inv' w (hw : 2 - w ≠ 0) := by
    rw [show 1 + w / (2 - w) = 2 / (2 - w) by field_simp; ring]
    field_simp
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => h
  continuousOn_invFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coordinate `w` with `t = w / (2 - w)`. -/
def moebiusCoordinates [RiemannSurface X] (c : BoundaryCoordinates X 1) :
    BoundaryCoordinates X 1 where
  point := c.point
  coord i := c.coord i ≫ₕ moebius
  coord_mem i := StructureGroupoid.trans_mem_maximalAtlas (c.coord_mem i) <| by
    have h1 : ContDiffOn ℂ ω (fun z : ℂ => 2 * z / (1 + z)) {z | 1 + z ≠ 0} :=
      ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => h
    have h2 : ContDiffOn ℂ ω (fun w : ℂ => w / (2 - w)) {w | 2 - w ≠ 0} :=
      ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => h
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨h1.mono inter_subset_left, h2.mono inter_subset_left⟩
  point_mem i := ⟨c.point_mem i, by simp [moebius, c.coord_point]⟩
  coord_point i := by simp [moebius, c.coord_point]
  closedBall_subset i w hw := by
    rw [mem_closedBall_zero_iff] at hw
    have h1 : 1 ≤ ‖2 - w‖ := by
      have h2 := norm_sub_norm_le 2 w
      rw [Complex.norm_ofNat] at h2
      linarith
    have h2 : 0 < ‖2 - w‖ := by linarith
    refine ⟨norm_pos_iff.1 h2, c.closedBall_subset i ?_⟩
    change w / (2 - w) ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff, norm_div, div_le_one h2]
    linarith
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h

/-- In the coordinate `t` the function is `t^(-n)` plus a regular part. -/
def IsExact (c : BoundaryCoordinates X 1) (n : ℕ) (f : X → ℂ) : Prop :=
  _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 ∧
    0 ≤ meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0

variable [RiemannSurface X] {c : BoundaryCoordinates X 1}

/-- The negative terms of a function `t^(-n)` plus a regular part. -/
theorem IsExact.coeff_expansion {n : ℕ} {φ : functionsRegularAway (c.point 0)} {f : X → ℂ}
    (hf : (f : Germ (codiscrete X) ℂ) = φ) (h : IsExact c n f) {m : ℤ} (hm : m < 0) :
    (expansion c φ).coeff m = if m = -n then 1 else 0 := by
  have h1 := Laurent.add (hasLaurentSeriesAt_expansion _ hf)
    (Laurent.hasLaurentSeriesAt_single (-(n : ℤ)) (-1))
  simp only [sub_zero, neg_one_mul, ← sub_eq_add_neg, Function.comp_apply] at h1
  have h2 := h.2
  rw [Laurent.meromorphicOrderAt_eq_orderTop h1, ← WithTop.coe_zero,
    HahnSeries.le_orderTop_iff_forall] at h2
  have h3 := h2 m (WithTop.coe_lt_coe.2 hm)
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single] at h3
  split_ifs at h3 ⊢
  · linear_combination h3
  · simpa using h3

/-- A basis of such functions has a member for every order of a pole. -/
theorem mem_index_of_isExact {s : Set ℕ} (b : Basis s ℂ (functionsRegularAway (c.point 0)))
    (hb : ∀ n : s, ∃ f : X → ℂ, (f : Germ (codiscrete X) ℂ) = b n ∧ IsExact c n f) {m : ℕ}
    (hm : m ≠ 0) (h : m ∈ poleOrders (laurentSubspace c)) : m ∈ s := by
  by_contra h1
  let l : functionsRegularAway (c.point 0) →ₗ[ℂ] ℂ :=
    HahnSeries.coeff.linearMap (-(m : ℤ)) ∘ₗ expansion c
  have h2 : l = 0 := b.ext fun n => by
    obtain ⟨f, hf, hn⟩ := hb n
    refine (hn.coeff_expansion hf (by omega)).trans (if_neg fun h => h1 ?_)
    rw [neg_inj, Nat.cast_inj] at h
    exact h ▸ n.2
  obtain ⟨F, hF, h3, -⟩ := h
  rw [← range_expansion] at hF
  obtain ⟨φ, rfl⟩ := hF
  exact one_ne_zero (h3.symm.trans (LinearMap.congr_fun h2 φ))

/-- The change of the coordinate adds a pole of the next lower order. -/
theorem meromorphicOrderAt_moebius {n : ℕ} (hn : n ≠ 0) :
    _root_.MeromorphicAt (fun w : ℂ => (w / (2 - w)) ^ (-(n : ℤ)) - 2 ^ n * w ^ (-(n : ℤ))) 0 ∧
      meromorphicOrderAt (fun w : ℂ => (w / (2 - w)) ^ (-(n : ℤ)) - 2 ^ n * w ^ (-(n : ℤ))) 0 =
        ((1 - n : ℤ) : WithTop ℤ) := by
  have hq : AnalyticAt ℂ (fun w : ℂ => (2 - w) ^ n) 0 := by fun_prop
  have hd : deriv (fun w : ℂ => (2 - w) ^ n) 0 ≠ 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).const_sub 2).pow n).deriv
    simp only [id, sub_zero] at h
    rw [show (fun w : ℂ => (2 - w) ^ n) = (fun w : ℂ => 2 - w) ^ n from rfl, h]
    simp [hn]
  have h1 := hq.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  have h2 : AnalyticAt ℂ (fun w : ℂ => (2 - w) ^ n - (2 - 0) ^ n) 0 := by fun_prop
  have h3 : meromorphicOrderAt (fun w : ℂ => (2 - w) ^ n - (2 - 0) ^ n) 0 = (1 : ℤ) := by
    rw [h2.meromorphicOrderAt_eq, h1]
    rfl
  have h4 : _root_.MeromorphicAt (fun w : ℂ => w ^ (-(n : ℤ))) 0 := by fun_prop
  have h5 : meromorphicOrderAt (fun w : ℂ => w ^ (-(n : ℤ))) 0 = (-(n : ℤ) : ℤ) := by
    rw [← meromorphicOrderAt_zpow_id_sub_const (x := (0 : ℂ)) (n := -(n : ℤ))]
    congr
    funext w
    rw [Pi.pow_apply, sub_zero]
  have h6 : (fun w : ℂ => (w / (2 - w)) ^ (-(n : ℤ)) - 2 ^ n * w ^ (-(n : ℤ))) =
      (fun w : ℂ => w ^ (-(n : ℤ))) * fun w : ℂ => (2 - w) ^ n - (2 - 0) ^ n := by
    funext w
    rw [Pi.mul_apply, div_zpow, zpow_neg (2 - w), zpow_natCast, div_inv_eq_mul, sub_zero]
    ring
  rw [h6, meromorphicOrderAt_mul h4 h2.meromorphicAt, h5, h3, ← WithTop.coe_add]
  exact ⟨h4.mul h2.meromorphicAt, by ring_nf⟩

/-- Functions of the exact form in both coordinates give one with a pole of the next lower order. -/
theorem sub_one_mem_poleOrders {n : ℕ} (hn : 2 ≤ n) {f g : X → ℂ}
    (hf : (f : Germ (codiscrete X) ℂ) ∈ functionsRegularAway (c.point 0))
    (hg : (g : Germ (codiscrete X) ℂ) ∈ functionsRegularAway (c.point 0))
    (h1 : IsExact c n f) (h2 : IsExact (moebiusCoordinates c) n g) :
    n - 1 ∈ poleOrders (laurentSubspace c) := by
  have h3 : ((f - (2 ^ n : ℂ) • g : X → ℂ) : Germ (codiscrete X) ℂ) ∈
      functionsRegularAway (c.point 0) := sub_mem hf (Submodule.smul_mem _ (2 ^ n) hg)
  refine mem_poleOrders_of_order h3 ?_
  rw [show c.point 0 = (moebiusCoordinates c).point 0 from rfl, order_point]
  have h4 : AnalyticAt ℂ (fun w : ℂ => w / (2 - w)) 0 :=
    analyticAt_id.div (by fun_prop) (by simp)
  have h5 : deriv (fun w : ℂ => w / (2 - w)) 0 ≠ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).fun_div ((hasDerivAt_id 0).const_sub 2) (by simp)).deriv
    simp only [id] at h
    rw [h]
    simp
  have h6 := meromorphicOrderAt_moebius (n := n) (by omega)
  have h7 : _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ)))
      ((fun w : ℂ => w / (2 - w)) 0) := by simpa using h1.1
  have h8 := MeromorphicAt.comp_analyticAt (x := 0) (g := fun w : ℂ => w / (2 - w)) h7 h4
  have h9 := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) h4 h5
  rw [zero_div] at h9
  set r : ℂ → ℂ := fun w => g (((moebiusCoordinates c).coord 0).symm w) - w ^ (-(n : ℤ))
  have h10 : _root_.MeromorphicAt (r * fun _ => -2 ^ n) 0 := h2.1.mul (.const _ _)
  have h11 : 0 ≤ meromorphicOrderAt (r * fun _ => (-2 ^ n : ℂ)) 0 := by
    rw [meromorphicOrderAt_mul h2.1 (.const _ _)]
    exact add_nonneg h2.2 analyticAt_const.meromorphicOrderAt_nonneg
  have h12 := (le_min (h9.symm ▸ h1.2) h11).trans (meromorphicOrderAt_add h8 h10)
  have h13 := meromorphicOrderAt_add_eq_left_of_lt (h8.add h10)
    ((h6.2.trans_lt (WithTop.coe_lt_coe.2 (by omega : (1 - n : ℤ) < 0))).trans_le h12)
  rw [h6.2] at h13
  convert h13 using 2
  · funext w
    simp only [r, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    change f ((c.coord 0).symm (w / (2 - w))) - _ = _
    ring
  · push_cast [show 1 ≤ n by omega]
    ring

/-- **Coordinates without a basis of the exact form.** On a surface with handles there are
coordinates `t` at every point `Q` in which the functions that are holomorphic off `Q` have no basis
of members `t^(-n)` plus a regular part. -/
theorem exists_coordinates_not_exact [CompactSpace X] [ConnectedSpace X]
    (c : BoundaryCoordinates X 1) (h : Surface.genus X ≠ 0) :
    ∃ c' : BoundaryCoordinates X 1, c'.point = c.point ∧
      ∀ (s : Set ℕ) (b : Basis s ℂ (functionsRegularAway (c'.point 0))),
        ¬ ∀ n : s, ∃ f : X → ℂ, (f : Germ (codiscrete X) ℂ) = b n ∧
          _root_.MeromorphicAt (fun w => f ((c'.coord 0).symm w) - w ^ (-(n : ℤ))) 0 ∧
          0 ≤ meromorphicOrderAt (fun w => f ((c'.coord 0).symm w) - w ^ (-(n : ℤ))) 0 := by
  by_contra! h0
  obtain ⟨s, b, hb⟩ := h0 c rfl
  obtain ⟨s', b', hb'⟩ := h0 (moebiusCoordinates c) rfl
  have h1 : ∃ n, n ≠ 0 ∧ n ∈ poleOrders (laurentSubspace c) := by
    by_contra! h1
    have h2 : (poleOrders (laurentSubspace c))ᶜ.Finite :=
      finite_of_encard_eq_coe encard_compl_poleOrders
    exact infinite_univ ((h2.union (finite_singleton 0)).subset fun n _ => by
      by_cases hn : n = 0
      · exact .inr hn
      · exact .inl (h1 n hn))
  classical
  obtain ⟨h2, h3⟩ := Nat.find_spec h1
  set n := Nat.find h1
  have h4 : n ≠ 1 := fun h5 => one_notMem_poleOrders h (h5 ▸ h3)
  have h5 : n ∈ poleOrders (laurentSubspace (moebiusCoordinates c)) :=
    mem_poleOrders_iff.2 (mem_poleOrders_iff.1 h3 :)
  obtain ⟨f, hf, hfn⟩ := hb ⟨n, mem_index_of_isExact b hb h2 h3⟩
  obtain ⟨g, hg, hgn⟩ := hb' ⟨n, mem_index_of_isExact b' hb' h2 h5⟩
  exact Nat.find_min h1 (m := n - 1) (by omega) ⟨by omega, sub_one_mem_poleOrders (by omega)
    (hf ▸ (b _).2) (hg ▸ (b' _).2) hfn hgn⟩

section Torus

open ComplementaryLemmas.TorusState Manifold

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- **A coordinate on a torus without a basis of the exact form.** -/
theorem exists_torus_coordinates_not_exact : ∃ c : BoundaryCoordinates SquareTorus 1,
    ∀ (s : Set ℕ) (b : Basis s ℂ (functionsRegularAway (c.point 0))),
      ¬ ∀ n : s, ∃ f : SquareTorus → ℂ, (f : Germ (codiscrete SquareTorus) ℂ) = b n ∧
        _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 ∧
        0 ≤ meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 := by
  obtain ⟨c, -⟩ := exists_coordinates
  obtain ⟨c', -, h⟩ := exists_coordinates_not_exact c (by simp [genus_squareTorus])
  exact ⟨c', h⟩

end Torus

end ComplementaryLemmas.PoleOrderBasis
