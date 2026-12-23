/-
The fundamental group of a compact space whose universal covering is locally CAT(0) is a CAT(0)
group.
-/
import Canon.Geometry.Metric.CATZero
import Canon.Lemmas.GarsideBaxter.CATZero.Local
import Canon.Lemmas.Geometry.CATZero.CartanHadamard
import Canon.Lemmas.Geometry.CATZero.Comparison
import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental groups of compact locally CAT(0) spaces

Brady and McCammond use one fact about CAT(0) groups: the fundamental group of a compact locally
CAT(0) complex is one, because it acts on the universal covering by covering transformations.  It is
proved here for the library's notion `EMetric.IsCATZeroGroup`.  The universal covering is given as a
proper simply connected geodesic space on which the covering transformations are isometries, and it
is locally CAT(0) when every point has a ball that is a CAT(0) space.

## Main results

* `Checks.LocallyCATZero.isCATZero_of_locally`: such a space is CAT(0).
* `Checks.LocallyCATZero.isGeometricAction_of_isQuotientCoveringMap`: the covering transformations
  of a covering of a compact space act geometrically.
* `Checks.LocallyCATZero.isCATZeroGroup_fundamentalGroup`: the fact of the source.
-/

open Set EMetric

namespace Checks.LocallyCATZero

/-- There is a triangle in the plane with given sides. -/
theorem exists_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (h1 : a ≤ b + c)
    (h2 : b ≤ a + c) (h3 : c ≤ a + b) : ∃ x y z : EuclideanSpace ℝ (Fin 2),
      dist y z = c ∧ dist z x = b ∧ dist x y = a := by
  have hq : 0 ≤ a ^ 2 - ((a ^ 2 + c ^ 2 - b ^ 2) / (2 * c)) ^ 2 := by
    rw [div_pow, sub_nonneg, div_le_iff₀ (by positivity)]
    have : (a ^ 2 + c ^ 2 - b ^ 2) ^ 2 ≤ (2 * a * c) ^ 2 := by
      apply sq_le_sq'
      · nlinarith
      · nlinarith
    nlinarith
  refine ⟨!₂[(a ^ 2 + c ^ 2 - b ^ 2) / (2 * c),
    √(a ^ 2 - ((a ^ 2 + c ^ 2 - b ^ 2) / (2 * c)) ^ 2)], !₂[0, 0], !₂[c, 0], ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq]
    simp [Real.sqrt_sq hc.le]
  · rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) hb]
    simp [Real.dist_eq, sq_abs, Real.sq_sqrt hq]
    field_simp
    ring
  · rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) ha]
    simp [Real.dist_eq, sq_abs, Real.sq_sqrt hq]
    ring

section Ball

open GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X]

/-- The midpoint inequality in a CAT(0) space. -/
theorem sq_dist_mid_le (hX : IsCATZero X) {x y z m : X} (hm : Metric.IsMidpoint m y z) :
    dist x m ^ 2 ≤ (dist x y ^ 2 + dist x z ^ 2) / 2 - dist y z ^ 2 / 4 := by
  rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h0 | h0
  · obtain rfl := dist_eq_zero.1 h0.symm
    have hym : y = m := dist_eq_zero.1 (by rw [hm.1, dist_self, zero_div])
    rw [← hym, dist_self]
    linarith
  obtain ⟨α, L₁, hα⟩ := hX.2.1 y m
  obtain ⟨β, L₂, hβ⟩ := hX.2.1 m z
  obtain ⟨γ, L, hγ⟩ := hX.2.1 z x
  obtain ⟨δ, K, hδ⟩ := hX.2.1 x y
  have h1 : L₁ = dist y z / 2 := by rw [length_eq_dist hα, hm.1]
  have h2 : L₂ = dist y z / 2 := by rw [length_eq_dist hβ, hm.2]
  have hcat := isGeodesic_concat hα hβ (by rw [h1, h2, add_halves])
  obtain ⟨x', y', z', hyz, hzx, hxy⟩ := exists_triangle (a := dist x y) (b := dist z x)
    (c := dist y z) dist_nonneg dist_nonneg h0
    (by linarith [dist_triangle x z y, dist_comm x z, dist_comm z y])
    (by linarith [dist_triangle z y x, dist_comm z y, dist_comm x y])
    (by linarith [dist_triangle y x z, dist_comm y x, dist_comm x z])
  have key := hX.2.2 ![y, z, x] ![concat α L₁ β, γ, δ] ![L₁ + L₂, L, K] ![y', z', x']
    (by
      intro i
      fin_cases i
      · exact hcat
      · exact hγ
      · exact hδ)
    (by
      intro i
      fin_cases i
      · exact hyz.trans (by rw [h1, h2, add_halves]; rfl)
      · exact hzx.trans (length_eq_dist hγ).symm
      · exact hxy.trans (length_eq_dist hδ).symm) 2 0 0 (left_mem_Icc.2 hδ.1) L₁
    ⟨hα.1, le_add_of_nonneg_right hβ.1⟩
  have hhalf : L₁ / (L₁ + L₂) = 1 / 2 := by
    rw [h1, h2, add_halves]
    field_simp
  change edist (δ 0) (concat α L₁ β L₁) ≤ edist (AffineMap.lineMap x' y' (0 / K))
    (AffineMap.lineMap y' z' (L₁ / (L₁ + L₂))) at key
  rw [concat_of_le le_rfl, hα.2.2.1, hδ.2.1, zero_div, AffineMap.lineMap_apply_zero, hhalf,
    edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at key
  refine (pow_le_pow_left₀ dist_nonneg key 2).trans_eq ?_
  rw [sq_dist_lineMap, hyz, dist_comm x' z', hzx, hxy, dist_comm z x]
  ring

/-- A set that is a CAT(0) space in itself satisfies the midpoint inequality. -/
theorem isCATZeroSet_of_isCATZero {s : Set X} (h : IsCATZero s) : Metric.IsCATZeroSet s where
  exists_midpoint y hy z hz := by
    obtain ⟨γ, L, hγ⟩ := h.2.1 ⟨y, hy⟩ ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := isMid_geodesic_half hγ
    have h1' : 2 * dist y (γ (L / 2)) = dist y z := h1
    have h2' : 2 * dist ((γ (L / 2) : s) : X) z = dist y z := h2
    exact ⟨γ (L / 2), (γ (L / 2)).2, by linarith, by linarith⟩
  sq_dist_le x hx y hy z hz m hm hmid :=
    sq_dist_mid_le h (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩) (m := ⟨m, hm⟩) hmid

/-- A geodesic space is locally path connected. -/
theorem locallyPathConnectedSpace (hX : Metric.HasGeodesics X) : LocallyPathConnectedSpace X := by
  refine .of_bases (fun x => Metric.nhds_basis_ball) fun x r hr =>
    ⟨x, Metric.mem_ball_self hr, fun {y} hy => ?_⟩
  obtain ⟨γ, h0, h1, hγ⟩ := hX x y
  refine JoinedIn.ofLine (f := γ) ?_ h0 h1 ?_
  · exact (LipschitzOnWith.of_dist_le_mul (K := ⟨dist x y, dist_nonneg⟩)
      fun u hu w hw => (hγ u hu w hw).le).continuousOn
  · rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_ball, ← h0, hγ u hu 0 unitInterval.zero_mem, sub_zero, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right dist_nonneg hu.2).trans_lt (dist_comm y x ▸ hy)

/-- **A proper simply connected geodesic space that is locally CAT(0) is CAT(0).** -/
theorem isCATZero_of_locally [ProperSpace X] [SimplyConnectedSpace X] (hX : Metric.HasGeodesics X)
    (hloc : ∀ x : X, ∃ r > 0, IsCATZero (Metric.ball x r)) : IsCATZero X := by
  have := locallyPathConnectedSpace hX
  refine (Metric.isCATZeroSet_univ_of_sections (fun x => ?_) (fun {_} _ _ hπ e => ?_)
    hX).isCATZero hX
  · obtain ⟨r, hr, h⟩ := hloc x
    exact ⟨r, hr, isCATZeroSet_of_isCATZero h⟩
  · obtain ⟨F, ⟨h0, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts (.id X) _ e rfl
    exact ⟨F, F.continuous, congrFun hF, h0⟩

end Ball

section Group

variable {G : Type*} [Group G]

/-- A group isomorphic to a CAT(0) group is a CAT(0) group. -/
theorem isCATZeroGroup_of_mulEquiv {H : Type*} [Group H] (e : H ≃* G) (h : IsCATZeroGroup G) :
    IsCATZeroGroup H := by
  obtain ⟨X, _, _, hne, hc, hX, hiso, hprop, K, hK, hcov⟩ := h
  let _ : MulAction H X := MulAction.compHom X e.toMonoidHom
  refine ⟨X, inferInstance, inferInstance, hne, hc, hX, fun g => hiso (e g), fun x => ?_, K, hK, ?_⟩
  · obtain ⟨r, hr, hfin⟩ := hprop x
    exact ⟨r, hr, Set.Finite.preimage (f := e) e.injective.injOn hfin⟩
  · rw [← hcov]
    exact e.surjective.iUnion_comp fun g => (fun x : X => g • x) '' K

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MulAction G X]

/-- The covering transformations of a covering of a compact space by a proper metric space act
geometrically when they are isometries. -/
theorem isGeometricAction_of_isQuotientCoveringMap {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {p : X → B} (hp : IsQuotientCoveringMap p G) (hiso : ∀ g : G, Isometry fun x : X => g • x) :
    IsGeometricAction G X := by
  refine ⟨hiso, fun x => ?_, ?_⟩
  · obtain ⟨U, hU, hg⟩ := hp.disjoint x
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨r, hr, (finite_singleton 1).subset fun g hgr => hg g (hgr.mono ?_)⟩
    rw [Metric.eball_ofReal]
    exact inter_subset_inter (image_mono hrU) hrU
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => p '' Metric.ball x 1)
      (fun x => hp.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball) fun b _ => by
        obtain ⟨x, rfl⟩ := hp.surjective b
        exact mem_iUnion.2 ⟨x, x, Metric.mem_ball_self one_pos, rfl⟩
    refine ⟨⋃ x ∈ t, Metric.closedBall x 1, t.isCompact_biUnion fun x _ => isCompact_closedBall x 1,
      eq_univ_of_forall fun y => ?_⟩
    obtain ⟨x, hx, z, hz, hzy⟩ := mem_iUnion₂.1 (ht (mem_univ (p y)))
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hzy.symm
    exact mem_iUnion.2 ⟨g, z, mem_iUnion₂.2 ⟨x, hx, Metric.ball_subset_closedBall hz⟩, hg⟩

/-- **The fundamental group of a compact locally CAT(0) space is a CAT(0) group**, by the action of
the covering transformations on the universal covering `Y`. -/
theorem isCATZeroGroup_fundamentalGroup {Y : Type} [MetricSpace Y] [ProperSpace Y] [MulAction G Y]
    [SimplyConnectedSpace Y] (hY : Metric.HasGeodesics Y)
    (hloc : ∀ y : Y, ∃ r > 0, IsCATZero (Metric.ball y r))
    (hiso : ∀ g : G, Isometry fun y : Y => g • y) {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {p : Y → B} (hp : IsQuotientCoveringMap p G) (b : B) :
    IsCATZeroGroup (FundamentalGroup B b) := by
  obtain ⟨y, hy⟩ := hp.surjective b
  exact isCATZeroGroup_of_mulEquiv ((hp.fundamentalGroupEquiv ⟨y, hy⟩).trans (MulEquiv.inv' G).symm)
    ⟨Y, inferInstance, inferInstance, ⟨y⟩, inferInstance, isCATZero_of_locally hY hloc,
      isGeometricAction_of_isQuotientCoveringMap hp hiso⟩

end Group

end Checks.LocallyCATZero
