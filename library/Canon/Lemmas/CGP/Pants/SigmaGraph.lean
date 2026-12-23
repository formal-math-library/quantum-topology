/-
The ribbon graph of the pants.
-/
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.CGP.Pants.SigmaKeeping
import Canon.Lemmas.Manifold.SphereCone

/-!
# The ribbon graph of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}`

The drawing of the ribbons of non-zero exponent is carried into a model of the pants: the ribbons
coloured by `V_0` by the chart of the drawing for `k = l = 0`, and the tree of the other ribbons
and the coupon by the map `CGP.Pants.sigmaSpace` on a neighbourhood of the tree.

## Main definitions and results

* `CGP.Pants.sigmaNhd`, `CGP.Pants.sigmaChart`: the neighbourhood of the drawing and its chart
  in space.
* `CGP.Pants.Model.keptGraph`: the ribbon graph in a model of the pants, and
  `CGP.Pants.Model.sigmaRibbonGraph`: the one with all six ribbons.
* `CGP.Pants.Model.isProductEnd_sigma`: near the ends of the tree the embedding is a product
  with the collars.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set Filter

noncomputable section

namespace CGP.Pants

/-! ### The chart in space -/

/-- A neighbourhood of the tree on which `CGP.Pants.sigmaSpace` is an embedding. -/
def treeNhd : Set (ℝ × ℝ × ℝ) :=
  exists_sigmaNhd.choose

/-- The neighbourhood of the drawing: the tubes around the ribbons coloured by `V_0` and the
neighbourhood of the tree. -/
def sigmaNhd : Set (ℝ × ℝ × ℝ) :=
  leftNhd ∪ capNhd ∪ rightNhd ∪ treeNhd

open Classical in
/-- The chart in space of the drawing: the map of the tree below the second coordinate `1/4`,
and the chart of the drawing for `k = l = 0` above. -/
def sigmaChart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p.2.1 < 1 / 4 then sigmaSpace p else spaceChart p

/-- The neighbourhood of the tree is open, lies below the second coordinate `1/4`, and the map
embeds it into the part of the interior of the region above the height `1/2`. -/
theorem treeNhd_spec :
    IsOpen treeNhd ∧ ContDiffOn ℝ ∞ sigmaSpace treeNhd ∧ InjOn sigmaSpace treeNhd ∧
      (∀ p ∈ sigmaTree, 0 < p.2.2 → p.2.2 < 1 → p ∈ treeNhd) ∧
      (∀ p ∈ treeNhd, p.2.1 < 1 / 4 ∧
        0 < det3 (fderiv ℝ sigmaSpace p (1, 0, 0)) (fderiv ℝ sigmaSpace p (0, 1, 0))
          (fderiv ℝ sigmaSpace p (0, 0, 1)) ∧
        (sigmaSpace p).1 ^ 2 + (sigmaSpace p).2.1 ^ 2 + (sigmaSpace p).2.2 ^ 2 < 4 ^ 2 ∧
        1 < ((sigmaSpace p).1 + 2) ^ 2 + (sigmaSpace p).2.1 ^ 2 + (sigmaSpace p).2.2 ^ 2 ∧
        1 < ((sigmaSpace p).1 - 2) ^ 2 + (sigmaSpace p).2.1 ^ 2 + (sigmaSpace p).2.2 ^ 2 ∧
        1 / 2 < (sigmaSpace p).2.2) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 32 ∧ ∀ q : ℝ × ℝ, ∀ u ∈ Ioo (0 : ℝ) ε,
        (|q.1 - 1 / 4| < ε → |q.2 - 1 / 8| < ε → (q.1, q.2, u / 3) ∈ treeNhd) ∧
        (|q.1 - 3 / 4| < ε → |q.2 - 1 / 8| < ε → (q.1, q.2, u / 3) ∈ treeNhd) ∧
        (|q.1 - 1 / 2| < ε → |q.2 - 1 / 8| < ε → (q.1, q.2, 1 - u / 3) ∈ treeNhd) :=
  exists_sigmaNhd.choose_spec

/-- The neighbourhood of the drawing is open. -/
theorem isOpen_sigmaNhd : IsOpen sigmaNhd :=
  ((isOpen_leftNhd.union isOpen_capNhd).union isOpen_rightNhd).union treeNhd_spec.1

/-- A point of the neighbourhood is a point of the neighbourhood for `k = l = 0` above the
second coordinate `1/4`, where the chart is the one for `k = l = 0`, or a point of the
neighbourhood of the tree, where it is the map of the tree. -/
theorem sigmaNhd_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd) :
    (p ∈ nhd ∧ 1 / 4 < p.2.1 ∧ p ∉ couponNhd ∧ sigmaChart p = spaceChart p) ∨
      (p ∈ treeNhd ∧ p.2.1 < 1 / 4 ∧ sigmaChart p = sigmaSpace p) := by
  rcases hp with ((hp | hp) | hp) | hp
  · have h : (p.1 - 1 / 8) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2 := hp.1
    have hy : 1 / 4 < p.2.1 := by nlinarith [sq_nonneg (p.1 - 1 / 8)]
    refine Or.inl ⟨Or.inl (Or.inl (Or.inl hp)), hy, fun h' => ?_, if_neg (not_lt.2 hy.le)⟩
    linarith [(fst_bounds_of_mem_leftNhd hp).2, h'.1]
  · obtain ⟨-, -, hy, -, -, hz⟩ := capNhd_subset hp
    refine Or.inl ⟨Or.inl (Or.inl (Or.inr hp)), hy, fun h' => ?_, if_neg (not_lt.2 hy.le)⟩
    linarith [h'.2.2.2.2.1]
  · have h : (p.1 - 7 / 8) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2 := hp.1
    have hy : 1 / 4 < p.2.1 := by nlinarith [sq_nonneg (p.1 - 7 / 8)]
    refine Or.inl ⟨Or.inl (Or.inr hp), hy, fun h' => ?_, if_neg (not_lt.2 hy.le)⟩
    linarith [(fst_bounds_of_mem_rightNhd hp).1, h'.2.1]
  · exact Or.inr ⟨hp, (treeNhd_spec.2.2.2.2.1 p hp).1, if_pos (treeNhd_spec.2.2.2.2.1 p hp).1⟩

/-- A point of the neighbourhood for `k = l = 0` above the second coordinate `1/4` and away
from the box of the coupon is a point of the neighbourhood, with the same chart. -/
theorem mem_sigmaNhd_of_mem_nhd {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) (hy : 1 / 4 < p.2.1)
    (hc : p ∉ couponNhd) : p ∈ sigmaNhd ∧ sigmaChart p = spaceChart p := by
  refine ⟨?_, if_neg (not_lt.2 hy.le)⟩
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact absurd hp hc

/-- A point of the neighbourhood of the tree is a point of the neighbourhood, with the map of
the tree. -/
theorem mem_sigmaNhd_of_mem_treeNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ treeNhd) :
    p ∈ sigmaNhd ∧ sigmaChart p = sigmaSpace p :=
  ⟨Or.inr hp, if_pos (treeNhd_spec.2.2.2.2.1 p hp).1⟩

/-- The chart takes its values in the interior of the region. -/
theorem sigmaChart_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd) :
    (sigmaChart p).1 ^ 2 + (sigmaChart p).2.1 ^ 2 + (sigmaChart p).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((sigmaChart p).1 + 2) ^ 2 + (sigmaChart p).2.1 ^ 2 + (sigmaChart p).2.2 ^ 2 ∧
      1 < ((sigmaChart p).1 - 2) ^ 2 + (sigmaChart p).2.1 ^ 2 + (sigmaChart p).2.2 ^ 2 := by
  rcases sigmaNhd_cases hp with ⟨h, -, -, e⟩ | ⟨h, -, e⟩
  · rw [e]; exact spaceChart_mem h
  · rw [e]
    obtain ⟨-, -, h1, h2, h3, -⟩ := treeNhd_spec.2.2.2.2.1 p h
    exact ⟨h1, h2, h3⟩

/-- The chart agrees near each point of the neighbourhood with one of the two maps. -/
theorem sigmaChart_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd) :
    (p ∈ nhd ∧ sigmaChart =ᶠ[𝓝 p] spaceChart) ∨
      (p ∈ treeNhd ∧ sigmaChart =ᶠ[𝓝 p] sigmaSpace) := by
  rcases sigmaNhd_cases hp with ⟨h, hy, -, -⟩ | ⟨h, hy, -⟩
  · refine Or.inl ⟨h, ?_⟩
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds
      (show (1 / 4 : ℝ) < (Prod.fst ∘ Prod.snd) p from hy)] with q hq
    exact if_neg (not_lt.2 (le_of_lt hq))
  · refine Or.inr ⟨h, ?_⟩
    filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds
      (show (Prod.fst ∘ Prod.snd) p < (1 / 4 : ℝ) from hy)] with q hq
    exact if_pos hq

/-- The chart is smooth. -/
theorem contDiffOn_sigmaChart : ContDiffOn ℝ ∞ sigmaChart sigmaNhd := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  rcases sigmaChart_eventuallyEq hp with ⟨h, e⟩ | ⟨h, e⟩
  · exact (contDiffOn_spaceChart.contDiffAt (isOpen_nhd.mem_nhds h)).congr_of_eventuallyEq e
  · exact (treeNhd_spec.2.1.contDiffAt (treeNhd_spec.1.mem_nhds h)).congr_of_eventuallyEq e

/-- The chart preserves the orientation of space. -/
theorem preservesAt_sigmaChart {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) sigmaChart p := by
  rcases sigmaChart_eventuallyEq hp with ⟨h, e⟩ | ⟨h, e⟩
  · exact (preservesAt_spaceChart h).congr_of_eventuallyEq e.symm
  · apply preservesAt_of_det3_fderiv_pos
    rw [e.fderiv_eq]
    exact (treeNhd_spec.2.2.2.2.1 p h).2.1

/-- The tubes around the ribbons coloured by `V_0` go to points of height less than `1/2`. -/
theorem spaceChart_height_lt {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) (hc : p ∉ couponNhd) :
    (spaceChart p).2.2 < 1 / 2 := by
  have line : ∀ u : ℝ × ℝ × ℝ, u ∈ lineDomain → |(lineTube u).2.2| < 1 / 2 := by
    intro u ⟨h, h0, h1⟩
    have ha : |u.1| < 1 / 16 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg u.2.1]) (by norm_num)
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    have s0 := lineStep_nonneg u.2.2
    have s1 := lineStep_le_one u.2.2
    show |(1 + u.2.2 + 2 * lineStep u.2.2) * u.1| < 1 / 2
    rw [abs_lt]
    constructor <;> nlinarith
  rcases hp with ((hp | hp) | hp) | hp
  · rw [spaceChart_of_mem_leftNhd hp]
    exact (abs_lt.1 (line _ hp)).2
  · rw [spaceChart_of_mem_capNhd hp]
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hp
    rw [capChart_capMap_cubeTube hu]
    have hb := UnitBall.ballScale_pos u.1
    have hb1 := ballScale_lt_one hu.1
    have h1 : |u.2.2| < 1 / 8 :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hu.2) (by norm_num)
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    show (2 - UnitBall.ballScale u.1) * u.2.2 / 2 < 1 / 2
    nlinarith
  · rw [spaceChart_of_mem_rightNhd hp]
    have h' : ((-(p.1 - 7 / 8), p.2.1 - 1 / 2, p.2.2) : ℝ × ℝ × ℝ) ∈ lineDomain := by
      refine ⟨?_, hp.2.1, hp.2.2⟩
      have h : (p.1 - 7 / 8) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2 := hp.1
      show (-(p.1 - 7 / 8)) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2
      rwa [neg_sq]
    exact (abs_lt.1 (line _ h')).2
  · exact absurd hp hc

/-- The chart is injective. -/
theorem injOn_sigmaChart : InjOn sigmaChart sigmaNhd := by
  intro p hp q hq h
  rcases sigmaNhd_cases hp with ⟨hp', -, hpc, ep⟩ | ⟨hp', -, ep⟩ <;>
    rcases sigmaNhd_cases hq with ⟨hq', -, hqc, eq⟩ | ⟨hq', -, eq⟩ <;>
    rw [ep, eq] at h
  · exact injOn_spaceChart hp' hq' h
  · have h1 := spaceChart_height_lt hp' hpc
    have h2 := (treeNhd_spec.2.2.2.2.1 q hq').2.2.2.2.2
    rw [h] at h1
    linarith
  · have h1 := spaceChart_height_lt hq' hqc
    have h2 := (treeNhd_spec.2.2.2.2.1 p hp').2.2.2.2.2
    rw [← h] at h1
    linarith
  · exact treeNhd_spec.2.2.1 hp' hq' h

variable {r : ℕ} [NeZero r] {k l j : ℤ}

/-- The part of the drawing in the open cube lies in the neighbourhood. -/
theorem support_sigmaDiagram_subset {h : j = k + l} :
    (sigmaDiagram r k l j h).support ∩ openCube ⊆ sigmaNhd := by
  rintro p ⟨hp, hc⟩
  rcases mem_support_sigmaDiagram.1 hp with ⟨ρ, s, hs, rfl⟩ | hT
  · fin_cases ρ
    · have hs' := (vertical_mem_openCube_iff (by norm_num) (by norm_num)).1 hc
      exact Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd hs')))
    · exact Or.inl (Or.inl (Or.inr (capArc_mem_capNhd ((capArc_mem_openCube_iff hs).1 hc))))
    · have hs' := (vertical_mem_openCube_iff (by norm_num) (by norm_num)).1 hc
      exact Or.inl (Or.inr (strand_two_mem_rightNhd hs'))
  · exact Or.inr (treeNhd_spec.2.2.2.1 p hT hc.2.1 hc.2.2)

/-! ### The maps at the three ends of the tree -/

/-- The point of the unit sphere above the point `q` of the square, read in the coordinates
`m (x - x₀)` and `n (y - 1/8)`. -/
def sigmaEndVector (x₀ m n : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[m * (q.1 - x₀), n * (q.2 - 1 / 8),
    Real.sqrt (1 - ((m * (q.1 - x₀)) ^ 2 + (n * (q.2 - 1 / 8)) ^ 2))]

/-- The map of the square to the sphere near an end of the tree. -/
def sigmaEndMap (x₀ m n : ℝ) (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.SphereCone.radial topPole (sigmaEndVector x₀ m n q)

/-- Where the two coordinates have squares of sum less than `1` the map is given by the vector
and is differentiable. -/
theorem sigmaEndMap_spec {x₀ m n : ℝ} {q : ℝ × ℝ}
    (hq : (m * (q.1 - x₀)) ^ 2 + (n * (q.2 - 1 / 8)) ^ 2 < 1) :
    ((sigmaEndMap x₀ m n q).1 : EuclideanSpace ℝ (Fin 3)) = sigmaEndVector x₀ m n q ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sigmaEndMap x₀ m n) q := by
  have h : ‖sigmaEndVector x₀ m n q‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [sigmaEndVector, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hne : sigmaEndVector x₀ m n q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  constructor
  · have h1 := Manifold.SphereCone.coe_radial topPole hne
    rw [h, inv_one, one_smul] at h1
    exact h1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hr : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡 2) ∞
      (Manifold.SphereCone.radial (E := EuclideanSpace ℝ (Fin (2 + 1))) topPole)
      (sigmaEndVector x₀ m n q) :=
    (Manifold.SphereCone.contMDiffOn_radial _).contMDiffAt (isOpen_ne.mem_nhds hne)
  have hc : ContDiffAt ℝ ∞ (sigmaEndVector x₀ m n) q := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => m * (q.1 - x₀)) q := by fun_prop
      simpa [sigmaEndVector] using h
    · have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => n * (q.2 - 1 / 8)) q := by fun_prop
      simpa [sigmaEndVector] using h
    · have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
          Real.sqrt (1 - ((m * (q.1 - x₀)) ^ 2 + (n * (q.2 - 1 / 8)) ^ 2))) q :=
        ContDiffAt.sqrt (by fun_prop) (by linarith)
      simpa [sigmaEndVector] using h
  exact (hr.comp q hc.contMDiffAt).mdifferentiableAt (by simp)

/-- The map sends the end to the top of the sphere, and the vector `(0, f)`, where `n f = -1`,
to minus the framing of the marked point there. -/
theorem sigmaEndMap_base {x₀ m n f : ℝ} (hf : n * f = -1) (i : ℤ) :
    sigmaEndMap x₀ m n (x₀, 1 / 8) = (sphereTopMark r i).pt ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sigmaEndMap x₀ m n) (x₀, 1 / 8) (0, f) =
        -(sphereTopMark r i).vec := by
  have h0 : (m * (((x₀, 1 / 8) : ℝ × ℝ).1 - x₀)) ^ 2 +
      (n * (((x₀, 1 / 8) : ℝ × ℝ).2 - 1 / 8)) ^ 2 < 1 := by simp
  obtain ⟨hv, hd⟩ := sigmaEndMap_spec h0
  have hpt : sigmaEndMap x₀ m n (x₀, 1 / 8) = (sphereTopMark r i).pt := by
    apply Subtype.ext
    rw [hv]
    show _ = (topPole.1 : EuclideanSpace ℝ (Fin 3))
    ext c
    fin_cases c <;> simp [sigmaEndVector, topPole]
  refine ⟨hpt, ?_⟩
  have key := UnitBall.Model.spaceVector_mfderiv hd (0, f)
  rw [hpt] at key
  have hev : (fun q => ((sigmaEndMap x₀ m n q).1 : EuclideanSpace ℝ (Fin 3)))
      =ᶠ[𝓝 (x₀, 1 / 8)] sigmaEndVector x₀ m n := by
    have hU : IsOpen {q : ℝ × ℝ | (m * (q.1 - x₀)) ^ 2 + (n * (q.2 - 1 / 8)) ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hU.mem_nhds h0] with q hq
    exact (sigmaEndMap_spec hq).1
  have hdv : DifferentiableAt ℝ (sigmaEndVector x₀ m n) (x₀, 1 / 8) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have hval : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → _)
        (sigmaEndMap x₀ m n (x₀, 1 / 8)) := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      exact (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
    exact (hval.comp _ hd).differentiableAt
  rw [hev.fderiv_eq] at key
  have hl : HasDerivAt (fun t : ℝ => ((x₀, 1 / 8) : ℝ × ℝ) + t • ((0 : ℝ), f))
      ((0 : ℝ), f) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), f)).const_add
      ((x₀, 1 / 8) : ℝ × ℝ)
  have h1 : HasDerivAt (fun t : ℝ => sigmaEndVector x₀ m n ((x₀, 1 / 8) + t • ((0 : ℝ), f)))
      (fderiv ℝ (sigmaEndVector x₀ m n) (x₀, 1 / 8) (0, f)) 0 :=
    hdv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h3 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) 0 0 := by
    have h4 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1
    simpa using h4.sqrt (by simp)
  have h2 : HasDerivAt (fun t : ℝ => sigmaEndVector x₀ m n ((x₀, 1 / 8) + t • ((0 : ℝ), f)))
      (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
    have h5 := UnitBall.Model.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (hasDerivAt_id (0 : ℝ)).neg h3
    convert h5 using 1
    · funext t
      have e : n * (t * f) = -t := by rw [mul_left_comm, hf, mul_neg_one]
      simp [sigmaEndVector, e]
    · ext c
      fin_cases c <;> simp
  rw [h1.unique h2] at key
  apply spaceVector_injective (sphereTopMark r i).pt
  rw [map_neg]
  exact key.trans (congrArg Neg.neg
    (spaceVector_sphereTangent topPole _ (inner_single_one topPole_one)).symm)

/-! ### The graph in a model -/

namespace Model

variable (B : Model)

/-- The embedding of the neighbourhood of the drawing into the pants. -/
def sigmaEmb (p : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (sigmaChart p)

/-- On the neighbourhood, `ι` reads the embedding as the chart in space. -/
theorem ι_sigmaEmb {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd) : B.ι (B.sigmaEmb p) = sigmaChart p :=
  B.ι_σ (sigmaChart_mem hp).1.le (sigmaChart_mem hp).2.1.le (sigmaChart_mem hp).2.2.le

/-- The embedding is smooth. -/
theorem contMDiffOn_sigmaEmb :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.sigmaEmb sigmaNhd :=
  B.contMDiffOn_σ.comp (contMDiffOn_iff_contDiffOn.2 contDiffOn_sigmaChart)
    fun _ hq => sigmaChart_mem hq

/-- The embedding is injective. -/
theorem injOn_sigmaEmb : InjOn B.sigmaEmb sigmaNhd := by
  intro p hp q hq h
  have h' := congrArg B.ι h
  rw [B.ι_sigmaEmb hp, B.ι_sigmaEmb hq] at h'
  exact injOn_sigmaChart hp hq h'

/-- The embedding preserves orientation. -/
theorem preservesAt_sigmaEmb {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.W.orientation B.sigmaEmb p := by
  have hmem := sigmaChart_mem hp
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ (sigmaChart p) :=
    (B.contMDiffOn_σ.contMDiffAt (isOpen_interior.mem_nhds hmem)).mdifferentiableAt
      (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sigmaChart p :=
    ((contDiffOn_sigmaChart.contDiffAt (isOpen_sigmaNhd.mem_nhds hp)).differentiableAt
      (by simp)).mdifferentiableAt
  exact Manifold.Orientation.PreservesAt.comp
    (B.preservesAt_σ (sigmaChart p) hmem.1 hmem.2.1 hmem.2.2) (preservesAt_sigmaChart hp) hσ hc

/-- The differential of `ι` after that of the embedding is that of the chart in space. -/
theorem mfderiv_ι_sigmaEmb {x : ℝ × ℝ × ℝ} (hx : x ∈ sigmaNhd) (w : ℝ × ℝ × ℝ) :
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.sigmaEmb x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.sigmaEmb x w) = fderiv ℝ sigmaChart x w := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.sigmaEmb x) :=
    (B.isSpaceModel.1 (B.sigmaEmb x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.sigmaEmb x :=
    ((B.contMDiffOn_sigmaEmb x hx).contMDiffAt
      (isOpen_sigmaNhd.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : (B.ι ∘ B.sigmaEmb) =ᶠ[𝓝 x] sigmaChart := by
    filter_upwards [isOpen_sigmaNhd.mem_nhds hx] with y hy
    exact B.ι_sigmaEmb hy
  have h4 := mfderiv_comp x h1 h2
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv] at h4
  rw [h4]
  rfl

omit [NeZero r] in
/-- A product end of the embedding for `k = l = 0` above the second coordinate `1/4` is one of
the new embedding. -/
theorem isProductEnd_sigma_of_chart {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → B.W.carrier} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {P : MarkedPoint r F}
    (h : IsProductEnd c nhd B.chart top a P) (hy : 1 / 4 < a.1.2) :
    IsProductEnd c sigmaNhd B.sigmaEmb top a P := by
  obtain ⟨hc, hd, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hform⟩ := h
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), k u ∉ Ioo (9 / 16 : ℝ) (15 / 16) := by
    cases top
    · filter_upwards [hlim.eventually (eventually_lt_nhds
        (show level false < (9 / 16 : ℝ) by norm_num [level]))] with u hu h
      linarith [h.1]
    · filter_upwards [hlim.eventually (eventually_gt_nhds
        (show (15 / 16 : ℝ) < level true by norm_num [level]))] with u hu h
      linarith [h.2]
  obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨hc, hd, g, k, U ∩ {q | 1 / 4 < q.2}, min δ δ',
    hU.inter (isOpen_lt continuous_const continuous_snd), ⟨haU, hy⟩, lt_min hδ hδ',
    hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
    fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hlim, hg, hdg,
    fun q hq u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hform q hq.1 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have hc : ((q.1, q.2, k u) : ℝ × ℝ × ℝ) ∉ couponNhd := fun h' =>
    hsub ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩ ⟨h'.2.2.2.2.1, h'.2.2.2.2.2⟩
  obtain ⟨h3, h4⟩ := mem_sigmaNhd_of_mem_nhd h1 hq.2 hc
  refine ⟨h3, ?_⟩
  rw [sigmaEmb, h4]
  exact h2

omit [NeZero r] in
/-- If near an end of the tree over `(x₀, 1/8)` the map of the tree at the height `k u` over `q`
is the image under `ι` of the point of the collar `c` at depth `u` over `g q`, then there the
embedding is a product with the collar. -/
theorem isProductEnd_of_tree {F : ClosedOrientedManifold 2}
    (c : EuclideanHalfSpace 1 × F.carrier → B.W.carrier) (top : Bool) {k : ℝ → ℝ}
    (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ)
    (hk01 : ∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1)
    (hk0 : k 0 = level top) (x₀ : ℝ) {v : ℝ × ℝ} {V : WeightModuleB r} {d : Bool}
    (P : MarkedPoint r F) (g : ℝ × ℝ → F.carrier)
    (hc : V = P.colour) (hd : d = P.positive) (hg : g (x₀, 1 / 8) = P.pt)
    (hdg : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (x₀, 1 / 8) v = -P.vec)
    (hform : ∀ q : ℝ × ℝ, |q.1 - x₀| < δ → |q.2 - 1 / 8| < δ →
      ∀ u ∈ Ioo (0 : ℝ) δ, ((q.1, q.2, k u) : ℝ × ℝ × ℝ) ∈ treeNhd ∧
        sigmaSpace (q.1, q.2, k u) = B.ι (c (Manifold.halfLineMk u, g q))) :
    IsProductEnd c sigmaNhd B.sigmaEmb top ((x₀, 1 / 8), v, V, d) P := by
  refine ⟨hc, hd, g, k, {q | |q.1 - x₀| < δ ∧ |q.2 - 1 / 8| < δ}, δ,
    (isOpen_lt (f := fun q : ℝ × ℝ => |q.1 - x₀|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun q : ℝ × ℝ => |q.2 - 1 / 8|) (by fun_prop) continuous_const),
    by simp [hδ], hδ, hk.continuousOn, hk01, ?_, hg, hdg, ?_⟩
  · have h : Tendsto k (𝓝 0) (𝓝 (k 0)) := hk.continuousAt.tendsto
    rw [hk0] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := hform q hq.1 hq.2 u hu
    obtain ⟨h3, h4⟩ := mem_sigmaNhd_of_mem_treeNhd h1
    refine ⟨h3, ?_⟩
    rw [sigmaEmb, h4, h2, B.σ_ι]

/-- At the three ends of the tree the embedding is a product with the collars over the marked
points coloured by the modules `σ`. -/
theorem isProductEnd_sigma (r : ℕ) [NeZero r] (k l j : ℤ) :
    IsProductEnd B.W.inCollar sigmaNhd B.sigmaEmb false
        ((1 / 4, 1 / 8), (0, -1), sigmaModule r k, true)
        (MarkedPoint.inl (S' := ClosedOrientedManifold.sphere 2) (sphereTopMark r k)) ∧
      IsProductEnd B.W.inCollar sigmaNhd B.sigmaEmb false
        ((3 / 4, 1 / 8), (0, -1), sigmaModule r l, true)
        (MarkedPoint.inr (S := ClosedOrientedManifold.sphere 2) (sphereTopMark r l)) ∧
      IsProductEnd B.W.outCollar sigmaNhd B.sigmaEmb true
        ((1 / 2, 1 / 8), (0, -4), sigmaModule r j, true) (sphereTopMark r j) := by
  obtain ⟨ε, hε, hε', hbox⟩ := treeNhd_spec.2.2.2.2.2
  have hin : ∀ (x₀ : ℝ) (q : ℝ × ℝ), |q.1 - x₀| < ε → |q.2 - 1 / 8| < ε →
      ∀ m n : ℝ, |m| ≤ 8 → |n| ≤ 1 → (m * (q.1 - x₀)) ^ 2 + (n * (q.2 - 1 / 8)) ^ 2 < 1 := by
    intro x₀ q h1 h2 m n hm hn
    have a1 : |m * (q.1 - x₀)| ≤ 8 * (1 / 32) := by
      rw [abs_mul]
      exact mul_le_mul hm (h1.le.trans hε') (abs_nonneg _) (by norm_num)
    have a2 : |n * (q.2 - 1 / 8)| ≤ 1 * (1 / 32) := by
      rw [abs_mul]
      exact mul_le_mul hn (h2.le.trans hε') (abs_nonneg _) (by norm_num)
    nlinarith [sq_abs (m * (q.1 - x₀)), sq_abs (n * (q.2 - 1 / 8)),
      abs_nonneg (m * (q.1 - x₀)), abs_nonneg (n * (q.2 - 1 / 8))]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hb, hdb⟩ := sigmaEndMap_base (r := r) (x₀ := 1 / 4) (m := 8) (n := 1) (f := -1)
      (by norm_num) k
    refine B.isProductEnd_of_tree B.W.inCollar false (k := fun u => u / 3) (by fun_prop) hε
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by simp [level]) (1 / 4) _
      (Sum.inl ∘ sigmaEndMap (1 / 4) 8 1) rfl rfl (congrArg Sum.inl hb) ?_ ?_
    · have h := Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ))
        (M' := (ClosedOrientedManifold.sphere 2).carrier) (sigmaEndMap (1 / 4) 8 1)
        (1 / 4, 1 / 8)
      exact (congrArg (fun L => L (0, -1)) h).trans hdb
    intro q h1 h2 u hu
    have hm := (hbox q u hu).1 h1 h2
    obtain ⟨hv, -⟩ := sigmaEndMap_spec (hin _ q h1 h2 8 1 (by norm_num) (by norm_num))
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; linarith [hu.2])
      (sigmaEndMap (1 / 4) 8 1 q)).1
    rw [hcoord, hv] at hι
    refine ⟨hm, Eq.trans ?_ hι.symm⟩
    have hq := abs_lt.1 h1
    simp only [sigmaSpace, sigmaCentre_eq.1 (show q.1 ≤ 3 / 8 by linarith),
      sigmaLow_of_le (show u / 3 ≤ 1 / 18 by linarith [hu.2]),
      sigmaHigh_of_le (show u / 3 ≤ 11 / 12 by linarith [hu.2])]
    simp only [mul_one, mul_zero, zero_mul, sub_zero, add_zero, Real.sqrt_one, sigmaX, sigmaZ,
      sigmaEndVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e : (8 * q.1 - 4 - -2) ^ 2 + (q.2 - 1 / 8) ^ 2 =
        (8 * (q.1 - 1 / 4)) ^ 2 + (1 * (q.2 - 1 / 8)) ^ 2 := by ring
    refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
    simp only [e]
    ring
  · obtain ⟨hb, hdb⟩ := sigmaEndMap_base (r := r) (x₀ := 3 / 4) (m := 8) (n := 1) (f := -1)
      (by norm_num) l
    refine B.isProductEnd_of_tree B.W.inCollar false (k := fun u => u / 3) (by fun_prop) hε
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by simp [level]) (3 / 4) _
      (Sum.inr ∘ sigmaEndMap (3 / 4) 8 1) rfl rfl (congrArg Sum.inr hb) ?_ ?_
    · have h := Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ))
        (M := (ClosedOrientedManifold.sphere 2).carrier) (sigmaEndMap (3 / 4) 8 1)
        (3 / 4, 1 / 8)
      exact (congrArg (fun L => L (0, -1)) h).trans hdb
    intro q h1 h2 u hu
    have hm := (hbox q u hu).2.1 h1 h2
    obtain ⟨hv, -⟩ := sigmaEndMap_spec (hin _ q h1 h2 8 1 (by norm_num) (by norm_num))
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; linarith [hu.2])
      (sigmaEndMap (3 / 4) 8 1 q)).2.1
    rw [hcoord, hv] at hι
    refine ⟨hm, Eq.trans ?_ hι.symm⟩
    have hq := abs_lt.1 h1
    simp only [sigmaSpace, sigmaCentre_eq.2 (show 5 / 8 ≤ q.1 by linarith),
      sigmaLow_of_le (show u / 3 ≤ 1 / 18 by linarith [hu.2]),
      sigmaHigh_of_le (show u / 3 ≤ 11 / 12 by linarith [hu.2])]
    simp only [mul_one, mul_zero, zero_mul, sub_zero, add_zero, Real.sqrt_one, sigmaX, sigmaZ,
      sigmaEndVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e : (8 * q.1 - 4 - 2) ^ 2 + (q.2 - 1 / 8) ^ 2 =
        (8 * (q.1 - 3 / 4)) ^ 2 + (1 * (q.2 - 1 / 8)) ^ 2 := by ring
    refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
    simp only [e]
    ring
  · obtain ⟨hb, hdb⟩ := sigmaEndMap_base (r := r) (x₀ := 1 / 2) (m := 2) (n := 1 / 4) (f := -4)
      (by norm_num) j
    refine B.isProductEnd_of_tree B.W.outCollar true (k := fun u => 1 - u / 3) (by fun_prop) hε
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by simp [level]) (1 / 2) _
      (sigmaEndMap (1 / 2) 2 (1 / 4)) rfl rfl hb hdb ?_
    intro q h1 h2 u hu
    have hm := (hbox q u hu).2.2 h1 h2
    obtain ⟨hv, -⟩ := sigmaEndMap_spec (hin _ q h1 h2 2 (1 / 4) (by norm_num) (by norm_num))
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    have hι := (B.ι_collar (Manifold.halfLineMk u) (by rw [hcoord]; linarith [hu.2])
      (sigmaEndMap (1 / 2) 2 (1 / 4) q)).2.2
    rw [hcoord, hv] at hι
    refine ⟨hm, Eq.trans ?_ hι.symm⟩
    simp only [sigmaSpace, sigmaLow_of_ge (show 1 / 12 ≤ 1 - u / 3 by linarith [hu.2]),
      sigmaHigh_of_ge (show 23 / 24 ≤ 1 - u / 3 by linarith [hu.2])]
    simp only [mul_one, mul_zero, zero_mul, sub_zero, add_zero, Real.sqrt_one, sigmaX, sigmaZ,
      sigmaEndVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e : ((8 * q.1 - 4) ^ 2 + (q.2 - 1 / 8) ^ 2) / 16 =
        (2 * (q.1 - 1 / 2)) ^ 2 + (1 / 4 * (q.2 - 1 / 8)) ^ 2 := by ring
    refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
    simp only [e]
    ring

/-- The ribbon graph of the pants on the kept ribbons: their drawing, carried into the pants by
the embedding. -/
def keptGraph {h : j = k + l} (K : Keeping r k l j h) :
    CobordismGraph (S := (sphere r k).sum (sphere r l)) (S' := sphere r j) B.W where
  bottom := K.kept.face false
  top := K.kept.face true
  diagram := K.diagram
  nhd := sigmaNhd
  chart _ := B.sigmaEmb
  isOpen_nhd := isOpen_sigmaNhd
  support_subset_nhd := fun _ hp => support_sigmaDiagram_subset ⟨K.support_subset hp.1, hp.2⟩
  contMDiffOn_chart _ := B.contMDiffOn_sigmaEmb
  injOn_chart _ := B.injOn_sigmaEmb
  preservesAt_chart _ _ hp := B.preservesAt_sigmaEmb hp
  bottom_end := by
    have hne : sigmaNhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    obtain ⟨-, -, -, -, p3, p4, -⟩ := Keeping.sigmaStrand_ends
    intro a ha
    rcases K.kept.mem_of_mem_face ha with (rfl | rfl | rfl | rfl) | rfl | rfl
    · exact ⟨MarkedPoint.inl (sphereLeftMark r), Or.inl ⟨_, Or.inl (Or.inl rfl), rfl⟩, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_one (by norm_num)⟩
    · exact ⟨MarkedPoint.inl (sphereRightMark r), Or.inl ⟨_, Or.inl (Or.inr rfl), rfl⟩, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_two (by norm_num)⟩
    · exact ⟨MarkedPoint.inr (sphereLeftMark r), Or.inr ⟨_, Or.inl (Or.inl rfl), rfl⟩, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_three (by norm_num)⟩
    · exact ⟨MarkedPoint.inr (sphereRightMark r), Or.inr ⟨_, Or.inl (Or.inr rfl), rfl⟩, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_four (by norm_num)⟩
    · exact ⟨MarkedPoint.inl (sphereTopMark r k),
        Or.inl ⟨_, Or.inr ⟨K.exponent_ne_zero_of_mem_face ha p3, rfl⟩, rfl⟩, hne,
        (B.isProductEnd_sigma r k l j).1⟩
    · exact ⟨MarkedPoint.inr (sphereTopMark r l),
        Or.inr ⟨_, Or.inr ⟨K.exponent_ne_zero_of_mem_face ha p4, rfl⟩, rfl⟩, hne,
        (B.isProductEnd_sigma r k l j).2.1⟩
  marks_bottom := by
    have hne : sigmaNhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    obtain ⟨p0, p1, p1', p2, p3, p4, -⟩ := Keeping.sigmaStrand_ends
    rintro p (⟨m, (rfl | rfl) | ⟨hk, rfl⟩, rfl⟩ | ⟨m, (rfl | rfl) | ⟨hl, rfl⟩, rfl⟩)
    · exact ⟨((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
        K.mem_face (Or.inl (Or.inl rfl)) one_ne_zero p0, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_one (by norm_num)⟩
    · exact ⟨((3 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        K.mem_face (Or.inl (Or.inr (Or.inl rfl))) one_ne_zero p1, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_two (by norm_num)⟩
    · exact ⟨((1 / 4, 1 / 8), (0, -1), sigmaModule r k, true),
        K.mem_face (ρ := 3) (Or.inr (Or.inl rfl)) hk p3, hne, (B.isProductEnd_sigma r k l j).1⟩
    · exact ⟨((5 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
        K.mem_face (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) one_ne_zero p1', hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_three (by norm_num)⟩
    · exact ⟨((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        K.mem_face (Or.inl (Or.inr (Or.inr (Or.inr rfl)))) one_ne_zero p2, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_bottom_four (by norm_num)⟩
    · exact ⟨((3 / 4, 1 / 8), (0, -1), sigmaModule r l, true),
        K.mem_face (ρ := 4) (Or.inr (Or.inr rfl)) hl p4, hne, (B.isProductEnd_sigma r k l j).2.1⟩
  top_end := by
    have hne : sigmaNhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    obtain ⟨-, -, -, -, -, -, -, -, p5⟩ := Keeping.sigmaStrand_ends
    intro a ha
    rcases K.kept.mem_of_mem_face ha with (rfl | rfl) | rfl
    · exact ⟨sphereLeftMark r, Or.inl (Or.inl rfl), hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_top_one (by norm_num)⟩
    · exact ⟨sphereRightMark r, Or.inl (Or.inr rfl), hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_top_four (by norm_num)⟩
    · exact ⟨sphereTopMark r j, Or.inr ⟨K.exponent_ne_zero_of_mem_face ha p5, rfl⟩, hne,
        (B.isProductEnd_sigma r k l j).2.2⟩
  marks_top := by
    have hne : sigmaNhd.Nonempty :=
      ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
    obtain ⟨-, -, -, -, -, -, q0, q2, p5⟩ := Keeping.sigmaStrand_ends
    rintro p ((rfl | rfl) | ⟨hj, rfl⟩)
    · exact ⟨((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
        K.mem_face (top := true) (Or.inl (Or.inl rfl)) one_ne_zero q0, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_top_one (by norm_num)⟩
    · exact ⟨((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        K.mem_face (top := true) (Or.inl (Or.inr rfl)) one_ne_zero q2, hne,
        B.isProductEnd_sigma_of_chart B.isProductEnd_top_four (by norm_num)⟩
    · exact ⟨((1 / 2, 1 / 8), (0, -4), sigmaModule r j, true),
        K.mem_face (top := true) (ρ := 5) (Or.inr rfl) hj p5, hne,
        (B.isProductEnd_sigma r k l j).2.2⟩

variable (r k l j) in
/-- The ribbon graph of the pants with non-zero exponents, which has all six ribbons. -/
abbrev sigmaRibbonGraph (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0) (hj : j ≠ 0) :
    CobordismGraph (S := (sphere r k).sum (sphere r l)) (S' := sphere r j) B.W :=
  B.keptGraph (Keeping.full r k l j h hk hl hj)

end Model

end CGP.Pants
