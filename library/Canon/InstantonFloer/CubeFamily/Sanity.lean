/-
Tests for the families of metrics over a cube and their perturbations.
-/
import Canon.InstantonFloer.CubeFamily
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Metric
import Canon.Lemmas.InstantonFloer.CircleBirth
import Canon.Lemmas.InstantonFloer.ConeAngle
import Canon.Lemmas.InstantonFloer.ConstantPerturbation
import Canon.Lemmas.InstantonFloer.ConstantSolutions
import Canon.Lemmas.InstantonFloer.GaugeClass
import Canon.Lemmas.InstantonFloer.PieceBumps
import Canon.Lemmas.InstantonFloer.SaddlePair
import Canon.Lemmas.InstantonFloer.SplitLink.ScaledData
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure
import Canon.Lemmas.FurtherProofs.SingularCube.SmoothTerms
import Canon.Lemmas.InstantonFloer.ConnectionClass
import Canon.Lemmas.InstantonFloer.SphereCaps
import Canon.Lemmas.InstantonFloer.SaddleCaps

/-!
# Tests for the families over a cube

Families of metrics, in `SingularInstanton.IsFamilyStructure`:

* Two saddles in `ℝ × S³` with pieces in two closed balls are an example.
* It fails for balls that overlap, for open balls, for one piece with both saddles, for cylinders,
  for the birth of a circle, for metrics without the cone angle, and for metrics that are not
  products before, after or between the pieces.
* There is one critical point for each piece, which moves with it.  Where no piece is in progress
  the metric is a product, and simultaneous translations act.

Perturbations of these families, in `SingularInstanton.IsFamilyPerturbation`:

* Examples are cubes of cylinders over a link without critical points, whose metrics change in balls
  during the pieces, with any holonomy perturbation in the collars before and after the pieces.  Two
  unlinked circles with an arc carry such a square.
* Over a point the perturbation is that of the link.  At the ends and in long cylinders the
  functions are the perturbations of the links there, and near broken metrics those of the factors.
  Their values are smooth in `τ` and `t`.
* It fails for secondary perturbations early, late, at the end of a piece or in the middle of a
  cylinder, for functions that do not move with the pieces, have kinks or see the connection off the
  slice, for other functions along an edge, for metrics that do not move, and for solutions that are
  not regular.
-/
namespace SingularInstanton.CubeFamilySanity

open scoped ContDiff Quaternion RealInnerProductSpace Topology

section Metrics

open Filter Function FurtherProofs.SingularCube Set
open InstantonFloer.CubeExample (saddleTime)
open Supplements.InstantonFamilies

/-! ### Two saddles -/

/-- The first and the last vertex of a cube differ in all the coordinates. -/
theorem differing_one_zero {N : ℕ} : differing (1 : Fin N → Fin 2) 0 = Finset.univ := by
  simp [differing]

/-- Each of the two saddles is one. -/
theorem isTimeSaddle_saddles (i : Fin 2) : IsTimeSaddle (SaddlePair.surface saddleTime saddleTime)
    (1 / 2, (![1, -1] : Fin 2 → ℍ[ℝ]) i) :=
  ⟨SaddlePair.critical_surface i, SaddlePair.exists_curve i⟩

/-- **A saddle is a critical point**: on a cylinder the time has none.  There are curves on it that
stop at the point and then go up like `s²` or down like `-s²`. -/
theorem not_isTimeSaddle_cylinder (K : Set ℍ[ℝ]) (p : ℝ × ℍ[ℝ]) :
    ¬IsTimeSaddle {p : ℝ × ℍ[ℝ] | p.2 ∈ K} p := fun h =>
  one_ne_zero (α := ℝ) (h.1.2 (fun s => (p.1 + s, p.2)) (1, 0) (by simp) (fun _ => h.1.1)
    (((hasDerivAt_id _).const_add _).prodMk (hasDerivAt_const _ _)))

/-- **Two saddles** in disjoint balls form a family over a square. -/
theorem isFamilyStructure_saddles {c : ℝ} (h0 : 0 < c) (hc : c < 1 / 2) :
    IsFamilyStructure 1 0 (saddleCaps c) (SaddlePair.surface saddleTime saddleTime)
      (SaddlePair.gram 1 saddleTime saddleTime) := by
  have h1 := SaddlePair.isProfile_saddleTime 0
  simp only [sub_zero] at h1
  have hc' : |c| < 1 / 2 := abs_lt.2 ⟨by linarith, hc⟩
  have h2 := exists_movedTime_saddleCaps hc'
  rw [IsFamilyStructure, differing_one_zero]
  refine ⟨SaddlePair.isSurface h1 h1, ⟨fun i _ => isClosedBall_saddleCaps
    (hc'.trans (by norm_num)) i, pairwiseDisjoint_saddleCaps h0 _⟩, isProductOutsidePieces_saddles
      fun x hx h => ?_, fun _ => 1 / 2, ![1, -1], fun i _ => ⟨mem_saddleCaps (by linarith) i,
        isTimeSaddle_saddles i⟩, fun τ => ⟨?_, fun p => ?_⟩⟩
  · have h3 := (mem_saddleCaps_zero hx).not.1 (h 0 (Finset.mem_univ _))
    have h4 := (mem_saddleCaps_one hx).not.1 (h 1 (Finset.mem_univ _))
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [movedSurface_eq_saddles (h2 _)]
    exact isOrbifoldMetricAlong_saddles (h2 _) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ => contDiffOn_const) fun _ _ _ => Matrix.PosDef.one
  · rw [movedSurface_eq_saddles (h2 _)]
    exact (SaddlePair.critical_iff _ p).trans (by simp)

/-- The balls have to be disjoint, even where nothing moves. -/
theorem not_isFamilyStructure_overlap {c : ℝ} (hc : c ≤ 0) :
    ¬IsFamilyStructure 1 0 (saddleCaps c) (SaddlePair.surface saddleTime saddleTime)
      (SaddlePair.gram 1 saddleTime saddleTime) := by
  intro h
  have h1 := h.2.1.2 (show (0 : Fin 2) ∈ _ by simp [differing_one_zero])
    (show (1 : Fin 2) ∈ _ by simp [differing_one_zero]) zero_ne_one
  have h2 := norm_imUnit 0
  exact disjoint_left.1 h1 ((mem_saddleCaps_zero h2).2 (by rwa [re_imUnit]))
    ((mem_saddleCaps_one h2).2 (by rw [re_imUnit]; linarith))

/-- The pieces lie in closed balls: open caps around the saddles are none. -/
theorem not_isFamilyStructure_open :
    ¬IsFamilyStructure 1 0
      (fun i => {x | ‖x‖ = 1 ∧ 1 / 4 < (star ((![1, -1] : Fin 2 → ℍ[ℝ]) i) * x).re})
      (SaddlePair.surface saddleTime saddleTime) (SaddlePair.gram 1 saddleTime saddleTime) := by
  intro h
  -- a great circle meets a closed set in a closed set
  let f (s : ℝ) : ℍ[ℝ] := Real.cos s • 1 + Real.sin s • imUnit 0
  have hf (s : ℝ) : ‖f s‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [f, show (imUnit 0).re = 0 from rfl, show (imUnit 0).imI = 1 from rfl,
      show (imUnit 0).imJ = 0 from rfl, show (imUnit 0).imK = 0 from rfl]
  have h1 : IsClosed {s : ℝ | 1 / 4 < Real.cos s} := by
    convert (h.2.1.1 0 (by simp [differing_one_zero])).isCompact.isClosed.preimage
      (show Continuous f by fun_prop) using 1
    ext s
    simp [hf, f, re_imUnit]
  rcases isClopen_iff.1 ⟨h1, isOpen_lt continuous_const Real.continuous_cos⟩ with h2 | h2
  · have h3 : (0 : ℝ) ∈ {s : ℝ | 1 / 4 < Real.cos s} := by norm_num
    exact notMem_empty _ (h2 ▸ h3)
  · have h3 : Real.pi ∈ {s : ℝ | 1 / 4 < Real.cos s} := h2 ▸ mem_univ _
    norm_num at h3

/-- With no translation the surface is not changed. -/
theorem movedSurface_zero {N : ℕ} (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N))
    (S : Set (ℝ × ℍ[ℝ])) : movedSurface B I S 0 = S := by
  ext p
  simp [movedSurface, movedTime]

/-- The two saddles are no single piece: for one piece the time has one critical point. -/
theorem not_isFamilyStructure_singleton (B : Fin 1 → Set ℍ[ℝ]) (G : Gram4) :
    ¬IsFamilyStructure 1 0 B (SaddlePair.surface saddleTime saddleTime) G := by
  rintro ⟨-, -, -, σ, b, -, h⟩
  have h1 (i : Fin 2) : ((![1, -1] : Fin 2 → ℍ[ℝ]) i) = b 0 := by
    have h2 := (SaddlePair.critical_iff 0 (0 + 1 / 2, (![1, -1] : Fin 2 → ℍ[ℝ]) i)).2 ⟨i, rfl⟩
    have h3 : SaddlePair.saddles 0 = SaddlePair.surface saddleTime saddleTime := by
      simp [SaddlePair.saddles]
    rw [h3, ← movedSurface_zero B _ (SaddlePair.surface saddleTime saddleTime), ← sub_self σ] at h2
    obtain ⟨j, -, hj⟩ := ((h σ).2 _).1 h2
    rw [Subsingleton.elim j 0] at hj
    exact (Prod.ext_iff.1 hj).2
  have h2 := (h1 0).trans (h1 1).symm
  have h3 := congrArg QuaternionAlgebra.re h2
  norm_num at h3

/-- The critical points are saddles: the birth of a circle is no family. -/
theorem not_isFamilyStructure_birth (B : Fin 1 → Set ℍ[ℝ]) (G : Gram4) :
    ¬IsFamilyStructure 1 0 B (CircleBirth.surface saddleTime) G := by
  rintro ⟨-, -, -, σ, b, hb, h⟩
  have h1 := SaddlePair.isProfile_saddleTime 0
  simp only [sub_zero] at h1
  have h2 : saddleTime (1 / 2) = 0 := by
    rw [InstantonFloer.CubeExample.saddleTime_of_sq_le] <;> norm_num
  have h3 := (h σ).2 (1 / 2, 1)
  rw [sub_self, movedSurface_zero] at h3
  obtain ⟨i, hi, h4⟩ := h3.1 ((CircleBirth.isTimeCritical_iff h1).2 ⟨rfl, h2⟩)
  -- on the curve where the time falls there are points before the birth
  obtain ⟨γ, -, -, hγ⟩ := (hb i hi).2.2 (-1) (.inr rfl)
  obtain ⟨s, ⟨hs, hs'⟩, h0⟩ := ((hγ.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have h5 := CircleBirth.half_le hs
  rw [hs', ← (Prod.ext_iff.1 h4).1] at h5
  linarith [sq_pos_of_ne_zero h0]

/-- The metric has the cone angle `π` along the surface: the round metric is no family. -/
theorem not_isFamilyStructure_one {N : ℕ} {v u : Fin N → Fin 2} (h : u < v)
    (B : Fin N → Set ℍ[ℝ]) (S : Set (ℝ × ℍ[ℝ])) : ¬IsFamilyStructure v u B S 1 := by
  rintro ⟨hS, -, -, σ, b, -, h'⟩
  obtain ⟨i, hi⟩ := differing_nonempty h
  obtain ⟨h2, h'⟩ := h' σ
  have h1 := ((h' _).2 ⟨i, hi, rfl⟩).1
  rw [sub_self, movedSurface_zero] at h1 h2
  exact h2.notMem_of_bounded (hS.1 _ h1)
    (fun c => ⟨∑ μ, ∑ ν, (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν * c μ * c ν, fun _ _ _ => le_rfl⟩) h1

/-- Metrics of families are `dt² + g` where no piece is. -/
theorem gram_zero_zero {N : ℕ} {v u : Fin N → Fin 2} {B : Fin N → Set ℍ[ℝ]} {S : Set (ℝ × ℍ[ℝ])}
    {G : Gram4} (h : IsFamilyStructure v u B S G) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (ht : (t ≤ 0 ∨ ∀ i ∈ differing v u, x ∉ B i) ∨ 1 ≤ t) (hS : (t, x) ∉ S) : G t x 0 0 = 1 := by
  obtain ⟨-, -, ⟨g₁, g₀, hg⟩, -⟩ := h
  rcases ht with ht | ht
  · rw [((hg t x hx).1 ht).2 hS]
    rfl
  · rw [((hg t x hx).2 ht).2 hS]
    rfl

/-- Two saddles with a metric that is stretched in the direction of time are no family when it is
stretched where no piece is, as at the points `a + b k` off the saddles. -/
theorem not_isFamilyStructure_of_stretched {e : ℝ → ℍ[ℝ] → ℝ} (t a b : ℝ)
    (he : 0 < e t ⟨a, 0, 0, b⟩) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0)
    (ht : t ≤ 0 ∨ 1 ≤ t ∨ a = 0) : ¬IsFamilyStructure 1 0 (saddleCaps (1 / 4))
      (SaddlePair.surface saddleTime saddleTime)
      (SaddlePair.gram (SaddlePair.stretched e) saddleTime saddleTime) := by
  intro h
  let x : ℍ[ℝ] := ⟨a, 0, 0, b⟩
  have hx : ‖x‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simpa [x] using hab
  refine (SaddlePair.lt_gram_stretched (p := saddleTime) (q := saddleTime) he).ne'
    (gram_zero_zero h hx ?_ fun hS => hb (congrArg Complex.im hS.2))
  rcases ht with ht | ht | rfl
  · exact .inl (.inl ht)
  · exact .inr ht
  · refine .inl (.inr fun i _ => ?_)
    fin_cases i
    · exact fun h => by
        have h1 := (mem_saddleCaps_zero hx).1 h
        norm_num [x] at h1
    · exact fun h => by
        have h1 := (mem_saddleCaps_one hx).1 h
        norm_num [x] at h1

/-- The metric must not change in a ball after its piece. -/
theorem not_isFamilyStructure_after :
    ¬IsFamilyStructure 1 0 (saddleCaps (1 / 4))
      (SaddlePair.surface saddleTime saddleTime) (SaddlePair.gram (SaddlePair.stretched fun t x =>
        Real.smoothTransition (t - 1) * SaddlePair.weight x.re) saddleTime saddleTime) :=
  not_isFamilyStructure_of_stretched 2 (4 / 5) (3 / 5)
    (by norm_num [SaddlePair.weight_of_ge, Real.smoothTransition.one_of_one_le]) (by norm_num)
    (by norm_num) (by norm_num)

/-- Nor may it change there before the piece. -/
theorem not_isFamilyStructure_before :
    ¬IsFamilyStructure 1 0 (saddleCaps (1 / 4))
      (SaddlePair.surface saddleTime saddleTime) (SaddlePair.gram (SaddlePair.stretched fun t x =>
        Real.smoothTransition (-t) * SaddlePair.weight x.re) saddleTime saddleTime) :=
  not_isFamilyStructure_of_stretched (-1) (4 / 5) (3 / 5)
    (by norm_num [SaddlePair.weight_of_ge, Real.smoothTransition.one_of_one_le]) (by norm_num)
    (by norm_num) (by norm_num)

/-- Nor may it change between the balls while the pieces are in progress. -/
theorem not_isFamilyStructure_between :
    ¬IsFamilyStructure 1 0 (saddleCaps (1 / 4))
      (SaddlePair.surface saddleTime saddleTime) (SaddlePair.gram (SaddlePair.stretched fun t x =>
        Real.smoothTransition (2 * t) * Real.smoothTransition (2 - 2 * t) *
          Real.smoothTransition (1 - 16 * x.re ^ 2)) saddleTime saddleTime) :=
  not_isFamilyStructure_of_stretched (1 / 2) 0 1
    (by norm_num [Real.smoothTransition.one_of_one_le]) (by norm_num) (by norm_num) (by norm_num)

/-- A product metric has to be of the form `dt² + g`. -/
theorem not_isFamilyStructure_scaled :
    ¬IsFamilyStructure 1 0 (saddleCaps (1 / 4))
      (SaddlePair.surface saddleTime saddleTime)
      (SaddlePair.gram (SaddlePair.stretched fun _ _ => 1) saddleTime saddleTime) :=
  not_isFamilyStructure_of_stretched 0 0 1 one_pos (by norm_num) (by norm_num) (by norm_num)

/-- The surface lies in `ℝ × S³`: a line off the sphere is not part of it. -/
theorem not_isFamilyStructure_union {N : ℕ} (v u : Fin N → Fin 2) (B : Fin N → Set ℍ[ℝ])
    (S : Set (ℝ × ℍ[ℝ])) (G : Gram4) : ¬IsFamilyStructure v u B (S ∪ {p | p.2 = 0}) G := fun h => by
  simpa using h.1.1 (0, 0) (.inr rfl)

/-- A cylinder has no critical points, so it belongs to no family with a piece. -/
theorem not_isFamilyStructure_cylinder {N : ℕ} {v u : Fin N → Fin 2} (h : u < v)
    (B : Fin N → Set ℍ[ℝ]) (K : Set ℍ[ℝ]) (G : Gram4) :
    ¬IsFamilyStructure v u B {p | p.2 ∈ K} G := by
  rintro ⟨-, -, -, σ, b, -, h'⟩
  obtain ⟨i, hi⟩ := differing_nonempty h
  obtain ⟨h1, h2⟩ := ((h' σ).2 _).2 ⟨i, hi, rfl⟩
  have h3 := h2 (fun s => (σ i + s, b i)) (1, 0) (by simp) (fun _ => h1)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const (0 : ℝ) (b i)))
  exact one_ne_zero h3

/-! ### Properties -/

section Properties

variable {N : ℕ} {v u : Fin N → Fin 2} {B : Fin N → Set ℍ[ℝ]} {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}

/-- **One critical point for each piece.** -/
theorem ncard_isTimeCritical (h : IsFamilyStructure v u B S G) (τ : Fin N → ℝ) :
    {p | IsTimeCritical (movedSurface B (differing v u) S τ) p}.ncard = (differing v u).card := by
  obtain ⟨-, ⟨-, hB⟩, -, σ, b, hb, hcrit⟩ := h
  have h1 : {p | IsTimeCritical (movedSurface B (differing v u) S τ) p} =
      (fun i => (τ i + σ i, b i)) '' differing v u := by
    ext p
    have h2 := (hcrit (τ + σ)).2 p
    rw [add_sub_cancel_right] at h2
    exact h2.trans (by simp [eq_comm])
  rw [h1, InjOn.ncard_image, ncard_coe_finset]
  intro i hi j hj hij
  have e : b i = b j := (Prod.ext_iff.1 hij).2
  by_contra hne
  exact disjoint_left.1 (hB hi hj hne) (hb i hi).1 (e ▸ (hb j hj).1)

/-- The original surface has one critical point in the ball of the piece `i`. -/
theorem existsUnique_isTimeCritical (h : IsFamilyStructure v u B S G) {i : Fin N}
    (hi : i ∈ differing v u) : ∃! p : ℝ × ℍ[ℝ], p.2 ∈ B i ∧ IsTimeCritical S p := by
  obtain ⟨-, ⟨-, hB⟩, -, σ, b, hb, hcrit⟩ := h
  replace hcrit := (hcrit σ).2
  rw [sub_self, movedSurface_zero] at hcrit
  refine ⟨(σ i, b i), ⟨(hb i hi).1, (hcrit _).2 ⟨i, hi, rfl⟩⟩, fun p ⟨hp, h⟩ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := (hcrit p).1 h
  by_cases hij : j = i
  · rw [hij]
  · exact absurd hp (disjoint_left.1 (hB hj hi hij) (hb j hj).1)

/-- In terms of an equation `ζ` of the moved surface the critical points are those where the tangent
plane, the kernel of the differential of `ζ`, is horizontal. -/
theorem isTimeCritical_iff_surfaceDeriv (h : IsFamilyStructure v u B S G) (τ : Fin N → ℝ)
    {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn (movedSurface B (differing v u) S τ) U ζ)
    {p : ℝ × ℍ[ℝ]} (hpU : p ∈ U) (hp : p ∈ movedSurface B (differing v u) S τ) :
    IsTimeCritical (movedSurface B (differing v u) S τ) p ↔ ∀ c, surfaceDeriv ζ p c = 0 → c 0 = 0 :=
  have hS (q : ℝ × ℍ[ℝ]) (hq : q ∈ movedSurface B (differing v u) S τ) : ‖q.2‖ = 1 :=
    h.1.1 (movedTime B (differing v u) τ q.1 q.2, q.2) hq
  (and_iff_right hp).trans (hζ.forall_curve_iff hpU (hS p hp) hp hS)

/-- In the ball of a piece the time is moved by its translation, elsewhere it is not moved. -/
theorem movedTime_cases {I : Finset (Fin N)} (hB : (I : Set (Fin N)).PairwiseDisjoint B)
    (x : ℍ[ℝ]) :
    (∃ i ∈ I, ∀ τ t, movedTime B I τ t x = t - τ i) ∨
      (∀ i ∈ I, x ∉ B i) ∧ ∀ τ t, movedTime B I τ t x = t := by
  by_cases hx : ∃ i ∈ I, x ∈ B i
  · obtain ⟨i, hi, hx⟩ := hx
    refine .inl ⟨i, hi, fun τ t => ?_⟩
    rw [movedTime, Finset.sum_eq_single_of_mem i hi fun j hj hji => indicator_of_notMem
      (fun h => disjoint_left.1 (hB hj hi hji) h hx) _, indicator_of_mem hx]
  · push Not at hx
    exact .inr ⟨hx, fun τ t => by
      rw [movedTime, Finset.sum_eq_zero fun i hi => indicator_of_notMem (hx i hi) _, sub_zero]⟩

/-- **Critical points move with their pieces.** -/
theorem isTimeCritical_movedSurface (h : IsFamilyStructure v u B S G) (τ : Fin N → ℝ) {i : Fin N}
    (hi : i ∈ differing v u) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ B i) :
    IsTimeCritical (movedSurface B (differing v u) S τ) (t + τ i, x) ↔ IsTimeCritical S (t, x) := by
  obtain ⟨-, ⟨-, hB⟩, -, σ, b, hb, hcrit⟩ := h
  have h1 := (hcrit (τ + σ)).2 (t + τ i, x)
  have h2 := (hcrit σ).2 (t, x)
  rw [add_sub_cancel_right] at h1
  rw [sub_self, movedSurface_zero] at h2
  have h3 {j} (hj : j ∈ differing v u) (h : x = b j) : j = i := by
    by_contra hij
    exact disjoint_left.1 (hB hj hi hij) (hb j hj).1 (h ▸ hx)
  rw [h1, h2]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  simp only [Prod.mk.injEq, Pi.add_apply]
  refine and_congr_left fun h => ?_
  rw [h3 hj h, add_comm t, add_right_inj]

/-- Where no piece is in progress the metric is a product that does not depend on the time, nor on
the translations: between pieces that come early and pieces that come late there is a cylinder. -/
theorem movedGram_static (h : IsFamilyStructure v u B S G) {τ τ' : Fin N → ℝ} {t t' : ℝ}
    (ht : ∀ i ∈ differing v u, t ≤ τ i ∧ t' ≤ τ' i ∨ τ i + 1 ≤ t ∧ τ' i + 1 ≤ t') {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) :
    ((t, x) ∈ movedSurface B (differing v u) S τ ↔ (t', x) ∈ movedSurface B (differing v u) S τ') ∧
      ((t, x) ∉ movedSurface B (differing v u) S τ →
        ∃ g, movedGram B (differing v u) G τ t x = productGram g ∧
          movedGram B (differing v u) G τ' t' x = productGram g) := by
  obtain ⟨-, ⟨-, hB⟩, ⟨g₁, g₀, hg⟩, -⟩ := h
  have key {s s' : ℝ} (hs : s ≤ 0 ∧ s' ≤ 0 ∨ 1 ≤ s ∧ 1 ≤ s' ∨ ∀ i ∈ differing v u, x ∉ B i) :
      ((s, x) ∈ S ↔ (s', x) ∈ S) ∧
        ((s, x) ∉ S → ∃ g, G s x = productGram g ∧ G s' x = productGram g) := by
    have h1 {s s' : ℝ} {g r} (h : ((s, x) ∈ S ↔ (r, x) ∈ S) ∧ ((s, x) ∉ S → G s x = productGram g))
        (h' : ((s', x) ∈ S ↔ (r, x) ∈ S) ∧ ((s', x) ∉ S → G s' x = productGram g)) :
        ((s, x) ∈ S ↔ (s', x) ∈ S) ∧
          ((s, x) ∉ S → ∃ g, G s x = productGram g ∧ G s' x = productGram g) :=
      ⟨h.1.trans h'.1.symm, fun hs => ⟨g, h.2 hs, h'.2 (mt (h.1.trans h'.1.symm).2 hs)⟩⟩
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · exact h1 ((hg s x hx).1 (.inl h)) ((hg s' x hx).1 (.inl h'))
    · exact h1 ((hg s x hx).2 h) ((hg s' x hx).2 h')
    · exact h1 ((hg s x hx).1 (.inr h)) ((hg s' x hx).1 (.inr h))
  simp only [movedSurface, movedGram, mem_ofPred_eq]
  rcases movedTime_cases hB x with ⟨i, hi, h⟩ | ⟨h, h'⟩
  · rw [h, h]
    refine key ((ht i hi).imp (fun h => ⟨?_, ?_⟩) fun h => .inl ⟨?_, ?_⟩) <;> linarith
  · rw [h', h']
    exact key (.inr (.inr h))

/-- **Translations act**: with all the pieces moved by `c`, surface and metric are translated. -/
theorem movedGram_translate (h : IsFamilyStructure v u B S G) {τ τ' : Fin N → ℝ} {c : ℝ}
    (hc : ∀ i ∈ differing v u, τ' i = τ i + c) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ((t + c, x) ∈ movedSurface B (differing v u) S τ' ↔
      (t, x) ∈ movedSurface B (differing v u) S τ) ∧
      ((t, x) ∉ movedSurface B (differing v u) S τ →
        movedGram B (differing v u) G τ' (t + c) x = movedGram B (differing v u) G τ t x) := by
  obtain ⟨-, ⟨-, hB⟩, ⟨g₁, g₀, hg⟩, -⟩ := h
  simp only [movedSurface, movedGram, mem_ofPred_eq]
  rcases movedTime_cases hB x with ⟨i, hi, h⟩ | ⟨h, h'⟩
  · rw [h, h, hc i hi, add_sub_add_right_eq_sub]
    exact ⟨.rfl, fun _ => rfl⟩
  · rw [h', h']
    obtain ⟨h1, h2⟩ := (hg t x hx).1 (.inr h)
    obtain ⟨h3, h4⟩ := (hg (t + c) x hx).1 (.inr h)
    exact ⟨h3.trans h1.symm, fun ht => (h4 (mt (h3.trans h1.symm).1 ht)).trans (h2 ht).symm⟩

end Properties

end Metrics

section Perturbations

open Supplements.InstantonFamilies TranslationFamily

/-- Between comparable vertices the coordinates in which they differ add up. -/
theorem differing_eq_union {N : ℕ} {v s u : Fin N → Fin 2} (hs : s ≤ v) (hu : u ≤ s) :
    differing v u = differing v s ∪ differing s u ∧ Disjoint (differing v s) (differing s u) := by
  simp only [differing, Finset.disjoint_left, Finset.ext_iff, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> have h1 := Fin.le_def.1 (hs i) <;>
    have h2 := Fin.le_def.1 (hu i) <;> omega

/-- **The slices at the ends.**  Before all pieces the slice is static and that of the first vertex,
after them that of the second one. -/
theorem sliceVertex_ends {N : ℕ} (v u : Fin N → Fin 2) (τ : Fin N → ℝ) (t : ℝ) :
    ((∀ i ∈ differing v u, t ≤ τ i) → IsStatic (differing v u) τ t ∧ sliceVertex v u τ t = v) ∧
      ((∀ i ∈ differing v u, τ i + 1 ≤ t) →
        IsStatic (differing v u) τ t ∧ sliceVertex v u τ t = u) := by
  refine ⟨fun h => ⟨fun i hi => .inl (h i hi), funext fun i => ?_⟩,
    fun h => ⟨fun i hi => .inr (h i hi), funext fun i => ?_⟩⟩ <;> by_cases hi : v i = u i
  · simp [sliceVertex, hi]
  · exact if_pos (h i (by simp [differing, hi]))
  · simp [sliceVertex, hi]
  · exact if_neg (by linarith [h i (by simp [differing, hi])])

/-- **The connections.**  Where `χ i` is `1`, the connection is carried to later times by `τ i`. -/
theorem carriedConnection_one (A : PairPath) (τ : Fin 1 → ℝ) (t : ℝ) :
    carriedConnection (fun _ _ => 1) A τ t = A (t - τ 0) := by
  have e : displacement (fun _ _ => 1) τ = fun _ => τ 0 := funext fun x => by simp [displacement]
  refine Prod.ext ?_ (funext fun k => ?_) <;> funext x <;>
    simp [carriedConnection, slide, e, frameDeriv]

section Cylinders

variable {N n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : (Fin N → Fin 2) → AuxData Γ M} {g : Gram} {ρ : Fin N → ℍ[ℝ] → ℝ} {p : Form → ℝ}
  {c : ∀ v u : Fin N → Fin 2, u < v → CobordismData Γ.linkCylinder (a v) (a u)}
  {B : Fin N → Set ℍ[ℝ]}

/-- The factor of the metric on a static slice is that of its vertex. -/
theorem factor_eq {v u : Fin N → Fin 2} (h : u < v) {τ : Fin N → ℝ} {t : ℝ}
    (hs : IsStatic (differing v u) τ t) (x : ℍ[ℝ]) :
    1 + ∑ i with v i = 0, ρ i x + pieceFactor ρ (differing v u) τ t x =
      1 + ∑ i with sliceVertex v u τ t i = 0, ρ i x := by
  rw [pieceFactor_eq_sum hs, add_assoc, ← Finset.sum_union]
  · congr 2
    ext i
    have h1 := Fin.le_def.1 (h.le i)
    simp only [differing, sliceVertex, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, Fin.ext_iff]
    split_ifs with h2
    · simp [h2]
    · simp only [not_le.1 h2, and_true, Fin.val_zero]
      omega
  · refine Finset.disjoint_left.2 fun i hi hi' => ?_
    have h1 := Fin.le_def.1 (h.le i)
    simp only [differing, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at *
    omega

/-- Moving the pieces of the cylinder moves the changes of its metric. -/
theorem movedGram_pieceFactor (hB : Pairwise fun i j => Disjoint (B i) (B j)) {x : ℍ[ℝ]}
    (hρB : ∀ i, ρ i x ≠ 0 → x ∈ B i) (I : Finset (Fin N)) (r : ℍ[ℝ] → ℝ) (τ : Fin N → ℝ) (t : ℝ) :
    movedGram B I (fun t x => productGram ((r x + pieceFactor ρ I 0 t x) • g x)) τ t x =
      productGram ((r x + pieceFactor ρ I τ t x) • g x) := by
  refine congrArg (fun s : ℝ => productGram ((_ + s) • g x)) (pieceFactor_add fun i hi hx => ?_)
  rw [Pi.zero_apply, sub_zero, movedTime, Finset.sum_eq_single i (fun j _ hj =>
    Set.indicator_of_notMem (Set.disjoint_left.1 (hB hj.symm) (hρB i hx)) _) (absurd hi),
    Set.indicator_of_mem (hρB i hx)]

/-- **An example.**  The vertices of a cube carry one link without critical points, with metrics
that differ in disjoint balls.  The cylinders between them, in which the metrics change during a
piece, have the perturbations `p` before and after the pieces as perturbations of their families. -/
theorem isFamilyPerturbation_cylinders (hg : IsOrbifoldMetric Γ g)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ ∀ x, 0 ≤ ρ i x)
    (ha : ∀ s, (a s).metric = (fun x => (1 + ∑ i with s i = 0, ρ i x) • g x) ∧
      (a s).perturbation = (fun _ => 0) ∧
      criticalSet Γ.complement (a s).metric M (a s).perturbation = ∅)
    (hp : ∀ s, IsHolonomyPerturbation Γ.complement (a s).metric M p ∧
      HasDifferentiableGradient Γ.complement (a s).metric M p)
    (hc : ∀ v u h, (c v u h).sheet = Γ.arcCylinder ∧ (c v u h).model = (fun _ => (0, M)) ∧
      (c v u h).metric = (fun t x => productGram ((1 + ∑ i with v i = 0, ρ i x +
        pieceFactor ρ (differing v u) 0 t x) • g x)) ∧
      (c v u h).secondary₁ = p ∧ (c v u h).secondary₀ = p)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hρB : ∀ i x, ρ i x ≠ 0 → x ∈ B i)
    (hD : ∃ D : Fin N → Set ℍ[ℝ], (∀ i, IsClosedBall (D i)) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧ ∀ i x, ‖x‖ = 1 → ρ i x ≠ 0 → x ∈ D i)
    (χ : Fin N → ℍ[ℝ] → ℝ) (d : WithTop ℤ) :
    IsFamilyPerturbation a c B χ d fun v u τ t b => pieceBump (differing v u) τ t * p b := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  set f : PairFunctions N := fun v u τ t b => pieceBump (differing v u) τ t * p b
  have hz (I : Finset (Fin N)) (τ t) (h : ¬IsStatic I τ t) : pieceBump I τ t = 0 := by
    simp only [IsStatic, not_forall, not_or, not_le] at h
    obtain ⟨i, hi, h1, h2⟩ := h
    exact pieceBump_eq_zero hi h1.le h2.le
  have hP (v u : Fin N → Fin 2) (τ t b) : staticPerturbation (fun _ => Γ.complement)
      (fun s => (a s).metric) v u (f v u) τ t b =
        starTwo (a (sliceVertex v u τ t)).metric (variation Γ.complement (f v u τ t) b) := by
    unfold staticPerturbation
    split_ifs with h
    · rfl
    · have e : f v u τ t = fun _ => 0 := funext fun b => by
        simp only [f, hz _ _ _ h, zero_mul]
      rw [e, variation_const hU hV, starTwo_zero]
  have hF (v u s : Fin N → Fin 2) : HasCollarForm Γ.complement (a s).metric M (a s).perturbation
      v u s (f v u) := by
    obtain ⟨F, C, hF, π, hπ, h⟩ := (hp s).1.exists_contDiff_mul (contDiff_pieceBump (differing v u))
    exact ⟨F, C, hF, 0, π, ⟨contDiff_const, hπ⟩, fun τ t => ⟨fun hs => ⟨rfl, (h _).1 (hz _ _ _ hs)⟩,
      fun ht => (h _).1 (pieceBump_outside ht), fun _ _ b hb => by simpa using (h (τ, t)).2 b hb⟩⟩
  refine ⟨fun s τ t => ?_, fun v u h => ⟨fun τ τ' c t h => ?_, hF v u⟩,
    ⟨3, fun v s u hs hu τ h t => ?_⟩, fun v u h => ⟨fun h1 t b hb => ?_, ?_⟩⟩
  · refine .trans (funext fun b => ?_) (ha s).2.1.symm
    simp [f, pieceBump, differing]
  · funext b
    simp only [f, pieceBump_add h]
  · obtain ⟨h1, h2⟩ := differing_eq_union hs hu
    have h3 (I : Finset (Fin N)) (ht : ∀ i ∈ I, t + 1 ≤ τ i ∨ τ i + 2 ≤ t) :
        (fun b => pieceBump I τ t * p b) = 0 := funext fun b => by
      rw [pieceBump_outside ht, zero_mul, Pi.zero_apply]
    have h4 : (a s).perturbation = 0 := (ha s).2.1
    simp only [f, h1, h4, zero_add, sub_zero]
    by_cases h5 : ∃ j ∈ differing s u, τ j < t + 1
    · obtain ⟨j, hj, h6⟩ := h5
      have h7 (i) (hi : i ∈ differing v s) : τ i + 2 ≤ t := by linarith [h i hi j hj]
      rw [if_neg fun ⟨i, hi, h8⟩ => h8.not_ge (h7 i hi), if_pos ⟨j, hj, h6⟩, zero_add,
        Finset.union_comm, pieceBump_union h2.symm fun i hi => .inr (h7 i hi)]
    · have h7 (j) (hj : j ∈ differing s u) : t + 1 ≤ τ j := le_of_not_gt fun h => h5 ⟨j, hj, h⟩
      rw [if_neg h5, add_zero, pieceBump_union h2 fun j hj => .inl (h7 j hj)]
      split_ifs with h8
      · rfl
      · exact h3 _ fun i hi => .inr (le_of_not_gt fun h => h8 ⟨i, hi, h⟩)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    have e : f v u 0 t = fun b => (endBump (-t) + endBump (t - 1)) * p b := funext fun b => by
      simp only [f, hi, pieceBump_singleton, Pi.zero_apply, zero_sub, sub_zero]
    have hν (s : Fin N → Fin 2) (hs : sliceVertex v u 0 t = s)
        (ht : IsStatic (differing v u) (0 : Fin N → ℝ) t) (k : ℝ) :
        variation Γ.complement (fun b => k * p b) b = k • variation Γ.complement p b :=
      variation_const_mul hU hV ((hp s).2 b (hs ▸ hb ht)).1 k
    refine (hP v u 0 t b).trans ?_
    rw [CobordismData.perturbation, (hc v u h).2.2.2.1, (hc v u h).2.2.2.2, (ha v).2.1, (ha u).2.1,
      endPerturbation, variation_const hU hV, smul_zero, zero_add, smul_zero, zero_add, e]
    by_cases h0 : t ≤ 0
    · have hs := ((sliceVertex_ends v u 0 t).1 fun _ _ => h0).2
      rw [if_pos h0, hs, hν v hs fun _ _ => .inl h0, endBump_eq_zero (s := t - 1)
        (.inl (by linarith)), add_zero]
    by_cases h1 : 1 ≤ t
    · have hs := ((sliceVertex_ends v u 0 t).2 fun _ _ => by simpa using h1).2
      rw [if_neg h0, if_pos h1, hs, hν u hs fun _ _ => .inr (by simpa using h1), endBump_eq_zero
        (s := -t) (.inl (by linarith)), zero_add]
    · rw [if_neg h0, if_neg h1, endBump_eq_zero (.inl (by linarith)),
        endBump_eq_zero (.inl (by linarith)), add_zero]
      simp only [zero_mul, variation_const hU hV, starTwo_zero]
  · have hI := differing_nonempty h
    have e1 : movedSlice B (differing v u) Γ.linkCylinder (c v u h).sheet =
        fun _ _ => Γ.complement := by
      rw [(hc v u h).1]
      funext τ t
      exact Γ.sliceComplement_cylinder t
    have e2 : carriedConnection χ (c v u h).model = fun _ _ => (0, M) := by
      rw [(hc v u h).2.1]
      exact funext fun τ => slide_static _ M
    have e3 : movedGram B (differing v u) (c v u h).metric = fun τ t x => productGram
        ((1 + ∑ i with v i = 0, ρ i x + pieceFactor ρ (differing v u) τ t x) • g x) := by
      rw [(hc v u h).2.2.1]
      exact funext fun τ => funext fun t => funext fun x =>
        movedGram_pieceFactor hB (hρB · x) _ (fun x => 1 + ∑ i with v i = 0, ρ i x) τ t
    have hs {τ t} (h1 : IsStatic (differing v u) τ t) : (fun x => productGram
        ((1 + ∑ i with v i = 0, ρ i x + pieceFactor ρ (differing v u) τ t x) • g x)) =
          fun x => productGram ((a (sliceVertex v u τ t)).metric x) := by
      funext x
      rw [factor_eq h h1, (ha _).1]
    rw [e1, e2, e3]
    obtain ⟨D, hD, hD', hρD⟩ := hD
    have hl (τ : Fin N → ℝ) {i} (hi : i ∈ differing v u) : lower _ hI τ ≤ τ i := Finset.inf'_le τ hi
    have hu (τ : Fin N → ℝ) {i} (hi : i ∈ differing v u) : τ i + 1 ≤ upper _ hI τ :=
      add_le_add_left (Finset.le_sup' τ hi) 1
    refine AuxData.isRegularModuli_cylinder (a v) (a u) hI (fun τ => hg.warped (r := fun t x =>
      1 + ∑ i with v i = 0, ρ i x + pieceFactor ρ (differing v u) τ t x) ?_ fun t x => ?_)
      (fun τ t ht => ?_) (fun τ t ht => ?_) ⟨D, fun i _ => hD i, hD'.set_pairwise _,
        ⟨fun x => (1 + ∑ i with v i = 0, ρ i x) • g x, fun x => (1 + ∑ i with v i = 0, ρ i x +
          ∑ i ∈ differing v u, ρ i x) • g x, fun t x hx => ⟨fun ht => ⟨.rfl, fun _ => ?_⟩,
            fun ht => ⟨.rfl, fun _ => ?_⟩⟩⟩, fun τ t x hx => (movedGram_pieceFactor hD'
              (hρD · x hx.1) _ (fun x => 1 + ∑ i with v i = 0, ρ i x) τ t).symm⟩
      (fun τ t => ?_) (fun τ c t b k x _ => ?_)
      (FurtherProofs.SingularCube.isSmoothTermAt_staticPerturbation a
        (fun τ t ht => ⟨rfl, fun x _ => congrFun (hs ht) x⟩) (hF v u)) (ha v).2.2 χ d
    · exact (contDiff_const.add (ContDiff.sum fun i _ => (hρ i).1.comp contDiff_snd)).add
        (contDiff_pieceFactor (fun i => (hρ i).1) _ τ)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ =>
        (hρ i).2 x)) (pieceFactor_nonneg (fun i => (hρ i).2) _ τ t x)
    · have h1 := (sliceVertex_ends v u τ t).1 fun i hi => ht.trans (hl τ hi)
      rw [hs h1.1, h1.2]
    · have h1 := (sliceVertex_ends v u τ t).2 fun i hi => (hu τ hi).trans ht
      rw [hs h1.1, h1.2]
    · have h1 : pieceFactor ρ (differing v u) 0 t x = 0 := Finset.sum_eq_zero fun i hi => by
        rcases ht with ht | ht
        · rw [Real.smoothTransition.zero_of_nonpos (by simpa using ht), zero_mul]
        · rw [not_imp_comm.1 (hρD i x hx) (ht i hi), mul_zero]
      simp only [h1, add_zero]
    · have h1 : pieceFactor ρ (differing v u) 0 t x = ∑ i ∈ differing v u, ρ i x :=
        Finset.sum_congr rfl fun i _ => by
          rw [Real.smoothTransition.one_of_one_le (by simpa using ht), one_mul]
      simp only [h1]
    · by_cases h1 : IsStatic (differing v u) τ t
      · have h0 (ht : ∀ i ∈ differing v u, t + 1 ≤ τ i ∨ τ i + 2 ≤ t) : f v u τ t = fun _ => 0 :=
          funext fun b => by simp only [f, pieceBump_outside ht, zero_mul]
        refine .inr ⟨a (sliceVertex v u τ t), f v u τ t, hs h1, (hp _).1.const_mul _, fun ht => ?_,
          fun ht => ?_, fun b k x _ => congrFun (congrFun (hP v u τ t b) k) x⟩
        · rw [(ha v).2.1, h0 fun i hi => .inl (by linarith [hl τ hi])]
        · rw [(ha u).2.1, h0 fun i hi => .inr (by linarith [hu τ hi])]
      · have h2 (b : Form) : staticPerturbation (fun _ => Γ.complement) (fun s => (a s).metric) v u
            (f v u) τ t b = 0 := if_neg h1
        refine .inl ⟨?_, fun b k x _ => congrFun (congrFun (h2 b) k) x⟩
        simp only [IsStatic, not_forall, not_or, not_le] at h1
        obtain ⟨i, hi, h1, h3⟩ := h1
        exact ⟨(hl τ hi).trans_lt h1, h3.trans_le (hu τ hi)⟩
    · have e : f v u (TranslationFamily.translate (differing v u) c τ) (t + c) = f v u τ t :=
        funext fun b => congrArg (· * p b) (pieceBump_add fun i hi => if_pos hi)
      have e' : sliceVertex v u (TranslationFamily.translate (differing v u) c τ) (t + c) =
          sliceVertex v u τ t := funext fun i => by
        by_cases hi : v i = u i
        · simp [sliceVertex, hi]
        · have h1 : i ∈ differing v u := by simp [differing, hi]
          simp [sliceVertex, TranslationFamily.translate, h1]
      exact congrFun (congrFun ((hP v u _ _ b).trans (e ▸ e' ▸ (hP v u τ t b).symm)) k) x

end Cylinders

/-- **A square over two unlinked circles** with an arc.  The metrics at its vertices are different,
and every holonomy perturbation gives perturbations of the families of cylinders between them. -/
theorem exists_isFamilyPerturbation_split : ∃ a : (Fin 2 → Fin 2) → AuxData splitArcLink splitModel,
    (∀ s u, s ≠ u → ∃ x ∈ splitArcLink.complement, (a s).metric x ≠ (a u).metric x) ∧
    ∀ p : Form → ℝ, (∀ s, IsHolonomyPerturbation splitArcLink.complement (a s).metric splitModel p ∧
      HasDifferentiableGradient splitArcLink.complement (a s).metric splitModel p) →
      ∃ c : ∀ v u, u < v → CobordismData splitArcLink.linkCylinder (a v) (a u), ∀ χ d,
        IsFamilyPerturbation a c (SaddlePair.caps (1 / 2) (-(1 / 2))) χ d fun v u τ t b =>
          pieceBump (differing v u) τ t * p b := by
  let ρ (i : Fin 2) (x : ℍ[ℝ]) : ℝ := Real.smoothTransition (2 * (![1, -1] i * x.re) - 1)
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hre (i : Fin 2) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => ![1, -1] i * x.re :=
    contDiff_const.mul (LinearMap.toContinuousLinearMap (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.re)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).contDiff
  have hρ (i : Fin 2) : ContDiff ℝ ∞ (ρ i) ∧ ∀ x, 0 ≤ ρ i x :=
    ⟨hs.comp ((contDiff_const.mul (hre i)).sub contDiff_const), fun x =>
      Real.smoothTransition.nonneg _⟩
  have hρ' (i : Fin 2) (x : ℍ[ℝ]) (h : ρ i x ≠ 0) : 1 / 2 < ![1, -1] i * x.re := by
    by_contra! h1
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hr (s : Fin 2 → Fin 2) : ContDiff ℝ ∞ fun x => 1 + ∑ i with s i = 0, ρ i x :=
    contDiff_const.add (ContDiff.sum fun i _ => (hρ i).1)
  have h1 (s : Fin 2 → Fin 2) (x : ℍ[ℝ]) : 0 < 1 + ∑ i with s i = 0, ρ i x :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hρ i).2 x)
  have h2 (s : Fin 2 → Fin 2) (x : ℍ[ℝ]) : 1 + ∑ i with s i = 0, ρ i x ≤ 3 := by
    have h3 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      (Finset.univ.filter fun i => s i = 0)) fun i _ _ => (hρ i).2 x).trans
        (Finset.sum_le_card_nsmul Finset.univ (fun i => ρ i x) 1 fun i _ =>
          Real.smoothTransition.le_one _)
    norm_num at h3
    linarith
  choose a ha using fun s => exists_auxData_split_smul (hr s) (h1 s) (h2 s)
  refine ⟨a, ?_, fun p hp => ?_⟩
  · let x : Fin 2 → ℍ[ℝ] := ![1, -1]
    have hx (i : Fin 2) : x i ∈ splitArcLink.complement := mem_complement_splitArcLink_iff.2
      ⟨by fin_cases i <;> simp [x], by fin_cases i <;> norm_num [x],
        by fin_cases i <;> norm_num [x]⟩
    have h3 (s : Fin 2 → Fin 2) (i : Fin 2) : (a s).metric (x i) =
        (if s i = 0 then 2 else 1 : ℝ) • coneMetric splitFn (x i) := by
      simp only [(ha s).1, Finset.sum_filter, Fin.sum_univ_two]
      congr 1
      fin_cases i <;> norm_num [ρ, x, Real.smoothTransition.one_of_one_le,
        Real.smoothTransition.zero_of_nonpos] <;> split_ifs <;> norm_num
    intro s u hsu
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hsu
    refine ⟨x i, hx i, fun h => ?_⟩
    have h4 := (GaugeAnalysis.InstantonChain.posDef_metric (a s) (hx i)).diag_pos (i := 0)
    have h5 := congrFun (congrFun h 0) 0
    have h6 : ∀ p q : Fin 2, p ≠ q → p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by decide
    simp only [h3, Matrix.smul_apply, smul_eq_mul] at h4 h5
    rcases h6 _ _ hi with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> norm_num [h6, h7] at h4 h5 <;> linarith
  have hg := GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_splitFn
  have hG (v u : Fin 2 → Fin 2) := hg.warped (r := fun t x =>
    1 + ∑ i with v i = 0, ρ i x + pieceFactor ρ (differing v u) 0 t x)
    (((hr v).comp contDiff_snd).add (contDiff_pieceFactor (fun i => (hρ i).1) _ 0)) fun t x =>
      add_pos_of_pos_of_nonneg (h1 v x) (pieceFactor_nonneg (fun i => (hρ i).2) _ 0 t x)
  have he {v u : Fin 2 → Fin 2} (h : u < v) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) {s : Fin 2 → Fin 2}
      (hs : sliceVertex v u 0 t = s) : (fun x => productGram ((1 + ∑ i with v i = 0, ρ i x +
        pieceFactor ρ (differing v u) 0 t x) • coneMetric splitFn x)) =
          fun x => productGram ((a s).metric x) := by
    funext x
    rw [factor_eq (τ := 0) h (fun _ _ => ht.imp id fun h => by simpa using h), hs, (ha s).1]
  refine ⟨fun v u h => AuxData.cylinderCobordism (a v) (a u) (hG v u)
    (fun t ht => he h (.inl ht) ((sliceVertex_ends v u 0 t).1 fun _ _ => ht).2)
    (fun t ht => he h (.inr ht) ((sliceVertex_ends v u 0 t).2 fun _ _ => by simpa using ht).2)
    (hp v).1 (hp u).1, fun χ d => isFamilyPerturbation_cylinders hg hρ ha hp
      (fun v u h => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun i j hij => ?_) (fun i x h => ?_)
      ⟨fun i => {x | ‖x‖ = 1 ∧ 1 / 2 ≤ (![1, -1] : Fin 2 → ℝ) i * x.re}, exists_embedding_cap,
        fun i j hij => ?_, fun i x hx h => ⟨hx, (hρ' i x h).le⟩⟩ χ d⟩
  · refine Set.disjoint_left.2 fun x hi hj => ?_
    clear * - hi hj hij
    fin_cases i <;> fin_cases j <;> simp_all [SaddlePair.caps] <;> linarith
  · have h1 := hρ' i x h
    clear * - h1
    fin_cases i <;> simp_all [SaddlePair.caps]
    linarith
  · refine Set.disjoint_left.2 fun x hi hj => ?_
    replace hi := hi.2
    replace hj := hj.2
    clear * - hi hj hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-! ### Consequences -/

section Consequences

variable {N : ℕ} {n : (Fin N → Fin 2) → ℕ}
  {Γ : ∀ s, ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n s)}
  {M : (Fin N → Fin 2) → Form} {a : ∀ s, AuxData (Γ s) (M s)}
  {S : ∀ v u : Fin N → Fin 2, u < v → Set (ℝ × ℍ[ℝ])}
  {c : ∀ v u (h : u < v), CobordismData (S v u h) (a v) (a u)} {B : Fin N → Set ℍ[ℝ]}
  {χ : Fin N → ℍ[ℝ] → ℝ} {d : WithTop ℤ}
  {f : PairFunctions N}

/-- **The ends.**  Up to one unit of time before the first piece the slices are those of the first
vertex and the functions are its perturbation, and from one unit of time after the last piece on
they are those of the second vertex. -/
theorem eq_perturbation_ends {v u : Fin N → Fin 2} (hu : u ≤ v) (τ : Fin N → ℝ) (t : ℝ) :
    ((∀ i ∈ differing v u, t + 1 ≤ τ i) → IsStatic (differing v u) τ t ∧ sliceVertex v u τ t = v ∧
      ∀ f, IsFamilyPerturbation a c B χ d f → f v u τ t = (a v).perturbation) ∧
    ((∀ i ∈ differing v u, τ i + 2 ≤ t) → IsStatic (differing v u) τ t ∧ sliceVertex v u τ t = u ∧
      ∀ f, IsFamilyPerturbation a c B χ d f → f v u τ t = (a u).perturbation) := by
  have he (s : Fin N → Fin 2) : differing s s = ∅ := by simp [differing]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨h1, h2⟩ := (sliceVertex_ends v u τ t).1 fun i hi => by linarith [ht i hi]
    refine ⟨h1, h2, fun f ⟨_, _, ⟨T, hT⟩, _⟩ => (hT v v u le_rfl hu τ (by simp [he]) t).trans ?_⟩
    rw [if_neg (by simp [he]), if_neg fun ⟨i, hi, h⟩ => h.not_ge (ht i hi), add_zero, add_zero]
  · obtain ⟨h1, h2⟩ := (sliceVertex_ends v u τ t).2 fun i hi => by linarith [ht i hi]
    refine ⟨h1, h2, fun f ⟨_, _, ⟨T, hT⟩, _⟩ => (hT v u u hu le_rfl τ (by simp [he]) t).trans ?_⟩
    rw [if_neg fun ⟨i, hi, h⟩ => h.not_ge (ht i hi), if_neg (by simp [he]), add_zero, add_zero]

/-- **Broken metrics.**  Where the pieces of the coordinates in which `v` and `s` differ come long
before those of `s` and `u`, the functions are those of the pair `v`, `s` until shortly before the
late pieces, and those of the pair `s`, `u` from shortly after the early ones on. -/
theorem eq_factors (h : IsFamilyPerturbation a c B χ d f) :
    ∃ T, ∀ v s u, s ≤ v → u ≤ s → ∀ τ : Fin N → ℝ,
      (∀ i ∈ differing v s, ∀ j ∈ differing s u, τ i + T ≤ τ j) → ∀ t,
        ((∀ j ∈ differing s u, t + 1 ≤ τ j) → f v u τ t = f v s τ t) ∧
          ((∀ i ∈ differing v s, τ i + 2 ≤ t) → f v u τ t = f s u τ t) := by
  obtain ⟨T, hT⟩ := h.2.2.1
  refine ⟨T, fun v s u hs hu τ hτ t => ?_⟩
  have he : differing s s = ∅ := by simp [differing]
  refine ⟨fun ht => (hT v s u hs hu τ hτ t).trans (.trans ?_ (hT v s s hs le_rfl τ (by simp [he])
    t).symm), fun ht => (hT v s u hs hu τ hτ t).trans (.trans ?_ (hT s s u le_rfl hu τ
      (by simp [he]) t).symm)⟩
  · have h1 : ¬∃ j ∈ differing s u, τ j < t + 1 := fun ⟨j, hj, h⟩ => h.not_ge (ht j hj)
    have h2 : ¬∃ j ∈ differing s s, τ j < t + 1 := by simp [he]
    rw [if_neg h1, if_neg h2]
  · have h1 : ¬∃ i ∈ differing v s, t < τ i + 2 := fun ⟨i, hi, h⟩ => h.not_ge (ht i hi)
    have h2 : ¬∃ i ∈ differing s s, t < τ i + 2 := by simp [he]
    rw [if_neg h1, if_neg h2]

/-- **Long cylinders.**  Where some pieces come long before the others, there is a cylinder over a
vertex between them, and except near its ends the functions are the perturbation of this vertex. -/
theorem eq_perturbation_cylinder (h : IsFamilyPerturbation a c B χ d f) :
    ∃ T, ∀ v s u, s ≤ v → u ≤ s → ∀ τ : Fin N → ℝ,
      (∀ i ∈ differing v s, ∀ j ∈ differing s u, τ i + T ≤ τ j) → ∀ t,
        (∀ i ∈ differing v s, τ i + 2 ≤ t) → (∀ j ∈ differing s u, t + 1 ≤ τ j) →
          f v u τ t = (a s).perturbation := by
  obtain ⟨T, hT⟩ := h.2.2.1
  refine ⟨T, fun v s u hs hu τ hτ t h1 h2 => (hT v s u hs hu τ hτ t).trans ?_⟩
  rw [if_neg fun ⟨i, hi, h⟩ => h.not_ge (h1 i hi), if_neg fun ⟨i, hi, h⟩ => h.not_ge (h2 i hi),
    add_zero, add_zero]

/-- **Smoothness.**  On the slices over one vertex the values of the functions at a connection are
smooth in the translations and the time, and they tend to zero where a piece is in progress. -/
theorem exists_contDiff_value (h : IsFamilyPerturbation a c B χ d f) {v u : Fin N → Fin 2}
    (hu : u < v) {s : Fin N → Fin 2} {b : Form}
    (hb : b ∈ configurationSpace (Γ s).complement (a s).metric (M s)) :
    ∃ k : (Fin N → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ τ t,
      (¬IsStatic (differing v u) τ t → k (τ, t) = 0) ∧
      (IsStatic (differing v u) τ t → sliceVertex v u τ t = s → k (τ, t) = f v u τ t b) := by
  obtain ⟨F, C, hF, φ, π, ⟨hφ, hπ⟩, h⟩ := (h.2.1 v u hu).2 s
  obtain ⟨L, hL⟩ := hF.exists_value hb
  refine ⟨fun p => φ p * (a s).perturbation b + L (π p), (hφ.mul contDiff_const).add
    (L.contDiff.comp hπ), fun τ t => ⟨fun ht => ?_, fun ht hs => ?_⟩⟩
  · simp only [(h τ t).1 ht, map_zero, zero_mul, zero_add]
  · dsimp only
    rw [hL, ((h τ t).2.2 ht hs b hb).tsum_eq, add_sub_cancel]

/-- **Away from the pieces**, at the distance of one unit of time from all of them, the functions
are multiples of the perturbation of the vertex: there are no secondary perturbations. -/
theorem exists_eq_mul (h : IsFamilyPerturbation a c B χ d f) {v u : Fin N → Fin 2} (hu : u < v)
    {τ : Fin N → ℝ} {t : ℝ} (ht : ∀ i ∈ differing v u, t + 1 ≤ τ i ∨ τ i + 2 ≤ t)
    {s : Fin N → Fin 2} (hs : sliceVertex v u τ t = s) : ∃ r : ℝ,
      ∀ b ∈ configurationSpace (Γ s).complement (a s).metric (M s),
        f v u τ t b = r * (a s).perturbation b := by
  obtain ⟨F, C, -, φ, π, -, h⟩ := (h.2.1 v u hu).2 s
  refine ⟨φ (τ, t), fun b hb => ?_⟩
  have h1 := (h τ t).2.2 (fun i hi => (ht i hi).imp (fun h => by linarith) fun h => by linarith)
    hs b hb
  simp only [(h τ t).2.1 ht, lp.coeFn_zero, Pi.zero_apply, zero_div, zero_mul] at h1
  exact sub_eq_zero.1 (h1.unique hasSum_zero)

/-- **Translations** of all the pieces move the functions in time, and also the connections that are
carried along, where the functions `χ i` of the pieces have the sum one. -/
theorem eq_translate {v u : Fin N → Fin 2} (hu : u < v) (τ : Fin N → ℝ) (r t : ℝ) :
    (∀ f, IsFamilyPerturbation a c B χ d f →
        f v u (TranslationFamily.translate (differing v u) r τ) (t + r) = f v u τ t) ∧
      ((∀ x, ∑ i ∈ differing v u, χ i x = 1) → ∀ A,
        carriedConnection χ A (TranslationFamily.translate (differing v u) r τ) (t + r) =
          carriedConnection χ A τ t) := by
  refine ⟨fun f h => (h.2.1 v u hu).1 τ _ r t fun _ hi => if_pos hi, fun h A => ?_⟩
  have h1 : displacement χ (TranslationFamily.translate (differing v u) r τ) =
      fun x => displacement χ τ x + r := by
    funext x
    have h2 (i) : TranslationFamily.translate (differing v u) r τ i * χ i x =
        τ i * χ i x + if i ∈ differing v u then r * χ i x else 0 := by
      unfold TranslationFamily.translate
      split_ifs <;> ring
    simp only [displacement, h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, h x, mul_one]
  have h2 (k : Fin 3) : frameDeriv k (fun x => displacement χ τ x + r) =
      frameDeriv k (displacement χ τ) := by
    funext x
    simp [frameDeriv]
  simp only [carriedConnection, slide, h1, h2, add_sub_add_right_eq_sub]

end Consequences

/-! ### A point and an edge -/

section Edge

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M}

/-- For a cube of dimension zero the perturbation is that of the link. -/
theorem isFamilyPerturbation_point_iff
    (c : ∀ v u : Fin 0 → Fin 2, u < v → CobordismData Γ.linkCylinder a a) (B : Fin 0 → Set ℍ[ℝ])
    (χ : Fin 0 → ℍ[ℝ] → ℝ) (d : WithTop ℤ)
    (f : PairFunctions 0) :
    IsFamilyPerturbation (fun _ => a) c B χ d f ↔ ∀ τ t, f 0 0 τ t = a.perturbation := by
  refine ⟨fun h => h.1 0, fun h => ⟨fun s τ t => Subsingleton.elim 0 s ▸ h τ t, fun v u h =>
    absurd (Subsingleton.elim u v) h.ne, ⟨0, fun v s u _ _ τ _ t => ?_⟩, fun v u h =>
      absurd (Subsingleton.elim u v) h.ne⟩⟩
  rw [Subsingleton.elim v 0, Subsingleton.elim s 0, Subsingleton.elim u 0]
  exact (h τ t).trans (by simp)

/-- The edge of the interval. -/
theorem zero_lt_one_edge : (![0] : Fin 1 → Fin 2) < ![1] :=
  Pi.lt_def.2 ⟨fun i => by fin_cases i; decide, 0, by decide⟩

theorem differing_edge : differing (![1] : Fin 1 → Fin 2) ![0] = {0} := by decide

/-- The model connection is a point of the configuration space. -/
theorem model_mem (a : AuxData Γ M) : M ∈ configurationSpace Γ.complement a.metric M := by
  rw [configurationSpace, Set.mem_ofPred_eq, sub_self]
  exact isOrbifoldSmooth_zero_direction _ _ _

/-- Connections that agree on the sphere lie in the same configuration spaces. -/
theorem mem_configurationSpace_of_sphere {V : Set ℍ[ℝ]} (hV : V ⊆ Metric.sphere 0 1) (G : Gram)
    {b : Form} (hb : ∀ k x, ‖x‖ = 1 → b k x = M k x) : b ∈ configurationSpace V G M := by
  have h0 (y : ℍ[ℝ]) (hy : ‖y‖ = 1) : ((0, b - M) : Pair).1 y = (0 : Pair).1 y ∧
      ∀ k, ((0, b - M) : Pair).2 k y = (0 : Pair).2 k y := ⟨rfl, fun k => sub_eq_zero.2 (hb k y hy)⟩
  refine ⟨contDiffOn_const, fun k => contDiffOn_const (c := (0 : ℍ[ℝ])) |>.congr fun x hx =>
    (h0 _ (mem_sphere_zero_iff_norm.1 (hV hx))).2 k, fun x hx => ⟨rfl, fun k => ?_⟩, fun l =>
      ⟨0, fun x hx => ?_⟩⟩
  · rw [(h0 x (mem_sphere_zero_iff_norm.1 (hV hx))).2 k]
    rfl
  · obtain ⟨h1, h2⟩ := iterate_extendedHessian_congr_sphere G M l h0 x
      (mem_sphere_zero_iff_norm.1 (hV hx))
    rw [iterate_extendedHessian_zero] at h1 h2
    simp [pairNorm, h1, h2]

variable (c : ∀ v u : Fin 1 → Fin 2, u < v → CobordismData Γ.linkCylinder a a)
  (B : Fin 1 → Set ℍ[ℝ]) (χ : Fin 1 → ℍ[ℝ] → ℝ)
  (d : WithTop ℤ)

/-- Up to one unit of time before the piece there is the whole perturbation of the link. -/
theorem not_isFamilyPerturbation_early {b : Form} (hb : a.perturbation b ≠ 0) :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t b =>
      (if u 0 < v 0 then awayFromPiece (t - τ 0) - endBump (τ 0 - t - 1) else 1) *
        a.perturbation b := fun h => by
  have h1 := congrFun (((eq_perturbation_ends zero_lt_one_edge.le 0 (-(3 / 2))).1
    fun _ _ => by norm_num).2.2 _ h) b
  refine hb (h1.symm.trans ?_)
  norm_num [endBump_half, awayFromPiece_eq_one]

/-- From one unit of time after the piece on there is the whole perturbation of the link. -/
theorem not_isFamilyPerturbation_late {b : Form} (hb : a.perturbation b ≠ 0) :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t b =>
      (if u 0 < v 0 then awayFromPiece (t - τ 0) - endBump (t - τ 0 - 2) else 1) *
        a.perturbation b := fun h => by
  have h1 := congrFun (((eq_perturbation_ends zero_lt_one_edge.le 0 (5 / 2)).2
    fun _ _ => by norm_num).2.2 _ h) b
  refine hb (h1.symm.trans ?_)
  norm_num [endBump_half, awayFromPiece_eq_one]

/-- The perturbations move with the piece. -/
theorem not_isFamilyPerturbation_still :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t _ =>
      if u 0 < v 0 then τ 0 * endBump (t - τ 0 - 1) else 0 := fun h => by
  have h1 := congrFun ((h.2.1 ![1] ![0] zero_lt_one_edge).1 0 1 1 (3 / 2) fun _ _ => by simp) 0
  norm_num [endBump_half] at h1

variable {c B χ d} in
/-- In the family of the edge the values of the functions at the model connection are smooth from
the end of the piece on, and zero at its end. -/
theorem exists_contDiff_edge {f : PairFunctions 1}
    (h : IsFamilyPerturbation (fun _ => a) c B χ d f) : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ k 1 = 0 ∧
      ∀ t, 1 ≤ t → k t = f ![1] ![0] 0 t M := by
  obtain ⟨k, hk, h⟩ := exists_contDiff_value h zero_lt_one_edge (s := ![0]) (model_mem a)
  have h1 : ContDiff ℝ ∞ fun t : ℝ => k (0, t) := hk.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t => k (0, t), h1, ?_, fun t ht => ?_⟩
  · have h2 : Set.Ioo (0 : ℝ) 1 ⊆ {t | k (0, t) = 0} := fun t ht => (h 0 t).1 fun h => by
      have h3 := h 0 (by simp [differing_edge])
      simp only [Pi.zero_apply, zero_add] at h3
      exact h3.elim (not_le.2 ht.1) (not_le.2 ht.2)
    have h3 := closure_minimal h2 (isClosed_eq h1.continuous continuous_const)
    rw [closure_Ioo zero_ne_one] at h3
    exact h3 (Set.right_mem_Icc.2 zero_le_one)
  · obtain ⟨h2, h3⟩ := (sliceVertex_ends ![1] ![0] (0 : Fin 1 → ℝ) t).2 fun _ _ => by simpa using ht
    exact (h 0 t).2 h2 h3

/-- The perturbations tend to zero at the end of the piece. -/
theorem not_isFamilyPerturbation_end :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t _ =>
      if u 0 < v 0 then endBump (t - τ 0 - 1 / 2) else 0 := fun h => by
  obtain ⟨k, -, h0, h⟩ := exists_contDiff_edge h
  have h1 := (h 1 le_rfl).symm.trans h0
  norm_num [endBump_half] at h1

/-- The perturbations have no kinks. -/
theorem not_isFamilyPerturbation_kink :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t _ =>
      if u 0 < v 0 then max 0 (1 / 8 - |t - τ 0 - 3 / 2|) else 0 := fun h => by
  obtain ⟨k, hk, -, h⟩ := exists_contDiff_edge h
  refine not_differentiableAt_abs_zero (DifferentiableAt.congr_of_eventuallyEq
    (f := fun s => 1 / 8 - k (s + 3 / 2)) ?_ ?_)
  · exact (differentiableAt_const _).sub ((hk.differentiable (by simp) _).comp _
      (differentiableAt_id.add_const _))
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    rw [h _ (by linarith [neg_abs_le s])]
    simp only [Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero, add_sub_cancel_right]
    rw [if_pos (by decide), max_eq_right (by linarith)]
    ring

/-- The perturbations do not see the connection off the slice, as at the point `0`. -/
theorem not_isFamilyPerturbation_outside (ha : a.perturbation = fun _ => 0) :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t b =>
      if u 0 < v 0 then endBump (t - τ 0 - 1) * (b 0 0).re else 0 := fun h => by
  classical
  obtain ⟨F, C, hF, φ, π, -, hπ⟩ := (h.2.1 ![1] ![0] zero_lt_one_edge).2 ![0]
  obtain ⟨h1, h2⟩ := (sliceVertex_ends ![1] ![0] (0 : Fin 1 → ℝ) (3 / 2)).2 fun _ _ => by norm_num
  replace h1 := (hπ 0 (3 / 2)).2.2 h1 h2
  simp only [ha, mul_zero, sub_zero] at h1
  let b : Form := fun k x => if x = 0 then M k x + 1 else M k x
  have hb (k x) (hx : ‖x‖ = 1) : b k x = M k x := if_neg fun h => by simp [h] at hx
  have h4 (k : ℕ) : F k b = F k M := by
    obtain ⟨l, q, g, μ, hq, e⟩ := hF.2.1 k
    rw [e]
    exact cylinderFunctional_congr hq fun k x hx => hb k x hx.1
  have h3 := h1 b (mem_configurationSpace_of_sphere
    (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) _ hb)
  simp only [h4] at h3
  have h5 := (h1 M (model_mem a)).unique h3
  norm_num [endBump_half, b] at h5

/-- Along an edge the perturbation is that of the cobordism: secondary perturbations with a gradient
that is not zero are none over the cylinder without them. -/
theorem not_isFamilyPerturbation_secondary (ha : a.perturbation = fun _ => 0) {p : Form → ℝ}
    {b : Form} (hb : b ∈ configurationSpace Γ.complement a.metric M) {k : Fin 3} {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) (hp : variation Γ.complement p b k x ≠ 0) :
    ¬IsFamilyPerturbation (fun _ => a) (fun _ _ _ => a.productCobordism) B χ d fun v u τ t b =>
      if u 0 < v 0 then endBump (t - τ 0 - 1) * p b else 0 := fun h => by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  obtain ⟨hs, -⟩ := (sliceVertex_ends ![1] ![0] (0 : Fin 1 → ℝ) (3 / 2)).2 fun _ _ => by norm_num
  have h1 := (h.2.2.2 ![1] ![0] zero_lt_one_edge).1 (by simp [differing_edge]) (3 / 2) b fun _ => hb
  have e : (fun b => if (![0] : Fin 1 → Fin 2) 0 < (![1] : Fin 1 → Fin 2) 0 then
      endBump (3 / 2 - (0 : Fin 1 → ℝ) 0 - 1) * p b else 0) = p := funext fun b => by
    norm_num [endBump_half]
  simp only [staticPerturbation, if_pos hs, e, CobordismData.perturbation, endPerturbation, ha,
    variation_const hU hV, AuxData.productCobordism, smul_zero, add_zero, starTwo_zero,
    ite_self] at h1
  have h3 := GaugeAnalysis.HopfHessian.starOne_starTwo (GaugeAnalysis.InstantonChain.posDef_metric a hx)
    (b := 0) (fun k => congrFun (congrFun h1 k) x) k
  exact hp (by simpa [starOne] using h3.symm)

variable {B} in
/-- The metrics of the family move with the piece: they do not where the metric of the cobordism
changes outside the ball. -/
theorem not_isFamilyPerturbation_metric {t : ℝ} {x : ℍ[ℝ]}
    (hx : ∀ s, x ∈ (c ![1] ![0] zero_lt_one_edge).complement s) (hB : x ∉ B 0)
    (ht : (c ![1] ![0] zero_lt_one_edge).metric t x ≠ (c ![1] ![0] zero_lt_one_edge).metric 0 x)
    (f : PairFunctions 1) : ¬IsFamilyPerturbation (fun _ => a) c B χ d f := fun h => by
  obtain ⟨⟨D, S₀, ⟨-, -, g₁, g₀, hg⟩, -, hG, -⟩, -⟩ := (h.2.2.2 ![1] ![0] zero_lt_one_edge).2
  have h0 (τ : Fin 1 → ℝ) (s : ℝ) : movedTime B (differing ![1] ![0]) τ s x = s := by
    simp [movedTime, differing_edge, Set.indicator_of_notMem hB]
  -- at `x` the metric is that of the cobordism, moved by any `τ` if `x` lies in the ball `D 0`
  have h1 (τ : Fin 1 → ℝ) (s : ℝ) := (hG τ).2 s x (hx s)
  simp only [movedGram, h0] at h1
  by_cases hD : x ∈ D 0
  · refine ht ((h1 (fun _ => t) t).trans ?_)
    simp [movedTime, differing_edge, Set.indicator_of_mem hD]
  · have h2 (s : ℝ) : movedTime D (differing ![1] ![0]) 0 s x = s := by simp [movedTime]
    have h3 (s : ℝ) := ((hg s x (hx s).1).1 (.inr fun i _ => Subsingleton.elim 0 i ▸ hD)).2
      fun h4 => ((congrFun (hG 0).1 s).subset (hx s)).2.1 (by
        rwa [movedSurface, Set.mem_ofPred_eq, h2])
    simp only [movedGram, h0] at h3
    exact ht ((h3 t).trans (h3 0).symm)

/-- The solutions have to be regular.  A flat connection of the link is a solution over the
cylinder, and it is not regular when the function that carries the piece along is not smooth. -/
theorem not_isFamilyPerturbation_rough (ha : a.perturbation = fun _ => 0)
    (hM : M ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (hχ : ¬SmoothOn (χ 0) (Metric.sphere 0 1)) (hd : 0 ≤ d)
    (hD : HasDimension {0} (fun _ _ => Γ.complement) (fun _ _ x => productGram (a.metric x)) 0
      (0 : Fin 1 → ℝ) (fun _ => (0, M)) 0) :
    ¬IsFamilyPerturbation (fun _ => a) (fun _ _ _ => a.productCobordism) B χ d
      fun _ _ _ _ _ => 0 := fun h => by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have h1 := (h.2.2.2 ![1] ![0] zero_lt_one_edge).2
  have e1 : movedSlice B (differing ![1] ![0]) Γ.linkCylinder Γ.arcCylinder =
      fun _ _ => Γ.complement := by
    funext τ t
    exact Γ.sliceComplement_cylinder t
  have e2 : carriedConnection χ (fun _ => (0, M)) = fun _ _ => (0, M) :=
    funext fun τ => slide_static _ M
  have e3 : staticPerturbation (fun _ => Γ.complement) (fun _ => a.metric) ![1] ![0]
      (fun _ _ _ => 0) = fun _ _ B => starTwo a.metric
        (variation Γ.complement a.perturbation B) := by
    funext τ t b
    simp only [ha, staticPerturbation, variation_const hU hV, starTwo_zero, ite_self]
  have e4 : (fun (_ : Fin 1 → ℝ) (_ : ℝ) B => starTwo a.metric
      (variation Γ.complement a.perturbation B)) = 0 := by
    funext τ t b
    simp only [ha, variation_const hU hV, starTwo_zero, Pi.zero_apply]
  change IsRegularModuli _ _ (movedSlice B (differing ![1] ![0]) Γ.linkCylinder Γ.arcCylinder)
    (fun _ _ x => productGram (a.metric x)) (staticPerturbation (fun _ => Γ.complement)
      (fun _ => a.metric) ![1] ![0] fun _ _ _ => 0)
    (carriedConnection χ fun _ => (0, M)) _ _ _ _ at h1
  rw [e1, e2, e3] at h1
  have hs := a.isSolution_constant (differing_nonempty zero_lt_one_edge) hM 0
  rw [← differing_edge, ← e4] at hD
  exact hχ ((h1.2 M M 0 _ (mem_moduliSpace h1.1 hM hM hs) hs 0 hd hD).2.2.1.1 0)

end Edge

/-! ### A square -/

section Square

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} (c : ∀ v u : Fin 2 → Fin 2, u < v → CobordismData Γ.linkCylinder a a)
  (B : Fin 2 → Set ℍ[ℝ]) (χ : Fin 2 → ℍ[ℝ] → ℝ)
  (d : WithTop ℤ)

/-- The perturbations for one piece do not depend on the times of the other ones. -/
theorem not_isFamilyPerturbation_other :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t _ =>
      pieceBump (differing v u) τ t * (τ 0 - τ 1) := fun h => by
  have hd : differing (![1, 0] : Fin 2 → Fin 2) ![0, 0] = {0} := by decide
  have h1 := congrFun ((h.2.1 ![1, 0] ![0, 0] (Pi.lt_def.2 ⟨fun i => by fin_cases i <;> decide, 0,
    by decide⟩)).1 0 ![0, 1] 0 (3 / 2) fun i hi => by simp_all) 0
  norm_num [hd, pieceBump_singleton, endBump_half, endBump_eq_zero] at h1

/-- In the middle of a long cylinder there is the whole perturbation of its link. -/
theorem not_isFamilyPerturbation_middle {b : Form} (hb : a.perturbation b ≠ 0) :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t b =>
      (∏ i ∈ differing v u, awayFromPiece (t - τ i)) *
        (if v = 1 ∧ u = 0 then 1 - endBump (t - (τ 0 + τ 1) / 2) else 1) * a.perturbation b :=
    fun h => by
  obtain ⟨T, hT⟩ := eq_perturbation_cylinder h
  set T' := max T 5
  have h5 : 5 ≤ T' := le_max_right _ _
  have h1 := hT 1 ![0, 1] 0 (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) ![0, T']
  have hd₁ : differing (1 : Fin 2 → Fin 2) ![0, 1] = {0} := by decide
  have hd₂ : differing (![0, 1] : Fin 2 → Fin 2) 0 = {1} := by decide
  simp only [hd₁, hd₂, Finset.mem_singleton, forall_eq, and_self, if_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have h2 := congrFun (h1 (by linarith [le_max_left T 5]) ((T' + 1) / 2) (by linarith)
    (by linarith)) b
  rw [show (T' + 1) / 2 - (0 + T') / 2 = 1 / 2 by ring, endBump_half, sub_self, mul_zero,
    zero_mul] at h2
  exact hb h2.symm

/-- In a cylinder between two pieces, however short, there are no secondary perturbations at the
distance of one unit of time from both. -/
theorem not_isFamilyPerturbation_between (ha : a.perturbation = fun _ => 0) :
    ¬IsFamilyPerturbation (fun _ => a) c B χ d fun v u τ t _ =>
      if v = 1 ∧ u = 0 then endBump (τ 1 - τ 0 - 6) * endBump (t - τ 0 - 2) else 0 := fun h => by
  obtain ⟨r, hr⟩ := exists_eq_mul h (v := 1) (u := 0) (Pi.lt_def.2 ⟨fun i => by
    fin_cases i <;> decide, 0, by decide⟩) (τ := ![0, 13 / 2]) (t := 5 / 2) (fun i _ => by
      fin_cases i <;> norm_num) rfl
  have h1 := hr _ (model_mem a)
  norm_num [ha, endBump_half] at h1

end Square

end Perturbations

end SingularInstanton.CubeFamilySanity
