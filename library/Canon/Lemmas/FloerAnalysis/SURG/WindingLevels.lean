/-
The lifts of a winding frame and their sums at the generators of its triple diagrams.
-/
import Canon.Lemmas.FloerAnalysis.SURG.PolygonLabel
import Canon.Lemmas.FloerAnalysis.SURG.WindingClasses
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# Lifts in the bands of a winding frame

One lift of the map to the circle on the plane of each band gives the lifts along the cores and
along the winding family.  The cores are cut at the radius of the longitude and the winding curve
outside the band.  The sum of the cut lifts is then one less the level at a generator of the
knot's diagram, the turns less the full turns at a generator in the band of the surgered diagram,
and the two sums differ by a constant at the common points of the two families.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.coreAngle`: the angle at which the turns are read.
* `FloerAnalysis.Surgery.WindingFrame.IsBandLifts`, `IsWindingLifts`: the lifts.
* `FloerAnalysis.Surgery.WindingFrame.coreSum`, `windingSum`: the sums of the cut lifts.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_bandLifts`, `exists_windingLifts`.
* `FloerAnalysis.Surgery.WindingFrame.coreSum_eq`, `windingSum_eq`, `coreSum_sub_windingSum`.
-/

open Set Function HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- An angle less than a half is, past a cut outside the band, one turn back. -/
theorem floor_band_sub_cut {s θ₁ : ℝ} (hs : |s| < 1 / 2)
    (hθ₁ : θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2)) (m : ℤ) :
    ⌊(s + m * (2 * π) - θ₁) / (2 * π)⌋ = m - 1 := by
  have h := abs_lt.1 hs
  have hπ := Real.two_pi_pos
  rw [show (s + m * (2 * π) - θ₁) / (2 * π) = (s - θ₁) / (2 * π) + m by field_simp; ring,
    Int.floor_add_intCast, Int.floor_eq_iff.2 (show ((-1 : ℤ) : ℝ) ≤ (s - θ₁) / (2 * π) ∧
      (s - θ₁) / (2 * π) < ((-1 : ℤ) : ℝ) + 1 by
        push_cast
        rw [le_div_iff₀ hπ, div_lt_iff₀ hπ]
        constructor <;> linarith [hθ₁.1, hθ₁.2])]
  ring

/-- A cut lift at a level of the period left of the cut. -/
theorem cutLift_of_mem {H : ℝ → ℝ} {θ₀ q : ℝ} (hq : q ∈ Ico (θ₀ - 2 * π) θ₀) :
    cutLift H 1 θ₀ q = H q + 2 * π := by
  have hπ := Real.two_pi_pos
  rw [cutLift, Int.floor_eq_iff.2 (show ((-1 : ℤ) : ℝ) ≤ (q - θ₀) / (2 * π) ∧
    (q - θ₀) / (2 * π) < ((-1 : ℤ) : ℝ) + 1 by
      push_cast
      rw [le_div_iff₀ hπ, div_lt_iff₀ hπ]
      constructor <;> linarith [hq.1, hq.2])]
  push_cast
  ring

/-- Without degree a cut lift is the lift. -/
theorem cutLift_zero (H : ℝ → ℝ) (θ₀ θ : ℝ) : cutLift H 0 θ₀ θ = H θ := by
  simp [cutLift]

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The angle at which the turns of a point of a core are read. -/
def coreAngle (j : Fin d) (u : Circle) : ℝ :=
  if j = F.μ then coreLevel F.s₀ u else Complex.arg u

/-- It is an angle of the point. -/
theorem exp_coreAngle (j : Fin d) (u : Circle) : Circle.exp (F.coreAngle j u) = u := by
  rw [coreAngle]
  split_ifs
  exacts [exp_coreLevel _ u, Circle.exp_arg u]

/-- The turns of a tuple, curve by curve. -/
theorem baseTurns_eq_sum (Hb : Fin d → ℝ → ℝ) (σ : Fin d → Circle) :
    baseTurns F.s₀ F.μ Hb σ = ∑ j, turns (Hb j) (F.coreAngle j (σ j)) := by
  rw [baseTurns, ← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), coreAngle, if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [coreAngle, if_neg (Finset.ne_of_mem_erase hj)]

/-- The degree along a core. -/
def coreDegree (j : Fin d) : ℤ :=
  if j = F.μ then 1 else 0

/-- The degree along a curve of the winding family. -/
def windingDegree (a b : ℕ) (j : Fin d) : ℤ :=
  if j = F.μ then -((a : ℤ) + b + 1) else 0

/-- The functions `M j` are lifts of the map on the planes of the bands and have the turns `Hb`
at the crossings of the cores with the lower circles. -/
structure IsBandLifts (Hb : Fin d → ℝ → ℝ) (M : Fin d → ℝ × ℝ → ℝ) : Prop where
  /-- They are continuous. -/
  continuous : ∀ j, Continuous (M j)
  /-- They lift the map. -/
  exp_eq : ∀ j p, Circle.exp (M j p) = F.map (F.band j p)
  /-- Their degrees. -/
  add_two_pi : ∀ j s t, M j (s + 2 * π, t) = M j (s, t) + F.coreDegree j * (2 * π)
  /-- Their turns on the radii of the lower circles. -/
  apply_crossing : ∀ j i u, F.core j u ∈ range (F.lower i) → ∀ t, |t| < 1 →
    M j (F.coreAngle j u, t) = turns (Hb j) (F.coreAngle j u) * (2 * π)

/-- The functions `Hw` are lifts along the winding family that agree with `M` in the bands. -/
structure IsWindingLifts (a b : ℕ) (M : Fin d → ℝ × ℝ → ℝ) (Hw : Fin d → ℝ → ℝ) : Prop where
  /-- They are lifts. -/
  isLift : ∀ j, IsCircleLift F.map (F.winding a b j) (Hw j)
  /-- Their degrees. -/
  add_two_pi : ∀ j θ, Hw j (θ + 2 * π) = Hw j θ + F.windingDegree a b j * (2 * π)
  /-- In the band of the meridian. -/
  apply_band : ∀ θ : ℝ, |θ| < 1 →
    Hw F.μ θ = M F.μ (F.s₀ + windingShift (1 / 2) (1 / 4) a b θ, θ)
  /-- Along the translates. -/
  apply_translate : ∀ j, j ≠ F.μ → ∀ s, Hw j s = M j (s, translateHeight s)

/-- The sum of the lifts along the cores, cut at the radius of the longitude. -/
def coreSum (M : Fin d → ℝ × ℝ → ℝ) : SymmetricProductSpace S d → ℝ :=
  pointSum F.core fun j => cutLift (fun s => M j (s, 0)) (F.coreDegree j) F.s₀

/-- The sum of the lifts along the winding family, cut at the angle `θ₁`. -/
def windingSum (a b : ℕ) (Hw : Fin d → ℝ → ℝ) (θ₁ : ℝ) : SymmetricProductSpace S d → ℝ :=
  pointSum (F.winding a b) fun j => cutLift (Hw j) (F.windingDegree a b j) θ₁

variable {F} {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ} {Hw : Fin d → ℝ → ℝ} {a b : ℕ}

/-- The restrictions to the cores are lifts. -/
theorem IsBandLifts.isLift (hM : F.IsBandLifts Hb M) (j : Fin d) :
    IsCircleLift F.map (F.core j) fun s => M j (s, 0) :=
  ⟨(hM.continuous j).comp (by fun_prop), fun s => by rw [hM.exp_eq, F.core_exp]⟩

/-- Over whole periods. -/
theorem IsBandLifts.add_int_mul (hM : F.IsBandLifts Hb M) (j : Fin d) (s t : ℝ) (m : ℤ) :
    M j (s + m * (2 * π), t) = M j (s, t) + (m * F.coreDegree j : ℤ) * (2 * π) :=
  IsCircleLift.add_int_mul (H := fun r => M j (r, t)) (fun r => hM.add_two_pi j r t) s m

variable [RiemannSurface S] {H : Fin d → ℝ → ℝ}

/-- The lifts of a winding frame extend to lifts on the planes of its bands. -/
theorem exists_bandLifts (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) : ∃ M, F.IsBandLifts Hb M := by
  have hbase : ∀ j, ∃ M : ℝ × ℝ → ℝ, Continuous M ∧
      (∀ p, Circle.exp (M p) = F.map (F.band j p)) ∧
      (∀ s t, M (s + 2 * π, t) = M (s, t) + F.coreDegree j * (2 * π)) ∧
      (j = F.μ → ∀ s, M (s, 0) = Hb F.μ s) ∧
      (j ≠ F.μ → ∀ s, M (s, translateHeight s) = H j s) := by
    intro j
    obtain ⟨L, hL, hL2⟩ : ∃ L, IsCircleLift F.map (F.core j) L ∧ (j = F.μ → L = Hb F.μ) := by
      rcases eq_or_ne j F.μ with rfl | hj
      · exact ⟨_, hW.isLift_meridian, fun _ => rfl⟩
      · obtain ⟨L, hL⟩ := exists_isCircleLift F.map (F.isSmoothEmbedding_core j).contMDiff.continuous
        exact ⟨L, hL, fun h => absurd h hj⟩
    obtain ⟨M, hMc, hMG, hM0, hMp⟩ := exists_bandLift F.map (F.isBand j).contMDiff.continuous
      (F.isBand j).periodic hL.1 (fun s => by rw [hL.2, F.core_exp]) (n := F.coreDegree j)
      (fun s => by
        rw [F.degree_core j L hL s, coreDegree]
        split_ifs <;> simp)
    rcases eq_or_ne j F.μ with rfl | hj
    · exact ⟨M, hMc, hMG, hMp, fun _ s => by rw [hM0, hL2 rfl], fun h => absurd rfl h⟩
    have hlong : ∀ s, F.longFamily j (Circle.exp s) = F.band j (s, translateHeight s) := fun s => by
      rw [longFamily, update_of_ne hj]
      exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s
    have hc : Continuous fun s => M (s, translateHeight s) :=
      hMc.comp (continuous_id.prodMk translateHeight_spec.1.continuous)
    have hM' : IsCircleLift F.map (F.longFamily j) fun s => M (s, translateHeight s) :=
      ⟨hc, fun s => by rw [hMG, hlong]⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hM'.2 0).trans ((hW.isLift j).2 0).symm)
    refine ⟨fun p => M p - m * (2 * π), hMc.sub continuous_const, fun p => ?_, fun s t => ?_,
      fun h => absurd h hj, fun _ s => ?_⟩
    · rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hMG]
    · simp only [hMp]; ring
    · have := hM'.sub_eq_sub (hW.isLift j) 0 s
      linarith
  choose M hMc hMG hMp hMμ hMj using hbase
  refine ⟨M, hMc, hMG, hMp, fun j i u hu t ht => ?_⟩
  set q := F.coreAngle j u
  have hcore : F.core j u = F.band j (q, 0) := by
    conv_lhs => rw [← F.exp_coreAngle j u, F.core_exp]
  have hq : q ∈ F.level j i := ((F.isRadial j).mem_iff i (q, 0) (by simp)).1 (hcore ▸ hu)
  have hflat : ∀ r, |r| < 1 → M j (q, r) = M j (q, 0) := fun r hr =>
    bandLift_eq_core (hMc j) (hMG j) (fun r' hr' => by
      obtain ⟨z, hz⟩ := ((F.isRadial j).mem_iff i (q, r') hr').2 hq
      rw [← hz, F.map_lower]) hr
  obtain ⟨z, hz⟩ := hu
  rcases eq_or_ne j F.μ with rfl | hj
  · have h1 : F.map (F.core F.μ (Circle.exp q)) = 1 := by
      rw [F.exp_coreAngle, ← hz, F.map_lower]
    obtain ⟨k, hk⟩ := hW.isLift_meridian.exists_eq_int_mul h1
    rw [hflat t ht, hMμ _ rfl, hk, Surgery.turns_eq hk]
  · have hqa : q = Complex.arg u := if_neg hj
    have hsm := (translateHeight_spec.2.2 q).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    obtain ⟨z', hz'⟩ := ((F.isRadial j).mem_iff i (q, translateHeight q) hsm).2 hq
    have h1 : F.map (F.longFamily j (Circle.exp q)) = 1 := by
      rw [longFamily, update_of_ne hj, graphCircle,
        Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1), ← hz',
        F.map_lower]
    obtain ⟨k, hk⟩ := (hW.isLift j).exists_eq_int_mul h1
    have he : turns (H j) q = turns (Hb j) q := by
      have := hW.turns_eq j hj i u ⟨z, hz⟩
      rwa [id_eq, ← hqa] at this
    rw [hflat t ht, ← hflat _ hsm, hMj j hj, hk, ← he, Surgery.turns_eq hk]

/-- Lifts along the winding family that agree with those in the bands. -/
theorem exists_windingLifts (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) (hM : F.IsBandLifts Hb M) (a b : ℕ) :
    ∃ Hw, F.IsWindingLifts a b M Hw := by
  have hlong : F.longFamily F.μ = F.long := by rw [longFamily, update_self]
  have hH : IsCircleLift F.map F.long (H F.μ) := hlong ▸ hW.isLift F.μ
  set δ : ℝ := 1 / 2 with hδ
  have hδ1 : |(-δ : ℝ)| < 1 := by norm_num [hδ]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, M F.μ (F.s₀, -δ) = H F.μ (-δ) + m * (2 * π) :=
    Circle.exp_eq_exp.1 (by rw [hM.exp_eq, hH.2, F.isRadius.apply_exp _ hδ1])
  set H₀ : ℝ → ℝ := fun θ => H F.μ θ + m * (2 * π) with hH₀d
  have hH₀ : IsCircleLift F.map F.long H₀ :=
    ⟨hH.1.add continuous_const, fun θ => by
      rw [hH₀d, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hH.2]⟩
  obtain ⟨L, hL, hL0⟩ :=
    exists_windingLift_init F.isRadius (F.isBand _) a b isMiddle (by norm_num) hH₀
  obtain ⟨hband, -, hdeg⟩ := F.isRadius.exists_windingLift (F.isBand _) a b isMiddle
    (by norm_num) (hM.continuous F.μ) (hM.exp_eq F.μ)
    (fun s t => by simp [hM.add_two_pi, coreDegree]) hH₀ hL hL0
  refine ⟨update (fun j s => M j (s, translateHeight s)) F.μ L, fun j => ?_, fun j θ => ?_,
    fun θ hθ => ?_, fun j hj s => by rw [update_of_ne hj]⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, winding_self]; exact hL
    · rw [update_of_ne hj]
      exact ⟨(hM.continuous j).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
        fun s => by rw [hM.exp_eq, F.winding_exp a b hj]⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, hdeg 0 (fun θ => by simp [hH₀d, hW.degree_zero F.μ θ]) θ, windingDegree,
        if_pos rfl, zero_sub]
    · simp [windingDegree, hj, translateHeight_spec.2.1 θ, hM.add_two_pi,
        coreDegree]
  · rw [update_self, hband θ hθ, hH₀d]
    linarith

/-- At a generator of the knot's diagram the sum along the cores is one less the level. -/
theorem coreSum_eq (hM : F.IsBandLifts Hb M) {v : SymmetricProductSpace S d}
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :
    F.coreSum M v = (1 - F.coreGrading Hb v : ℤ) * (2 * π) := by
  set σ := torusParam F.core v
  have hmk := mk_torusParam hv.2
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hmk.symm ▸ hv.1 :
    SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∈ torus (range ∘ F.lower))
  rw [coreSum, pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
    (fun j => periodic_cutLift (fun θ => hM.add_two_pi j θ 0) F.s₀)
    (s := fun j => F.coreAngle j (σ j)) (by simpa only [F.exp_coreAngle] using hmk),
    Finset.sum_congr rfl fun j _ => show cutLift (fun s => M j (s, 0)) (F.coreDegree j) F.s₀
      (F.coreAngle j (σ j)) = (turns (Hb j) (F.coreAngle j (σ j)) + F.coreDegree j : ℤ) * (2 * π)
      from ?_,
    coreGrading, F.baseTurns_eq_sum]
  · simp only [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib]
    congr 2
    simp [coreDegree]
    ring
  · have h := hM.apply_crossing j (e j) (σ j) (he j) 0 (by simp)
    rw [coreDegree]
    split_ifs with hj
    · rw [cutLift_of_mem, h]
      · push_cast; ring
      · simpa [coreAngle, hj] using coreLevel_mem F.s₀ (σ j)
    · rw [cutLift_zero, h, add_zero]

/-- At a generator in the band of the surgered diagram the sum along the winding family is the
turns less the full turns, less those of the whole band. -/
theorem windingSum_eq (hM : F.IsBandLifts Hb M) (hHw : F.IsWindingLifts a b M Hw) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2))
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) :
    F.windingSum a b Hw θ₁ (SymmetricProductSpace.mk fun j => F.winding a b j
        (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) =
      (baseTurns F.s₀ F.μ Hb σ - k - ((a : ℤ) + b + 1) : ℤ) * (2 * π) := by
  obtain ⟨e, he⟩ := hσ
  set q := coreLevel F.s₀ (σ F.μ)
  have hqL : q ∈ F.level F.μ (e F.μ) := by
    have h := he F.μ
    rw [← exp_coreLevel F.s₀ (σ F.μ), F.core_exp] at h
    exact ((F.isRadial F.μ).mem_iff _ (q, 0) (by simp)).1 h
  have hq := (F.isRadial F.μ).mem_Ioo (F.isBand F.μ)
    (fun h => F.level_ne (e F.μ) h 0 (by simp)) hqL (coreLevel_mem F.s₀ (σ F.μ))
  obtain ⟨hθ, hlev⟩ := isMiddle.bandAngle_spec (level_mem_Ioo (a := a) (b := b) hq hk)
  set θk := bandAngle (1 / 2) (1 / 4) a b F.s₀ (q - 2 * π * k)
  rw [windingSum, pointSum_eq (F.isCurveFamily_winding a b).injective
    (F.isCurveFamily_winding a b).disjoint
    (fun j => periodic_cutLift (hHw.add_two_pi j) θ₁)
    (s := fun j => if j = F.μ then θk else Complex.arg (σ j)) (congrArg _ (funext fun j => by
      split_ifs with hj
      · subst hj; rw [windingTuple, update_self]
      · rw [windingTuple, update_of_ne hj, Circle.exp_arg, id_eq])),
    Finset.sum_congr rfl fun j _ => show cutLift (Hw j) (F.windingDegree a b j) θ₁
      (if j = F.μ then θk else Complex.arg (σ j)) =
        (turns (Hb j) (F.coreAngle j (σ j)) +
          if j = F.μ then -(k : ℤ) - ((a : ℤ) + b + 1) else 0 : ℤ) * (2 * π) from ?_,
    F.baseTurns_eq_sum]
  · simp only [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    congr 2
    ring
  · rw [windingDegree]
    split_ifs with hj
    · subst hj
      have hθ' : |θk| < 1 / 2 := abs_lt.2 hθ
      have hfl : ⌊(θk - θ₁) / (2 * π)⌋ = -1 := by simpa using floor_band_sub_cut hθ' hθ₁ 0
      have h := hM.apply_crossing F.μ (e F.μ) (σ F.μ) (he F.μ) θk (hθ'.trans (by norm_num))
      rw [coreAngle, if_pos rfl] at h ⊢
      rw [cutLift, hfl, hHw.apply_band _ (hθ'.trans (by norm_num)), hlev,
        show q - 2 * π * k = q + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring, hM.add_int_mul, h,
        coreDegree, if_pos rfl]
      push_cast
      ring
    · have hsm := (translateHeight_spec.2.2 (Complex.arg (σ j))).trans_lt
        (by norm_num : (1 / 4 : ℝ) < 1)
      have h := hM.apply_crossing j (e j) (σ j) (he j) (translateHeight (Complex.arg (σ j)))
      rw [coreAngle, if_neg hj] at h ⊢
      rw [cutLift_zero, hHw.apply_translate j hj, h hsm, add_zero]

/-- At a common point of the winding family and the cores the two sums differ by a constant. -/
theorem coreSum_sub_windingSum (hM : F.IsBandLifts Hb M) (hHw : F.IsWindingLifts a b M Hw)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2)) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core)) :
    F.coreSum M x - F.windingSum a b Hw θ₁ x = (2 * (a : ℤ) + b + 2 : ℤ) * (2 * π) := by
  set u := torusParam (F.winding a b) x
  have hmk := mk_torusParam hx.1
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hmk.symm ▸ hx.2 :
    SymmetricProductSpace.mk (fun j => F.winding a b j (u j)) ∈ torus (range ∘ F.core))
  have hdiff : ∀ j, ∃ s r : ℝ, u j = Circle.exp s ∧
      F.winding a b j (u j) = F.core j (Circle.exp r) ∧
      cutLift (fun t => M j (t, 0)) (F.coreDegree j) F.s₀ r -
          cutLift (Hw j) (F.windingDegree a b j) θ₁ s =
        (if j = F.μ then 2 * (a : ℤ) + b + 2 else 0 : ℤ) * (2 * π) := by
    intro j
    obtain ⟨v, hv⟩ := he j
    obtain ⟨hje, s, r, hs, hr, h⟩ := F.winding_core_cases a b hv.symm
    rw [← hje] at hv
    rcases h with ⟨hj, hh, m, hm⟩ | ⟨rfl, rfl, m, hm⟩
    · refine ⟨s, r, hs, by rw [← hr, hv], ?_⟩
      rw [coreDegree, windingDegree, if_neg hj, if_neg hj, if_neg hj, cutLift_zero, cutLift_zero,
        hHw.apply_translate j hj, hh, show s = r + m * (2 * π) by linarith, hM.add_int_mul,
        coreDegree, if_neg hj]
      simp
    · refine ⟨0, F.s₀ - π, hs, ?_, ?_⟩
      · rw [← hv, hr]
        refine congrArg _ (Circle.exp_eq_exp.2 ⟨(a : ℤ) - (-m) + 0, ?_⟩).symm
        rw [windingShift, windingTurns_zero] at hm
        push_cast
        linarith
      · have hfl : ⌊((0 : ℝ) - θ₁) / (2 * π)⌋ = -1 := by
          simpa using floor_band_sub_cut (s := 0) (by norm_num) hθ₁ 0
        rw [coreDegree, if_pos rfl, windingDegree, if_pos rfl, if_pos rfl,
          cutLift_of_mem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, cutLift, hfl,
          hHw.apply_band 0 (by norm_num), windingShift, windingTurns_zero,
          show F.s₀ + -(2 * π * (a + 1 / 2)) = F.s₀ - π + ((-a : ℤ) : ℝ) * (2 * π) by
            push_cast; ring, hM.add_int_mul, coreDegree, if_pos rfl]
        push_cast
        ring
  choose s r hs hr hd using hdiff
  rw [coreSum, windingSum,
    pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
      (fun j => periodic_cutLift (fun θ => hM.add_two_pi j θ 0) F.s₀) (s := r)
      (by rw [← hmk]; exact congrArg _ (funext fun j => (hr j).symm)),
    pointSum_eq (F.isCurveFamily_winding a b).injective (F.isCurveFamily_winding a b).disjoint
      (fun j => periodic_cutLift (hHw.add_two_pi j) θ₁) (s := s)
      (by rw [← hmk]; exact congrArg _ (funext fun j => congrArg _ (hs j).symm)),
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => hd j, ← Finset.sum_mul,
    ← Int.cast_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

end WindingFrame

end FloerAnalysis.Surgery
