/-
Closures of braids are closures of oriented tangles.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Wrap
import Canon.Lemmas.Homfly.Annulus.MulClosure

/-!
# Closures of braids are closures of oriented tangles

The geometric braid of a word is drawn over the rectangle so that its strands rest near the upper
and the lower side. It has a closure by the wiring of the rectangle into the annulus, and the class
of this closure in the skein of the annulus is the closure of the braid.

## Main results

* `ComparisonTheorems.AnnulusClosure.isClosure_restingBraid`: the drawn braid has a closure.
* `ComparisonTheorems.AnnulusClosure.mk_restingLink`: its class is the closure of the braid.
* `ComparisonTheorems.AnnulusClosure.closureSpan_le`: closures of braids are closures of tangles.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Braid Braid.ClosedBraid
open Homfly.Annulus (region)
open scoped ContDiff

variable {n : ℕ}

/-! ### The braid of a word, drawn with rests at both ends -/

variable (w : List (Fin (n - 1) × Bool))

/-- The strand number `k` of the geometric braid of a word, run so fast that it rests in the first
and in the last quarter of the unit interval. -/
def restingPath (k : Fin n) (s : ℝ) : ℂ :=
  strand w k ((w.length + 1) * (2 * s - 1 / 2))

/-- In the first quarter the path rests at the slot where it starts. -/
theorem restingPath_of_le (k : Fin n) {s : ℝ} (hs : s ≤ 1 / 4) : restingPath w k s = (k.val : ℂ) :=
  strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

/-- In the last quarter the path rests at the slot where it ends. -/
theorem restingPath_of_ge (k : Fin n) {s : ℝ} (hs : 3 / 4 ≤ s) :
    restingPath w k s = ((strandPerm w k).val : ℂ) :=
  strand_of_length_le w k (by nlinarith [Nat.cast_nonneg (α := ℝ) w.length])

/-- The paths are smooth. -/
theorem contDiff_restingPath (k : Fin n) : ContDiff ℝ ∞ (restingPath w k) :=
  (contDiff_strand w k).comp (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
    contDiff_const))

/-- The paths lead from the slots to their images under the permutation of the word. -/
theorem isBraidPath_restingPath : IsBraidPath (strandPerm w) (restingPath w) 2 where
  nonneg := zero_le_two
  contDiff := contDiff_restingPath w
  of_nonpos k _ hs := restingPath_of_le w k (by linarith)
  of_le k _ hs := restingPath_of_ge w k (by linarith)
  re_lt k s := (strand_re_mem w k _).2.trans_lt (sub_one_lt _)

/-- The strand number `k` of the braid, drawn over the rectangle: the braid is seen from above, its
depth runs down the rectangle. -/
def restingStrand (k : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + (restingPath w k s).re, 1 - s, -(restingPath w k s).im]

/-- A drawn strand is smooth. -/
theorem contDiff_restingStrand (k : Fin n) : ContDiff ℝ ∞ (restingStrand w k) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_restingPath w k))
  · exact contDiff_const.sub contDiff_id
  · exact (Complex.imCLM.contDiff.comp (contDiff_restingPath w k)).neg

/-- A drawn strand runs down the rectangle at constant speed. -/
theorem deriv_restingStrand_one (k : Fin n) (s : ℝ) : deriv (restingStrand w k) s 1 = -1 := by
  have h := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
    (((contDiff_restingStrand w k).differentiable (by simp)).differentiableAt.hasDerivAt (x := s))
  refine h.unique ?_
  simpa [Function.comp_def, restingStrand] using (hasDerivAt_id' s).const_sub 1

/-- The drawn strands form an oriented tangle over the rectangle. -/
theorem isSurfaceTangle_restingStrand : IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n)
    (squareBottom n) ⟨n, 0, fun k => (restingStrand w k, fun _ => vertical), Fin.elim0⟩ := by
  refine ⟨fun i => ⟨contDiff_restingStrand w i, contDiff_const, fun t _ =>
      ⟨fun h => ?_, fun b h => ?_⟩⟩, fun j => j.elim0, fun i i' t ht t' ht' h => ?_,
    fun j => j.elim0, fun _ j => j.elim0, fun i t ht => ?_, fun j => j.elim0, ?_, ?_,
    fun _ => ⟨rfl, rfl⟩⟩
  · have h1 := deriv_restingStrand_one w i t
    change deriv (restingStrand w i) t = 0 at h
    simp [h] at h1
  · have h1 := deriv_restingStrand_one w i t
    have e1 := congrArg (fun p => p 1) h
    have e2 := congrArg (fun p => p 2) h
    simp [vertical, h1] at e1 e2
    simp [e1] at e2
  · have e0 := congrArg (fun p => p 0) h
    have e1 := congrArg (fun p => p 1) h
    have e2 := congrArg (fun p => p 2) h
    simp [restingStrand] at e0 e1 e2
    subst e1
    exact ⟨strand_injective w _ (Complex.ext e0 e2), rfl⟩
  · show shadow (restingStrand w i t) ∈ interior (PlanarAlgebra.standardBox n)
    rw [PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    have hm := strand_re_mem w i ((w.length + 1) * (2 * t - 1 / 2))
    refine ⟨?_, ?_⟩ <;> simp [shadow, restingStrand, restingPath] <;> constructor <;>
      linarith [ht.1, ht.2, hm.1, hm.2]
  · rw [squareTop, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    ext k
    fin_cases k <;> simp [restingStrand, restingPath_of_le, onPlane, add_comm]
  · rw [squareBottom, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans ((strandPerm w).surjective.range_comp _)
    have h : (3 / 4 : ℝ) ≤ 1 := by norm_num
    ext k
    fin_cases k <;> simp [restingStrand, restingPath_of_ge w i h, onPlane, add_comm]

/-- The geometric braid of a word, drawn over the rectangle with the blackboard parallel and with
rests at both ends. -/
def restingBraid : NTangle n :=
  ⟨_, isSurfaceTangle_restingStrand w⟩

/-! ### The closed braid along the drawn strands -/

/-- The radii of the loop that runs through the drawn braid in the first half of a turn. -/
def restingR : Fin n → ℝ → ℝ :=
  pathLoopR (strandPerm w) (restingPath w) 2

/-- The heights of the loop that runs through the drawn braid in the first half of a turn. -/
def restingZ : Fin n → ℝ → ℝ :=
  pathLoopZ (strandPerm w) (restingPath w) 2

/-- The radii lie between `1` and `n`. -/
theorem restingR_mem (k : Fin n) (θ : ℝ) : 1 ≤ restingR w k θ ∧ restingR w k θ ≤ n := by
  have h : 0 ≤ (n : ℝ) - restingR w k θ ∧ (n : ℝ) - restingR w k θ ≤ n - 1 := by
    rw [restingR, pathLoopR, monodromyExtend, sub_sub_cancel]
    exact strand_re_mem w _ _
  constructor <;> linarith [h.1, h.2]

/-- The loop reads the word. -/
theorem readsOn_resting :
    ReadsOn (restingR w) (restingZ w) w (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hb := isBraidPath_restingPath w
  have hl : (0 : ℝ) < w.length + 1 := by positivity
  have harg : ∀ θ : ℝ, (w.length + 1) * (2 * (2 * (θ / (2 * Real.pi))) - 1 / 2) =
      (θ - Real.pi / 4) / (Real.pi / (2 * (w.length + 1))) := fun θ => by
    field_simp
    ring
  have hread : ReadsOn (restingR w) (restingZ w) w (Equiv.refl (Fin n)) (Real.pi / 4)
      (2 * Real.pi) := by
    refine readsOn_of_strand (n : ℝ) (δ := Real.pi / (2 * (w.length + 1))) (by positivity) w
      (Equiv.refl (Fin n)) (by linarith) ?_ (fun θ hθ a => ?_) fun θ hθ a => ?_
    · have : Real.pi / (2 * (w.length + 1)) * w.length ≤ Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      linarith
    · rw [restingR, pathLoopR_of_mem_Icc hb a ⟨by linarith [hθ.1], hθ.2⟩, restingPath, harg]
      rfl
    · rw [restingZ, pathLoopZ_of_mem_Icc hb a ⟨by linarith [hθ.1], hθ.2⟩, restingPath, harg]
      rfl
  refine hread.extend_left (by linarith) fun θ hθ a b hab => ?_
  have h1 : 2 * (θ / (2 * Real.pi)) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hθ.2]
  have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
  rw [restingR, pathLoopR_of_mem_Icc hb a hθ', pathLoopR_of_mem_Icc hb b hθ',
    restingPath_of_le w a h1, restingPath_of_le w b h1]
  simpa using hab

/-- The radii of the same loop, moved by an increasing function so that the squashed radii are
those of the wrapped strip. -/
def closedR (k : Fin n) (θ : ℝ) : ℝ :=
  restingR w k θ / (n + 1 - restingR w k θ)

/-- The squashed radii are those of the wrapped strip. -/
theorem squash_closedR (k : Fin n) (θ : ℝ) :
    AnnulusLoop.squash (closedR w k θ) = 1 + restingR w k θ / (n + 1) := by
  have h := restingR_mem w k θ
  have h1 : (n : ℝ) + 1 - restingR w k θ ≠ 0 := by linarith
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : 1 + closedR w k θ = (n + 1) / (n + 1 - restingR w k θ) := by
    rw [closedR]
    field_simp
    ring
  rw [AnnulusLoop.squash, h3, closedR]
  field_simp

/-- The moved loop is homotopic to the first one, as the order of the radii is the same. -/
theorem confHomotopic_closed :
    ConfHomotopic (strandPerm w) (restingR w) (restingZ w) (closedR w) (restingZ w) := by
  have hc : IsConfLoop (strandPerm w) (restingR w) (restingZ w) :=
    isConfLoop_pathLoop (isBraidPath_restingPath w) fun s => strand_injective w _
  have hm := restingR_mem w
  refine .of_pattern hc (fun k => (hc.contDiff_r k).div (contDiff_const.sub (hc.contDiff_r k))
    fun θ => by linarith [hm k θ]) hc.contDiff_z
    (fun k θ => div_pos (by linarith [hm k θ]) (by linarith [hm k θ]))
    (fun k θ => by rw [closedR, closedR, hc.shift_r]) hc.shift_z fun θ a b hab => ?_
  rcases hc.ne_or_ne θ hab with h | h
  · refine Or.inl ?_
    have ha := hm a θ
    have hb := hm b θ
    have e : closedR w a θ - closedR w b θ = (n + 1) / ((n + 1 - restingR w a θ) *
        (n + 1 - restingR w b θ)) * (restingR w a θ - restingR w b θ) := by
      have h1 : (n : ℝ) + 1 - restingR w a θ ≠ 0 := by linarith
      have h2 : (n : ℝ) + 1 - restingR w b θ ≠ 0 := by linarith
      rw [closedR, closedR]
      field_simp
      ring
    have hp : 0 < ((n : ℝ) + 1) / ((n + 1 - restingR w a θ) * (n + 1 - restingR w b θ)) :=
      div_pos (by positivity) (mul_pos (by linarith) (by linarith))
    rw [e]
    have := mul_self_pos.2 (sub_ne_zero.2 h)
    nlinarith
  · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))

/-- The moved loop is a loop of configurations. -/
theorem isConfLoop_closed : IsConfLoop (strandPerm w) (closedR w) (restingZ w) :=
  (confHomotopic_closed w).isConfLoop_right

/-- The closed braid along the drawn strands, a framed link over the annulus. -/
def restingLink : ClosedLink region :=
  ⟨_, AnnulusLoop.isSurfaceTangle_curves AnnulusLoop.mem_interior_region_of (isConfLoop_closed w)
    (existsUnique_sameCycle_cycleMin (strandPerm w))⟩

/-- In the skein it is the closure of the braid of the word. -/
theorem mk_restingLink {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    ClosedSkein.mk x v z (restingLink w) =
      Annulus.braidClosure x v z (BraidGroup.mk n (FreeGroup.mk w)) := by
  refine Annulus.mk_eq_braidClosure x v z ?_
  rw [AnnulusLoop.braidClass_mk]
  exact AnnulusLoop.loopClass_eq_of_readsOn AnnulusLoop.mem_interior_region_of (isConfLoop_closed w)
    (confHomotopic_closed w).symm (readsOn_resting w)

/-! ### The link is a closure of the drawn braid -/

/-- The framed points of a loop are those over one turn. -/
theorem loopPoints_eq {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (h : IsConfLoop π r z) :
    AnnulusLoop.loopPoints r z = ⋃ a, framedPointsOn
      (fun θ => cyl (AnnulusLoop.squashPos r z a θ) θ) (fun _ => vertical)
        (Icc 0 (2 * Real.pi)) := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) (iUnion_mono fun k => ?_)
  · rintro q ⟨θ, -, a, e, b, ha, he, rfl⟩
    obtain ⟨m, θ₀, h0, rfl⟩ := exists_int_mul_add_mem_Ico θ
    have hs : ∀ t, cyl (AnnulusLoop.squashPos r z k (t + m * (2 * Real.pi)))
        (t + m * (2 * Real.pi)) = cyl (AnnulusLoop.squashPos r z ((π ^ m) k) t) t := fun t => by
      rw [cyl_add_int_mul_two_pi, apply_add_int_mul_two_pi π (AnnulusLoop.squashPos r z)
        (AnnulusLoop.squashPos_add_two_pi h)]
    have hd : deriv (fun θ => cyl (AnnulusLoop.squashPos r z k θ) θ) (θ₀ + m * (2 * Real.pi)) =
        deriv (fun θ => cyl (AnnulusLoop.squashPos r z ((π ^ m) k) θ) θ) θ₀ := by
      rw [← deriv_comp_add_const]
      simp only [hs]
    simp only [hs, hd]
    exact mem_iUnion.2 ⟨(π ^ m) k, θ₀, ⟨h0.1, h0.2.le⟩, a, e, b, ha, he, rfl⟩
  · rintro q ⟨θ, -, h⟩
    exact ⟨θ, mem_univ _, h⟩

/-- The framed points of the drawn braid. -/
theorem points_restingBraid : (restingBraid w).1.points =
    ⋃ k, framedPointsOn (restingStrand w k) (fun _ => vertical) (Icc 0 1) := by
  ext q
  simp [FramedCurves.points, restingBraid]

/-- The straight strand over the marked point number `j`. -/
def straightStrand (j : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(j : ℝ) + 1, -s, 0]

/-- Curves that agree near a parameter, up to a shift by `1`, have the same framed points there. -/
theorem framedPointsOn_shift {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : γ =ᶠ[nhds t] fun u => δ (u - 1)) :
    framedPointsOn γ (fun _ => vertical) {t} = framedPointsOn δ (fun _ => vertical) {t - 1} := by
  have hd : deriv γ t = deriv δ (t - 1) := by rw [h.deriv_eq, deriv_comp_sub_const]
  ext q
  simp only [framedPointsOn, mem_singleton_iff, exists_eq_left, hd, h.eq_of_nhds, mem_ofPred_eq]

/-- Before the first quarter a drawn strand is the straight strand over its upper end. -/
theorem framedPointsOn_restingStrand_of_lt (k : Fin n) {t : ℝ} (ht : t < 1 / 4) :
    framedPointsOn (restingStrand w k) (fun _ => vertical) {t} =
      framedPointsOn (straightStrand k) (fun _ => vertical) {t - 1} := by
  refine framedPointsOn_shift ?_
  filter_upwards [Iio_mem_nhds ht] with u hu
  rw [restingStrand, restingPath_of_le w k (le_of_lt hu)]
  ext i
  fin_cases i <;> simp [straightStrand, add_comm]

/-- After the last quarter a drawn strand is the straight strand over its lower end. -/
theorem framedPointsOn_restingStrand_of_gt (k : Fin n) {t : ℝ} (ht : 3 / 4 < t) :
    framedPointsOn (restingStrand w k) (fun _ => vertical) {t} =
      framedPointsOn (straightStrand (strandPerm w k)) (fun _ => vertical) {t - 1} := by
  refine framedPointsOn_shift ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  rw [restingStrand, restingPath_of_ge w k (le_of_lt hu)]
  ext i
  fin_cases i <;> simp [straightStrand, add_comm]

/-- A framed point is one over a single parameter. -/
theorem mem_framedPointsOn_iff {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ framedPointsOn γ f S ↔ ∃ t ∈ S, q ∈ framedPointsOn γ f {t} := by
  simp [framedPointsOn]

/-- The second coordinate of a framed point of a drawn strand. -/
theorem apply_one_of_mem_restingStrand {k : Fin n} {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ framedPointsOn (restingStrand w k) (fun _ => vertical) {t}) : q.1 1 = 1 - t := by
  obtain ⟨_, rfl, a, e, b, -, -, rfl⟩ := hq
  simp [restingStrand]

/-- The second coordinate of a framed point of a straight strand. -/
theorem apply_one_of_mem_straightStrand {j : Fin n} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ framedPointsOn (straightStrand j) (fun _ => vertical) {s}) : q.1 1 = -s := by
  obtain ⟨_, rfl, a, e, b, -, -, rfl⟩ := hq
  simp [straightStrand]

/-- Over the first and the last quarter, and beyond, the drawn strands are the straight strands. -/
theorem mem_restingStrand_iff {t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    (∃ k, q ∈ framedPointsOn (restingStrand w k) (fun _ => vertical) {t}) ↔
      ∃ j : Fin n, q ∈ framedPointsOn (straightStrand j) (fun _ => vertical) {t - 1} := by
  rcases ht with ht | ht
  · simp only [framedPointsOn_restingStrand_of_lt w _ ht]
  · simp only [framedPointsOn_restingStrand_of_gt w _ ht]
    exact ((strandPerm w).surjective.exists (p := fun j =>
      q ∈ framedPointsOn (straightStrand j) (fun _ => vertical) {t - 1})).symm

/-- The drawn braid is straight near the sides of the rectangle. -/
theorem restingBraid_straight : ∀ q ∈ (restingBraid w).1.points,
    q.1 1 ∈ Icc 0 (1 / 8) ∪ Icc (1 - 1 / 8) 1 → q ∈ straightStrands n := by
  intro q hk hq
  rw [points_restingBraid, mem_iUnion] at hk
  obtain ⟨k, hk⟩ := hk
  obtain ⟨t, -, hk⟩ := mem_framedPointsOn_iff.1 hk
  rw [apply_one_of_mem_restingStrand w hk] at hq
  have ht : t < 1 / 4 ∨ 3 / 4 < t := hq.elim (fun hq => Or.inr (by linarith [hq.2]))
    fun hq => Or.inl (by linarith [hq.1])
  obtain ⟨j, hj⟩ := (mem_restingStrand_iff w ht).1 ⟨k, hk⟩
  exact mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨_, mem_univ _, hj⟩⟩

/-- The drawn braid and the straight strands below it are the drawn strands, run for twice the
time. -/
theorem points_union_straightStrands :
    (restingBraid w).1.points ∪ {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0} =
      ⋃ k, framedPointsOn (restingStrand w k) (fun _ => vertical) (Icc 0 2) := by
  rw [points_restingBraid]
  ext q
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | ⟨hs, hq⟩)
    · obtain ⟨t, ht, hk⟩ := mem_framedPointsOn_iff.1 hk
      exact ⟨k, mem_framedPointsOn_iff.2 ⟨t, ⟨ht.1, by linarith [ht.2]⟩, hk⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hs
      obtain ⟨s, -, hj⟩ := mem_framedPointsOn_iff.1 hj
      rw [apply_one_of_mem_straightStrand hj] at hq
      have hs : s = s + 1 - 1 := by ring
      rw [hs] at hj
      obtain ⟨k, hk⟩ := (mem_restingStrand_iff w (Or.inr (by linarith [hq.2]))).2 ⟨j, hj⟩
      exact ⟨k, mem_framedPointsOn_iff.2 ⟨s + 1, ⟨by linarith [hq.2], by linarith [hq.1]⟩, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht, hk⟩ := mem_framedPointsOn_iff.1 hk
    rcases le_total t 1 with h1 | h1
    · exact Or.inl ⟨k, mem_framedPointsOn_iff.2 ⟨t, ⟨ht.1, h1⟩, hk⟩⟩
    · obtain ⟨j, hj⟩ := (mem_restingStrand_iff w (Or.inr (by linarith))).1 ⟨k, hk⟩
      refine Or.inr ⟨mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨_, mem_univ _, hj⟩⟩, ?_⟩
      rw [apply_one_of_mem_straightStrand hj]
      exact ⟨by linarith [ht.2], by linarith⟩

/-- Framed points with vertical field after an increasing affine change of the parameter. -/
theorem framedPointsOn_comp_affine {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (d : ℝ) (S : Set ℝ) :
    framedPointsOn (fun t => γ (c * t + d)) (fun _ => vertical) S =
      framedPointsOn γ (fun _ => vertical) ((fun t => c * t + d) '' S) := by
  have hd : ∀ t, deriv (fun t => γ (c * t + d)) t = c • deriv γ (c * t + d) := fun t => by
    rw [deriv_comp_mul_left c (fun s => γ (s + d)), deriv_comp_add_const]
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, a * c, e, b * c, mul_pos ha hc, he, by rw [hd, smul_smul, smul_smul]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a / c, e, b / c, div_pos ha hc, he, by
      rw [hd, smul_smul, smul_smul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne']⟩

/-- Smooth curves that agree on a closed interval have the same framed points over it. -/
theorem framedPointsOn_congr {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) {a b : ℝ} (hab : a < b) (h : EqOn γ δ (Icc a b)) :
    framedPointsOn γ (fun _ => vertical) (Icc a b) =
      framedPointsOn δ (fun _ => vertical) (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, deriv γ t = deriv δ t := fun t ht => by
    have hu := uniqueDiffOn_Icc hab t ht
    rw [← (hγ t).derivWithin hu, ← (hδ t).derivWithin hu, derivWithin_congr h (h ht)]
  ext q
  constructor <;> rintro ⟨t, ht, c, e, d, hc, he, rfl⟩ <;>
    exact ⟨t, ht, c, e, d, hc, he, by rw [h ht, hd t ht]⟩

/-- Wrapped once around the annulus, a drawn strand is the strand of the closed braid over one
turn. -/
theorem framedPointsOn_wrap_restingStrand (k : Fin n) :
    framedPointsOn (fun t => wrap n (restingStrand w k t)) (fun _ => vertical) (Icc 0 2) =
      framedPointsOn (fun θ => cyl (AnnulusLoop.squashPos (closedR w) (restingZ w) k θ) θ)
        (fun _ => vertical) (Icc 0 (2 * Real.pi)) := by
  have hi := image_affine_Icc' Real.pi_pos 0 0 2
  rw [mul_zero, zero_add, add_zero, mul_comm Real.pi 2] at hi
  have hc : Differentiable ℝ fun θ =>
      cyl (AnnulusLoop.squashPos (closedR w) (restingZ w) k θ) θ :=
    (contDiff_cyl (AnnulusLoop.contDiff_squashPos (isConfLoop_closed w) k)
      contDiff_id).differentiable (by simp)
  rw [← hi, ← framedPointsOn_comp_affine Real.pi_pos]
  refine framedPointsOn_congr (((contDiff_wrap n).comp (contDiff_restingStrand w k)).differentiable
    (by simp)) (hc.comp (by fun_prop)) two_pos fun t ht => ?_
  have hθ : Real.pi * t + 0 ∈ Icc 0 (2 * Real.pi) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have e : 2 * ((Real.pi * t + 0) / (2 * Real.pi)) = t := by
    field_simp
    ring
  have hr : restingR w k (Real.pi * t + 0) = n - (restingPath w k t).re := by
    rw [restingR, pathLoopR_of_mem_Icc (isBraidPath_restingPath w) k hθ, e]
  have hz : restingZ w k (Real.pi * t + 0) = -(restingPath w k t).im := by
    rw [restingZ, pathLoopZ_of_mem_Icc (isBraidPath_restingPath w) k hθ, e]
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e1 : 1 + ((n : ℝ) - (restingPath w k t).re) / (n + 1) =
      2 - (1 + (restingPath w k t).re) / (n + 1) := by
    field_simp
    ring
  show wrap n (restingStrand w k t) = cyl (AnnulusLoop.squash (closedR w k (Real.pi * t + 0)),
    restingZ w k (Real.pi * t + 0)) (Real.pi * t + 0)
  rw [squash_closedR, hr, hz, e1]
  ext i
  fin_cases i <;> simp [cyl, wrap, restingStrand]

/-- The closed braid along the drawn strands is a closure of the drawn braid. -/
theorem isClosure_restingBraid : IsClosure (restingBraid w) (restingLink w) := by
  refine ⟨restingBraid w, rfl, ⟨1 / 8, by norm_num, restingBraid_straight w⟩, ?_⟩
  rw [points_union_straightStrands, image_iUnion]
  refine (AnnulusLoop.points_curves (isConfLoop_closed w)
    (existsUnique_sameCycle_cycleMin (strandPerm w))).trans ?_
  rw [loopPoints_eq (isConfLoop_closed w)]
  refine iUnion_congr fun k => ?_
  rw [image_pushPoints_wrap n ((contDiff_restingStrand w k).differentiable (by simp)),
    framedPointsOn_wrap_restingStrand]

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- **Closures of braids are closures of tangles.** -/
theorem braidClosure_mem (β : BraidGroup n) :
    Annulus.braidClosure x v z β ∈ tangleClosureSpan x v z n := by
  obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
  exact Submodule.subset_span ⟨_, _, isClosure_restingBraid w, (mk_restingLink w x v z).symm⟩

/-- The span of the closures of braids lies in the span of the closures of tangles. -/
theorem closureSpan_le (n : ℕ) : Annulus.closureSpan x v z n ≤ tangleClosureSpan x v z n :=
  Submodule.span_le.2 (range_subset_iff.2 (braidClosure_mem x v z))

end ComparisonTheorems.AnnulusClosure
