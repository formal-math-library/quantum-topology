/-
Disc charts of a Heegaard splitting and side charts.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Casson.Heegaard
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Disc charts and side charts

A disc chart of a pair is a chart that keeps the sides and is smooth and positive below; a side
chart keeps the sides and is positive in the topological sense. A disc chart is a side chart.
Conversely a side chart becomes smooth below after a homeomorphism of the lower half space that
tends to the identity at the plane: straighten handles on an exhaustion by compact sets, each step
keeping what is done and moving less than the one before.

## Main results

* `Bridge.isSideChart_of_isDiscChart`
* `Bridge.exists_isDiscChart_eqOn_of_isSideChart`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff
open Canon (IsTopologicallyOrientationPreservingAt standardOrientation)
open Canon.Smoothing (regularSet)

namespace Bridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}

/-- A disc chart is a side chart. -/
theorem isSideChart_of_isDiscChart {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : Casson.IsCassonOrientation.IsDiscChart o H₁ H₂ ψ) :
    Canon.CassonHeegaard.IsSideChart o.toOther H₁ H₂ ψ := by
  obtain ⟨hψ, h₁, h₂, hlow⟩ := h
  set v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (-1)
  obtain ⟨hs, hp⟩ := hlow v₀ (by simp [v₀])
  refine ⟨hψ, Canon.isTopologicallyOrientationPreserving_of_at hψ.continuous hψ.injective (x := v₀)
    (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      hψ.continuous.continuousOn hψ.injective.injOn (hs.mdifferentiableAt (by simp)) ?_),
    Set.ext h₁, Set.ext h₂⟩
  have := (Manifold.Orientation.preservesAt_iff_other _ o ψ v₀).1 hp
  rw [← Manifold.Orientation.toOther_euclidean]
  exact this

/-- The open lower half space. -/
def lowerHalfSpace : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 2 < 0}

/-- The `n`th compact piece of the lower half space. -/
def lowerPiece (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) := {v | ‖v‖ ≤ n ∧ v 2 ≤ -(1 / (n + 1 : ℝ))}

/-- The part of the `n`th piece with room in it. -/
def lowerCore (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | ‖v‖ ≤ (n : ℝ) - 1 ∧ v 2 ≤ -(2 / (n + 1 : ℝ))}

/-- The lower half space is open. -/
theorem isOpen_lowerHalfSpace : IsOpen lowerHalfSpace :=
  isOpen_lt (PiLp.continuous_apply 2 _ (2 : Fin 3)) continuous_const

/-- A piece is compact. -/
theorem isCompact_lowerPiece (n : ℕ) : IsCompact (lowerPiece n) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) n).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 _ (2 : Fin 3)) continuous_const)) fun _ hv =>
    mem_closedBall_zero_iff.2 hv.1

/-- A piece lies in the lower half space. -/
theorem lowerPiece_subset (n : ℕ) : lowerPiece n ⊆ lowerHalfSpace := fun v hv =>
  hv.2.trans_lt (neg_neg_iff_pos.2 (by positivity))

/-- Around the core of a piece there is room in the piece. -/
theorem closedBall_subset_lowerPiece {n : ℕ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ lowerCore n) :
    closedBall v (1 / (n + 1 : ℝ)) ⊆ lowerPiece n := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 : 1 / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have h2 : |(w - v) 2| ≤ ‖w - v‖ := by simpa using PiLp.norm_apply_le (w - v) 2
  have h3 : (2 : ℝ) / (n + 1) = 2 * (1 / (n + 1)) := by ring
  refine ⟨?_, ?_⟩
  · linarith [norm_le_norm_add_norm_sub' w v, hv.1]
  · have := hv.2
    rw [PiLp.sub_apply] at h2
    linarith [le_abs_self (w 2 - v 2)]

/-- The cores of the pieces grow. -/
theorem monotone_lowerCore : Monotone lowerCore := fun m n hmn v hv => by
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine ⟨hv.1.trans (by linarith), hv.2.trans (neg_le_neg ?_)⟩
  gcongr

/-- Each point below has a neighbourhood in one of the cores. -/
theorem exists_lowerCore_mem_nhds {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ lowerHalfSpace) :
    ∃ n, lowerCore n ∈ 𝓝 v := by
  have hv2 : 0 < -v 2 := neg_pos.2 hv
  obtain ⟨n, hn⟩ := exists_nat_gt (max (‖v‖ + 1) (2 / -v 2))
  rw [max_lt_iff] at hn
  refine ⟨n, Filter.mem_of_superset (((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ (2 : Fin 3)) continuous_const)).mem_nhds ⟨?_, ?_⟩)
    (fun w (hw : w ∈ {w : (EuclideanSpace ℝ (Fin 3)) | ‖w‖ < (n : ℝ) - 1} ∩
        {w : (EuclideanSpace ℝ (Fin 3)) | w 2 < -(2 / (n + 1 : ℝ))}) =>
      ⟨hw.1.le, hw.2.le⟩)⟩
  · show ‖v‖ < (n : ℝ) - 1
    linarith [hn.1]
  · show v 2 < -(2 / (n + 1 : ℝ))
    rw [lt_neg, div_lt_iff₀ (by positivity)]
    have := hn.2
    rw [div_lt_iff₀ hv2] at this
    nlinarith

/-- A homeomorphism fixed outside a compact set is uniformly continuous. -/
theorem uniformContinuous_of_eqOn_compl
    {T : (EuclideanSpace ℝ (Fin 3)) ≃ₜ (EuclideanSpace ℝ (Fin 3))}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D)
    (hT : EqOn T id Dᶜ) : UniformContinuous T := by
  have h : UniformContinuous fun v => T v - v := by
    refine HasCompactSupport.uniformContinuous_of_continuous ?_ (T.continuous.sub continuous_id)
    exact HasCompactSupport.intro hD fun v hv => by simp [hT hv]
  simpa using h.add uniformContinuous_id

variable {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- One step of the straightening below: the next piece becomes regular, the core of the present
one stays, and nothing moves much. -/
theorem exists_lowerStep (hφ : IsOpenEmbedding φ) {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin 3)) ≃ₜ (EuclideanSpace ℝ (Fin 3))}
    (hT : ∃ D, IsCompact D ∧ D ⊆ lowerHalfSpace ∧ EqOn T id Dᶜ)
    (hreg : lowerPiece n ⊆ regularSet (φ ∘ T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : (EuclideanSpace ℝ (Fin 3)) ≃ₜ (EuclideanSpace ℝ (Fin 3)),
        (∃ D, IsCompact D ∧ D ⊆ lowerHalfSpace ∧ EqOn T' id Dᶜ) ∧
      lowerPiece (n + 1) ⊆ regularSet (φ ∘ T') ∧ EqOn T' T (lowerCore n) ∧
      ∀ v, dist (T' v) (T v) ≤ ε := by
  obtain ⟨D, hD, hDL, hDT⟩ := hT
  obtain ⟨η, hη, hηT⟩ := Metric.uniformContinuous_iff.1 
    (uniformContinuous_of_eqOn_compl hD hDT) ε hε
  set e := T.toOpenPartialHomeomorph.trans
    ((hφ.toOpenPartialHomeomorph φ).restrOpen lowerHalfSpace isOpen_lowerHalfSpace)
  have hsrc : e.source = T ⁻¹' lowerHalfSpace := by
    ext v; simp [e]
  have hpre : T ⁻¹' lowerHalfSpace = lowerHalfSpace := by
    ext v
    by_cases hv : v ∈ D
    · refine iff_of_true (not_not.1 fun h => ?_) (hDL hv)
      have h' : T (T v) = T v := hDT fun h'' => h (hDL h'')
      exact h (show T v ∈ lowerHalfSpace by rw [T.injective h']; exact hDL hv)
    · simp [show T v = v from hDT hv]
  obtain ⟨τ, ⟨D', hD', hD'e, hD'τ⟩, hdist, hfix, hC⟩ :=
    Canon.Smoothing.exists_regular_near_rel Canon.Smoothing.handleStraightens e
      (isCompact_lowerPiece (n + 1)) (by rw [hsrc, hpre]; exact lowerPiece_subset _)
      (half_pos hη) (F := lowerCore n) (r := 1 / (n + 1 : ℝ)) (by positivity)
      fun v hv => (closedBall_subset_lowerPiece hv).trans hreg
  refine ⟨τ.trans T, ⟨D ∪ D', hD.union hD', union_subset hDL ?_, fun v hv => ?_⟩, hC,
    fun v hv => congrArg T (hfix v hv).1, fun v => (hηT ?_).le⟩
  · rw [← hpre, ← hsrc]; exact hD'e
  · simp only [mem_compl_iff, mem_union, not_or] at hv
    simp [hD'τ hv.2, hDT hv.1]
  · exact (hdist v).trans_lt (half_lt_self hη)

/-- A homeomorphism of the lower half space that tends to the identity at the plane makes an open
embedding of space regular below. -/
theorem exists_lowerStraightening (hφ : IsOpenEmbedding φ) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding T ∧
        (∀ v, 0 ≤ v 2 → T v = v) ∧
      (∀ v, v 2 < 0 → T v 2 < 0) ∧ lowerHalfSpace ⊆ regularSet (φ ∘ T) := by
  classical
  let P : ℕ → ((EuclideanSpace ℝ (Fin 3)) ≃ₜ (EuclideanSpace ℝ (Fin 3))) → Prop := fun n T =>
    (∃ D, IsCompact D ∧ D ⊆ lowerHalfSpace ∧ EqOn T id Dᶜ) ∧ lowerPiece n ⊆ regularSet (φ ∘ T)
  have h0 : P 0 (Homeomorph.refl (EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨⟨∅, isCompact_empty, empty_subset _, fun v _ => rfl⟩, fun v hv => ?_⟩
    have h1 : v = 0 := by simpa using hv.1
    have h2 := hv.2
    simp [h1] at h2
    linarith
  have hstep : ∀ n (T : {T // P n T}), ∃ T' : {T // P (n + 1) T},
      EqOn T'.1 T.1 (lowerCore n) ∧ ∀ v, dist (T'.1 v) (T.1 v) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    fun n T => by
      obtain ⟨T', h1, h2, h3, h4⟩ := exists_lowerStep hφ T.2.1 T.2.2
        (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1))
      exact ⟨⟨T', h1, h2⟩, h3, h4⟩
  choose next hnext hdist using hstep
  let S : (n : ℕ) → {T // P n T} := fun n => Nat.rec ⟨_, h0⟩ next n
  have hS : ∀ n, S (n + 1) = next n (S n) := fun n => rfl
  have hstay : ∀ {n m}, n ≤ m → EqOn (S m).1 (S n).1 (lowerCore n) := fun {n m} h => by
    induction h with
    | refl => exact fun v _ => rfl
    | step h ih =>
      exact fun v hv => by rw [hS]; exact (hnext _ _ (monotone_lowerCore h hv)).trans (ih hv)
  have hnear : ∀ {n m}, n ≤ m → ∀ v,
      dist ((S m).1 v) ((S n).1 v) ≤ (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m := fun {n m} h v => by
    induction h with
    | refl => simp
    | step h ih =>
      rename_i k
      rw [hS]
      refine (dist_triangle _ ((S k).1 v) _).trans ?_
      refine (add_le_add (hdist k (S k) v) ih).trans_eq ?_
      rw [pow_succ]; ring
  -- the eventual value
  have hindex : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ n, v ∈ lowerHalfSpace → lowerCore n ∈ 𝓝 v := fun
      v => by
    by_cases hv : v ∈ lowerHalfSpace
    · obtain ⟨n, hn⟩ := exists_lowerCore_mem_nhds hv
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose N hN using hindex
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => if v ∈ lowerHalfSpace
      then (S (N v)).1 v else v
  have hval : ∀ {v : EuclideanSpace ℝ (Fin 3)} {n}, v ∈ lowerHalfSpace → v ∈ lowerCore n → T v =
      (S n).1 v :=
    fun {v n} hv hn => by
      simp only [T, if_pos hv]
      rw [← hstay (le_max_left (N v) n) (mem_of_mem_nhds (hN v hv)), hstay (le_max_right _ _) hn]
  have hlower : ∀ n v, v ∈ lowerHalfSpace → (S n).1 v ∈ lowerHalfSpace := fun n v hv => by
    obtain ⟨D, -, hDL, hD⟩ := (S n).2.1
    by_contra h
    have h' : (S n).1 ((S n).1 v) = (S n).1 v := hD fun h'' => h (hDL h'')
    exact h (by rw [(S n).1.injective h']; exact hv)
  have hlow : ∀ v, v ∈ lowerHalfSpace → T v ∈ lowerHalfSpace := fun v hv => by
    simp only [T, if_pos hv]; exact hlower _ v hv
  have hself : ∀ v, v ∉ lowerHalfSpace → T v = v := fun v hv => if_neg hv
  have hlocal : ∀ v ∈ lowerHalfSpace, T =ᶠ[𝓝 v] (S (N v)).1 := fun v hv => by
    filter_upwards [hN v hv, isOpen_lowerHalfSpace.mem_nhds hv] with w hw hw'
    exact hval hw' hw
  have hbound : ∀ n v, dist (T v) ((S n).1 v) ≤ (1 / 2 : ℝ) ^ n := fun n v => by
    by_cases hv : v ∈ lowerHalfSpace
    · have hm := monotone_lowerCore (le_max_left (N v) n) (mem_of_mem_nhds (hN v hv))
      rw [hval hv hm]
      refine (hnear (le_max_right _ _) v).trans (sub_le_self _ ?_)
      positivity
    · obtain ⟨D, -, hDL, hD⟩ := (S n).2.1
      rw [hself v hv, hD fun h => hv (hDL h), id_eq, dist_self]
      positivity
  have hcont : Continuous T := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v ∈ lowerHalfSpace
    · exact (S (N v)).1.continuous.continuousAt.congr (hlocal v hv).symm
    rw [ContinuousAt, hself v hv, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨D, hD, hDL, hDS⟩ := (S n).2.1
    filter_upwards [hD.isClosed.isOpen_compl.mem_nhds fun h => hv (hDL h),
      ball_mem_nhds v (half_pos hε)] with w hw hw'
    calc dist (T w) v ≤ dist (T w) ((S n).1 w) + dist ((S n).1 w) v := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hbound n w).trans_lt hn) (by rw [hDS hw]; exact hw')
      _ = ε := add_halves ε
  have hinj : Function.Injective T := fun v w e => by
    by_cases hv : v ∈ lowerHalfSpace
    · have hw : w ∈ lowerHalfSpace := by_contra fun hw => hw (hself w hw ▸ e ▸ hlow v hv)
      set n := max (N v) (N w)
      rw [hval hv (monotone_lowerCore (le_max_left _ _) (mem_of_mem_nhds (hN v hv))),
        hval hw (monotone_lowerCore (le_max_right _ _) (mem_of_mem_nhds (hN w hw)))] at e
      exact (S n).1.injective e
    · have hw : w ∉ lowerHalfSpace := fun hw => hv (hself v hv ▸ e.symm ▸ hlow w hw)
      rwa [hself v hv, hself w hw] at e
  refine ⟨T, .of_continuous_injective_isOpenMap hcont hinj fun U hU =>
    Canon.isOpen_image_of_continuousOn_injOn hU hcont.continuousOn hinj.injOn,
    fun v hv => hself v (not_lt.2 hv), hlow, fun v hv => ?_⟩
  have h1 : v ∈ lowerCore (N v) := mem_of_mem_nhds (hN v hv)
  have h2 : v ∈ lowerPiece (N v) :=
    closedBall_subset_lowerPiece h1 (mem_closedBall_self (by positivity))
  exact IsLocalDiffeomorphAt.congr_of_eventuallyEq ((S (N v)).2.2 h2)
    ((hlocal v hv).mono fun w hw => congrArg φ hw)

/-- A side chart becomes a disc chart by a change below that tends to the identity at the plane. -/
theorem exists_isDiscChart_eqOn_of_isSideChart [T2Space M]
    (h : Canon.CassonHeegaard.IsSideChart o.toOther H₁ H₂ φ) :
    ∃ ψ, Casson.IsCassonOrientation.IsDiscChart o H₁ H₂ ψ ∧ ∀ v, 0 ≤ v 2 → ψ v = φ v := by
  obtain ⟨T, hT, hfix, hlow, hreg⟩ := exists_lowerStraightening h.isOpenEmbedding
  have hT2 : ∀ v, (T v 2 ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ T v 2 ↔ 0 ≤ v 2) := fun v => by
    rcases lt_or_ge (v 2) 0 with hv | hv
    · exact ⟨iff_of_true (hlow v hv).le hv.le, iff_of_false (hlow v hv).not_ge hv.not_ge⟩
    · rw [hfix v hv]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hψ : IsOpenEmbedding (φ ∘ T) := h.isOpenEmbedding.comp hT
  set u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have htop : Canon.IsTopologicallyOrientationPreserving (standardOrientation 3) o.toOther
      (φ ∘ T) :=
    Canon.isTopologicallyOrientationPreserving_of_at hψ.continuous hψ.injective (x := u)
      ((h.orientation.at u).congr (eventually_of_mem
        ((isOpen_lt continuous_const
            (by fun_prop : Continuous fun v : (EuclideanSpace ℝ (Fin 3)) => v 2)).mem_nhds
          (show (0 : ℝ) < u 2 by simp [u])) fun w hw =>
            congrArg φ (hfix w (le_of_lt hw)).symm))
  refine ⟨φ ∘ T, ⟨hψ, fun v => ?_, fun v => ?_, fun v hv => ?_⟩,
    fun v hv => congrArg φ (hfix v hv)⟩
  · exact (Set.ext_iff.1 h.preimage_left (T v)).trans (hT2 v).1
  · exact (Set.ext_iff.1 h.preimage_right (T v)).trans (hT2 v).2
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ T) v := hreg hv
  refine ⟨hloc.contMDiffAt, (Manifold.Orientation.preservesAt_iff_other _ o (φ ∘ T) v).2 ?_⟩
  have key : Canon.PreservesOrientation (Canon.differential (𝓡 3) (𝓡 3) (φ ∘ T) v).toLinearMap
      ((standardOrientation 3).orient v) (o.toOther.orient (φ (T v))) := by
    refine (Canon.preservesOrientation_or_neg (Canon.bijective_differential hloc (by simp))
      _ _).resolve_right fun hn => ?_
    have := (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation
      (o := standardOrientation 3) (o' := -o.toOther) isOpen_univ (mem_univ v)
      hψ.continuous.continuousOn hψ.injective.injOn (hloc.mdifferentiableAt (by simp)) hn).neg
    rw [neg_neg] at this
    exact (htop.at v).not_neg_left hψ.continuous.continuousAt this
  rw [← Manifold.Orientation.toOther_euclidean] at key
  exact key

end Bridge
