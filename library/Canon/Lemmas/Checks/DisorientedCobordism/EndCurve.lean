/-
The ends of a disoriented surface as a curve in the boundary of the surface cut open.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.EndLift
import Canon.Lemmas.Checks.OneManifoldComponents

/-!
# The ends as a curve

The intervals and the circles of the ends of a smooth disoriented surface are the components of a
curve, which is embedded in the surface cut open as the part of the boundary off the seams.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_endCurve`: the curve.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

/-- An interval of an end is determined by the side of the mark at which it starts. -/
theorem EndInterval.start_injective : Injective (start (S := S) (T := T)) := by
  rintro (⟨x, b⟩ | ⟨x, b⟩) (⟨y, b'⟩ | ⟨y, b'⟩) h <;> simp_all [start]

/-- An interval of an end is determined by the side of the mark at which it finishes. -/
theorem EndInterval.finish_injective : Injective (finish (S := S) (T := T)) := by
  rintro (x | x) (y | y) h
  · have h1 := congrArg Prod.snd h
    rw [S.interval.injective (Prod.ext (inr_injective (inl_injective (congrArg Prod.fst h))) h1)]
  · simp [finish] at h
  · simp [finish] at h
  · have h1 := congrArg Prod.snd h
    rw [T.interval.injective (Prod.ext (inr_injective (inr_injective (congrArg Prod.fst h))) h1)]

/-- No interval of an end starts where one finishes. -/
theorem EndInterval.start_ne_finish (i i' : EndInterval S T) : i.start.1 ≠ i'.finish.1 := by
  rcases i with x | x <;> rcases i' with y | y <;> simp [start, finish]

namespace SmoothCobordism

variable {M : SmoothCobordism S T}

/-- A point over a seam is determined by its image and its side. -/
theorem eq_of_isSide {x y : M.piece.Surface}
    (h : Cover.proj (M.piece.val x) = Cover.proj (M.piece.val y)) {b : Bool}
    (hx : M.IsSide (M.piece.val x) b) (hy : M.IsSide (M.piece.val y) b) : x = y := by
  rcases Cover.eq_or_eq_deck_of_proj_eq h with h1 | h1
  · exact NeatPiece.injective_val h1
  · rw [h1] at hx
    exact (Bool.not_ne_self b (hy.deck.unique hx)).elim

theorem mem_boundaryFace_iff_proj (x : M.piece.Surface) :
    x ∈ M.piece.boundaryFace ↔ (𝓡∂ 2).IsBoundaryPoint (Cover.proj (M.piece.val x)) :=
  (Cover.isLocalDiffeomorph_proj (n := ∞) _).isBoundaryPoint_iff (by simp)

/-- A linear map of a line which is not zero is injective. -/
theorem injective_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] V} (h : L ≠ 0) : Injective L := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 1), v = v 0 • EuclideanSpace.single 0 1 := fun v => by
    ext k
    fin_cases k
    simp
  refine (injective_iff_map_eq_zero L).2 fun v hv => by_contra fun hv' => h ?_
  have h2 : v 0 ≠ 0 := fun h => hv' (by rw [h1 v, h, zero_smul])
  have h3 : L (EuclideanSpace.single 0 1) = 0 := by
    rw [h1 v, map_smul] at hv
    exact (smul_eq_zero.1 hv).resolve_left h2
  ext1 w
  rw [h1 w, map_smul, h3, smul_zero]
  rfl

/-- The end points of the intervals of the ends are on the seams. -/
theorem interval_mem_seam (i : EndInterval S T) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    M.interval i t ∈ M.seam := by
  rcases ht with rfl | rfl
  · rw [M.interval_zero]
    exact M.mark_mem_seam _
  · rw [M.interval_one]
    exact M.mark_mem_seam _

/-- The lifts of the intervals of the ends are disjoint and injective. -/
theorem eq_of_intervalLift_eq {i i' : EndInterval S T} {l l' : Icc (0 : ℝ) 1 → M.piece.Surface}
    (hl : Continuous l) (hl' : Continuous l')
    (h : ∀ t, Cover.proj (M.piece.val (l t)) = M.interval i t)
    (h' : ∀ t, Cover.proj (M.piece.val (l' t)) = M.interval i' t) {t t' : Icc (0 : ℝ) 1}
    (ht : l t = l' t') : i = i' ∧ t = t' := by
  have h1 : M.interval i t = M.interval i' t' := by rw [← h, ← h', ht]
  have hm : ∀ (i : EndInterval S T) (t : Icc (0 : ℝ) 1), t = 0 ∨ t = 1 ∨ (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    fun _ t => (eq_endpoints_or_mem_Ioo_of_mem_Icc t.2).imp Subtype.ext (Or.imp_left Subtype.ext)
  have hs : ∀ {i : EndInterval S T} {t : Icc (0 : ℝ) 1}, M.interval i t ∈ M.seam → t = 0 ∨ t = 1 :=
    fun {i t} hs => (hm i t).imp_right (Or.resolve_right · fun h => M.interval_notMem_seam i h hs)
  by_cases h2 : M.interval i t ∈ M.seam
  · rcases hs h2 with rfl | rfl <;> rcases hs (h1 ▸ h2) with rfl | rfl
    · refine ⟨EndInterval.start_injective (Prod.ext (M.injective_mark ?_) ?_), rfl⟩
      · rwa [← M.interval_zero, ← M.interval_zero]
      · exact (isSide_start hl h).unique (ht ▸ isSide_start hl' h')
    · refine (EndInterval.start_ne_finish i i' (M.injective_mark ?_)).elim
      rwa [← M.interval_zero, ← M.interval_one]
    · refine (EndInterval.start_ne_finish i' i (M.injective_mark ?_)).elim
      rw [← M.interval_zero, ← M.interval_one]
      exact h1.symm
    · refine ⟨EndInterval.finish_injective (Prod.ext (M.injective_mark ?_) ?_), rfl⟩
      · rwa [← M.interval_one, ← M.interval_one]
      · exact (isSide_finish hl h).unique (ht ▸ isSide_finish hl' h')
  · have h3 : ∀ {i : EndInterval S T} {t : Icc (0 : ℝ) 1}, M.interval i t ∉ M.seam →
        (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun {i t} ht => (hm i t).elim
      (fun h => (ht (interval_mem_seam i (.inl (congrArg Subtype.val h)))).elim) (Or.resolve_left ·
        fun h => ht (interval_mem_seam i (.inr (congrArg Subtype.val h))))
    let s : Ioo (0 : ℝ) 1 := ⟨t, h3 h2⟩
    let s' : Ioo (0 : ℝ) 1 := ⟨t', h3 (h1 ▸ h2)⟩
    obtain ⟨h4, h5⟩ := Prod.mk.inj (inr_injective (inr_injective
      (M.bijOn_boundary.injOn (mem_univ (inr (inr (i, s)))) (mem_univ (inr (inr (i', s')))) h1)))
    have h6 : (t : ℝ) = t' := congrArg (fun s : Ioo (0 : ℝ) 1 => (s : ℝ)) h5
    exact ⟨h4, Subtype.ext h6⟩

/-- The circles of the ends are disjoint and embedded. -/
theorem eq_of_circle_eq {c c' : S.Circle ⊕ T.Circle} {z z' : Circle}
    (h : M.circle c z = M.circle c' z') : c = c' ∧ z = z' :=
  Prod.mk.inj (inl_injective (inr_injective (M.bijOn_boundary.injOn (mem_univ (inr (inl (c, z))))
    (mem_univ (inr (inl (c', z')))) h)))

/-- The intervals of the ends are disjoint from the circles. -/
theorem interval_ne_circle (i : EndInterval S T) (t : Icc (0 : ℝ) 1) (c : S.Circle ⊕ T.Circle)
    (z : Circle) : M.interval i t ≠ M.circle c z := fun h => by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.2 with ht | ht | ht
  · exact M.circle_notMem_seam c z (h ▸ interval_mem_seam i (.inl ht))
  · exact M.circle_notMem_seam c z (h ▸ interval_mem_seam i (.inr ht))
  · let s : Ioo (0 : ℝ) 1 := ⟨t, ht⟩
    exact inr_ne_inl (inr_injective (M.bijOn_boundary.injOn (mem_univ (inr (inr (i, s))))
      (mem_univ (inr (inl (c, z)))) h))

open OneManifold in
/-- **The ends as a curve**, embedded in the surface cut open as the part of its boundary that lies
in the boundary of `M`. -/
theorem exists_endCurve : ∃ (P : CompactOrientedCurve)
    (e : EndInterval S T → Icc (0 : ℝ) 1 → P.carrier)
    (f : S.Circle ⊕ T.Circle → OverHalfSpace 1 Circle → P.carrier)
    (j : P.carrier → M.piece.Surface),
    (∀ i, IsPart CompactOrientedCurve.interval P (e i)) ∧
    (∀ c, IsPart CompactOrientedCurve.circle P (f c)) ∧
    Injective (Sum.elim (fun p : _ × _ => e p.1 p.2) fun p : _ × _ => f p.1 p.2) ∧
    ContMDiff (𝓡∂ 1) (𝓠 2) ∞ j ∧ Injective j ∧ (∀ z, Injective (mfderiv (𝓡∂ 1) (𝓠 2) j z)) ∧
    range j = M.piece.boundaryFace ∧ (∀ z, (𝓡∂ 1).IsBoundaryPoint z → j z ∈ M.piece.edgeFace) ∧
    (∀ i t, Cover.proj (M.piece.val (j (e i t))) = M.interval i t) ∧
    ∀ c t, Cover.proj (M.piece.val (j (f c (circlePoint t)))) =
      M.circle c (Circle.exp (2 * Real.pi * t)) := by
  let eα := Finite.equivFin (EndInterval S T)
  let eβ := Finite.equivFin (S.Circle ⊕ T.Circle)
  obtain ⟨P, a, b, h⟩ := exists_areComponents_of_numbers (Nat.card (EndInterval S T))
    (Nat.card (S.Circle ⊕ T.Circle))
  choose l hl hlp using exists_intervalLift (M := M)
  choose q hq hq1 hqp using exists_circleLift (M := M)
  obtain ⟨j, hja, hjb⟩ := h.exists_map (fun i => l (eα.symm i)) (fun k => q (eβ.symm k))
    fun k => hq1 _
  let A : EndInterval S T → Icc (0 : ℝ) 1 → P.carrier := fun i => a (eα i)
  have hje : ∀ i t, j (A i t) = l i t := fun i t =>
    (hja _ _).trans (by rw [Equiv.symm_apply_apply])
  have hjf : ∀ c t, j (b (eβ c) (circlePoint t)) = q c t := fun c t => by
    rw [hjb, Equiv.symm_apply_apply]
  have hj : ContMDiff (𝓡∂ 1) (𝓠 2) ∞ j :=
    h.contMDiff (fun i => (hl _).congr (hja i)) fun k => (hq _).congr (hjb k)
  have hz : ∀ z : P.carrier, (∃ i, ∃ t : Icc (0 : ℝ) 1, A i t = z) ∨
      ∃ c t, b (eβ c) (circlePoint t) = z := fun z => by
    rcases h.exists_eq z with ⟨i, t, ht⟩ | ⟨k, t, -, ht⟩
    · exact .inl ⟨eα.symm i, t, (congrFun (congrArg a (eα.apply_symm_apply i)) t).trans ht⟩
    · exact .inr ⟨eβ.symm k, t, by rw [Equiv.apply_symm_apply, ht]⟩
  have hPi : ∀ i (t : Icc (0 : ℝ) 1), Cover.proj (M.piece.val (j (A i t))) = M.interval i t :=
    fun i t => (congrArg (fun x => Cover.proj (M.piece.val x)) (hje i t)).trans (hlp i t)
  have hPc : ∀ c t, Cover.proj (M.piece.val (j (b (eβ c) (circlePoint t)))) =
      M.circle c (Circle.exp (2 * Real.pi * t)) :=
    fun c t => (congrArg (fun x => Cover.proj (M.piece.val x)) (hjf c t)).trans (hqp c t)
  refine ⟨P, A, fun c => b (eβ c), j, fun i => h.arc_isPart _,
    fun c => h.circle_isPart _, ?_, hj, ?_, ?_, ?_, ?_, hPi, hPc⟩
  · refine Injective.sumElim ?_ ?_ fun p p' => h.arc_ne_circle _ _ _ _
    · rintro ⟨i, t⟩ ⟨i', t'⟩ h1
      exact Prod.ext (eα.injective (h.arc_injective h1).1) (h.arc_injective h1).2
    · rintro ⟨c, t⟩ ⟨c', t'⟩ h1
      exact Prod.ext (eβ.injective (h.circle_injective h1).1) (h.circle_injective h1).2
  · intro z z' hzz'
    rcases hz z with ⟨i, t, rfl⟩ | ⟨c, t, rfl⟩ <;> rcases hz z' with ⟨i', t', rfl⟩ | ⟨c', t', rfl⟩
    · obtain ⟨rfl, rfl⟩ := eq_of_intervalLift_eq (hl i).continuous (hl i').continuous (hlp i)
        (hlp i') ((hje i t).symm.trans (hzz'.trans (hje i' t')))
      rfl
    · exact (interval_ne_circle i t c' _ ((hPi i t).symm.trans ((congrArg
        (fun x => Cover.proj (M.piece.val x)) hzz').trans (hPc c' t')))).elim
    · exact (interval_ne_circle i' t' c _ ((hPi i' t').symm.trans ((congrArg
        (fun x => Cover.proj (M.piece.val x)) hzz'.symm).trans (hPc c t)))).elim
    · obtain ⟨rfl, h1⟩ := eq_of_circle_eq ((hPc c t).symm.trans ((congrArg
        (fun x => Cover.proj (M.piece.val x)) hzz').trans (hPc c' t')))
      exact congrArg (b (eβ c)) (congrArg (OverHalfSpace.diffeomorph 1 Circle ∞) h1)
  · intro z
    have hj' : MDifferentiable (𝓡∂ 1) (𝓠 2) j := hj.mdifferentiable (by simp)
    refine injective_of_ne_zero (V := EuclideanSpace ℝ (Fin 2)) (L := mfderiv (𝓡∂ 1) (𝓠 2) j z) ?_
    rcases hz z with ⟨i, t, rfl⟩ | ⟨c, t, rfl⟩
    · have h1 := mfderiv_comp_eq_zero_iff (p := A i)
        ((h.arc_isPart (eα i)).isLocalDiffeomorph t) (hj' _)
      rw [show j ∘ A i = l i from funext (hje i)] at h1
      exact fun h2 => mfderiv_intervalLift_ne_zero (hl _) (hlp _) t (h1.2 h2)
    · have h1 := mfderiv_comp_eq_zero_iff (p := b (eβ c) ∘ circlePoint)
        (h.isLocalDiffeomorph_circle (eβ c) t) (hj' _)
      rw [show j ∘ b (eβ c) ∘ circlePoint = q c from funext (hjf c)] at h1
      exact fun h2 => mfderiv_circleLift_ne_zero (hq _) (hqp _) t (h1.2 h2)
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      refine (mem_boundaryFace_iff_proj _).2 ?_
      rcases hz z with ⟨i, t, rfl⟩ | ⟨c, t, rfl⟩
      · exact (congrArg (𝓡∂ 2).IsBoundaryPoint (hPi i t)).mpr (M.isBoundaryPoint_interval i t.2)
      · exact (congrArg (𝓡∂ 2).IsBoundaryPoint (hPc c t)).mpr (M.isBoundaryPoint_circle c _)
    · obtain ⟨m | ⟨c, w⟩ | ⟨i, t⟩, -, h1⟩ := M.bijOn_boundary.surjOn
        ((mem_boundaryFace_iff_proj x).1 hx)
      · have h2 : Cover.proj (M.piece.val x) ∈ M.seam := h1 ▸ M.mark_mem_seam m
        obtain ⟨σ, hσ⟩ := exists_eventually_isSide h2
        have h3 := hσ.self_of_nhds h2
        obtain ⟨i, h4 | h4⟩ := exists_start_or_finish m σ
        · refine ⟨A i 0, eq_of_isSide ?_ ?_ h3⟩
          · rw [hPi, ← h1]
            exact (M.interval_zero i).trans (congrArg (fun p => M.mark p.1) h4)
          · rw [hje]
            have h5 := isSide_start (hl i).continuous (hlp i)
            rwa [h4] at h5
        · refine ⟨A i 1, eq_of_isSide ?_ ?_ h3⟩
          · rw [hPi, ← h1]
            exact (M.interval_one i).trans (congrArg (fun p => M.mark p.1) h4)
          · rw [hje]
            have h5 := isSide_finish (hl i).continuous (hlp i)
            rwa [h4] at h5
      · obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
        have h2 := hPc c (θ / (2 * Real.pi))
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h2
        exact ⟨_, eq_of_proj_eq (h2.trans h1) (h2 ▸ M.circle_notMem_seam c _)⟩
      · have h2 := hPi i ⟨t, Ioo_subset_Icc_self t.2⟩
        exact ⟨_, eq_of_proj_eq (h2.trans h1) (h2 ▸ M.interval_notMem_seam i t.2)⟩
  · intro z hb
    rcases hz z with ⟨i, t, rfl⟩ | ⟨c, t, rfl⟩
    · exact mem_edge_piece_iff.2 ((congrArg (· ∈ M.seam) (hPi i t)).mpr
        (interval_mem_seam i ((h.isBoundaryPoint_arc_iff _ t).1 hb)))
    · exact (h.not_isBoundaryPoint_circle _ _ hb).elim

end SmoothCobordism

end ClarkMorrisonWalker
