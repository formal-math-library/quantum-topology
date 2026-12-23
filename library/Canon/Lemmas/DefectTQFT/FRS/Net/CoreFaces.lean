/-
The faces of a graft.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.ChartCells
import Canon.Lemmas.DefectTQFT.FRS.Net.Core
import Canon.Lemmas.DefectTQFT.FRS.Net.LineFaces

/-!
# The faces of a graft

If the faces of a net are planes, so are those after adding an inner circle that meets it
(`DefectTQFT.Net.planeFaces_union_rim`), and so are those of the graft of a core
(`DefectTQFT.Net.planeFaces_graft`).
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]

/-- A circle off the boundary line that meets a set with plane faces in finitely many points, at
least one, cuts its faces into planes. -/
theorem planeFaces_union_rim {G : Set X} (E : Disc X) (hoff : E.radius < E.centre 0)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
    (hne : (G ∩ E.rim).Nonempty) (hfin : (G ∩ E.rim).Finite) :
    ∀ x ∉ G ∪ E.rim, Nonempty (connectedComponentIn (G ∪ E.rim)ᶜ x ≃ₜ ℝ × ℝ) := by
  have hR := E.radius_pos
  obtain ⟨p, hpG, hp⟩ := hne
  obtain ⟨a, ha⟩ := exists_polar_eq E.centre (E.coord p)
  rw [mem_sphere.1 hp.2] at ha
  set α := fun t => E.coord.symm (polar E.centre E.radius t)
  have hball : ∀ t, polar E.centre E.radius t ∈ closedBall E.centre E.radius := fun t => by
    rw [mem_closedBall, dist_polar, abs_of_pos hR]
  have hα : ∀ t, α t ∈ E.rim ∧ E.coord (α t) = polar E.centre E.radius t := fun t => by
    obtain ⟨h1, h2⟩ := E.symm_mem hoff (hball t)
    exact ⟨⟨h1, show dist (E.coord (α t)) E.centre = E.radius by
      rw [h2, dist_polar, abs_of_pos hR]⟩, h2⟩
  have hαa : α a = p := by
    show E.coord.symm (polar E.centre E.radius a) = p
    rw [ha]
    exact E.coord.left_inv (by rw [E.coord_source]; exact hp.1)
  have hinj : InjOn α (Ioo a (a + 2 * π)) := fun s hs t ht e => by
    have h1 := congrArg E.coord e
    rw [(hα s).2, (hα t).2] at h1
    obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 (smul_right_injective _ hR.ne' (add_left_cancel h1))
    have hπ := Real.pi_pos
    have h2 : (k : ℝ) = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simp [hk0]
    rw [hk, h2]
    ring
  have himg : α '' Icc a (a + 2 * π) = E.rim := by
    refine Subset.antisymm (fun _ ⟨t, _, e⟩ => e ▸ (hα t).1) fun y hy => ?_
    obtain ⟨b, hb⟩ := exists_polar_eq E.centre (E.coord y)
    rw [mem_sphere.1 hy.2] at hb
    refine ⟨toIcoMod Real.two_pi_pos a b,
      Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos a b), ?_⟩
    have hd : dir (toIcoMod Real.two_pi_pos a b) = dir b := dir_eq_dir_iff.2
      ⟨toIcoDiv Real.two_pi_pos a b, by
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a b
        simp only [zsmul_eq_mul] at this
        linarith⟩
    show E.coord.symm (polar E.centre E.radius (toIcoMod Real.two_pi_pos a b)) = y
    rw [polar, hd, ← polar, hb]
    exact E.coord.left_inv (by rw [E.coord_source]; exact hy.1)
  have hfin' : (Ioo a (a + 2 * π) ∩ α ⁻¹' G).Finite :=
    Set.Finite.of_finite_image (hfin.subset (by
      rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact ⟨ht, (hα t).1⟩)) (hinj.mono inter_subset_left)
  have hend : α (a + 2 * π) = p := by
    rw [← hαa]
    show E.coord.symm _ = E.coord.symm _
    rw [polar, polar, dir_eq_dir_iff.2 (⟨-1, by push_cast; ring⟩ :
      ∃ k : ℤ, a = a + 2 * π + k * (2 * π))]
  intro x hx
  have h := planeFaces_union_arc (α := α) hfaces (by linarith [Real.pi_pos] : a < a + 2 * π)
    (E.continuousOn_symm_polar hoff continuous_const continuous_id fun t _ => (abs_of_pos hR).le)
    hinj (show α a ∈ G from hαa ▸ hpG) (show α (a + 2 * π) ∈ G from hend ▸ hpG) hfin'
  rw [himg] at h
  exact h x hx

omit [T2Space X] in
/-- The open disc off the boundary line is a plane. -/
theorem Disc.nonempty_homeomorph_openPart (E : Disc X) (hoff : E.radius < E.centre 0) :
    Nonempty (E.openPart ≃ₜ ℝ × ℝ) := by
  let b := OpenPartialHomeomorph.univBall E.centre E.radius
  let toBall : Plane ≃ₜ ball E.centre E.radius :=
    (((Homeomorph.Set.univ Plane).symm.trans (Homeomorph.setCongr
      (OpenPartialHomeomorph.univBall_source E.centre E.radius).symm)).trans
        b.toHomeomorphSourceTarget).trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target E.centre E.radius_pos))
  let e : E.openPart ≃ₜ ball E.centre E.radius :=
    { toFun := fun y => ⟨E.coord y, y.2.2⟩
      invFun := fun z => ⟨E.coord.symm z, by
        obtain ⟨h1, h2⟩ := E.symm_mem hoff (ball_subset_closedBall z.2)
        exact ⟨h1, show E.coord (E.coord.symm z) ∈ ball _ _ by rw [h2]; exact z.2⟩⟩
      left_inv := fun y => Subtype.ext (E.coord.left_inv (by rw [E.coord_source]; exact y.2.1))
      right_inv := fun z => Subtype.ext (E.symm_mem hoff (ball_subset_closedBall z.2)).2
      continuous_toFun :=
        ((E.continuousOn_coord.mono E.openPart_subset_carrier).domRestrict).subtype_mk _
      continuous_invFun := ((E.continuousOn_coord_symm.mono fun z hz =>
        ⟨ball_subset_closedBall hz,
          E.mem_upper hoff (ball_subset_closedBall hz)⟩).domRestrict).subtype_mk fun z => by
        obtain ⟨h1, h2⟩ := E.symm_mem hoff (ball_subset_closedBall z.2)
        exact ⟨h1, show E.coord (E.coord.symm z) ∈ ball _ _ by rw [h2]; exact z.2⟩ }
  exact ⟨((e.trans toBall.symm).trans toComplex.toHomeomorph).trans
    Complex.equivRealProdCLM.toHomeomorph⟩

/-- A connected set off the circle lies inside or outside. -/
theorem Disc.subset_openPart_or_compl (E : Disc X) {C : Set X} (hC : IsPreconnected C)
    (hd : Disjoint C E.rim) : C ⊆ E.openPart ∨ C ⊆ E.carrierᶜ := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Or.inl (empty_subset _)
  have hsub : C ⊆ E.openPart ∪ E.carrierᶜ := fun y hy => by
    by_cases hyc : y ∈ E.carrier
    · exact Or.inl ((E.openPart_union_rim.symm ▸ hyc).resolve_right (hd.notMem_of_mem_left hy))
    · exact Or.inr hyc
  have hdis : Disjoint E.openPart E.carrierᶜ :=
    disjoint_compl_right.mono_left E.openPart_subset_carrier
  rcases hsub hz with h | h
  · exact Or.inl (hC.subset_left_of_subset_union E.isOpen_openPart
      E.isClosed_carrier.isOpen_compl hdis hsub ⟨z, hz, h⟩)
  · exact Or.inr (hC.subset_right_of_subset_union E.isOpen_openPart
      E.isClosed_carrier.isOpen_compl hdis hsub ⟨z, hz, h⟩)

/-- **Emptying a circle.** A circle as in `planeFaces_union_rim` and its disc emptied leave plane
faces. -/
theorem planeFaces_empty_rim {G : Set X} (E : Disc X) (hoff : E.radius < E.centre 0)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
    (hne : (G ∩ E.rim).Nonempty) (hfin : (G ∩ E.rim).Finite) :
    ∀ x ∉ G \ E.openPart ∪ E.rim,
      Nonempty (connectedComponentIn (G \ E.openPart ∪ E.rim)ᶜ x ≃ₜ ℝ × ℝ) := by
  intro x hx
  by_cases hxo : x ∈ E.openPart
  · have heq : connectedComponentIn (G \ E.openPart ∪ E.rim)ᶜ x = E.openPart := by
      refine Subset.antisymm ?_ ?_
      · rcases E.subset_openPart_or_compl
          (isPreconnected_connectedComponentIn (F := (G \ E.openPart ∪ E.rim)ᶜ) (x := x))
          (disjoint_left.2 fun y hy hyr => connectedComponentIn_subset _ _ hy (Or.inr hyr))
          with h | h
        · exact h
        · exact absurd (E.openPart_subset_carrier hxo) (h (mem_connectedComponentIn hx))
      · obtain ⟨e⟩ := E.nonempty_homeomorph_openPart hoff
        refine IsPreconnected.subset_connectedComponentIn ?_ hxo fun y hy => ?_
        · rw [← Subtype.range_coe (s := E.openPart)]
          have : PreconnectedSpace E.openPart :=
            e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
          exact isPreconnected_range continuous_subtype_val
        · rintro (h | h)
          exacts [h.2 hy, (mem_ball.1 hy.2).ne (mem_sphere.1 h.2)]
    rw [heq]
    exact E.nonempty_homeomorph_openPart hoff
  · have hx₁ : x ∉ G ∪ E.rim := fun h => hx (h.imp (fun h => ⟨h, hxo⟩) id)
    have heq : connectedComponentIn (G \ E.openPart ∪ E.rim)ᶜ x =
        connectedComponentIn (G ∪ E.rim)ᶜ x := by
      refine Subset.antisymm ?_ ?_
      · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) fun y hy hy₁ => ?_
        rcases E.subset_openPart_or_compl
          (isPreconnected_connectedComponentIn (F := (G \ E.openPart ∪ E.rim)ᶜ) (x := x))
          (disjoint_left.2 fun z hz hzr => connectedComponentIn_subset _ _ hz (Or.inr hzr))
          with h | h
        · exact hxo (h (mem_connectedComponentIn hx))
        · exact connectedComponentIn_subset _ _ hy (hy₁.imp
            (fun hG' => ⟨hG', fun ho => h hy (E.openPart_subset_carrier ho)⟩) id)
      · exact connectedComponentIn_mono x (compl_subset_compl.2
          (union_subset_union_left _ sdiff_subset))
    rw [heq]
    exact planeFaces_union_rim E hoff hfaces hne hfin x hx₁

/-- **The faces of a graft are planes.** -/
theorem planeFaces_graft {G : Set X} {D : Disc X} {u : ℝ} {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (hG : IsClosed G) (hs : IsStar G D θ) (hoff : D.radius < D.centre 0)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) :
    ∀ x ∉ D.graft u G, Nonempty (connectedComponentIn (D.graft u G)ᶜ x ≃ₜ ℝ × ℝ) := by
  have hR := D.radius_pos
  have hh : D.radius / 2 < D.radius := half_lt_self hR
  have hhoff : D.half.radius < D.half.centre 0 := hh.trans hoff
  have hqoff : D.quarter.radius < D.quarter.centre 0 :=
    (show D.radius / 4 < D.radius by linarith).trans hoff
  obtain ⟨p, hp, hpr⟩ := (hs.shrink (half_pos hR) hh.le).exists_mem_rim
  set G₁' := G \ D.half.openPart ∪ D.half.rim
  -- emptying the disc
  have h₁' : ∀ x ∉ G₁', Nonempty (connectedComponentIn G₁'ᶜ x ≃ₜ ℝ × ℝ) :=
    planeFaces_empty_rim D.half hhoff hfaces ⟨p, hp.1, hpr⟩
      (hs.cutsCleanly_shrink (M := ∅) hG (by simp) (half_pos hR) hh).finite
  -- the chord
  have hball : ∀ s : ℝ, |s| ≤ D.radius → polar D.centre s u ∈ closedBall D.centre D.radius :=
    fun s hs => by rw [mem_closedBall, dist_polar]; exact hs
  set α := fun s => D.coord.symm (polar D.centre s u)
  have hα : ∀ s, |s| ≤ D.radius → α s ∈ D.chart.source ∧ D.coord (α s) = polar D.centre s u :=
    fun s hs => D.symm_mem hoff (hball s hs)
  have hαc : ContinuousOn α (Icc (-(D.radius / 2)) (D.radius / 2)) :=
    D.continuousOn_symm_polar hoff continuous_id continuous_const
      fun s hs => (abs_le.2 hs).trans hh.le
  have hend : ∀ s, |s| = D.radius / 2 → α s ∈ G₁' := fun s hs => by
    obtain ⟨h1, h2⟩ := hα s (hs.le.trans hh.le)
    exact Or.inr ⟨h1, show dist (D.coord (α s)) D.centre = D.radius / 2 by
      rw [h2, dist_polar, hs]⟩
  have hmid : MapsTo α (Ioo (-(D.radius / 2)) (D.radius / 2)) G₁'ᶜ := fun s hs => by
    have habs : |s| < D.radius / 2 := abs_lt.2 hs
    obtain ⟨h1, h2⟩ := hα s (habs.le.trans hh.le)
    have ho : α s ∈ D.half.openPart := ⟨h1, show dist (D.coord (α s)) D.centre < D.radius / 2 by
      rw [h2, dist_polar]; exact habs⟩
    rintro (h | h)
    exacts [h.2 ho, (mem_ball.1 ho.2).ne (mem_sphere.1 h.2)]
  have hαi : InjOn α (Ioo (-(D.radius / 2)) (D.radius / 2)) := fun s hs t ht e => by
    have h1 := congrArg D.coord e
    rw [(hα s ((abs_lt.2 hs).le.trans hh.le)).2, (hα t ((abs_lt.2 ht).le.trans hh.le)).2] at h1
    exact smul_left_injective ℝ (fun h => by simpa [h] using norm_dir u) (add_left_cancel h1)
  have h₂ := planeFaces_union_crosscut h₁' (by linarith : -(D.radius / 2) < D.radius / 2) hαc hαi
    (hend _ (by rw [abs_neg, abs_of_pos (half_pos hR)]))
    (hend _ (abs_of_pos (half_pos hR))) hmid
  rw [show α '' Icc (-(D.radius / 2)) (D.radius / 2) = D.chord u (D.radius / 2) from
    (image_image _ _ _).symm] at h₂
  -- the second circle
  have hcut := cutsCleanly_half_quarter (G := G) (u := u) hoff (M := ∅) (by simp)
  obtain ⟨q, hq, hqr⟩ :=
    ((D.isStar_chord hoff u).shrink (r := D.radius / 4) (by linarith) (by linarith)).exists_mem_rim
  have hq2 : q ∈ G₁' ∪ D.chord u (D.radius / 2) := Or.inr (by
    rw [D.chord_eq_inter hoff (half_pos hR) hh.le]
    exact ⟨hq.1, hq.2.1, (mem_closedBall.1 hq.2.2).trans (by
      show D.radius / 4 ≤ D.radius / 2
      linarith)⟩)
  have h₃ := planeFaces_union_rim D.quarter hqoff h₂ ⟨q, hq2, hqr⟩ hcut.finite
  rwa [D.graft_eq]

end

end DefectTQFT.Net
