/-
A generic net of small circles covering a surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Cover
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary

/-!
# Fine coverings of a surface

For a finite family of nets there are small discs covering a given compact part of the surface, such
that their circles avoid the marks, any of them added to any of the nets give a net and discs that
meet have circles that meet (`DefectTQFT.Net.exists_fineCover`). A minimal
such covering has connected circles in every component: they form, with the boundary, the generic
net with which decompositions are compared.
-/

open Set Metric Topology Filter MeasureTheory
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

section radii

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Radii chosen one after another serve every subfamily of the circles and finitely many nets. -/
theorem exists_family_radii [T2Space X] {M : Set X} (hM : M.Finite) {𝒢 : Set (Set X)}
    (h𝒢 : 𝒢.Finite) (hnet : ∀ G ∈ 𝒢, IsNet G) {n : ℕ} (C : Fin n → Disc X) :
    ∃ B : Fin n → Disc X,
      (∀ i, ∃ r hr hle, (C i).radius / 2 < r ∧ B i = (C i).shrink r hr hle) ∧
      (∀ G ∈ 𝒢, ∀ S : Finset (Fin n), IsNet (G ∪ ⋃ j ∈ S, (B j).rim)) ∧
      (∀ G ∈ 𝒢, ∀ i, CutsCleanly M G (B i)) ∧
      ∀ G ∈ 𝒢, ∀ i j, i ≠ j →
        G ∩ (B i).rim ∩ (B j).rim = ∅ ∧ ((B i).rim ∩ (B j).rim).Finite := by
  classical
  suffices h : ∀ k ≤ n, ∃ B : Fin n → Disc X,
      (∀ i : Fin n, (i : ℕ) < k → ∃ r hr hle, (C i).radius / 2 < r ∧
        B i = (C i).shrink r hr hle) ∧
      (∀ G ∈ 𝒢, ∀ S : Finset (Fin n), (∀ j ∈ S, (j : ℕ) < k) →
        IsNet (G ∪ ⋃ j ∈ S, (B j).rim)) ∧
      (∀ G ∈ 𝒢, ∀ i : Fin n, (i : ℕ) < k → CutsCleanly M G (B i) ∧
        ∀ j : Fin n, (j : ℕ) < i →
          G ∩ (B i).rim ∩ (B j).rim = ∅ ∧ ((B i).rim ∩ (B j).rim).Finite) by
    obtain ⟨B, h1, h2, h3⟩ := h n le_rfl
    refine ⟨B, fun i => h1 i i.2, fun G hG S => h2 G hG S fun j _ => j.2,
      fun G hG i => (h3 G hG i i.2).1, fun G hG i j hij => ?_⟩
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · rw [inter_right_comm, inter_comm (B i).rim]
      exact (h3 G hG j j.2).2 i h
    · exact (h3 G hG i i.2).2 j h
  intro k hk
  induction k with
  | zero =>
    refine ⟨C, fun i h => absurd h (Nat.not_lt_zero _), fun G hG S hS => ?_,
      fun G hG i h => absurd h (Nat.not_lt_zero _)⟩
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => Nat.not_lt_zero _ (hS j hj)
    simpa using hnet G hG
  | succ k ih =>
    obtain ⟨B, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    set i₀ : Fin n := ⟨k, hk⟩
    set P : Finset (Fin n) := Finset.univ.filter fun j => (j : ℕ) < k with hP
    have hPk : ∀ j ∈ P, (j : ℕ) < k := fun j hj => (Finset.mem_filter.1 hj).2
    set F := ⋃ G ∈ 𝒢, ⋃ j ∈ P, G ∩ (B j).rim with hF
    have hFfin : F.Finite := h𝒢.biUnion fun G hG => P.finite_toSet.biUnion fun j hj =>
      (h3 G hG j (hPk j hj)).1.finite
    have hnull : ∀ G ∈ 𝒢, ∀ S : Finset (Fin n), ∃ N : Set ℝ, volume N = 0 ∧
        (S ⊆ P → ∀ r (hr : 0 < r) (hle : r ≤ (C i₀).radius), r ^ 2 ∉ N →
          CutsCleanly (M ∪ F) (G ∪ ⋃ j ∈ S, (B j).rim) ((C i₀).shrink r hr hle)) := by
      intro G hG S
      by_cases hS : S ⊆ P
      · obtain ⟨N, hN, hc⟩ := (h2 G hG S fun j hj => hPk j (hS hj)).exists_null_radii
          (M := M ∪ F) (hM.union hFfin) (C i₀)
        exact ⟨N, hN, fun _ => hc⟩
      · exact ⟨∅, measure_empty, fun h => absurd h hS⟩
    choose! N hN hcut using hnull
    obtain ⟨r, hr, hrN⟩ := exists_sq_notMem (N := ⋃ G ∈ 𝒢, ⋃ S, N G S)
      ((measure_biUnion_null_iff h𝒢.countable).2 fun G hG => measure_iUnion_null (hN G hG))
      (a := (C i₀).radius / 2) (b := (C i₀).radius)
      (by linarith [(C i₀).radius_pos]) (by linarith [(C i₀).radius_pos])
    simp only [mem_iUnion, not_exists] at hrN
    have hr0 : 0 < r := by linarith [(C i₀).radius_pos, hr.1]
    set D := (C i₀).shrink r hr0 hr.2.le
    have hcD : ∀ G ∈ 𝒢, ∀ S ⊆ P, CutsCleanly (M ∪ F) (G ∪ ⋃ j ∈ S, (B j).rim) D :=
      fun G hG S hS => hcut G hG S hS r hr0 hr.2.le (hrN G hG S)
    set B' := Function.update B i₀ D
    have hne : ∀ i : Fin n, (i : ℕ) < k → B' i = B i := fun i hi =>
      Function.update_of_ne (fun h => hi.ne (congrArg Fin.val h)) _ _
    have hB₀ : B' i₀ = D := Function.update_self _ _ _
    have hS' : ∀ S : Finset (Fin n), (∀ j ∈ S, (j : ℕ) < k + 1) →
        ∀ j ∈ S.erase i₀, (j : ℕ) < k := fun S hS j hj => by
      obtain ⟨hne', hjS⟩ := Finset.mem_erase.1 hj
      exact (Nat.lt_succ_iff.1 (hS j hjS)).lt_of_ne fun h => hne' (Fin.ext h)
    refine ⟨B', fun i hi => ?_, fun G hG S hS => ?_, fun G hG i hi => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
      · rw [hne i hlt]; exact h1 i hlt
      · obtain rfl : i = i₀ := Fin.ext heq
        exact ⟨r, hr0, hr.2.le, hr.1, hB₀⟩
    · have herase : ⋃ j ∈ S.erase i₀, (B' j).rim = ⋃ j ∈ S.erase i₀, (B j).rim :=
        iUnion₂_congr fun j hj => by rw [hne j (hS' S hS j hj)]
      have hold := h2 G hG (S.erase i₀) (hS' S hS)
      by_cases hi₀ : i₀ ∈ S
      · rw [← Finset.insert_erase hi₀, Finset.set_biUnion_insert, herase, hB₀, union_comm D.rim,
          ← union_assoc]
        exact hold.union_rim (hcD G hG _ fun j hj =>
          Finset.mem_filter.2 ⟨Finset.mem_univ j, hS' S hS j hj⟩)
      · rw [Finset.erase_eq_of_notMem hi₀] at herase hold
        rwa [herase]
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
      · obtain ⟨a, b⟩ := h3 G hG i hlt
        rw [hne i hlt]
        exact ⟨a, fun j hj => by rw [hne j (hj.trans hlt)]; exact b j hj⟩
      · obtain rfl : i = i₀ := Fin.ext heq
        rw [hB₀]
        have hc : CutsCleanly (M ∪ F) G D := by
          have := hcD G hG ∅ (Finset.empty_subset _)
          simpa using this
        refine ⟨hc.anti subset_union_left, fun j hj => ?_⟩
        rw [hne j hj]
        have hjP : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
        refine ⟨?_, (hcD G hG {j} (Finset.singleton_subset_iff.2 hjP)).finite.subset
          fun x hx => ⟨Or.inr (mem_biUnion (Finset.mem_singleton_self j) hx.2), hx.1⟩⟩
        rw [eq_empty_iff_forall_notMem]
        exact fun x hx => hc.notMem_marks x hx.1 (Or.inr (mem_biUnion hG
          (mem_biUnion hjP ⟨hx.1.1, hx.2⟩)))

end radii

variable {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Every point of `G` lies in a connected part of it of diameter at least `δ`. -/
def IsSpread (G : Set X) (δ : ℝ) : Prop :=
  ∀ x ∈ G, ∃ C, IsPreconnected C ∧ C ⊆ G ∧ x ∈ C ∧ ∃ y ∈ C, δ ≤ dist x y

/-- A minimal covering of a part `K` of the surface by small generic discs centred in it. -/
structure FineCover (M K : Set X) (𝒢 : Set (Set X)) (δ : ℝ) where
  /-- The number of discs. -/
  n : ℕ
  /-- The small discs. -/
  disc : Fin n → Disc X
  /-- A disc around each small disc and those that meet it. -/
  big : Fin n → Disc X
  cover : ∀ x ∈ K, ∃ i, x ∈ (disc i).openPart
  centre_mem : ∀ i, (disc i).centrePt ∈ K
  big_centre_mem : ∀ i, (big i).centrePt ∈ K
  small : ∀ i, ∀ x ∈ (disc i).carrier, ∀ y ∈ (disc i).carrier, dist x y < δ / 4
  big_small : ∀ i, ∀ x ∈ (big i).carrier, ∀ y ∈ (big i).carrier, dist x y < δ / 4
  big_marks : ∀ i, M ∩ (big i).carrier ⊆ {(big i).centrePt}
  big_contains : ∀ i j, ((disc i).carrier ∩ (disc j).carrier).Nonempty →
    (disc j).carrier ⊆ (big i).openPart
  nets : ∀ G ∈ 𝒢, ∀ S : Finset (Fin n), IsNet (G ∪ ⋃ j ∈ S, (disc j).rim)
  cuts : ∀ G ∈ 𝒢, ∀ i, CutsCleanly M G (disc i)
  separated : ∀ G ∈ 𝒢, ∀ i j, i ≠ j → G ∩ (disc i).rim ∩ (disc j).rim = ∅
  crossings : ∀ G ∈ 𝒢, ∀ i j, i ≠ j → ((disc i).rim ∩ (disc j).rim).Finite
  irredundant : ∀ i j, i ≠ j → ¬ (disc i).openPart ⊆ (disc j).openPart

/-- **Fine coverings exist.** -/
theorem exists_fineCover [IsManifold (𝓡∂ 2) ∞ X] {M K : Set X} (hM : M.Finite)
    (hK : IsCompact K) {𝒢 : Set (Set X)} (h𝒢 : 𝒢.Finite) (hnet : ∀ G ∈ 𝒢, IsNet G) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (FineCover M K 𝒢 δ) := by
  classical
  -- discs around the points, free of other marks
  have hdisc : ∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ D : Disc X, D.centrePt = x ∧
      D.carrier ⊆ V ∧ M ∩ D.carrier ⊆ {x} := by
    intro x V hV
    obtain ⟨D, -, -, hD⟩ := Disc.exists_centred
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) x)
      (mem_chart_source (EuclideanHalfSpace 2) x)
    obtain ⟨r, hr, hrD, hsub⟩ := D.exists_shrink_subset (U := V ∩ (M \ {x})ᶜ)
      (hD.symm ▸ inter_mem hV
        ((hM.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
    refine ⟨D.shrink r hr hrD, hD, fun y hy => (hsub r hr hrD le_rfl hy).1, fun y hy => ?_⟩
    by_contra hne
    exact (hsub r hr hrD le_rfl hy.2).2 ⟨hy.1, hne⟩
  choose W hWc hWball hWM using fun x : X => hdisc x (ball x (δ / 8)) (ball_mem_nhds x (by linarith))
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (fun x : K => (W x).isOpen_openPart) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, by
      have := (W y).centrePt_mem_openPart
      rwa [hWc] at this⟩
  choose C hCc hCball _ using fun x : X => hdisc x (ball x (min (η / 4) (δ / 8)))
    (ball_mem_nhds x (lt_min (by linarith) (by linarith)))
  obtain ⟨S, -, hSK, hcov⟩ := exists_finset_cover hK (finite_empty (α := X))
    (O := fun t => (C t).chart.source ∩ (C t).coord ⁻¹' ball (C t).centre ((C t).radius / 2))
    (fun t _ => by
      have hpos := (C t).radius_pos
      set E := (C t).shrink ((C t).radius / 2) (by linarith) (by linarith)
      refine ⟨E.isOpen_openPart, ?_⟩
      have h := E.centrePt_mem_openPart
      rwa [show E.centrePt = t from hCc t] at h) (empty_subset K)
  set e := S.equivFin.symm
  obtain ⟨B, hB, hnets, hcuts, hsep⟩ := exists_family_radii hM h𝒢 hnet fun i => C (e i)
  choose r hr hle hrl hBeq using hB
  have hBc : ∀ i, (B i).centrePt = e i := fun i => by rw [hBeq i]; exact hCc _
  have hBsub : ∀ i, (B i).carrier ⊆ (C (e i)).carrier := fun i => by
    rw [hBeq i]; exact Disc.carrier_shrink_subset _ _ _
  have hBcov : ∀ x ∈ K, ∃ i, x ∈ (B i).openPart := fun x hx => by
    obtain ⟨t, htS, hxt⟩ := mem_iUnion₂.1 (hcov hx)
    refine ⟨S.equivFin ⟨t, htS⟩, ?_⟩
    have hlt := hrl (S.equivFin ⟨t, htS⟩)
    rw [hBeq]
    simp only [e, Equiv.symm_apply_apply] at hlt ⊢
    exact ⟨hxt.1, (ball_subset_ball hlt.le) hxt.2⟩
  have hBball : ∀ i, (B i).carrier ⊆ ball (e i : X) (min (η / 4) (δ / 8)) := fun i =>
    (hBsub i).trans (hCball _)
  -- a minimal subfamily that still covers
  set 𝒮 := (Finset.univ : Finset (Finset (Fin S.card))).filter
    fun Q => ∀ x ∈ K, ∃ i ∈ Q, x ∈ (B i).openPart with h𝒮
  obtain ⟨Q, hQ, hQmin⟩ := 𝒮.exists_min_image Finset.card ⟨Finset.univ, Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun x hx => (hBcov x hx).imp fun i hi => ⟨Finset.mem_univ i, hi⟩⟩⟩
  have hQcov := (Finset.mem_filter.1 hQ).2
  have hirr : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ¬ (B i).openPart ⊆ (B j).openPart := by
    intro i hi j hj hij hsub
    have hmem : Q.erase i ∈ 𝒮 := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => by
      obtain ⟨l, hl, hxl⟩ := hQcov x hx
      by_cases hli : l = i
      · exact ⟨j, Finset.mem_erase.2 ⟨hij.symm, hj⟩,
          hsub (hli ▸ hxl)⟩
      · exact ⟨l, Finset.mem_erase.2 ⟨hli, hl⟩, hxl⟩⟩
    exact absurd (hQmin _ hmem) (not_le.2 (Finset.card_erase_lt_of_mem hi))
  set f := Q.equivFin.symm
  have hf : Function.Injective fun i => (f i : Fin S.card) :=
    Subtype.val_injective.comp f.injective
  choose k hk using fun i => hleb (e i) (hSK (e i).2)
  refine ⟨⟨Q.card, fun i => B (f i), fun i => W (k (f i)), fun x hx => ?_,
    fun i => hBc (f i) ▸ hSK (e (f i)).2, fun i => (hWc _).symm ▸ (k (f i)).2,
    fun i x hx y hy => ?_, fun i x hx y hy => ?_, fun i => ?_,
    fun i j hne => ?_, fun G hG T => ?_, fun G hG i => hcuts G hG _,
    fun G hG i j hij => (hsep G hG _ _ (hf.ne hij)).1,
    fun G hG i j hij => (hsep G hG _ _ (hf.ne hij)).2,
    fun i j hij => hirr _ (f i).2 _ (f j).2 (hf.ne hij)⟩⟩
  · obtain ⟨l, hl, hxl⟩ := hQcov x hx
    exact ⟨Q.equivFin ⟨l, hl⟩, by simpa [f] using hxl⟩
  · have h1 := mem_ball.1 (hBball _ hx)
    have h2 := mem_ball.1 (hBball _ hy)
    have h3 := dist_triangle_right x y (e (f i) : X)
    linarith [min_le_right (η / 4) (δ / 8)]
  · have h1 := mem_ball.1 (hWball _ hx)
    have h2 := mem_ball.1 (hWball _ hy)
    have h3 := dist_triangle_right x y (k (f i) : X)
    linarith
  · rw [hWc]; exact hWM _
  · obtain ⟨x, hxi, hxj⟩ := hne
    intro y hy
    refine hk _ ?_
    have h1 := mem_ball.1 (hBball _ hxi)
    have h2 := mem_ball.1 (hBball _ hxj)
    have h3 := mem_ball.1 (hBball _ hy)
    have hmin := min_le_left (η / 4) (δ / 8)
    rw [mem_ball]
    calc dist y (e (f i) : X)
        ≤ dist y (e (f j) : X) + dist (e (f j) : X) x + dist x (e (f i) : X) :=
          dist_triangle4 _ _ _ _
      _ < η := by rw [dist_comm (e (f j) : X) x]; linarith
  · have hTimg : ⋃ j ∈ T, (B (f j)).rim =
        ⋃ j ∈ T.image (fun j => (f j : Fin S.card)), (B j).rim := by
      rw [Finset.set_biUnion_finset_image]
    rw [hTimg]
    exact hnets G hG _

end

end DefectTQFT.Net
