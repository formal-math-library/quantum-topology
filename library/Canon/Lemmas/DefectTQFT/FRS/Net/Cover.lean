/-
A generic covering of a net by small discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Local
import Canon.Lemmas.DefectTQFT.FRS.Net.Generic
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Generic coverings of a net

For a net `T` inside a larger one `R`, so that `Z` holds what `R` has off `T` and meets `T` in
finitely many points, there are finitely many small discs centred on `T` that cover it outside an
open set `O` away from `Z`, such that their circles, added one after another to `T` or to `R`,
always cross cleanly, the discs that meet one of them lie in a big disc around it without marks in
`O`, and only the discs centred at points of `Z ∩ T` meet `Z`
(`DefectTQFT.Net.exists_genericCover`).
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The union of the circles of the discs before the `k`-th. -/
def circles {n : ℕ} (B : Fin n → Disc X) (k : ℕ) : Set X :=
  ⋃ i : Fin n, ⋃ (_ : (i : ℕ) < k), (B i).rim

/-- A covering of `T` outside `O` by generic small discs, adapted to the closed set `Z`. -/
structure GenericCover (M T Z O : Set X) where
  /-- The number of discs. -/
  n : ℕ
  /-- The small discs. -/
  disc : Fin n → Disc X
  /-- A disc around each small disc and those that meet it. -/
  big : Fin n → Disc X
  star : ∀ i, ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar T (disc i) θ
  star_cross : ∀ i, (disc i).centrePt ∈ Z →
    ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar (T ∪ Z) (disc i) θ
  cover : T \ O ⊆ ⋃ i, (disc i).openPart
  only_centre : ∀ i, Z ∩ T ∩ (disc i).carrier ⊆ {(disc i).centrePt}
  avoid : ∀ i, (disc i).centrePt ∉ Z → Disjoint (disc i).carrier Z
  cross_disjoint : ∀ i j, i ≠ j → (disc i).centrePt ∈ Z → (disc j).centrePt ∈ Z →
    Disjoint (disc i).carrier (disc j).carrier
  big_star : ∀ i, ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar T (big i) θ
  big_marks : ∀ i, M ∩ (big i).carrier ⊆ {(big i).centrePt}
  big_centre : ∀ i, (big i).centrePt ∉ O
  big_contains : ∀ i j, ((disc i).carrier ∩ (disc j).carrier).Nonempty →
    (disc j).carrier ⊆ (big i).openPart
  net_left : ∀ k, IsNet (T ∪ circles disc k)
  net_right : ∀ k, IsNet (T ∪ Z ∪ circles disc k)
  cuts_left : ∀ i : Fin n, CutsCleanly M (T ∪ circles disc i) (disc i)
  cuts_right : ∀ i : Fin n, CutsCleanly M (T ∪ Z ∪ circles disc i) (disc i)
  cuts_whole : ∀ i : Fin n, CutsCleanly M (T ∪ Z) (disc i)
  separated : ∀ i j, i ≠ j → (T ∪ Z) ∩ (disc i).rim ∩ (disc j).rim = ∅

/-- Cleanly cut for more marks is cleanly cut for fewer. -/
theorem CutsCleanly.anti {M M' G : Set X} {D : Disc X} (h : CutsCleanly M' G D) (hM : M ⊆ M') :
    CutsCleanly M G D :=
  ⟨h.finite, fun p hp hpM => h.notMem_marks p hp (hM hpM), h.crossing⟩

/-- A compact subset of an open disc lies in the slightly smaller concentric open discs. -/
theorem Disc.exists_shrink_covering (D : Disc X) {K : Set X} (hK : IsCompact K)
    (hKD : K ⊆ D.openPart) :
    ∃ a, 0 ≤ a ∧ a < D.radius ∧ ∀ r (hr : 0 < r) (hle : r ≤ D.radius), a < r →
      K ⊆ (D.shrink r hr hle).openPart := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, D.radius_pos, fun r hr hle _ => empty_subset _⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (f := fun y => dist (D.coord y) D.centre)
    (ContinuousOn.comp (g := fun z => dist z D.centre) (t := univ)
      (continuous_id.dist continuous_const).continuousOn
      (D.continuousOn_coord.mono (hKD.trans D.openPart_subset_carrier)) (mapsTo_univ _ _))
  exact ⟨_, dist_nonneg, (hKD hx).2, fun r hr hle hlt y hy =>
    ⟨(hKD hy).1, lt_of_le_of_lt (hmax hy) hlt⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The compact set left after removing the open sets around finitely many of its points is
covered by finitely many of the others. -/
theorem exists_finset_cover {T P : Set X} (hT : IsCompact T) (hP : P.Finite)
    {O : X → Set X} (hO : ∀ t ∈ T, IsOpen (O t) ∧ t ∈ O t) (hPT : P ⊆ T) :
    ∃ S : Finset X, P ⊆ S ∧ ↑S ⊆ T ∧ T ⊆ ⋃ t ∈ S, O t := by
  classical
  have hK : IsCompact (T \ ⋃ p ∈ P, O p) :=
    hT.diff (isOpen_biUnion fun p hp => (hO p (hPT hp)).1)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun t : T => O t) (fun t => (hO t t.2).1)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy.1⟩, (hO y hy.1).2⟩
  refine ⟨hP.toFinset ∪ S.image Subtype.val, fun p hp => ?_, ?_, fun y hy => ?_⟩
  · simp [hp]
  · intro y hy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h | h
    · exact hPT (hP.mem_toFinset.1 h)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h
      exact t.2
  · by_cases h : y ∈ ⋃ p ∈ P, O p
    · obtain ⟨p, hp, hy'⟩ := mem_iUnion₂.1 h
      exact mem_biUnion (by simp [hp]) hy'
    · obtain ⟨t, ht, hy'⟩ := mem_iUnion₂.1 (hS ⟨hy, h⟩)
      exact mem_biUnion (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))) hy'

/-- Radii chosen one after another make all the circles cross cleanly. -/
theorem exists_generic_radii [T2Space X] {M T Z : Set X} (hM : M.Finite) (hT : IsNet T)
    (hR : IsNet (T ∪ Z)) {n : ℕ} (C : Fin n → Disc X) :
    ∃ B : Fin n → Disc X,
      (∀ i, ∃ r hr hle, (C i).radius / 2 < r ∧ B i = (C i).shrink r hr hle) ∧
      (∀ k, IsNet (T ∪ circles B k) ∧ IsNet (T ∪ Z ∪ circles B k)) ∧
      (∀ i : Fin n, CutsCleanly M (T ∪ circles B i) (B i) ∧
        CutsCleanly M (T ∪ Z ∪ circles B i) (B i) ∧ CutsCleanly M (T ∪ Z) (B i)) ∧
      ∀ i j, i ≠ j → (T ∪ Z) ∩ (B i).rim ∩ (B j).rim = ∅ := by
  classical
  suffices h : ∀ k ≤ n, ∃ B : Fin n → Disc X,
      (∀ i : Fin n, (i : ℕ) < k → ∃ r hr hle, (C i).radius / 2 < r ∧
        B i = (C i).shrink r hr hle) ∧
      (∀ l ≤ k, IsNet (T ∪ circles B l) ∧ IsNet (T ∪ Z ∪ circles B l)) ∧
      (∀ i : Fin n, (i : ℕ) < k → CutsCleanly M (T ∪ circles B i) (B i) ∧
        CutsCleanly M (T ∪ Z ∪ circles B i) (B i) ∧ CutsCleanly M (T ∪ Z) (B i) ∧
        ∀ j : Fin n, (j : ℕ) < i → (T ∪ Z) ∩ (B i).rim ∩ (B j).rim = ∅) by
    obtain ⟨B, h1, h2, h3⟩ := h n le_rfl
    refine ⟨B, fun i => h1 i i.2, fun k => ?_, fun i => ⟨(h3 i i.2).1, (h3 i i.2).2.1,
      (h3 i i.2).2.2.1⟩, fun i j hij => ?_⟩
    · rcases le_total k n with hk | hk
      · exact h2 k hk
      · have hc : circles B k = circles B n :=
          iUnion_congr fun i => by simp [i.2, i.2.trans_le hk]
        rw [hc]
        exact h2 n le_rfl
    · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · rw [inter_right_comm]
        exact (h3 j j.2).2.2.2 i h
      · exact (h3 i i.2).2.2.2 j h
  intro k hk
  induction k with
  | zero =>
    have hc : circles C 0 = ∅ := by simp [circles]
    exact ⟨C, fun i h => absurd h (Nat.not_lt_zero _), fun l hl => by
      rw [Nat.le_zero.1 hl, hc, union_empty, union_empty]; exact ⟨hT, hR⟩,
      fun i h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨B, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    set i₀ : Fin n := ⟨k, hk⟩
    obtain ⟨hN, hH⟩ := h2 k le_rfl
    set F := (T ∪ Z) ∩ circles B k with hF
    have hFfin : F.Finite := by
      rw [hF, circles, inter_iUnion₂]
      exact finite_iUnion fun j => finite_iUnion fun hj => (h3 j hj).2.2.1.finite
    obtain ⟨N₁, hN₁, hcut₁⟩ := hN.exists_null_radii (M := M ∪ F) (hM.union hFfin) (C i₀)
    obtain ⟨N₂, hN₂, hcut₂⟩ := hH.exists_null_radii (M := M ∪ F) (hM.union hFfin) (C i₀)
    obtain ⟨N₃, hN₃, hcut₃⟩ := hR.exists_null_radii (M := M ∪ F) (hM.union hFfin) (C i₀)
    obtain ⟨r, hr, hrN⟩ := exists_sq_notMem
      (MeasureTheory.measure_union_null (MeasureTheory.measure_union_null hN₁ hN₂) hN₃)
      (a := (C i₀).radius / 2) (b := (C i₀).radius)
      (by linarith [(C i₀).radius_pos]) (by linarith [(C i₀).radius_pos])
    simp only [mem_union, not_or] at hrN
    have hr0 : 0 < r := by linarith [(C i₀).radius_pos, hr.1]
    set D := (C i₀).shrink r hr0 hr.2.le
    set B' := Function.update B i₀ D
    have hne : ∀ i : Fin n, (i : ℕ) < k → B' i = B i := fun i hi =>
      Function.update_of_ne (fun h => hi.ne (congrArg Fin.val h)) _ _
    have hB₀ : B' i₀ = D := Function.update_self _ _ _
    have hcirc : ∀ l ≤ k, circles B' l = circles B l := fun l hl =>
      iUnion_congr fun i => iUnion_congr fun hi => by rw [hne i (hi.trans_le hl)]
    have hc1 := hcut₁ r hr0 hr.2.le hrN.1.1
    have hc2 := hcut₂ r hr0 hr.2.le hrN.1.2
    have hc3 := hcut₃ r hr0 hr.2.le hrN.2
    refine ⟨B', fun i hi => ?_, fun l hl => ?_, fun i hi => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
      · rw [hne i hlt]; exact h1 i hlt
      · obtain rfl : i = i₀ := Fin.ext heq
        exact ⟨r, hr0, hr.2.le, hr.1, hB₀⟩
    · rcases hl.lt_or_eq with hlt | rfl
      · rw [hcirc l (Nat.lt_succ_iff.1 hlt)]; exact h2 l (Nat.lt_succ_iff.1 hlt)
      · have hs : circles B' (k + 1) = circles B k ∪ D.rim := by
          ext x
          simp only [circles, mem_iUnion, mem_union]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
            · exact Or.inl ⟨i, hlt, hne i hlt ▸ hx⟩
            · obtain rfl : i = i₀ := Fin.ext heq
              exact Or.inr (hB₀ ▸ hx)
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, hi.trans (lt_add_one _), (hne i hi).symm ▸ hx⟩
            · exact ⟨i₀, lt_add_one _, hB₀.symm ▸ hx⟩
        rw [hs, ← union_assoc, ← union_assoc]
        exact ⟨hN.union_rim hc1, hH.union_rim hc2⟩
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
      · rw [hne i hlt, hcirc i hlt.le]
        obtain ⟨a, b, c, d⟩ := h3 i hlt
        exact ⟨a, b, c, fun j hj => by rw [hne j (hj.trans hlt)]; exact d j hj⟩
      · obtain rfl : i = i₀ := Fin.ext heq
        rw [hB₀, hcirc k le_rfl]
        refine ⟨hc1.anti subset_union_left, hc2.anti subset_union_left,
          hc3.anti subset_union_left, fun j hj => ?_⟩
        rw [hne j hj, eq_empty_iff_forall_notMem]
        exact fun x hx => hc3.notMem_marks x ⟨hx.1.1, hx.1.2⟩
          (Or.inr ⟨hx.1.1, mem_iUnion₂.2 ⟨j, hj, hx.2⟩⟩)

/-- A small disc around a point of `T`, adapted to `Z`, inside a given neighbourhood. -/
theorem exists_small_disc [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] {T Z : Set X} (hT : IsNet T)
    (hR : IsNet (T ∪ Z)) (hZ : IsClosed Z) (hP : (Z ∩ T).Finite) {t : X} (ht : t ∈ T)
    {V : Set X} (hV : V ∈ 𝓝 t) :
    ∃ D : Disc X, D.centrePt = t ∧ D.carrier ⊆ V ∧
      (∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar T D θ) ∧
      (t ∈ Z → ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar (T ∪ Z) D θ) ∧
      Z ∩ T ∩ D.carrier ⊆ {t} ∧ (t ∉ Z → Disjoint D.carrier Z) := by
  have hQ : ((Z ∩ T) \ {t})ᶜ ∈ 𝓝 t :=
    (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  by_cases htZ : t ∈ Z
  · obtain ⟨D₀, m, θ, hD₀, hs⟩ := hR.hasStar t (Or.inl ht)
    obtain ⟨E, l, η, hE, hη⟩ := hT.hasStar t ht
    obtain ⟨η', r₁, hr₁, hr₁D, hη'⟩ := hη.exists_star_in D₀ (hD₀.trans hE.symm)
    obtain ⟨r₂, hr₂, hr₂D, hsub⟩ := D₀.exists_shrink_subset (hD₀.symm ▸ inter_mem hV hQ)
    have h1 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    have h2 : min r₁ r₂ ≤ D₀.radius := (min_le_left _ _).trans hr₁D
    refine ⟨D₀.shrink _ h1 h2, hD₀, fun x hx => (hsub _ h1 h2 (min_le_right _ _) hx).1,
      ⟨_, η', hη' _ h1 h2 (min_le_left _ _)⟩, fun _ => ⟨_, θ, hs.shrink h1 h2⟩,
      fun x hx => ?_, fun h => absurd htZ h⟩
    by_contra hne
    exact (hsub _ h1 h2 (min_le_right _ _) hx.2).2 ⟨hx.1, hD₀.symm ▸ hne⟩
  · obtain ⟨D₀, m, θ, hD₀, hs⟩ := hT.hasStar t ht
    obtain ⟨r₂, hr₂, hr₂D, hsub⟩ :=
      D₀.exists_shrink_subset (hD₀.symm ▸ inter_mem hV (hZ.isOpen_compl.mem_nhds htZ))
    refine ⟨D₀.shrink r₂ hr₂ hr₂D, hD₀, fun x hx => (hsub _ _ _ le_rfl hx).1,
      ⟨_, θ, hs.shrink hr₂ hr₂D⟩, fun h => absurd h htZ,
      fun x hx => absurd hx.1.1 (hsub _ _ _ le_rfl hx.2).2,
      fun _ => disjoint_left.2 fun x hx hxZ => (hsub _ _ _ le_rfl hx).2 hxZ⟩

/-- **Generic coverings exist.** -/
theorem exists_genericCover [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X] {M T Z O : Set X}
    (hM : M.Finite) (hT : IsNet T) (hR : IsNet (T ∪ Z)) (hZ : IsClosed Z)
    (hP : (Z ∩ T).Finite) (hO : IsOpen O) (hZO : Disjoint Z O) :
    Nonempty (GenericCover M T Z O) := by
  classical
  have := Manifold.metrizableSpace (𝓡∂ 2) X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  -- big discs
  have hbig : ∀ t : T, ∃ W : Disc X, W.centrePt = t ∧ M ∩ W.carrier ⊆ {W.centrePt} ∧
      ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar T W θ := by
    rintro ⟨t, ht⟩
    obtain ⟨D₀, m, θ, hD₀, hs⟩ := hT.hasStar t ht
    obtain ⟨r, hr, hrD, hsub⟩ := D₀.exists_shrink_subset (U := (M \ {t})ᶜ)
      (hD₀.symm ▸ (hM.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    refine ⟨D₀.shrink r hr hrD, hD₀, fun x hx => ?_, _, θ, hs.shrink hr hrD⟩
    show x = (D₀.shrink r hr hrD).centrePt
    by_contra hne
    exact hsub r hr hrD le_rfl hx.2 ⟨hx.1, fun h => hne (h.trans hD₀.symm)⟩
  choose W hWc hWM hW using hbig
  have hTO : IsCompact (T \ O) := hT.isClosed.isCompact.diff hO
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hTO
    (fun t : (T \ O : Set X) => (W ⟨t, t.2.1⟩).isOpen_openPart)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, by
      have := (W ⟨y, hy.1⟩).centrePt_mem_openPart
      rwa [hWc] at this⟩
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  -- candidates for the small discs
  have hcand : ∀ t, ∃ D : Disc X, D.centrePt = t ∧ (t ∈ T →
      D.carrier ⊆ ball t (δ / 4) ∧ (t ∈ Z → D.carrier ⊆ U t) ∧
      (∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar T D θ) ∧
      (t ∈ Z → ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), IsStar (T ∪ Z) D θ) ∧
      Z ∩ T ∩ D.carrier ⊆ {t} ∧ (t ∉ Z → Disjoint D.carrier Z)) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨D, h1, h2, h3⟩ := exists_small_disc hT hR hZ hP ht
        (V := ball t (δ / 4) ∩ U t)
        (inter_mem (ball_mem_nhds _ (by linarith)) ((hU t).2.mem_nhds (hU t).1))
      exact ⟨D, h1, fun _ => ⟨h2.trans inter_subset_left, fun _ => h2.trans inter_subset_right,
        h3⟩⟩
    · obtain ⟨D, -, -, hD⟩ := Disc.exists_centred
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) t)
        (mem_chart_source (EuclideanHalfSpace 2) t)
      exact ⟨D, hD, fun h => absurd h ht⟩
  choose C hCc hC using hcand
  have hCball := fun t ht => (hC t ht).1
  have hCU := fun t ht => (hC t ht).2.1
  have hCstar := fun t ht => (hC t ht).2.2.1
  have hCcross := fun t ht => (hC t ht).2.2.2.1
  have hConly := fun t ht => (hC t ht).2.2.2.2.1
  have hCavoid := fun t ht => (hC t ht).2.2.2.2.2
  set O' : X → Set X := fun t =>
    (C t).chart.source ∩ (C t).coord ⁻¹' ball (C t).centre ((C t).radius / 2) with hO'
  obtain ⟨S, hPS, hST, hcov⟩ := exists_finset_cover hTO hP (O := O')
    (fun t ht => by
      have hpos := (C t).radius_pos
      set E := (C t).shrink ((C t).radius / 2) (by linarith) (by linarith)
      refine ⟨E.isOpen_openPart, ?_⟩
      have h := E.centrePt_mem_openPart
      rwa [show E.centrePt = t from hCc t] at h)
    fun x hx => ⟨hx.2, hZO.notMem_of_mem_left hx.1⟩
  set e := S.equivFin.symm
  have heTO : ∀ i, (e i : X) ∈ T \ O := fun i => hST (e i).2
  have heT : ∀ i, (e i : X) ∈ T := fun i => (heTO i).1
  obtain ⟨B, hB, hnets, hcuts, hsep⟩ := exists_generic_radii hM hT hR fun i => C (e i)
  choose r hr hle hrl hBeq using hB
  have hBc : ∀ i, (B i).centrePt = e i := fun i => by rw [hBeq i]; exact hCc _
  have hBsub : ∀ i, (B i).carrier ⊆ (C (e i)).carrier := fun i => by
    rw [hBeq i]; exact Disc.carrier_shrink_subset _ _ _
  have hBball : ∀ i, (B i).carrier ⊆ ball (e i : X) (δ / 4) := fun i =>
    (hBsub i).trans (hCball _ (heT i))
  choose k hk using fun i => hleb (e i) (heTO i)
  refine ⟨⟨_, B, fun i => W ⟨k i, (k i).2.1⟩, fun i => ?_, fun i hi => ?_, fun x hx => ?_,
    fun i => ?_, fun i hi => ?_, fun i j hij hi hj => ?_, fun i => hW _, fun i => hWM _,
    fun i => ?_, fun i j hne => ?_,
    fun l => (hnets l).1, fun l => (hnets l).2, fun i => (hcuts i).1, fun i => (hcuts i).2.1,
    fun i => (hcuts i).2.2, hsep⟩⟩
  · obtain ⟨m, θ, hs⟩ := hCstar _ (heT i)
    exact ⟨m, θ, hBeq i ▸ hs.shrink (hr i) (hle i)⟩
  · obtain ⟨m, θ, hs⟩ := hCcross _ (heT i) (hBc i ▸ hi)
    exact ⟨m, θ, hBeq i ▸ hs.shrink (hr i) (hle i)⟩
  · obtain ⟨t, htS, hxt⟩ := mem_iUnion₂.1 (hcov hx)
    refine mem_iUnion.2 ⟨S.equivFin ⟨t, htS⟩, ?_⟩
    have hlt := hrl (S.equivFin ⟨t, htS⟩)
    rw [hBeq]
    simp only [e, Equiv.symm_apply_apply] at hlt ⊢
    exact ⟨hxt.1, (ball_subset_ball hlt.le) hxt.2⟩
  · rw [hBc]
    exact (inter_subset_inter_right _ (hBsub i)).trans (hConly _ (heT i))
  · exact (hCavoid _ (heT i) (hBc i ▸ hi)).mono_left (hBsub i)
  · rw [hBc] at hi hj
    exact (hUd ⟨hi, heT i⟩ ⟨hj, heT j⟩ fun h => hij (e.injective (Subtype.ext h))).mono
      ((hBsub i).trans (hCU _ (heT i) hi)) ((hBsub j).trans (hCU _ (heT j) hj))
  · rw [hWc]
    exact (k i).2.2
  · obtain ⟨x, hxi, hxj⟩ := hne
    intro y hy
    refine hk i ?_
    have h1 := mem_ball.1 (hBball i hxi)
    have h2 := mem_ball.1 (hBball j hxj)
    have h3 := mem_ball.1 (hBball j hy)
    rw [mem_ball]
    calc dist y (e i : X) ≤ dist y (e j : X) + dist (e j : X) x + dist x (e i : X) :=
          dist_triangle4 _ _ _ _
      _ < δ := by rw [dist_comm (e j : X) x]; linarith

end

end DefectTQFT.Net
