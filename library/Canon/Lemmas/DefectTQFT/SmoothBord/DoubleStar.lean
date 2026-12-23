/-
The suspension of the link of a vertex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeIsotopy
import Canon.Lemmas.DefectTQFT.Bord.Conical
import Canon.Lemmas.DefectTQFT.SmoothBord.VertexCharts

/-!
# The double of a star

Two copies of the star of a vertex, glued along the link, are a suspension.  If the complex is a
manifold near the vertex, then the double of the star is one everywhere, whatever the complex is
elsewhere.

## Main definition and results

* `DefectTQFT.StratifiedComplex.doubleStar P v b`: the star of `v` and a copy of it with apex `b`.
* `DefectTQFT.StratifiedComplex.agreeAround_doubleStar`: it agrees with `P` around `v`.
* `DefectTQFT.StratifiedComplex.exists_chart_doubleStar`: charts at all points.
-/

open Set Function Filter Topology
open scoped Manifold unitInterval

noncomputable section

universe u

/-- A suspension with a chart at one apex has charts at all points. -/
theorem exists_chart_of_suspension {J Q H : Type*} [TopologicalSpace J] [CompactSpace J]
    [TopologicalSpace Q] [T2Space Q] [TopologicalSpace H] {f : J × I → Q} (hf : Continuous f)
    (hs : Surjective f)
    (hff : ∀ p q, f p = f q ↔ p.2 = q.2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.1 = q.1)) {z : J}
    {e : OpenPartialHomeomorph Q H} (he : f (z, 0) ∈ e.source) (x : Q) :
    ∃ d : OpenPartialHomeomorph Q H, x ∈ d.source := by
  have key (μ : I → I) (hμ : Continuous μ) (hμb : Bijective μ)
      (h : ∀ t, μ t = 0 ∨ μ t = 1 ↔ t = 0 ∨ t = 1) (p : J × I) (hp : f (p.1, μ p.2) ∈ e.source) :
      ∃ d : OpenPartialHomeomorph Q H, f p ∈ d.source := by
    obtain ⟨T, hT⟩ := exists_homeomorph_of_fibers (p := f)
      (q := fun p => f (p.1, μ p.2)) hf
      (hf.comp (continuous_fst.prodMk (hμ.comp continuous_snd))) hs (fun y => by
        obtain ⟨⟨a, t⟩, rfl⟩ := hs y
        obtain ⟨s, rfl⟩ := hμb.2 t
        exact ⟨(a, s), rfl⟩) fun p q => by
          rw [hff, hff, hμb.1.eq_iff, ← or_assoc, ← or_assoc, h]
    exact ⟨T.toOpenPartialHomeomorph ≫ₕ e, trivial, (congrArg (· ∈ e.source) (hT p)).mpr hp⟩
  have h0 (a : J) : f (a, 0) = f (z, 0) := (hff _ _).2 ⟨rfl, .inl rfl⟩
  obtain ⟨⟨a, t⟩, rfl⟩ := hs x
  rcases eq_or_ne t 1 with rfl | ht
  · refine key σ unitInterval.continuous_symm (Involutive.bijective unitInterval.symm_symm)
      (fun t => ?_) _ ?_
    · rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
    · rw [unitInterval.symm_one, h0]
      exact he
  · have ht1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => ht (Subtype.ext h)
    have hlim : Tendsto (fun k : ℕ => f (a, t ^ k)) atTop (𝓝 (f (a, 0))) := by
      refine (hf.comp (Continuous.prodMk_right a)).continuousAt.tendsto.comp
        (tendsto_subtype_rng.2 ?_)
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one t.2.1 ht1
    obtain ⟨k, hk, hk0⟩ := ((hlim.eventually (e.open_source.mem_nhds (h0 a ▸ he))).and
      (eventually_gt_atTop 0)).exists
    have hinj : Injective fun t : I => t ^ k := fun s t h => Subtype.ext
      ((pow_left_inj₀ s.2.1 t.2.1 hk0.ne').1 (congrArg Subtype.val h))
    refine key (fun t => t ^ k) (continuous_pow k) ⟨hinj, fun s => ?_⟩ (fun s => ?_) _ hk
    · have h := intermediate_value_univ (0 : I) 1 (continuous_pow k)
      rw [zero_pow hk0.ne', one_pow] at h
      exact h ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    · rw [← hinj.eq_iff (a := s) (b := 0), ← hinj.eq_iff (a := s) (b := 1)]
      simp [hk0.ne']

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v b : ℕ}

/-- Complexes that agree around a vertex have the same link there. -/
theorem AgreeAround.link_eq (h : AgreeAround P Q v) : P.link v = Q.link v := by
  have hl (s : Finset ℕ) : (P.link v).label s = (Q.link v).label s := by
    simp only [link, h.label_eq _ (Finset.mem_insert_self v s)]
  refine ext_of_isTop hl fun s hs => ?_
  rw [orient_link hs, h.orient_eq _ (Finset.mem_insert_self v s) ((isTop_link hs.mem_faces).1 hs)]
  obtain ⟨x, hx, hc⟩ := hs
  exact (orient_link ⟨x, (hl s).symm.trans hx, hc⟩).symm

variable (P) in
/-- The star of the vertex `v` and a copy of it with the apex `b`, meant to be no vertex of `P`,
with the link in common. -/
def doubleStar (v b : ℕ) : StratifiedComplex L c where
  label s := if s = ∅ ∨ v ∈ s ∧ b ∈ s then none else P.label (insert v (s.erase b))
  label_empty := if_pos (.inl rfl)
  finite_faces := by
    refine ((insert b P.vertexFinset).powerset.finite_toSet).subset fun s hs => ?_
    simp only [mem_ofPred_eq] at hs
    split_ifs at hs with h
    · simp at hs
    · refine Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_insert_iff.2 ?_))
      exact (Finset.subset_insert v _).trans (subset_vertexFinset hs)
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · simp at hs
    · rw [if_neg (not_or.2 ⟨ht.ne_empty, fun h' => h (.inr ⟨hts h'.1, hts h'.2⟩)⟩)]
      exact P.isSome_of_subset hs (Finset.insert_subset_insert v (Finset.erase_subset_erase b hts))
        (Finset.insert_nonempty _ _)
  card_le s x hx := by
    split_ifs at hx with h
    have h1 := P.card_le hx
    by_cases hb : b ∈ s
    · rw [Finset.card_insert_of_notMem fun h' => h (.inr ⟨Finset.mem_of_mem_erase h', hb⟩),
        Finset.card_erase_add_one hb] at h1
      exact h1
    · rw [Finset.erase_eq_of_notMem hb] at h1
      exact (Nat.add_le_add_right (Finset.card_le_card (Finset.subset_insert v s)) c).trans h1
  orient := topOrient (fun s => if s = ∅ ∨ v ∈ s ∧ b ∈ s then none
    else P.label (insert v (s.erase b))) c fun s => P.orient (insert v (s.erase b))
  orient_eq_one := topOrient_eq_one _ _ _

/-- The double of the star has the star. -/
theorem agreeAround_doubleStar (hb : b ∉ P.vertices) : AgreeAround P (P.doubleStar v b) v := by
  have key (s : Finset ℕ) (hs : v ∈ s) : P.label s = (P.doubleStar v b).label s := by
    by_cases hbs : b ∈ s
    · refine Eq.trans ?_ (if_pos (.inr ⟨hs, hbs⟩)).symm
      by_contra h
      exact hb (mem_vertices_of_mem (mem_faces.2 (Option.isSome_iff_ne_none.2 h)) hbs)
    · refine Eq.trans ?_ (if_neg (not_or.2 ⟨Finset.ne_empty_of_mem hs, fun h => hbs h.2⟩)).symm
      rw [Finset.erase_eq_of_notMem hbs, Finset.insert_eq_of_mem hs]
  refine ⟨key, fun s hs ⟨x, hx, hc⟩ => Eq.trans ?_ (if_pos ⟨x, (key s hs).symm.trans hx, hc⟩).symm⟩
  rw [Finset.erase_eq_of_notMem fun h => hb (mem_vertices_of_mem (mem_faces.2 (hx ▸ rfl)) h),
    Finset.insert_eq_of_mem hs]

theorem mem_faces_doubleStar {s : Finset ℕ} : s ∈ (P.doubleStar v b).faces ↔
    (s ≠ ∅ ∧ ¬ (v ∈ s ∧ b ∈ s)) ∧ insert v (s.erase b) ∈ P.faces := by
  rw [← not_or]
  change (if _ then none else P.label (insert v (s.erase b))).isSome ↔ _
  split_ifs with h <;> simp [h, mem_faces]

theorem mem_faces_link_doubleStar (hb : b ∉ P.vertices) (hvb : b ≠ v) {s : Finset ℕ} :
    s ∈ ((P.doubleStar v b).link b).faces ↔ s ∈ (P.link v).faces := by
  rw [mem_faces_link, mem_faces_link, mem_faces_doubleStar]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · rw [Finset.erase_insert h1] at h4
    exact ⟨fun h => h3.2 ⟨Finset.mem_insert_of_mem h, Finset.mem_insert_self _ _⟩, h2, h4⟩
  · have hbs : b ∉ s := fun h => hb (mem_vertices_of_mem h3 (Finset.mem_insert_of_mem h))
    rw [Finset.erase_insert hbs, Finset.mem_insert]
    exact ⟨hbs, h2, ⟨Finset.insert_ne_empty _ _, fun h => h.1.elim hvb.symm h1⟩, h3⟩

/-- If the double of a star has a chart at the vertex, then it has charts everywhere. -/
theorem exists_chart_doubleStar (hb : b ∉ P.vertices) (hvb : b ≠ v) (z : (P.link v).Space)
    {H : Type*} [TopologicalSpace H] {y : (P.doubleStar v b).Space} (hy : y.1 = Pi.single v 1)
    {e : OpenPartialHomeomorph (P.doubleStar v b).Space H} (he : y ∈ e.source)
    (x : (P.doubleStar v b).Space) :
    ∃ d : OpenPartialHomeomorph (P.doubleStar v b).Space H, x ∈ d.source := by
  have hPv : (P.link v).points = ((P.doubleStar v b).link v).points := by
    rw [(agreeAround_doubleStar hb).link_eq]
  have hPb : (P.link v).points = ((P.doubleStar v b).link b).points :=
    (points_eq_of_faces_eq (Set.ext fun s => mem_faces_link_doubleStar hb hvb)).symm
  let F (t : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
    max (1 - 2 * t) 0 • Pi.single v 1 + max (2 * t - 1) 0 • Pi.single b 1 +
      min (2 * t) (2 - 2 * t) • z
  have h1 {t : ℝ} (ht : t ≤ 1 / 2) (z) : F t z = ray v (2 * t) z := by
    simp only [F, ray]
    rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), zero_smul,
      add_zero]
  have h2 {t : ℝ} (ht : 1 / 2 ≤ t) (z) : F t z = ray b (2 - 2 * t) z := by
    simp only [F, ray]
    rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
      zero_smul, zero_add]
    ring_nf
  have hF (p : (P.link v).Space × I) : F p.2 p.1.1 ∈ (P.doubleStar v b).points := by
    rcases le_total (p.2 : ℝ) (1 / 2) with h | h
    · rw [h1 h]
      exact ray_mem_points ⟨p.1.1, hPv ▸ p.1.2⟩ (by linarith [p.2.2.1]) (by linarith)
    · rw [h2 h]
      exact ray_mem_points ⟨p.1.1, hPb ▸ p.1.2⟩ (by linarith [p.2.2.2]) (by linarith)
  have key {a : ℕ} (ha : (P.link v).points = ((P.doubleStar v b).link a).points) (g : I → I)
      (hg : ∀ (t : I) z, F (g t) z = ray a t z) {x : (P.doubleStar v b).Space} (hx : 0 < x.1 a) :
      ∃ p : (P.link v).Space × I, F p.2 p.1.1 = x.1 := by
    by_cases h : x.1 a = 1
    · exact ⟨(z, g 0), (hg 0 _).trans
        ((ray_zero a _).trans (val_eq_single_of_apply_eq_one h).symm)⟩
    · obtain ⟨z', r, -, -, -, rfl⟩ := exists_rayPoint_eq x hx h
      exact ⟨(⟨z'.1, ha.ge z'.2⟩, g r), hg r _⟩
  refine exists_chart_of_suspension (f := fun p => ⟨F p.2 p.1.1, hF p⟩) (z := z) ?_ (fun x => ?_)
    (fun p q => ?_) (e := e) ?_ x
  · refine Continuous.subtype_mk ?_ _
    simp only [F]
    fun_prop
  · suffices h : ∃ p : (P.link v).Space × I, F p.2 p.1.1 = x.1 from h.imp fun p hp => Subtype.ext hp
    rcases (x.2.1 v).lt_or_eq with hx | hx
    · refine key hPv (fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩) (fun t z => ?_) hx
      rw [h1 (by change (t : ℝ) / 2 ≤ _; linarith [t.2.2]), mul_div_cancel₀ _ two_ne_zero]
    rcases (x.2.1 b).lt_or_eq with hx' | hx'
    · refine key hPb (fun t => ⟨1 - t / 2, by linarith [t.2.2], by linarith [t.2.1]⟩)
        (fun t z => ?_) hx'
      rw [h2 (by change _ ≤ 1 - (t : ℝ) / 2; linarith [t.2.2])]
      congr 1
      ring
    refine ⟨(⟨x.1, ?_⟩, ⟨1 / 2, by norm_num, by norm_num⟩), (h1 le_rfl _).trans (by simp [ray])⟩
    obtain ⟨⟨hne, -⟩, hs⟩ := mem_faces_doubleStar.1 x.2.2.2.1
    rw [Finset.erase_eq_of_notMem fun h => (ne_zero_iff_mem_support x b).2 h hx'.symm] at hs
    exact mem_points_of_mem_faces (mem_faces_link.2
      ⟨fun h => (ne_zero_iff_mem_support x v).2 h hx.symm, Finset.nonempty_iff_ne_empty.2 hne, hs⟩)
      x.2.1 (fun _ => eq_zero_of_support_subset x subset_rfl)
      (sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl)
  · rw [Subtype.mk.injEq]
    constructor
    · intro h
      have hv (p : (P.link v).Space × I) : F p.2 p.1.1 v = max (1 - 2 * (p.2 : ℝ)) 0 := by
        simp [F, hvb.symm, apply_eq_zero_of_link p.1]
      have hb (p : (P.link v).Space × I) : F p.2 p.1.1 b = max (2 * (p.2 : ℝ) - 1) 0 := by
        have h0 : p.1.1 b = 0 := apply_eq_zero_of_link
          (⟨p.1.1, hPb ▸ p.1.2⟩ : ((P.doubleStar v b).link b).Space)
        simp [F, hvb, h0]
      have e (t : ℝ) := max_zero_sub_max_neg_zero_eq_self (2 * t - 1)
      simp only [neg_sub] at e
      have hpq : p.2 = q.2 := Subtype.ext (by
        linarith [e p.2, e q.2, (hv p).symm.trans ((congrFun h v).trans (hv q)),
          (hb p).symm.trans ((congrFun h b).trans (hb q))])
      refine ⟨hpq, or_iff_not_imp_left.2 fun h0 => or_iff_not_imp_left.2 fun h1 => Subtype.ext ?_⟩
      rw [← hpq] at h
      refine smul_right_injective _ (lt_min ?_ ?_ : 0 < min (2 * (p.2 : ℝ)) (2 - 2 * p.2)).ne'
        (add_left_cancel h)
      · exact mul_pos two_pos (unitInterval.pos_iff_ne_zero.2 h0)
      · linarith [show (p.2 : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 h1]
    · rintro ⟨h, h' | h' | h'⟩
      · rw [← h, h']
        simp [F]
      · rw [← h, h']
        simp [F]
      · rw [h, h']
  · convert he
    simp [F, hy]

end DefectTQFT.StratifiedComplex
