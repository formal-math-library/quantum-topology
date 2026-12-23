/-
Small generic boxes round the vertices of a surface in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Windows
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The choice of the boxes

A shape whose three forms differ on every direction of an exit, then a small width, then a much
smaller height give boxes round the vertices with the properties of `IsRounding`.

## Main results

* `LowDimensionalTopology.Tower.exists_isRounding_windows`.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The forms are the parts of a product. -/
theorem windowForm_apply (c z : ℂ) :
    windowForm c 0 z = (c * z).re ∧ windowForm c 1 z = (c * z).im ∧
      windowForm c 2 z = -((c * z).re + (c * z).im) := by
  simp [windowForm]

/-- A shape on whose forms finitely many directions have three different values. -/
theorem exists_generic_shape {D : Set ℂ} (hD : D.Finite) (h0 : ∀ d ∈ D, d ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ d ∈ D, Function.Injective fun i => windowForm c i d := by
  classical
  let coef : Fin 3 → ℝ × ℝ := ![(1, -1), (2, 1), (1, 2)]
  let bad : Fin 3 → ℂ → ℝ := fun k d =>
    ((coef k).1 * d.re + (coef k).2 * d.im) / ((coef k).1 * d.im - (coef k).2 * d.re)
  obtain ⟨ε, hε⟩ := ((finite_univ (α := Fin 3)).biUnion fun k _ =>
    hD.image (bad k)).infinite_compl.nonempty
  refine ⟨⟨1, ε⟩, fun h => by simpa using congrArg Complex.re h, fun d hd => ?_⟩
  have key : ∀ k, (coef k).1 * ((⟨1, ε⟩ : ℂ) * d).re + (coef k).2 * ((⟨1, ε⟩ : ℂ) * d).im ≠ 0 := by
    intro k h
    simp only [Complex.mul_re, Complex.mul_im, one_mul] at h
    by_cases hden : (coef k).1 * d.im - (coef k).2 * d.re = 0
    · apply h0 d hd
      have hα : (coef k).1 * d.re + (coef k).2 * d.im = 0 := by linear_combination h + ε * hden
      fin_cases k <;> simp [coef] at hα hden <;> apply Complex.ext <;> simp <;> linarith
    · refine hε (mem_iUnion₂.2 ⟨k, mem_univ _, d, hd, ?_⟩)
      simp only [bad]
      rw [div_eq_iff hden]
      linarith
  obtain ⟨h0', h1', h2'⟩ := windowForm_apply ⟨1, ε⟩ d
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp [coef] at k0 k1 k2
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h0', h1', h2'] at hij ⊢
  all_goals exfalso
  · exact k0 (by simp at hij ⊢; linarith)
  · exact k1 (by simp at hij ⊢; linarith)
  · exact k0 (by simp at hij ⊢; linarith)
  · exact k2 (by simp at hij ⊢; linarith)
  · exact k1 (by simp at hij ⊢; linarith)
  · exact k2 (by simp at hij ⊢; linarith)

/-- What holds near a height holds at all heights within every small enough distance. -/
theorem eventually_forall_abs_sub_le {p : ℝ → Prop} {h : ℝ} (hp : ∀ᶠ s in 𝓝 h, p s) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s, |s - h| ≤ η → p s := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hp
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη s hs
  exact hball (by rw [Real.dist_eq]; linarith [hη.2])

/-- A window of small width lies near the place of its vertex. -/
theorem norm_sub_le_of_mem_window {c : ℂ} (hc : c ≠ 0) {ρ : ℝ} {v : Space3} {z : ℂ}
    (hz : z ∈ window c ρ v) : ‖z - planeProj v‖ ≤ 4 * ρ / ‖c‖ := by
  obtain ⟨h0, h1, h2⟩ := windowForm_apply c (z - planeProj v)
  have := hz 0
  have := hz 1
  have := hz 2
  rw [le_div_iff₀ (norm_pos_iff.2 hc), mul_comm, ← norm_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a0 : |(c * (z - planeProj v)).re| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  have a1 : |(c * (z - planeProj v)).im| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

variable {T : Finset (Finset Space3)}

/-- The middle vertex of a triangle is off the line of the long edge. -/
theorem exitDir_ne_zero {t : Finset Space3} (hind : AffineIndependent ℝ ((↑) : t → Space3))
    (ht : t.card = 3) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3)) : exitDir t ≠ 0 := by
  classical
  obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted ht hinj
  obtain ⟨hl, hm, hh⟩ := middle_eq h₁ h₂
  rw [exitDir, labelPos, hl, hh, hm, sub_ne_zero]
  intro h
  have hmem : m ∈ convexHull ℝ (({b, a} : Finset Space3) : Set Space3) := by
    have hx : atLevel (m 2) (linePos b a (m 2)) = m := by rw [h, atLevel_planeProj]
    rw [← hx, atLevel_linePos (h₁.trans h₂).ne, Finset.coe_insert, Finset.coe_singleton,
      convexHull_pair, segment_eq_image_lineMap]
    refine mem_image_of_mem _ ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have hsub : ({b, a} : Finset Space3) ⊆ {b, m, a} := by intro x; simp; tauto
  have := (hind.convexHull_inter (t₁ := {b, a}) (t₂ := {m}) hsub (by simp)).symm.subset
    ⟨hmem, by simp⟩
  rw [Finset.coe_insert, Finset.coe_singleton, Finset.coe_singleton,
    show ({b, a} : Set Space3) ∩ {m} = ∅ from inter_singleton_eq_empty.2 fun hm' => by
      rcases hm' with rfl | hm'
      · exact lt_irrefl _ h₁
      · rw [mem_singleton_iff.1 hm'] at h₂; exact lt_irrefl _ h₂, convexHull_empty] at this
  exact this

/-- **The boxes.** -/
theorem exists_isRounding_windows (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (h3 : ∀ t ∈ T, t.card = 3)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3)) :
    ∃ c ρ η, IsRounding T c ρ η := by
  classical
  have hvert : ∀ {t : Finset Space3}, t ∈ T → ∀ {x}, x ∈ t → x ∈ vertices T := fun ht _ hx =>
    mem_vertices.2 ⟨_, ht, hx⟩
  have hinj : ∀ {t : Finset Space3}, t ∈ T → InjOn (fun x : Space3 => x 2) (t : Set Space3) :=
    fun ht => hheight.mono fun x hx => hvert ht hx
  obtain ⟨c, hc, hgen⟩ := exists_generic_shape (D := exitDir '' (T : Set (Finset Space3)))
    (T.finite_toSet.image _) (by
      rintro _ ⟨t, ht, rfl⟩
      exact exitDir_ne_zero (hind t ht) (h3 t ht) (hinj ht))
  -- the form of the side of an exit is positive and strictly greatest
  have hside : ∀ t ∈ T, 0 < windowForm c (exitSide c t) (exitDir t) ∧
      ∀ i ≠ exitSide c t, windowForm c i (exitDir t) < windowForm c (exitSide c t) (exitDir t) := by
    intro t ht
    have hlt : ∀ i ≠ exitSide c t,
        windowForm c i (exitDir t) < windowForm c (exitSide c t) (exitDir t) := fun i hi =>
      (windowForm_le_exitSide c t i).lt_of_ne fun h => hi (hgen _ ⟨t, ht, rfl⟩ h)
    refine ⟨?_, hlt⟩
    have h := sum_windowForm c (exitDir t)
    have hsum : ∑ i, windowForm c i (exitDir t) = 0 := by rw [Fin.sum_univ_three]; exact h
    by_contra hle
    push Not at hle
    obtain ⟨i, hi⟩ : ∃ i, i ≠ exitSide c t := exists_ne _
    have := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ => (0 : ℝ))
      (fun j _ => (windowForm_le_exitSide c t j).trans hle)
      ⟨i, Finset.mem_univ i, (hlt i hi).trans_le hle⟩
    simp [hsum] at this
  -- the width
  have hrho : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ t ∈ T, ρ < windowForm c (exitSide c t) (exitDir t)) ∧
      ∀ t ∈ T, ∀ v ∈ vertices T, v ∉ t → ∀ x ∈ convexHull ℝ (t : Set Space3),
        |x 2 - v 2| ≤ ρ → planeProj x ∉ window c ρ v := by
    refine ((T.eventually_all).2 fun t ht => eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (hside t ht).1)).and ((T.eventually_all).2 fun t ht =>
        (vertices T).eventually_all.2 fun v hv => ?_)
    by_cases hvt : v ∈ t
    · exact Eventually.of_forall fun _ h => absurd hvt h
    have hvn : v ∉ convexHull ℝ (t : Set Space3) := fun h => by
      obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
      have := convexHull_inter_faces hind hint hu ht (Finset.singleton_subset_iff.2 hvu)
        subset_rfl ⟨by simp, h⟩
      simp [hvt] at this
    have hopen : IsOpen (convexHull ℝ (t : Set Space3))ᶜ :=
      (t.finite_toSet.isCompact_convexHull ℝ).isClosed.isOpen_compl
    have hcont : Continuous fun q : ℝ × ℂ => atLevel (v 2 + q.1) (planeProj v + q.2) :=
      continuous_atLevel.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds
      (x := ((0 : ℝ), (0 : ℂ))) (hopen.mem_nhds (by simpa using hvn)))
    have hM : 0 < min r (r * ‖c‖ / 4) := lt_min hr (by have := norm_pos_iff.2 hc; positivity)
    filter_upwards [Ioo_mem_nhdsGT hM] with ρ hρ _ x hx hh hw
    refine hball (a := (x 2 - v 2, planeProj x - planeProj v)) ?_ (by simpa using hx)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [dist_zero_right, Real.norm_eq_abs]
    refine ⟨by linarith [hρ.2, min_le_left r (r * ‖c‖ / 4)],
      (norm_sub_le_of_mem_window hc hw).trans_lt ?_⟩
    rw [div_lt_iff₀ (norm_pos_iff.2 hc)]
    linarith [hρ.2, min_le_right r (r * ‖c‖ / 4)]
  obtain ⟨ρ, ⟨hopp, hfar⟩, hρ⟩ := (hrho.and self_mem_nhdsWithin).exists
  -- the exit at the height of the middle vertex
  have hat : ∀ t ∈ T, exitPos c ρ t ((middle t) 2) = planeProj (middle t) +
      (ρ / windowForm c (exitSide c t) (exitDir t)) • exitDir t := by
    intro t ht
    have he : labelPos t ((middle t) 2) = planeProj (middle t) + exitDir t := by simp [exitDir]
    rw [exitPos_apply, he, add_sub_cancel_left, add_assoc, add_right_inj]
    nth_rewrite 1 [← one_smul ℝ (exitDir t)]
    rw [← add_smul]
    congr 1
    field_simp [(hside t ht).1.ne']
    ring
  -- exits at one vertex differ
  have hdiff : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → middle t = middle u →
      exitPos c ρ t ((middle t) 2) ≠ exitPos c ρ u ((middle t) 2) := by
    intro t ht u hu htu hm heq
    obtain ⟨hl, hside'⟩ := hside t ht
    set z := exitPos c ρ t ((middle t) 2) with hz
    have hmem : ∀ w ∈ T, middle w = middle t → z = exitPos c ρ w ((middle t) 2) →
        atLevel ((middle t) 2) z ∈ convexHull ℝ (w : Set Space3) := by
      intro w hw hmw hzw
      rw [← hmw] at hzw ⊢
      obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted (h3 w hw) (hinj hw)
      obtain ⟨hlo, hmid, hhi⟩ := middle_eq h₁ h₂
      have hseg : z ∈ segment ℝ (linePos b m (m 2)) (linePos b a (m 2)) := by
        rw [hzw, hat _ hw, segment_eq_image', linePos_right h₁.ne, hmid]
        refine ⟨ρ / windowForm c (exitSide c _) (exitDir _),
          ⟨div_nonneg hρ.le (hside _ hw).1.le,
            (div_le_one (hside _ hw).1).2 (hopp _ hw).le⟩, ?_⟩
        simp only [exitDir, labelPos, hlo, hmid, hhi]
      rw [hmid, ← mem_sliceSet, sliceSet_lower h₁ h₂ ⟨h₁, le_rfl⟩, segment_symm]
      exact hseg
    have hx := hint t ht u hu ⟨hmem t ht rfl rfl, hmem u hu hm.symm heq⟩
    rw [← Finset.coe_inter] at hx
    have hmt : middle t ∈ t := by
      obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted (h3 t ht) (hinj ht)
      rw [(middle_eq h₁ h₂).2.1]
      simp
    have hcard : (t ∩ u).card ≤ 2 := by
      by_contra h
      have h1 := Finset.eq_of_subset_of_card_le (s := t ∩ u) Finset.inter_subset_left
        (by rw [h3 t ht]; omega)
      have h2 := Finset.eq_of_subset_of_card_le (s := t ∩ u) Finset.inter_subset_right
        (by rw [h3 u hu]; omega)
      exact htu (h1.symm.trans h2)
    have hne : z ≠ planeProj (middle t) := fun h => by
      rw [hz, hat t ht, add_eq_left, smul_eq_zero, div_eq_zero_iff] at h
      rcases h with (h | h) | h
      exacts [hρ.ne' h, hl.ne' h, exitDir_ne_zero (hind t ht) (h3 t ht) (hinj ht) h]
    have hmu : middle t ∈ t ∩ u := by
      refine Finset.mem_inter.2 ⟨hmt, ?_⟩
      obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted (h3 u hu) (hinj hu)
      rw [hm, (middle_eq h₁ h₂).2.1]
      simp
    rcases Nat.lt_or_ge (t ∩ u).card 2 with hlt | hge
    · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hmu, fun y hy =>
        Finset.card_le_one.1 (by omega) y hy _ hmu⟩, Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] at hx
      exact hne (by simpa using congrArg planeProj hx)
    · have hc2 : (t ∩ u).card = 2 := le_antisymm hcard hge
      have hi := (hinj ht).mono (Finset.coe_subset.2 (Finset.inter_subset_left (s₂ := u)))
      have h1 := eq_labelPos_of_mem hc2 hi hx
      have h2 := eq_labelPos_of_mem hc2 hi (subset_convexHull ℝ _ hmu)
      simp only [planeProj_atLevel, atLevel_apply_two] at h1
      exact hne (h1.trans h2.symm)
  have hcl : ∀ {w : ℂ → ℝ} {p : ℝ →ᵃ[ℝ] ℂ}, Continuous w → Continuous fun s => w (p s) :=
    fun hw => hw.comp (AffineMap.continuous_of_finiteDimensional _)
  -- the height
  have heta : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ ρ ∧
      (∀ v ∈ vertices T, ∀ w ∈ vertices T, v ≠ w → 2 * η < |v 2 - w 2|) ∧
      (∀ e ∈ edges T, ∀ v ∈ e, ∀ s, |s - v 2| ≤ η → ∀ i,
        windowForm c i (labelPos e s - planeProj v) < ρ) ∧
      (∀ t ∈ T, ∀ s, |s - (middle t) 2| ≤ η →
        ρ < windowForm c (exitSide c t) (labelPos t s - planeProj (middle t))) ∧
      (∀ t ∈ T, ∀ s, |s - (middle t) 2| ≤ η → ∀ i ≠ exitSide c t,
        windowForm c i (exitPos c ρ t s - planeProj (middle t)) < ρ) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u → middle t = middle u → exitSide c t = exitSide c u →
        ∀ s, |s - (middle t) 2| ≤ η →
          windowForm c (exitSide c t + 1) (exitPos c ρ t s - exitPos c ρ u s) *
            windowForm c (exitSide c t + 1)
              (exitPos c ρ t ((middle t) 2) - exitPos c ρ u ((middle t) 2)) > 0 := by
    refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hρ))).and
      (((vertices T).eventually_all.2 fun v hv => (vertices T).eventually_all.2 fun w hw => ?_).and
      (((edges T).eventually_all.2 fun e he => e.eventually_all.2 fun v hv =>
        eventually_forall_abs_sub_le (eventually_all.2 fun i => ?_)).and
      ((T.eventually_all.2 fun t ht => eventually_forall_abs_sub_le ?_).and
      ((T.eventually_all.2 fun t ht => eventually_forall_abs_sub_le
        (eventually_all.2 fun i => ?_)).and
      (T.eventually_all.2 fun t ht => T.eventually_all.2 fun u hu => ?_)))))
    · rcases eq_or_ne v w with rfl | hne
      · exact Eventually.of_forall fun _ h => absurd rfl h
      have : 0 < |v 2 - w 2| / 2 :=
        half_pos (abs_pos.2 (sub_ne_zero.2 fun h => hne (hheight hv hw h)))
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds this)] with
        η hη _
      linarith
    · obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
      refine (hcl ((windowForm c i).continuous.comp (continuous_id.sub continuous_const))).tendsto
        _ |>.eventually_lt_const ?_
      rw [Function.comp_apply, ← eq_labelPos_of_mem he2 ((hinj ht).mono (Finset.coe_subset.2 het))
        (subset_convexHull ℝ _ hv)]
      simpa using hρ
    · refine (hcl ((windowForm c _).continuous.comp (continuous_id.sub continuous_const))).tendsto
        _ |>.eventually_const_lt ?_
      simpa [exitDir] using hopp t ht
    · by_cases hi : i = exitSide c t
      · exact Eventually.of_forall fun _ h => absurd hi h
      refine ((hcl ((windowForm c i).continuous.comp
        (continuous_id.sub continuous_const))).tendsto _ |>.eventually_lt_const ?_).mono
          fun s hs _ => hs
      simp only [Function.comp_apply, Pi.sub_apply, id_eq, hat t ht, add_sub_cancel_left, map_smul,
        smul_eq_mul]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (hside t ht).1]
      exact mul_lt_mul_of_pos_left ((hside t ht).2 i hi) hρ
    · rcases eq_or_ne t u with rfl | htu
      · exact Eventually.of_forall fun _ h => absurd rfl h
      by_cases hm : middle t = middle u
      swap
      · exact Eventually.of_forall fun _ _ h => absurd h hm
      by_cases hs : exitSide c t = exitSide c u
      swap
      · exact Eventually.of_forall fun _ _ _ h => absurd h hs
      set D := exitPos c ρ t - exitPos c ρ u with hD
      have hD0 : windowForm c (exitSide c t + 1) (D ((middle t) 2)) ≠ 0 := by
        intro h1
        refine hdiff t ht u hu htu hm (sub_eq_zero.1 (?_ : D ((middle t) 2) = 0))
        set w := D ((middle t) 2)
        have h2 : windowForm c (exitSide c t) w = 0 := by
          simp only [w, hD, AffineMap.coe_sub, Pi.sub_apply]
          rw [← sub_sub_sub_cancel_right _ _ (planeProj (middle t)), map_sub,
            windowForm_exitPos (hside t ht).1.ne', hm, hs, windowForm_exitPos (hside u hu).1.ne',
            sub_self]
        obtain ⟨e0, e1, e2⟩ := windowForm_apply c w
        have h3' := sum_windowForm c w
        have hz : (c * w).re = 0 ∧ (c * w).im = 0 := by
          generalize exitSide c t = j at h1 h2
          fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at h1 h2 <;>
            simp only [e0, e1, e2] at h1 h2 h3' <;> constructor <;> linarith
        exact (mul_eq_zero.1 (Complex.ext hz.1 hz.2 : c * w = 0)).resolve_left hc
      refine (eventually_forall_abs_sub_le (((hcl (windowForm c
        (exitSide c t + 1)).continuous (p := D)).mul continuous_const).tendsto _
          |>.eventually_const_lt (mul_self_pos.2 hD0))).mono fun η h _ _ _ s hs' => ?_
      exact h s hs'
  obtain ⟨η, ⟨hηρ, hh, hnear, hopp', hlt, hord⟩, hη⟩ := (heta.and self_mem_nhdsWithin).exists
  exact ⟨c, ρ, η, hc, hρ, hη, hh,
    fun t ht v hv hvt x hx hx' => hfar t ht v hv hvt x hx (hx'.trans hηρ),
    hnear, hopp', hlt, hord⟩

end LowDimensionalTopology.Tower
