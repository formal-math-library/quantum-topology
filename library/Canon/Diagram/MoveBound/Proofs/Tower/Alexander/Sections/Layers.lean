/-
The layering of the sections of a surface outside boxes round its vertices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Layered
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.BoxGap
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Rounding

/-!
# The layering of the sections

The levels are the bottoms and tops of the boxes round the vertices in the order of their heights,
with one level more.  The gap of a box has its moving polygons, and between two boxes the polygons
are the slices.

## Main results

* `LowDimensionalTopology.Tower.exists_sectionLayering`.
-/

open Set Filter Topology Jordan Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {S : Set Space3}

/-- **The layering of the sections.** -/
theorem exists_sectionLayering (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅) (hne : T.Nonempty)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hR : IsRounding T c ρ η) (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) :
    ∃ (N : ℕ) (v : Fin N → Space3) (D : Layering),
      range v = (vertices T : Set Space3) ∧ StrictMono (fun j => v j 2) ∧
      D.size ≤ (T.card + 20) ^ 12 ∧ IsSectionLayering T S c ρ η v D := by
  classical
  -- the vertices by height
  set N := (vertices T).card with hN
  have hNpos : 0 < N := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hS.card_eq t ht]; norm_num : 0 < t.card)
    exact Finset.card_pos.2 ⟨x, mem_vertices.2 ⟨t, ht, hx⟩⟩
  have hcard : ((vertices T).image fun x : Space3 => x 2).card = N :=
    Finset.card_image_of_injOn hheight
  set h := ((vertices T).image fun x : Space3 => x 2).orderEmbOfFin hcard with hh
  have hmem : ∀ j, ∃ x ∈ vertices T, x 2 = h j := fun j =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard j)
  choose v hvT hvh using hmem
  have hvrange : range v = (vertices T : Set Space3) := by
    refine Subset.antisymm (range_subset_iff.2 hvT) fun x hx => ?_
    obtain ⟨j, hj⟩ : x 2 ∈ range h := by
      rw [hh, Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ hx
    exact ⟨j, hheight (hvT j) hx ((hvh j).trans hj)⟩
  have hvmono : StrictMono fun j => v j 2 := fun i j hij => by
    simpa [hvh] using h.strictMono hij
  have hsep : ∀ i j : Fin N, i < j → v i 2 + 2 * η < v j 2 := fun i j hij => by
    have := hR.heights _ (hvT i) _ (hvT j) fun he =>
      (hvmono hij).ne (congrArg (fun x : Space3 => x 2) he)
    rw [abs_of_neg (sub_neg.2 (hvmono hij))] at this
    linarith
  have hη := hR.height_pos
  -- the levels
  let last : Fin N := ⟨N - 1, by omega⟩
  let H : ℕ → ℝ := fun k =>
    if hk : k < N then v ⟨k, hk⟩ 2 else v last 2 + (2 * η + 1) * (k + 1)
  have hH : ∀ j : Fin N, H j = v j 2 := fun j => by simp [H]
  have hHsucc : ∀ k, H k + 2 * η < H (k + 1) := fun k => by
    simp only [H]
    rcases lt_trichotomy (k + 1) N with hk | hk | hk
    · rw [dif_pos (by omega), dif_pos hk]
      exact hsep _ _ (Fin.mk_lt_mk.2 (by omega))
    · rw [dif_pos (by omega), dif_neg (by omega)]
      have : (⟨k, by omega⟩ : Fin N) = last := Fin.ext (by simp [last]; omega)
      rw [this]
      push_cast
      nlinarith [(by positivity : (0 : ℝ) ≤ k)]
    · rw [dif_neg (by omega), dif_neg (by omega)]
      push_cast
      nlinarith
  have hHmono : Monotone H := monotone_nat_of_le_succ fun k => by linarith [hHsucc k]
  let lev : ℕ → ℝ := fun i => if Even i then H (i / 2) - η else H (i / 2) + η
  have hlev0 : ∀ k, lev (2 * k) = H k - η := fun k => by simp [lev]
  have hlev1 : ∀ k, lev (2 * k + 1) = H k + η := fun k => by
    simp [lev, show ¬ Even (2 * k + 1) by simp, show (2 * k + 1) / 2 = k by omega]
  have hlev2 : ∀ k, lev (2 * k + 2) = H (k + 1) - η := fun k => hlev0 (k + 1)
  have hlevmono : StrictMono lev := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
    · rw [hlev0, hlev1]; linarith
    · rw [hlev1, hlev2]; linarith [hHsucc k]
  have hno : ∀ j : Fin N, ∀ x ∈ vertices T, x 2 ∉ Icc (lev (2 * j + 1)) (lev (2 * j + 2)) := by
    intro j x hx hI
    obtain ⟨k, rfl⟩ : x ∈ range v := hvrange ▸ hx
    rw [hlev1, hlev2, ← hH k] at hI
    rcases le_or_gt (k : ℕ) j with hkj | hkj
    · linarith [hI.1, hHmono hkj]
    · linarith [hI.2, hHmono (show (j : ℕ) + 1 ≤ k by omega)]
  -- the gaps
  choose n₁ m₁ p₁ hn₁ hm₁ hp₁ hpar₁ hd₁ hu₁ using fun j : Fin N =>
    exists_plainGap hind hint hS hb hheight hU
      (hlevmono.monotone (Nat.le_succ (2 * j + 1))) (hno j)
  have htopI : ∀ j : Fin N, v j 2 + η ∈ Icc (lev (2 * j + 1)) (lev (2 * j + 2)) := fun j => by
    rw [← hH, ← hlev1]
    exact ⟨le_rfl, hlevmono.monotone (by omega)⟩
  choose n₀ m₀ p₀ hn₀ hm₀ hp₀ hpar₀ hd₀ hfacts using fun j : Fin N =>
    exists_boxGap hind hint hS hb hheight hR hU (hvT j)
      (fun i => hp₁ j i _ (htopI j)) (fun i i' h => hd₁ j i i' h _ (htopI j))
      (hu₁ j _ (htopI j))
  have hI₀ : ∀ j : Fin N,
      Icc (v j 2 - η) (v j 2 + η) = Icc (lev (2 * j)) (lev (2 * j + 1)) := fun j => by
    rw [hlev0, hlev1, hH]
  simp only [hI₀] at hp₀ hd₀ hfacts
  let ι := (Σ j, Fin (n₀ j)) ⊕ (Σ j, Fin (n₁ j))
  let E := (Fintype.equivFin ι).symm
  let g : ι → ℕ := Sum.elim (fun a => 2 * a.1.1) fun a => 2 * a.1.1 + 1
  let mc : ι → ℕ := Sum.elim (fun a => m₀ a.1 a.2) fun a => m₁ a.1 a.2
  let q : ι → ℕ → ℝ →ᵃ[ℝ] ℂ := Sum.elim (fun a => p₀ a.1 a.2) fun a => p₁ a.1 a.2
  let Q : ι → ℝ → Set ℂ := fun e t => Plane.chain (fun l => q e l t) 0 (mc e)
  have hg : ∀ e, g e < 2 * N := by
    rintro (⟨j, _⟩ | ⟨j, _⟩) <;> simp only [g, Sum.elim_inl, Sum.elim_inr] <;> omega
  have hsimple : ∀ e, ∀ t ∈ Icc (lev (g e)) (lev (g e + 1)),
      Plane.IsSimple (mc e) fun l => q e l t := by
    rintro (⟨j, i⟩ | ⟨j, i⟩) t ht
    exacts [hp₀ j i t ht, hp₁ j i t ht]
  have hunion₀ : ∀ (j : Fin N) t z,
      (z ∈ ⋃ i, Plane.chain (fun l => p₀ j i l t) 0 (m₀ j i)) ↔
        ∃ e, g e = 2 * j ∧ z ∈ Q e t := fun j t z => by
    rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => ⟨.inl ⟨j, i⟩, rfl, hi⟩, ?_⟩
    rintro ⟨⟨j', i⟩ | ⟨j', i⟩, he, hz⟩ <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at he
    · obtain rfl : j' = j := Fin.ext (by omega)
      exact ⟨i, hz⟩
    · omega
  have hunion₁ : ∀ (j : Fin N) t z,
      (z ∈ ⋃ i, Plane.chain (fun l => p₁ j i l t) 0 (m₁ j i)) ↔
        ∃ e, g e = 2 * j + 1 ∧ z ∈ Q e t := fun j t z => by
    rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => ⟨.inr ⟨j, i⟩, rfl, hi⟩, ?_⟩
    rintro ⟨⟨j', i⟩ | ⟨j', i⟩, he, hz⟩ <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at he
    · omega
    · obtain rfl : j' = j := Fin.ext (by omega)
      exact ⟨i, hz⟩
  have hbelow : ∀ k ≤ N, ∀ z,
      (∃ e, g e + 1 = 2 * k ∧ z ∈ Q e (lev (2 * k))) ↔ z ∈ sliceSet S (lev (2 * k)) := by
    intro k hk z
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [sliceSet_triangles_eq_empty hU (.inl fun x hx => ?_)]
      · simp
      obtain ⟨i, rfl⟩ : x ∈ range v := hvrange ▸ hx
      rw [hlev0, ← hH i]
      linarith [hHmono (Nat.zero_le i.1)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk0
    rw [← hu₁ ⟨j, by omega⟩ _ (show lev (2 * (j + 1)) ∈ Icc (lev (2 * j + 1)) (lev (2 * j + 2)) from
      ⟨hlevmono.monotone (by omega), le_rfl⟩), hunion₁]
    exact exists_congr fun e => and_congr_left' (by simp only; omega)
  have hWne : ∀ x : Space3, (interior (window c ρ x)).Nonempty := fun x =>
    ⟨_, planeProj_mem_interior_window hR.ne_zero hR.width_pos⟩
  let D : Layering :=
    { gapCount := 2 * N
      level := lev
      strictMono_level := hlevmono
      tubeCount := Fintype.card ι
      gap := fun e => ⟨g (E e), hg _⟩
      cornerCount := fun e => mc (E e)
      corner := fun e => q (E e)
      isSimple := fun e t ht => hsimple (E e) t ht
      parallel := fun e l => by
        rcases E e with ⟨j, i⟩ | ⟨j, i⟩
        exacts [hpar₀ j i l, hpar₁ j i l]
      disjoint := fun e e' hne hgap t ht => by
        have hne' : E e ≠ E e' := E.injective.ne hne
        have hgap' : g (E e) = g (E e') := congrArg Fin.val hgap
        simp only at ht
        generalize E e = a at hne' hgap' ht ⊢
        generalize E e' = b at hne' hgap' ⊢
        rcases a with ⟨j, i⟩ | ⟨j, i⟩ <;> rcases b with ⟨j', i'⟩ | ⟨j', i'⟩ <;>
          simp only [g, Sum.elim_inl, Sum.elim_inr] at hgap' ht
        · obtain rfl : j' = j := Fin.ext (by omega)
          exact hd₀ _ i i' (fun h => hne' (h ▸ rfl)) t ht
        · omega
        · omega
        · obtain rfl : j' = j := Fin.ext (by omega)
          exact hd₁ _ i i' (fun h => hne' (h ▸ rfl)) t ht
      window := fun i => window c ρ (if hi : i / 2 < N then v ⟨i / 2, hi⟩ else v last)
      upperFree := fun i => decide (Even i)
      convex_window := fun i => convex_window
      isCompact_window := fun i => isCompact_window hR.ne_zero
      interior_window_nonempty := fun i => hWne _
      avoid_window := fun e i he => by
        simp only at he
        rcases hEe : E e with ⟨j, k⟩ | ⟨j, k⟩
        · have hge : g (E e) = 2 * j := by rw [hEe]; rfl
          have hi : i = 2 * j ∨ i = 2 * j + 1 := by
            split_ifs at he <;> omega
          have hW : i / 2 < N := by omega
          rw [dif_pos hW, show (⟨i / 2, hW⟩ : Fin N) = j from Fin.ext (by simp; omega)]
          have hmemI : lev i ∈ Icc (lev (2 * j)) (lev (2 * j + 1)) := by
            rcases hi with rfl | rfl
            exacts [⟨le_rfl, hlevmono.monotone (by omega)⟩, ⟨hlevmono.monotone (by omega), le_rfl⟩]
          exact (hfacts j _ hmemI).2.1.mono_left
            fun z hz => mem_iUnion.2 ⟨k, by simpa [q, mc] using hz⟩
        · have hge : g (E e) = 2 * j + 1 := by rw [hEe]; rfl
          exfalso
          split_ifs at he with hev
          · obtain ⟨r, rfl⟩ := of_decide_eq_true hev
            omega
          · simp only [decide_eq_true_eq, Nat.even_iff] at hev
            omega
      eq_off_window := fun i z hz => by
        simp only
        have hE : ∀ {P : ι → Prop}, (∃ e, P (E e)) ↔ ∃ a, P a := fun {P} =>
          E.exists_congr_left.trans (by simp)
        rw [hE (P := fun a => g a = i ∧ z ∈ Q a (lev i)),
          hE (P := fun a => g a + 1 = i ∧ z ∈ Q a (lev i))]
        obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
        · rcases lt_trichotomy k N with hk | rfl | hk
          · rw [dif_pos (by omega), show (⟨2 * k / 2, _⟩ : Fin N) = ⟨k, hk⟩ from Fin.ext (by simp)]
              at hz
            rw [hbelow k hk.le, ← hunion₀ ⟨k, hk⟩]
            exact (hfacts ⟨k, hk⟩ _ ⟨le_rfl, hlevmono.monotone (by simp)⟩).1 z hz
          · rw [hbelow N le_rfl, sliceSet_triangles_eq_empty hU (.inr fun x hx => ?_)]
            · simp only [mem_empty_iff_false, iff_false, not_exists, not_and]
              exact fun a ha => absurd ha (hg a).ne
            obtain ⟨j, rfl⟩ : x ∈ range v := hvrange ▸ hx
            rw [hlev0, ← hH j]
            linarith [hHmono (show (j : ℕ) + 1 ≤ N from j.2), hHsucc (j : ℕ)]
          · exact iff_of_false (fun ⟨a, ha, _⟩ => by have := hg a; omega)
              fun ⟨a, ha, _⟩ => by have := hg a; omega
        · rcases lt_or_ge k N with hk | hk
          · rw [dif_pos (by omega),
              show (⟨(2 * k + 1) / 2, _⟩ : Fin N) = ⟨k, hk⟩ from Fin.ext (by simp; omega)] at hz
            have hk' : ∀ a, (g a + 1 = 2 * k + 1 ∧ z ∈ Q a (lev (2 * k + 1))) ↔
                (g a = 2 * k ∧ z ∈ Q a (lev (2 * k + 1))) := fun a =>
              and_congr_left' (by omega)
            simp only [hk']
            rw [← hunion₀ ⟨k, hk⟩, ← hunion₁ ⟨k, hk⟩,
              hu₁ ⟨k, hk⟩ _ ⟨le_rfl, hlevmono.monotone (by simp)⟩]
            exact ((hfacts ⟨k, hk⟩ _ ⟨hlevmono.monotone (by simp), le_rfl⟩).1 z hz).symm
          · exact iff_of_false (fun ⟨a, ha, _⟩ => by have := hg a; omega)
              fun ⟨a, ha, _⟩ => by have := hg a; omega }
  have hgap : ∀ k t z, z ∈ D.gapUnion k t ↔ ∃ a, g a = k ∧ z ∈ Q a t := fun k t z => by
    simp only [Layering.gapUnion, mem_iUnion, Layering.mem_inGap, exists_prop]
    exact ⟨fun ⟨e, h1, h2⟩ => ⟨E e, h1, h2⟩,
      fun ⟨a, h1, h2⟩ => ⟨E.symm a, by simp [D, h1], by simpa [D, Layering.polygon, Q] using h2⟩⟩
  have hgap₀ : ∀ (j : Fin N) t,
      D.gapUnion (2 * j) t = ⋃ i, Plane.chain (fun l => p₀ j i l t) 0 (m₀ j i) := fun j t =>
    Set.ext fun z => (hgap _ t z).trans (hunion₀ j t z).symm
  refine ⟨N, v, D, hvrange, hvmono, ?_, rfl, fun j => by rw [← hH]; exact hlev0 j,
    fun j => by rw [← hH]; exact hlev1 j, fun j t ht => Set.ext fun z => ?_, fun j t ht => ?_,
    fun j t ht => ?_, fun j t ht => ?_, fun j t ht => ?_, fun j t ht => ?_, fun j t ht => ?_⟩
  · -- the size
    have hN3 : N ≤ T.card * 3 :=
      le_trans (Finset.card_le_card fun a ha => by
          obtain ⟨t, ht, hat⟩ := mem_vertices.1 ha
          exact Finset.mem_biUnion.2 ⟨t, ht, hat⟩)
        (Finset.card_biUnion_le_card_mul T id 3 fun t ht => (hS.card_eq t ht).le)
    have hb₀ : ∀ f : ∀ j, Fin (n₀ j) → ℕ, (∀ j, ∑ i, f j i ≤ 2 * T.card + 9) →
        ∀ f' : ∀ j, Fin (n₁ j) → ℕ, (∀ j, ∑ i, f' j i ≤ T.card) →
        ∑ a, Sum.elim (fun a : Σ j, Fin (n₀ j) => f a.1 a.2)
          (fun a : Σ j, Fin (n₁ j) => f' a.1 a.2) a ≤ N * (3 * T.card + 9) := by
      intro f hf f' hf'
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine (Finset.sum_le_card_nsmul _ _ (3 * T.card + 9) fun j _ => ?_).trans_eq (by simp)
      linarith [hf j, hf' j]
    have htubes : D.tubeCount ≤ N * (3 * T.card + 9) := by
      refine le_trans (le_of_eq ?_) (hb₀ (fun _ _ => 1) (fun j => by simpa using hn₀ j)
        (fun _ _ => 1) fun j => by simpa using hn₁ j)
      simp [D, ι]
    have hcorners : ∑ e, D.cornerCount e ≤ N * (3 * T.card + 9) :=
      (E.sum_comp mc).trans_le (hb₀ m₀ hm₀ m₁ hm₁)
    rw [Layering.size]
    calc D.gapCount + D.tubeCount + ∑ e, D.cornerCount e
        ≤ 2 * N + N * (3 * T.card + 9) + N * (3 * T.card + 9) := by
          have : D.gapCount = 2 * N := rfl
          omega
      _ ≤ (T.card + 20) ^ 3 := by
          have h1 : 2 * N + N * (3 * T.card + 9) + N * (3 * T.card + 9) =
              N * (6 * T.card + 20) := by ring
          rw [h1]
          refine (Nat.mul_le_mul_right _ hN3).trans ?_
          nlinarith [Nat.zero_le (T.card ^ 3), Nat.zero_le (T.card ^ 2)]
      _ ≤ (T.card + 20) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · rw [hgap, ← hunion₁ j t z, hu₁ j t ht]
  · rw [hgap₀]; exact (hfacts j t ht).1
  · rw [hgap₀]; exact (hfacts j t ht).2.1
  · rw [hgap₀]; exact (hfacts j t ht).2.2.1
  · rw [hgap₀]; exact (hfacts j t ht).2.2.2.1
  · intro hodd
    refine (hfacts j t ht).2.2.2.2.1 ?_
    let f : Fin (n₀ j) ↪ Fin D.tubeCount :=
      ⟨fun i => E.symm (.inl ⟨j, i⟩), fun a b h => by cases E.symm.injective h; rfl⟩
    have hset : D.inGap (2 * j) = Finset.univ.map f := by
      ext e
      simp only [Layering.mem_inGap, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun he => ?_, ?_⟩
      · change g (E e) = 2 * j at he
        rcases hEe : E e with ⟨j', i⟩ | ⟨j', i⟩ <;> rw [hEe] at he <;>
          simp only [g, Sum.elim_inl, Sum.elim_inr] at he
        · obtain rfl : j' = j := Fin.ext (by omega)
          exact ⟨i, by show E.symm _ = e; rw [← hEe, Equiv.symm_apply_apply]⟩
        · omega
      · rintro ⟨i, rfl⟩
        show g (E (E.symm _)) = _
        rw [Equiv.apply_symm_apply]
        rfl
    rw [hset, oddInside_map] at hodd
    have hJ : ((fun e => D.polygon e t) ∘ f) =
        fun i => Plane.chain (fun l => p₀ j i l t) 0 (m₀ j i) := funext fun i => by
      show Q (E (E.symm _)) t = _
      rw [Equiv.apply_symm_apply]
      rfl
    rwa [hJ] at hodd
  · intro z hz hzU hzS
    rw [hgap₀] at hzU
    filter_upwards [(hfacts j t ht).2.2.2.2.2 z hz hzU hzS] with a ha h1 h2
    rw [hgap₀]
    exact ha h1 h2

end LowDimensionalTopology.Tower
