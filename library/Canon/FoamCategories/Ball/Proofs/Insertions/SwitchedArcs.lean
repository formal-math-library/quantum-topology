/-
Links with the picture of a given one and other heights, and the switched arcs of a cyclic triangle.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.RimArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Motion

/-!
# Switched arcs

Arcs over a disc with a clean rim have no crossing next to their ends.  So their heights can be
changed to levels that grow with the numbering, unchanged next to the rim: the picture stays and
the switched link has descending arcs there, also where three of the arcs make a cyclic triangle.

## Main definitions

* `Canon.Link.lifted`: the link with the picture of a given one and given heights.

## Main results

* `Canon.Link.IsRimArcs.exists_simpleLength`: no crossing next to the ends.
* `Canon.Link.CyclicArcs.eq_or_crossing`: the crossings of a cyclic triangle.
* `Canon.Link.CyclicArcs.exists_switched`: the switched link and its descending arcs.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {comp : Fin m → Fin L.numComponents}
  {lo hi : Fin m → ℝ}

/-- The link with the picture of `L`, supposed immersed, and the heights `z`. -/
abbrev lifted (L : Link) (z : Fin L.numComponents → ℝ → ℝ) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hper : ∀ i, Periodic (z i) 1) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hinj : ∀ i j s t, L.shadow i s = L.shadow j t → z i s = z j t →
      i = j ∧ ∃ k : ℤ, t = s + k) : Link where
  numComponents := L.numComponents
  curve i s := !₂[(L.shadow i s).1, (L.shadow i s).2, z i s]
  smooth i := contDiff_euclidean.2 fun l => by
    fin_cases l
    exacts [(L.contDiff_shadow_infty i).fst, (L.contDiff_shadow_infty i).snd, hz i]
  periodic i s := by
    have e : L.shadow i (s + 1) = L.shadow i s := by simpa using L.shadow_add_int i s 1
    simp only [e, hper i s]
  deriv_ne_zero i t h0 := by
    have hd : HasDerivAt (fun s => !₂[(L.shadow i s).1, (L.shadow i s).2, z i s]) 0 t := by
      refine h0 ▸ (DifferentiableAt.hasDerivAt ?_)
      exact ((contDiff_euclidean (n := ∞)).2 fun l => by
        fin_cases l
        exacts [(L.contDiff_shadow_infty i).fst, (L.contDiff_shadow_infty i).snd,
          hz i]).differentiable (by simp) t
    have hl := fun l : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hd
    refine himm i t (((hl 0).prodMk (hl 1)).deriv.trans ?_)
    simp
  eq_imp i j s t h := hinj i j s t
    (Prod.ext (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h :)
      (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h :))
    (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h :)

/-- The picture of a lifted link is that of the link. -/
@[simp] theorem shadow_lifted (L : Link) (z : Fin L.numComponents → ℝ → ℝ) (hz hper himm hinj)
    (i : Fin L.numComponents) : (L.lifted z hz hper himm hinj).shadow i = L.shadow i := rfl

/-- A link with the pictures of a link in general position is in general position. -/
theorem IsGeneric.congr_shadow {L' : Link} (hL : L.IsGeneric)
    (e : Fin L'.numComponents ≃ Fin L.numComponents)
    (h : ∀ i, L'.shadow i = L.shadow (e i)) : L'.IsGeneric := by
  have hinj : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  refine ⟨fun i t => h i ▸ hL.immersed _ t, fun p q r hp hq hr h₁ h₂ => ?_,
    fun p q hp hq hne h₁ => ?_⟩
  · rw [h, h] at h₁ h₂
    exact (hL.double (Prod.map e id p) (Prod.map e id q) (Prod.map e id r) hp hq hr h₁ h₂).imp
      (fun w => hinj w) (Or.imp (fun w => hinj w) fun w => hinj w)
  · rw [h, h] at h₁ ⊢
    exact hL.transverse (e p.1, p.2) (e q.1, q.2) hp hq (fun w => hne (hinj (by exact w))) h₁

/-- Arcs over a disc are shorter than a period. -/
theorem IsRimArcs.hi_lt (h : L.IsRimArcs c r comp lo hi) (j : Fin m) : hi j < lo j + 1 := by
  by_contra hge
  have hmem : lo j + 1 ∈ Icc (lo j) (hi j) := ⟨by linarith, not_lt.1 hge⟩
  have := (h.eq_imp j j _ hmem (lo j) (left_mem_Icc.2 (h.lt _).le) (L.periodic _ _)).2
  linarith

/-- **Next to the ends of arcs over a clean rim there are no crossings.** -/
theorem IsRimArcs.exists_simpleLength (h : L.IsRimArcs c r comp lo hi)
    (hrim : L.HasCleanRim c r) : ∃ η > 0, (∀ j, 4 * η < hi j - lo j) ∧
      ∀ j j', ∀ s ∈ Icc (lo j) (hi j), s < lo j + 2 * η ∨ hi j - 2 * η < s →
        ∀ u ∈ Icc (lo j') (hi j'), L.shadow (comp j) s = L.shadow (comp j') u → j = j' ∧ s = u := by
  have key : ∀ j j', ∀ x ∈ ({lo j, hi j} : Set ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (lo j) (hi j), |s - x| ≤ 2 * η → ∀ u ∈ Icc (lo j') (hi j'),
        L.shadow (comp j) s = L.shadow (comp j') u → j = j' ∧ s = u := by
    intro j j' x hx
    have hxI : x ∈ Icc (lo j) (hi j) := by
      rcases hx with rfl | rfl
      exacts [left_mem_Icc.2 (h.lt j).le, right_mem_Icc.2 (h.lt j).le]
    have hloc : ∀ u₀ ∈ Icc (lo j') (hi j'), ∀ᶠ z : ℝ × ℝ in 𝓝 (x, u₀),
        z.1 ∈ Icc (lo j) (hi j) → z.2 ∈ Icc (lo j') (hi j') →
          L.shadow (comp j) z.1 = L.shadow (comp j') z.2 → j = j' ∧ z.1 = z.2 := by
      intro u₀ hu₀
      by_cases he : L.shadow (comp j) x = L.shadow (comp j') u₀
      · obtain ⟨rfl, rfl⟩ := h.eq_imp j j' x hxI u₀ hu₀
          ((hrim _ x (h.rim j x hx)).2 _ _ he)
        have hne := (hrim _ x (h.rim j x hx)).1
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
          ((L.continuous_radialSpeed c (comp j)).continuousAt.eventually
            (isOpen_ne.mem_nhds hne))
        have hinj : InjOn (L.sqDist c (comp j)) (Ioo (x - ε) (x + ε)) := fun s hs u hu e => by
          by_contra hsu
          wlog hlt : s < u generalizing s u
          · exact this u hu s hs e.symm (Ne.symm hsu) ((not_lt.1 hlt).lt_of_ne (Ne.symm hsu))
          obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_eq_zero hlt
            (L.continuous_sqDist c _).continuousOn e
            fun w _ => L.hasDerivAt_sqDist_self c (comp j) w
          refine hball (y := w) ?_ (by linarith)
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hu.2, hw.1, hw.2]
        filter_upwards [(continuous_fst.continuousAt (x := (x, x))).eventually
            (Ioo_mem_nhds (by linarith : x - ε < x) (by linarith : x < x + ε)),
          (continuous_snd.continuousAt (x := (x, x))).eventually
            (Ioo_mem_nhds (by linarith : x - ε < x) (by linarith : x < x + ε))]
          with z h₁ h₂ _ _ e
        exact ⟨rfl, hinj h₁ h₂ (by simp only [sqDist, e])⟩
      · filter_upwards [(((L.contDiff_shadow_infty (comp j)).continuous.comp
            continuous_fst).continuousAt.prodMk ((L.contDiff_shadow_infty
            (comp j')).continuous.comp continuous_snd).continuousAt).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds (x := (L.shadow (comp j) x,
            L.shadow (comp j') u₀)) he)] with z hz _ _ e
        exact absurd e hz
    have hev := (isCompact_Icc (a := lo j') (b := hi j')).eventually_forall_of_forall_eventually
      (P := fun s u => s ∈ Icc (lo j) (hi j) → u ∈ Icc (lo j') (hi j') →
        L.shadow (comp j) s = L.shadow (comp j') u → j = j' ∧ s = u) hloc
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hε))] with η hη s hs hd u hu e
    exact hball (y := s) (by rw [Real.dist_eq]; linarith) u hu hs hu e
  have hlen : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, 4 * η < hi j - lo j := eventually_all.2 fun j => by
    filter_upwards [nhdsWithin_le_nhds
      (gt_mem_nhds (show (0 : ℝ) < (hi j - lo j) / 4 by linarith [h.lt j]))] with η hη
    linarith
  obtain ⟨η, hη, hlen, hk⟩ := (eventually_mem_nhdsWithin.and (hlen.and
    (eventually_all.2 fun j => eventually_all.2 fun j' => (key j j' _ (mem_insert _ _)).and
      (key j j' _ (mem_insert_of_mem _ rfl))))).exists
  refine ⟨η, hη, hlen, fun j j' s hs hor u hu e => ?_⟩
  rcases hor with hs' | hs'
  · exact (hk j j').1 s hs (abs_le.2 ⟨by linarith [hs.1, hη.out], by linarith⟩) u hu e
  · exact (hk j j').2 s hs (abs_le.2 ⟨by linarith, by linarith [hs.2, hη.out]⟩) u hu e

/-- A displacement of arcs over a disc that rests next to their ends continues to one of the
link that rests away from the disc. -/
theorem IsRimArcs.exists_displacement (h : L.IsRimArcs c r comp lo hi) {f : Fin m → ℝ → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hsupp : ∀ j s, s ∉ Ioo (lo j) (hi j) → f j s = 0) :
    ∃ W : Fin L.numComponents → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (W i)) ∧ (∀ i, Periodic (W i) 1) ∧
      (∀ j, ∀ s ∈ Icc (lo j) (hi j), W (comp j) s = f j s) ∧
      ∀ i s, L.shadow i s ∉ roundDisc c r → W i s = 0 := by
  classical
  choose w hw hwper hweq hw0 using fun j => exists_periodic_window (X := ℝ) (F := ℝ) (h.hi_lt j)
    ((hf j).comp contDiff_snd) fun _ s hs => hsupp j s hs
  refine ⟨fun i s => ∑ j ∈ Finset.univ.filter (comp · = i), w j (0, s),
    fun i => ContDiff.sum fun j _ => (hw j).comp (contDiff_const.prodMk contDiff_id),
    fun i s => Finset.sum_congr rfl fun j _ => by simpa using hwper j 0 s 1,
    fun j s hs => ?_, fun i s hout => Finset.sum_eq_zero fun j hj => hw0 j 0 s fun k hk => ?_⟩
  · dsimp only
    rw [Finset.sum_eq_single_of_mem j (by simp) fun l hl hlj => hw0 l 0 s fun k hk => ?_]
    · exact hweq j 0 s hs
    · refine hlj (h.eq_imp l j _ (Ioo_subset_Icc_self hk) s hs ?_).1
      rw [(Finset.mem_filter.1 hl).2, L.curve_add_int]
  · have := h.mem_disc j _ (Ioo_subset_Icc_self hk)
    rw [(Finset.mem_filter.1 hj).2, L.shadow_add_int] at this
    exact hout this

/-- Two points of cyclic arcs over one place are one, or the crossing of one of the three pairs. -/
theorem CyclicArcs.eq_or_crossing (A : L.CyclicArcs c r m) {j j' : Fin m} {s u : ℝ}
    (hs : s ∈ Icc (A.lo j) (A.hi j)) (hu : u ∈ Icc (A.lo j') (A.hi j'))
    (he : L.shadow (A.comp j) s = L.shadow (A.comp j') u) :
    (j = j' ∧ s = u) ∨ ∃ v,
      (j = A.side v ∧ j' = A.side (v + 1) ∧ L.curve (A.comp j) s 2 < L.curve (A.comp j') u 2) ∨
      (j' = A.side v ∧ j = A.side (v + 1) ∧ L.curve (A.comp j') u 2 < L.curve (A.comp j) s 2) := by
  rcases lt_trichotomy (L.curve (A.comp j) s 2) (L.curve (A.comp j') u 2) with hz | hz | hz
  · obtain ⟨v, h₁, h₂⟩ := A.lower_before j j' s hs u hu he hz
    exact .inr ⟨v, .inl ⟨h₁, h₂, hz⟩⟩
  · refine .inl (A.isRimArcs.eq_imp j j' s hs u hu ?_)
    ext l
    fin_cases l
    exacts [congrArg Prod.fst he, congrArg Prod.snd he, hz]
  · obtain ⟨v, h₁, h₂⟩ := A.lower_before j' j u hu s hs he.symm hz
    exact .inr ⟨v, .inr ⟨h₁, h₂, hz⟩⟩

/-- **A cyclic triangle switches to descending arcs**: some link with the same picture has the
same arcs, descending in their numbering. -/
theorem CyclicArcs.exists_switched (hL : L.IsGeneric) (A : L.CyclicArcs c r m) :
    ∃ (z : Fin L.numComponents → ℝ → ℝ) (hz : ∀ i, ContDiff ℝ ∞ (z i))
      (hper : ∀ i, Periodic (z i) 1)
      (hinj : ∀ i j s t, L.shadow i s = L.shadow j t → z i s = z j t → i = j ∧ ∃ k : ℤ, t = s + k)
      (A' : (L.lifted z hz hper hL.immersed hinj).DescendingArcs c r m),
      A'.comp = A.comp ∧ A'.lo = A.lo ∧ A'.hi = A.hi := by
  have h := A.isRimArcs
  obtain ⟨η, hη, hlen, hsimple⟩ := h.exists_simpleLength A.rim
  have hcur : ∀ i, ContDiff ℝ ∞ fun t => L.curve i t 2 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.smooth i)
  obtain ⟨W, hW, hWper, hWeq, hW0⟩ := h.exists_displacement
    (f := fun j s => endsWeight (A.lo j) (A.hi j) η s *
      ((j : ℕ) - L.curve (A.comp j) s 2))
    (fun j => (contDiff_endsWeight _ _ _).mul (contDiff_const.sub (hcur _)))
    fun j s hs => by
      rw [endsWeight_eq_zero hη, zero_mul]
      rcases not_and_or.1 hs with h' | h' <;> [left; right] <;> linarith
  have hlevel : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u → (j = j' ∧ s = u) ∨
        L.curve (A.comp j) s 2 + W (A.comp j) s = (j : ℕ) ∧ j ≠ j' := by
    intro j j' s hs u hu he
    rcases A.eq_or_crossing hs hu he with h' | ⟨v, hv⟩
    · exact .inl h'
    have hne : j ≠ j' := fun e => by
      rcases hv with ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩ <;> subst e <;>
        exact absurd (A.side_injective (e₁.symm.trans e₂))
          ((by decide : ∀ v : Fin 3, v ≠ v + 1) v)
    refine .inr ⟨?_, hne⟩
    have hmid : A.lo j + 2 * η ≤ s ∧ s ≤ A.hi j - 2 * η := by
      constructor <;> by_contra hn
      exacts [hne (hsimple j j' s hs (.inl (not_le.1 hn)) u hu he).1,
        hne (hsimple j j' s hs (.inr (not_le.1 hn)) u hu he).1]
    rw [hWeq j s hs, endsWeight_eq_one hη hmid.1 hmid.2]
    ring
  have hinj : ∀ i i' s t, L.shadow i s = L.shadow i' t →
      L.curve i s 2 + W i s = L.curve i' t 2 + W i' t → i = i' ∧ ∃ k : ℤ, t = s + k := by
    intro i i' s t he hz
    by_cases hd : L.shadow i s ∈ roundDisc c r
    · obtain ⟨j, k, rfl, hk⟩ := h.cover i s (A.leaves i) hd
      obtain ⟨j', k', rfl, hk'⟩ := h.cover i' t (A.leaves i') (he ▸ hd)
      have hWk : ∀ i (s : ℝ) (k : ℤ), L.curve i (s + k) 2 + W i (s + k) = L.curve i s 2 + W i s :=
        fun i s k => by simp only [L.curve_add_int, by simpa using (hWper i).int_mul k s]
      rcases hlevel j j' _ hk _ hk' (by simpa only [L.shadow_add_int] using he) with
        ⟨rfl, e⟩ | ⟨hj, hne⟩
      · exact ⟨rfl, k - k', by push_cast; linarith⟩
      rcases hlevel j' j _ hk' _ hk (by simpa only [L.shadow_add_int] using he.symm) with
        ⟨rfl, -⟩ | ⟨hj', -⟩
      · exact absurd rfl hne
      · rw [hWk] at hj hj'
        exact absurd (Fin.ext (Nat.cast_injective (R := ℝ) (hj.symm.trans (hz.trans hj')))) hne
    · refine L.eq_imp i i' s t ?_
      rw [hW0 i s hd, hW0 i' t (he ▸ hd), add_zero, add_zero] at hz
      ext l
      fin_cases l
      exacts [congrArg Prod.fst he, congrArg Prod.snd he, hz]
  refine ⟨fun i s => L.curve i s 2 + W i s, fun i => (hcur i).add (hW i),
    fun i s => by simp only [hWper i s, L.periodic i s], hinj, ?_⟩
  set L' := L.lifted (fun i s => L.curve i s 2 + W i s) _ _ hL.immersed hinj
  have h' : L'.IsRimArcs c r A.comp A.lo A.hi :=
    ⟨h.lt, h.rim, h.mem_disc, fun j j' s hs u hu e => by
      rcases hlevel j j' s hs u hu (Prod.ext
          (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e :)
          (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e :)) with h₁ | ⟨hj, hne⟩
      · exact h₁
      rcases hlevel j' j u hu s hs (Prod.ext
          (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e.symm :)
          (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e.symm :)) with h₁ | ⟨hj', -⟩
      · exact absurd h₁.1.symm hne
      · exact absurd (Fin.ext (Nat.cast_injective (R := ℝ) (hj.symm.trans
          ((congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e :).trans hj')))) hne,
      h.cover⟩
  obtain ⟨A', e₁, e₂, e₃⟩ := h'.exists_descendingArcs_sorted A.radius_pos
    (fun i s hs => ⟨(A.rim i s hs).1, fun l t e => by
      obtain ⟨rfl, k, rfl⟩ := L.eq_imp i l s t ((A.rim i s hs).2 l t e)
      exact (L'.curve_add_int _ _ _).symm⟩)
    A.leaves (fun j => (j : ℕ)) (fun _ => 1) (fun _ => .inl rfl)
    (fun j j' s hs u hu e hz => .inl (by
      rcases hlevel j j' s hs u hu e with ⟨rfl, rfl⟩ | ⟨hj, hne⟩
      · exact absurd hz (lt_irrefl _)
      rcases hlevel j' j u hu s hs e.symm with ⟨rfl, -⟩ | ⟨hj', -⟩
      · exact absurd rfl hne
      have hz' : L.curve (A.comp j) s 2 + W (A.comp j) s <
          L.curve (A.comp j') u 2 + W (A.comp j') u := hz
      rw [hj, hj'] at hz'
      exact Nat.cast_lt.1 hz'))
    fun j s _ => .inl (hL.immersed _ _)
  have hσ : Tuple.sort (fun j : Fin m => (j : ℕ)) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.2 fun _ _ hab => hab
  exact ⟨A', e₁.trans (funext fun j => by show A.comp _ = _; rw [hσ]; rfl),
    e₂.trans (funext fun j => by show A.lo _ = _; rw [hσ]; rfl),
    e₃.trans (funext fun j => by show A.hi _ = _; rw [hσ]; rfl)⟩

end Canon.Link

end
