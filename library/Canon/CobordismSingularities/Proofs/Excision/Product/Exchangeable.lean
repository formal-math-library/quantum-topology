import Canon.CobordismSingularities.Proofs.Excision.Product.NormalUnique

/-!
# Normal defects of families with exchangeable components

Let the fibre space be split in two and let, in an open set, the points of a family with one label
allow their components to be exchanged, as they do in a product with a fixed factor.  Then near
the family, away from the boundary of the open set, the component of the normal defect in the
first piece depends only on that component and the parameter, and the other one only on the
other component.

## Main definitions

* `CobordismSingularities.Product.IsExchangeable`

## Main results

* `CobordismSingularities.Product.IsExchangeable.exists_radius`
* `CobordismSingularities.Product.IsExchangeable.exists_adapted`
-/

open Set Filter HigherBord Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Product

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {F : Bool → Type} [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a} {Λ : Type*}
  {S R : Set (E × V)} {lam : E × V → Λ}

/-- In `R` the points of `S` with one label allow exchanging their components: the point with
the component in `true` and the parameter of the second and the other component of the first is
in `S`, with the label, when it is in `R`. -/
structure IsExchangeable (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a) (S R : Set (E × V))
    (lam : E × V → Λ) : Prop where
  isOpen : IsOpen R
  eventually_eq : ∀ p ∈ S ∩ R, ∀ᶠ q in 𝓝 p, q ∈ S → lam q = lam p
  exchange_mem : ∀ p ∈ S ∩ R, ∀ p' ∈ S ∩ R, lam p = lam p' →
    (exchange i π true p.1 p'.1, p'.2) ∈ R →
      (exchange i π true p.1 p'.1, p'.2) ∈ S ∧ lam (exchange i π true p.1 p'.1, p'.2) = lam p

omit [FiniteDimensional ℝ E] in
/-- Exchanging in one of two pieces is exchanging back in the other. -/
theorem exchange_false (hs : IsSplitting i π) (y e : E) :
    exchange i π false y e = exchange i π true e y := by
  rw [exchange, exchange, ← sub_eq_zero]
  have h := hs.sum_eq (e - y)
  rw [Fintype.sum_bool] at h
  rw [show y - e = -(e - y) by abel, map_neg, map_neg]
  linear_combination (norm := abel) h

variable {β : E →L[ℝ] E →L[ℝ] ℝ} {W : Set (E × V)} {g : E × V → E}

/-- **The radius of a point.**  For points whose components and those of their feet in one piece
are near those of a point of the family in `R`, the components of the defect in this piece agree
with those at the exchange with this point. -/
theorem IsExchangeable.exists_radius (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W) (hs : IsSplitting i π)
    {βa : ∀ a, F a →L[ℝ] F a →L[ℝ] ℝ} (hβa : ∀ x y, β x y = ∑ a, βa a (π a x) (π a y))
    (hR : IsExchangeable i π S R lam) {p : E × V} (hp : p ∈ S ∩ R) :
    ∃ r > 0, (∀ q ∈ W, (q.1 - g q, q.2) ∈ R → lam (q.1 - g q, q.2) = lam p →
        dist (π true q.1) (π true p.1) < r → dist (π true (q.1 - g q)) (π true p.1) < r →
        dist q.2 p.2 < r →
        π true (g q) = π true (g (exchange i π true p.1 q.1, q.2))) ∧
      ∀ q ∈ W, (q.1 - g q, q.2) ∈ R → lam (q.1 - g q, q.2) = lam p →
        dist (π false q.1) (π false p.1) < r → dist (π false (q.1 - g q)) (π false p.1) < r →
        π false (g q) = π false (g (exchange i π false p.1 q.1, p.2)) := by
  have hex : ∀ y e, exchange i π false y e = exchange i π true e y := exchange_false hs
  have hlam : ∀ᶠ x in 𝓝 p, x ∈ S → x ∈ R ∧ lam x = lam p :=
    ((hR.isOpen.eventually_mem hp.2).and (hR.eventually_eq p hp)).mono fun x hx hxS ↦
      ⟨hx.1, hx.2 hxS⟩
  -- near `p` the foot of a point is in `R` with the label of `p`, and candidates are unique
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((h.eventually_proj_eq hβ hS hs hβa true hp.1).and
      ((h.eventually_proj_eq hβ hS hs hβa false hp.1).and
        ((continuous_fst.tendsto (p, p.1)).eventually ((h.isOpen.eventually_mem (h.subset hp.1)).and
          ((h.tendsto_foot hp.1).eventually hlam))|>.and
        ((continuous_snd.prodMk continuous_fst.snd).continuousAt.eventually_mem
          (hR.isOpen.mem_nhds hp.2)))))
  -- exchanging with components near those of `p` stays near `p`
  have hcont : ∀ a, ∀ᶠ x : F a × (E × V) in 𝓝 (π a p.1, p),
      dist ((x.2.1 + i a (x.1 - π a x.2.1), x.2.2) : E × V) p < ε ∧
      dist (((x.2.1 - g x.2) + i a (x.1 - π a (x.2.1 - g x.2)), x.2.2) : E × V) p < ε := by
    intro a
    have hg : ContinuousAt g p := h.isSmoothAlongFibres.continuousOn.continuousAt
      (h.isOpen.mem_nhds (h.subset hp.1))
    have hf : ContinuousAt (fun x : F a × (E × V) ↦ x.2.1 - g x.2) (π a p.1, p) :=
      continuous_snd.fst.continuousAt.sub (hg.comp_of_eq continuous_snd.continuousAt rfl)
    refine Filter.Eventually.and (ContinuousAt.eventually_mem ?_ (Metric.isOpen_ball.mem_nhds ?_))
      (ContinuousAt.eventually_mem ?_ (Metric.isOpen_ball.mem_nhds ?_))
    · exact (Continuous.prodMk (by fun_prop) continuous_snd.snd).continuousAt
    · simpa using hε
    · exact (hf.add ((i a).continuous.continuousAt.comp
        (continuous_fst.continuousAt.sub ((π a).continuous.continuousAt.comp hf)))).prodMk
          continuous_snd.snd.continuousAt
    · simpa [h.eq_zero p hp.1] using hε
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff.1 (hcont true)
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.eventually_nhds_iff.1 (hcont false)
  -- the exchange with `p` of a point with components near those of `p` is near `p`
  have hnear : ∀ a, ∃ r > 0, ∀ (e : E) (s : V), dist (π a e) (π a p.1) < r → dist s p.2 < r →
      dist ((exchange i π a p.1 e, s) : E × V) p < min (min r₁ r₂) ε := by
    intro a
    have hc : ContinuousAt (fun x : F a × V ↦ ((p.1 + i a (x.1 - π a p.1), x.2) : E × V))
        (π a p.1, p.2) := (Continuous.prodMk (by fun_prop) continuous_snd).continuousAt
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually_mem (Metric.isOpen_ball.mem_nhds (x := _)
        (s := Metric.ball p (min (min r₁ r₂) ε)) (by simpa using lt_min (lt_min hr₁ hr₂) hε)))
    refine ⟨r, hr, fun e s he hs' ↦ ?_⟩
    have := hr' (show dist (π a e, s) (π a p.1, p.2) < r from max_lt he hs')
    simpa [exchange, map_sub] using this
  obtain ⟨r₃, hr₃, hr₃'⟩ := hnear true
  obtain ⟨r₄, hr₄, hr₄'⟩ := hnear false
  refine ⟨min (min r₃ r₄) (min r₁ r₂), lt_min (lt_min hr₃ hr₄) (lt_min hr₁ hr₂),
    fun q hq hqR hql h₁ h₂ h₃ ↦ ?_, fun q hq hqR hql h₁ h₂ ↦ ?_⟩
  all_goals simp only [lt_min_iff] at *
  · -- the piece of the first component
    have hq₀ := hr₃' q.1 q.2 h₁.1.1 h₃.1.1
    set q₀ : E × V := (exchange i π true p.1 q.1, q.2)
    obtain ⟨-, hd⟩ := hr₁' (y := (π true (q.1 - g q), q₀)) (max_lt h₂.2.1 hq₀.1.1)
    have hy : dist (exchange i π true (q₀.1 - g q₀) (q.1 - g q)) p.1 < ε :=
      (le_max_left _ (dist q₀.2 p.2)).trans_lt
        (show dist (exchange i π true (q₀.1 - g q₀) (q.1 - g q), q₀.2) p < ε by
          simpa [exchange, map_sub] using hd)
    obtain ⟨hA, -, ⟨hq₀W, hq₀f⟩, hyR⟩ := hball (y := (q₀,
      exchange i π true (q₀.1 - g q₀) (q.1 - g q))) (max_lt hq₀.2 hy)
    obtain ⟨hfR, hfl⟩ := hq₀f (h.foot_mem q₀ hq₀W)
    obtain ⟨hyS, hyl⟩ := hR.exchange_mem (q₀.1 - g q₀, q₀.2) ⟨h.foot_mem q₀ hq₀W, hfR⟩
      (q.1 - g q, q.2) ⟨h.foot_mem q hq, hqR⟩ (hfl.trans hql.symm) hyR
    refine (hA q hq rfl (proj_exchange hs true p.1 q.1) hyS ?_ ?_).symm
    · have hy : exchange i π true (q.1 - g q) (exchange i π true (q₀.1 - g q₀) (q.1 - g q)) =
          q.1 - g q := by
        simp only [exchange, map_add, map_sub, hs.proj_incl]
        abel
      have hc : ContinuousAt (fun e ↦ ((e, q.2), (exchange i π true (q.1 - g q) e, q.2)))
          (exchange i π true (q₀.1 - g q₀) (q.1 - g q)) := by
        unfold exchange; fun_prop
      filter_upwards [hc.eventually (((hR.isOpen.eventually_mem hyR).and
        (hR.eventually_eq _ ⟨hyS, hyR⟩)).prod_nhds (hR.isOpen.eventually_mem
          (show (exchange i π true (q.1 - g q) _, q.2) ∈ R by rw [hy]; exact hqR)))] with e he heS
      exact (hR.exchange_mem (q.1 - g q, q.2) ⟨h.foot_mem q hq, hqR⟩ (e, q.2) ⟨heS, he.1.1⟩
        (by rw [he.1.2 heS, hyl, hfl, hql]) he.2).1
    · have hy : exchange i π true (exchange i π true (q₀.1 - g q₀) (q.1 - g q)) (q₀.1 - g q₀) =
          q₀.1 - g q₀ := by
        simp only [exchange, map_add, map_sub, hs.proj_incl]
        abel
      have hc : ContinuousAt (fun e ↦ ((e, q.2), (exchange i π true e (q₀.1 - g q₀), q.2)))
          (exchange i π true (q₀.1 - g q₀) (q.1 - g q)) := by
        unfold exchange; fun_prop
      filter_upwards [hc.eventually (((hR.isOpen.eventually_mem hyR).and
        (hR.eventually_eq _ ⟨hyS, hyR⟩)).prod_nhds (hR.isOpen.eventually_mem
          (show (exchange i π true _ (q₀.1 - g q₀), q.2) ∈ R by rw [hy]; exact hfR)))] with e he heS
      exact (hR.exchange_mem (e, q.2) ⟨heS, he.1.1⟩ (q₀.1 - g q₀, q.2)
        ⟨h.foot_mem q₀ hq₀W, hfR⟩ (by rw [he.1.2 heS]; exact hyl) he.2).1
  · -- the other piece
    have hq₀ := hr₄' q.1 p.2 h₁.1.2 (by rw [dist_self]; exact hr₄)
    set q₀ : E × V := (exchange i π false p.1 q.1, p.2)
    obtain ⟨-, hd⟩ := hr₂' (y := (π false (q.1 - g q), q₀)) (max_lt h₂.2.2 hq₀.1.2)
    have hy : dist (exchange i π false (q₀.1 - g q₀) (q.1 - g q)) p.1 < ε :=
      (le_max_left _ (dist q₀.2 p.2)).trans_lt
        (show dist (exchange i π false (q₀.1 - g q₀) (q.1 - g q), q₀.2) p < ε by
          simpa [exchange, map_sub] using hd)
    obtain ⟨-, hB, ⟨hq₀W, hfoot⟩, hyR⟩ := hball (y := (q₀,
      exchange i π false (q₀.1 - g q₀) (q.1 - g q))) (max_lt hq₀.2 hy)
    obtain ⟨hfR, hfl⟩ := hfoot (h.foot_mem q₀ hq₀W)
    simp only [hex] at hB hyR ⊢
    obtain ⟨hyS, hyl⟩ := hR.exchange_mem (q.1 - g q, q.2) ⟨h.foot_mem q hq, hqR⟩
      (q₀.1 - g q₀, q₀.2) ⟨h.foot_mem q₀ hq₀W, hfR⟩ (hql.trans hfl.symm) hyR
    refine (hB q hq rfl ?_ hyS ?_ ?_).symm
    · exact (proj_exchange hs false p.1 q.1)
    · have hy : exchange i π true (exchange i π true (q.1 - g q) (q₀.1 - g q₀)) (q.1 - g q) =
          q.1 - g q := by
        simp only [exchange, map_add, map_sub, hs.proj_incl]
        abel
      have hc : ContinuousAt (fun e ↦ ((e, q₀.2), (exchange i π true e (q.1 - g q), q.2)))
          (exchange i π true (q.1 - g q) (q₀.1 - g q₀)) := by
        unfold exchange; fun_prop
      filter_upwards [hc.eventually (((hR.isOpen.eventually_mem hyR).and
        (hR.eventually_eq _ ⟨hyS, hyR⟩)).prod_nhds (hR.isOpen.eventually_mem
          (show (exchange i π true _ (q.1 - g q), q.2) ∈ R by rw [hy]; exact hqR)))] with e he heS
      exact (hR.exchange_mem (e, q₀.2) ⟨heS, he.1.1⟩ (q.1 - g q, q.2) ⟨h.foot_mem q hq, hqR⟩
        (by rw [he.1.2 heS]; exact hyl) he.2).1
    · have hy : exchange i π true (q₀.1 - g q₀) (exchange i π true (q.1 - g q) (q₀.1 - g q₀)) =
          q₀.1 - g q₀ := by
        simp only [exchange, map_add, map_sub, hs.proj_incl]
        abel
      have hc : ContinuousAt (fun e ↦ ((e, q₀.2), (exchange i π true (q₀.1 - g q₀) e, q₀.2)))
          (exchange i π true (q.1 - g q) (q₀.1 - g q₀)) := by
        unfold exchange; fun_prop
      filter_upwards [hc.eventually (((hR.isOpen.eventually_mem hyR).and
        (hR.eventually_eq _ ⟨hyS, hyR⟩)).prod_nhds (hR.isOpen.eventually_mem
          (show (exchange i π true (q₀.1 - g q₀) _, q₀.2) ∈ R by rw [hy]; exact hfR)))]
        with e he heS
      exact (hR.exchange_mem (q₀.1 - g q₀, q₀.2) ⟨h.foot_mem q₀ hq₀W, hfR⟩ (e, q₀.2)
        ⟨heS, he.1.1⟩ (by rw [he.1.2 heS, hyl, hfl, hql]) he.2).1

/-- **Adapted neighbourhoods.**  Near the family, for points with feet of one label in a set `C`
whose closure meets the family in `R`, the components of the defect in the first piece depend only
on these components and the parameter and those in the other piece only on those components. -/
theorem IsExchangeable.exists_adapted (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W) (hs : IsSplitting i π)
    {βa : ∀ a, F a →L[ℝ] F a →L[ℝ] ℝ} (hβa : ∀ x y, β x y = ∑ a, βa a (π a x) (π a y))
    (hR : IsExchangeable i π S R lam) {C : Set (E × V)} (hC : S ∩ closure C ⊆ R) :
    ∃ W' : Set (E × V), IsOpen W' ∧ S ⊆ W' ∧ W' ⊆ W ∧
      (∀ q ∈ W', (q.1 - g q, q.2) ∈ C → (q.1 - g q, q.2) ∈ R) ∧
      ∀ q ∈ W', ∀ q' ∈ W', (q.1 - g q, q.2) ∈ C → (q'.1 - g q', q'.2) ∈ C →
        lam (q.1 - g q, q.2) = lam (q'.1 - g q', q'.2) →
        (π true q.1 = π true q'.1 → q.2 = q'.2 → π true (g q) = π true (g q')) ∧
          (π false q.1 = π false q'.1 → π false (g q) = π false (g q')) := by
  choose r hr hA hB using fun p : ↥(S ∩ R) ↦ hR.exists_radius hβ hS h hs hβa p.2
  let near : ↥(S ∩ R) → E × V → Prop := fun p q ↦
    (∀ a, dist (π a q.1) (π a p.1.1) < r p / 3 ∧
      dist (π a (q.1 - g q)) (π a p.1.1) < r p / 3) ∧ dist q.2 p.1.2 < r p / 3 ∧
    (q.1 - g q, q.2) ∈ R ∧ lam (q.1 - g q, q.2) = lam p.1
  refine ⟨interior {q | q ∈ W ∧ ((q.1 - g q, q.2) ∈ C → ∃ p, near p q)}, isOpen_interior,
    fun p hp ↦ mem_interior_iff_mem_nhds.2 ?_, fun q hq ↦ (interior_subset hq).1,
    fun q hq hqC ↦ ?_, fun q hq q' hq' hqC hqC' hl ↦ ?_⟩
  · have hf := h.tendsto_foot hp
    by_cases hpR : p ∈ R
    · have hd : ∀ (a : Bool), ∀ᶠ x : E × V in 𝓝 p,
          dist (π a x.1) (π a p.1) < r ⟨p, hp, hpR⟩ / 3 := fun a ↦
        ((π a).continuous.comp continuous_fst).continuousAt.eventually_mem
          (Metric.ball_mem_nhds _ (by linarith [hr ⟨p, hp, hpR⟩]))
      filter_upwards [h.isOpen.mem_nhds (h.subset hp), eventually_all.2 hd,
        hf.eventually (eventually_all.2 hd), continuous_snd.continuousAt.eventually_mem
          (Metric.ball_mem_nhds p.2 (show (0 : ℝ) < r ⟨p, hp, hpR⟩ / 3 by
            linarith [hr ⟨p, hp, hpR⟩])),
        hf.eventually ((hR.isOpen.eventually_mem hpR).and (hR.eventually_eq p ⟨hp, hpR⟩))]
        with q hqW h₁ h₂ h₃ h₄
      exact ⟨hqW, fun _ ↦ ⟨⟨p, hp, hpR⟩, fun a ↦ ⟨h₁ a, h₂ a⟩, h₃, h₄.1,
        h₄.2 (h.foot_mem q hqW)⟩⟩
    · filter_upwards [h.isOpen.mem_nhds (h.subset hp),
        hf.eventually (isClosed_closure.isOpen_compl.eventually_mem
          fun hpC ↦ hpR (hC ⟨hp, hpC⟩))] with q hqW hqC
      exact ⟨hqW, fun h' ↦ absurd (subset_closure h') hqC⟩
  · obtain ⟨p, -, -, hqR, -⟩ := (interior_subset hq).2 hqC
    exact hqR
  -- compare at the point of the larger radius
  suffices key : ∀ q ∈ W, ∀ q' ∈ W, ∀ p p', near p q → near p' q' → r p' ≤ r p →
      lam (q.1 - g q, q.2) = lam (q'.1 - g q', q'.2) →
        (π true q.1 = π true q'.1 → q.2 = q'.2 → π true (g q) = π true (g q')) ∧
          (π false q.1 = π false q'.1 → π false (g q) = π false (g q')) by
    obtain ⟨p, hp⟩ := (interior_subset hq).2 hqC
    obtain ⟨p', hp'⟩ := (interior_subset hq').2 hqC'
    rcases le_total (r p') (r p) with hle | hle
    · exact key q (interior_subset hq).1 q' (interior_subset hq').1 p p' hp hp' hle hl
    · obtain ⟨k₁, k₂⟩ :=
        key q' (interior_subset hq').1 q (interior_subset hq).1 p' p hp' hp hle hl.symm
      exact ⟨fun h₁ h₂ ↦ (k₁ h₁.symm h₂.symm).symm, fun h₁ ↦ (k₂ h₁.symm).symm⟩
  intro q hqW q' hqW' p p' ⟨hd, hd₂, hqR, hql⟩ ⟨hd', _, hqR', _⟩ hle hl
  have hlt : r p / 3 < r p := by linarith [hr p]
  have hfar : ∀ a, π a q.1 = π a q'.1 → dist (π a (q'.1 - g q')) (π a p.1.1) < r p := fun a ha ↦ by
    have h₁ := (hd a).1
    rw [ha] at h₁
    linarith [(hd' a).1, (hd' a).2, dist_triangle (π a (q'.1 - g q')) (π a p'.1.1) (π a p.1.1),
      dist_triangle_left (π a p'.1.1) (π a p.1.1) (π a q'.1)]
  refine ⟨fun hπ hs' ↦ ?_, fun hπ ↦ ?_⟩
  · rw [hA p q hqW hqR hql ((hd true).1.trans hlt) ((hd true).2.trans hlt) (hd₂.trans hlt),
      hA p q' hqW' hqR' (hl.symm.trans hql) (hπ ▸ (hd true).1.trans hlt) (hfar true hπ)
        (hs' ▸ hd₂.trans hlt)]
    simp [exchange, map_sub, hπ, hs']
  · rw [hB p q hqW hqR hql ((hd false).1.trans hlt) ((hd false).2.trans hlt),
      hB p q' hqW' hqR' (hl.symm.trans hql) (hπ ▸ (hd false).1.trans hlt) (hfar false hπ)]
    simp [exchange, map_sub, hπ]

end CobordismSingularities.Product
