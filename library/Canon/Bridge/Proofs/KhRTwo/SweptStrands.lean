/-
Strands of crossings along isotopies of the plane.
-/
import Canon.Bridge.Proofs.KhRTwo.Over

/-!
# Crossings and arcs along isotopies of the plane

While the pictures of a family of links are in general position and their crossings move
continuously, so do the strands at the crossings.  Hence a path in the pictures stays on one
crossing or on one arc.

## Main results

* `KhRTwo.eventually_strand`: the strands move continuously.
* `KhRTwo.crossingPoint_eq_of_path`: paths of crossings.
* `KhRTwo.exists_isOver_of_path`: paths that meet no crossing.
-/

noncomputable section

open Filter Set Topology
open Canon (SameParam)
open Canon.LinkHomology (MarkedPoint)

namespace KhRTwo

section Drawing

variable {D : Canon.LinkDiagram} {L : Canon.Link}

/-- Whole turns do not change the point of a component. -/
theorem curve_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    L.curve p.1 p.2 = L.curve q.1 q.2 := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl, k, rfl⟩ : i = j ∧ ∃ k : ℤ, t = s + k := h
  exact (curve_add_int L i s k).symm

/-- Two points of the link over a crossing are its strands, the higher one first. -/
theorem sameParam_strand (V : D.Drawing L) {c : Fin D.numCrossings}
    {p q : Fin L.numComponents × ℝ} (hp : L.shadow p.1 p.2 = V.crossingPoint c)
    (hq : L.shadow q.1 q.2 = V.crossingPoint c) (hne : L.curve p.1 p.2 ≠ L.curve q.1 q.2)
    (hz : L.curve q.1 q.2 2 ≤ L.curve p.1 p.2 2) :
    SameParam (V.strand (c, true)) p ∧ SameParam (V.strand (c, false)) q := by
  have key : ∀ p q : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = V.crossingPoint c →
      L.shadow q.1 q.2 = V.crossingPoint c → L.curve p.1 p.2 ≠ L.curve q.1 q.2 →
        ∃ b, SameParam (V.strand (c, b)) p := fun p q hp hq hne => by
    obtain ⟨⟨d, b⟩, hx⟩ := (isDoublePoint_iff_strand V).1
      (isDoublePoint_iff_exists_ne.2 ⟨q.1, q.2, hq.trans hp.symm, hne.symm⟩)
    obtain rfl : d = c := crossingPoint_injective V ((shadow_strand V (d, b)).symm.trans
      ((congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) (curve_eq_of_sameParam hx)).trans hp))
    exact ⟨b, hx⟩
  obtain ⟨b, hb⟩ := key p q hp hq hne
  obtain ⟨b', hb'⟩ := key q p hq hp hne.symm
  have h := V.higher c
  rw [← curve_eq_of_sameParam hb, ← curve_eq_of_sameParam hb'] at hz hne
  cases b <;> cases b'
  exacts [absurd rfl hne, absurd hz h.not_ge, ⟨hb, hb'⟩, absurd rfl hne]

end Drawing

variable {L₀ L₁ L L' : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b τ₀ : ℝ}
  (γ : T.Sweep a b L L')

/-- The coordinates of a component have the coordinates of its velocity as derivatives. -/
theorem hasDerivAt_coord (K : Canon.Link) (i : Fin K.numComponents) (s : ℝ) (m : Fin 3) :
    HasDerivAt (fun u => K.curve i u m) (deriv (K.curve i) s m) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt s
    ((K.smooth i).differentiable (by simp) s).hasDerivAt

section Limits

variable {F : Filter ℝ} (hF : F ≤ 𝓝[Icc a b] τ₀) {s t : ℝ → ℝ} {s₀ : ℝ} (hs : Tendsto s F (𝓝 s₀))
include hF hs

/-- Times and parameters tend to a time and a parameter together. -/
theorem tendsto_pair :
    Tendsto (fun τ => (τ, s τ)) F (𝓝[Icc a b ×ˢ (univ : Set ℝ)] (τ₀, s₀)) := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  exact (tendsto_id'.2 hF).prodMk hs

variable (hτ₀ : τ₀ ∈ Icc a b) (i : Fin L.numComponents)
include hτ₀

/-- Points of the moving curves have limits. -/
theorem tendsto_curve (m : Fin 3) : Tendsto (fun τ => (γ.link τ).curve (γ.component τ i) (s τ) m) F
    (𝓝 ((γ.link τ₀).curve (γ.component τ₀ i) s₀ m)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.tendsto _).comp
    ((γ.continuousOn i (τ₀, s₀) ⟨hτ₀, mem_univ _⟩).tendsto.comp (tendsto_pair hF hs))

/-- So do their shadows. -/
theorem tendsto_shadow : Tendsto (fun τ => (γ.link τ).shadow (γ.component τ i) (s τ)) F
    (𝓝 ((γ.link τ₀).shadow (γ.component τ₀ i) s₀)) :=
  (tendsto_curve γ hF hs hτ₀ i 0).prodMk_nhds (tendsto_curve γ hF hs hτ₀ i 1)

/-- **Double points do not collapse** while the picture is in general position. -/
theorem not_collapse [F.NeBot] (hgen : (γ.link τ₀).IsGeneric) (ht : Tendsto t F (𝓝 s₀))
    (hne : ∀ᶠ τ in F, s τ ≠ t τ) (heq : ∀ᶠ τ in F, (γ.link τ).shadow (γ.component τ i) (s τ) =
      (γ.link τ).shadow (γ.component τ i) (t τ)) : False := by
  have key : ∀ m : Fin 3, m ≠ 2 → deriv ((γ.link τ₀).curve (γ.component τ₀ i)) s₀ m = 0 := by
    intro m hm
    have hex : ∀ τ, ∃ ξ, (s τ ≠ t τ → (γ.link τ).shadow (γ.component τ i) (s τ) =
        (γ.link τ).shadow (γ.component τ i) (t τ) →
          deriv ((γ.link τ).curve (γ.component τ i)) ξ m = 0) ∧ ξ ∈ uIcc (s τ) (t τ) := by
      intro τ
      by_cases h : s τ ≠ t τ ∧ (γ.link τ).shadow (γ.component τ i) (s τ) =
          (γ.link τ).shadow (γ.component τ i) (t τ)
      swap
      · exact ⟨s τ, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h, left_mem_uIcc⟩
      have hc : (γ.link τ).curve (γ.component τ i) (s τ) m =
          (γ.link τ).curve (γ.component τ i) (t τ) m := by
        obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 h.2
        fin_cases m
        exacts [h₀, h₁, absurd rfl hm]
      have hcont : ∀ S, ContinuousOn (fun u => (γ.link τ).curve (γ.component τ i) u m) S :=
        fun S u _ => (hasDerivAt_coord _ _ u m).continuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne h.1 with hlt | hlt
      · obtain ⟨ξ, hξ, h0⟩ := exists_deriv_eq_zero hlt (hcont _) hc
        exact ⟨ξ, fun _ _ => (hasDerivAt_coord _ _ ξ m).deriv.symm.trans h0,
          Icc_subset_uIcc (Ioo_subset_Icc_self hξ)⟩
      · obtain ⟨ξ, hξ, h0⟩ := exists_deriv_eq_zero hlt (hcont _) hc.symm
        exact ⟨ξ, fun _ _ => (hasDerivAt_coord _ _ ξ m).deriv.symm.trans h0,
          Icc_subset_uIcc' (Ioo_subset_Icc_self hξ)⟩
    choose ξ hξ hξm using hex
    have hlim : Tendsto ξ F (𝓝 s₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun τ => min (s τ) (t τ))
        (h := fun τ => max (s τ) (t τ)) ?_ ?_ (fun τ => (hξm τ).1) fun τ => (hξm τ).2
      · simpa using hs.min ht
      · simpa using hs.max ht
    refine tendsto_nhds_unique_of_eventuallyEq
      (((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.tendsto _).comp
        ((γ.continuousOn_deriv i (τ₀, s₀) ⟨hτ₀, mem_univ _⟩).tendsto.comp (tendsto_pair hF hlim)))
      tendsto_const_nhds ?_
    filter_upwards [hne, heq] with τ h₁ h₂
    exact hξ τ h₁ h₂
  refine hgen.immersed (γ.component τ₀ i) s₀ ?_
  rw [show deriv ((γ.link τ₀).shadow (γ.component τ₀ i)) s₀ = _ from
    ((hasDerivAt_coord _ _ s₀ 0).prodMk (hasDerivAt_coord _ _ s₀ 1)).deriv, key 0 (by decide),
    key 1 (by decide)]
  rfl

end Limits

variable {γ} {D : Canon.LinkDiagram} {W : ∀ τ, D.Drawing (γ.link τ)}
  (hW : ∀ c, ContinuousOn (fun τ => (W τ).crossingPoint c) (Icc a b)) (hτ₀ : τ₀ ∈ Icc a b)
include hW hτ₀

/-- Limits of the strands at a crossing are its strands. -/
theorem sameParam_of_tendsto {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[Icc a b] τ₀)
    {x : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s : ℝ → ℝ} {s₀ : ℝ}
    (hs : ∀ᶠ τ in (𝒰 : Filter ℝ), SameParam ((W τ).strand x) (γ.component τ i, s τ))
    (hlim : Tendsto s 𝒰 (𝓝 s₀)) : SameParam ((W τ₀).strand x) (γ.component τ₀ i, s₀) := by
  obtain ⟨c, v⟩ := x
  -- the other strand has a limit, too
  obtain ⟨j, hj⟩ := 𝒰.eventually_exists_iff.1 (Eventually.of_forall fun τ =>
    ⟨(γ.component τ).symm ((W τ).strand (c, !v)).1, (Equiv.apply_symm_apply _ _).symm⟩ :
      ∀ᶠ τ in (𝒰 : Filter ℝ), ∃ j, ((W τ).strand (c, !v)).1 = γ.component τ j)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc (0 : ℝ) 1)
    (𝒰.map fun τ => ((W τ).strand (c, !v)).2) (Ultrafilter.mem_map.2 (Filter.univ_mem' fun τ =>
      Ico_subset_Icc_self (((W τ).mem_range _).1 ⟨_, rfl⟩).1))
  replace ht₀ : Tendsto (fun τ => ((W τ).strand (c, !v)).2) 𝒰 (𝓝 t₀) := ht₀
  have hp : ∀ᶠ τ in (𝒰 : Filter ℝ), (γ.link τ).curve (γ.component τ i) (s τ) =
      (γ.link τ).curve ((W τ).strand (c, v)).1 ((W τ).strand (c, v)).2 :=
    hs.mono fun τ h => (curve_eq_of_sameParam h).symm
  have hq : ∀ᶠ τ in (𝒰 : Filter ℝ), (γ.link τ).curve (γ.component τ j)
      ((W τ).strand (c, !v)).2 =
        (γ.link τ).curve ((W τ).strand (c, !v)).1 ((W τ).strand (c, !v)).2 :=
    hj.mono fun τ h => by rw [h]
  have hover : ∀ {u i s s₀}, (∀ᶠ τ in (𝒰 : Filter ℝ), (γ.link τ).curve (γ.component τ i) (s τ) =
      (γ.link τ).curve ((W τ).strand (c, u)).1 ((W τ).strand (c, u)).2) → Tendsto s 𝒰 (𝓝 s₀) →
        (γ.link τ₀).shadow (γ.component τ₀ i) s₀ = (W τ₀).crossingPoint c := fun {u _ _ _} h hl =>
    tendsto_nhds_unique (tendsto_shadow γ h𝒰 hl hτ₀ _) (((hW c τ₀ hτ₀).tendsto.mono_left h𝒰).congr'
      (h.mono fun τ hτ => (shadow_strand (W τ) (c, u)).symm.trans
        (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hτ.symm)))
  have hne : (γ.link τ₀).curve (γ.component τ₀ i) s₀ ≠
      (γ.link τ₀).curve (γ.component τ₀ j) t₀ := fun h => by
    obtain ⟨hij, k, rfl⟩ := (γ.link τ₀).eq_imp _ _ _ _ h
    obtain rfl := (γ.component τ₀).injective hij
    refine not_collapse γ h𝒰 hlim hτ₀ i (W τ₀).generic
      (t := fun τ => ((W τ).strand (c, !v)).2 - k) ?_ ?_ ?_
    · simpa using ht₀.sub_const (k : ℝ)
    · filter_upwards [hp, hq] with τ h₁ h₂ h₃
      rw [h₃, ← curve_add_int _ _ _ k, sub_add_cancel, h₂] at h₁
      have := (W τ).higher c
      cases v
      exacts [this.ne (congrArg (fun x => x 2) h₁).symm, this.ne (congrArg (fun x => x 2) h₁)]
    · filter_upwards [hp, hq] with τ h₁ h₂
      rw [← shadow_add_int _ _ (_ - _) k, sub_add_cancel]
      exact (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) h₁).trans
        ((shadow_strand (W τ) (c, v)).trans ((shadow_strand (W τ) (c, !v)).symm.trans
          (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) h₂.symm)))
  have hz := (tendsto_curve γ h𝒰 hlim hτ₀ i 2).congr' (hp.mono fun τ h => by rw [h])
  have hz' := (tendsto_curve γ h𝒰 ht₀ hτ₀ j 2).congr' (hq.mono fun τ h => by rw [h])
  cases v
  · exact (sameParam_strand (W τ₀) (p := (_, _)) (q := (_, _)) (hover hq ht₀) (hover hp hlim)
      hne.symm (le_of_tendsto_of_tendsto' hz hz' fun τ => ((W τ).higher c).le)).2
  · exact (sameParam_strand (W τ₀) (p := (_, _)) (q := (_, _)) (hover hp hlim) (hover hq ht₀) hne
      (le_of_tendsto_of_tendsto' hz' hz fun τ => ((W τ).higher c).le)).1

/-- **The strands of the crossings move continuously** when the crossings do. -/
theorem eventually_strand {x : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s₀ : ℝ}
    (h : SameParam ((W τ₀).strand x) (γ.component τ₀ i, s₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∃ s, |s - s₀| < ε ∧
      SameParam ((W τ).strand x) (γ.component τ i, s) := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  obtain ⟨j, hj⟩ := 𝒰.eventually_exists_iff.1 (Eventually.of_forall fun τ =>
    ⟨(γ.component τ).symm ((W τ).strand x).1, (Equiv.apply_symm_apply _ _).symm⟩ :
      ∀ᶠ τ in (𝒰 : Filter ℝ), ∃ j, ((W τ).strand x).1 = γ.component τ j)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc (0 : ℝ) 1)
    (𝒰.map fun τ => ((W τ).strand x).2) (Ultrafilter.mem_map.2 (Filter.univ_mem' fun τ =>
      Ico_subset_Icc_self (((W τ).mem_range _).1 ⟨_, rfl⟩).1))
  have hx := sameParam_of_tendsto hW hτ₀ h𝒰 (x := x) (i := j)
    (hj.mono fun τ h => ⟨h, 0, by simp⟩) ht₀
  obtain ⟨hij, k, rfl : t₀ = s₀ + k⟩ := (γ.link τ₀).eq_imp _ _ _ _
    ((curve_eq_of_sameParam h).symm.trans (curve_eq_of_sameParam hx))
  obtain rfl := (γ.component τ₀).injective hij
  filter_upwards [hj, Metric.tendsto_nhds.1 ht₀ ε hε] with τ h₂ h₃
  refine ⟨((W τ).strand x).2 - k, ?_, h₂, -k, by push_cast; ring⟩
  rw [Real.dist_eq] at h₃
  rwa [sub_sub, add_comm]

/-- **The marked point at a moving place is kept** while the place meets no crossing. -/
theorem eventually_pointAt {φ : Fin D.numFreeCircles → Fin L.numComponents}
    (hφ : ∀ k, ∀ τ ∈ Icc a b, ((W τ).freeCircle k).1 = γ.component τ (φ k)) {F : Filter ℝ}
    (hF : F ≤ 𝓝[Icc a b] τ₀) {i : Fin L.numComponents} {s : ℝ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s F (𝓝 s₀)) (hd : ¬(γ.link τ₀).IsDoublePoint (γ.component τ₀ i, s₀)) :
    ∀ᶠ τ in F, pointAt ⟨γ.link τ, D, W τ⟩ (γ.component τ i) (s τ) =
      pointAt ⟨γ.link τ₀, D, W τ₀⟩ (γ.component τ₀ i) s₀ := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 hle => ?_
  have h𝒰 := hle.trans hF
  replace hs := hs.mono_left hle
  have hcases : ∀ᶠ τ in (𝒰 : Filter ℝ), (∃ k : Fin D.numFreeCircles,
      ((W τ).freeCircle k).1 = γ.component τ i) ∨ ∃ x : Fin D.numCrossings × Bool,
        IsLast (Z := ⟨γ.link τ, D, W τ⟩) x (γ.component τ i) (s τ) := Eventually.of_forall fun τ =>
    exists_freeCircle_or_isLast (Z := ⟨γ.link τ, D, W τ⟩) _ _
  rcases 𝒰.eventually_or.1 hcases with h | h
  · obtain ⟨k, hk⟩ := 𝒰.eventually_exists_iff.1 h
    filter_upwards [hk, h𝒰 self_mem_nhdsWithin] with τ h₂ h₃
    obtain rfl := (γ.component τ).injective ((hφ k τ h₃).symm.trans h₂)
    rw [← hφ k τ h₃, ← hφ k τ₀ hτ₀]
    exact (pointAt_freeCircle (Z := ⟨γ.link τ, D, W τ⟩) k _).trans
      (pointAt_freeCircle (Z := ⟨γ.link τ₀, D, W τ₀⟩) k _).symm
  · obtain ⟨x, hx⟩ := 𝒰.eventually_exists_iff.1 h
    have hdp : ∀ {τ y t}, SameParam ((W τ).strand y) (γ.component τ i, t) →
        (γ.link τ).IsDoublePoint (γ.component τ i, t) := fun {τ y _} h =>
      (isDoublePoint_iff_strand (W τ)).2 ⟨y, h⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, ∀ᶠ τ in (𝒰 : Filter ℝ), t τ ≤ s τ ∧
        SameParam ((W τ).strand x) (γ.component τ i, t τ) ∧
          ∀ w ∈ Ioc (t τ) (s τ), ¬(γ.link τ).IsDoublePoint (γ.component τ i, w) :=
      (hx.mono fun τ ⟨t, h⟩ => ⟨t, h⟩ : ∀ᶠ τ in (𝒰 : Filter ℝ), ∃ t ≤ s τ, _).choice
    have hlow : ∀ᶠ τ in (𝒰 : Filter ℝ), s τ - 1 < t τ := ht.mono fun τ ⟨_, ⟨h, k, hk⟩, h'⟩ => by
      by_contra hle
      exact h' (t τ + 1) ⟨by linarith, by linarith⟩ (hdp ⟨h, k + 1, by push_cast; linarith⟩)
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc (s₀ - 2) (s₀ + 1))
      (𝒰.map t) (Ultrafilter.mem_map.2 <| by
        filter_upwards [ht, hlow, Metric.tendsto_nhds.1 hs 1 one_pos] with τ h₁ h₂ h₃
        rw [Real.dist_eq, abs_lt] at h₃
        constructor <;> linarith [h₁.1])
    replace ht₀ : Tendsto t 𝒰 (𝓝 t₀) := ht₀
    have hlast : IsLast (Z := ⟨γ.link τ₀, D, W τ₀⟩) x (γ.component τ₀ i) s₀ := by
      refine ⟨t₀, le_of_tendsto_of_tendsto ht₀ hs (ht.mono fun τ h => h.1),
        sameParam_of_tendsto hW hτ₀ h𝒰 (ht.mono fun τ h => h.2.1) ht₀, fun w hw hwd => ?_⟩
      have hws : w < s₀ := hw.2.lt_of_ne fun e => hd (e ▸ hwd)
      obtain ⟨y, hy⟩ := (isDoublePoint_iff_strand (W τ₀)).1 hwd
      have hε : 0 < min (w - t₀) (s₀ - w) / 2 := by
        have := lt_min (sub_pos.2 hw.1) (sub_pos.2 hws)
        positivity
      obtain ⟨τ, ⟨u, hu, hyu⟩, h₁, h₂, h₃⟩ := (((eventually_strand hW hτ₀ hy hε).filter_mono h𝒰).and
        (ht.and ((Metric.tendsto_nhds.1 hs _ hε).and (Metric.tendsto_nhds.1 ht₀ _ hε)))).exists
      rw [Real.dist_eq, abs_lt] at h₂ h₃
      rw [abs_lt] at hu
      refine h₁.2.2 u ⟨?_, ?_⟩ (hdp hyu)
      · linarith [min_le_left (w - t₀) (s₀ - w)]
      · linarith [min_le_right (w - t₀) (s₀ - w)]
    filter_upwards [hx] with τ h
    exact (pointAt_of_isLast h).trans (pointAt_of_isLast hlast).symm

omit hτ₀

variable (hab : a ≤ b) {P : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc a b))
include hab hP

/-- **A crossing that moves along a path of crossings** ends where the path ends. -/
theorem crossingPoint_eq_of_path (hcross : ∀ τ ∈ Icc a b, ∃ c, (W τ).crossingPoint c = P τ)
    {c : Fin D.numCrossings} (hc : (W a).crossingPoint c = P a) : (W b).crossingPoint c = P b := by
  have : Nonempty (Fin D.numCrossings) := ⟨c⟩
  choose! f hf using hcross
  have hcont : ContinuousOn f (Icc a b) := fun τ₀ hτ₀ => by
    have key : ∀ c, c ≠ f τ₀ → ∀ᶠ τ in 𝓝[Icc a b] τ₀, (W τ).crossingPoint c ≠ P τ := fun c hc =>
      ((hW c τ₀ hτ₀).prodMk (hP τ₀ hτ₀)).eventually (p := fun x : (ℝ × ℝ) × ℝ × ℝ => x.1 ≠ x.2)
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds fun h =>
          hc (crossingPoint_injective (W τ₀) (Eq.trans h (hf τ₀ hτ₀).symm)))
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_all.2 fun c => eventually_imp_distrib_left.2 (key c),
      self_mem_nhdsWithin] with τ hτ hm
    by_contra hne
    exact hτ _ hne (hf τ hm)
  have h := isPreconnected_Icc.constant hcont (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [crossingPoint_injective (W a) (hc.trans (hf a (left_mem_Icc.2 hab)).symm), h]
  exact hf b (right_mem_Icc.2 hab)

/-- **A path that meets no crossing stays on one arc.** -/
theorem exists_isOver_of_path {φ : Fin D.numFreeCircles → Fin L.numComponents}
    (hφ : ∀ k, ∀ τ ∈ Icc a b, ((W τ).freeCircle k).1 = γ.component τ (φ k))
    (hfree : ∀ τ ∈ Icc a b, ∃ i s, (γ.link τ).shadow i s = P τ ∧
      ¬(γ.link τ).IsDoublePoint (i, s)) :
    ∃ q : MarkedPoint D.toUnorientedDiagram,
      IsOver ⟨γ.link a, D, W a⟩ q (P a) ∧ IsOver ⟨γ.link b, D, W b⟩ q (P b) := by
  have hfree' : ∀ τ ∈ Icc a b, ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
      (γ.link τ).shadow (γ.component τ i) s = P τ ∧
        ¬(γ.link τ).IsDoublePoint (γ.component τ i, s) := fun τ hτ => by
    obtain ⟨i, s, h, hd⟩ := hfree τ hτ
    obtain ⟨i, rfl⟩ := (γ.component τ).surjective i
    rw [← Int.fract_add_floor s, shadow_add_int] at h
    rw [← Int.fract_add_floor s, isDoublePoint_add_int] at hd
    exact ⟨i, _, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, h, hd⟩
  have : Nonempty (Fin L.numComponents) := ⟨(hfree' a (left_mem_Icc.2 hab)).choose⟩
  choose! I S hS hIS hd using hfree'
  let f : ℝ → MarkedPoint D.toUnorientedDiagram := fun τ =>
    pointAt ⟨γ.link τ, D, W τ⟩ (γ.component τ (I τ)) (S τ)
  have hcont : ∀ τ₀ ∈ Icc a b, ∀ᶠ τ in 𝓝[Icc a b] τ₀, f τ = f τ₀ := fun τ₀ hτ₀ => by
    refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    have hin : ∀ᶠ τ in (𝒰 : Filter ℝ), τ ∈ Icc a b := h𝒰 self_mem_nhdsWithin
    obtain ⟨i, hi⟩ := 𝒰.eventually_exists_iff.1 (Eventually.of_forall fun τ => ⟨I τ, rfl⟩ :
      ∀ᶠ τ in (𝒰 : Filter ℝ), ∃ i, I τ = i)
    obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map S)
      (Ultrafilter.mem_map.2 (hin.mono hS))
    replace hs₀ : Tendsto S 𝒰 (𝓝 s₀) := hs₀
    have hlim : (γ.link τ₀).shadow (γ.component τ₀ i) s₀ = P τ₀ :=
      tendsto_nhds_unique (tendsto_shadow γ h𝒰 hs₀ hτ₀ i)
        (((hP τ₀ hτ₀).tendsto.mono_left h𝒰).congr' ((hi.and hin).mono fun τ ⟨h, hm⟩ =>
          h ▸ (hIS τ hm).symm))
    obtain ⟨hij, k, hk⟩ := (γ.link τ₀).eq_imp _ _ _ _ (not_not.1 fun hne => hd τ₀ hτ₀
      (isDoublePoint_iff_exists_ne.2 ⟨_, s₀, hlim.trans (hIS τ₀ hτ₀).symm, hne⟩))
    replace hij := (γ.component τ₀).injective hij
    have hd₀ := hd τ₀ hτ₀
    rw [← hij, hk, isDoublePoint_add_int] at hd₀
    filter_upwards [eventually_pointAt hW hτ₀ hφ h𝒰 hs₀ hd₀, hi] with τ h₁ h₂
    simp only [f]
    rw [h₂, ← hij, hk]
    exact h₁.trans (pointAt_add_int (Z := ⟨γ.link τ₀, D, W τ₀⟩) _ _ k).symm
  have hf := isPreconnected_Icc.constant (fun τ hτ =>
    continuousWithinAt_const.congr_of_eventuallyEq (hcont τ hτ) rfl : ContinuousOn f (Icc a b))
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hover : ∀ τ ∈ Icc a b, IsOver ⟨γ.link τ, D, W τ⟩ (f τ) (P τ) := fun τ hτ => by
    rw [← hIS τ hτ]
    exact isOver_pointAt (Z := ⟨γ.link τ, D, W τ⟩) (hd τ hτ)
  exact ⟨f a, hover a (left_mem_Icc.2 hab), hf ▸ hover b (right_mem_Icc.2 hab)⟩

end KhRTwo

end
