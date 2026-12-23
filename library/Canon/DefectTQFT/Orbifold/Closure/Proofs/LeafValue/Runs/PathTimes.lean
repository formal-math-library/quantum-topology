/-
The times of a shown path on its ribbon.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.Lemmas.Analysis.ArcInverse

/-!
# The times of a shown path

A path that a figure shows runs in one ribbon of each diagram with this figure, and where the
ribbon is no annulus it runs there by smooth times, in the direction of the ribbon that the path
shows.  A branch is such a path with a monotone height.

## Main results

* `FurtherProofs.Orbifold.exists_pathRibbon`: the ribbon.
* `FurtherProofs.Orbifold.exists_pathTimes`: the times, with colour, direction and framing.
* `FurtherProofs.Orbifold.exists_pathBranch`: the branch of a path with a monotone height.
* `FurtherProofs.Orbifold.annular_eq_false_of_plaque`, `annular_eq_false_of_low`: ribbons that
  are no annuli.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {t₀ t₁ : ℝ}

/-- A shown path lies in the ribbons. -/
theorem ShowsPath.exists_strand {I : Set ℝ} (h : ShowsPath D.figure X d γ I) {t : ℝ} (ht : t ∈ I) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ t ∧ D.colouring.ribbon r = X := by
  obtain ⟨-, -, ν, -, r, s, hs, a, -, b, -, c, e⟩ := h t ht
  simp only [Prod.mk.injEq] at e
  exact ⟨r, s, hs, e.1.symm, e.2.2.2.symm⟩

/-- A shown path on fewer times. -/
theorem ShowsPath.mono {I J : Set ℝ} (h : ShowsPath D.figure X d γ I) (hJ : J ⊆ I) :
    ShowsPath D.figure X d γ J :=
  fun t ht => h t (hJ ht)

/-- **A shown path runs in one ribbon.** -/
theorem exists_pathRibbon (hlt : t₀ ≤ t₁) (h : ShowsPath D.figure X d γ (Icc t₀ t₁)) :
    ∃ R, D.colouring.ribbon R = X ∧ ∀ t ∈ Icc t₀ t₁, ∃ s ∈ Icc (0 : ℝ) 1, D.strand R s = γ t := by
  obtain ⟨R, s, hs, e, hR⟩ := h.exists_strand (left_mem_Icc.2 hlt)
  refine ⟨R, hR, fun t ht => ?_⟩
  set P : Fin D.graph.ribbons → Set ℝ := fun r =>
    Icc t₀ t₁ ∩ γ ⁻¹' (D.strand r '' Icc 0 1)
  have hc : ContinuousOn γ (Icc t₀ t₁) := fun u hu => (h u hu).1.continuousAt.continuousWithinAt
  have hP : ∀ r, IsClosed (P r) := fun r => hc.preimage_isClosed_of_isClosed isClosed_Icc
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  by_contra hn
  push Not at hn
  have key := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := t₀) (b := t₁)) (P R)
    (⋃ r ∈ {r | r ≠ R}, P r) (hP R) ((toFinite _).isClosed_biUnion fun r _ => hP r) ?_
    ⟨t₀, left_mem_Icc.2 hlt, left_mem_Icc.2 hlt, s, hs, e⟩ ?_
  · obtain ⟨u, -, ⟨-, s₁, hs₁, e₁⟩, hu⟩ := key
    obtain ⟨r, hr, -, s₂, hs₂, e₂⟩ := mem_iUnion₂.1 hu
    exact hr (D.strand_injective r R s₂ s₁ hs₂ hs₁ (e₂.trans e₁.symm)).1
  · intro u hu
    obtain ⟨r, s', hs', e', -⟩ := h.exists_strand hu
    rcases eq_or_ne r R with rfl | hr
    · exact Or.inl ⟨hu, s', hs', e'⟩
    · exact Or.inr (mem_biUnion hr ⟨hu, s', hs', e'⟩)
  · obtain ⟨r, s', hs', e', -⟩ := h.exists_strand ht
    refine ⟨t, ht, mem_biUnion (?_ : r ≠ R) ⟨ht, s', hs', e'⟩⟩
    rintro rfl
    exact hn s' hs' e'

/-- A ribbon at a coupon is no annulus. -/
theorem annular_eq_false_of_plaque {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare) (e : D.strand r s = D.plaque c q) :
    D.graph.annular r = false := by
  obtain ⟨b, top, hm, -⟩ := D.strand_plaque r c s q hs hq e
  exact Bool.eq_false_iff.2 fun h => D.graph.annular_not_leg r b c top h hm

/-- A ribbon that comes arbitrarily near the bottom or the top face is no annulus. -/
theorem annular_eq_false_of_low {r : Fin D.graph.ribbons}
    (h : ∀ ε > (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2.2 < ε ∨ 1 - ε < (D.strand r s).2.2) :
    D.graph.annular r = false := by
  refine Bool.eq_false_iff.2 fun ha => ?_
  have hcube : ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ openCube := fun s hs =>
    D.strand_mem_openCube r s hs fun e he => absurd (ha.symm.trans he.1) Bool.noConfusion
  have hf : Continuous fun s => min (D.strand r s).2.2 (1 - (D.strand r s).2.2) :=
    (D.strand_contDiff r).continuous.snd.snd.min
      (continuous_const.sub (D.strand_contDiff r).continuous.snd.snd)
  obtain ⟨s₀, hs₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ))) hf.continuousOn
  have hpos : 0 < min (D.strand r s₀).2.2 (1 - (D.strand r s₀).2.2) := by
    obtain ⟨-, h₁⟩ := hcube s₀ hs₀
    exact lt_min h₁.1 (sub_pos.2 h₁.2)
  obtain ⟨s, hs, hlow⟩ := h _ hpos
  have hle := isMinOn_iff.1 hmin s hs
  rcases hlow with hlow | hlow
  · exact (hle.trans (min_le_left _ _)).not_gt hlow
  · linarith [hle.trans (min_le_right _ _)]

/-- Framings to the viewer do not depend on the scale and the shear along the curve. -/
theorem isToViewer_of_scale {τ ν : ℝ × ℝ × ℝ} {c b e : ℝ} (hb : 0 < b)
    (h : IsToViewer (c • τ) (b • ν + e • τ)) : IsToViewer τ ν := fun hν => by
  have h' := h (by simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul]
                   linear_combination b * c * hν)
  have key : viewerPart (c • τ) (b • ν + e • τ) = c ^ 2 * b * viewerPart τ ν := by
    simp only [viewerPart, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, Prod.fst_add, smul_eq_mul]
    ring
  rw [key] at h'
  exact (pos_iff_pos_of_mul_pos h').1
    (lt_of_le_of_ne (by positivity) fun h0 => by simp [← h0] at h')

/-- **The times of a shown path on its ribbon.** -/
theorem exists_pathTimes (hlt : t₀ < t₁) (h : ShowsPath D.figure X d γ (Icc t₀ t₁))
    {R : Fin D.graph.ribbons} (hann : D.graph.annular R = false)
    (hR : ∀ t ∈ Icc t₀ t₁, ∃ s ∈ Icc (0 : ℝ) 1, D.strand R s = γ t) :
    ∃ τ : ℝ → ℝ, ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ ∞ τ t ∧ τ t ∈ Icc (0 : ℝ) 1 ∧
      D.strand R (τ t) = γ t ∧ D.colouring.ribbon R = X ∧
      deriv γ t = deriv τ t • deriv (D.strand R) (τ t) ∧
      0 < outward d * outward (D.graph.dir R) * deriv τ t ∧
      IsToViewer (deriv (D.strand R) (τ t)) (D.framing R (τ t)) := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, deriv (D.strand R) s ≠ 0 := fun s hs =>
    (D.framing_independent R s hs).ne_zero 0
  have hinj : InjOn (D.strand R) (Icc 0 1) := fun u hu w hw e => by
    rcases (D.strand_injective R R u w hu hw e).2 with e' | ⟨e', -⟩
    · exact e'
    · simp [hann] at e'
  obtain ⟨σ, hσ, hσγ⟩ := ArcInverse.exists_contDiff_leftInverse (D.strand_contDiff R) hinj hne
  have hmem : ∀ t ∈ Icc t₀ t₁, σ (γ t) ∈ Icc (0 : ℝ) 1 ∧ D.strand R (σ (γ t)) = γ t :=
    fun t ht => by
      obtain ⟨s, hs, e⟩ := hR t ht
      rw [← e, hσγ s hs]
      exact ⟨hs, rfl⟩
  refine ⟨σ ∘ γ, fun t ht => ?_⟩
  obtain ⟨hs, e⟩ := hmem t ht
  obtain ⟨hsm, -, ν, hν, hz⟩ := h t ht
  have hτ : ContDiffAt ℝ ∞ (σ ∘ γ) t := hσ.contDiffAt.comp t hsm
  have hd : deriv γ t = deriv (σ ∘ γ) t • deriv (D.strand R) (σ (γ t)) := by
    have h₁ : HasDerivWithinAt (D.strand R ∘ (σ ∘ γ))
        (deriv (σ ∘ γ) t • deriv (D.strand R) (σ (γ t))) (Icc t₀ t₁) t :=
      (((D.strand_contDiff R).differentiable (by simp) _).hasDerivAt.scomp t
        (hτ.differentiableAt (by simp)).hasDerivAt).hasDerivWithinAt
    exact (uniqueDiffOn_Icc hlt t ht).eq_deriv _
      ((hsm.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.congr
        (fun u hu => (hmem u hu).2) e) h₁
  obtain ⟨r, s, hs', a, ha, b, hb, c, ez⟩ := hz
  simp only [Prod.mk.injEq] at ez
  obtain ⟨hrR, hsτ⟩ : r = R ∧ s = σ (γ t) := by
    obtain ⟨rfl, e' | ⟨e', -⟩⟩ :=
      D.strand_injective r R s (σ (γ t)) hs' hs (ez.1.symm.trans e.symm)
    · exact ⟨rfl, e'⟩
    · simp [hann] at e'
  subst hrR hsτ
  have hsmul : outward d * deriv (σ ∘ γ) t = a * outward (D.graph.dir r) := by
    refine smul_left_injective ℝ (hne _ hs) ?_
    show (outward d * deriv (σ ∘ γ) t) • _ = _
    rw [mul_smul, ← hd, ez.2.1]
  refine ⟨hτ, hs, e, ez.2.2.2.symm, hd, ?_, ?_⟩
  · have h2 : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
      cases D.graph.dir r <;> simp [outward]
    rw [show outward d * outward (D.graph.dir r) * deriv (σ ∘ γ) t = a from by
      linear_combination outward (D.graph.dir r) * hsmul + a * h2]
    exact ha
  · refine isToViewer_of_scale (c := deriv (σ ∘ γ) t) (e := c) hb ?_
    simp only [Function.comp_apply]
    rw [← hd, ← ez.2.2.1]
    exact hν

/-- **The branch of a shown path with a monotone height**, `u` saying whether it rises. -/
theorem exists_pathBranch (hlt : t₀ < t₁) (h : ShowsPath D.figure X d γ (Icc t₀ t₁))
    {R : Fin D.graph.ribbons} (hann : D.graph.annular R = false)
    (hR : ∀ t ∈ Icc t₀ t₁, ∃ s ∈ Icc (0 : ℝ) 1, D.strand R s = γ t) {u : Bool}
    (hmono : ∀ t ∈ Ioo t₀ t₁, 0 < outward u * (deriv γ t).2.2) :
    ∃ β : Branch D, β.ribbon = R ∧ β.letter = (X, u == d) ∧
      (∀ s ∈ Icc β.start β.stop, ∃ t ∈ Icc t₀ t₁, D.strand R s = γ t) ∧
      (∀ t ∈ Icc t₀ t₁, ∃ s ∈ Icc β.start β.stop, D.strand R s = γ t) ∧
      β.bottom = (γ (if u then t₀ else t₁)).2.2 ∧ β.top = (γ (if u then t₁ else t₀)).2.2 := by
  obtain ⟨τ, hτ⟩ := exists_pathTimes hlt h hann hR
  -- whether the times run forwards
  set f := d == D.graph.dir R with hf
  have hout : outward f = outward d * outward (D.graph.dir R) := by
    rw [hf]
    generalize D.graph.dir R = e
    cases d <;> cases e <;> simp [outward]
  have hpos : ∀ t ∈ Icc t₀ t₁, 0 < outward f * deriv τ t := fun t ht => hout ▸ (hτ t ht).2.2.2.2.2.1
  have hc : ContinuousOn τ (Icc t₀ t₁) := fun t ht => (hτ t ht).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn (fun t => outward f * τ t) (Icc t₀ t₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul hc) fun t ht => by
      rw [deriv_const_mul _ ((hτ t (interior_subset ht)).1.differentiableAt (by simp))]
      exact hpos t (interior_subset ht)
  have hends : ∀ t ∈ Icc t₀ t₁, τ t ∈ Icc (min (τ t₀) (τ t₁)) (max (τ t₀) (τ t₁)) :=
    fun t ht => by
      have h₀ := hm.monotoneOn (left_mem_Icc.2 hlt.le) ht ht.1
      have h₁ := hm.monotoneOn ht (right_mem_Icc.2 hlt.le) ht.2
      cases hfb : f <;> simp [hfb, outward] at h₀ h₁
      · exact ⟨(min_le_right _ _).trans h₁, h₀.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans h₀, h₁.trans (le_max_right _ _)⟩
  have hne : τ t₀ ≠ τ t₁ := fun e =>
    (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne (by simp [e])
  have hsurj : ∀ s ∈ Icc (min (τ t₀) (τ t₁)) (max (τ t₀) (τ t₁)), ∃ t ∈ Icc t₀ t₁, τ t = s :=
    fun s hs => by
      have := intermediate_value_uIcc (by rwa [uIcc_of_le hlt.le]) (hs : s ∈ uIcc (τ t₀) (τ t₁))
      rwa [uIcc_of_le hlt.le] at this
  have hsub : Icc (min (τ t₀) (τ t₁)) (max (τ t₀) (τ t₁)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc
      (le_min (hτ _ (left_mem_Icc.2 hlt.le)).2.1.1 (hτ _ (right_mem_Icc.2 hlt.le)).2.1.1)
      (max_le (hτ _ (left_mem_Icc.2 hlt.le)).2.1.2 (hτ _ (right_mem_Icc.2 hlt.le)).2.1.2)
  refine ⟨{ ribbon := R
            start := min (τ t₀) (τ t₁)
            stop := max (τ t₀) (τ t₁)
            start_lt_stop := min_lt_max.2 hne
            subset := hsub
            up := u == f
            height_deriv := fun s hs => ?_ }, rfl, ?_, fun s hs => ?_, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hsurj s (Ioo_subset_Icc_self hs)
    have ht' : t ∈ Ioo t₀ t₁ := by
      refine ⟨ht.1.lt_of_ne fun e => ?_, ht.2.lt_of_ne fun e => ?_⟩
      · subst e
        rcases min_choice (τ t₀) (τ t₁) with e' | e'
        · exact (e' ▸ hs.1).false
        · exact hs.2.ne' (max_eq_left (min_eq_right_iff.1 e'))
      · subst e
        rcases min_choice (τ t₀) (τ t) with e' | e'
        · exact hs.2.ne' (max_eq_right (min_eq_left_iff.1 e'))
        · exact (e' ▸ hs.1).false
    have h₁ := hmono t ht'
    rw [(hτ t ht).2.2.2.2.1] at h₁
    have h₂ := hpos t ht
    simp only [Prod.smul_snd, smul_eq_mul] at h₁
    have : outward (u == f) = outward u * outward f := by cases u <;> cases f <;> simp [outward]
    rw [this]
    have hf2 : outward f * outward f = 1 := by cases f <;> simp [outward]
    refine (pos_iff_pos_of_mul_pos ?_).1 h₂
    calc (0 : ℝ) < outward u * (deriv τ t * (deriv (D.strand R) (τ t)).2.2) := h₁
      _ = _ := by
        linear_combination (-(outward u * deriv τ t * (deriv (D.strand R) (τ t)).2.2)) * hf2
  · have hX := (hτ t₀ (left_mem_Icc.2 hlt.le)).2.2.2.1
    simp only [Branch.letter, Branch.sign, Prod.mk.injEq]
    exact ⟨hX, by cases u <;> cases d <;> cases hR' : D.graph.dir R <;> simp [hf, hR']⟩
  · obtain ⟨t, ht, rfl⟩ := hsurj s hs
    exact ⟨t, ht, (hτ t ht).2.2.1⟩
  · exact ⟨τ t, hends t ht, (hτ t ht).2.2.1⟩
  all_goals
    have e₀ := (hτ t₀ (left_mem_Icc.2 hlt.le)).2.2.1
    have e₁ := (hτ t₁ (right_mem_Icc.2 hlt.le)).2.2.1
    have hle := hm.monotoneOn (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
    rcases Bool.eq_false_or_eq_true u with hu | hu <;>
      rcases Bool.eq_false_or_eq_true f with hfb | hfb <;>
      simp [hfb, outward] at hle <;>
      simp [Branch.bottom, Branch.top, Branch.height, hu, hfb, hle,
        e₀, e₁]

end FurtherProofs.Orbifold

end
