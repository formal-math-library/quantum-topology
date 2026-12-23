/-
Seams which carry two normalised Moore bordisms into their normalised composite.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Normalised
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Cut
import Canon.Other.Proofs.TQFT.Extended.BordismComposition

/-!
# Seams of composites

A normalised composite of two Moore bordisms is, up to the image of the time at which the second
begins, the image of the first normalised bordism under an increasing map of the line, and from
there on the image of the second one.  The two maps are chosen so that the standard collar
profiles turn, at the seam, into a linear bicollar.

An increasing diffeomorphism at bounded distance from the identity is here a normaliser for a
negative bound.

## Main results

* `Bridge.Bord2.exists_glueSeams`: the two maps.
* `Bridge.Bord2.agreeOn_seam_left`, `agreeOn_seam_right`: the normalised composite beside the seam.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

namespace IsNormaliser

variable {r r' : ℝ} {E F : ℝ → ℝ} (hE : IsNormaliser r E) (hF : IsNormaliser r' F)

include hE

/-- The inverse of a normaliser is increasing and stays near the identity. -/
theorem symm : IsNormaliser (-1) hE.homeo.symm := by
  obtain ⟨C, hC⟩ := hE.exists_bound
  refine ⟨hE.contDiff_homeo_symm, hE.deriv_homeo_symm_pos,
    fun t ht => absurd (ht.1.trans ht.2) (by norm_num), C, fun t => ?_⟩
  have h := hC (hE.homeo.symm t)
  rwa [← hE.homeo_apply, Homeomorph.apply_symm_apply, abs_sub_comm] at h

include hF

/-- A composite of normalisers is increasing and stays near the identity. -/
theorem comp : IsNormaliser (-1) (E ∘ F) := by
  obtain ⟨C, hC⟩ := hE.exists_bound
  obtain ⟨C', hC'⟩ := hF.exists_bound
  refine ⟨hE.contDiff.comp hF.contDiff, fun t => ?_,
    fun t ht => absurd (ht.1.trans ht.2) (by norm_num), C + C', fun t => ?_⟩
  · rw [deriv_comp t (hE.contDiff.differentiable (by simp) _)
      (hF.contDiff.differentiable (by simp) _)]
    exact mul_pos (hE.deriv_pos _) (hF.deriv_pos _)
  · calc |E (F t) - t| ≤ |E (F t) - F t| + |F t - t| := abs_sub_le _ _ _
      _ ≤ C + C' := add_le_add (hC _) (hC' _)

omit hF

/-- The reflection of a normaliser in the middle of `[0, 1]` is a normaliser. -/
theorem reflect : IsNormaliser r fun t => 1 - E (-t) := by
  obtain ⟨C, hC⟩ := hE.exists_bound
  refine ⟨contDiff_const.sub (hE.contDiff.comp contDiff_neg), fun t => ?_, fun t ht => ?_,
    C + 1, fun t => ?_⟩
  · have h : HasDerivAt (fun x => 1 - E (-x)) (-(deriv E (-t) * -1)) t :=
      (((hE.contDiff.differentiable (by simp) (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t))).const_sub 1
    rw [h.deriv]
    linarith [hE.deriv_pos (-t)]
  · rw [hE.eq_sigmoid (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, Real.sigmoid_neg]
    ring
  · have h := abs_le.1 (hC (-t))
    rw [abs_le]
    constructor <;> linarith

/-- A normaliser carries agreement with a cylinder to agreement with that cylinder. -/
theorem agreeOn_cylinder {ε : Type*} [InvolutiveNeg ε] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {d : ℕ} {A : SignedSubmanifold ε (d + 1) (ℝ × V)}
    {P : SignedSubmanifold ε d V} {W : Set ℝ}
    (h : SignedSubmanifold.AgreeOn (W ×ˢ univ) A P.cylinder) :
    SignedSubmanifold.AgreeOn ((hE.homeo.symm ⁻¹' W) ×ˢ univ)
      (A.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm) P.cylinder := by
  have h' := h.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm
  rw [hE.transport_cylinder] at h'
  exact h'.mono fun q hq => ⟨hq.1, trivial⟩

end IsNormaliser

/-- Smooth families of maps of the line for seams at the times `L` with `|L| ≤ D`, where the
second piece begins at its time `s₀`.  The first map fixes the images of the times up to `L - η`,
the second translates by `L - s₀` the times from `s₀ + η` to `R`; near the seam both undo the
collar profile, and the second fixes a neighbourhood of `1`. -/
theorem exists_glueSeams (s₀ D : ℝ) {R η : ℝ} (hη : 0 < η) (hR : s₀ + η ≤ R) :
    ∃ (r : ℝ) (E : ℝ → ℝ) (α β : ℝ × ℝ → ℝ) (C : ℝ), |D| + |s₀| + |R| + 1 ≤ r ∧
      IsNormaliser r E ∧ ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ ∃ ρ > 0, ρ ≤ 1 / 8 ∧ ∀ L, |L| ≤ D →
        IsNormaliser (-1) (fun x => α (L, x)) ∧ IsNormaliser (-1) (fun x => β (L, x)) ∧
        (∀ x, |α (L, x) - x| ≤ C ∧ |β (L, x) - x| ≤ C) ∧
        (∀ x ≤ Real.sigmoid (L - η), α (L, x) = x) ∧
        (∀ s ∈ Icc (s₀ + η) R, β (L, Real.sigmoid s) = Real.sigmoid (s + (L - s₀))) ∧
        ∀ x ∈ Icc 0 ρ, α (L, 1 - x) = E (L - collarProfileInv x) ∧
          β (L, x) = E (L + collarProfileInv x) ∧ β (L, 1 - x) = 1 - x := by
  obtain ⟨P, R', hR', hP, hPL⟩ := exists_shift (|D| + |s₀|) R
  set R'' := max R' 0
  set r := |D| + |s₀| + |R| + R'' + 1 with hr
  have hR'0 : 0 ≤ R'' ∧ R' ≤ R'' := ⟨le_max_right _ _, le_max_left _ _⟩
  have hRR : R ≤ R'' := hR'.le.trans hR'0.2
  obtain ⟨E, hE⟩ := exists_isNormaliser r
  obtain ⟨g, hg, hgd, hgeq, hg0, hgC⟩ := exists_seamGerm
  have hD0 := abs_nonneg D
  have hs0 := abs_nonneg s₀
  have hR0 := abs_nonneg R
  obtain ⟨a, ρ, Ca, hρ, ha, haL⟩ := exists_seam (D := D) hE (by linarith) hg hgd hg0 hgC hη
  obtain ⟨b, ρ', Cb, hρ', hb, hbL⟩ :=
    exists_seam (D := |s₀|) hE.reflect (by rw [abs_abs]; linarith) hg hgd hg0 hgC hη
  obtain ⟨hbd, hbC, hb₀, hb₁⟩ := hbL (-s₀) (abs_neg s₀).le
  have hbn : IsNormaliser (-1) fun x => 1 - b (-s₀, 1 - x) := by
    refine ⟨contDiff_const.sub (hb.comp (contDiff_const.prodMk (contDiff_const.sub contDiff_id))),
      fun x => ?_, fun t ht => absurd (ht.1.trans ht.2) (by norm_num), Cb, fun x => ?_⟩
    · have hd : HasDerivAt (fun y => 1 - b (-s₀, 1 - y))
          (-(deriv (fun y => b (-s₀, y)) (1 - x) * -1)) x :=
        ((((hb.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (1 - x)
          ).hasDerivAt.comp x ((hasDerivAt_id x).const_sub 1))).const_sub 1
      rw [hd.deriv]
      linarith [hbd (1 - x)]
    · have h := abs_le.1 (hbC (1 - x))
      rw [abs_le]
      constructor <;> linarith
  have hfix : ∀ {x}, Real.sigmoid (s₀ + η) ≤ x → 1 - b (-s₀, 1 - x) = x := fun {x} hx => by
    rw [hb₀ _ (by rw [← neg_add', Real.sigmoid_neg]; linarith)]
    ring
  have hEsymm : ∀ {s}, s ∈ Icc (-r) r → hE.homeo.symm (Real.sigmoid s) = s := fun {s} hs => by
    rw [← hE.eq_sigmoid s hs, ← hE.homeo_apply, Homeomorph.symm_apply_apply]
  obtain ⟨CE, hCE⟩ := hE.exists_bound
  obtain ⟨CE', hCE'⟩ := hE.symm.exists_bound
  have hc : ∀ᶠ x in 𝓝 (0 : ℝ), x < ρ ∧ x < ρ' ∧ x < 1 / 8 ∧ x < 1 - Real.sigmoid R'' ∧
      g x < η :=
    (eventually_lt_nhds hρ).and ((eventually_lt_nhds hρ').and
      ((eventually_lt_nhds (by norm_num)).and
        ((eventually_lt_nhds (sub_pos.2 (Real.sigmoid_lt_one R''))).and
          (hg.continuous.continuousAt.eventually_lt continuousAt_const (by rwa [hg0])))))
  obtain ⟨w, hw, hw0⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨r, E, a, fun p => E (P (p.1 - s₀, hE.homeo.symm (1 - b (-s₀, 1 - p.2)))),
    max Ca (CE + (|D| + |s₀|) + CE' + Cb), by linarith [hR'0.1], hE, ha,
    hE.contDiff.comp (hP.comp ((contDiff_fst.sub contDiff_const).prodMk
      (hE.contDiff_homeo_symm.comp (hbn.contDiff.comp contDiff_snd)))),
    w, hw0, hw.2.2.1.le, fun L hL => ?_⟩
  obtain ⟨had, haC, ha₀, ha₁⟩ := haL L hL
  have hc' : |L - s₀| ≤ |D| + |s₀| :=
    (abs_sub _ _).trans (add_le_add (hL.trans (le_abs_self D)) le_rfl)
  obtain ⟨hPd, hPb, hP₀, hP₁⟩ := hPL (L - s₀) hc'
  have hPn : IsNormaliser (-1) fun t => P (L - s₀, t) :=
    ⟨hP.comp (contDiff_const.prodMk contDiff_id), hPd,
      fun t ht => absurd (ht.1.trans ht.2) (by norm_num), _, hPb⟩
  refine ⟨⟨ha.comp (contDiff_const.prodMk contDiff_id), had,
      fun t ht => absurd (ht.1.trans ht.2) (by norm_num), _, haC⟩,
    hE.comp (hPn.comp (hE.symm.comp hbn)),
    fun x => ⟨(haC x).trans (le_max_left _ _), ?_⟩, ha₀, fun s hs => ?_,
    fun x hx => ⟨?_, ?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_right _ _)
    have e₁ := abs_le.1 (hCE (P (L - s₀, hE.homeo.symm (1 - b (-s₀, 1 - x)))))
    have e₂ := abs_le.1 (hPb (hE.homeo.symm (1 - b (-s₀, 1 - x))))
    have e₃ := abs_le.1 (hCE' (1 - b (-s₀, 1 - x)))
    have e₄ := abs_le.1 (hbC (1 - x))
    rw [abs_le]
    constructor <;> linarith
  · have hsr : s ∈ Icc (-r) r := ⟨by linarith [hs.1, neg_abs_le s₀],
      by linarith [hs.2, le_abs_self R]⟩
    have hsr' : s + (L - s₀) ∈ Icc (-r) r :=
      ⟨by linarith [hs.1, (abs_le.1 hL).1, le_abs_self D, hR'0.1],
        by linarith [hs.2, (abs_le.1 hL).2, le_abs_self D, hR'0.1, neg_abs_le s₀, hRR]⟩
    beta_reduce
    rw [hfix (Real.sigmoid_le hs.1), hEsymm hsr, hP₀ s hs.2, hE.eq_sigmoid _ hsr']
  · rw [ha₁ (1 - x) (by linarith [hx.2, hw.1]), sub_sub_cancel,
      hgeq x ⟨by linarith [hx.1], by linarith [hx.2, hw.2.2.1]⟩]
  · beta_reduce
    rw [hb₁ (1 - x) (by linarith [hx.2, hw.2.1]), sub_sub_cancel, neg_sub, sub_neg_eq_add,
      sub_sub_cancel, ← hE.homeo_apply (g x + s₀), Homeomorph.symm_apply_apply,
      hP₀ _ (by linarith [((strictMono_of_deriv_pos hgd).monotone hx.2).trans hw.2.2.2.2.le]),
      hgeq x ⟨by linarith [hx.1], by linarith [hx.2, hw.2.2.1]⟩]
    congr 1
    ring
  · have hx' : Real.sigmoid R'' ≤ 1 - x := by linarith [hx.2, hw.2.2.2.1]
    have hR''r : R'' ∈ Icc (-r) r := ⟨by linarith [hR'0.1], by linarith⟩
    beta_reduce
    rw [hfix ((Real.sigmoid_le (by linarith)).trans hx'), hP₁ _ ?_]
    · exact hE.homeo.apply_symm_apply _
    · exact hR'0.2.trans ((hEsymm hR''r).symm.le.trans
        ((strictMono_of_deriv_pos hE.deriv_homeo_symm_pos).monotone hx'))

variable {ε : Type*} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}
  (M : MooreBordism X Y) (N : MooreBordism Y Z)

/-- Before the length of the first bordism a composite is that bordism. -/
theorem agreeOn_comp_left :
    SignedSubmanifold.AgreeOn (Iio M.length ×ˢ univ) (M.comp N).toSubmanifold M.toSubmanifold :=
  fun q hq => by
    have h : q.1 < M.length := hq.1
    simp [MooreBordism.comp, MooreBordism.compSubmanifold, SignedSubmanifold.ofLocal, h.le,
      h.not_gt]

/-- After the length of the first bordism a composite is the translate of the second. -/
theorem agreeOn_comp_right :
    SignedSubmanifold.AgreeOn (Ioi M.length ×ˢ univ) (M.comp N).toSubmanifold
      (N.toSubmanifold.translate M.length) :=
  fun q hq => by
    have h : M.length < q.1 := hq.1
    simp [MooreBordism.comp, MooreBordism.compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_ge,
      SignedSubmanifold.mem_translate, SignedSubmanifold.hasSign_translate]

/-- A common width of the collars at a seam. -/
theorem exists_seamWidth : ∃ η, 0 < η ∧ η ≤ 1 / 2 ∧
    SignedSubmanifold.AgreeOn (Ioi (M.length - η) ×ˢ univ) M.toSubmanifold
      Y.toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn (Iio η ×ˢ univ) N.toSubmanifold Y.toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn (Ioo (M.length - η) (M.length + η) ×ˢ univ)
      (M.comp N).toSubmanifold Y.toSubmanifold.cylinder := by
  obtain ⟨δ, hδ, -, hM⟩ := M.exists_collar
  obtain ⟨δ', hδ', hN, -⟩ := N.exists_collar
  set η := min (1 / 2) (min δ δ')
  have hle : η ≤ δ ∧ η ≤ δ' :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η, lt_min (by norm_num) (lt_min hδ hδ'), min_le_left _ _,
    hM.mono fun q hq => ⟨?_, trivial⟩, hN.mono fun q hq => ⟨?_, trivial⟩, fun q hq => ?_⟩
  · exact mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1, hle.1])
  · exact (mem_Iio.1 hq.1).trans_le hle.2
  obtain ⟨hq₁, hq₂⟩ := hq.1
  rcases le_or_gt q.1 M.length with h | h
  · simpa [MooreBordism.comp, MooreBordism.compSubmanifold, SignedSubmanifold.ofLocal, h,
      h.not_gt] using hM q ⟨show M.length - δ < q.1 by linarith [hle.1], trivial⟩
  · have h₁ := agreeOn_comp_right M N q ⟨h, trivial⟩
    have h₂ := (hN.translate M.length) q
      ⟨show q.1 - M.length < δ' by linarith [hle.2], trivial⟩
    rw [Y.toSubmanifold.hasSign_translate_cylinder] at h₂
    exact ⟨h₁.1.trans h₂.1, fun v a => (h₁.2 v a).trans (h₂.2 v a)⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {r η : ℝ} {E α β : ℝ → ℝ}
  {K A B : SignedSubmanifold ε (d + 1) (ℝ × V)} {P Q : SignedSubmanifold ε d V}
  (hE : IsNormaliser r E)

include hE

/-- A submanifold `K` which is `A` before the time `h` and a cylinder near it is, normalised and up
to beyond the seam, the image of the normalised `A` under the first map of a seam, if `A` is that
cylinder from before `h` on. -/
theorem agreeOn_seam_left {h : ℝ} (hr : |h| + 1 ≤ r) (hα : IsNormaliser (-1) α) (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (hA : SignedSubmanifold.AgreeOn (Ioi (h - η) ×ˢ univ) A P.cylinder)
    (hK : SignedSubmanifold.AgreeOn (Ioo (h - η) (h + η) ×ˢ univ) K P.cylinder)
    (hKA : SignedSubmanifold.AgreeOn (Iio h ×ˢ univ) K A)
    (hfix : ∀ x ≤ Real.sigmoid (h - η / 2), α x = x) :
    SignedSubmanifold.AgreeOn (Iio (Real.sigmoid (h + η)) ×ˢ univ)
      (K.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm)
      ((A.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm).transport
        (hα.lineMap V) hα.contDiff_lineMap hα.contDiff_lineMap_symm) := by
  obtain ⟨hh₁, hh₂⟩ := abs_le.1 (le_sub_iff_add_le.2 hr)
  have hC := hE.agreeOn_cylinder hK
  have hA' := hE.agreeOn_cylinder hA
  intro q hq
  rcases lt_or_ge q.1 (Real.sigmoid (h - η / 2)) with hlt | hge
  · have hinv : ∀ z ∈ Iio (Real.sigmoid (h - η / 2)) ×ˢ (univ : Set V),
        (hα.lineMap V).symm z = z := fun z hz =>
      Prod.ext (hα.homeo.symm_apply_eq.2 (hfix _ (le_of_lt hz.1)).symm) rfl
    have h₁ := (hKA.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm) q
      ⟨(hE.symm_lt_iff ⟨by linarith, by linarith⟩).2
        (hlt.trans (Real.sigmoid_strictMono (by linarith))), trivial⟩
    have h₂ := SignedSubmanifold.agreeOn_transport_self hα.contDiff_lineMap
      hα.contDiff_lineMap_symm (A.transport (hE.lineMap V) hE.contDiff_lineMap
        hE.contDiff_lineMap_symm) (isOpen_Iio.prod isOpen_univ) hinv q ⟨hlt, trivial⟩
    exact ⟨h₁.1.trans h₂.1.symm, fun v a => (h₁.2 v a).trans (h₂.2 v a).symm⟩
  · have hlo : Real.sigmoid (h - η) < q.1 :=
      (Real.sigmoid_strictMono (by linarith)).trans_le hge
    have h₁ := hC q ⟨⟨(hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hlo,
      (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hq.1⟩, trivial⟩
    have hcross : h - η < hE.homeo.symm (hα.homeo.symm q.1) := by
      refine (hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 ?_
      rw [← hα.strictMono.lt_iff_lt, ← hα.homeo_apply (hα.homeo.symm q.1),
        Homeomorph.apply_symm_apply, hfix _ (Real.sigmoid_le (by linarith))]
      exact hlo
    have h₂ := hα.agreeOn_cylinder hA' q ⟨hcross, trivial⟩
    exact ⟨h₁.1.trans h₂.1.symm, fun v a => (h₁.2 v a).trans (h₂.2 v a).symm⟩

/-- A submanifold `K` which after the time `h` is the translate by `h - s₀` of `B` is, normalised
and from before the seam on, the image of the normalised `B` under the second map of a seam, if
`B` is a cylinder until after `s₀` and from the time `b` on. -/
theorem agreeOn_seam_right {h s₀ b : ℝ} (hr : |h| + |s₀| + |b| + 2 ≤ r)
    (hβ : IsNormaliser (-1) β) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hb : s₀ ≤ b)
    (hB : SignedSubmanifold.AgreeOn (Iio (s₀ + η) ×ˢ univ) B P.cylinder)
    (hK : SignedSubmanifold.AgreeOn (Ioo (h - η) (h + η) ×ˢ univ) K P.cylinder)
    (hKB : SignedSubmanifold.AgreeOn (Ioi h ×ˢ univ) K (B.translate (h - s₀)))
    (hBQ : SignedSubmanifold.AgreeOn (Ioi b ×ˢ univ) B Q.cylinder)
    (hKQ : SignedSubmanifold.AgreeOn (Ioi (b + (h - s₀)) ×ˢ univ) K Q.cylinder)
    (hshift : ∀ s ∈ Icc (s₀ + η / 2) (b + 1),
      β (Real.sigmoid s) = Real.sigmoid (s + (h - s₀))) :
    SignedSubmanifold.AgreeOn (Ioi (Real.sigmoid (h - η)) ×ˢ univ)
      (K.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm)
      ((B.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm).transport
        (hβ.lineMap V) hβ.contDiff_lineMap hβ.contDiff_lineMap_symm) := by
  set c := h - s₀ with hc
  obtain ⟨hh₁, hh₂⟩ := abs_le.1 (le_refl |h|)
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 (le_refl |s₀|)
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 (le_refl |b|)
  have hh₀ := abs_nonneg h
  have hs₀' := abs_nonneg s₀
  intro q hq
  rcases lt_or_ge q.1 (Real.sigmoid (h + η)) with hlt | hge
  · have h₁ := hE.agreeOn_cylinder hK q ⟨⟨(hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hq.1,
      (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hlt⟩, trivial⟩
    have hcross : hE.homeo.symm (hβ.homeo.symm q.1) < s₀ + η := by
      refine (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 ?_
      rw [← hβ.strictMono.lt_iff_lt, ← hβ.homeo_apply (hβ.homeo.symm q.1),
        Homeomorph.apply_symm_apply, hshift (s₀ + η) ⟨by linarith, by linarith⟩,
        show s₀ + η + c = h + η by rw [hc]; ring]
      exact hlt
    have h₂ := hβ.agreeOn_cylinder (hE.agreeOn_cylinder hB) q ⟨hcross, trivial⟩
    exact ⟨h₁.1.trans h₂.1.symm, fun v a => (h₁.2 v a).trans (h₂.2 v a).symm⟩
  rcases lt_or_ge q.1 (Real.sigmoid (b + c + 3 / 4)) with hlt' | hge'
  · have hadd : ContDiff ℝ ∞ ((Homeomorph.addRight c).prodCongr (Homeomorph.refl V)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hadd' : ContDiff ℝ ∞ ((Homeomorph.addRight c).prodCongr (Homeomorph.refl V)).symm :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have htr : B.translate c = B.transport _ hadd hadd' :=
      (SignedSubmanifold.eq_of_agreeOn_univ (SignedSubmanifold.agreeOn_transport_translate
        hadd hadd' B c isOpen_univ fun z _ => by
          simp [sub_eq_add_neg, Prod.ext_iff, Homeomorph.addRight])).symm
    have h₁ := (hKB.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm) q
      ⟨(hE.lt_symm_iff ⟨by linarith, by linarith⟩).2
        ((Real.sigmoid_strictMono (by linarith)).trans_le hge), trivial⟩
    rw [htr, SignedSubmanifold.transport_transport _ hadd hadd' (hE.lineMap V)
      hE.contDiff_lineMap hE.contDiff_lineMap_symm (hE.contDiff_lineMap.comp hadd)
      (hadd'.comp hE.contDiff_lineMap_symm)] at h₁
    rw [SignedSubmanifold.transport_transport _ hE.contDiff_lineMap hE.contDiff_lineMap_symm
      (hβ.lineMap V) hβ.contDiff_lineMap hβ.contDiff_lineMap_symm
      (hβ.contDiff_lineMap.comp hE.contDiff_lineMap)
      (hE.contDiff_lineMap_symm.comp hβ.contDiff_lineMap_symm)]
    have h₂ := SignedSubmanifold.agreeOn_transport_congr (e := ((Homeomorph.addRight
        c).prodCongr (Homeomorph.refl V)).trans (hE.lineMap V))
      (hE.contDiff_lineMap.comp hadd) (hadd'.comp hE.contDiff_lineMap_symm) B
      ((hE.lineMap V).trans (hβ.lineMap V))
      (hβ.contDiff_lineMap.comp hE.contDiff_lineMap)
      (hE.contDiff_lineMap_symm.comp hβ.contDiff_lineMap_symm)
      (isOpen_Ioo.prod isOpen_univ)
      (U := Ioo (Real.sigmoid (h + η / 2)) (Real.sigmoid (b + c + 1)) ×ˢ univ) (fun z hz => ?_) q
      ⟨⟨(Real.sigmoid_strictMono (by linarith)).trans_le hge,
        hlt'.trans (Real.sigmoid_strictMono (by linarith))⟩, trivial⟩
    · exact ⟨h₁.1.trans h₂.1, fun v a => (h₁.2 v a).trans (h₂.2 v a)⟩
    refine Prod.ext ?_ rfl
    set s := hE.homeo.symm z.1 with hs
    have hs₁' : h + η / 2 < s := (hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hz.1.1
    have hs₂' : s < b + c + 1 := (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hz.1.2
    show s + -c = hE.homeo.symm (hβ.homeo.symm z.1)
    have hz1 : z.1 = Real.sigmoid s := by
      rw [← hE.eq_sigmoid s ⟨by linarith, by linarith⟩, ← hE.homeo_apply, hs,
        Homeomorph.apply_symm_apply]
    have hbz : β (Real.sigmoid (s - c)) = z.1 := by
      rw [hshift _ ⟨by linarith, by linarith⟩, sub_add_cancel, hz1]
    rw [← hbz, ← hβ.homeo_apply, Homeomorph.symm_apply_apply,
      ← hE.eq_sigmoid _ ⟨by linarith, by linarith⟩, ← hE.homeo_apply,
      Homeomorph.symm_apply_apply]
    ring
  · have hlt : Real.sigmoid (b + c + 1 / 2) < q.1 :=
      (Real.sigmoid_strictMono (by linarith)).trans_le hge'
    have h₁ := hE.agreeOn_cylinder hKQ q ⟨lt_trans (show b + c < b + c + 1 / 2 by linarith)
      ((hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hlt), trivial⟩
    have hcross : b + 1 / 2 < hE.homeo.symm (hβ.homeo.symm q.1) := by
      refine (hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 ?_
      rw [← hβ.strictMono.lt_iff_lt, ← hβ.homeo_apply (hβ.homeo.symm q.1),
        Homeomorph.apply_symm_apply, hshift _ ⟨by linarith, by linarith⟩,
        show b + 1 / 2 + c = b + c + 1 / 2 by ring]
      exact hlt
    have h₂ := hβ.agreeOn_cylinder (hE.agreeOn_cylinder hBQ) q
      ⟨lt_trans (show b < b + 1 / 2 by linarith) hcross, trivial⟩
    exact ⟨h₁.1.trans h₂.1.symm, fun v a => (h₁.2 v a).trans (h₂.2 v a).symm⟩

end Bridge.Bord2
