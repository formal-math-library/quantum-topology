/-
A simple curve over a half disc at the line over the α-curves with one simple branch value.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSheet
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets
import Canon.Lemmas.RiemannSurface.SimpleBranchValue

/-!
# A double sheet

If over a half disc at `1 + i t` one value above the axis has one preimage fewer than the genus
and all others as many, a simple curve consists there of `g - 2` sheets and of one double sheet,
which has a coordinate `z` in which the projection is `z + (q - p) - p q / z`.

## Main definitions

* `BorderedFloer.Strips.East.doubleDomain`: the parameters of a double sheet.
* `BorderedFloer.Strips.East.IsDoubleSheet`: a double sheet.

## Main results

* `BorderedFloer.Strips.East.exists_double_sheet`: the decomposition.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips.East

/-- The points of the punctured closed upper half-plane over a half disc of radius `R`. -/
def doubleDomain (p q R : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ 0 ≤ z.im ∧ doubleCover p q z ∈ ball (0 : ℂ) R}

/-- The map to the disc is strictly differentiable on the strip with nonzero derivative. -/
theorem exists_hasStrictDerivAt_toDisc {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ∃ d ≠ (0 : ℂ), HasStrictDerivAt StripCover.toDisc d w := by
  have he : HasStrictDerivAt (fun z : ℂ => Complex.exp (Complex.I * Real.pi * z))
      (Complex.exp (Complex.I * Real.pi * w) * (Complex.I * Real.pi)) w := by
    simpa using ((hasStrictDerivAt_id w).const_mul (Complex.I * Real.pi)).cexp
  refine ⟨_, ?_, HasStrictDerivAt.div (he.sub_const Complex.I) (he.add_const Complex.I)
    (StripCover.exp_add_I_ne_zero hw)⟩
  refine div_ne_zero ?_ (pow_ne_zero _ (StripCover.exp_add_I_ne_zero hw))
  rw [show ∀ e c : ℂ, c * (e + Complex.I) - (e - Complex.I) * c = 2 * Complex.I * c from
    fun e c => by ring]
  simp [Real.pi_ne_zero, Complex.exp_ne_zero]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- A section over the coordinate of a double cover, with the other points over the half disc at
a distance. -/
structure IsDoubleSheet (Pm Pp : Set X) (v : X → ℂ) (t R p q : ℝ) (τ : ℂ → X) : Prop where
  /-- Both branches of the cover are present. -/
  pos : 0 < p ∧ 0 < q
  /-- The section is continuous. -/
  continuousOn : ContinuousOn τ (doubleDomain p q R)
  /-- Different parameters give different points. -/
  injOn : InjOn τ (doubleDomain p q R)
  /-- It is a section over the double cover. -/
  lifts : ∀ z ∈ doubleDomain p q R, τ z ∉ Pm ∪ Pp ∧ v (τ z) = eastPoint t (doubleCover p q z)
  /-- The curve has no other points nearby over the half disc. -/
  isolated : ∀ z ∈ doubleDomain p q R, ∀ᶠ a in 𝓝 (τ z),
    ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, v a = eastPoint t ζ →
      ∃ z' ∈ doubleDomain p q R, doubleCover p q z' = ζ ∧ τ z' = a

/-- **The double sheet.**  Over a half disc with one simple branch value a simple curve consists
of a double sheet and `g - 2` sheets. -/
theorem exists_double_sheet (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {t R : ℝ}
    (hR : R ≤ 1) {b : ℂ} (hb : b ∈ ball (0 : ℂ) R) (hbim : 0 < b.im)
    (hfull : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ≠ b →
      {a | a ∉ Pm ∪ Pp ∧ v a = eastPoint t ζ}.ncard = H.genus)
    (hb1 : {a | a ∉ Pm ∪ Pp ∧ v a = eastPoint t b}.ncard + 1 = H.genus) :
    ∃ (p q : ℝ) (τ : ℂ → X) (σ : Fin (H.genus - 2) → ℂ → X),
      b = ⟨q - p, 2 * √(p * q)⟩ ∧ IsDoubleSheet Pm Pp v t R p q τ ∧
      (∀ i, IsSheet Pm Pp v t R (σ i)) ∧
      (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => σ i ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ z ∈ doubleDomain p q R, ∀ i,
        σ i ζ ≠ τ z) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pm ∪ Pp → v a = eastPoint t ζ →
        (∃ z ∈ doubleDomain p q R, doubleCover p q z = ζ ∧ τ z = a) ∨ ∃ i, σ i ζ = a := by
  classical
  have := h.source.1
  have := h.source.2
  obtain ⟨hf, hnc, hcount, hcirc⟩ := h.exists_fibre_count
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hdg : d = H.genus := by
    rw [← (hd 1 (by simp)).2 fun a ha => hcirc a (by rw [ha, norm_one]),
      hcount 1 (by simp) fun a ha => hcirc a (by rw [ha, norm_one])]
  subst hdg
  set f := StripCover.completion v Pm Pp
  set g : ℂ → ℂ := StripCover.toDisc ∘ eastPoint t with hg
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} with hD
  set K : Set ℂ := closedBall (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} with hK
  have hDK : D ⊆ K := inter_subset_inter_left _ ball_subset_closedBall
  have hre : ∀ ζ ∈ K, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_closedBall_zero_iff.1 hζ.1).trans hR) hζ.2
  have hgc : ContinuousOn g K := fun ζ hζ =>
    ((exists_hasStrictDerivAt_toDisc (hre ζ hζ)).choose_spec.2.hasDerivAt.continuousAt.comp
      (continuous_eastPoint t).continuousAt).continuousWithinAt
  have hgi : InjOn g K := fun a ha a' ha' he =>
    eastPoint_injective t (StripCover.toDisc_inj (hre a ha) (hre a' ha') he)
  set gi : ℂ → ℂ := Function.invFunOn g K
  have hli : LeftInvOn gi g K := hgi.leftInvOn_invFunOn
  have hgic : ContinuousOn gi (g '' K) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨g '' (K ∩ C), ?_, ?_⟩
    · refine (IsCompact.image_of_continuousOn ?_ (hgc.mono inter_subset_left)).isClosed
      exact ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const Complex.continuous_im)).inter_right hC
    · ext w
      constructor
      · rintro ⟨hw, ζ, hζ, rfl⟩
        exact ⟨⟨ζ, ⟨hζ, by rwa [mem_preimage, hli hζ] at hw⟩, rfl⟩, ⟨ζ, hζ, rfl⟩⟩
      · rintro ⟨⟨ζ, ⟨hζ, hC'⟩, rfl⟩, -⟩
        exact ⟨by rwa [mem_preimage, hli hζ], ⟨ζ, hζ, rfl⟩⟩
  have hbD : b ∈ D := ⟨hb, show (0 : ℝ) ≤ b.im from hbim.le⟩
  have hDb : D ∈ 𝓝 b := inter_mem (isOpen_ball.mem_nhds hb)
    (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hbim)
      fun w (hw : 0 < w.im) => (show (0 : ℝ) ≤ w.im from hw.le))
  have hgb : g '' D ∈ 𝓝 (g b) := by
    obtain ⟨e, he0, he⟩ := exists_hasStrictDerivAt_toDisc (hre b (hDK hbD))
    have he' : HasStrictDerivAt g (e * Complex.I) b := by
      refine he.comp b ?_
      have h := ((hasStrictDerivAt_id b).const_mul Complex.I).const_add
        (1 + (t : ℂ) * Complex.I)
      rw [mul_one] at h
      exact h
    rw [← he'.map_nhds_eq (mul_ne_zero he0 Complex.I_ne_zero)]
    exact image_mem_map hDb
  have hfib : ∀ ζ ∈ D, f ⁻¹' {g ζ} = {a | a ∉ Pm ∪ Pp ∧ v a = eastPoint t ζ} := fun ζ hζ =>
    h.isStripMap.completion_fibre (hre ζ (hDK hζ))
  obtain ⟨y₀, S, s, hy₀, hy₀S, hSC, hSc, hS₀, hS2, hSo, hs, hsi, hall, hsimple⟩ :=
    hf.exists_split hnc (fun w hw => (hd w hw).1)
      ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)) hDb (hgc.mono hDK)
      (hgic.mono (image_mono hDK)) (fun a ha => hli (hDK ha)) hgb
      (fun ζ hζ => StripCover.norm_toDisc_le (hre ζ (hDK hζ)))
      (fun ζ hζ hne => by rw [hfib ζ hζ]; exact hfull ζ hζ hne)
      (by rw [hfib b hbD]; exact hb1)
  -- the coordinate of the half disc on the curve
  set cd : X → ℂ := fun a => -Complex.I * (v a - 1 - t * Complex.I)
  have hcd : ∀ a ζ, v a = eastPoint t ζ → cd a = ζ := fun a ζ hv => by
    simp only [cd, hv, eastPoint]
    linear_combination (-ζ) * Complex.I_mul_I
  have hover : ∀ a, f a ∈ g '' D → a ∉ Pm ∪ Pp ∧ v a = eastPoint t (cd a) ∧ cd a ∈ D ∧
      f a = g (cd a) := by
    rintro a ⟨ζ, hζ, he⟩
    obtain ⟨h1, h2⟩ := (hfib ζ hζ).subset he.symm
    rw [hcd a ζ h2]
    exact ⟨h1, h2, hζ, he.symm⟩
  have hPo : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  have hcdc : ∀ a, a ∉ Pm ∪ Pp → ContinuousAt cd a := fun a ha => by
    have := h.continuous.2.continuousAt (hPo.mem_nhds ha)
    fun_prop
  have hfc : ∀ a, a ∉ Pm ∪ Pp → ∀ ζ ∈ D, v a = eastPoint t ζ → f a = g ζ := fun a ha ζ hζ hv =>
    (hfib ζ hζ).symm.subset ⟨ha, hv⟩
  -- the sheets
  have hsheet : ∀ i, IsSheet Pm Pp v t R (s i) := fun i => by
    refine ⟨(hs i).1, fun ζ hζ => (hfib ζ hζ).subset ((hs i).2 ζ hζ).1, fun ζ hζ => ?_⟩
    have hfs := ((hs i).2 ζ hζ).1
    obtain ⟨U, -, hUo, hsU, hUinj, -⟩ := hsimple (s i ζ) (hfs ▸ mem_image_of_mem g hζ)
      (fun e => ((hs i).2 ζ hζ).2 (e ▸ hy₀S)) univ univ_mem
    obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (((hs i).1 ζ hζ).preimage_mem_nhdsWithin (hUo.mem_nhds hsU))
    obtain ⟨hP, hv⟩ := (hfib ζ hζ).subset hfs
    filter_upwards [(hcdc _ hP).preimage_mem_nhds ((hcd _ ζ hv).symm ▸ hN), hUo.mem_nhds hsU,
      hPo.mem_nhds hP] with a haN haU haP ζ' hζ' hva
    have hU' : s i ζ' ∈ U := hNs ⟨by rw [← hcd a ζ' hva]; exact haN, hζ'⟩
    exact hUinj hU' haU (((hs i).2 ζ' hζ').1.trans (hfc a haP ζ' hζ' hva).symm)
  -- the coordinate on the double sheet
  have hmS : ∀ a ∈ S, a ∉ Pm ∪ Pp ∧ v a = eastPoint t (cd a) ∧ cd a ∈ D ∧ f a = g (cd a) :=
    fun a ha => hover a (hSC a ha)
  have hcdS : ContinuousOn cd S := fun a ha => (hcdc a (hmS a ha).1).continuousWithinAt
  have hfib₂ : ∀ ζ ∈ D, {a ∈ S | cd a = ζ} = {a ∈ S | f a = g ζ} := fun ζ hζ => by
    ext a
    refine and_congr_right fun ha => ⟨fun e => e ▸ (hmS a ha).2.2.2, fun e => ?_⟩
    exact hgi (hDK (hmS a ha).2.2.1) (hDK hζ) ((hmS a ha).2.2.2.symm.trans e)
  have hopen : ∀ a ∈ S, a ≠ y₀ → ∀ N ∈ 𝓝 a, ∀ᶠ ζ in 𝓝[D] cd a, ∃ a' ∈ N ∩ S, cd a' = ζ := by
    intro a ha hne N hN
    obtain ⟨U, hUN, -, -, -, hev⟩ := hsimple a (hSC a ha) hne _ (inter_mem hN (hSo a ha))
    have hev' : ∀ᶠ ζ in 𝓝[D] cd a, ‖g ζ‖ ≤ 1 → ∃ a' ∈ U, f a' = g ζ := by
      refine Tendsto.eventually (p := fun w => ‖w‖ ≤ 1 → ∃ a' ∈ U, f a' = w)
        ((hgc.mono hDK) (cd a) (hmS a ha).2.2.1) ?_
      rwa [← (hmS a ha).2.2.2]
    filter_upwards [hev', self_mem_nhdsWithin] with ζ hζ hζD
    obtain ⟨a', ha', he⟩ := hζ (StripCover.norm_toDisc_le (hre ζ (hDK hζD)))
    obtain ⟨h1, h2⟩ := hUN ha'
    have haS : a' ∈ S := h2 (he ▸ mem_image_of_mem g hζD)
    refine ⟨a', ⟨h1, haS⟩, ?_⟩
    exact hgi (hDK (hmS a' haS).2.2.1) (hDK hζD) ((hmS a' haS).2.2.2.symm.trans he)
  obtain ⟨p, q, hp, hq, hbpq, z, hzc, hzi, hzS, hzsurj⟩ := exists_coordinate hb hbim hcdS
    (fun a ha => (hmS a ha).2.2.1) hy₀S (hgi (hDK (hmS y₀ hy₀S).2.2.1) (hDK hbD)
      ((hmS y₀ hy₀S).2.2.2.symm.trans hy₀))
    (fun a ha e => hS₀ a ha (by rw [(hmS a ha).2.2.2, e]))
    (fun ζ hζ hne => by rw [hfib₂ ζ hζ]; exact hS2 ζ hζ hne)
    (fun a ha hne => by
      obtain ⟨U, -, hUo, haU, hUinj, -⟩ := hsimple a (hSC a ha) hne univ univ_mem
      exact ⟨U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds haU)) self_mem_nhdsWithin,
        fun c hc c' hc' e => hUinj hc.1 hc'.1 (by
          rw [(hmS c hc.2).2.2.2, (hmS c' hc'.2).2.2.2, e])⟩)
    (fun a ha hne N hN => by
      obtain ⟨N', hN', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
      exact (hopen a ha hne N' hN').mono fun ζ ⟨a', ha', he⟩ => ⟨a', hsub ha', he⟩)
    hSc
  have : Nonempty X := ⟨y₀⟩
  set τ : ℂ → X := Function.invFunOn z S
  have hτ : ∀ w ∈ doubleDomain p q R, τ w ∈ S ∧ z (τ w) = w := fun w hw =>
    Function.invFunOn_pos (hzsurj w hw.1 hw.2.1 hw.2.2)
  have hτcd : ∀ w ∈ doubleDomain p q R, cd (τ w) = doubleCover p q w := fun w hw => by
    conv_rhs => rw [← (hτ w hw).2]
    exact ((hzS _ (hτ w hw).1).2.2).symm
  have hzdom : ∀ a ∈ S, z a ∈ doubleDomain p q R := fun a ha =>
    ⟨(hzS a ha).1, (hzS a ha).2.1, by rw [(hzS a ha).2.2]; exact (hmS a ha).2.2.1.1⟩
  have hτz : ∀ a ∈ S, τ (z a) = a := fun a ha =>
    hzi (hτ _ (hzdom a ha)).1 ha (hτ _ (hzdom a ha)).2
  have hdc : ∀ w ∈ doubleDomain p q R, doubleCover p q w ∈ D := fun w hw =>
    ⟨hw.2.2, doubleCover_im_nonneg hp.le hq.le hw.2.1⟩
  have hlifts : ∀ w ∈ doubleDomain p q R,
      τ w ∉ Pm ∪ Pp ∧ v (τ w) = eastPoint t (doubleCover p q w) := fun w hw => by
    rw [← hτcd w hw]
    exact ⟨(hmS _ (hτ w hw).1).1, (hmS _ (hτ w hw).1).2.1⟩
  refine ⟨p, q, τ, s, hbpq, ⟨⟨hp, hq⟩, fun w₀ hw₀ => ?_, fun a ha a' ha' e => ?_, hlifts,
    fun w hw => ?_⟩, hsheet, hsi, fun ζ hζ w hw i e => ((hs i).2 ζ hζ).2 (e ▸ (hτ w hw).1),
    fun ζ hζ a ha hva => ?_⟩
  · -- continuity, by compactness
    refine tendsto_nhds_of_unique_mapClusterPt fun a hcl => ?_
    have hfa : f a = g (doubleCover p q w₀) := by
      refine eq_of_nhds_neBot
        (ClusterPt.mono (hcl.tendsto_comp (hf.continuous.tendsto a)) ?_)
      have hc : ContinuousWithinAt (fun w => g (doubleCover p q w)) (doubleDomain p q R) w₀ :=
        ((hgc.mono hDK) _ (hdc w₀ hw₀)).comp
          (hasDerivAt_doubleCover hw₀.1).continuousAt.continuousWithinAt hdc
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hfc _ (hlifts w hw).1 _ (hdc w hw) (hlifts w hw).2).symm
    obtain ⟨haP, hva⟩ := (hfib _ (hdc w₀ hw₀)).subset hfa
    rcases hall _ (hdc w₀ hw₀) a hfa with haS | ⟨i, hi⟩
    · refine (hτz a haS).symm.trans (congrArg τ ?_)
      by_contra hne
      obtain ⟨O, O', hO, hO', ha', hw', hdis⟩ := t2_separation hne
      obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((hzc a haS).preimage_mem_nhdsWithin (hO.mem_nhds ha'))
      obtain ⟨w, hwN, hwO, hwd⟩ := ((hcl.frequently hN).and_eventually
        ((eventually_mem_set.2 (nhdsWithin_le_nhds (hO'.mem_nhds hw'))).and
          eventually_mem_nhdsWithin)).exists
      have := hNs ⟨hwN, (hτ w hwd).1⟩
      rw [mem_preimage, (hτ w hwd).2] at this
      exact disjoint_left.1 hdis this hwO
    · have hnot : ∀ᶠ c in 𝓝 a, f c ∈ g '' D → c ∉ S := by
        rw [← hi]
        filter_upwards [(hsheet i).isolated _ (hdc w₀ hw₀)] with c hc hcD hcS
        obtain ⟨-, hv', hD', -⟩ := hmS c hcS
        exact ((hs i).2 _ hD').2 ((hc _ hD' hv').symm ▸ hcS)
      obtain ⟨w, hw1, hw2⟩ := ((hcl.frequently hnot).and_eventually
        eventually_mem_nhdsWithin).exists
      exact absurd (hτ w hw2).1 (hw1 (hSC _ (hτ w hw2).1))
  · rw [← (hτ a ha).2, ← (hτ a' ha').2, e]
  · filter_upwards [hSo _ (hτ w hw).1, hPo.mem_nhds (hlifts w hw).1] with a haS haP ζ hζ hva
    have haS' : a ∈ S := haS (hfc a haP ζ hζ hva ▸ mem_image_of_mem g hζ)
    exact ⟨z a, hzdom a haS', (hzS a haS').2.2.trans (hcd a ζ hva), hτz a haS'⟩
  · rcases hall ζ hζ a (hfc a ha ζ hζ hva) with haS | hi
    · exact Or.inl ⟨z a, hzdom a haS, (hzS a haS).2.2.trans (hcd a ζ hva), hτz a haS⟩
    · exact Or.inr hi

end BorderedFloer.Strips.East
