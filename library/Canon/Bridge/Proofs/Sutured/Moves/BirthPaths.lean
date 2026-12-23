/-
Inserted births near a birth of a family on a manifold that need not be compact.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Blend
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.ChartFunctions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthDefs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthNormal

/-!
# Births changed only nearby and only slightly

At a birth of a family on a three-manifold without boundary, compact or not, two members at times
on opposite sides are joined by paths of Morse functions to two functions which differ by an
inserted birth.  Outside a given neighbourhood of the birth only the time changes along the paths,
and everywhere the functions stay within a given distance of the family.  So bounds on the values
and germs at infinity are kept.

## Main definitions

* `Sutured.Moves.IsBirthPath F t₀ δ ε C f g T Q`: such a path, with the times `T`.

## Main results

* `Sutured.Moves.exists_isBirth_paths`: the inserted birth and the three paths.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Sutured.Moves

open Canon Canon.BirthModel Canon.BirthJet BordismPresentation

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {F : ℝ → P → ℝ} {t₀ : ℝ} {z : P}

/-- A smooth path from `f` to `g` through Morse functions that differ by less than `ε` from the
members of `F` at the times `T`, less than `δ` from `t₀`, and not at all outside `C`. -/
structure IsBirthPath (F : ℝ → P → ℝ) (t₀ δ ε : ℝ) (C : Set P) (f g : P → ℝ) (T : ℝ → ℝ)
    (Q : ℝ → P → ℝ) : Prop where
  /-- The times are smooth. -/
  contDiff_time : ContDiff ℝ ∞ T
  /-- The times are near that of the birth. -/
  time : ∀ m ∈ Icc (0 : ℝ) 1, |T m - t₀| < δ
  /-- The path is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry Q)
  /-- The members are Morse. -/
  isMorse : ∀ m ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 3) (Q m)
  /-- Outside `C` only the time changes. -/
  eq_outside : ∀ m, ∀ x ∉ C, Q m x = F (T m) x
  /-- The change is small. -/
  near : ∀ m ∈ Icc (0 : ℝ) 1, ∀ x, |Q m x - F (T m) x| < ε
  /-- The start. -/
  map_zero : Q 0 = f
  /-- The end. -/
  map_one : Q 1 = g

variable [T2Space P]

/-- **Births are inserted births, slightly and nearby.** Near a birth which is the only degenerate
point at nearby times there are two times on opposite sides whose members are joined by paths,
which change the family only in a given neighbourhood and by less than `ε`, to two functions
differing by a birth of scale less than `ε` inserted in that neighbourhood. -/
theorem exists_isBirth_paths (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint 3 F t₀ z)
    (hnd : ∀ᶠ t in 𝓝 t₀, ∀ x, (t, x) ≠ (t₀, z) → IsCriticalPoint (𝓡 3) (F t) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t) x)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {C : Set P} (hC : C ∈ 𝓝 z) :
    ∃ (s s' a c : ℝ) (ψ : OpenPartialHomeomorph P Space) (G G' H : P → ℝ) (t₁ t₂ : ℝ),
      |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧ a < ε ∧
      IsBirth G G' s s' a c ψ ∧ ψ.source ⊆ C ∧ (∀ x, |G x - F t₁ x| < ε) ∧
      (∃ T Q, IsBirthPath F t₀ δ ε C (F t₁) G T Q) ∧
      (∃ T Q, IsBirthPath F t₀ δ ε C H G' T Q) ∧
      ∃ T Q, IsBirthPath F t₀ δ ε C H (F t₂) T Q := by
  -- normal coordinates inside the neighbourhood
  obtain ⟨e, he, hze, hj⟩ := hb
  obtain ⟨s, s', A, κ, L, hs, hs', hA, hκ, hn₀⟩ := exists_isNormalBirth_of_isBirthJet e.open_target
    (contDiffOn_familyInChart hF he) (e.map_source hze) hj
  set S : Space ≃ₜ Space := (Homeomorph.addLeft (-e z)).trans L.symm.toHomeomorph
  have hS : ContDiff ℝ ∞ S := L.symm.contDiff.comp (contDiff_const.add contDiff_id)
  have hS' : ContDiff ℝ ∞ S.symm := by
    show ContDiff ℝ ∞ fun p => -(-e z) + L p
    fun_prop
  set φ := (e.transHomeomorph S).restr (interior C)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P := restr_mem_maximalAtlas _
    (transHomeomorph_mem_maximalAtlas_of_contDiff he S hS hS') isOpen_interior
  have hzφ : z ∈ φ.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior]
    exact ⟨hze, mem_interior_iff_mem_nhds.2 hC⟩
  have hφz : φ z = 0 := by simp [φ, S]
  have h0 : φ.symm 0 = z := by rw [← hφz, φ.left_inv hzφ]
  have hsymm : ∀ p, φ.symm p = e.symm (e z + L p) := fun p => by
    show e.symm (-(-e z) + L p) = _
    rw [neg_neg]
  set h : ℝ × Space → ℝ := fun q => A * F (t₀ + κ * q.1) (φ.symm q.2) with hh
  have hn : IsNormalBirth h φ.target s s' := by
    have he' : h = fun q => A * F (t₀ + κ * q.1) (e.symm (e z + L q.2)) := by
      funext q
      simp only [hh, hsymm]
    exact
    { isOpen := φ.open_target
      zero_mem := hφz ▸ φ.map_source hzφ
      smooth := he' ▸ hn₀.smooth.mono (prod_mono_right fun y hy => by
        have : -(-e z) + L y ∈ e.target := hy.1
        rwa [neg_neg] at this)
      critical := he' ▸ hn₀.critical
      hessian := he' ▸ hn₀.hessian
      third := he' ▸ hn₀.third
      time := he' ▸ hn₀.time }
  -- the three paths of parameters
  set γ₁ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 0, 1)
  set γ₂ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 1, 1)
  set γ₃ : ℝ → ℝ × ℝ × ℝ := fun m => (0, 1 - m, 1 - 2 * m)
  set R : Set (ℝ × ℝ × ℝ) := γ₁ '' Icc 0 1 ∪ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1)
  have hR : IsCompact R := (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))
  have hRm : ∀ q ∈ R, IsModel s s' q := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [isModel_flat s s' m, isModel_height_zero s s' m, isModel_height s s' hm]
  have hRτ : ∀ q ∈ R, |q.2.2| ≤ 1 := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;>
      simp only [γ₁, γ₂, γ₃, mem_Icc] at hm ⊢ <;> rw [abs_le] <;> constructor <;>
      linarith [hm.1, hm.2]
  -- a small scale
  obtain ⟨η, hη, hηnd⟩ := Metric.eventually_nhds_iff.1 hnd
  obtain ⟨d, hd, hblend, hsmall, hdδ, hdη, hda⟩ : ∃ d, 0 < d ∧
      (∀ q ∈ R, ∀ p ∈ closedBall (0 : Space) 512, scale d p ∈ φ.target ∧
        (fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2)) p = 0 →
          Injective (fderiv ℝ (fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2))) p))) ∧
      (∀ q ∈ R, ∀ p ∈ closedBall (0 : Space) 512, |blendTerm h A s s' d q p| < ε) ∧
      |κ| * |d| ^ 4 < δ ∧ |κ| * |d| ^ 4 < η ∧ d ^ 6 / A < ε := by
    have hc : Continuous fun d : ℝ => |κ| * |d| ^ 4 := by fun_prop
    have hc' : Continuous fun d : ℝ => d ^ 6 / A := by fun_prop
    obtain ⟨d, ⟨h1, h2⟩, h3, h4, h5⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((hn.eventually_forall_blend hs hs' hR hRm 512).and
        (eventually_forall_blendTerm_small hn hA.ne' hR 512 univ_mem hε))).and
      ((((hc.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hδ)).and
        (((hc.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hη)).and
          ((hc'.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hε))))
        |>.filter_mono nhdsWithin_le_nhds) |>.exists
    exact ⟨d, h1, h2.1, fun q hq p hp => (h2.2 q hq p hp).2.2, h3, h4, h5⟩
  set T : ℝ → ℝ := fun τ => t₀ + κ * (d ^ 4 * τ)
  have hT : ∀ τ : ℝ, |τ| ≤ 1 → |T τ - t₀| ≤ |κ| * |d| ^ 4 := fun τ hτ => by
    simp only [T, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hτ) (abs_nonneg κ)
  set ψ := φ.transHomeomorph (scaleHomeomorph hd.ne')
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hφ _ (scale d⁻¹).contDiff (scale d).contDiff
  have hψs : ∀ p, ψ.symm p = φ.symm (scale d p) := fun p => rfl
  have hψC : ψ.source ⊆ C := fun x hx => by
    have hx' : x ∈ φ.source := hx
    rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior] at hx'
    exact interior_subset hx'.2
  have hK : closedBall (0 : Space) 512 ⊆ ψ.target := fun p hp =>
    (hblend (γ₁ 0) (.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))) p hp).1
  set a := d ^ 6 / A
  have ha : 0 < a := by positivity
  set Φ : ℝ × ℝ × ℝ → P → ℝ := fun q x =>
    F (T q.2.2) x + ψ.source.indicator (fun x => blendTerm h A s s' d q (ψ x)) x
  have hsmooth : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun w : ℝ × P => Φ (γ w.1) w.2 := fun γ hγ => by
    refine ContMDiff.add ?_ (HandleCalculus.contMDiff_indicator_chart (n := 2) hψ
      (X := fun w => blendTerm h A s s' d (γ w.1) w.2)
      (contDiffOn_blendTerm hn.zero_mem hn.smooth A s s' d hγ) (isCompact_closedBall _ _) hK
      fun m p _ hp => blendTerm_eq_zero _ ?_)
    · exact hF.comp (((by fun_prop : ContDiff ℝ ∞ fun m => T (γ m).2.2).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
    · rw [mem_closedBall_zero_iff, not_le] at hp
      linarith
  have hval : ∀ q, ∀ p ∈ ψ.target, Φ q (ψ.symm p) =
      a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) p + F (T q.2.2) z := fun q p hp => by
    simp only [Φ, indicator_of_mem (ψ.map_target hp), ψ.right_inv hp, blendTerm]
    rw [hψs, show F (T q.2.2) (φ.symm (scale d p)) =
      a * rescaled h d q.2.2 p + F (T q.2.2) z by
        simp only [rescaled, hh, a, T, h0]; field_simp; ring]
    simp only [a]
    ring
  have hcore : ∀ q x, x ∉ ψ.symm '' closedBall 0 512 →
      ψ.source.indicator (fun x => blendTerm h A s s' d q (ψ x)) x = 0 := fun q x hx =>
    indicator_apply_eq_zero.2 fun hxs => blendTerm_eq_zero _ <| by
      by_contra! hlt
      exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (by linarith), ψ.left_inv hxs⟩
  have hcl : IsClosed (ψ.symm '' closedBall 0 512) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hK)).isClosed
  have hmorse : ∀ q ∈ R, IsMorseFunction (𝓡 3) (Φ q) := fun q hq => by
    refine HandleCalculus.isMorseFunction_of_eq_blend (n := 2) hψ ?_ hK (f₀ := F (T q.2.2))
      (fun x hx => ?_) (fun x hx => ?_) ha.ne' (hval q) fun p hp => (hblend q hq p hp).2
    · exact (hsmooth (fun _ => q) contDiff_const).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    · filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      simp [Φ, hcore q y hy]
    · refine hηnd (lt_of_le_of_lt (hT _ (hRτ q hq)) hdη) x fun e' => hx ⟨0, by simp, ?_⟩
      rw [hψs, map_zero, h0]
      exact (congrArg Prod.snd e').symm
  have hnear : ∀ q ∈ R, ∀ x, |Φ q x - F (T q.2.2) x| < ε := fun q hq x => by
    simp only [Φ, add_sub_cancel_left]
    by_cases hx : x ∈ ψ.symm '' closedBall 0 512
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [indicator_of_mem (ψ.map_target (hK hp)), ψ.right_inv (hK hp)]
      exact hsmall q hq p hp
    · rw [hcore q x hx, abs_zero]
      exact hε
  have hpath : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → γ '' Icc 0 1 ⊆ R →
      ∀ f g, Φ (γ 0) = f → Φ (γ 1) = g →
      IsBirthPath F t₀ δ ε C f g (fun m => T (γ m).2.2) fun m => Φ (γ m) :=
    fun γ hγ hγR f g hf hg =>
      ⟨by fun_prop, fun m hm => (hT _ (hRτ _ (hγR (mem_image_of_mem _ hm)))).trans_lt hdδ,
        hsmooth γ hγ, fun m hm => hmorse _ (hγR (mem_image_of_mem _ hm)),
        fun m x hx => by simp [Φ, indicator_of_notMem (fun h => hx (hψC h))],
        fun m hm x => hnear _ (hγR (mem_image_of_mem _ hm)) x, hf, hg⟩
  have p₁ := hpath γ₁ (by fun_prop) subset_union_left
  have p₂ := hpath γ₂ (by fun_prop) (subset_union_left.trans subset_union_right)
  have p₃ := hpath γ₃ (by fun_prop) (subset_union_right.trans subset_union_right)
  have e1 : Φ (γ₁ 0) = F (T 1) := funext fun x => by simp [Φ, γ₁, blendTerm, blend]
  have e2 : Φ (γ₃ 1) = F (T (-1)) := funext fun x => by
    simp [Φ, γ₃, blendTerm, blend, show (1 : ℝ) - 2 = -1 by norm_num]
  have e3 : Φ (γ₂ 0) = Φ (γ₃ 0) := by simp [γ₂, γ₃]
  have ho : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 200) := ψ.isOpen_inter_preimage isOpen_ball
  have hsrc : ∀ x, x ∈ (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200)).source ↔
      x ∈ ψ.source ∧ ‖ψ x‖ < 200 := fun x => by
    rw [ψ.restr_source' _ ho]
    simp
  have hin : ∀ q x, x ∈ ψ.source → Φ q x =
      a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) (ψ x) + F (T q.2.2) z := fun q x hx => by
    simpa [ψ.left_inv hx] using hval q _ (ψ.map_source hx)
  refine ⟨s, s', a, F (T 1) z, ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200), Φ (γ₁ 1), Φ (γ₂ 1),
    Φ (γ₃ 0), T 1, T (-1), (hT 1 (by norm_num)).trans_lt hdδ,
    (hT (-1) (by norm_num)).trans_lt hdδ,
    by simp only [T]; nlinarith [mul_self_pos.2 (mul_ne_zero hκ (pow_ne_zero 4 hd.ne'))], hda,
    ⟨hs, hs', ha, restr_mem_maximalAtlas' hψ ho, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩, fun x hx => hψC ((hsrc x).1 hx).1, ?_,
    ⟨_, _, p₁ _ _ e1 rfl⟩, ⟨_, _, p₂ _ _ e3 rfl⟩, ⟨_, _, p₃ _ _ rfl e2⟩⟩
  · have hp' : ‖p‖ < 200 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by norm_num)
    have hpt : p ∈ ψ.target := hK (mem_closedBall_zero_iff.2 (by linarith))
    rw [OpenPartialHomeomorph.restr_target, ho.interior_eq]
    exact ⟨hpt, ψ.map_target hpt, by simpa [ψ.right_inv hpt] using hp'⟩
  · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
    rw [hin _ x hx]
    simp [γ₁, blend, blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
  · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
    rw [hin _ x hx]
    simp [γ₂, blend, height, coeff, flat, birthBump,
      blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
    left
    ring
  · by_cases hxs : x ∈ ψ.source
    · have hb0 : cutoff (ψ x) = 0 := cutoff_eq_zero (by
        have := not_lt.1 fun hlt => hx ((hsrc x).2 ⟨hxs, hlt⟩)
        nlinarith)
      simp [Φ, γ₁, γ₂, indicator_of_mem hxs, blendTerm, blend, birthBump, hb0]
    · simp [Φ, γ₁, γ₂, indicator_of_notMem hxs]
  · exact fun x => hnear _ (.inl (mem_image_of_mem γ₁ (right_mem_Icc.2 zero_le_one))) x

end Sutured.Moves

end
