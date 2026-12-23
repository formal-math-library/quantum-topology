/-
The circle at the first puncture of a piece carried to a small circle about its basepoint.
-/
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily

/-!
# Slides of a boundary circle of a piece to a small circle

In a plane model of the piece of a basepoint let the circle at the puncture zero be at no other
puncture.  It slides over the circles at the other punctures to a round circle about all of them
and goes on by isotopy to the boundary of a small disc about the basepoint, through pointed
families and off half of that disc.

## Main definitions

* `FloerAnalysis.INV.IsFamilyStepOff w b γ γ'`: a step which avoids `b` too.

## Main results

* `FloerAnalysis.INV.IsPieceModel.exists_slides`.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {k d : ℕ} {w : Fin k → X}
  {γ γ' : Fin d → Circle → X}

/-- One isotopy or handleslide between pointed families off the basepoints and the set `b`. -/
def IsFamilyStepOff (w : Fin k → X) (b : Set X) (γ γ' : Fin d → Circle → X) : Prop :=
  IsPointedFamily w γ ∧ IsPointedFamily w γ' ∧
    (IsSmoothCircleIsotopy (range w ∪ b) γ γ' ∨ IsSmoothHandleslide (range w ∪ b) γ γ')

/-- A step off a set is off every smaller set. -/
theorem IsFamilyStepOff.mono {b b' : Set X} (hb : b' ⊆ b) (h : IsFamilyStepOff w b γ γ') :
    IsFamilyStepOff w b' γ γ' := by
  have hsub : range w ∪ b' ⊆ range w ∪ b := union_subset_union_right _ hb
  refine ⟨h.1, h.2.1, h.2.2.imp ?_ ?_⟩
  · rintro ⟨F, hF, h0, h1, ht⟩
    exact ⟨F, hF, h0, h1, fun t hmem =>
      ⟨fun i => ⟨((ht t hmem).1 i).1, ((ht t hmem).1 i).2.mono_right hsub⟩, (ht t hmem).2⟩⟩
  · rintro ⟨σ, i, j, hij, hσ, U, Q, hU, hQU, hQi, hQc, hQd, hQa, hQ⟩
    exact ⟨σ, i, j, hij, hσ, U, Q, hU, hQU, hQi, hQc, hQd, hQa.mono_right hsub, hQ⟩

/-- A step off a set is a step. -/
theorem IsFamilyStepOff.isFamilyStep {b : Set X} (h : IsFamilyStepOff w b γ γ') :
    IsFamilyStep w γ γ' := by
  have h' := h.mono (empty_subset b)
  rw [IsFamilyStepOff, union_empty] at h'
  exact h'

/-- A moving circle disjoint from the others of a family is an isotopy of the family. -/
theorem isSmoothCircleIsotopy_update {avoid : Set X} {i : Fin d}
    (hγ : IsPointedFamily w γ) (hγa : ∀ l, l ≠ i → Disjoint (range (γ l)) avoid)
    {F : ℝ × Circle → X} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ F)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => F (t, u)) ∧
      Disjoint (range fun u => F (t, u)) avoid ∧
      ∀ l, l ≠ i → Disjoint (range (γ l)) (range fun u => F (t, u)))
    {c c' : Circle → X} (hc : range c = range fun u => F (0, u))
    (hc' : range c' = range fun u => F (1, u)) :
    IsSmoothCircleIsotopy avoid (update γ i c) (update γ i c') := by
  refine ⟨fun l p => if l = i then F p else γ l p.2, fun l => ?_, ?_, ?_, fun t hmem => ?_⟩
  · by_cases hl : l = i
    · simpa [hl] using hF
    · simpa [hl, Function.comp_def] using (hγ.isSmoothEmbedding l).contMDiff.comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) (n := ∞))
  · congr 1
    funext l
    by_cases hl : l = i
    · subst hl
      simpa using hc.symm
    · simp [hl]
  · congr 1
    funext l
    by_cases hl : l = i
    · subst hl
      simpa using hc'.symm
    · simp [hl]
  · obtain ⟨h1, h2, h3⟩ := ht t hmem
    refine ⟨fun l => ?_, fun l l' hll => ?_⟩
    · by_cases hl : l = i
      · simpa [hl] using And.intro h1 h2
      · simpa [hl] using And.intro (hγ.isSmoothEmbedding l) (hγa l hl)
    · by_cases hl : l = i <;> by_cases hl' : l' = i
      · exact absurd (hl.trans hl'.symm) hll
      · simpa [hl, hl'] using (h3 l' hl').symm
      · simpa [hl, hl'] using h3 l hl
      · simpa [hl, hl'] using hγ.disjoint hll

variable [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {j : Fin k} {N : ℕ} {f : ℂ → X} {idx : ℕ → Fin d}

/-- If the circle at the puncture zero is at no other puncture, isotopies and handleslides off
half of a small disc about the basepoint carry it to the boundary of that disc. -/
theorem IsPieceModel.exists_slides (h : IsPieceModel w γ j N f idx) (hγ : IsPointedFamily w γ)
    (h0 : ∀ l, 1 ≤ l → l ≤ N → idx l ≠ idx 0) {U : Set X} (hU : U ∈ 𝓝 (w j)) :
    ∃ (γ' : Fin d → Circle → X) (ψ : ℂ → X) (O : Set ℂ), BP.IsDisc ψ O ∧ closedBall 0 2 ⊆ O ∧
      ψ 0 = w j ∧
      ψ '' closedBall 0 2 ⊆ U ∩ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j) ∧
      Relation.ReflTransGen (IsFamilyStepOff w (ψ '' closedBall 0 (1 / 2))) γ γ' ∧
      (∀ l, l ≠ idx 0 → range (γ' l) = range (γ l)) ∧
      range (γ' (idx 0)) = ψ '' sphere 0 1 := by
  classical
  obtain ⟨ψ, O, R₀, hψ, hR₀, hO, hψ0, hψR⟩ := h.exists_disc_ge
  set i := idx 0
  set P : Set ℂ := axisPoint '' Iic N with hPdef
  have hP : P.Finite := (finite_Iic N).image _
  have hPo : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have hR₀pos : 0 < R₀ := (nestedRadius_pos N).trans hR₀
  have h0O : (0 : ℂ) ∈ O := hO (mem_closedBall_self (inv_pos.2 hR₀pos).le)
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    ((hψ.contMDiffOn.continuousOn.continuousAt (hψ.isOpen.mem_nhds h0O)).preimage_mem_nhds
      (hψ0.symm ▸ hU))
  -- the radius of the last circle
  set R : ℝ := max (2 * R₀) (2 / r)
  have hR2 : 2 * R₀ ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  have hbig : ∀ z : ℂ, nestedRadius N < ‖z‖ → z ∉ P := fun z hz => notMem_axisPoint_of_lt hz
  have hsR : ∀ a : ℝ, 0 < a → (fun z : ℂ => ψ (0 + ((R⁻¹ : ℝ) : ℂ) * z)) '' closedBall 0 a =
      ψ '' closedBall 0 (a / R) := fun a ha => by
    rw [← image_image ψ (fun z : ℂ => 0 + ((R⁻¹ : ℝ) : ℂ) * z),
      show (fun z : ℂ => 0 + ((R⁻¹ : ℝ) : ℂ) * z) = fun z : ℂ => (R⁻¹ : ℝ) • z from
        funext fun z => by rw [zero_add, Complex.real_smul], image_smul,
      smul_closedBall' (inv_ne_zero hR.ne'), smul_zero, Real.norm_of_nonneg (inv_pos.2 hR).le,
      inv_mul_eq_div]
  set ψ' : ℂ → X := fun z => ψ (0 + ((R⁻¹ : ℝ) : ℂ) * z)
  set O' : Set ℂ := (fun z : ℂ => 0 + ((R⁻¹ : ℝ) : ℂ) * z) ⁻¹' O
  have hψ' : BP.IsDisc ψ' O' := HS.isDisc_comp_affine hψ 0 (inv_pos.2 hR)
  have h2R : 2 / R ≤ R₀⁻¹ := by
    rw [div_le_iff₀ hR, inv_mul_eq_div, le_div_iff₀ hR₀pos]
    exact hR2
  have hsph : ψ' '' sphere 0 1 = f '' sphere 0 R := by
    rw [(hψR R (by linarith)).1, ← image_image ψ (fun z : ℂ => 0 + ((R⁻¹ : ℝ) : ℂ) * z),
      show (fun z : ℂ => 0 + ((R⁻¹ : ℝ) : ℂ) * z) = fun z : ℂ => (R⁻¹ : ℝ) • z from
        funext fun z => by rw [zero_add, Complex.real_smul], image_smul,
      smul_sphere' (inv_ne_zero hR.ne'), smul_zero, Real.norm_of_nonneg (inv_pos.2 hR).le, mul_one]
  set b : Set X := ψ' '' closedBall 0 (1 / 2)
  have hb : b = insert (w j) (f '' {z | 2 * R ≤ ‖z‖}) := by
    rw [show b = ψ '' closedBall 0 (1 / 2 / R) from hsR _ (by norm_num),
      show (1 / 2 / R : ℝ) = (2 * R)⁻¹ by field_simp, (hψR _ (by linarith)).2.1]
  set T : Set X := connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)
  have hTΓ : T ⊆ (⋃ l, range (γ l))ᶜ := connectedComponentIn_subset _ _
  have hTj : ∀ r ≥ R₀, insert (w j) (f '' {z | r ≤ ‖z‖}) ⊆ T := fun r hr => by
    refine insert_subset (mem_connectedComponentIn (hγ.notMem j)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (h.image_eq.subset ⟨z, hbig z (hR₀.trans_le (hr.trans hz)), rfl⟩).1
  have hbγ : ∀ l, Disjoint (range w ∪ b) (range (γ l)) := fun l => by
    rw [disjoint_right]
    rintro y hy (⟨m, rfl⟩ | hyb)
    · exact hγ.notMem m (mem_iUnion.2 ⟨l, hy⟩)
    · exact hTΓ (hTj (2 * R) (by linarith) (hb ▸ hyb)) (mem_iUnion.2 ⟨l, hy⟩)
  have hfb : ∀ z ∉ P, ‖z‖ < 2 * R → f z ∉ range w ∪ b := by
    rintro z hz hlt (⟨m, hm⟩ | hzb)
    · exact h.ne_basepoint hγ hz m hm.symm
    · rw [hb] at hzb
      rcases hzb with e | ⟨z', hz', e⟩
      · exact h.ne_basepoint hγ hz j e
      · have := h.injOn (hbig z' (by linarith [show 2 * R ≤ ‖z'‖ from hz'])) hz e
        rw [this] at hz'
        exact absurd hz' (not_le.2 hlt)
  have hγd : Pairwise fun l l' => Disjoint (range (γ l)) (range (γ l')) := hγ.disjoint
  have : Nonempty X := ⟨w j⟩
  choose! A ε hA hAγ using h.exists_end
  have hax : axisPoint 0 = 0 := if_pos rfl
  have hAz : IsSmoothEnd 𝓘(ℝ, ℂ) f 0 0 (A 0) (ε 0) := hax ▸ hA 0 (Nat.zero_le N)
  -- the circles in place of the first one
  have hcirc : ∀ a : ℝ, 0 < a → (∀ z ∈ sphere (0 : ℂ) a, z ∉ P) →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle => f ((a : ℂ) * u)) ∧
        IsPointedFamily w (update γ i fun u : Circle => f ((a : ℂ) * u)) := fun a ha haP => by
    have he := isSmoothEmbedding_comp_circle hPo h.contMDiffOn h.injective_mfderiv ha haP
      (h.injOn.mono haP)
    exact ⟨he, h.isPointedFamily_update hγ h0 ha haP he (range_comp_mul_circle f ha)⟩
  have hpar : ∀ (g : ℂ → X) (V : Set ℂ) (a c : ℝ), IsOpen V →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g V → (∀ r : ℝ, r ∈ uIcc a c → sphere (0 : ℂ) r ⊆ V) →
      0 < a → 0 < c →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        fun p : ℝ × Circle => g (((a + (c - a) * Real.smoothTransition p.1 : ℝ) : ℂ) * p.2) := by
    intro g V a c hV hg hsV ha hc p
    have hmem : a + (c - a) * Real.smoothTransition p.1 ∈ uIcc a c := by
      rw [mem_uIcc]
      rcases le_total a c with hac | hac
      · exact Or.inl ⟨by nlinarith [Real.smoothTransition.nonneg p.1],
          by nlinarith [Real.smoothTransition.le_one p.1]⟩
      · exact Or.inr ⟨by nlinarith [Real.smoothTransition.le_one p.1],
          by nlinarith [Real.smoothTransition.nonneg p.1]⟩
    have hρ : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
        ((a + (c - a) * Real.smoothTransition q.1 : ℝ) : ℂ) * q.2 :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_fst)))).mul contDiff_snd
    refine (hg.contMDiffAt (hV.mem_nhds (hsV _ hmem ?_))).comp p ?_
    · have hpos : 0 ≤ a + (c - a) * Real.smoothTransition p.1 := by
        rcases mem_uIcc.1 hmem with h' | h' <;> linarith
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
        Circle.norm_coe, mul_one]
    · exact hρ.contMDiff.contMDiffAt.comp p
        ((contMDiff_fst.prodMk_space ((Manifold.contMDiff_circle_coe).comp contMDiff_snd)) p)
  -- an isotopy between two round circles with no puncture between them
  have hiso : ∀ a c : ℝ, 0 < a → a ≤ c → c < 2 * R →
      (∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ c → z ∉ P) →
      IsFamilyStepOff w b (update γ i fun u : Circle => f ((a : ℂ) * u))
        (update γ i fun u : Circle => f ((c : ℂ) * u)) := fun a c ha hac hc hP' => by
    have hs : ∀ r ∈ uIcc a c, sphere (0 : ℂ) r ⊆ Pᶜ := fun r hr z hz => by
      rw [uIcc_of_le hac] at hr
      rw [mem_sphere_zero_iff_norm] at hz
      exact hP' z (hz ▸ hr.1) (hz ▸ hr.2)
    refine ⟨(hcirc a ha (hs a left_mem_uIcc)).2, (hcirc c (ha.trans_le hac)
      (hs c right_mem_uIcc)).2, Or.inl (isSmoothCircleIsotopy_update hγ
        (fun l _ => (hbγ l).symm) (hpar f Pᶜ a c hPo h.contMDiffOn hs ha (ha.trans_le hac))
        (fun t ht => ?_) ?_ ?_)⟩
    · set r : ℝ := a + (c - a) * Real.smoothTransition t
      have hr : r ∈ uIcc a c := by
        rw [uIcc_of_le hac]
        exact ⟨by nlinarith [Real.smoothTransition.nonneg t],
          by nlinarith [Real.smoothTransition.le_one t]⟩
      have hra : a ≤ r ∧ r ≤ c := by rwa [uIcc_of_le hac] at hr
      refine ⟨(hcirc r (ha.trans_le hra.1) (hs r hr)).1, ?_, fun l _ => ?_⟩
      · rw [show range (fun u : Circle => f ((r : ℂ) * u)) = f '' sphere 0 r from
          range_comp_mul_circle f (ha.trans_le hra.1), disjoint_left]
        rintro _ ⟨z, hz, rfl⟩
        exact hfb z (hs r hr hz) (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
      · rw [show range (fun u : Circle => f ((r : ℂ) * u)) = f '' sphere 0 r from
          range_comp_mul_circle f (ha.trans_le hra.1)]
        exact (h.disjoint_range l).mono_right (image_mono (hs r hr))
    · simp [Real.smoothTransition.zero]
    · simp [Real.smoothTransition.one]
  have hbigR : nestedRadius N ≤ R := by linarith
  have hsRP : ∀ z ∈ sphere (0 : ℂ) R, z ∉ P := fun z hz => hbig z (by
    rw [mem_sphere_zero_iff_norm] at hz; linarith)
  refine ⟨update γ i fun u : Circle => f ((R : ℂ) * u), ψ', O', hψ', ?_, ?_, ?_, ?_,
    fun l hl => by rw [update_of_ne hl], by rw [update_self, range_comp_mul_circle f hR, hsph]⟩
  · intro z hz
    show 0 + ((R⁻¹ : ℝ) : ℂ) * z ∈ O
    refine hO (mem_closedBall_zero_iff.2 (le_trans ?_ h2R))
    rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hR).le,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (inv_pos.2 hR).le
  · show ψ (0 + ((R⁻¹ : ℝ) : ℂ) * 0) = w j
    rw [mul_zero, add_zero, hψ0]
  · rw [hsR 2 two_pos]
    refine subset_inter ?_ ?_
    · refine (image_mono (closedBall_subset_closedBall ?_)).trans (image_subset_iff.2 hrU)
      rw [div_le_iff₀ hR]
      calc (2 : ℝ) = r * (2 / r) := by field_simp
        _ ≤ r * R := mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
    · rw [show (2 / R : ℝ) = (R / 2)⁻¹ by rw [inv_div], (hψR _ (by linarith)).2.1]
      exact hTj _ (by linarith)
  -- the chain
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hP0 : ∀ z : ℂ, 0 < ‖z‖ → z ∉ P := by
      rintro z hz ⟨l, hl, rfl⟩
      rw [show l = 0 from Nat.le_zero.1 (mem_Iic.1 hl), hax, norm_zero] at hz
      exact lt_irrefl _ hz
    set δ : ℝ := min (ε 0 / 2) R
    have hδ : 0 < δ := lt_min (half_pos hAz.pos) hR
    have hδε : δ < ε 0 := (min_le_left _ _).trans_lt (half_lt_self hAz.pos)
    have hVA : ∀ r ∈ uIcc (1 : ℝ) (1 + δ), sphere (0 : ℂ) r ⊆ unitAnnulus (ε 0) := fun r hr z hz => by
      rw [uIcc_of_le (by linarith)] at hr
      show |‖z‖ - 1| < ε 0
      rw [mem_sphere_zero_iff_norm.1 hz, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hAf : ∀ r : ℝ, 1 < r → r ≤ 1 + δ → A 0 '' sphere 0 r = f '' sphere 0 (r - 1) := by
      intro r h1 h2
      have key : ∀ ζ ∈ sphere (0 : ℂ) r, A 0 ζ = f (((r - 1) / r : ℝ) • ζ) := fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ
        rw [hAz.eq ζ (show |‖ζ‖ - 1| < ε 0 by rw [hζ, abs_of_pos (by linarith)]; linarith)
          (by rw [hζ]; exact h1), zero_add, radialMap, hζ, add_zero]
      rw [image_congr key, ← image_image f, image_smul,
        smul_sphere' (ne_of_gt (div_pos (by linarith) (by linarith))), smul_zero,
        Real.norm_of_nonneg (div_pos (by linarith) (by linarith)).le, div_mul_cancel₀ _ (by linarith)]
    have hfirst : IsFamilyStepOff w b γ (update γ i fun u : Circle => f ((δ : ℂ) * u)) := by
      refine ⟨hγ, (hcirc δ hδ fun z hz => hP0 z (by
        rw [mem_sphere_zero_iff_norm] at hz; linarith)).2, Or.inl ?_⟩
      have h' := isSmoothCircleIsotopy_update (i := i) hγ (fun l _ => (hbγ l).symm)
        (hpar (A 0) (unitAnnulus (ε 0)) 1 (1 + δ) (isOpen_unitAnnulus _) hAz.contMDiffOn hVA
          one_pos (by linarith)) (fun t ht => ?_)
        (c := γ i) (c' := fun u : Circle => f ((δ : ℂ) * u)) ?_ ?_
      · rwa [update_eq_self] at h'
      · set r : ℝ := 1 + (1 + δ - 1) * Real.smoothTransition t
        have hr1 : 1 ≤ r := by nlinarith [Real.smoothTransition.nonneg t]
        have hr2 : r ≤ 1 + δ := by nlinarith [Real.smoothTransition.le_one t]
        have hrange : range (fun u : Circle => A 0 ((r : ℂ) * u)) = A 0 '' sphere 0 r :=
          range_comp_mul_circle _ (by linarith)
        rcases hr1.eq_or_lt with e | h1
        · rw [← e] at hrange
          rw [show range (fun u : Circle => A 0 ((r : ℂ) * u)) = range (γ i) by
            rw [← e, hrange, hAγ 0 le_rfl]]
          refine ⟨isSmoothEmbedding_comp_circle (isOpen_unitAnnulus _) hAz.contMDiffOn
            hAz.injective_mfderiv (by linarith) (hVA r (by rw [uIcc_of_le (by linarith)]; exact ⟨hr1, hr2⟩))
            (by rw [← e]; exact hAz.injOn), (hbγ i).symm, fun l hl => hγd hl⟩
        · have hd : ∀ z ∈ sphere (0 : ℂ) (r - 1), z ∉ P := fun z hz => hP0 z (by
            rw [mem_sphere_zero_iff_norm] at hz; linarith)
          refine ⟨isSmoothEmbedding_comp_circle (isOpen_unitAnnulus _) hAz.contMDiffOn
            hAz.injective_mfderiv (by linarith) (hVA r (by rw [uIcc_of_le (by linarith)]; exact ⟨hr1, hr2⟩))
            ?_, ?_, fun l _ => ?_⟩
          · intro x hx y hy e
            rw [mem_sphere_zero_iff_norm] at hx hy
            have hx' := hAz.eq x (show |‖x‖ - 1| < ε 0 by
              rw [hx, abs_of_pos (by linarith)]; linarith) (by linarith)
            have hy' := hAz.eq y (show |‖y‖ - 1| < ε 0 by
              rw [hy, abs_of_pos (by linarith)]; linarith) (by linarith)
            rw [hx', hy', radialMap, radialMap, hx, hy, add_zero, zero_add, zero_add] at e
            have hc : ((r - 1) / r : ℝ) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
            have hmem : ∀ v : ℂ, ‖v‖ = r → ((r - 1) / r : ℝ) • v ∈ sphere (0 : ℂ) (r - 1) :=
              fun v hv => by
                rw [mem_sphere_zero_iff_norm, norm_smul, hv, Real.norm_of_nonneg
                  (div_pos (by linarith) (by linarith)).le, div_mul_cancel₀ _ (by linarith)]
            exact smul_right_injective ℂ hc (h.injOn (hd _ (hmem x hx)) (hd _ (hmem y hy)) e)
          · rw [hrange, hAf r h1 hr2, disjoint_left]
            rintro _ ⟨z, hz, rfl⟩
            refine hfb z (hd z hz) ?_
            rw [mem_sphere_zero_iff_norm] at hz
            linarith [min_le_right (ε 0 / 2) R]
          · rw [hrange, hAf r h1 hr2]
            exact (h.disjoint_range l).mono_right (image_mono hd)
      · simp only [Real.smoothTransition.zero, mul_zero, add_zero]
        rw [range_comp_mul_circle (A 0) one_pos, hAγ 0 le_rfl]
      · simp only [Real.smoothTransition.one, mul_one, add_sub_cancel_left]
        rw [range_comp_mul_circle f hδ, range_comp_mul_circle (A 0) (by linarith),
          hAf (1 + δ) (by linarith) le_rfl, add_sub_cancel_left]
    exact (Relation.ReflTransGen.single hfirst).tail
      (hiso δ R hδ (min_le_right _ _) (by linarith) fun z h1 _ => hP0 z (hδ.trans_le h1))
  · have hnest : ∀ l ≤ N, IsPointedFamily w (nestedFamily f γ i l) := fun l hl => by
      rcases l with _ | l
      · rwa [nestedFamily_zero]
      · rw [nestedFamily, if_neg l.succ_ne_zero]
        refine (hcirc _ (nestedRadius_pos _) ?_).2
        rintro _ hz ⟨q, -, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        rcases norm_axisPoint_cases q (l + 1) with h' | h' <;>
          linarith [nestedRadius_pos (l + 1)]
    have hchain : ∀ l ≤ N, Relation.ReflTransGen (IsFamilyStepOff w b) γ
        (nestedFamily f γ i l) := by
      intro l hl
      induction l with
      | zero => rw [nestedFamily_zero]
      | succ l ih =>
        refine (ih (Nat.le_of_succ_le hl)).tail ⟨hnest l (Nat.le_of_succ_le hl), hnest _ hl,
          Or.inr (isSmoothHandleslide_nestedFamily hP.isClosed h.contMDiffOn h.injective_mfderiv
            h.injOn hA (hAγ 0 (Nat.zero_le N)) (fun q h1 h2 => ⟨h0 q h1 h2, hAγ q h2⟩) hγd
            h.disjoint_range ?_ hbγ ?_ hl)⟩
        · rintro z ⟨q, hq, rfl⟩ -
          exact ⟨q, hq, rfl⟩
        · intro z hz hle
          exact hfb z hz (by linarith)
    refine (hchain N le_rfl).tail ?_
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [nestedFamily, if_neg M.succ_ne_zero]
    refine hiso _ R (nestedRadius_pos _) hbigR (by linarith) fun z h1 _ => ?_
    rintro ⟨q, hq, rfl⟩
    rcases norm_axisPoint_cases q (M + 1) with h' | h'
    · linarith [nestedRadius_pos (M + 1)]
    · rcases q with _ | q
      · simp [axisPoint] at h'
        linarith [nestedRadius_pos (M + 1)]
      · rw [norm_axisPoint_succ, nestedRadius] at h'
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) (mem_Iic.1 hq)
        linarith [pow_pos (by norm_num : (0 : ℝ) < 12) (M + 1)]

end FloerAnalysis.INV
