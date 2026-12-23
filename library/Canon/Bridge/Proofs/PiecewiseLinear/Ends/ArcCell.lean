/-
Arcs in piecewise-linear circles.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell

/-!
# Arcs in circles

A piecewise-linear circle is run through once by an interval from any of its points, so a
connected closed part of it with a closed complement meeting it in two points is a cell of
dimension one with these points as its boundary.

## Main results

* `Canon.Ends.exists_loop_plSphere`: the parametrisation of the square.
* `Canon.Ends.isPLCell_arc`: the arc.
-/

noncomputable section

open Set Topology

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine line through a point with a given velocity. -/
def affineLine (a b : E) : ℝ →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight b).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ℝ a

/-- Its value. -/
theorem affineLine_apply (a b : E) (t : ℝ) : affineLine a b t = t • b + a := by
  simp [affineLine]

/-- The square is run through once from any of its points. -/
theorem exists_loop_plSphere {p : Fin 2 → ℝ} (hp : p ∈ plSphere 1) :
    ∃ γ : ℝ → Fin 2 → ℝ, IsPiecewiseAffineOn γ (Icc 0 4) ∧ InjOn γ (Ico 0 4) ∧
      γ '' Icc 0 4 = plSphere 1 ∧ γ 0 = p ∧ γ 4 = p := by
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ if t ≤ 1 then ![1 - 2 * t, 1] else
    if t ≤ 2 then ![-1, 3 - 2 * t] else if t ≤ 3 then ![2 * t - 5, -1] else ![1, 2 * t - 7]
  have hγ : IsPiecewiseAffineOn γ (Icc 0 4) := by
    refine isPiecewiseAffineOn_of_finite_cover
      (s := ![Icc (0 : ℝ) 1, Icc 1 2, Icc 2 3, Icc 3 4])
      (fun i ↦ by fin_cases i <;> exact isClosed_Icc)
      (fun t ht ↦ ?_) fun i ↦ ?_
    · simp only [mem_iUnion, Fin.exists_fin_succ]
      rcases le_total t 1 with h1 | h1
      · exact .inl ⟨ht.1, h1⟩
      rcases le_total t 2 with h2 | h2
      · exact .inr (.inl ⟨h1, h2⟩)
      rcases le_total t 3 with h3 | h3
      · exact .inr (.inr (.inl ⟨h2, h3⟩))
      · exact .inr (.inr (.inr (.inl ⟨h3, ht.2⟩)))
    · refine (isPiecewiseAffineOn_continuousAffineMap (affineLine
        (![![1, 1], ![-1, 3], ![-5, -1], ![1, -7]] i : Fin 2 → ℝ)
        (![![-2, 0], ![0, -2], ![2, 0], ![0, 2]] i)) _).congr fun t ht ↦ ?_
      have h := ht.2
      simp only [γ, affineLine_apply]
      ext j
      fin_cases i <;> obtain ⟨h0, h1⟩ := h <;> fin_cases j <;> simp <;> split_ifs <;> simp <;>
        linarith
  have hinj : InjOn γ (Ico 0 4) := by
    intro s hs t ht he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp only [γ] at e0 e1
    obtain ⟨hs0, hs4⟩ := hs
    obtain ⟨ht0, ht4⟩ := ht
    split_ifs at e0 e1 <;> simp at e0 e1 <;> linarith
  have himg : γ '' Icc 0 4 = plSphere 1 := by
    refine Subset.antisymm ?_ fun x ⟨hx, i, hi⟩ ↦ ?_
    · rintro _ ⟨t, ⟨h0, h4⟩, rfl⟩
      simp only [γ, plSphere, plBall, mem_ofPred_eq]
      split_ifs <;> simp [abs_le] <;> constructor <;> linarith
    · have h0 := abs_le.1 (hx 0)
      have h1 := abs_le.1 (hx 1)
      fin_cases i <;> rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> simp at h
      · refine ⟨(x 1 + 7) / 2, ⟨by linarith, by linarith⟩, funext fun j ↦ ?_⟩
        simp only [γ]
        fin_cases j <;> split_ifs <;> simp <;> linarith
      · refine ⟨(3 - x 1) / 2, ⟨by linarith, by linarith⟩, funext fun j ↦ ?_⟩
        simp only [γ]
        fin_cases j <;> split_ifs <;> simp <;> linarith
      · refine ⟨(1 - x 0) / 2, ⟨by linarith, by linarith⟩, funext fun j ↦ ?_⟩
        simp only [γ]
        fin_cases j <;> split_ifs <;> simp <;> linarith
      · refine ⟨(x 0 + 5) / 2, ⟨by linarith, by linarith⟩, funext fun j ↦ ?_⟩
        simp only [γ]
        fin_cases j <;> split_ifs <;> simp <;> linarith
  have h04 : γ 4 = γ 0 := by norm_num [γ]
  obtain ⟨s, hs, hsp⟩ : ∃ s ∈ Ico (0 : ℝ) 4, γ s = p := by
    obtain ⟨s, hs, hsp⟩ := himg.superset hp
    rcases hs.2.eq_or_lt with rfl | hlt
    exacts [⟨0, by simp, h04 ▸ hsp⟩, ⟨s, ⟨hs.1, hlt⟩, hsp⟩]
  let δ : ℝ → ℝ := fun t ↦ if t + s < 4 then t + s else t + s - 4
  have hδ : ∀ t ∈ Ico (0 : ℝ) 4, δ t ∈ Ico (0 : ℝ) 4 := fun t ht ↦ by
    simp only [δ]
    split_ifs <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  refine ⟨fun t ↦ γ (δ t), ?_, fun a ha b hb he ↦ ?_, ?_, ?_, ?_⟩
  · refine isPiecewiseAffineOn_of_finite_cover (s := ![Icc 0 (4 - s), Icc (4 - s) 4])
      (fun i ↦ by fin_cases i <;> exact isClosed_Icc) (fun t ht ↦ ?_) fun i ↦ ?_
    · simp only [mem_iUnion, Fin.exists_fin_two]
      exact (le_total t (4 - s)).imp (⟨ht.1, ·⟩) (⟨·, ht.2⟩)
    · have hmaps : MapsTo (affineLine (![s, s - 4] i) 1)
          (Icc (0 : ℝ) 4 ∩ ![Icc 0 (4 - s), Icc (4 - s) 4] i) (Icc (0 : ℝ) 4) := fun t ht ↦ by
        obtain ⟨h, h'⟩ := ht
        rw [affineLine_apply]
        fin_cases i <;> simp at h' ⊢ <;> constructor <;> linarith [h.1, h.2, hs.1, hs.2]
      refine (hγ.comp (isPiecewiseAffineOn_continuousAffineMap _ _) hmaps).congr fun t ht ↦ ?_
      obtain ⟨h, h'⟩ := ht
      simp only [Function.comp_apply, affineLine_apply, δ]
      fin_cases i <;> simp at h' ⊢ <;> split_ifs with hlt
      · rfl
      · rw [show t + s - 4 = 0 by linarith, show t + s = 4 by linarith, h04]
      · linarith
      · ring_nf
  · have := hinj (hδ a ha) (hδ b hb) he
    simp only [δ] at this
    obtain ⟨ha0, ha4⟩ := ha
    obtain ⟨hb0, hb4⟩ := hb
    split_ifs at this <;> linarith
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine himg.subset (mem_image_of_mem _ ?_)
      simp only [δ]
      split_ifs <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    · rw [← himg]
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total s u with hle | hle
      · refine ⟨u - s, ⟨by linarith, by linarith [hu.2, hs.1]⟩, ?_⟩
        simp only [δ, sub_add_cancel]
        split_ifs with hlt
        · rfl
        · rw [show u = 4 from le_antisymm hu.2 (not_lt.1 hlt), sub_self, h04]
      · refine ⟨u - s + 4, ⟨by linarith [hu.1, hs.2], by linarith⟩, ?_⟩
        simp only [δ]
        rw [if_neg (by linarith [hu.1]), show u - s + 4 + s - 4 = u by ring]
  · simp [δ, hs.2, hsp]
  · simp only [δ]
    rw [if_neg (by linarith [hs.1]), show 4 + s - 4 = s by ring, hsp]

/-- **A connected part of a circle cut off by a closed part with two points in common is a
one-dimensional cell with these points as its boundary.** -/
theorem isPLCell_arc {ψ : (Fin 2 → ℝ) → E} {R A S : Set E} {p q : E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 1) R) (hA : IsClosed A) (hS : IsClosed S)
    (hR : A ∪ S = R) (hAS : A ∩ S ⊆ {p, q}) (hconn : IsPreconnected A) (hne : A.Nontrivial)
    (hout : ¬S ⊆ A) : IsPLCell 0 A {p, q} := by
  obtain ⟨z, hzS, hzA⟩ := not_subset.1 hout
  obtain ⟨u, hu, rfl⟩ := hψ.bijOn.surjOn (hR.subset (.inr hzS))
  obtain ⟨γ, hγ, hinj, himg, h0, h4⟩ := exists_loop_plSphere hu
  set ρ : ℝ → E := fun t ↦ ψ (γ t) with hρdef
  have hmaps : MapsTo γ (Icc 0 4) (plSphere 1) := fun t ht ↦ himg.subset (mem_image_of_mem _ ht)
  have hρ : IsPiecewiseAffineOn ρ (Icc 0 4) := hψ.isPiecewiseAffineOn.comp hγ hmaps
  have hρim : ρ '' Icc 0 4 = R := by
    rw [hρdef, ← image_image ψ γ, himg, hψ.bijOn.image_eq]
  have hρinj : InjOn ρ (Ico 0 4) := fun a ha b hb he ↦ hinj ha hb
    (hψ.bijOn.injOn (hmaps (Ico_subset_Icc_self ha)) (hmaps (Ico_subset_Icc_self hb)) he)
  set A' := Icc (0 : ℝ) 4 ∩ ρ ⁻¹' A
  have hclosed : IsClosed A' := hρ.1.preimage_isClosed_of_isClosed isClosed_Icc hA
  have hA'c : IsCompact A' := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hsub : A' ⊆ Ioo 0 4 := fun t ⟨ht, htA⟩ ↦ ⟨ht.1.lt_of_ne fun he ↦ hzA (by
    simpa [ρ, ← he, h0] using htA), ht.2.lt_of_ne fun he ↦ hzA (by simpa [ρ, he, h4] using htA)⟩
  have hA'im : ρ '' A' = A := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht ↦ ht.2) fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hρim.superset (hR.subset (.inl hx))
    exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have hA'inj : InjOn ρ A' := hρinj.mono (hsub.trans Ioo_subset_Ico_self)
  -- the preimage is an interval
  have hA'conn : IsPreconnected A' := by
    have hinvc : ContinuousOn (Function.invFunOn ρ A') A := hA'im ▸
      continuousOn_of_leftInvOn hA'c (hρ.1.mono inter_subset_left) hA'inj.leftInvOn_invFunOn
    have := hconn.image _ hinvc
    rwa [show Function.invFunOn ρ A' '' A = A' by
      conv_lhs => rw [← hA'im]
      exact hA'inj.leftInvOn_invFunOn.image_image] at this
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := hne
  have hne' : A'.Nonempty := by
    rw [← hA'im] at hx₁
    exact hx₁.imp fun t ht ↦ ht.1
  set α := sInf A'
  set β := sSup A'
  have hα : α ∈ A' := hA'c.sInf_mem hne'
  have hβ : β ∈ A' := hA'c.sSup_mem hne'
  have hI : A' = Icc α β := Subset.antisymm
    (fun t ht ↦ ⟨csInf_le hA'c.bddBelow ht, le_csSup hA'c.bddAbove ht⟩)
    (hA'conn.Icc_subset hα hβ)
  have hαβ : α < β := by
    refine (hI.subset hα).2.lt_of_ne fun he ↦ h12 ?_
    rw [← hA'im, hI, he, Icc_self, image_singleton, mem_singleton_iff] at hx₁ hx₂
    rw [hx₁, hx₂]
  have hend : ∀ e ∈ A', e ∈ closure (Icc (0 : ℝ) 4 \ A') → ρ e ∈ ({p, q} : Set E) := by
    refine fun e he hcl ↦ hAS ⟨hA'im.subset (mem_image_of_mem _ he), ?_⟩
    refine hS.closure_subset
      (closure_mono ?_ (((hρ.1 e he.1).mono sdiff_subset).mem_closure_image hcl))
    rintro _ ⟨t, ⟨ht, htA⟩, rfl⟩
    exact (hR.superset (hρim.subset (mem_image_of_mem _ ht))).resolve_left fun h ↦ htA ⟨ht, h⟩
  have hαp : ρ α ∈ ({p, q} : Set E) := hend α hα (closure_mono
    (show Ioo 0 α ⊆ Icc (0 : ℝ) 4 \ A' from
    fun t ht ↦ ⟨⟨ht.1.le, ht.2.le.trans hα.1.2⟩, fun h ↦ ht.2.not_ge (hI.subset h).1⟩)
      (by rw [closure_Ioo (hsub hα).1.ne]; exact ⟨(hsub hα).1.le, le_rfl⟩))
  have hβq : ρ β ∈ ({p, q} : Set E) := hend β hβ (closure_mono (show Ioo β 4 ⊆ Icc 0 4 \ A' from
    fun t ht ↦ ⟨⟨hβ.1.1.trans ht.1.le, ht.2.le⟩, fun h ↦ ht.1.not_ge (hI.subset h).2⟩)
      (by rw [closure_Ioo (hsub hβ).2.ne]; exact ⟨le_rfl, (hsub hβ).2.le⟩))
  have hends : ({ρ α, ρ β} : Set E) = {p, q} := by
    have hne : ρ α ≠ ρ β := fun he ↦ hαβ.ne (hA'inj hα hβ he)
    rcases hαp with h | (h : ρ α = q) <;> rcases hβq with h' | (h' : ρ β = q) <;>
      first | exact absurd (h.trans h'.symm) hne | simp [h, h', pair_comm]
  -- the interval as a cube
  let a : (Fin 1 → ℝ) →ᴬ[ℝ] ℝ := (affineLine ((α + β) / 2) ((β - α) / 2)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).toContinuousAffineMap
  have ha : ∀ x, a x = x 0 * ((β - α) / 2) + (α + β) / 2 := fun x ↦ by
    simp [a, affineLine_apply]
  have habij : IsPiecewiseAffineBijOn a (plBall 1) A' := by
    refine .of_affine a ⟨fun x hx ↦ ?_, fun x _ y _ he ↦ funext fun i ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hI, ha]
      have := abs_le.1 (hx 0)
      constructor <;> nlinarith
    · rw [ha, ha, add_left_inj, mul_left_inj' (by linarith)] at he
      rwa [Fin.fin_one_eq_zero i]
    · rw [hI] at ht
      refine ⟨fun _ ↦ (2 * t - α - β) / (β - α), fun _ ↦ ?_, ?_⟩
      · rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
        constructor <;> linarith [ht.1, ht.2]
      · rw [ha]
        field_simp [(sub_pos.2 hαβ).ne']
        ring
  refine ⟨ρ ∘ a, (IsPiecewiseAffineBijOn.mk (hρ.mono inter_subset_left)
    (by simpa only [hA'im] using hA'inj.bijOn_image)).comp habij, ?_⟩
  rw [← hends, image_comp, ← image_pair ρ]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨x, ⟨-, i, hi⟩, rfl⟩
    rw [Fin.fin_one_eq_zero i] at hi
    rw [ha]
    rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> rw [h]
    · exact .inr (by rw [mem_singleton_iff]; ring)
    · exact .inl (by ring)
  · rintro _ (rfl | rfl)
    · exact ⟨fun _ ↦ -1, ⟨fun _ ↦ by simp, 0, by simp⟩, by rw [ha]; ring⟩
    · exact ⟨fun _ ↦ 1, ⟨fun _ ↦ by simp, 0, by simp⟩, by rw [ha]; ring⟩

end Canon.Ends
