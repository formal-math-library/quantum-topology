/-
One place of a functional shrunk from a ball to a smaller one.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotSplit
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotTerms

/-!
# Shrinking one place

If the differential in one place of a functional is supported, in that place, in a smaller ball,
then up to such a differential so is the functional: the liftings of linear functionals with
bounds are applied to the functional of the place for each wave in the other places.

## Main results

* `BVTheory.IsConstantOnBalls.exists_sub_slotDerivation_mem`: the shrinking.
-/

open scoped Manifold ContDiff Topology
open Set Function JetBoundedForm JetTensor

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A : FieldOp E}
  {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ}

/-- A functional given on products through its linear slices kills the products whose first factor
is annihilated. -/
theorem apply_insertSlot_tmul_eq_zero {W : Fin k → Set (EuclideanSpace ℝ (Fin n))} {q : ℤ}
    {F : Functional E k} (hF : F ∈ slotTerms E W q) (i : Fin k) (γ : Rest i → Fin E.size)
    (u : smoothArrays E 1) (g : smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ)
    (hu : E.projectKernel u.1 = 0 ∨
      ∀ x α, E.wordDegree α + (q + ∑ j, E.degree (γ j)) = 0 → u.1 x α = 0) :
    F (insertSlot i γ (tmul u g)).1 = 0 := by
  rcases hu with hu | hu
  · rw [← hF.1.apply_projectKernel _
      ((isAdmissible_iff hF.2.1).2 (isSmoothKernel_smoothArrays _)),
      show E.projectKernel (insertSlot i γ (tmul u g)).1 =
        (projectForm (insertSlot i γ (tmul u g))).1 from rfl, projectForm_insertSlot_tmul]
    have h0 : projectForm u = 0 := Subtype.ext hu
    simp only [h0, _root_.map_zero, LinearMap.zero_apply, Finset.sum_const_zero,
      ZeroMemClass.coe_zero]
    exact hF.1.map_zero
  · refine hF.2.2.2.apply_eq_zero hF.1 hF.2.1 (isSmoothKernel_smoothArrays _) fun x α hα => ?_
    rw [insertSlot_apply]
    split_ifs with h
    · rw [tmul_apply, Pi.smul_apply, hu _ _ ?_, smul_zero]
      rw [← h]
      simp only [FieldBundle.wordDegree, Fintype.sum_eq_add_sum_subtype_ne _ i,
        Finset.univ_unique, Finset.sum_singleton] at hα ⊢
      linarith
    · rfl

/-- **One place shrinks.** -/
theorem IsConstantOnBalls.exists_sub_slotDerivation_mem (h : IsConstantOnBalls A)
    (hA : IsFieldOperator 1 A) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') (i : Fin k)
    {W : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hW : ∀ j, IsOpen (W j))
    (hWi : W i = Metric.ball c' r') {p q : ℤ} (hpq : p + 1 = q) {F : Functional E k}
    (hF : F ∈ slotTerms E W q)
    (hdF : distSupport (slotDerivation A i F) ⊆ {x | x i ∈ Metric.ball c r}) :
    ∃ H ∈ slotTerms E W p,
      F - slotDerivation A i H ∈ slotTerms E (update W i (Metric.ball c r)) q := by
  classical
  obtain ⟨Lb, hLb, hLbW, N, K, hK, hFb⟩ :=
    hF.1.exists_bound hF.2.1 (isOpen_set_pi finite_univ fun j _ => hW j) hF.2.2.1
  obtain ⟨hdist, hdsupp⟩ := hA.slotDerivation_spec i hF.1 hF.2.1
  have hdc : IsCompact (distSupport (slotDerivation A i F)) :=
    hF.2.1.of_isClosed_subset (isClosed_distSupport _) hdsupp
  set L₁ := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => x i) '' Lb
  set L₂ := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => fun j : Rest i => x j.1) '' Lb
  set D := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => x i) '' distSupport (slotDerivation A i F)
  have hL₁ : IsCompact L₁ := hLb.image (continuous_apply i)
  have hL₂ : IsCompact L₂ := hLb.image (continuous_pi fun j => continuous_apply _)
  have hL₁W : L₁ ⊆ Metric.ball c' r' := by
    rintro _ ⟨x, hx, rfl⟩; exact hWi ▸ hLbW hx i trivial
  have hL₂W : L₂ ⊆ univ.pi fun j : Rest i => W j.1 := by
    rintro _ ⟨x, hx, rfl⟩ j -; exact hLbW hx j.1 trivial
  have hD : IsCompact D := hdc.image (continuous_apply i)
  have hDB : D ⊆ Metric.ball c r := by rintro _ ⟨x, hx, rfl⟩; exact hdF hx
  let Fl := functionalForm hF.1 hF.2.1
  -- the lifting for each word off the place
  have key : ∀ γ : Rest i → Fin E.size, ∃ (Hγ : smoothMaps ((Fin 1 → EuclideanSpace ℝ (Fin n)) ×
      (Rest i → EuclideanSpace ℝ (Fin n))) ((Fin 1 → Fin E.size) → ℝ) →ₗ[ℝ] ℝ)
      (Lγ : Set ((Fin 1 → EuclideanSpace ℝ (Fin n)) × (Rest i → EuclideanSpace ℝ (Fin n))))
      (Mγ : ℕ) (Kγ : ℝ) (D' : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact Lγ ∧
        Lγ ⊆ (univ.pi fun _ : Fin 1 => Metric.ball c' r') ×ˢ (univ.pi fun j : Rest i => W j.1) ∧
        0 ≤ Kγ ∧
        (∀ f a, 0 ≤ a → (∀ m ≤ Mγ, ∀ x ∈ Lγ, ‖iteratedFDeriv ℝ m f.1 x‖ ≤ a) →
          |Hγ f| ≤ Kγ * a) ∧
        IsCompact D' ∧ D' ⊆ Metric.ball c r ∧
        ∀ u : smoothArrays E 1, (∀ x, x 0 ∈ D' → u.1 =ᶠ[𝓝 x] 0) →
          ∀ g, F (insertSlot i γ (tmul u g)).1 = Hγ (tmul (linearOperator hA u) g) := by
    intro γ
    obtain ⟨L', D', Mγ, C, hL', hL'B, hD', hD'B, hC, hlift⟩ := h.exists_bounded_lift_ball hA hr hr'
      hsub hL₁ hL₁W hD hDB (q + ∑ j, E.degree (γ j)) N
    obtain ⟨Kt, hKt, htr⟩ := exists_norm_transfer_le (insertWord i γ) (splitMap n i) N
    let S : Set (smoothArrays E 1) :=
      {u | E.projectKernel u.1 = 0} ∪
        {u | ∀ x α, E.wordDegree α + (q + ∑ j, E.degree (γ j)) = 0 → u.1 x α = 0} ∪
          linearOperator hA '' {u | ∀ x, x 0 ∈ D → u.1 =ᶠ[𝓝 x] 0}
    obtain ⟨Hγ, Lγ, M', K', hLγ, hLγU, hK', hHb, -, hHe⟩ := exists_tensor_lift
      (A := Fin 1 → Fin E.size) (L₁ := univ.pi fun _ : Fin 1 => L₁)
      (L₁' := univ.pi fun _ : Fin 1 => L') (isCompact_univ_pi fun _ => hL₁)
      (isCompact_univ_pi fun _ => hL') (isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball)
      (pi_mono fun _ _ => hL'B) hL₂ (isOpen_set_pi finite_univ fun j _ => hW j.1) hL₂W hC
      (linearOperator hA) S ∅ {u | ∀ x, x 0 ∈ D' → u.1 =ᶠ[𝓝 x] 0}
      (fun G KG hKG hGb hGS => by
        obtain ⟨H', hH'b, hH'e⟩ := hlift G KG hKG hGb (fun g hg => hGS g (.inl (.inl hg)))
          (fun g hg => hGS g (.inl (.inr hg))) fun g hg => hGS _ (.inr ⟨g, hg, rfl⟩)
        exact ⟨H', hH'b, fun g hg => hg.elim, hH'e⟩)
      (mul_nonneg hK hKt) (Fl.comp (insertSlot i γ))
      (fun f a ha hb => (hFb _ (isSmoothKernel_smoothArrays (insertSlot i γ f)) (Kt * a)
        (mul_nonneg hKt ha) fun m hm x hx => htr f x a ha
          (fun l hl => hb l hl _ ⟨fun _ _ => ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) m hm).trans_eq
            (by ring))
      (by
        rintro u ((hu | hu) | ⟨v, hv, rfl⟩) g
        · exact apply_insertSlot_tmul_eq_zero hF i γ u g (.inl hu)
        · exact apply_insertSlot_tmul_eq_zero hF i γ u g (.inr hu)
        · -- the derivation in the place lives over `D`
          have e : F (slotOperator hA i (insertSlot i γ (tmul v g))).1 = 0 := by
            rw [show F (slotOperator hA i (insertSlot i γ (tmul v g))).1 =
              slotDerivation A i F (insertSlot i γ (tmul v g)).1 from
                (slotDerivation_apply A i F (isSmoothKernel_smoothArrays _)).symm,
              hdist.apply_congr hdc (isSmoothKernel_smoothArrays _) isSmoothKernel_zero
                fun x hx => ?_,
              hdist.map_zero]
            have hvx : v.1 =ᶠ[𝓝 (fun _ : Fin 1 => x i)] 0 := hv _ ⟨x, hx, rfl⟩
            have hcont : Continuous fun z : Fin k → EuclideanSpace ℝ (Fin n) =>
                fun _ : Fin 1 => z i := continuous_pi fun _ => continuous_apply i
            filter_upwards [(hcont.tendsto x).eventually hvx] with z hz
            funext α
            have hz' : v.1 (fun _ => z i) = 0 := hz
            rw [insertSlot_apply]
            split_ifs
            · show (g.1 _ • v.1 (fun _ => z i)) _ = 0
              rw [hz']; simp
            · rfl
          rw [slotOperator_insertSlot_tmul, Submodule.coe_smul,
            hF.1.map_smul _ _ ((isAdmissible_iff hF.2.1).2 (isSmoothKernel_smoothArrays _))] at e
          exact (mul_eq_zero.1 e).resolve_left fun h0 => by
            simpa [h0] using slotSign_mul_self i γ)
    exact ⟨Hγ, Lγ, M', K', D', hLγ, hLγU, hK', hHb, hD', hD'B, hHe⟩
  choose Hγ Lγ Mγ Kγ D' hLγ hLγU hKγ hHγb hD' hD'B hHγe using key
  -- the form on the power
  let H : smoothArrays E k →ₗ[ℝ] ℝ := ∑ γ, slotSign i γ • (Hγ γ).comp (extractSlot i γ)
  let LH := ⋃ γ, joinMap n i '' Lγ γ
  have hLH : IsCompact LH := isCompact_iUnion fun γ => (hLγ γ).image (joinMap n i).continuous
  have hLHW : LH ⊆ univ.pi W := by
    rintro _ hx j -
    obtain ⟨γ, p', hp', rfl⟩ := mem_iUnion.1 hx
    rw [joinMap_apply]
    split_ifs with hj
    · rw [hj, hWi]; exact (hLγU γ hp').1 0 trivial
    · exact (hLγU γ hp').2 ⟨j, hj⟩ trivial
  choose Ke hKe htre using fun γ : Rest i → Fin E.size => exists_norm_transfer_le
    (ContinuousLinearMap.pi (R := ℝ) fun a : Fin 1 → Fin E.size =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k → Fin E.size => ℝ) (joinWord i a γ))
    (joinMap n i) (Mγ γ)
  set M' := ∑ γ, Mγ γ
  have hHb : ∀ g a, 0 ≤ a → (∀ m ≤ M', ∀ x ∈ LH, ‖iteratedFDeriv ℝ m g.1 x‖ ≤ a) →
      |H g| ≤ (∑ γ, |slotSign i γ| * (Kγ γ * Ke γ)) * a := fun g a ha hb => by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
    rw [abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hHγb γ _ (Ke γ * a) (mul_nonneg (hKe γ) ha) fun m hm y hy =>
      htre γ g y a ha (fun l hl => hb l (hl.trans (Finset.single_le_sum
        (fun δ _ => Nat.zero_le (Mγ δ)) (Finset.mem_univ γ))) _
          (mem_iUnion.2 ⟨γ, y, hy, rfl⟩)) m hm) (abs_nonneg _)
  have hHins : ∀ δ f, H (insertSlot i δ f) = slotSign i δ * Hγ δ f := fun δ f => by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
      extractSlot_insertSlot]
    rw [Finset.sum_eq_single δ (fun γ _ hγ => by rw [if_neg hγ, _root_.map_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  obtain ⟨hHd, hHs⟩ := isDistribution_formFunctional_project hLH
    (Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hKγ γ) (hKe γ))) hHb
  set Hd := formFunctional (H.comp projectForm)
  have hHc : IsCompact (distSupport Hd) := hLH.of_isClosed_subset (isClosed_distSupport _) hHs
  obtain ⟨hdHd, hdHs⟩ := hA.slotDerivation_spec i hHd hHc
  have hdHc : IsCompact (distSupport (slotDerivation A i Hd)) :=
    hHc.of_isClosed_subset (isClosed_distSupport _) hdHs
  -- their difference is a functional
  set G := F - slotDerivation A i Hd
  obtain ⟨hneg, hnegs⟩ := hdHd.mulFunctional_spec hdHc
    (φ := fun _ => (-1 : ℝ)) contMDiff_const
  have hGe : G = F + mulFunctional (fun _ => (-1 : ℝ)) (slotDerivation A i Hd) := funext fun w => by
    by_cases hw : IsSmoothKernel w
    · rw [Pi.add_apply, mulFunctional_apply hw,
        show ((fun _ => (-1 : ℝ)) • w : Kernel E k) = (-1 : ℝ) • w from rfl,
        hdHd.map_smul _ _ ((isAdmissible_iff hdHc).2 hw)]
      simp [G, sub_eq_add_neg]
    · simp [G, mulFunctional, hw, slotDerivation]
  obtain ⟨hGd, hGs⟩ := hF.1.add_spec hneg hF.2.1
    (hdHc.of_isClosed_subset (isClosed_distSupport _) (hnegs.trans inter_subset_left))
  rw [← hGe] at hGd hGs
  have hGW : distSupport G ⊆ univ.pi W := hGs.trans
    (union_subset hF.2.2.1 ((hnegs.trans inter_subset_left).trans ((hdHs.trans hHs).trans hLHW)))
  have hGc : IsCompact (distSupport G) := (hF.2.1.union hdHc).of_isClosed_subset
    (isClosed_distSupport _)
    (hGs.trans (union_subset_union_right _ (hnegs.trans inter_subset_left)))
  -- a cut-off in the place
  obtain ⟨ψ, hψ, hψc, hψB, hψ1, -⟩ := MicrolocalSheaf.exists_cutoff_eq_one_nhdsSet
    (isCompact_iUnion hD') Metric.isOpen_ball (iUnion_subset hD'B)
  let φ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun x => 1 - ψ (x i)
  have hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ := contMDiff_pow_iff_contDiff.2
    (contDiff_const.sub (hψ.comp (contDiff_apply ℝ _ i)))
  obtain ⟨hGφ, hGφs⟩ := hGd.mulFunctional_spec hGc hφ
  have hGφc : IsCompact (distSupport (mulFunctional φ G)) :=
    hGc.of_isClosed_subset (isClosed_distSupport _) (hGφs.trans inter_subset_left)
  -- away from the smaller ball the difference kills the products
  have hzero : ∀ γ u g, mulFunctional φ G (insertSlot i γ (tmul u g)).1 = 0 := by
    intro γ u g
    let u' : smoothArrays E 1 := ⟨fun x => (1 - ψ (x 0)) • u.1 x,
      show ContDiff ℝ ∞ fun x : Fin 1 → EuclideanSpace ℝ (Fin n) => (1 - ψ (x 0)) • u.1 x from
        (contDiff_const.sub (hψ.comp (contDiff_apply ℝ _ 0))).smul
          (show ContDiff ℝ ∞ u.1 from u.2)⟩
    have hu' : ∀ δ x, x 0 ∈ D' δ → (projectForm u').1 =ᶠ[𝓝 x] 0 := fun δ x hx => by
      filter_upwards [((continuous_apply (0 : Fin 1)).tendsto x).eventually
        (hψ1.filter_mono (nhds_le_nhdsSet (mem_iUnion.2 ⟨δ, hx⟩)))] with y hy
      funext α
      show E.projectKernel u'.1 y α = 0
      simp [FieldBundle.projectKernel, u', hy]
    have he : (φ • (insertSlot i γ (tmul u g)).1 : Kernel E k) =
        (insertSlot i γ (tmul u' g)).1 := by
      funext x α
      show φ x * (insertSlot i γ (tmul u g)).1 x α = _
      rw [insertSlot_apply, insertSlot_apply]
      split_ifs
      · show (1 - ψ (x i)) * (g.1 _ * u.1 _ _) = g.1 _ * ((1 - ψ (x i)) * u.1 _ _)
        ring
      · rw [mul_zero]
    rw [mulFunctional_apply (isSmoothKernel_smoothArrays _), he]
    set w := insertSlot i γ (tmul u' g)
    show F w.1 - slotDerivation A i Hd w.1 = 0
    have hFw : F w.1 = Fl (projectForm w) :=
      (hF.1.apply_projectKernel _
        ((isAdmissible_iff hF.2.1).2 (isSmoothKernel_smoothArrays _))).symm
    have hcomm : projectForm (slotOperator hA i w) = slotOperator hA i (projectForm w) :=
      Subtype.ext <| by
        show E.projectKernel (applyAt 1 A i (parity w.1)) =
          applyAt 1 A i (parity (E.projectKernel w.1))
        rw [parity_projectKernel,
          hA.projectKernel_applyAt 1 i (isSmoothKernel_smoothArrays w).parity]
    have hHw : slotDerivation A i Hd w.1 = H (slotOperator hA i (projectForm w)) := by
      rw [slotDerivation_apply A i Hd (isSmoothKernel_smoothArrays w),
        show applyAt 1 A i (parity w.1) = (slotOperator hA i w).1 from rfl,
        show Hd = formFunctional (H.comp projectForm) from rfl, formFunctional_apply,
        LinearMap.comp_apply, hcomm]
    rw [hFw, hHw, projectForm_insertSlot_tmul, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun δ _ => ?_
    rw [slotOperator_insertSlot_tmul, map_smul, hHins, smul_eq_mul, ← mul_assoc,
      slotSign_mul_self, one_mul, sub_eq_zero]
    exact hHγe δ _ (hu' δ) _
  -- so it vanishes
  obtain ⟨LG, hLG, -, NG, KG, hKG, hGb⟩ :=
    hGφ.exists_bound hGφc isOpen_univ (subset_univ _)
  have hall : ∀ w : smoothArrays E k, mulFunctional φ G w.1 = 0 := fun w => by
    let Gl := functionalForm hGφ hGφc
    show Gl w = 0
    rw [← sum_insertSlot_extractSlot i w, map_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    obtain ⟨Kt, hKt, htr⟩ := exists_norm_transfer_le (insertWord i γ) (splitMap n i) NG
    have e := eq_zero_of_tmul (A := Fin 1 → Fin E.size)
      (L₁ := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => fun _ : Fin 1 => x i) '' LG)
      (L₂ := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => fun j : Rest i => x j.1) '' LG)
      (hLG.image (continuous_pi fun _ => continuous_apply i))
      (hLG.image (continuous_pi fun j => continuous_apply _)) (N := NG) (K := KG * Kt)
      (Gl.comp (insertSlot i γ))
      (fun f a ha hb => (hGb _ (isSmoothKernel_smoothArrays (insertSlot i γ f)) (Kt * a)
        (mul_nonneg hKt ha) fun m hm x hx => htr f x a ha
          (fun l hl => hb l hl _ ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) m hm).trans_eq (by ring))
      fun u g => hzero γ u g
    exact LinearMap.congr_fun e (extractSlot i γ w)
  let χ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun x => ψ (x i)
  have hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_pow_iff_contDiff.2 (hψ.comp (contDiff_apply ℝ _ i))
  have hGχ : mulFunctional χ G = G := funext fun s => by
    by_cases hs : IsSmoothKernel s
    · have h1 : G ((φ • s : Kernel E k) + χ • s) = G s :=
        congrArg G (funext fun x => funext fun α =>
        show (1 - ψ (x i)) * s x α + ψ (x i) * s x α = s x α by ring)
      rw [hGd.map_add _ _ ((isAdmissible_iff hGc).2 (hs.mul_fun hφ))
        ((isAdmissible_iff hGc).2 (hs.mul_fun hχ)), ← mulFunctional_apply (φ := φ) (F := G) hs,
        hall ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩, zero_add] at h1
      rw [mulFunctional_apply hs, h1]
    · rw [mulFunctional, if_neg hs, hGd.apply_of_not_isAdmissible s fun ha => hs ha.1]
  have hGB : distSupport G ⊆ univ.pi (update W i (Metric.ball c r)) := fun x hx j _ => by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      have hx' := ((hGd.mulFunctional_spec hGc hχ).2 (hGχ.symm ▸ hx)).2
      have hsubχ : tsupport χ ⊆ (fun y : Fin k → EuclideanSpace ℝ (Fin n) => y j) ⁻¹' tsupport ψ :=
        closure_minimal (fun y hy => subset_tsupport ψ hy)
          ((isClosed_tsupport ψ).preimage (continuous_apply j))
      exact hψB (hsubχ hx')
    · rw [update_of_ne hj]; exact hGW hx j trivial
  -- the degree
  have hdeg : ∀ (Q : Functional E k) (d : ℤ), IsDistribution Q →
      IsOfDegree (restrictDegree (fun e => ∑ j, e j + d = 0) Q) d := fun Q d hQ t ht h0 => by
    rw [restrictDegree_apply _ Q ht.1, show degreeMask (fun e => ∑ j, e j + d = 0) t = 0 from
      funext fun x => funext fun α => by
        simp only [degreeMask, Pi.zero_apply]
        split_ifs with hα
        · exact h0 x α hα
        · rfl, hQ.map_zero]
  obtain ⟨hRd, hRs⟩ := restrictDegree_spec (fun e => ∑ j, e j + p = 0) hHd hHc
  obtain ⟨hGRd, hGRs⟩ := restrictDegree_spec (fun e => ∑ j, e j + q = 0) hGd hGc
  refine ⟨restrictDegree (fun e => ∑ j, e j + p = 0) Hd,
    ⟨hRd, hHc.of_isClosed_subset (isClosed_distSupport _) hRs, hRs.trans (hHs.trans hLHW),
      hdeg Hd p hHd⟩, ?_⟩
  have e : F - slotDerivation A i (restrictDegree (fun e => ∑ j, e j + p = 0) Hd) =
      restrictDegree (fun e => ∑ j, e j + q = 0) G := by
    have hP : (fun e : Fin k → ℤ => ∑ j, update e i (e i + 1) j + p = 0) =
        fun e => ∑ j, e j + q = 0 := funext fun e => by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    rw [hA.slotDerivation_restrictDegree, hP, restrictDegree_sub,
      hF.2.2.2.restrictDegree_eq_self hF.1 hF.2.1]
  rw [e]
  exact ⟨hGRd, hGc.of_isClosed_subset (isClosed_distSupport _) hGRs, hGRs.trans hGB,
    hdeg G q hGd⟩

end BVTheory
