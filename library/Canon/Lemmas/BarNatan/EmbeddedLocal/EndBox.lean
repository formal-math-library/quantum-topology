/-
The line sum of a line does not change when the line is changed near one of its ends.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.ArchHandle
import Canon.Lemmas.BarNatan.EmbeddedLocal.MovingLines
import Canon.Lemmas.BarNatan.EmbeddedLocal.SheetChart

/-!
# Changing a line near its ends

A line runs from a point of a surface to another one and crosses the surface in between.  Its line
sum does not change when the line is changed near its start, or near its end, in a small region in
which the surface is one sheet; the line may cross this sheet any number of times.  For the pieces
of the line between two crossings with the same sheet contribute nothing, and what is left can be
moved to its place without crossing the sheet.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_zero_of_sheetChart`: a line near one sheet.
* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_of_firstBox`,
  `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_of_lastBox`: lines that differ near one sheet, at
  the start and at the end.
* `RefinedNotions.EmbeddedLocal.TubeTheory.exists_lineSum_eq_of_end`: the same near every point and
  direction that does not cross the surface.
-/

open Set Function Filter Metric Topology FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] {l : ℂ × ℝ →L[ℝ] ℝ} {a b : ℝ}
  {p q : ℂ × ℝ} {γ γ' : ℝ → ℂ × ℝ} {F F' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}

/-- A window along a single point of a curve has one plane. -/
theorem AlongOn.eq_zero (h : AlongOn Ω U γ a a F m) : m = 0 := by
  obtain ⟨φ, hφ, h1, h2, -⟩ := h.exists_param
  have h3 := hφ.injective (h1.trans h2.symm)
  exact_mod_cast show (m : ℝ) = 0 by linarith

/-- A line that stays near one sheet of the surface has the line sum zero. -/
theorem TubeTheory.lineSum_eq_zero_of_sheet (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {e Ψ : ℂ × ℝ → ℂ × ℝ} {c : ℝ} {N : Set (ℂ × ℝ)} (he : IsWindow Ω e)
    (heU : ∀ q, e q ∈ U ↔ q.2 = 0) (hΨ : ContDiff ℝ ∞ Ψ) (hΨl : ∀ p, (Ψ p).1.im = l p - c)
    (hN : IsOpen N) (hNe : ∀ p ∈ N, e (Ψ p) = p) (hγ : ContDiff ℝ ∞ γ) (hl : ∀ t, l (γ t) = t)
    (h : ∀ t ∈ Icc a b, γ t ∈ N) (hF : AlongOn Ω U γ a b F m) : L.lineSum F U m = 0 := by
  obtain ⟨φ, hφ, h1, hm, hFφ⟩ := hF.exists_param
  have hc : ContDiff ℝ ∞ fun y : ℝ => Ψ (γ (y + c)) :=
    hΨ.comp (hγ.comp (contDiff_id.add contDiff_const))
  have hFc : Continuous fun x : ℝ => F ((x : ℂ), (0 : ℝ)) :=
    hF.isWindow.contDiff.continuous.comp (by fun_prop)
  refine Finset.sum_eq_zero fun i hi => sub_eq_zero.2 ?_
  have hi := Finset.mem_range.1 hi
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have hsub : Icc (i + 1 : ℝ) (i + 2) ⊆ Icc (1 : ℝ) (m + 1) :=
    Icc_subset_Icc (by linarith [i.cast_nonneg (α := ℝ)]) (by linarith)
  refine L.cls_eq_of_isotopicIn
    (L.isSurface_implant_tubedPlanes hU hF.isWindow hF.preimage_eq (by omega))
    (L.isSurface_implant_handledPlanes hU hF.isWindow hF.preimage_eq (by omega))
    (isotopicIn_arch he heU hF.isWindow hF.preimage_eq hi (a := fun y => (Ψ (γ (y + c))).1.re)
      (b := fun y => (Ψ (γ (y + c))).2) (Complex.reCLM.contDiff.comp hc.fst) hc.snd ?_)
  have hmem : ∀ᶠ x : ℝ in 𝓝ˢ (Icc (i + 1 : ℝ) (i + 2)), F ((x : ℂ), (0 : ℝ)) ∈ N := by
    refine mem_nhdsSet_iff_forall.2 fun x hx => hFc.continuousAt.preimage_mem_nhds (hN.mem_nhds ?_)
    rw [hFφ.self_of_nhdsSet x (hsub hx)]
    refine h _ ⟨?_, ?_⟩
    · rw [← h1]
      exact hφ.monotone (hsub hx).1
    · rw [← hm]
      exact hφ.monotone (hsub hx).2
  filter_upwards [hmem, nhdsSet_mono hsub hFφ] with x hx hx'
  refine ⟨φ x - c, ?_⟩
  rw [hx'] at hx ⊢
  simp only [sub_add_cancel]
  refine (hNe _ hx).symm.trans (congrArg e (Prod.ext (Complex.ext ?_ ?_) rfl))
  · simp
  · simp [hΨl, hl]

/-- **Curves on one side of a sheet.**  Let two curves agree except near one sheet of the surface,
where they run on the same side of it, or start and end on it.  Then they have the same line sum. -/
theorem TubeTheory.lineSum_eq_of_sheetChart (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r : ℝ} (hS : IsSheetChart Ω U l c r Φ Ψ) (hγ : ContDiff ℝ ∞ γ)
    (hl : ∀ t, l (γ t) = t) (hγ' : ContDiff ℝ ∞ γ') (hl' : ∀ t, l (γ' t) = t) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) (hψs : Surjective ψ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, (γ t ∈ Ω ∧ (γ t ∈ U → CrossesAt U (deriv γ t) (γ t)) ∧ γ' (ψ t) = γ t ∧
        deriv (fun t => γ' (ψ t)) t = deriv γ t) ∨
      (Ψ (γ t) ∈ ball (0 : ℂ × ℝ) r ∧ Ψ (γ' (ψ t)) ∈ ball (0 : ℂ × ℝ) r ∧
        (0 < (Ψ (γ t)).2 * (Ψ (γ' (ψ t))).2 ∨ ((Ψ (γ t)).2 = 0 ∧ (Ψ (γ' (ψ t))).2 = 0 ∧
          0 < deriv (fun t => (Ψ (γ t)).2) t * deriv (fun t => (Ψ (γ' (ψ t))).2) t))))
    (hF : AlongOn Ω U γ a b F m) (hF' : AlongOn Ω U γ' (ψ a) (ψ b) F' m') :
    L.lineSum F U m = L.lineSum F' U m' := by
  rcases hab.eq_or_lt with rfl | hab'
  · rw [hF.eq_zero, hF'.eq_zero, TubeTheory.lineSum, TubeTheory.lineSum, Finset.sum_range_zero,
      Finset.sum_range_zero]
  have hg : ContDiff ℝ ∞ fun t => γ' (ψ t) := hγ'.comp hψ
  have hc : ContDiff ℝ ∞ fun t => Ψ (γ t) := hS.contDiff_inv.comp hγ
  have hc' : ContDiff ℝ ∞ fun t => Ψ (γ' (ψ t)) := hS.contDiff_inv.comp hg
  set κ : ℝ → ℝ → ℂ × ℝ := fun s t => Ψ (γ t) + s • (Ψ (γ' (ψ t)) - Ψ (γ t)) with hκ
  have hκc : ∀ s, ContDiff ℝ ∞ (κ s) := fun s => hc.add ((hc'.sub hc).const_smul s)
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ (κ p.1 p.2) :=
    hS.contDiff.comp ((hc.comp contDiff_snd).add
      (contDiff_fst.smul ((hc'.sub hc).comp contDiff_snd)))
  have h0 : (fun t => Φ (κ 0 t)) = γ := funext fun t => by simp [hκ, hS.rightInverse _]
  have h1 : (fun t => Φ (κ 1 t)) = fun t => γ' (ψ t) := funext fun t => by
    simp [hκ, hS.rightInverse _]
  have hU' : IsOpen (Ω \ U) := L.isOpen.sdiff (L.isClosed hU)
  have hlκ : ∀ s t, HasDerivAt (fun t => l (Φ (κ s t))) (1 + s * (deriv ψ t - 1)) t := fun s t => by
    have h2 : ∀ t, l (Φ (κ s t)) = t + s * (ψ t - t) := fun t => by
      simp only [hS.apply_eq, hκ, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Complex.add_im,
        Complex.smul_im, Complex.sub_im, hS.im_inv, hl, hl', smul_eq_mul]
      ring
    simp only [h2]
    exact (hasDerivAt_id t).add (((hψ.differentiable (by simp) t).hasDerivAt.sub
      (hasDerivAt_id t)).const_mul s)
  have hpos' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < 1 + s * (deriv ψ t - 1) := fun s hs t => by
    rcases hs.1.eq_or_lt with rfl | h5
    · simp
    · nlinarith [mul_pos h5 (hψ' t), hs.2]
  have hlpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < l (deriv (fun t => Φ (κ s t)) t) := fun s hs t => by
    have h4 : HasDerivAt (fun t => l (Φ (κ s t))) (l (deriv (fun t => Φ (κ s t)) t)) t :=
      l.hasFDerivAt.comp_hasDerivAt t
        ((hS.contDiff.comp (hκc s)).differentiable (by simp) t).hasDerivAt
    exact h4.unique (hlκ s t) ▸ hpos' s hs t
  refine L.lineSum_eq_of_family hU (γ := fun s t => Φ (κ s t)) hf hab' (fun s hs => ?_)
    (fun s hs t _ h2 => (hlpos s hs t).ne' (by rw [h2, map_zero])) (fun s hs => ?_) (h0 ▸ hF)
    (h1 ▸ hF'.comp (strictMono_of_deriv_pos hψ') hψs)
  · have h2 : StrictMono fun t => l (Φ (κ s t)) :=
      strictMono_of_deriv_pos fun t => (hlκ s t).deriv ▸ hpos' s hs t
    exact (h2.injective.of_comp (f := l)).injOn
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hΨd := hS.contDiff_inv.differentiable (by simp)
  have hΦd := hS.contDiff.differentiable (by simp)
  have hκ2 : ∀ t, (κ s t).2 = (1 - s) * (Ψ (γ t)).2 + s * (Ψ (γ' (ψ t))).2 := fun t => by
    simp only [hκ, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring
  have hκeq : ∀ {t}, γ' (ψ t) = γ t → Φ (κ s t) = γ t := fun {t} ht => by
    simp [hκ, ht, hS.rightInverse _]
  have hball : ∀ {t}, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) r → Ψ (γ' (ψ t)) ∈ ball (0 : ℂ × ℝ) r →
      κ s t ∈ ball (0 : ℂ × ℝ) r := fun ht ht' =>
    (convex_ball (0 : ℂ × ℝ) r).add_smul_sub_mem ht ht' hs
  have hpos : ∀ {x y : ℝ}, 0 < x * y → 0 < x * ((1 - s) * x + s * y) := fun {x y} hxy => by
    have hx : 0 < x * x := mul_self_pos.2 fun h => by simp [h] at hxy
    rcases hs.1.eq_or_lt with rfl | h2
    · simpa using hx
    · nlinarith [mul_nonneg hs1 hx.le, mul_pos h2 hxy]
  have hmem : ∀ t ∈ Icc a b, γ t ∈ U → Φ (κ s t) ∈ U := fun t ht htU => by
    rcases h t ht with ⟨-, -, h2, -⟩ | ⟨h2, h3, h4 | ⟨h4, h5, -⟩⟩
    · rwa [hκeq h2]
    · rw [hS.mem_iff_inv h2] at htU
      simp [htU] at h4
    · rw [hS.mem_iff _ (hball h2 h3), hκ2, h4, h5, mul_zero, mul_zero, add_zero]
  refine exists_alongOn_of_deriv_pos (l := l) L.isOpen hU' (hS.contDiff.comp (hκc s)) (hlpos s hs)
    hab (fun t ht => ?_) (fun t ht htU => ?_) (hmem a ⟨le_rfl, hab⟩ hF.apply_mem.1)
    (hmem b ⟨hab, le_rfl⟩ hF.apply_mem.2)
  · rcases h t ht with ⟨h2, -, h3, -⟩ | ⟨h2, h3, -⟩
    · rwa [hκeq h3]
    · exact hS.mem _ (hball h2 h3)
  · rcases h t ht with ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4 | ⟨h4, h5, h6⟩⟩
    · rw [hκeq h4] at htU ⊢
      have hD : HasDerivAt (fun t => Ψ (γ t)) (fderiv ℝ Ψ (γ t) (deriv γ t)) t :=
        (hΨd _).hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt
      have hD' : HasDerivAt (fun t => Ψ (γ' (ψ t))) (fderiv ℝ Ψ (γ t) (deriv γ t)) t := by
        rw [← h5]
        exact HasFDerivAt.comp_hasDerivAt_of_eq t (hΨd (γ t)).hasFDerivAt
          (hg.differentiable (by simp) t).hasDerivAt h4.symm
      have hκD : HasDerivAt (κ s) (fderiv ℝ Ψ (γ t) (deriv γ t)) t :=
        (hD.add ((hD'.sub hD).const_smul s)).congr_deriv (by simp)
      have h6 : HasDerivAt (fun t => Φ (κ s t)) (fderiv ℝ Φ (Ψ (γ t)) (fderiv ℝ Ψ (γ t)
          (deriv γ t))) t :=
        HasFDerivAt.comp_hasDerivAt_of_eq t (hΦd (Ψ (γ t))).hasFDerivAt hκD (by simp [hκ, h4])
      have h7 := (hΦd (Ψ (γ t))).hasFDerivAt.comp_hasDerivAt t hD
      rw [show Φ ∘ (fun t => Ψ (γ t)) = γ from funext fun t => hS.rightInverse _] at h7
      rw [h6.deriv]
      exact h7.deriv ▸ h3 htU
    · rw [hS.mem_iff _ (hball h2 h3), hκ2] at htU
      exact absurd (hpos h4) (by simp [htU])
    · have h7 : HasDerivAt (fun t => (Ψ (Φ (κ s t))).2) ((1 - s) * deriv (fun t => (Ψ (γ t)).2) t +
          s * deriv (fun t => (Ψ (γ' (ψ t))).2) t) t := by
        simp only [hS.leftInverse _, hκ2]
        exact ((hc.snd.differentiable (by simp) t).hasDerivAt.const_mul _).add
          ((hc'.snd.differentiable (by simp) t).hasDerivAt.const_mul _)
      refine (hS.crossesAt_iff (γ := fun t => Φ (κ s t))
        ((hS.contDiff.comp (hκc s)).differentiable (by simp) t) ?_ ?_).2 ?_
      · rw [hS.leftInverse]
        exact hball h2 h3
      · rw [hS.leftInverse, hκ2, h4, h5, mul_zero, mul_zero, add_zero]
      · rw [h7.deriv]
        exact fun h8 => absurd (hpos h6) (by simp [h8])

/-- An increasing change of the parameter that moves one time and none on the other side of `d`. -/
theorem exists_reparam {t t' d : ℝ} (h : 0 < (t - d) * (t' - d)) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, 0 < deriv ψ s) ∧ Surjective ψ ∧ ψ t = t' ∧
      ∀ s, (s - d) * (t - d) ≤ 0 → ψ s = s := by
  have hid : ∀ s : ℝ, 0 < deriv (fun s : ℝ => s) s := fun s => by simp
  have hg : ContDiff ℝ ∞ fun s : ℝ => s + (t' - t) := contDiff_id.add contDiff_const
  have hg' : ∀ s : ℝ, 0 < deriv (fun s : ℝ => s + (t' - t)) s := fun s => by simp
  have htop : ∀ {ψ : ℝ → ℝ} {x y : ℝ}, (∀ s, x ≤ s → ψ s = s + y) → Tendsto ψ atTop atTop :=
    fun {ψ x y} hψ => (tendsto_atTop_add_const_right _ y tendsto_id).congr' <| by
      filter_upwards [eventually_ge_atTop x] with s hs using (hψ s hs).symm
  have hbot : ∀ {ψ : ℝ → ℝ} {x y : ℝ}, (∀ s, s ≤ x → ψ s = s + y) → Tendsto ψ atBot atBot :=
    fun {ψ x y} hψ => (tendsto_atBot_add_const_right _ y tendsto_id).congr' <| by
      filter_upwards [eventually_le_atBot x] with s hs using (hψ s hs).symm
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨ψ, hψ, hψ', hψl, hψr⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id hg
      hid hg' (sub_pos.1 h1) (show d < t + (t' - t) by linarith)
    refine ⟨ψ, hψ, hψ', hψ.continuous.surjective (htop hψr) (hbot (y := 0) fun s hs => by
      rw [hψl s hs, add_zero]; rfl), by rw [hψr t le_rfl]; ring, fun s hs => hψl s ?_⟩
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_left hs h1)
  · obtain ⟨ψ, hψ, hψ', hψl, hψr⟩ := RibbonGraphB.exists_smooth_increasing_glue hg contDiff_id
      hg' hid (sub_neg.1 h1) (show t + (t' - t) < d by linarith)
    refine ⟨ψ, hψ, hψ', hψ.continuous.surjective (htop (y := 0) fun s hs => by
      rw [hψr s hs, add_zero]; rfl) (hbot hψl), by rw [hψl t le_rfl]; ring, fun s hs => hψr s ?_⟩
    exact sub_nonneg.1 (nonneg_of_mul_nonpos_left hs h1)

/-- **Moving an end along a sheet.**  Two lines agree on one side of the time `d`.  On the other
side both stay near one sheet and meet it only at their end, from the same side.  Then they have the
same line sum. -/
theorem TubeTheory.lineSum_eq_of_side (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r t t' d a' b' : ℝ} (hS : IsSheetChart Ω U l c r Φ Ψ)
    (hγ : ContDiff ℝ ∞ γ) (hl : ∀ t, l (γ t) = t) (hγ' : ContDiff ℝ ∞ γ') (hl' : ∀ t, l (γ' t) = t)
    (htd : 0 < (t - d) * (t' - d)) (hab : a ≤ b)
    (hends : (a = t ∧ a' = t' ∧ b' = b ∧ (b - d) * (t - d) ≤ 0) ∨
      (b = t ∧ b' = t' ∧ a' = a ∧ (a - d) * (t - d) ≤ 0))
    (hb : ∀ s ∈ uIcc t d, Ψ (γ s) ∈ ball (0 : ℂ × ℝ) r)
    (hb' : ∀ s ∈ uIcc t' d, Ψ (γ' s) ∈ ball (0 : ℂ × ℝ) r)
    (hUt : ∀ s ∈ uIcc t d, γ s ∈ U ↔ s = t) (hUt' : ∀ s ∈ uIcc t' d, γ' s ∈ U ↔ s = t')
    (hc : CrossesAt U (deriv γ t) (γ t)) (hc' : CrossesAt U (deriv γ' t') (γ' t'))
    (hd : γ d = γ' d) (hfar : ∀ s ∈ Icc a b, (s - d) * (t - d) < 0 → γ s ∈ Ω ∧
      (γ s ∈ U → CrossesAt U (deriv γ s) (γ s)) ∧ γ' s = γ s ∧ deriv γ' s = deriv γ s)
    (hF : AlongOn Ω U γ a b F m) (hF' : AlongOn Ω U γ' a' b' F' m') :
    L.lineSum F U m = L.lineSum F' U m' := by
  obtain ⟨ψ, hψ, hψ', hψs, hψt, hψd⟩ := exists_reparam htd
  have hm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hdd : ψ d = d := hψd d (by simp)
  have hF'' : AlongOn Ω U γ' (ψ a) (ψ b) F' m' := by
    rcases hends with ⟨rfl, rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl, h1⟩
    · rwa [hψt, hψd _ h1]
    · rwa [hψt, hψd _ h1]
  refine L.lineSum_eq_of_sheetChart hU hS hγ hl hγ' hl' hψ hψ' hψs hab (fun s hs => ?_) hF hF''
  by_cases hsd : (s - d) * (t - d) < 0
  · left
    obtain ⟨h1, h2, h3, h4⟩ := hfar s hs hsd
    have h5 : ψ =ᶠ[𝓝 s] id := by
      have h6 : Continuous fun s : ℝ => (s - d) * (t - d) := by fun_prop
      filter_upwards [h6.continuousAt.eventually_lt continuousAt_const hsd] with u hu
      exact hψd u hu.le
    refine ⟨h1, h2, by rw [h5.eq_of_nhds]; exact h3, ?_⟩
    rw [← h4]
    exact Filter.EventuallyEq.deriv_eq (h5.fun_comp γ')
  · right
    have htd' : t ≠ d := fun h => by simp [h] at htd
    have hst : s ∈ uIcc t d := by
      rw [not_lt] at hsd
      rcases htd'.lt_or_gt with h | h
      · have h1 : s ≤ d := by nlinarith
        rcases hends with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, h2⟩
        · exact mem_uIcc_of_le hs.1 h1
        · exact absurd h2 (by nlinarith [hs.1, hs.2])
      · have h1 : d ≤ s := by nlinarith
        rcases hends with ⟨rfl, -, -, h2⟩ | ⟨rfl, -, -, -⟩
        · exact absurd h2 (by nlinarith [hs.1, hs.2])
        · exact mem_uIcc_of_ge h1 hs.2
    have hmem : ∀ {s}, s ∈ uIcc t d → ψ s ∈ uIcc t' d := fun {s} hs => by
      simpa only [hψt, hdd] using hm.monotone.mapsTo_uIcc hs
    refine ⟨hb s hst, hb' _ (hmem hst), hS.sameSide hγ (hγ'.comp hψ) hb
      (fun s hs => hb' _ (hmem hs)) hUt (fun s hs => ?_) hc ?_ htd'
      (by rw [comp_apply, hdd, hd]) hst⟩
    · rw [comp_apply, hUt' _ (hmem hs), ← hψt, hm.injective.eq_iff]
    · have h1 : HasDerivAt (γ' ∘ ψ) (deriv ψ t • deriv γ' t') t := by
        rw [← hψt]
        exact (hγ'.differentiable (by simp) _).hasDerivAt.scomp t
          (hψ.differentiable (by simp) t).hasDerivAt
      rw [h1.deriv, comp_apply, hψt]
      exact hc'.smul (hψ' t).ne'

/-- Curves that agree on an interval have the same velocity there. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → ℂ × ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hab : a < b) (h : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) : deriv f t = deriv g t :=
  (uniqueDiffOn_Icc hab t ht).eq_deriv _
    ((hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr h.symm (h ht).symm)
    (hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt

/-- A line that stays near one sheet of the surface has the line sum zero. -/
theorem TubeTheory.lineSum_eq_zero_of_sheetChart (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r : ℝ} (hS : IsSheetChart Ω U l c r Φ Ψ) (hr : 0 < r)
    (hγ : ContDiff ℝ ∞ γ) (hl : ∀ t, l (γ t) = t)
    (h : ∀ t ∈ Icc a b, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2)) (hF : AlongOn Ω U γ a b F m) :
    L.lineSum F U m = 0 := by
  obtain ⟨e, he, heU, heΦ⟩ := exists_sheetWindow (Ω := Ω) (U := U) (isWindow_id.comp_of_inverse
    hS.contDiff hS.contDiff_inv hS.leftInverse hS.rightInverse) hr
    fun q hq => ⟨hS.mem q hq, hS.mem_iff q hq⟩
  exact L.lineSum_eq_zero_of_sheet hU he heU hS.contDiff_inv hS.im_inv
    (isOpen_ball.preimage hS.contDiff_inv.continuous)
    (fun p hp => (heΦ _ (ball_subset_closedBall hp)).trans (hS.rightInverse p)) hγ hl h hF

/-- **The first box.**  Two lines agree from the time `d` on, and run near one sheet of the surface
before.  Then they have the same line sum. -/
theorem TubeTheory.lineSum_eq_of_firstBox (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r a' d : ℝ} {p' : ℂ × ℝ} (hS : IsSheetChart Ω U l c r Φ Ψ) (hr : 0 < r)
    (hγ : IsLine U Ω l a b p q γ) (hγ' : IsLine U Ω l a' b p' q γ') (ha : a ≤ d) (ha' : a' ≤ d)
    (hdb : d ≤ b) (h : EqOn γ γ' (Icc d b)) (hN : ∀ t ∈ Icc a d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hN' : ∀ t ∈ Icc a' d, Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) (r / 2)) (hF : AlongOn Ω U γ a b F m)
    (hF' : AlongOn Ω U γ' a' b F' m') : L.lineSum F U m = L.lineSum F' U m' := by
  rcases hdb.eq_or_lt with rfl | hdb
  · rw [L.lineSum_eq_zero_of_sheetChart hU hS hr hγ.contDiff hγ.apply_apply hN hF,
      L.lineSum_eq_zero_of_sheetChart hU hS hr hγ'.contDiff hγ'.apply_apply hN' hF']
  -- the last crossings near the sheet
  have key : ∀ {a : ℝ} {p : ℂ × ℝ} {γ : ℝ → ℂ × ℝ} {F : ℂ × ℝ → ℂ × ℝ} {m : ℕ},
      IsLine U Ω l a b p q γ → a ≤ d → (∀ t ∈ Icc a d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2)) →
      AlongOn Ω U γ a b F m → ∃ t ∈ Icc a d, γ t ∈ U ∧ (∀ s ∈ Icc t d, γ s ∈ U → s = t) ∧
        ∃ G n, AlongOn Ω U γ t b G n ∧ L.lineSum F U m = L.lineSum G U n := by
    intro a p γ F m hγ ha hN hF
    obtain ⟨t, ⟨ht, htU⟩, hmax⟩ := (isCompact_Icc.inter_right
      ((L.isClosed hU).preimage hγ.contDiff.continuous)).exists_isGreatest
      ⟨a, left_mem_Icc.2 ha, hF.apply_mem.1⟩
    obtain ⟨G, j, G', n, hG, hG', hsum⟩ := hF.exists_lineSum_eq_add L hγ.apply_apply
      ⟨ht.1, ht.2.trans hdb.le⟩ htU
    refine ⟨t, ht, htU, fun s hs hsU => (hmax ⟨⟨ht.1.trans hs.1, hs.2⟩, hsU⟩).antisymm hs.1, G', n,
      hG', ?_⟩
    rw [hsum, L.lineSum_eq_zero_of_sheetChart hU hS hr hγ.contDiff hγ.apply_apply
      (fun s hs => hN s ⟨hs.1, hs.2.trans ht.2⟩) hG, zero_add]
  obtain ⟨t, ht, htU, hts, G, n, hG, hsum⟩ := key hγ ha hN hF
  obtain ⟨t', ht', htU', hts', G', n', hG', hsum'⟩ := key hγ' ha' hN' hF'
  rw [hsum, hsum']
  have hfar : ∀ s ∈ Icc d b, γ s ∈ Ω ∧ (γ s ∈ U → CrossesAt U (deriv γ s) (γ s)) ∧ γ' s = γ s ∧
      deriv γ' s = deriv γ s := fun s hs =>
    have hs' : s ∈ Icc a b := ⟨ha.trans hs.1, hs.2⟩
    ⟨hγ.mem s hs', hγ.crossesAt s hs', (h hs).symm,
      (deriv_eq_of_eqOn_Icc hγ.contDiff hγ'.contDiff hdb h hs).symm⟩
  have hdd : γ d = γ' d := h (left_mem_Icc.2 hdb.le)
  by_cases hd : γ d ∈ U
  · obtain rfl := hts d ⟨ht.2, le_rfl⟩ hd
    obtain rfl := hts' d ⟨ht'.2, le_rfl⟩ (hdd ▸ hd)
    exact L.lineSum_eq_of_sheetChart hU hS hγ.contDiff hγ.apply_apply hγ'.contDiff hγ'.apply_apply
      contDiff_id (fun t => by simp) surjective_id hdb.le (fun s hs => Or.inl (hfar s hs)) hG hG'
  · have h1 : t < d := ht.2.lt_of_ne fun h => hd (h ▸ htU)
    have h1' : t' < d := ht'.2.lt_of_ne fun h => hd (hdd ▸ h ▸ htU')
    have hsub : ball (0 : ℂ × ℝ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
    refine L.lineSum_eq_of_side hU hS hγ.contDiff hγ.apply_apply hγ'.contDiff hγ'.apply_apply
      (mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 h1')) (ht.2.trans hdb.le)
      (Or.inl ⟨rfl, rfl, rfl, ?_⟩) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_) (hγ.crossesAt t ⟨ht.1, ht.2.trans hdb.le⟩ htU)
      (hγ'.crossesAt t' ⟨ht'.1, ht'.2.trans hdb.le⟩ htU') hdd (fun s hs hsd => hfar s ⟨?_, hs.2⟩)
      hG hG'
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hdb.le) (sub_nonpos.2 h1.le)
    · rw [uIcc_of_le h1.le] at hs
      exact hsub (hN s ⟨ht.1.trans hs.1, hs.2⟩)
    · rw [uIcc_of_le h1'.le] at hs
      exact hsub (hN' s ⟨ht'.1.trans hs.1, hs.2⟩)
    · rw [uIcc_of_le h1.le] at hs
      exact ⟨hts s hs, fun h => h ▸ htU⟩
    · rw [uIcc_of_le h1'.le] at hs
      exact ⟨hts' s hs, fun h => h ▸ htU'⟩
    · by_contra! h2
      exact hsd.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h2.le) (sub_nonpos.2 h1.le))

/-- **The last box.**  Two lines agree until the time `d`, and run near one sheet of the surface
afterwards.  Then they have the same line sum. -/
theorem TubeTheory.lineSum_eq_of_lastBox (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r b' d : ℝ} {q' : ℂ × ℝ} (hS : IsSheetChart Ω U l c r Φ Ψ) (hr : 0 < r)
    (hγ : IsLine U Ω l a b p q γ) (hγ' : IsLine U Ω l a b' p q' γ') (hb : d ≤ b) (hb' : d ≤ b')
    (had : a ≤ d) (h : EqOn γ γ' (Icc a d)) (hN : ∀ t ∈ Icc d b, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hN' : ∀ t ∈ Icc d b', Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) (r / 2)) (hF : AlongOn Ω U γ a b F m)
    (hF' : AlongOn Ω U γ' a b' F' m') : L.lineSum F U m = L.lineSum F' U m' := by
  rcases had.eq_or_lt with rfl | had
  · rw [L.lineSum_eq_zero_of_sheetChart hU hS hr hγ.contDiff hγ.apply_apply hN hF,
      L.lineSum_eq_zero_of_sheetChart hU hS hr hγ'.contDiff hγ'.apply_apply hN' hF']
  -- the first crossings near the sheet
  have key : ∀ {b : ℝ} {q : ℂ × ℝ} {γ : ℝ → ℂ × ℝ} {F : ℂ × ℝ → ℂ × ℝ} {m : ℕ},
      IsLine U Ω l a b p q γ → d ≤ b → (∀ t ∈ Icc d b, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2)) →
      AlongOn Ω U γ a b F m → ∃ t ∈ Icc d b, γ t ∈ U ∧ (∀ s ∈ Icc d t, γ s ∈ U → s = t) ∧
        ∃ G n, AlongOn Ω U γ a t G n ∧ L.lineSum F U m = L.lineSum G U n := by
    intro b q γ F m hγ hb hN hF
    obtain ⟨t, ⟨ht, htU⟩, hmin⟩ := (isCompact_Icc.inter_right
      ((L.isClosed hU).preimage hγ.contDiff.continuous)).exists_isLeast
      ⟨b, right_mem_Icc.2 hb, hF.apply_mem.2⟩
    obtain ⟨G, j, G', n, hG, hG', hsum⟩ := hF.exists_lineSum_eq_add L hγ.apply_apply
      ⟨had.le.trans ht.1, ht.2⟩ htU
    refine ⟨t, ht, htU, fun s hs hsU => hs.2.antisymm (hmin ⟨⟨hs.1, hs.2.trans ht.2⟩, hsU⟩), G, j,
      hG, ?_⟩
    rw [hsum, L.lineSum_eq_zero_of_sheetChart hU hS hr hγ.contDiff hγ.apply_apply
      (fun s hs => hN s ⟨ht.1.trans hs.1, hs.2⟩) hG', add_zero]
  obtain ⟨t, ht, htU, hts, G, n, hG, hsum⟩ := key hγ hb hN hF
  obtain ⟨t', ht', htU', hts', G', n', hG', hsum'⟩ := key hγ' hb' hN' hF'
  rw [hsum, hsum']
  have hfar : ∀ s ∈ Icc a d, γ s ∈ Ω ∧ (γ s ∈ U → CrossesAt U (deriv γ s) (γ s)) ∧ γ' s = γ s ∧
      deriv γ' s = deriv γ s := fun s hs =>
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans hb⟩
    ⟨hγ.mem s hs', hγ.crossesAt s hs', (h hs).symm,
      (deriv_eq_of_eqOn_Icc hγ.contDiff hγ'.contDiff had h hs).symm⟩
  have hdd : γ d = γ' d := h (right_mem_Icc.2 had.le)
  by_cases hd : γ d ∈ U
  · obtain rfl := hts d ⟨le_rfl, ht.1⟩ hd
    obtain rfl := hts' d ⟨le_rfl, ht'.1⟩ (hdd ▸ hd)
    exact L.lineSum_eq_of_sheetChart hU hS hγ.contDiff hγ.apply_apply hγ'.contDiff hγ'.apply_apply
      contDiff_id (fun t => by simp) surjective_id had.le (fun s hs => Or.inl (hfar s hs)) hG hG'
  · have h1 : d < t := ht.1.lt_of_ne fun h => hd (h ▸ htU)
    have h1' : d < t' := ht'.1.lt_of_ne fun h => hd (hdd ▸ h ▸ htU')
    have hsub : ball (0 : ℂ × ℝ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
    refine L.lineSum_eq_of_side hU hS hγ.contDiff hγ.apply_apply hγ'.contDiff hγ'.apply_apply
      (mul_pos (sub_pos.2 h1) (sub_pos.2 h1')) (had.le.trans ht.1)
      (Or.inr ⟨rfl, rfl, rfl, ?_⟩) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_) (hγ.crossesAt t ⟨had.le.trans ht.1, ht.2⟩ htU)
      (hγ'.crossesAt t' ⟨had.le.trans ht'.1, ht'.2⟩ htU') hdd (fun s hs hsd => hfar s ⟨hs.1, ?_⟩)
      hG hG'
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 had.le) (sub_nonneg.2 h1.le)
    · rw [uIcc_of_ge h1.le] at hs
      exact hsub (hN s ⟨hs.1, hs.2.trans ht.2⟩)
    · rw [uIcc_of_ge h1'.le] at hs
      exact hsub (hN' s ⟨hs.1, hs.2.trans ht'.2⟩)
    · rw [uIcc_of_ge h1.le] at hs
      exact ⟨hts s hs, fun h => h ▸ htU⟩
    · rw [uIcc_of_ge h1'.le] at hs
      exact ⟨hts' s hs, fun h => h ▸ htU'⟩
    · by_contra! h2
      exact hsd.not_ge (mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h1.le))

/-- **Changing a line near its end.**  Near a point of the surface and a direction that does not
cross it, a line may be changed near its start or near its end: the line sum stays the same. -/
theorem TubeTheory.exists_lineSum_eq_of_end (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {x v : ℂ × ℝ} (hxΩ : x ∈ Ω) (hxU : x ∈ U) (hv : l v = 1) (h : ¬ CrossesAt U v x) :
    ∃ N ∈ 𝓝 x, ∀ {a b c d : ℝ} {p q : ℂ × ℝ} {f f' : ℝ → ℂ × ℝ}, IsLine U Ω l a b p q f →
      IsLine U Ω l a b p q f' → a ≤ c → c < d → d ≤ b → c = a ∨ d = b →
      (∀ t ∈ Icc a b, t ∉ Ioo c d → f t = f' t) → (∀ t ∈ Icc c d, f t ∈ N ∧ f' t ∈ N) →
      ∀ {F F' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}, AlongOn Ω U f a b F m → AlongOn Ω U f' a b F' m' →
        L.lineSum F U m = L.lineSum F' U m' := by
  obtain ⟨Φ, Ψ, r, hr, hS, hn⟩ := exists_isSheetChart L.isOpen hxΩ hxU
    (L.isSurfaceAt hU x ⟨hxU, hxΩ⟩) hv h
  refine ⟨_, hn (r / 2) (half_pos hr), fun {a b c d p q f f'} hf hf' hac hcd hdb hend hff' hN
    {F F' m m'} hF hF' => ?_⟩
  rcases hend with rfl | rfl
  · exact L.lineSum_eq_of_firstBox hU hS hr hf hf' hcd.le hcd.le hdb
      (fun t ht => hff' t ⟨hcd.le.trans ht.1, ht.2⟩ fun h => h.2.not_ge ht.1)
      (fun t ht => (hN t ht).1) (fun t ht => (hN t ht).2) hF hF'
  · exact L.lineSum_eq_of_lastBox hU hS hr hf hf' hcd.le hcd.le hac
      (fun t ht => hff' t ⟨ht.1, ht.2.trans hcd.le⟩ fun h => h.1.not_ge ht.2)
      (fun t ht => (hN t ht).1) (fun t ht => (hN t ht).2) hF hF'

end RefinedNotions.EmbeddedLocal
