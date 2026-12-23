/-
Motions of the boundary of a cone: families, discs carried along, and maps fixing the bottom.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Flip

/-!
# Maps of the boundary of a cone

Families of homeomorphisms of the boundary of a cone compose and invert continuously over the
interval.  One that fixes the bottom is the end of a family fixing the bottom: the side is a disc
round the apex, and there the trick of Alexander applies.

## Main definitions

* `Canon.CraneYetter.CarriesDiscs`: carrying discs about some points of the plane onto others,
  keeping the distance from the centres;
* `Canon.CraneYetter.shellExtend`: a map of the boundary as one of the space of the model.

## Main results

* `Canon.CraneYetter.exists_bottomFixed_family`: the trick of Alexander on the side.
-/

open Set Function unitInterval OnePoint

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

/-- Products of families are families. -/
theorem continuous_family_mul {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {F G : T → X ≃ₜ X} (hF : Continuous fun q : T × X => F q.1 q.2)
    (hG : Continuous fun q : T × X => G q.1 q.2) :
    Continuous fun q : T × X => (F q.1 * G q.1) q.2 :=
  hF.comp (continuous_fst.prodMk hG)

/-- Inverses of a family over the interval are a family. -/
theorem continuous_family_inv {F : I → Shell ≃ₜ Shell}
    (hF : Continuous fun q : I × Shell => F q.1 q.2) :
    Continuous fun q : I × Shell => (F q.1)⁻¹ q.2 := by
  have := compactSpace_shell
  let E : I × Shell ≃ I × Shell :=
    { toFun := fun x => (x.1, F x.1 x.2)
      invFun := fun x => (x.1, (F x.1).symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  exact continuous_snd.comp
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E) (continuous_fst.prodMk hF))

/-- The point of the boundary at a point of the plane. -/
def planeShell (w : ℂ) : Shell := coneSphere (w : OnePoint ℂ)

theorem planeShell_val (w : ℂ) : (planeShell w : ℂ × ℝ) = planeCone w := rfl

theorem planeLift_planeShell (g : ℂ ≃ₜ ℂ) (w : ℂ) :
    planeLift g (planeShell w) = planeShell (g w) :=
  planeLift_coe g w

/-- A map of the boundary carries the disc of radius `4` about each `a m` onto that about `b m`,
keeping the distance from the centre. -/
def CarriesDiscs (F : Shell ≃ₜ Shell) (a b : Fin 4 → ℂ) : Prop :=
  ∀ m e, ‖e‖ ≤ 4 →
    (∃ e', ‖e'‖ = ‖e‖ ∧ F (planeShell (a m + e)) = planeShell (b m + e')) ∧
      ∃ e', ‖e'‖ = ‖e‖ ∧ F (planeShell (a m + e')) = planeShell (b m + e)

theorem CarriesDiscs.one (a : Fin 4 → ℂ) : CarriesDiscs 1 a a :=
  fun _ e _ => ⟨⟨e, rfl, rfl⟩, e, rfl, rfl⟩

theorem CarriesDiscs.mul {F G : Shell ≃ₜ Shell} {a b c : Fin 4 → ℂ} (hF : CarriesDiscs F b c)
    (hG : CarriesDiscs G a b) : CarriesDiscs (F * G) a c := fun m e he => by
  obtain ⟨⟨e₁, n₁, h₁⟩, -⟩ := hG m e he
  obtain ⟨⟨e₂, n₂, h₂⟩, -⟩ := hF m e₁ (n₁.trans_le he)
  obtain ⟨-, e₃, n₃, h₃⟩ := hF m e he
  obtain ⟨-, e₄, n₄, h₄⟩ := hG m e₃ (n₃.trans_le he)
  exact ⟨⟨e₂, n₂.trans n₁, by rw [Homeomorph.mul_apply, h₁, h₂]⟩,
    e₄, n₄.trans n₃, by rw [Homeomorph.mul_apply, h₄, h₃]⟩

theorem CarriesDiscs.inv {F : Shell ≃ₜ Shell} {a b : Fin 4 → ℂ} (hF : CarriesDiscs F a b) :
    CarriesDiscs F⁻¹ b a := fun m e he => by
  obtain ⟨⟨e₁, n₁, h₁⟩, e₂, n₂, h₂⟩ := hF m e he
  exact ⟨⟨e₂, n₂, F.symm_apply_eq.2 h₂.symm⟩, e₁, n₁, F.symm_apply_eq.2 h₁.symm⟩

/-- The same discs in another order. -/
theorem CarriesDiscs.reindex {F : Shell ≃ₜ Shell} {a b : Fin 4 → ℂ} (hF : CarriesDiscs F a b)
    (k : Fin 4 → Fin 4) : CarriesDiscs F (a ∘ k) (b ∘ k) :=
  fun m => hF (k m)

/-- A map of the boundary as a map of the space of the model. -/
def shellExtend (F : Shell ≃ₜ Shell) (x : ℂ × ℝ) : ℂ × ℝ :=
  open Classical in if h : x ∈ coneBoundaryModel false then (F ⟨x, h⟩ : ℂ × ℝ) else x

theorem shellExtend_of_mem (F : Shell ≃ₜ Shell) {x : ℂ × ℝ} (h : x ∈ coneBoundaryModel false) :
    shellExtend F x = F ⟨x, h⟩ :=
  dif_pos h

theorem mapsTo_shellExtend (F : Shell ≃ₜ Shell) :
    MapsTo (shellExtend F) (coneBoundaryModel false) (coneBoundaryModel false) := fun x hx => by
  rw [shellExtend_of_mem F hx]
  exact (F ⟨x, hx⟩).2

theorem leftInvOn_shellExtend (F : Shell ≃ₜ Shell) :
    LeftInvOn (shellExtend F⁻¹) (shellExtend F) (coneBoundaryModel false) := fun x hx => by
  rw [shellExtend_of_mem F hx, shellExtend_of_mem F⁻¹ (F ⟨x, hx⟩).2]
  exact congrArg Subtype.val (F.symm_apply_apply ⟨x, hx⟩)

theorem continuousOn_shellExtend (F : Shell ≃ₜ Shell) :
    ContinuousOn (shellExtend F) (coneBoundaryModel false) :=
  continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp F.continuous).congr
    fun x => (shellExtend_of_mem F x.2).symm)

/-- A family over the interval, held at the ends, as one over the line on the model. -/
theorem continuousOn_shellExtend_family {F : I → Shell ≃ₜ Shell}
    (hF : Continuous fun q : I × Shell => F q.1 q.2) :
    ContinuousOn (fun p : ℝ × ℂ × ℝ => shellExtend (F (projIcc 0 1 zero_le_one p.1)) p.2)
      (univ ×ˢ coneBoundaryModel false) := by
  have h2 : Continuous fun p : ↥((univ : Set ℝ) ×ˢ coneBoundaryModel false) =>
      ((projIcc (0 : ℝ) 1 zero_le_one (p : ℝ × ℂ × ℝ).1, ⟨(p : ℝ × ℂ × ℝ).2, p.2.2⟩) :
        I × Shell) :=
    (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp (hF.comp h2)).congr fun p => (shellExtend_of_mem _ p.2.2).symm)

theorem sidePoint_mem {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (z, -1 / 2 - ‖z‖) ∈ coneBoundaryModel false := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq]
  exact ⟨by linarith, by linarith, .inl (by ring)⟩

/-- A map fixing the bottom, seen from the apex. -/
theorem exists_view (G : Shell ≃ₜ Shell) (hG : ∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G x = x) :
    ∃ φ : ℂ ≃ₜ ℂ, ∃ h : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = z, sideLift φ h = G := by
  have side : ∀ (G : Shell ≃ₜ Shell), (∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G x = x) →
      ∀ (z : ℂ) (hz : ‖z‖ ≤ 1 / 2), (G ⟨_, sidePoint_mem hz⟩ : ℂ × ℝ) =
        ((G ⟨_, sidePoint_mem hz⟩ : ℂ × ℝ).1, -1 / 2 - ‖(G ⟨_, sidePoint_mem hz⟩ : ℂ × ℝ).1‖) := by
    intro G hG z hz
    by_cases h : ‖z‖ = 1 / 2
    · rw [hG _ (by simp only [h]; norm_num)]
    · have hne : (G ⟨_, sidePoint_mem hz⟩ : ℂ × ℝ).2 ≠ -1 := fun e => by
        have := G.injective (hG _ e)
        rw [this] at e
        simp only at e
        exact h (by linarith)
      obtain ⟨e, -⟩ := shell_side (G ⟨_, sidePoint_mem hz⟩).2 hne
      exact Prod.ext rfl (by rw [e]; ring)
  let view : (Shell ≃ₜ Shell) → ℂ → ℂ := fun G z =>
    if hz : ‖z‖ ≤ 1 / 2 then (G ⟨_, sidePoint_mem hz⟩ : ℂ × ℝ).1 else z
  have hfix : ∀ G : Shell ≃ₜ Shell, (∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G x = x) →
      ∀ z, 1 / 2 ≤ ‖z‖ → view G z = z := fun G hG z hz => by
    simp only [view]
    split_ifs with h
    · rw [hG _ (by simp only [le_antisymm h hz]; norm_num)]
    · rfl
  have hc : ∀ G : Shell ≃ₜ Shell, (∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G x = x) →
      Continuous (view G) := fun G hG => by
    rw [← continuousOn_univ, ← show {z : ℂ | ‖z‖ ≤ 1 / 2} ∪ {z | 1 / 2 ≤ ‖z‖} = univ from
      eq_univ_of_forall fun z => le_total ‖z‖ (1 / 2)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have h : Continuous fun z : {z : ℂ | ‖z‖ ≤ 1 / 2} =>
          ((⟨_, sidePoint_mem z.2⟩ : Shell)) := Continuous.subtype_mk (by fun_prop) _
      exact (continuous_fst.comp (continuous_subtype_val.comp (G.continuous.comp h))).congr
        fun z => by
          show _ = view G (z : ℂ)
          simp only [view, comp_apply]
          rw [dif_pos (show ‖(z : ℂ)‖ ≤ 1 / 2 from z.2)]
    · exact continuousOn_id.congr fun z hz => hfix G hG z hz
  have hinv : ∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G⁻¹ x = x := fun x hx =>
    G.symm_apply_eq.2 (hG x hx).symm
  have cancel : ∀ G : Shell ≃ₜ Shell, (∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G x = x) →
      (∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G⁻¹ x = x) → ∀ z, view G⁻¹ (view G z) = z := by
    intro G hG hG' z
    by_cases hz : ‖z‖ ≤ 1 / 2
    · have hv : view G z = (G ⟨_, sidePoint_mem hz⟩ : ℂ × ℝ).1 := dif_pos hz
      have hn : ‖view G z‖ ≤ 1 / 2 := by
        have h : _ ∧ _ ∧ _ := (G ⟨_, sidePoint_mem hz⟩).2
        rw [hv]
        simp only [sideSign, cond_false] at h
        linarith [h.1, h.2.1]
      rw [show view G⁻¹ (view G z) = (G⁻¹ ⟨_, sidePoint_mem hn⟩ : ℂ × ℝ).1 from dif_pos hn]
      have e : (⟨_, sidePoint_mem hn⟩ : Shell) = G ⟨_, sidePoint_mem hz⟩ :=
        Subtype.ext (by rw [side G hG z hz]; simp only [hv])
      rw [e]
      exact congrArg (fun x : Shell => (x : ℂ × ℝ).1) (G.symm_apply_apply _)
    · rw [hfix G hG z (le_of_not_ge hz), hfix G⁻¹ hG' z (le_of_not_ge hz)]
  refine ⟨{ toFun := view G, invFun := view G⁻¹, left_inv := cancel G hG hinv,
            right_inv := fun z => by simpa using cancel G⁻¹ hinv (by simpa using hG) z,
            continuous_toFun := hc G hG, continuous_invFun := hc G⁻¹ hinv }, hfix G hG,
    Homeomorph.ext fun x => Subtype.ext ?_⟩
  show sideMove (view G) (x : ℂ × ℝ) = _
  rw [sideMove]
  split_ifs with h
  · rw [hG x h]
  · obtain ⟨e, hlt⟩ := shell_side x.2 h
    have hx : (⟨_, sidePoint_mem hlt.le⟩ : Shell) = x :=
      Subtype.ext (Prod.ext rfl (by simp only; rw [e]; ring))
    have := side G hG _ hlt.le
    rw [show view G (x : ℂ × ℝ).1 = (G ⟨_, sidePoint_mem hlt.le⟩ : ℂ × ℝ).1 from dif_pos hlt.le]
    rw [hx] at this ⊢
    exact this.symm

/-- The shrunk copy of a map of the plane. -/
def shrunk (φ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  if t = 0 then z else (t : ℂ) * φ (z / t)

theorem exists_shrunk_family (φ : ℂ ≃ₜ ℂ) (h : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = z) :
    ∃ Φ : I → ℂ ≃ₜ ℂ, (Continuous fun q : I × ℂ => Φ q.1 q.2) ∧ Φ 0 = 1 ∧ Φ 1 = φ ∧
      ∀ t z, 1 / 2 ≤ ‖z‖ → Φ t z = z := by
  have hb : ∀ z, ‖φ z - z‖ ≤ 1 := fun z => by
    rcases le_or_gt (1 / 2) ‖z‖ with hz | hz
    · simp [h z hz]
    · have : ‖φ z‖ < 1 / 2 := by
        by_contra! hle
        rw [φ.injective (h _ hle)] at hle
        linarith
      linarith [norm_sub_le (φ z) z]
  have hfix : ∀ ψ : ℂ → ℂ, (∀ z, 1 / 2 ≤ ‖z‖ → ψ z = z) →
      ∀ (t : I) z, 1 / 2 ≤ ‖z‖ → shrunk ψ t z = z := fun ψ hψ t z hz => by
    rw [shrunk]
    split_ifs with ht
    · rfl
    · have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      rw [hψ]
      · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, le_div_iff₀ h0]
        nlinarith [t.2.2]
  have hc : Continuous fun q : I × ℂ => shrunk φ q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
    by_cases ht : (t : ℝ) = 0
    · have e : shrunk φ t z = z := if_pos ht
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun q : I × ℂ => (?_ : ‖shrunk φ q.1 q.2 - shrunk φ t z‖ ≤ (q.1 : ℝ) + ‖q.2 - z‖))
        ((by fun_prop : Continuous fun q : I × ℂ => (q.1 : ℝ) + ‖q.2 - z‖).tendsto' _ _
          (by simp [ht])))
      rw [e]
      refine (norm_sub_le_norm_sub_add_norm_sub _ q.2 _).trans (add_le_add ?_ le_rfl)
      rw [shrunk]
      split_ifs with hq
      · simpa using q.1.2.1
      · have h0 : (0 : ℝ) < q.1 := lt_of_le_of_ne q.1.2.1 (Ne.symm hq)
        rw [show (q.1 : ℂ) * φ (q.2 / q.1) - q.2 = (q.1 : ℂ) * (φ (q.2 / q.1) - q.2 / q.1) by
          rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')], norm_mul,
          Complex.norm_real, Real.norm_of_nonneg h0.le]
        exact mul_le_of_le_one_right h0.le (hb _)
    · have hU : ∀ᶠ q : I × ℂ in nhds (t, z), (q.1 : ℝ) ≠ 0 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne ht
      refine ContinuousAt.congr (f := fun q : I × ℂ => ((q.1 : ℝ) : ℂ) * φ (q.2 / (q.1 : ℝ)))
        ?_ (hU.mono fun q hq => (if_neg hq).symm)
      have h1 : ContinuousAt (fun q : I × ℂ => ((q.1 : ℝ) : ℂ)) (t, z) :=
        (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_fst)).continuousAt
      exact h1.mul (φ.continuous.continuousAt.comp
        (continuousAt_snd.div h1 (Complex.ofReal_ne_zero.2 ht)))
  have hb' : ∀ t : I, Bijective (shrunk φ t) := fun t => by
    by_cases ht : (t : ℝ) = 0
    · rw [show shrunk φ t = id from funext fun z => if_pos ht]
      exact bijective_id
    · refine bijective_iff_has_inverse.2 ⟨shrunk φ.symm t, fun z => ?_, fun z => ?_⟩ <;>
      · have h0 : (((t : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
        simp [shrunk, ht, mul_div_cancel_left₀, mul_div_cancel₀, h0]
  have hΦ : ∀ t : I, ∃ Φ : ℂ ≃ₜ ℂ, ∀ z, Φ z = shrunk φ t z := fun t =>
    exists_homeomorph_of_bijective (hc.comp (continuous_const.prodMk continuous_id)) (hb' t)
  choose Φ hΦ using hΦ
  refine ⟨Φ, by simpa only [hΦ] using hc, Homeomorph.ext fun z => ?_, Homeomorph.ext fun z => ?_,
    fun t z hz => by rw [hΦ]; exact hfix φ h t z hz⟩
  · rw [hΦ]; exact if_pos rfl
  · rw [hΦ]; simp [shrunk]

/-- **Alexander's trick on the side.** -/
theorem exists_bottomFixed_family (G : Shell ≃ₜ Shell)
    (hG : ∀ x : Shell, (x : ℂ × ℝ).2 = -1 → G x = x) :
    ∃ Ψ : I → Shell ≃ₜ Shell, (Continuous fun q : I × Shell => Ψ q.1 q.2) ∧ Ψ 0 = 1 ∧ Ψ 1 = G ∧
      ∀ t (x : Shell), (x : ℂ × ℝ).2 = -1 → Ψ t x = x := by
  obtain ⟨φ, h, e⟩ := exists_view G hG
  obtain ⟨Φ, hc, h0, h1, hfix⟩ := exists_shrunk_family φ h
  refine ⟨fun t => sideLift (Φ t) (hfix t), (continuous_sideFun hc hfix).congr fun _ => rfl,
    Homeomorph.ext fun x => Subtype.ext ?_, ?_, fun t x hx => Subtype.ext (if_pos hx)⟩
  · show sideMove (Φ 0) (x : ℂ × ℝ) = (x : ℂ × ℝ)
    rw [sideMove, h0]
    split_ifs with hx
    · rfl
    · obtain ⟨e', -⟩ := shell_side x.2 hx
      exact Prod.ext rfl (by simp only [Homeomorph.one_apply]; rw [e']; ring)
  · rw [← e]
    refine Homeomorph.ext fun x => Subtype.ext ?_
    show sideMove (Φ 1) (x : ℂ × ℝ) = sideMove φ (x : ℂ × ℝ)
    rw [h1]

end Canon.CraneYetter

end
