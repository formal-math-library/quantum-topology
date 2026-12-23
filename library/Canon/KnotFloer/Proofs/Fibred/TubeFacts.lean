/-
The tube of a sheet pushed onto the sheet and off it.
-/
import Canon.KnotFloer.Proofs.Fibred.SheetTube
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm

/-!
# The tube of a sheet

In the open side of a piece the thin tubes of a sheet are carried by the flow of the collar onto
the sheet, and onto their halves on either side of it.  The flow keeps the germs along both parts
of the edge, so the same holds with such a germ intersected or adjoined.

## Main results

* `FarFloer.FibredDetection.sheetTube_inter_eq_openTube`
* `FarFloer.FibredDetection.exists_isGroupoidEquiv_openSheet_openTube`
* `FarFloer.FibredDetection.exists_isGroupoidEquiv_half_openTube`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The tube of a sheet in the open side, by real and imaginary parts. -/
def openTube (P : Piece N) (φ : N → ℂ) (a : ℝ) : Set N :=
  {x | 0 < P.height x ∧ 0 < (φ x).re ∧ |(φ x).im| < a}

/-- A tube measured in turns meets the open side in a tube by real and imaginary parts. -/
theorem sheetTube_inter_eq_openTube (hφ : P.IsSheet φ) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 4) :
    {x | 0 < P.height x} ∩ sheetTube P.height φ a =
      openTube P φ (Real.sin (2 * Real.pi * a)) := by
  ext x
  constructor
  · rintro ⟨hx, hxa⟩
    exact ⟨hx, ((mem_sheetTube_iff (hφ.norm_eq_one x (le_of_lt hx)) ha ha').1 hxa).2⟩
  · exact fun hx => ⟨hx.1, (mem_sheetTube_iff (hφ.norm_eq_one x hx.1.le) ha ha').2
      ⟨hx.1.le, hx.2⟩⟩

private theorem mem_openTube_conj_iff {x : N} {a : ℝ} :
    x ∈ openTube P (fun y => starRingEnd ℂ (φ y)) a ↔ x ∈ openTube P φ a := by
  simp [openTube]

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The conjugate of a sheet map is a sheet map of the same sheet. -/
theorem isSheet_conj (hφ : P.IsSheet φ) : P.IsSheet fun y => starRingEnd ℂ (φ y) := by
  have hne : ∀ x, φ x ≠ 1 → starRingEnd ℂ (φ x) ≠ 1 := fun x hx h => hx (by
    simpa using congrArg (starRingEnd ℂ) h)
  have heq : ∀ x, starRingEnd ℂ (φ x) = 1 → φ x = 1 := fun x h => not_not.1 fun h' => hne x h' h
  have hu := hφ.contMDiff_im
  have hh := P.isCompactSide.contMDiff
  have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V ≃L[ℝ] V) {f g : N → V}
      {x : N}, g = L ∘ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
      Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f x) →
      Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g x) := fun {V} _ _ L f g x hg hf hs => by
    subst hg
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, V) (⇑L ∘ f) x
        ((L : V →L[ℝ] V).comp (mfderiv (𝓡 3) 𝓘(ℝ, V) f x)) :=
      (L : V →L[ℝ] V).hasMFDerivAt.comp x ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h1.mfderiv]
    exact L.surjective.comp hs
  let ν : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  refine ⟨Complex.conjCLE.contDiff.contMDiff.comp hφ.contMDiff, fun x hx => by
    simpa using hφ.norm_eq_one x hx, fun x hx h h0 => ?_, fun x hx h => ?_, fun x hx hs h => ?_,
    fun x hx => hne x (hφ.ne_one_of_filled x hx)⟩
  · refine hφ.regular x hx (heq x h) ?_
    rw [show (fun y => (starRingEnd ℂ (φ y)).im) = fun y => (-1 : ℝ) • (φ y).im by
      funext y; simp] at h0
    have h1 := (hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.const_smul (-1 : ℝ)
    rw [show (fun y => (-1 : ℝ) • (φ y).im) = (-1 : ℝ) • fun y => (φ y).im from rfl,
      h1.mfderiv] at h0
    exact (smul_eq_zero.1 h0).resolve_left (by norm_num)
  · exact hcomp ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ν) (by funext y; simp [ν])
      (hh.prodMk_space hu) (hφ.transverse x hx (heq x h))
  · exact hcomp ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ν)) (by funext y; simp [ν])
      (hh.prodMk_space (P.contMDiff_sign.prodMk_space hu))
      (hφ.transverse_sutures x hx hs (heq x h))

variable [T2Space N] [SigmaCompactSpace N]

/-- A move by a collar flow keeps the germ of either part of the edge. -/
private theorem mem_germ_of_kept {e η h h' q q' : ℝ} (hη : η ≤ e) (hh : h = h' ∨ e ≤ h ∧ e ≤ h')
    (hq : h < e → q' = q ∨ (e ≤ q ∧ e ≤ q') ∨ q ≤ -e ∧ q' ≤ -e) (hη0 : 0 < η) (hlt : h < η) :
    h' = h ∧ (q < η → q' < η) ∧ (-q < η → -q' < η) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hh with h₁ | h₁
    exacts [h₁.symm, absurd h₁.1 (not_le.2 (hlt.trans_le hη))]
  all_goals
    intro hqx
    rcases hq (hlt.trans_le hη) with h₁ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith

/-- **Pushing a tube down.**  The flow of the collar lowers the imaginary part on a thin tube by
any continuous amount that leaves it in the tube, keeping the germs of both parts of the edge. -/
theorem exists_collarPush (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ a ∈ Ioc 0 e, ∀ c : N → ℝ, Continuous c →
      (∀ x ∈ openTube P φ a, 0 ≤ c x ∧ c x < (φ x).im + a) →
      ∃ F : I × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
        (∀ u x, c x = 0 → F (u, x) = x) ∧
        ∀ u, ∀ x ∈ openTube P φ a, F (u, x) ∈ openTube P φ a ∧
          (φ (F (u, x))).im = (φ x).im - (u : ℝ) * c x ∧
          ∀ η ≤ e, ∀ t : N → ℝ, t = P.sign ∨ t = -P.sign → x ∈ sideGerm P.height t η →
            F (u, x) ∈ sideGerm P.height t η := by
  obtain ⟨Φ, hΦ, hΦ0, e, he, h⟩ := exists_collarFlow hφ
  refine ⟨e, he, fun a ha c hc hcb => ⟨fun p => Φ ((p.1 : ℝ) * c p.2) p.2,
    hΦ.comp (((continuous_subtype_val.comp continuous_fst).mul
      (hc.comp continuous_snd)).prodMk continuous_snd), fun x => by simp [hΦ0],
    fun u x hx => by simp [hx, hΦ0], fun u x hx => ?_⟩⟩
  obtain ⟨hxh, hxr, hxv⟩ := hx
  obtain ⟨hc0, hca⟩ := hcb x ⟨hxh, hxr, hxv⟩
  obtain ⟨hv0, hv1⟩ := abs_lt.1 hxv
  have hu0 : 0 ≤ (u : ℝ) * c x := mul_nonneg u.2.1 hc0
  have hu1 : (u : ℝ) * c x ≤ c x := mul_le_of_le_one_left hc0 u.2.2
  obtain ⟨h1, h2, h3, h4⟩ := h x hxh.le hxr (by linarith [ha.2]) ((u : ℝ) * c x)
    ⟨hu0, by linarith [ha.2]⟩
  have hpos : 0 < P.height (Φ ((u : ℝ) * c x) x) :=
    h3.elim (fun h => h.symm ▸ hxh) fun h => he.trans_le h.2
  refine ⟨⟨hpos, h2, ?_⟩, h1, fun η hη t ht hxU => ?_⟩
  · show |(φ (Φ ((u : ℝ) * c x) x)).im| < a
    rw [h1, abs_lt]
    constructor <;> linarith
  obtain ⟨k1, k2, k3⟩ := mem_germ_of_kept hη (h3.imp Eq.symm id) h4 (hxU.1.trans hxU.2.1) hxU.2.1
  refine ⟨hpos, k1.trans_lt hxU.2.1, ?_⟩
  rcases ht with rfl | rfl
  · exact k2 hxU.2.2
  · exact k3 hxU.2.2

/-- **The tube retracts onto the sheet**, and so it does inside the germ of either part of the
edge. -/
theorem exists_isGroupoidEquiv_openSheet_openTube (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ a ∈ Ioc 0 e,
      IsGroupoidEquiv {x | 0 < P.height x ∧ φ x = 1} (openTube P φ a) ∧
      ∀ η ≤ e, ∀ t : N → ℝ, t = P.sign ∨ t = -P.sign →
        IsGroupoidEquiv ({x | 0 < P.height x ∧ φ x = 1} ∩ sideGerm P.height t η)
          (openTube P φ a ∩ sideGerm P.height t η) := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_collarPush hφ
  obtain ⟨e₂, he₂, h₂⟩ := exists_collarPush (isSheet_conj hφ)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun a ha => ?_⟩
  have him : Continuous fun x => (φ x).im :=
    Complex.continuous_im.comp hφ.contMDiff.continuous
  obtain ⟨F, hF, hF0, hFfix, hFT⟩ := h₁ a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩
    (fun x => max (φ x).im 0) (him.max continuous_const) fun x hx =>
      ⟨le_max_right _ _, max_lt (by linarith [ha.1]) (by linarith [(abs_lt.1 hx.2.2).1])⟩
  obtain ⟨G, hG, hG0, hGfix, hGT⟩ := h₂ a ⟨ha.1, ha.2.trans (min_le_right _ _)⟩
    (fun x => max (-(φ x).im) 0) (him.neg.max continuous_const) fun x hx => by
      obtain ⟨hv0, hv1⟩ := abs_lt.1 (mem_openTube_conj_iff.1 hx).2.2
      exact ⟨le_max_right _ _, max_lt (by simp; linarith [ha.1]) (by simp; linarith)⟩
  let H : I × N → N := fun p => F (p.1, G p)
  have hC : ∀ x, 0 < P.height x ∧ φ x = 1 → x ∈ openTube P φ a := fun x hx =>
    ⟨hx.1, by simp [hx.2], by simp [hx.2, ha.1]⟩
  have hkey : ∀ u, ∀ x ∈ openTube P φ a, H (u, x) ∈ openTube P φ a ∧
      (φ (H (u, x))).im = (1 - (u : ℝ)) * (φ x).im ∧
      ∀ η ≤ min e₁ e₂, ∀ t : N → ℝ, t = P.sign ∨ t = -P.sign →
        x ∈ sideGerm P.height t η → H (u, x) ∈ sideGerm P.height t η := by
    intro u x hx
    obtain ⟨g1, g2, g3⟩ := hGT u x (mem_openTube_conj_iff.2 hx)
    obtain ⟨f1, f2, f3⟩ := hFT u _ (mem_openTube_conj_iff.1 g1)
    refine ⟨f1, ?_, fun η hη t ht hxU => f3 η (hη.trans (min_le_left _ _)) t ht
      (g3 η (hη.trans (min_le_right _ _)) t ht hxU)⟩
    rcases le_total 0 (φ x).im with hv | hv
    · have hfix : G (u, x) = x := hGfix u x (max_eq_right (by linarith))
      show (φ (F (u, G (u, x)))).im = _
      rw [f2, hfix, max_eq_left hv]
      ring
    · have hg : (φ (G (u, x))).im = (1 - (u : ℝ)) * (φ x).im := by
        have := g2
        simp only [Complex.conj_im, max_eq_left (neg_nonneg.2 hv)] at this
        linarith
      show (φ (F (u, G (u, x)))).im = _
      rw [f2, hg, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by linarith [u.2.2]) hv)]
      ring
  have hH : Continuous H := hF.comp (continuous_fst.prodMk hG)
  have hend : ∀ x ∈ openTube P φ a, 0 < P.height (H (1, x)) ∧ φ (H (1, x)) = 1 := fun x hx => by
    obtain ⟨⟨k1, k2, -⟩, k3, -⟩ := hkey 1 x hx
    exact ⟨k1, hφ.eq_one_of_im_eq_zero k1.le (by simpa using k3) k2.le⟩
  have hsheet : ∀ u, ∀ x, 0 < P.height x ∧ φ x = 1 →
      0 < P.height (H (u, x)) ∧ φ (H (u, x)) = 1 := fun u x hx => by
    obtain ⟨⟨k1, k2, -⟩, k3, -⟩ := hkey u x (hC x hx)
    exact ⟨k1, hφ.eq_one_of_im_eq_zero k1.le (by simpa [hx.2] using k3) k2.le⟩
  refine ⟨IsGroupoidEquiv.of_push hC H hH.continuousOn (fun x _ => by simp [H, hF0, hG0])
    (fun u x hx => (hkey u x hx).1) (fun u x hx => hsheet u x hx) hend, fun η hη t ht => ?_⟩
  exact IsGroupoidEquiv.of_push (fun x hx => ⟨hC x hx.1, hx.2⟩) H hH.continuousOn
    (fun x _ => by simp [H, hF0, hG0])
    (fun u x hx => ⟨(hkey u x hx.1).1, (hkey u x hx.1).2.2 η hη t ht hx.2⟩)
    (fun u x hx => ⟨hsheet u x hx.1, (hkey u x (hC x hx.1)).2.2 η hη t ht hx.2⟩)
    fun x hx => ⟨hend x hx.1, (hkey 1 x hx.1).2.2 η hη t ht hx.2⟩

/-- **A tube is equivalent to one half with a germ adjoined.**  In a thin tube the half below the
sheet, together with the germ of either part of the edge, is an equivalence into the tube; so is
the half above. -/
theorem exists_isGroupoidEquiv_half_openTube (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ a ∈ Ioc 0 e, ∀ η ≤ e, ∀ t : N → ℝ, t = P.sign ∨ t = -P.sign →
      IsGroupoidEquiv (openTube P φ a ∩ ({x | (φ x).im < 0} ∪ sideGerm P.height t η))
          (openTube P φ a) ∧
        IsGroupoidEquiv (openTube P φ a ∩ ({x | 0 < (φ x).im} ∪ sideGerm P.height t η))
          (openTube P φ a) := by
  have key : ∀ ψ : N → ℂ, P.IsSheet ψ → ∃ e > (0 : ℝ), ∀ a ∈ Ioc 0 e, ∀ η ≤ e,
      ∀ t : N → ℝ, t = P.sign ∨ t = -P.sign →
        IsGroupoidEquiv (openTube P ψ a ∩ ({x | (ψ x).im < 0} ∪ sideGerm P.height t η))
          (openTube P ψ a) := by
    intro ψ hψ
    obtain ⟨e, he, h⟩ := exists_collarPush hψ
    refine ⟨e, he, fun a ha η hη t ht => ?_⟩
    obtain ⟨F, hF, hF0, -, hFT⟩ := h a ha (fun x => max ((ψ x).im + a / 2) 0)
      (((Complex.continuous_im.comp hψ.contMDiff.continuous).add continuous_const).max
        continuous_const) fun x hx =>
      ⟨le_max_right _ _, max_lt (by linarith [ha.1]) (by linarith [(abs_lt.1 hx.2.2).1])⟩
    refine IsGroupoidEquiv.of_push inter_subset_left F hF.continuousOn (fun x _ => hF0 x)
      (fun u x hx => (hFT u x hx).1) (fun u x hx => ⟨(hFT u x hx.1).1, hx.2.imp (fun hv => ?_)
        ((hFT u x hx.1).2.2 η hη t ht)⟩) fun x hx => ⟨(hFT 1 x hx).1, Or.inl ?_⟩
    · show (ψ (F (u, x))).im < 0
      rw [(hFT u x hx.1).2.1]
      linarith [show (ψ x).im < 0 from hv,
        mul_nonneg u.2.1 (le_max_right ((ψ x).im + a / 2) 0)]
    · show (ψ (F (1, x))).im < 0
      rw [(hFT 1 x hx).2.1, Icc.coe_one, one_mul]
      linarith [le_max_left ((ψ x).im + a / 2) 0, ha.1]
  obtain ⟨e₁, he₁, h₁⟩ := key φ hφ
  obtain ⟨e₂, he₂, h₂⟩ := key _ (isSheet_conj hφ)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun a ha η hη t ht =>
    ⟨h₁ a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩ η (hη.trans (min_le_left _ _)) t ht, ?_⟩⟩
  have h := h₂ a ⟨ha.1, ha.2.trans (min_le_right _ _)⟩ η (hη.trans (min_le_right _ _)) t ht
  rw [show openTube P (fun y => starRingEnd ℂ (φ y)) a = openTube P φ a from
    ext fun x => mem_openTube_conj_iff] at h
  simpa using h

end FarFloer.FibredDetection
