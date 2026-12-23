/-
The motion of the runs: onto the levels, and the coupons to the middle depth.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.LevelSquash
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.LevelsCentred
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Moved

/-!
# The motion of the runs

Both layers are pressed onto their levels in both bands and then the depths at the crossings are
moved to the middle.  The result is described by the place and time before the motion: it keeps
the place, its time is linear about the level in the band, and its depth changes only about the
zero of the time of the band at a crossing.

## Main definitions

* `FurtherProofs.Orbifold.IsRunMotion`: what the motion does over the places of the layers.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_runMotion`: the motion.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- The time of a band about its middle, rising towards the middle time. -/
def runBandTime (p q : ℝ) (c : Bool) (T : ℝ) : ℝ :=
  ((p + q) / 2 - sheetTime c T) / (q - p)

/-- In a band the time about its middle is at most one half, outside more. -/
theorem abs_runBandTime_le {p q : ℝ} (hpq : p < q) (c : Bool) (T : ℝ) :
    |runBandTime p q c T| ≤ 1 / 2 ↔ sheetTime c T ∈ Icc p q := by
  rw [runBandTime, abs_div, abs_of_pos (sub_pos.2 hpq), div_le_iff₀ (sub_pos.2 hpq), abs_le,
    mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **What the motion of the runs does** for the profiles `φ` in the bands `[p, q]` widened by `δ`,
on the places up to `e` from the faces, with the scale `ε` and the radius `ρ` about the
crossings. -/
structure IsRunMotion (g : ℕ) (p q δ ε e ρ : ℝ) (φ : Fin 2 → ℝ → ℝ)
    (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ M
  injective : Injective M
  rest : ∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc (p - δ) (q + δ) → M =ᶠ[𝓝 y] id
  middle : ∀ y : ℝ × ℝ × ℝ, y.1 = 1 / 2 →
    (∀ x : RegionIndex g, 2 * ρ < |y.2.1 - rayPlace (.inl x)|) → M =ᶠ[𝓝 y] id
  place : ∀ i (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e →
    (M y).2.1 = y.2.1 ∧ KeepsViewer (fderiv ℝ M y)
  rate : ∀ i (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e → ∃ D χ : ℝ, 0 < D ∧
    ∀ v, (fderiv ℝ M y v).2 = (v.2.1, D * v.2.2 + χ * deriv (φ i) y.2.1 * v.2.1)
  level : ∀ i c (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e → sheetTime c y.2.2 ∈ Icc p q →
    sheetTime c (M y).2.2 =
      bandLevel p q i (φ i) y.2.1 + ε * (sheetTime c y.2.2 - (p + q) / 2)
  slope : ∀ i c (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e → sheetTime c y.2.2 ∈ Icc p q →
    ∀ v, (fderiv ℝ M y v).2.2 =
      ε * v.2.2 + outward c * ((q - p) / 10) * deriv (φ i) y.2.1 * v.2.1
  flat : ∀ i (y y' : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e → (y'.1, y'.2.1) ∈ layerBox i e →
    y'.2.2 = y.2.2 → (∀ v ∈ uIcc y.2.1 y'.2.1, deriv (φ i) v = 0) → (M y').2.2 = (M y).2.2
  depth : ∀ i (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e →
    (∀ x : RegionIndex g, layerOf x = i → 2 * ρ < |y.2.1 - rayPlace (.inl x)| ∨
      ∀ c, 2 * ρ < |runBandTime p q c y.2.2|) →
    (∀ x : RegionIndex g, layerOf x ≠ i → 2 * ρ < |y.2.1 - rayPlace (.inl x)| ∨
      ∃ c, sheetTime c y.2.2 ∈ Icc p q) → (M y).1 = y.1
  coupon : ∀ (x : RegionIndex g) c (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox (layerOf x) e →
    |y.1 - (crossingCentre x).1| ≤ ρ → |y.2.1 - rayPlace (.inl x)| ≤ ρ →
    |runBandTime p q c y.2.2| ≤ ρ →
    (M y).1 = 1 / 2 + (y.1 - (crossingCentre x).1) +
      straightScale (g + 2) * (DefectTQFT.SurgeryHQFT.OpenBook.Model.slitDir.im / 20) /
        raySlope x * (y.2.1 - rayPlace (.inl x))

/-- **The motion of the runs**, for every small radius. -/
theorem eventually_exists_runMotion (g : ℕ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ {p q δ ε e : ℝ}, 0 < p - δ → 0 < δ → p < q → q + δ < 1 / 2 → 0 < e →
      0 < ε → 20 * ε * (q - p + 2 * δ) ≤ q - p → ∀ {φ : Fin 2 → ℝ → ℝ},
      (∀ i, ContDiff ℝ ∞ (φ i)) → (∀ i u, φ i u ∈ Icc (-1 : ℝ) 1) →
      ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
        (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Injective (M t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
          (fderiv ℝ (M t) y (0, 0, 1))) ∧
        IsRunMotion g p q δ ε e ρ φ (M 1) := by
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 8 * ρ < 1 ∧ ∀ x x' : RegionIndex g, x ≠ x' →
      4 * ρ < |rayPlace (.inl x) - rayPlace (.inl x')| := by
    have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ u in 𝓝[>] (0 : ℝ), a * u < b := fun a b hb =>
      ((continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlim 8 1 one_pos, eventually_all.2 fun x : RegionIndex g =>
      eventually_all.2 fun x' : RegionIndex g => show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x ≠ x' →
        4 * ρ < |rayPlace (.inl x) - rayPlace (.inl x')| from by
          by_cases hx : x = x'
          · exact .of_forall fun ρ h => absurd hx h
          · exact (hlim 4 _ (abs_pos.2 (sub_ne_zero.2 fun h =>
              hx (Sum.inl_injective (rayPlace_injective h))))).mono fun ρ h _ => h]
      with ρ h₁ h₂
    exact ⟨h₁, h₂⟩
  filter_upwards [eventually_exists_levelsCentred g, hsmall, self_mem_nhdsWithin]
    with ρ hcent ⟨hρ8, hρsep⟩ (hρ : 0 < ρ) p q δ ε e hp hδ hpq hq he hε hε1 φ hφ hφ1
  have hε20 : ε ≤ 1 / 20 := by nlinarith
  have hεqp : 0 < ε * (q - p) := mul_pos hε (sub_pos.2 hpq)
  obtain ⟨M₂, K₂, s₂, hK₂, hc₂, z₂, o₂, j₂, d₂, hoff, hmid, hbox⟩ :=
    exists_levelSquash hp hδ hpq hq he hε hε1 hφ hφ1
  set L : Bool → Fin 2 → ℝ → ℝ := fun c i u => 1 / 2 + outward c * bandLevel p q i (φ i) u
  set s : Bool → ℝ := fun c => -(outward c * ε * (q - p))
  have hbl : ∀ i u, bandLevel p q i (φ i) u ∈ Icc (p + (q - p) / 10) (q - (q - p) / 10) :=
    fun i u => bandLevel_mem hpq.le i (hφ1 i u)
  have hapart : ∀ i i' u, i ≠ i' →
      3 * (q - p) / 10 ≤ |bandLevel p q i (φ i) u - bandLevel p q i' (φ i') u| := by
    intro i i' u hii
    obtain ⟨a₀, a₁⟩ := hφ1 i u
    obtain ⟨b₀, b₁⟩ := hφ1 i' u
    have a₂ := mul_le_mul_of_nonneg_left a₀ (sub_pos.2 hpq).le
    have a₃ := mul_le_mul_of_nonneg_left a₁ (sub_pos.2 hpq).le
    have b₂ := mul_le_mul_of_nonneg_left b₀ (sub_pos.2 hpq).le
    have b₃ := mul_le_mul_of_nonneg_left b₁ (sub_pos.2 hpq).le
    fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hii |
      (simp only [bandLevel, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
       simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at a₂ a₃ b₂ b₃
       rw [le_abs]
       first | (left; linarith) | (right; linarith))
  obtain ⟨M₄, K₄, s₄, hK₄, hc₄, z₄, o₄, j₄, d₄, k₄, e₄, f₄⟩ := hcent L s
    (fun c i => by
      have := hφ i
      unfold L bandLevel
      fun_prop)
    (fun c => by cases c <;> simp [s, outward, hε.ne', (sub_pos.2 hpq).ne'])
    (fun c i u v hv => by
      obtain ⟨h₁, h₂⟩ := hbl i u
      obtain ⟨v₀, v₁⟩ := hv
      cases c <;> simp only [L, s, outward, Bool.false_eq_true, if_false, if_true, mem_Ioo] <;>
        constructor <;> nlinarith)
  obtain ⟨M, K, sM, hK, hc, zM, oM, jM, dM, eM, dfM⟩ :=
    exists_motion_comp s₂ s₄ ⟨hK₂, hc₂⟩ ⟨hK₄, hc₄⟩ z₂ z₄ o₂ o₄ j₂ j₄ d₂ d₄
  refine ⟨M, K, sM, hK, hc, zM, oM, jM, dM, ?_⟩
  have hd : ∀ {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) → Differentiable ℝ (H 1) :=
    fun hH => (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h2 : ∀ y, (M 1 y).2 = (M₂ 1 y).2 := fun y => by rw [eM, (k₄ 1 _).1]
  have hd2 : ∀ y v, (fderiv ℝ (M 1) y v).2 = (fderiv ℝ (M₂ 1) y v).2 := fun y v =>
    DFunLike.congr_fun (((hd sM y).hasFDerivAt.snd).unique
      ((hd s₂ y).hasFDerivAt.snd.congr_of_eventuallyEq (Eventually.of_forall h2))) v
  -- the scaled time of the level after the squash, by the time before it
  have hZ : ∀ i c (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e →
      (sheetTime c y.2.2 ∈ Icc p q →
        ((M₂ 1 y).2.2 - L c i y.2.1) / s c = runBandTime p q c y.2.2) ∧
      (sheetTime c y.2.2 ∉ Icc p q → 1 / 2 < |((M₂ 1 y).2.2 - L c i y.2.1) / s c|) := by
    intro i c y hy
    have hT : ∀ T, (M₂ 1 (y.1, y.2.1, T)).2.2 - L c i y.2.1 =
        outward c * (sheetTime c (M₂ 1 (y.1, y.2.1, T)).2.2 - bandLevel p q i (φ i) y.2.1) :=
      fun T => by cases c <;> simp [L, sheetTime, outward] <;> ring
    have hs : s c = -(outward c * (ε * (q - p))) := by simp only [s]; ring
    have ho : outward c ≠ 0 := by cases c <;> simp [outward]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show y = (y.1, y.2.1, y.2.2) from rfl, hT, (hbox i _ hy).2.2.2.2.1 c h, hs, runBandTime]
      field_simp
      ring
    · have hmono : StrictMono fun T => (M₂ 1 (y.1, y.2.1, T)).2.2 :=
        strictMono_of_deriv_pos fun T => by
          obtain ⟨D, χ, hD, hv⟩ := (hbox i (y.1, y.2.1, T) hy).2.2.2.1
          have h := (hd s₂ (y.1, y.2.1, T)).hasFDerivAt.comp_hasDerivAt T
            ((hasDerivAt_const T y.1).prodMk ((hasDerivAt_const T y.2.1).prodMk (hasDerivAt_id' T)))
          rw [show deriv (fun T => (M₂ 1 (y.1, y.2.1, T)).2.2) T = _ from
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt T h).deriv]
          simp [hv, hD]
      have hend : ∀ a ∈ Icc p q, (M₂ 1 (y.1, y.2.1, 1 / 2 + outward c * a)).2.2 =
          L c i y.2.1 + outward c * (ε * (a - (p + q) / 2)) := fun a ha => by
        have e₁ : sheetTime c (1 / 2 + outward c * a) = a := by
          cases c <;> simp [sheetTime, outward]
        have := hT (1 / 2 + outward c * a)
        rw [(hbox i (y.1, y.2.1, 1 / 2 + outward c * a) hy).2.2.2.2.1 c (e₁.symm ▸ ha), e₁] at this
        linear_combination this
      have hp' := hend p ⟨le_rfl, hpq.le⟩
      have hq' := hend q ⟨hpq.le, le_rfl⟩
      rw [abs_div, lt_div_iff₀ (abs_pos.2 (by rw [hs]; simp [ho, hεqp.ne'])), hs, abs_neg, abs_mul,
        abs_of_pos hεqp, DualModel.abs_outward, one_mul, lt_abs]
      simp only [mem_Icc, not_and_or, not_le] at h
      cases c <;> simp only [sheetTime, outward, Bool.false_eq_true, if_false, if_true] at h hp' hq'
      · rcases h with h | h
        · left
          linarith [hmono (show 1 / 2 + -1 * p < y.2.2 by linarith)]
        · right
          linarith [hmono (show y.2.2 < 1 / 2 + -1 * q by linarith)]
      · rcases h with h | h
        · right
          linarith [hmono (show y.2.2 < 1 / 2 + 1 * p by linarith)]
        · left
          linarith [hmono (show 1 / 2 + 1 * q < y.2.2 by linarith)]
  -- off the own level the centring rests
  have hother : ∀ i c (y : ℝ × ℝ × ℝ), (y.1, y.2.1) ∈ layerBox i e →
      sheetTime c y.2.2 ∈ Icc p q → ∀ c' i', c' ≠ c ∨ i' ≠ i →
      2 * ρ < |((M₂ 1 y).2.2 - L c' i' y.2.1) / s c'| := by
    intro i c y hy hT c' i' hne
    have e₁ := (hbox i y hy).2.2.2.2.1 c hT
    have e₂ : (M₂ 1 y).2.2 - L c' i' y.2.1 = outward c' *
        (sheetTime c' (M₂ 1 y).2.2 - bandLevel p q i' (φ i') y.2.1) := by
      cases c' <;> simp [L, sheetTime, outward] <;> ring
    have hhalf : |ε * (sheetTime c y.2.2 - (p + q) / 2)| ≤ ε * (q - p) / 2 := by
      rw [abs_mul, abs_of_pos hε, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hT.1], by linarith [hT.2]⟩) hε.le
    have hρε : 2 * ρ * (ε * (q - p)) < (q - p) / 80 := by nlinarith
    rw [e₂, abs_div, show |s c'| = ε * (q - p) by
      cases c' <;> simp [s, outward, abs_mul, abs_of_pos hε, abs_of_pos (sub_pos.2 hpq)],
      lt_div_iff₀ hεqp, abs_mul, DualModel.abs_outward, one_mul]
    obtain ⟨h₁, h₂⟩ := hbl i y.2.1
    obtain ⟨h₁', h₂'⟩ := hbl i' y.2.1
    obtain ⟨g₀, g₁⟩ := abs_le.1 hhalf
    by_cases hcc : c' = c
    · subst hcc
      have := hapart i i' y.2.1 ((hne.resolve_left (not_not.2 rfl)).symm)
      rw [lt_abs]
      rcases le_abs.1 this with h | h
      · left; rw [e₁]; nlinarith
      · right; rw [e₁]; nlinarith
    · have : sheetTime c' (M₂ 1 y).2.2 = -sheetTime c (M₂ 1 y).2.2 := by
        cases c <;> cases c' <;> first | exact absurd rfl hcc | simp [sheetTime, outward]
      rw [lt_abs]
      right
      rw [this, e₁]
      nlinarith
  exact
    { smooth := sM.comp (contDiff_const.prodMk contDiff_id)
      injective := jM 1
      rest := fun y hy => by
        have h₁ := hoff y hy
        have h₂ : M₄ 1 =ᶠ[𝓝 y] id := e₄ y fun c x => .inr (by
          obtain ⟨b₁, b₂⟩ := hbl (layerOf x) y.2.1
          have hs : |s c| = ε * (q - p) := by
            cases c <;> simp [s, outward, abs_mul, abs_of_pos hε, abs_of_pos (sub_pos.2 hpq)]
          have hρε : 2 * ρ * (ε * (q - p)) < (q - p) / 80 := by nlinarith
          rw [abs_div, hs, lt_div_iff₀ hεqp, lt_abs]
          simp only [mem_Icc, not_and_or, not_le, abs_lt, lt_abs] at hy
          cases c <;> simp only [L, outward, Bool.false_eq_true, if_false, if_true] <;>
            rcases hy with hy | hy | hy <;>
            first
              | (left; linarith [hy.1, hy.2]) | (right; linarith [hy.1, hy.2])
              | (left; linarith) | (right; linarith))
        filter_upwards [h₁, h₂] with z a b
        rw [eM, a]
        exact b
      middle := fun y hy hu => by
        have h₁ := hmid y hy
        have h₂ : M₄ 1 =ᶠ[𝓝 y] id := e₄ y fun c x => .inl (hu x)
        filter_upwards [h₁, h₂] with z a b
        rw [eM, a]
        exact b
      place := fun i y hy => by
        refine ⟨by rw [h2]; exact (hbox i y hy).2.1, ?_⟩
        rw [show M 1 = fun z => M₄ 1 (M₂ 1 z) from funext (eM 1),
          show fderiv ℝ (fun z => M₄ 1 (M₂ 1 z)) y =
            (fderiv ℝ (M₄ 1) (M₂ 1 y)).comp (fderiv ℝ (M₂ 1) y) from
            fderiv_comp y (hd s₄ _) (hd s₂ y)]
        exact keepsViewer_comp (hbox i y hy).2.2.1 (k₄ 1 _).2
      rate := fun i y hy => by
        obtain ⟨D, χ, hD, hv⟩ := (hbox i y hy).2.2.2.1
        exact ⟨D, χ, hD, fun v => by rw [hd2, hv]⟩
      level := fun i c y hy hT => by rw [h2]; exact (hbox i y hy).2.2.2.2.1 c hT
      slope := fun i c y hy hT v => by
        rw [hd2]
        have hc : Continuous fun T => (fderiv ℝ (M₂ 1) (y.1, y.2.1, T) v).2.2 :=
          (((s₂.comp (contDiff_const.prodMk contDiff_id)).continuous_fderiv (by simp)).comp
            (by fun_prop)).clm_apply continuous_const |>.snd.snd
        have heq : EqOn (fun a => (fderiv ℝ (M₂ 1) (y.1, y.2.1, 1 / 2 + outward c * a) v).2.2)
            (fun _ => ε * v.2.2 + outward c * ((q - p) / 10) * deriv (φ i) y.2.1 * v.2.1)
            (Icc p q) := by
          rw [← closure_Ioo hpq.ne]
          refine EqOn.closure (fun a ha => ?_) (hc.comp (by fun_prop)) continuous_const
          exact (hbox i (y.1, y.2.1, 1 / 2 + outward c * a) hy).2.2.2.2.2.1 c
            (by cases c <;> simpa [sheetTime, outward] using ha) v
        have e₁ : 1 / 2 + outward c * sheetTime c y.2.2 = y.2.2 := by
          cases c <;> simp [sheetTime, outward]
        simpa only [e₁] using heq hT
      flat := fun i y y' hy hy' hT hv => by
        rw [h2, h2]
        exact (hbox i y hy).2.2.2.2.2.2 y' hy' hT hv
      depth := fun i y hy hown hoth => by
        have hid : M₄ 1 (M₂ 1 y) = M₂ 1 y := (e₄ _ fun c x => by
          rw [(hbox i y hy).2.1]
          by_cases hx : layerOf x = i
          · refine (hown x hx).imp id fun h => ?_
            rw [hx]
            by_cases hT : sheetTime c y.2.2 ∈ Icc p q
            · rw [(hZ i c y hy).1 hT]; exact h c
            · linarith [(hZ i c y hy).2 hT]
          · refine (hoth x hx).imp id fun ⟨c', hc'⟩ => hother i c' y hy hc' c _ (.inr hx))
            |>.self_of_nhds
        rw [eM, hid, (hbox i y hy).1]
      coupon := fun x c y hy h₁ h₂ h₃ => by
        have hT : sheetTime c y.2.2 ∈ Icc p q :=
          (abs_runBandTime_le hpq c _).1 (h₃.trans (by linarith))
        obtain ⟨a₁, a₂, -⟩ := hbox (layerOf x) y hy
        rw [eM, f₄ c x (M₂ 1 y) (by rwa [a₁]) (by rwa [a₂])
          (by rw [a₂, (hZ _ c y hy).1 hT]; exact h₃) (fun c' x' hne => by
            rw [a₂]
            by_cases hxx : x' = x
            · subst hxx
              exact .inr (hother _ c y hy hT c' _ hne)
            · refine .inl ?_
              have e₁ := abs_sub_le (rayPlace (.inl x)) y.2.1 (rayPlace (.inl x'))
              rw [abs_sub_comm (rayPlace (.inl x)) y.2.1] at e₁
              linarith [hρsep x x' (Ne.symm hxx)]), a₁, a₂] }

end FurtherProofs.Orbifold

end
