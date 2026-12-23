import Canon.Lemmas.CobordismProgram.Retract.Double
import Canon.Lemmas.CobordismProgram.Fold.Band
import Canon.Lemmas.CobordismProgram.Fold.Crossing

/-!
# Extensions beyond the hyperplane of folded half-families

For a time `τ` with values in `[0, 1]` the fold `τ y + (1 - τ) y²` is increasing for `0 ≤ y`.  The
part over the half-space of a transversal, inward framed family, pulled back along it, is again
the part over the half-space of such a family: beyond the hyperplane the fold is continued by the
band function, which becomes the square within a small width, and there the first vectors of the
frame are corrected along the last one.

## Main results

* `CobordismProgram.Retract.exists_bandFold`: the continued families.
-/

open Bundle HigherBord

namespace CobordismProgram.Retract

open Fold
open scoped ContDiff

noncomputable section

variable {n d l r m : ℕ} {k : Fin d → ℕ}

/-- The derivative in the times, as a continuous linear form. -/
def timeSlope (X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (x : Total (r + 1) d l) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ X (baseProj r d l x.toAmbient)).comp
    ((ContinuousLinearMap.inr ℝ ℝ _).comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)))

/-- The plateau of the correction: one up to `3` and zero from `4` on. -/
def plateau (z : ℝ) : ℝ := max 0 (min 1 (4 - |z|))

/-- The fold of the half-space at a time `τ`. -/
def halfFold (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (y : ℝ) : ℝ :=
  τ s.1 * y + (1 - τ s.1) * (y * y)

/-- The multiplier of the fold of the half-space. -/
def halfMultiplier (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (y : ℝ) : ℝ :=
  τ s.1 + (1 - τ s.1) * (y + y)

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)

/-- A transversal, inward framed family pulled back along a band fold of a width within which its
frame crosses is transversal and inward framed, and its part over the half-space is the fold of
that of the family. -/
theorem exists_strSimplex_bandFold (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (hin : GraphInf.IsInwardFramed σ.graphInf) {τ : (Fin (l + 1) → ℝ) → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ01 : ∀ s, τ s ∈ Set.Icc (0 : ℝ) 1)
    {η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η)
    {W : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ))} (hW : IsOpen W)
    (hbox : ∀ q ∈ boxFamily σ.I, (q.1, q.2.1) ∈ W) (hη0 : ∀ q ∈ W, 0 < η q ∧ η q ≤ 1)
    {B : ℝ} (hB : ∀ u, |deriv bandStep u| ≤ B)
    (hcr : ∀ (p : σ.M) a, max |p.1.1 0| ‖a‖ ≤ (4 + 2 * B) *
      max (η (p.1.2.1, p.1.2.2.1)) ‖fderiv ℝ η (p.1.2.1, p.1.2.2.1)‖ → IsCrossed σ p a) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      ρ.I = σ.I ∧ ρ.M = foldPoint (bandFun τ η) ⁻¹' σ.M ∧
        GraphInf.IsTransverse σ.I ρ.graphInf ∧ GraphInf.IsInwardFramed ρ.graphInf ∧
        ∀ z : FrGraph n d l, 0 ≤ z.1.1.1 0 →
          (z ∈ ρ.graphInf ↔ z ∈ foldGraph (halfFold τ) (halfMultiplier τ) σ.graphInf) := by
  set X := bandFun τ η with hXdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W) := contDiffOn_bandFun hτ hη fun q hq => (hη0 q hq).1
  let S := ↥(foldPoint X ⁻¹' σ.M)
  let q : S → (Fin d → ℝ) × (Fin (l + 1) → ℝ) := fun x => (x.1.2.1, x.1.2.2.1)
  have hqW : ∀ x, q x ∈ W := fun x => hbox _ (σ.subset_box (foldPoint X x.1) x.2)
  have hspec := fun x : S => bandFun_spec hτ hτ01 hη hB (x.1.1 0) (q x) (hη0 _ (hqW x)).1
    (hη0 _ (hqW x)).2
  let p : S → σ.M := fun x => ⟨foldPoint X x.1, x.2⟩
  let a : S → (Fin d → ℝ) →L[ℝ] ℝ := fun x => timeSlope X x.1
  let v : S → ℝ := fun x => X (x.1.1 0, q x)
  have hp0 : ∀ x, (p x).1.1 0 = v x := fun x => by
    show (foldPoint X x.1).1 0 = _
    rw [foldPoint_eq]
    show Function.update x.1.1 0 (v x) 0 = v x
    rw [Function.update_self]
  -- the derivative in `t` is small, so the frame crosses near the hyperplane
  have hnorm : ∀ x, ‖a x‖ ≤ 2 * B * ‖fderiv ℝ η (q x)‖ := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hspec x).2.2.2.2
  have hcrossed : ∀ x, |v x| ≤ 4 * η (q x) → IsCrossed σ (p x) (a x) := fun x hx => by
    refine hcr (p x) (a x) ?_
    have h0 := (hη0 _ (hqW x)).1
    have h1 := le_max_left (η (q x)) ‖fderiv ℝ η (q x)‖
    have h2 := le_max_right (η (q x)) ‖fderiv ℝ η (q x)‖
    refine max_le ?_ ((hnorm x).trans ?_)
    · rw [hp0]
      exact hx.trans (mul_le_mul (by linarith) h1 h0.le (by linarith))
    · exact mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith)
  have ha0 : ∀ x, x.1.1 0 ∉ Set.Ioo (-η (q x)) 0 → a x = 0 := fun x hx =>
    ContinuousLinearMap.ext ((hspec x).2.2.2.1 hx)
  have hv0 : ∀ x : S, 0 ≤ x.1.1 0 →
      v x = halfFold τ x.1.2.2 (x.1.1 0) ∧
        multiplier X x.1 = halfMultiplier τ x.1.2.2 (x.1.1 0) ∧ a x = 0 :=
    fun x hx => ⟨((hspec x).1 hx).1, ((hspec x).1 hx).2, ha0 x fun h => absurd h.2 (not_lt.2 hx)⟩
  have hzero : ∀ x : S, x.1.1 0 = 0 → v x = 0 := fun x hx => by
    rw [(hv0 x hx.ge).1, halfFold, hx]
    ring
  have hc0 : ∀ x : S, multiplier X x.1 = 0 → x.1.1 0 ≤ 0 ∧ |v x| ≤ 3 * η (q x) := fun x hc => by
    have h0 := (hη0 _ (hqW x)).1
    rcases lt_trichotomy (x.1.1 0) 0 with hy | hy | hy
    · refine ⟨hy.le, (hspec x).2.2.1 ⟨not_le.1 fun hle => ?_, hy⟩⟩
      have h := ((hspec x).2.1 hle).2
      rw [show multiplier X x.1 = fderiv ℝ X (x.1.1 0, q x) (1, 0, 0) from rfl, h] at hc
      linarith
    · refine ⟨hy.le, ?_⟩
      rw [hzero x hy, abs_zero]
      linarith
    · exfalso
      rw [(hv0 x hy.le).2.1, halfMultiplier] at hc
      obtain ⟨t0, t1⟩ := hτ01 x.1.2.2.1
      nlinarith [mul_nonneg (sub_nonneg.2 t1) hy.le, mul_nonneg t0 hy.le]
  -- continuity on the pulled back set
  have hbase : Continuous fun x : S => ((x.1.1 0, q x) : ℝ × _) :=
    ((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val))))
  have hy : Continuous fun x : S => x.1.1 0 := continuous_fst.comp hbase
  have hvc : Continuous v :=
    hX.continuousOn.comp_continuous hbase fun x => ⟨trivial, hqW x⟩
  have hpc : Continuous p := by
    refine Continuous.subtype_mk (Continuous.congr ?_ fun x : S => (foldPoint_eq X x.1).symm) _
    exact ((continuous_fst.comp continuous_subtype_val).update 0 hvc).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hac : Continuous a :=
    ((hX.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hW) (by simp)).comp_continuous hbase
      fun x => ⟨trivial, hqW x⟩).clm_comp continuous_const
  have hf : ∀ i, Continuous fun x => frame σ (p x) i := fun i =>
    (continuous_apply i).comp ((continuous_frame σ).comp hpc)
  have hg : ∀ i, Continuous fun x => slantCoord σ (p x) (a x) i := fun i =>
    ((vecCoord r d).continuous_of_finiteDimensional.comp (hf i)).sub
      (hac.clm_apply (continuous_snd.comp (hf i)))
  -- the corrections of the first vectors along the last one
  let K : S → Fin (n + 1) → ℝ := fun x i => plateau (v x * (η (q x))⁻¹) *
    (slantCoord σ (p x) (a x) i * (slantCoord σ (p x) (a x) (Fin.last n))⁻¹)
  have hKc : ∀ i, Continuous fun x => K x i := fun i => by
    have hz : Continuous fun x : S => v x * (η (q x))⁻¹ :=
      hvc.mul ((hη.continuous.comp (continuous_snd.comp hbase)).inv₀
        fun x => (hη0 _ (hqW x)).1.ne')
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    by_cases hgn : slantCoord σ (p x₀) (a x₀) (Fin.last n) = 0
    · have hlt : 4 < |v x₀ * (η (q x₀))⁻¹| := by
        by_contra hle
        refine (hcrossed x₀ ?_).1 hgn
        rw [abs_mul, abs_inv, abs_of_pos (hη0 _ (hqW x₀)).1, ← div_eq_mul_inv,
          not_lt, div_le_iff₀ (hη0 _ (hqW x₀)).1] at hle
        exact hle
      refine (continuousAt_const (y := (0 : ℝ))).congr
        (((hz.abs.continuousAt).eventually (lt_mem_nhds hlt)).mono fun x hx => ?_)
      show (0 : ℝ) = plateau _ * _
      rw [plateau, max_eq_left, zero_mul]
      exact (min_le_right _ _).trans (by linarith [show (4 : ℝ) < |v x * (η (q x))⁻¹| from hx])
    · exact ((continuous_const.max (continuous_const.min
        (continuous_const.sub hz.abs))).continuousAt).mul
        ((hg i).continuousAt.mul ((hg _).continuousAt.inv₀ hgn))
  have hKw : ∀ x : S, x.1.1 0 = 0 → ∀ i ≠ Fin.last n, K x i = 0 := fun x hx i hi => by
    have h := (vecCoord_frame_of_wall σ hin (p x) ((hp0 x).trans (hzero x hx))).1 i hi
    simp [K, slantCoord, h, (hv0 x hx.ge).2.2]
  let κ : S → Fin (n + 1) → ℝ := fun x i =>
    if i = Fin.last n then 0 else if x.1.1 0 ≤ 0 then K x i else 0
  have hκc : ∀ i, Continuous fun x => κ x i := fun i => by
    by_cases hi : i = Fin.last n
    · simp only [κ, hi, if_true]
      exact continuous_const
    · simp only [κ, hi, if_false]
      exact Continuous.if_le (hKc i) continuous_const hy continuous_const
        fun x hx => hKw x hx i hi
  -- the frame before the shear
  let U : S → ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
    fun x => LinearMap.id - ((a x).toLinearMap ∘ₗ LinearMap.snd ℝ _ _).smulRight (vecUnit r d)
  let f' : S → Fin (n + 1) → (Fin (r + 1) → ℝ) × (Fin d → ℝ) := fun x i =>
    frame σ (p x) i - κ x i • frame σ (p x) (Fin.last n)
  let e : S → Fin (n + 1) → (Fin (r + 1) → ℝ) × (Fin d → ℝ) := fun x i => U x (f' x i)
  have hUapp : ∀ x u, U x u = u - a x u.2 • vecUnit r d := fun x u => rfl
  have hshear : ∀ x u, shear X x.1 (U x u) = u := fun x u => by
    rw [hUapp, shear_apply]
    have hs : ∀ w, slope X x.1 w = a x w := fun _ => rfl
    simp [hs, vecUnit]
  have hcoord : ∀ x u, vecCoord r d (U x u) = vecCoord r d u - a x u.2 := fun x u => by
    rw [hUapp, map_sub, map_smul, vecCoord_vecUnit, smul_eq_mul, mul_one]
  have hge : ∀ x : S, 0 ≤ x.1.1 0 → e x = frame σ (p x) := fun x hx => funext fun i => by
    have hκ : κ x i = 0 := by
      by_cases hi : i = Fin.last n
      · simp [κ, hi]
      · by_cases hle : x.1.1 0 ≤ 0
        · simp [κ, hi, hle, hKw x (le_antisymm hle hx) i hi]
        · simp [κ, hi, hle]
    simp [e, f', hκ, hUapp, (hv0 x hx).2.2]
  have hli : ∀ x, LinearIndependent ℝ (e x) := fun x => by
    refine LinearIndependent.map' ?_ (U x)
      (LinearMap.ker_eq_bot.2 fun u u' h => by rw [← hshear x u, ← hshear x u', h])
    rw [Fintype.linearIndependent_iff]
    intro b hb
    have hsum : ∑ i, (b i - if i = Fin.last n then ∑ j, b j * κ x j else 0) •
        frame σ (p x) i = 0 := by
      rw [← hb]
      simp [f', smul_sub, sub_smul, Finset.sum_sub_distrib, smul_smul, ite_smul, Finset.sum_smul]
    have hz := Fintype.linearIndependent_iff.1 (linearIndependent_frame σ (p x)) _ hsum
    have hb' : ∀ i ≠ Fin.last n, b i = 0 := fun i hi => by simpa [hi] using hz i
    intro i
    by_cases hi : i = Fin.last n
    · subst hi
      have h := hz (Fin.last n)
      rw [if_pos rfl, Finset.sum_eq_single (Fin.last n) (fun j _ hj => by simp [hb' j hj])
        (by simp)] at h
      simpa [κ] using h
    · exact hb' i hi
  have hok : ∀ x : S, multiplier X x.1 ≠ 0 ∨
      ((∀ j ≠ Fin.last n, vecCoord r d (e x j) = 0) ∧ vecCoord r d (e x (Fin.last n)) ≠ 0) :=
    fun x => (em (multiplier X x.1 = 0)).elim (fun hc => Or.inr (by
      obtain ⟨hy0, hv3⟩ := hc0 x hc
      have h0 := (hη0 _ (hqW x)).1
      have hgn := (hcrossed x (hv3.trans (by linarith))).1
      have hρ : plateau (v x * (η (q x))⁻¹) = 1 := by
        have h3 : |v x * (η (q x))⁻¹| ≤ 3 := by
          rw [abs_mul, abs_inv, abs_of_pos h0, ← div_eq_mul_inv, div_le_iff₀ h0]
          exact hv3
        rw [plateau, min_eq_left (by linarith), max_eq_right zero_le_one]
      have key : ∀ i, vecCoord r d (e x i) = slantCoord σ (p x) (a x) i -
          κ x i * slantCoord σ (p x) (a x) (Fin.last n) := fun i => by
        simp only [e, f', hcoord, slantCoord, map_sub, map_smul, smul_eq_mul]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [key]
        simp only [κ, hj, if_false, hy0, if_true, K, hρ, one_mul]
        field_simp [hgn]
        ring
      · rw [key]
        simpa [κ] using hgn)) Or.inl
  have hbd : Bornology.IsBounded (Prod.fst '' (foldPoint X ⁻¹' σ.M)) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨R + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hR _ ⟨_, hx, rfl⟩
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have hi := (norm_le_pi_norm _ i).trans h
    rw [foldPoint_eq] at hi
    simp only [Real.norm_eq_abs] at hi ⊢
    rcases eq_or_ne i 0 with rfl | hne
    · rw [Function.update_self, abs_le] at hi
      obtain ⟨h0, h1⟩ := hη0 _ (hqW ⟨x, hx⟩)
      obtain ⟨t0, t1⟩ := hτ01 x.2.2.1
      rw [abs_le]
      rcases le_or_gt 0 (x.1 0) with hy' | hy'
      · have hval : X (x.1 0, x.2.1, x.2.2.1) = halfFold τ x.2.2 (x.1 0) := (hv0 ⟨x, hx⟩ hy').1
        rw [hval, halfFold] at hi
        refine ⟨by linarith, ?_⟩
        by_contra hgt
        nlinarith [mul_nonneg (sub_nonneg.2 t1) (mul_nonneg hy' (show 0 ≤ x.1 0 - 1 by linarith))]
      · rcases le_or_gt (x.1 0) (-η (q ⟨x, hx⟩)) with hle | hgt
        · have hval : X (x.1 0, x.2.1, x.2.2.1) = x.1 0 * x.1 0 := ((hspec ⟨x, hx⟩).2.1 hle).1
          rw [hval] at hi
          exact ⟨by nlinarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
    · rw [Function.update_of_ne hne] at hi
      linarith
  obtain ⟨ρ, hI, hM, hG⟩ := exists_strSimplex_preimage σ hW hX hbox hbd e
    (continuous_pi fun i => by
      have h1 : Continuous fun x => f' x i := (hf i).sub ((hκc i).smul (hf _))
      simp only [e, hUapp]
      exact h1.sub ((hac.clm_apply (continuous_snd.comp h1)).smul continuous_const))
    (fun x i => by
      rw [hshear]
      exact Submodule.sub_mem _ (frame_mem σ (p x) i)
        (Submodule.smul_mem _ _ (frame_mem σ (p x) _)))
    hli hok
    (fun i j x hx h1 h2 => (em (multiplier X x = 0)).elim (fun hc => Or.inr
      ((hcrossed ⟨x, hx⟩ ((hc0 ⟨x, hx⟩ hc).2.trans (by linarith [(hη0 _ (hqW ⟨x, hx⟩)).1]))
        ).exists_vertical σ (p := p ⟨x, hx⟩) h1 h2)) Or.inl)
  have hhalf : ∀ z : FrGraph n d l, 0 ≤ z.1.1.1 0 →
      (z ∈ ρ.graphInf ↔ z ∈ foldGraph (halfFold τ) (halfMultiplier τ) σ.graphInf) := by
    intro z hz0
    rw [hG, mem_foldGraph_graphInf_iff]
    have hy0 : ∀ x : Total (r + 1) d l, z.1.1 = x.toInf → 0 ≤ x.1 0 := fun x h => by
      rw [h] at hz0
      simpa [Total.toInf, extendZero] using hz0
    constructor
    · rintro ⟨x, h1, h2⟩
      obtain ⟨hv1, hv2, -⟩ := hv0 x (hy0 _ h1)
      have hpx : (Function.update x.1.1 0 (halfFold τ x.1.2.2 (x.1.1 0)), x.1.2) = (p x).1 := by
        rw [← hv1]
        exact (foldPoint_eq X x.1).symm
      refine ⟨x.1, hpx ▸ (p x).2, h1, ?_⟩
      rw [hge x (hy0 _ h1), hv2] at h2
      exact h2.trans (by rw [show (⟨_, hpx ▸ (p x).2⟩ : σ.M) = p x from Subtype.ext hpx]; rfl)
    · rintro ⟨x, hx, h1, h2⟩
      have hxM : x ∈ foldPoint X ⁻¹' σ.M := by
        show foldPoint X x ∈ σ.M
        have hq' : (x.2.1, x.2.2.1) ∈ W :=
          hbox _ (σ.subset_box (Function.update x.1 0 (halfFold τ x.2.2 (x.1 0)), x.2) hx)
        rw [foldPoint_eq, hXdef, ((bandFun_spec hτ hτ01 hη hB (x.1 0) (x.2.1, x.2.2.1) (hη0 _ hq').1
          (hη0 _ hq').2).1 (hy0 x h1)).1]
        exact hx
      obtain ⟨hv1, hv2, -⟩ := hv0 ⟨x, hxM⟩ (hy0 x h1)
      refine ⟨⟨x, hxM⟩, h1, ?_⟩
      rw [hge ⟨x, hxM⟩ (hy0 x h1), hv2]
      have hpx : (Function.update x.1 0 (halfFold τ x.2.2 (x.1 0)), x.2) = (p ⟨x, hxM⟩).1 := by
        rw [← hv1]
        exact (foldPoint_eq X x).symm
      rw [h2, show (⟨_, hx⟩ : σ.M) = p ⟨x, hxM⟩ from Subtype.ext hpx]
      rfl
  -- a vertical vector of the pulled back family is a vector of its graph
  have hwit : ∀ z ∈ ρ.graphInf, z.1.1.1 0 = 0 → ∃ x : S, z.1.1 = x.1.toInf ∧ x.1.1 0 = 0 ∧
      (p x).1 = x.1 ∧ ∀ w : (Fin (r + 1) → ℝ) × (Fin d → ℝ),
        foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1) w ∈ verticalSpace σ.M (p x).1 →
          ∃ z' ∈ ρ.graphInf, z'.1.1 = z.1.1 ∧ z'.1.2 = extendZeroProd (r + 1) d w := by
    intro z hz h0
    rw [hG] at hz
    obtain ⟨x, h1, -⟩ := hz
    have hx0 : x.1.1 0 = 0 := by
      rw [h1] at h0
      simpa [Total.toInf, extendZero] using h0
    have hpx : (p x).1 = x.1 := by
      rw [show (p x).1 = foldPoint X x.1 from rfl, foldPoint_eq]
      refine Prod.ext ?_ rfl
      show Function.update x.1.1 0 (v x) = x.1.1
      rw [hzero x hx0, ← hx0, Function.update_eq_self]
    refine ⟨x, h1, hx0, hpx, fun w hw => ?_⟩
    have hxρ : x.1 ∈ ρ.M := by
      rw [hM]
      exact x.2
    have hwρ : w ∈ verticalSpace ρ.M x.1 := by
      rw [hM]
      refine (mem_verticalSpace_foldPoint_preimage σ.toPBordSimplex hW hX hbox x.2
        ((hok x).imp_right fun h => ⟨_, frame_mem σ (p x) (Fin.last n), ?_⟩) w).2 ?_
      · have hs : ∀ w', slope X x.1 w' = a x w' := fun _ => rfl
        rw [hs, (hv0 x hx0.ge).2.2]
        have := (vecCoord_frame_of_wall σ hin (p x) ((hp0 x).trans (hzero x hx0))).2
        simpa [vecCoord] using this.ne'
      · have hs : slope X x.1 = 0 :=
          LinearMap.ext fun w' => congrArg (fun L => L w') (hv0 x hx0.ge).2.2
        rw [show vertMap X x.1 w = shear X x.1
          (foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1) w) from rfl, shear_apply, hs]
        simpa using hw
    exact ⟨_, ⟨⟨(x.1, w), hxρ, hwρ⟩, rfl⟩, h1.symm, rfl⟩
  have hsolve : ∀ (x : S), x.1.1 0 = 0 → ∀ u ∈ verticalSpace σ.M (p x).1, u.1 0 ≠ 0 →
      ∃ w : (Fin (r + 1) → ℝ) × (Fin d → ℝ), w.1 0 ≠ 0 ∧ (∀ j, u.2 j = 0 → w.2 j = 0) ∧
        foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1) w ∈
          verticalSpace σ.M (p x).1 := by
    intro x _ u hu hne
    by_cases hc : multiplier X x.1 = 0
    · refine ⟨vecUnit r d, by simp [vecUnit], fun _ _ => by simp [vecUnit], ?_⟩
      simp [foldVec, hc, vecCoord_vecUnit]
    · refine ⟨foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1)⁻¹ u, ?_, fun j hj => ?_, ?_⟩
      · have h : (foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1)⁻¹ u).1 0 =
            (multiplier X x.1)⁻¹ * u.1 0 := by
          simp [foldVec, vecCoord, vecUnit]
          ring
        rw [h]
        exact mul_ne_zero (inv_ne_zero hc) hne
      · simpa [foldVec, vecUnit] using hj
      · have h : foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1)
            (foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1)⁻¹ u) = u := by
          simp only [foldVec, map_add, map_smul, vecCoord_vecUnit, smul_eq_mul, mul_one]
          match_scalars
          · ring
          · field_simp
            ring
        rwa [h]
  refine ⟨ρ, hI, hM, ⟨fun z hz h0 => ?_, fun i j z hz h0 h1 h2 => ?_⟩, fun z hz h0 => ?_, hhalf⟩
  · obtain ⟨x, hzx, hx0, hpx, hw⟩ := hwit z hz h0
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ verticalSpace σ.M (p x).1, u.1 0 ≠ 0 := by
      refine ⟨_, frame_mem σ (p x) (Fin.last n), ?_⟩
      have := (vecCoord_frame_of_wall σ hin (p x) ((hp0 x).trans (hzero x hx0))).2
      simpa [vecCoord] using this.ne'
    obtain ⟨w, hw0, -, hwv⟩ := hsolve x hx0 u hu hne
    obtain ⟨z', hz', hp', hv'⟩ := hw w hwv
    exact ⟨z', hz', hp', by simpa [hv', extendZeroProd, extendZero] using hw0⟩
  · obtain ⟨x, hzx, hx0, hpx, hw⟩ := hwit z hz h0
    rw [hzx] at h1 h2
    obtain ⟨_, ⟨q', rfl⟩, hqx, hne, hzero'⟩ := htr.2 i j
      ((x.1.toInf, 0), TotalSpace.mk' _ PUnit.unit 0)
      ((mem_graphInf_iff σ _).2 ⟨⟨x.1, hpx ▸ (p x).2⟩, rfl, by simp⟩)
      (by simpa [Total.toInf, extendZero] using hx0) h1 h2
    have hq : q'.1.1 = x.1 := Prod.ext (extendZero_injective _ (congrArg Prod.fst hqx))
      (congrArg (fun y : TotalInf d l => y.2) hqx :)
    obtain ⟨w, hw0, hwj, hwv⟩ := hsolve x hx0 q'.1.2 (hpx.trans hq.symm ▸ q'.2.2)
      (by simpa [extendZero] using hne)
    obtain ⟨z', hz', hp', hv'⟩ := hw w hwv
    refine ⟨z', hz', hp', by simpa [hv', extendZeroProd, extendZero] using hw0, fun i' hi' => ?_⟩
    rw [hv']
    exact hwj i' (hzero' i' hi')
  · rw [hG] at hz
    obtain ⟨x, h1, h2⟩ := hz
    have hx0 : x.1.1 0 = 0 := by
      rw [h1] at h0
      simpa [Total.toInf, extendZero] using h0
    obtain ⟨-, hc, -⟩ := hv0 x hx0.ge
    have hc1 : 0 ≤ multiplier X x.1 := by
      rw [hc, halfMultiplier, hx0]
      simpa using (hτ01 x.1.2.2.1).1
    obtain ⟨hfi, hfn⟩ := vecCoord_frame_of_wall σ hin (p x) ((hp0 x).trans (hzero x hx0))
    have hS : 0 < sqSum (vecCoord r d) (frame σ (p x)) + multiplier X x.1 :=
      add_pos_of_pos_of_nonneg (sqSum_pos _ hfn.ne') hc1
    have hl : ∀ i, vecCoord r d (liftVec (vecCoord r d) (vecUnit r d) (multiplier X x.1)
        (frame σ (p x)) i) = (1 + sqSum (vecCoord r d) (frame σ (p x))) /
          (sqSum (vecCoord r d) (frame σ (p x)) + multiplier X x.1) *
            vecCoord r d (frame σ (p x) i) := fun i => by
      rw [liftVec, if_pos hc1, apply_pushVec (vecCoord_vecUnit r d) hS.ne']
    have hE : ∀ u, (extendZeroProd (r + 1) d u).1 0 = vecCoord r d u := fun u => by
      simp [extendZeroProd, extendZero, vecCoord]
    rw [h2, hE, hge x hx0.ge, map_sum, Fin.sum_univ_castSucc]
    simp only [map_smul, hl, hfi _ (Fin.castSucc_lt_last _).ne, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add, sign_mul]
    rw [sign_pos hfn, sign_pos (div_pos
      (by linarith [sqSum_nonneg (vecCoord r d) (frame σ (p x))]) hS), mul_one, mul_one]
    rfl

omit σ in
/-- Finitely many disjoint transversal, inward framed families over the same boxes are continued
along band folds of a common width. -/
theorem exists_bandFold {I : ∀ i : Fin d, IntSimplex (k i) l}
    (σ : Fin m → StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)
    (hI : ∀ β, (σ β).I = I) (htr : ∀ β, GraphInf.IsTransverse I (σ β).graphInf)
    (hin : ∀ β, GraphInf.IsInwardFramed (σ β).graphInf)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ01 : ∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ρ : Fin m → StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      Pairwise (Function.onFun Disjoint fun β => (ρ β).M) ∧ ∀ β, (ρ β).I = I ∧
        GraphInf.IsTransverse I (ρ β).graphInf ∧ GraphInf.IsInwardFramed (ρ β).graphInf ∧
        ∀ z : FrGraph n d l, 0 ≤ z.1.1.1 0 →
          (z ∈ (ρ β).graphInf ↔
            z ∈ foldGraph (halfFold τ) (halfMultiplier τ) (σ β).graphInf) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_deriv_bandStep_le
  obtain ⟨W₀, hW₀, hW₀I⟩ := exists_isOpen_ambient_box 0 I
  let W := (fun q => ((0 : Fin 0 → ℝ), q) : _ → Ambient 0 d l) ⁻¹' W₀
  have hW : IsOpen W := hW₀.preimage (continuous_const.prodMk continuous_id)
  have hbox : ∀ q : (Fin d → ℝ) × ExtSimplex l, (q.1, q.2.1) ∈ W ↔ q ∈ boxFamily I :=
    fun q => hW₀I (0, q)
  obtain ⟨η, hη, hη0, hcr⟩ := exists_crossing_width σ hI (fun β => by rw [hI]; exact htr β) hin
    (show (0 : ℝ) ≤ 4 + 2 * B by linarith) hW hbox
  choose ρ hρI hρM hρtr hρin hρhalf using fun β =>
    exists_strSimplex_bandFold (σ β) (by rw [hI]; exact htr β) (hin β) hτ hτ01 hη hW
      (fun q hq => (hbox q).2 (hI β ▸ hq)) hη0 hB (hcr β)
  refine ⟨ρ, fun β β' hne => ?_,
    fun β => ⟨(hρI β).trans (hI β), hI β ▸ hρtr β, hρin β, hρhalf β⟩⟩
  show Disjoint (ρ β).M (ρ β').M
  rw [hρM, hρM]
  exact (hdisj hne).preimage _

end

end CobordismProgram.Retract
