/-
Crossings of two closed curves of the punctured torus in the universal cover.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Holonomy
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Lifted pairs of curves

Once sheets along two closed curves are fixed, a pair of parameters has a label in the free
group: the sheet of the first curve times the inverse of that of the second.  Two crossings are
the ends of a bigon only if they have the same label, so a bigon sees one translate of the lifted
second curve only.  Bigons and crossings are invariant under shifts of both parameters by whole
periods, which act on the labels through the periods of the two sheets.

## Main definitions

* `BorderedFloer.CurveFloer.LiftedPair`: two closed curves with sheets and their periods.
* `BorderedFloer.CurveFloer.LiftedPair.label`: the label of a pair of parameters.
* `BorderedFloer.CurveFloer.crossings`: all pairs of parameters with equal images in the torus.
* `BorderedFloer.CurveFloer.LiftedPair.liftCrossings`: the crossings with a given label.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.label_eq_of_isBigon`: bigons keep the label.
* `BorderedFloer.CurveFloer.isBigon_add_int`: bigons are invariant under shifts by periods.
* `BorderedFloer.CurveFloer.existsUnique_reduce`: every crossing is one shift of one in a period.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open PuncturedTorus

variable {γ γ' : ℝ → ℝ × ℝ}

/-- All pairs of parameters at which two curves meet in the torus. -/
def crossings (γ γ' : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ p, γ x.1 = γ' x.2 + latticePoint p}

/-- Two closed curves, a sheet along each and the elements by which the sheets change over a
period. -/
structure LiftedPair (γ γ' : ℝ → ℝ × ℝ) where
  /-- The first curve is closed. -/
  closed₁ : IsClosedCurve γ
  /-- The second curve is closed. -/
  closed₂ : IsClosedCurve γ'
  /-- A sheet along the first curve. -/
  sheet₁ : ℝ → FreeGroup (Fin 2)
  /-- A sheet along the second curve. -/
  sheet₂ : ℝ → FreeGroup (Fin 2)
  /-- The first sheet is one. -/
  isSheet₁ : IsSheet γ sheet₁
  /-- The second sheet is one. -/
  isSheet₂ : IsSheet γ' sheet₂

/-- Two closed curves have sheets. -/
theorem nonempty_liftedPair (h : IsClosedCurve γ) (h' : IsClosedCurve γ') :
    Nonempty (LiftedPair γ γ') :=
  let ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve h
  let ⟨w', hw'⟩ := exists_isSheet_of_isClosedCurve h'
  ⟨⟨h, h', w, w', hw, hw'⟩⟩

/-- A constant function is a sheet along a constant map. -/
theorem isSheet_const {A : Type*} [TopologicalSpace A] (x : ℝ × ℝ) (g : FreeGroup (Fin 2)) :
    IsSheet (fun _ : A => x) fun _ => g :=
  fun _ _ _ => Eventually.of_forall fun _ => rfl

/-- A sheet along a curve is one along each of its translates by the lattice. -/
theorem isSheet_add_latticePoint {A : Type*} [TopologicalSpace A] {f : A → ℝ × ℝ}
    {v : A → FreeGroup (Fin 2)} (h : IsSheet f v) (p : ℤ × ℤ) :
    IsSheet (fun a => f a + latticePoint p) v := by
  intro a i hi
  have hi' : f a ∈ (i.translate (-p)).domain := by
    have := Chart.mem_domain_translate (q := -p).2 hi
    simpa [add_assoc, ← PuncturedTorus.latticePoint_add] using this
  filter_upwards [h a _ hi'] with b hb
  have e : ∀ c, transition (chartAt (f c + latticePoint p)) i =
      transition (chartAt (f c)) (i.translate (-p)) := fun c => by
    rw [← transition_translate (chartAt (f c)) (i.translate (-p)) p, Chart.translate_translate,
      chartAt_add]
    congr 1
    cases i <;> simp [Chart.translate]
  rw [e, e]
  exact hb

namespace LiftedPair

variable (L : LiftedPair γ γ')

/-- The element by which the first sheet changes over a period. -/
def period₁ : FreeGroup (Fin 2) :=
  L.sheet₁ 1 * (L.sheet₁ 0)⁻¹

/-- The element by which the second sheet changes over a period. -/
def period₂ : FreeGroup (Fin 2) :=
  L.sheet₂ 1 * (L.sheet₂ 0)⁻¹

/-- The label of a pair of parameters: the translation carrying the lifted second curve at the
second parameter to the sheet of the first. -/
def label (x : ℝ × ℝ) : FreeGroup (Fin 2) :=
  L.sheet₁ x.1 * (L.sheet₂ x.2)⁻¹

/-- The crossings with a given label: those of the lift of the first curve with one translate of
the lift of the second. -/
def liftCrossings (g : FreeGroup (Fin 2)) : Set (ℝ × ℝ) :=
  {x ∈ crossings γ γ' | L.label x = g}

/-- The first sheet over whole periods. -/
theorem sheet₁_add_int (t : ℝ) (m : ℤ) :
    L.sheet₁ (t + m) = L.period₁ ^ m * L.sheet₁ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [← add_assoc, L.isSheet₁.apply_add_one L.closed₁, zpow_add_one,
      (Commute.zpow_self _ _).eq]
    push_cast at ih
    rw [ih]
    simp only [period₁, mul_assoc]
  | pred m ih =>
    have h := L.isSheet₁.apply_add_one L.closed₁ (t + ((-(m : ℤ) - 1 : ℤ) : ℝ))
    push_cast at h ih ⊢
    rw [show t + (-(m : ℝ) - 1) + 1 = t + -(m : ℝ) by ring, ih] at h
    have e : L.period₁ ^ (-(m : ℤ) - 1) = L.period₁⁻¹ * L.period₁ ^ (-(m : ℤ)) := by
      rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
    rw [e, mul_assoc, h, period₁]
    group

/-- The second sheet over whole periods. -/
theorem sheet₂_add_int (t : ℝ) (m : ℤ) :
    L.sheet₂ (t + m) = L.period₂ ^ m * L.sheet₂ t :=
  LiftedPair.sheet₁_add_int ⟨L.closed₂, L.closed₁, _, _, L.isSheet₂, L.isSheet₁⟩ t m

/-- The label after a shift by whole periods. -/
theorem label_add (x : ℝ × ℝ) (n : ℤ × ℤ) :
    L.label (x + latticePoint n) = L.period₁ ^ n.1 * L.label x * L.period₂ ^ (-n.2) := by
  simp only [label, latticePoint, Prod.fst_add, Prod.snd_add, sheet₁_add_int, sheet₂_add_int,
    mul_inv_rev, zpow_neg, mul_assoc]

/-- The first period is trivial only for null-homotopic curves. -/
theorem period₁_eq_one_iff : L.period₁ = 1 ↔ holonomy γ = ConjClasses.mk 1 := by
  rw [holonomy_eq L.isSheet₁ L.closed₁, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  rfl

end LiftedPair

/-! ### Shifts by periods -/

/-- A crossing shifted by whole periods is a crossing. -/
theorem mem_crossings_add (h : IsClosedCurve γ) (h' : IsClosedCurve γ') {x : ℝ × ℝ}
    (hx : x ∈ crossings γ γ') (n : ℤ × ℤ) : x + latticePoint n ∈ crossings γ γ' := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨P, hP⟩ := h.2.1
  obtain ⟨Q, hQ⟩ := h'.2.1
  refine ⟨p + n.1 • P - n.2 • Q, ?_⟩
  simp only [latticePoint, Prod.fst_add, Prod.snd_add]
  rw [apply_add_intCast hP, apply_add_intCast hQ, hp]
  simp only [latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  push_cast
  constructor <;> ring

/-- Every crossing is one shift by whole periods of one with both parameters in one period. -/
theorem existsUnique_reduce (h : IsClosedCurve γ) (h' : IsClosedCurve γ') {x : ℝ × ℝ}
    (hx : x ∈ crossings γ γ') :
    ∃! n : ℤ × ℤ, x - latticePoint n ∈ intersectionParameters γ γ' := by
  refine ⟨(⌊x.1⌋, ⌊x.2⌋), ⟨?_, ?_, ?_⟩, fun n hn => ?_⟩
  · exact ⟨Int.fract_nonneg x.1, Int.fract_lt_one x.1⟩
  · exact ⟨Int.fract_nonneg x.2, Int.fract_lt_one x.2⟩
  · have := mem_crossings_add h h' hx (-(⌊x.1⌋, ⌊x.2⌋))
    rwa [PuncturedTorus.latticePoint_neg, ← sub_eq_add_neg] at this
  · obtain ⟨h1, h2, -⟩ := hn
    simp only [latticePoint, Prod.fst_sub, Prod.snd_sub, mem_Ico] at h1 h2
    refine Prod.ext ?_ ?_ <;> symm <;> rw [Int.floor_eq_iff] <;> constructor <;> linarith

/-- The parameters in one period are crossings. -/
theorem intersectionParameters_subset : intersectionParameters γ γ' ⊆ crossings γ γ' :=
  fun _ hx => hx.2.2

/-- Bigons are invariant under shifts of both parameters by whole periods. -/
theorem isBigon_add_int (h : IsClosedCurve γ) (h' : IsClosedCurve γ') {s s' t t' : ℝ} (m n : ℤ)
    (hb : IsBigon γ γ' s s' t t') : IsBigon γ γ' (s + m) (s' + m) (t + n) (t' + n) := by
  obtain ⟨f, φ, ψ, p, hf, hφ, hψ, hφ₀, hφ₁, hψ₀, hψ₁, himm, hside⟩ := hb
  obtain ⟨P, hP⟩ := h.2.1
  obtain ⟨Q, hQ⟩ := h'.2.1
  refine ⟨fun z => f z + (m : ℝ) • latticePoint P, fun u => φ u + m, fun u => ψ u + n,
    p + m • P - n • Q, hf.add contDiff_const, hφ.add contDiff_const,
    hψ.add contDiff_const,
    by simp [hφ₀], by simp [hφ₁], by simp [hψ₀], by simp [hψ₁], fun z hz => ⟨?_, fun q hq => ?_⟩,
    fun u hu => ⟨?_, ?_⟩⟩
  · rw [fderiv_add_const]
    exact (himm z hz).1
  · refine (himm z hz).2 (q - m • P) ?_
    simp only [latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hq ⊢
    push_cast
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · show f _ + _ = γ (φ u + m)
    rw [apply_add_intCast hP, (hside u hu).1]
  · show f _ + _ = γ' (ψ u + n) + _
    rw [apply_add_intCast hQ, (hside u hu).2]
    simp only [latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    push_cast
    constructor <;> ring

/-- Shifting by whole periods gives an equivalence of bigons. -/
theorem isBigon_add_int_iff (h : IsClosedCurve γ) (h' : IsClosedCurve γ') {s s' t t' : ℝ}
    (m n : ℤ) :
    IsBigon γ γ' (s + m) (s' + m) (t + n) (t' + n) ↔ IsBigon γ γ' s s' t t' :=
  ⟨fun hb => by simpa using isBigon_add_int h h' (-m) (-n) hb, isBigon_add_int h h' m n⟩

/-! ### Bigons keep the label -/

/-- Both ends of a bigon are crossings. -/
theorem mem_crossings_of_isBigon {s s' t t' : ℝ} (hb : IsBigon γ γ' s s' t t') :
    (s, t) ∈ crossings γ γ' ∧ (s', t') ∈ crossings γ γ' := by
  obtain ⟨f, φ, ψ, p, -, -, -, hφ₀, hφ₁, hψ₀, hψ₁, -, hside⟩ := hb
  have h₀ := hside (-1) (by simp)
  have h₁ := hside 1 (by simp)
  rw [show lensHeight (-1) = 0 by simp [lensHeight], neg_zero, hφ₀, hψ₀] at h₀
  rw [show lensHeight 1 = 0 by simp [lensHeight], neg_zero, hφ₁, hψ₁] at h₁
  exact ⟨⟨p, h₀.1.symm.trans h₀.2⟩, ⟨p, h₁.1.symm.trans h₁.2⟩⟩

/-- The value of the clamp to the interval from `-1` to `1`. -/
private def clamp (u : ℝ) : ℝ :=
  Set.projIcc (-1 : ℝ) 1 (by norm_num) u

/-- The two ends of a bigon have one label. -/
theorem LiftedPair.label_eq_of_isBigon (L : LiftedPair γ γ') {s s' t t' : ℝ}
    (hb : IsBigon γ γ' s s' t t') : L.label (s, t) = L.label (s', t') := by
  obtain ⟨f, φ, ψ, p, hf, hφ, hψ, hφ₀, hφ₁, hψ₀, hψ₁, himm, hside⟩ := hb
  have hcl : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hmem : ∀ u, clamp u ∈ Icc (-1 : ℝ) 1 := fun u => (Set.projIcc _ _ _ u).2
  have hfix : ∀ u ∈ Icc (-1 : ℝ) 1, clamp u = u := fun u hu => by
    rw [clamp, Set.projIcc_of_mem _ hu]
  let G : ℝ × ℝ → ℝ × ℝ := fun z => f (clamp z.1, clamp z.2 * lensHeight (clamp z.1))
  have hG : Continuous G := by
    refine hf.continuous.comp ?_
    unfold lensHeight
    fun_prop
  have hlens : ∀ z : ℝ × ℝ, (clamp z.1, clamp z.2 * lensHeight (clamp z.1)) ∈ lens := fun z => by
    have h1 : 0 ≤ lensHeight (clamp z.1) := by
      have := hmem z.1
      rw [lensHeight]
      nlinarith [this.1, this.2]
    show |clamp z.2 * lensHeight (clamp z.1)| ≤ lensHeight (clamp z.1)
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_left h1 (abs_le.2 ⟨(hmem z.2).1, (hmem z.2).2⟩)
  have hoff : ∀ z q, G z ≠ latticePoint q := fun z => (himm _ (hlens z)).2
  obtain ⟨v, hv⟩ := exists_isSheet hG hoff
  have hlow : IsSheet (fun u : ℝ => γ (φ (clamp u))) fun u => v (u, -1) := by
    have e : (fun u : ℝ => γ (φ (clamp u))) = fun u => G (u, -1) := funext fun u => by
      show _ = f _
      rw [hfix (-1) (by simp), neg_one_mul, (hside _ (hmem u)).1]
    rw [e]
    exact hv.comp (continuous_id.prodMk continuous_const)
  have hupp : IsSheet (fun u : ℝ => γ' (ψ (clamp u)) + latticePoint p) fun u => v (u, 1) := by
    have e : (fun u : ℝ => γ' (ψ (clamp u)) + latticePoint p) = fun u => G (u, 1) :=
      funext fun u => by
        show _ = f _
        rw [hfix 1 (by simp), one_mul, (hside _ (hmem u)).2]
    rw [e]
    exact hv.comp (continuous_id.prodMk continuous_const)
  have hw : IsSheet (fun u : ℝ => γ (φ (clamp u))) fun u => L.sheet₁ (φ (clamp u)) :=
    L.isSheet₁.comp (hφ.continuous.comp hcl)
  have hw' : IsSheet (fun u : ℝ => γ' (ψ (clamp u)) + latticePoint p)
      fun u => L.sheet₂ (ψ (clamp u)) :=
    isSheet_add_latticePoint (L.isSheet₂.comp (hψ.continuous.comp hcl)) p
  have e₁ := hw.mul_inv_eq hlow (q := 0) (fun u => by simp) (fun u => L.closed₁.2.2 _) (-1) 1
  have e₂ := hw'.mul_inv_eq hupp (q := 0) (fun u => by simp)
    (fun u q hq => L.closed₂.2.2 (ψ (clamp u)) (q - p) (by
      rw [sub_eq_add_neg, PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_neg, ← hq]
      abel)) (-1) 1
  have hcorner : ∀ a : ℝ, a ∈ Icc (-1 : ℝ) 1 → lensHeight a = 0 → v (a, -1) = v (a, 1) := by
    intro a ha ha0
    have hc : (fun σ : ℝ => G (a, σ)) = fun _ => f (a, 0) := funext fun σ => by
      show f _ = _
      rw [hfix a ha, ha0, mul_zero]
    have hs : IsSheet (fun _ : ℝ => f (a, 0)) fun σ => v (a, σ) := by
      rw [← hc]
      exact hv.comp (continuous_const.prodMk continuous_id)
    have := (isSheet_const (f (a, 0)) (1 : FreeGroup (Fin 2))).mul_inv_eq hs (q := 0)
      (fun σ => by simp) (fun σ q => by
        have := hoff (a, 0) q
        rwa [congrFun hc 0] at this) (-1) 1
    simpa using this
  have c₀ := hcorner (-1) (by simp) (by simp [lensHeight])
  have c₁ := hcorner 1 (by simp) (by simp [lensHeight])
  rw [hfix (-1) (by simp), hfix 1 (by simp), hφ₀, hφ₁] at e₁
  rw [hfix (-1) (by simp), hfix 1 (by simp), hψ₀, hψ₁] at e₂
  simp only [LiftedPair.label]
  calc L.sheet₁ s * (L.sheet₂ t)⁻¹
      = (v (-1, -1) * (L.sheet₁ s)⁻¹)⁻¹ * (v (-1, 1) * (L.sheet₂ t)⁻¹) := by rw [c₀]; group
    _ = (v (1, -1) * (L.sheet₁ s')⁻¹)⁻¹ * (v (1, 1) * (L.sheet₂ t')⁻¹) := by rw [e₁, e₂]
    _ = L.sheet₁ s' * (L.sheet₂ t')⁻¹ := by rw [c₁]; group

end BorderedFloer.CurveFloer
