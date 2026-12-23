import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Height
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Reparam
import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Squashing confined members below a height

For a strength `t` the function `y ↦ y - log (1 - t² e^y)` on `t² e^y < 1` increases onto the
line, lies above the identity and is the identity for `t = 0`.  Pulling back along it pushes
confined members below `-log t²`; so the families below any height form a space weakly equivalent
to that of all confined families.

## Main definitions

* `CobordismProgram.Delooping.squashMember`: the squashed member.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_below_confined`
* `CobordismProgram.Delooping.isWeakEquivalence_below_below`
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology unitInterval ContDiff

noncomputable section

namespace CobordismProgram.Delooping

/-- The region where squashing of strength `t` is defined. -/
def squashDomain : Set (ℝ × ℝ) := {q | q.2 ^ 2 * Real.exp q.1 < 1}

/-- Squashing. -/
def squash (q : ℝ × ℝ) : ℝ := q.1 - Real.log (1 - q.2 ^ 2 * Real.exp q.1)

/-- Squashing does not lower. -/
theorem le_squash {q : ℝ × ℝ} (hq : q ∈ squashDomain) : q.1 ≤ squash q := by
  have h : Real.log (1 - q.2 ^ 2 * Real.exp q.1) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.2 (le_of_lt hq)) (sub_le_self _ (by positivity))
  unfold squash
  linarith

/-- Squashing is a change of height. -/
theorem isHeightChange_squash : IsHeightChange squashDomain squash where
  isOpen := isOpen_lt ((continuous_snd.pow 2).mul (Real.continuous_exp.comp continuous_fst))
    continuous_const
  contDiffOn := contDiffOn_fst.sub ((contDiff_const.sub
    ((contDiff_snd.pow 2).mul (Real.contDiff_exp.comp contDiff_fst))).contDiffOn.log
      fun q hq => (sub_pos.2 hq).ne')
  deriv_pos q hq := by
    have hpos : 0 < 1 - q.2 ^ 2 * Real.exp q.1 := sub_pos.2 hq
    have h : HasDerivAt (fun y => squash (y, q.2))
        (1 - -(q.2 ^ 2 * Real.exp q.1) / (1 - q.2 ^ 2 * Real.exp q.1)) q.1 :=
      (hasDerivAt_id q.1).sub
        ((((Real.hasDerivAt_exp q.1).const_mul (q.2 ^ 2)).const_sub 1).log hpos.ne')
    rw [h.deriv, neg_div, sub_neg_eq_add]
    positivity
  isClosed C := by
    let A : Set (ℝ × ℝ) := {q | Real.exp q.1 * (Real.exp (-C) + q.2 ^ 2) ≤ 1}
    have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
    have hAV : A ⊆ squashDomain := fun q (hq : Real.exp q.1 * _ ≤ 1) => by
      show q.2 ^ 2 * Real.exp q.1 < 1
      nlinarith [mul_pos (Real.exp_pos q.1) (Real.exp_pos (-C))]
    have hiff : ∀ q ∈ squashDomain, (squash q ≤ C ↔ q ∈ A) := fun q hq => by
      have hpos : 0 < 1 - q.2 ^ 2 * Real.exp q.1 := sub_pos.2 hq
      rw [squash, sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, Real.exp_log hpos]
      have hC : Real.exp (-C) * Real.exp C = 1 := by rw [← Real.exp_add]; simp
      change _ ↔ Real.exp q.1 * (Real.exp (-C) + q.2 ^ 2) ≤ 1
      constructor <;> intro h <;> nlinarith [Real.exp_pos C, Real.exp_pos (-C)]
    have hc : ContinuousOn squash A := by
      refine continuous_fst.continuousOn.sub (ContinuousOn.log ?_ fun q hq =>
          (sub_pos.2 (hAV hq)).ne')
      exact (by fun_prop : Continuous fun q : ℝ × ℝ => 1 - q.2 ^ 2 * Real.exp q.1).continuousOn
    convert hc.preimage_isClosed_of_isClosed hA (isClosed_Ici (a := -C)) using 1
    ext q
    refine ⟨fun h => ⟨(hiff q h.1).1 (abs_le.1 h.2).2, (abs_le.1 h.2).1⟩, fun h => ?_⟩
    exact ⟨hAV h.1, abs_le.2 ⟨h.2, (hiff q (hAV h.1)).2 h.1⟩⟩
  bounded C t₀ := by
    let K : ℝ := 2 * (|t₀| + 1) ^ 2
    refine ⟨|C| + 1 + |Real.log K|, ?_⟩
    filter_upwards [Icc_mem_nhds (sub_one_lt t₀) (lt_add_one t₀)] with t ht y hy hC
    have ht' : t ^ 2 ≤ (|t₀| + 1) ^ 2 := sq_le_sq.2 ((abs_le.2 ⟨by linarith [ht.1, neg_abs_le t₀],
      by linarith [ht.2, le_abs_self t₀]⟩).trans (le_abs_self _))
    have hK : 0 < K := by positivity
    refine abs_le.2 ⟨?_, ((le_squash hy).trans (abs_le.1 hC).2).trans
      (by linarith [le_abs_self C, abs_nonneg (Real.log K)])⟩
    rcases le_total (-Real.log K) y with h | h
    · linarith [le_abs_self (Real.log K), abs_nonneg C]
    have he : t ^ 2 * Real.exp y ≤ 1 / 2 := by
      calc t ^ 2 * Real.exp y ≤ (|t₀| + 1) ^ 2 * Real.exp (-Real.log K) := by
            gcongr
        _ = 1 / 2 := by
            rw [Real.exp_neg, Real.exp_log hK]
            simp only [K]
            field_simp
    have hlog : -Real.log (1 - t ^ 2 * Real.exp y) ≤ 1 := by
      have h1 : Real.log (1 / 2) ≤ Real.log (1 - t ^ 2 * Real.exp y) :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [one_div, Real.log_inv] at h1
      linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
    have := (abs_le.1 hC).1
    simp only [squash] at this
    linarith [le_abs_self C, abs_nonneg (Real.log K)]

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} (i : Fin N) {d : ℕ}

/-- The member squashed with strength `t`. -/
def squashMember (t : ℝ) : Member D → Member D := reparam i squashDomain squash t

/-- At the start squashing changes nothing. -/
theorem squashMember_zero (μ : Member D) : squashMember i 0 μ = μ :=
  reparam_of_eq_id (fun y => by simp [squashDomain]) fun y => by simp [squash]

variable {i}

/-- Squashing keeps confined families. -/
theorem isMember_squashMember {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    {v : P → Member D} (hv : (confinedClass D d (i : ℕ)).IsMember v) {f : P' → P}
    (hf : Continuous f) {τ : P' → ℝ} (hτ : Continuous τ) :
    (confinedClass D d (i : ℕ)).IsMember fun s => squashMember i (τ s) (v (f s)) :=
  isMember_reparam isHeightChange_squash le_rfl hv hf hτ

/-- Squashing keeps members below a height. -/
theorem lt_of_mem_squashMember {t a : ℝ} {μ : Member D} (hμ : ∀ e ∈ carrier μ, e i < a)
    {e : EuclideanSpace ℝ (Fin N)} (he : e ∈ carrier (squashMember i t μ)) : e i < a := by
  obtain ⟨hV, hc⟩ := mem_carrier_reparam.1 he
  refine (le_squash hV).trans_lt ?_
  exact changeCoord_self i squash t e ▸ hμ _ hc

/-- Squashing of strength `exp (-a/2)` brings every member below `a`. -/
theorem lt_of_mem_squashMember_exp {a : ℝ} {μ : Member D} {e : EuclideanSpace ℝ (Fin N)}
    (he : e ∈ carrier (squashMember i (Real.exp (-a / 2)) μ)) : e i < a := by
  have h : Real.exp (-a / 2) ^ 2 * Real.exp (e i) < 1 := (mem_carrier_reparam.1 he).1
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff] at h
  push_cast at h
  linarith

variable (D d i)

/-- Forgetting that families lie below a height. -/
def belowIncl (a : ℝ) : (belowClass D i d a).space ⟶ (confinedClass D d (i : ℕ)).space :=
  FamilyClass.inclHom (F := belowClass D i d a) (G := confinedClass D d (i : ℕ)) fun _ hv => hv.1

/-- The families below a height form a space weakly equivalent to that of all confined ones. -/
theorem isWeakEquivalence_below_confined (a : ℝ) :
    Canon.IsWeakEquivalence (belowIncl D i d a) := by
  let g : (confinedClass D d (i : ℕ)).space ⟶ (belowClass D i d a).space :=
    (confinedClass D d (i : ℕ)).pushHom (belowClass D i d a)
      (squashMember i (Real.exp (-a / 2))) fun v hv =>
        ⟨isMember_squashMember hv continuous_id continuous_const,
          fun x e he => lt_of_mem_squashMember_exp he⟩
  let W : Member D → I → Member D := fun μ t =>
    squashMember i ((1 - t) * Real.exp (-a / 2)) μ
  have hτ : ∀ P : Type, [TopologicalSpace P] →
      Continuous fun p : P × I => (1 - (p.2 : ℝ)) * Real.exp (-a / 2) := fun P _ => by fun_prop
  have hW₀ : ∀ μ : Member D, W μ 0 = squashMember i (Real.exp (-a / 2)) μ := fun μ => by simp [W]
  have hW₁ : ∀ μ : Member D, W μ 1 = μ := fun μ => by simp [W, squashMember_zero]
  refine .of_homotopy_inverse _ g ?_ ?_
  · exact FamilyClass.pushHomotopy (F := belowClass D i d a) (G := belowClass D i d a)
      (f := squashMember i (Real.exp (-a / 2))) (g := id)
      (fun v hv => ⟨isMember_squashMember hv.1 continuous_id continuous_const,
        fun x e he => lt_of_mem_squashMember (hv.2 x) he⟩) (fun _ hv => hv) W
      (fun {P} _ v hv => ⟨isMember_squashMember hv.1 continuous_fst (hτ P),
        fun p e he => lt_of_mem_squashMember (hv.2 p.1) he⟩)
      (fun v _ x => hW₀ _) (fun v _ x => hW₁ _)
  · exact FamilyClass.pushHomotopy (F := confinedClass D d (i : ℕ))
      (G := confinedClass D d (i : ℕ)) (f := squashMember i (Real.exp (-a / 2))) (g := id)
      (fun v hv => isMember_squashMember hv continuous_id continuous_const) (fun _ hv => hv) W
      (fun {P} _ v hv => isMember_squashMember hv continuous_fst (hτ P))
      (fun v _ x => hW₀ _) (fun v _ x => hW₁ _)

/-- The families below a height inside those below a higher one form a weakly equivalent space. -/
theorem isWeakEquivalence_below_below {a b : ℝ} (h : a ≤ b) :
    Canon.IsWeakEquivalence (FamilyClass.inclHom (F := belowClass D i d a)
      (G := belowClass D i d b) fun _ hv => ⟨hv.1, fun x e he => (hv.2 x e he).trans_le h⟩) :=
  (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_below_confined D i d b)).1
    (isWeakEquivalence_below_confined D i d a)

end CobordismProgram.Delooping
