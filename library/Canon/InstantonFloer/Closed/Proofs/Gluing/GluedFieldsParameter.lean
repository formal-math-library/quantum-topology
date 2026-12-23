/-
A trajectory and a solution which is regular with one parameter, glued.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsBefore
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterCurve
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterStep

/-!
# A trajectory followed by a solution with a parameter, glued

A field on the paths of a space moves with a parameter on an interval of times only.  A regular
trajectory of the early field and a solution at one parameter whose linearisation is uniquely
solvable in the paths and the parameter glue: for every long neck there are a parameter near the
first one and a small weighted correction of the spliced path which solve the equation, both
exponentially small and slowly moving in the length, and there the linearisation in the weighted
paths and the parameter, bordered by one functional, is uniformly invertible.  With the parameter
as one more component with the step row this is a glued end of a field without parameter.

* `FarTopology.InstantonClosed.exists_rowSolution`: the solution as a piece with one more
  component.
* `FarTopology.InstantonClosed.exists_gluedParameter_before`,
  `FarTopology.InstantonClosed.exists_gluedParameter_after`: the half-lines.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X}
  {Φ : ℝ → ℝ × X → X} {Λ : ℝ → X →L[ℝ] X →L[ℝ] X} {r₀ : ℝ}

/-- The equation moved in time. -/
theorem isWeakPath_comp_add {B : ℝ → X →L[ℝ] X} {f v : ℝ → X} (h : IsWeakPath i A B f v) (a : ℝ) :
    IsWeakPath i (fun t => A (t + a)) (fun t => B (t + a)) (fun t => f (t + a))
      fun t => v (t + a) :=
  fun φ t => ((h φ (t + a)).comp_add_const t a)

/-- A field that does not move with the parameter at a time. -/
theorem fderiv_flat {t : ℝ} (hd : Differentiable ℝ (Φ t))
    (hflat : ∀ r x, Φ t (r, x) = Φ t (r₀, x)) (r r' : ℝ) (y : X) :
    fderiv ℝ (Φ t) (r, y) (1, 0) = 0 ∧ fderiv ℝ (Φ t) (r, y) = fderiv ℝ (Φ t) (r', y) :=
  fderiv_eq_of_flat (L := 0) (G := fun _ => Φ t) (r₀ := r₀) (fun _ => hd)
    (fun _ _ => hflat) (t := 0) (abs_nonneg _) r r' y

/-- **The linearised equation with the parameter as a component.** -/
theorem isWeakPath_clampedLinear_iff (hd : ∀ t, Differentiable ℝ (Φ t)) {c σ d : ℝ → ℝ}
    {x : ℝ → WithLp 2 (X × ℝ)} {B : ℝ → WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ)}
    (hB : ∀ t, B t = -(fderiv ℝ (clampedField c σ Φ r₀ t) (x t) + rowBracket (Λ t) (x t)) -
      d t • ContinuousLinearMap.id ℝ (WithLp 2 (X × ℝ)))
    {B' : ℝ → X →L[ℝ] X}
    (hB' : ∀ t, B' t = -((fderiv ℝ (Φ t) (r₀ + c t * (x t).snd, (x t).fst)).comp
      (ContinuousLinearMap.inr ℝ ℝ X) + Λ t (x t).fst) - d t • ContinuousLinearMap.id ℝ X)
    (f v : ℝ → WithLp 2 (X × ℝ)) :
    IsWeakPath (rowTest i) (rowOperator A) B f v ↔
      IsWeakPath i A B' (fun t => (f t).fst + ((v t).snd * c t) •
          fderiv ℝ (Φ t) (r₀ + c t * (x t).snd, (x t).fst) (1, 0)) (fun t => (v t).fst) ∧
        ∀ t, HasDerivAt (fun s => (v s).snd) ((f t).snd + (σ t + d t) * (v t).snd) t := by
  rw [isWeakPath_withRow_iff, isWeakPath_zero_iff (B := B')]
  refine and_congr (iff_of_eq (congrArg₂ (IsWeakPath i A 0) (funext fun t => ?_) rfl))
    (forall_congr' fun t => ?_)
  · rw [hB, hB']
    simp [fderiv_clampedField_apply hd]
    abel
  · rw [hB]
    refine iff_of_eq (congrArg (fun a => HasDerivAt (fun s => (v s).snd) a t) ?_)
    simp [fderiv_clampedField_apply hd]
    ring

section Clamp

variable {l : ℝ} (hd : ∀ t, Differentiable ℝ (Φ t))
  (hflat : ∀ t, t ≤ 0 ∨ l ≤ t → ∀ r x, Φ t (r, x) = Φ t (r₀, x))

include hd hflat

/-- The clamped parameter is the parameter. -/
theorem stepClamp_apply (t x : ℝ) (y : X) :
    Φ t (r₀ + stepClamp l t * (x * stepKernel t), y) = Φ t (r₀ + x, y) ∧
      fderiv ℝ (Φ t) (r₀ + stepClamp l t * (x * stepKernel t), y) =
        fderiv ℝ (Φ t) (r₀ + x, y) := by
  rcases stepClamp_window l t with h | h | h
  · exact ⟨by rw [hflat t (Or.inl h), hflat t (Or.inl h) (r₀ + x)],
      (fderiv_flat (hd t) (hflat t (Or.inl h)) _ _ y).2⟩
  · exact ⟨by rw [hflat t (Or.inr h), hflat t (Or.inr h) (r₀ + x)],
      (fderiv_flat (hd t) (hflat t (Or.inr h)) _ _ y).2⟩
  · rw [mul_left_comm, h, mul_one]
    exact ⟨rfl, rfl⟩

/-- The column of the row is the derivative in the parameter. -/
theorem stepClamp_column (t r : ℝ) (y : X) :
    (stepClamp l t * stepKernel t) • fderiv ℝ (Φ t) (r, y) (1, 0) =
      fderiv ℝ (Φ t) (r, y) (1, 0) := by
  rcases stepClamp_window l t with h | h | h
  · simp [(fderiv_flat (hd t) (hflat t (Or.inl h)) r r y).1]
  · simp [(fderiv_flat (hd t) (hflat t (Or.inr h)) r r y).1]
  · rw [h, one_smul]

/-- **The solution as a piece with one more component**: uniquely solvable in the paths and the
parameter, the linearised equation is uniquely solvable with the parameter as a component. -/
theorem exists_rowSolution {p : ℝ → X}
    {B : ℝ →ᵇ (WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ))}
    (hB : ∀ t, B t = -(fderiv ℝ (clampedField (stepClamp l) (fun s => -stepRate s) Φ r₀ t)
      (rowLeft (p t)) + rowBracket (Λ t) (rowLeft (p t))))
    (hR : ∀ (B' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
      (∀ t, B' t = -((fderiv ℝ (Φ t) (r₀, p t)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ t (p t))) →
      (∀ t, col t = fderiv ℝ (Φ t) (r₀, p t) (1, 0)) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] ℝ × (ℝ →ᵇ X), ∀ f (z : ℝ × (ℝ →ᵇ X)),
        IsWeakPath i A B' (fun t => f t + z.1 • col t) z.2 ↔ z = R f) :
    ∃ R : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] (ℝ →ᵇ WithLp 2 (X × ℝ)),
      ∀ (f v : ℝ →ᵇ WithLp 2 (X × ℝ)),
        IsWeakPath (rowTest i) (rowOperator A) B f v ↔ v = R f := by
  set κ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup stepKernel
    continuous_stepKernel (exp 2) (fun t => by
      rw [norm_of_nonneg (stepKernel_pos t).le]
      exact (stepKernel_le t).trans (mul_le_of_le_one_right (exp_pos _).le
        (exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg t))))) with hκ
  have hκv : ∀ t, κ t = stepKernel t := fun t => rfl
  have hκ0 : κ 0 = 1 := stepKernel_zero
  set B' : ℝ →ᵇ (X →L[ℝ] X) :=
    ((ContinuousLinearMap.compL ℝ X _ X (WithLp.fstL 2 ℝ X ℝ)).comp
      ((ContinuousLinearMap.compL ℝ X _ _).flip rowLeft)).compLeftContinuousBounded ℝ B
    with hB'def
  set m : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ X) := -((WithLp.fstL 2 ℝ X ℝ).compLeftContinuousBounded ℝ).comp
    ((mulOp B).comp (rowRight.compLeftContinuousBounded ℝ)) with hm
  have hmv : ∀ u t, m u t =
      (u t * stepClamp l t) • fderiv ℝ (Φ t) (r₀, p t) (1, 0) := fun u t => by
    simp [hm, hB, fderiv_clampedField_apply hd, show ((0, 0) : ℝ × X) = 0 from rfl]
  have hB' : ∀ t, B' t = -((fderiv ℝ (Φ t) (r₀, p t)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
      Λ t (p t)) := fun t => by
    refine ContinuousLinearMap.ext fun u => ?_
    simp [hB'def, hB, fderiv_clampedField_apply hd]
  obtain ⟨R, hR⟩ := hR B' (m κ) hB' fun t => by
    rw [hmv, hκv, mul_comm, stepClamp_column hd hflat]
  obtain ⟨P, hP⟩ := exists_stepRow
  set F₁ : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] (ℝ →ᵇ X) :=
    (WithLp.fstL 2 ℝ X ℝ).compLeftContinuousBounded ℝ
  set F₂ : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] (ℝ →ᵇ ℝ) :=
    (WithLp.sndL 2 ℝ X ℝ).compLeftContinuousBounded ℝ
  refine ⟨(rowPath κ).comp (R.comp (F₁ + m.comp (P.comp F₂))) +
    (rowRight.compLeftContinuousBounded ℝ).comp (P.comp F₂), fun f v => ?_⟩
  rw [isWeakPath_clampedLinear_iff hd (c := stepClamp l) (σ := fun s => -stepRate s) (d := 0)
    (Λ := Λ) (r₀ := r₀) (x := fun t => rowLeft (p t)) (B' := B') (fun t => by simp [hB])
    fun t => by simp [hB']]
  set u := P (F₂ f) with hu
  have hu' := hP (F₂ f)
  have hpu : rowParts (rowRight.compLeftContinuousBounded ℝ u) = (0 : ℝ × (ℝ →ᵇ X)) :=
    Prod.ext (by simpa using hu'.1) (BoundedContinuousFunction.ext fun t => by simp)
  have hside : ∀ y : ℝ × (ℝ →ᵇ X), v = rowPath κ y + rowRight.compLeftContinuousBounded ℝ u →
      (fun t => (f t).fst + ((v t).snd * stepClamp l t) •
        fderiv ℝ (Φ t) (r₀ + stepClamp l t * (rowLeft (p t) : WithLp 2 (X × ℝ)).snd,
          (rowLeft (p t) : WithLp 2 (X × ℝ)).fst) (1, 0)) =
        fun t => (F₁ f + m u) t + y.1 • m κ t := fun y hy => funext fun t => by
    simp [hy, F₁, hmv, add_mul, add_smul, smul_smul, mul_assoc]
    abel
  have hout : ((rowPath κ).comp (R.comp (F₁ + m.comp (P.comp F₂))) +
      ((rowRight : ℝ →L[ℝ] WithLp 2 (X × ℝ)).compLeftContinuousBounded ℝ).comp (P.comp F₂)) f =
      rowPath κ (R (F₁ f + m u)) + rowRight.compLeftContinuousBounded ℝ u := rfl
  rw [hout]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : v = rowPath κ (rowParts v) + rowRight.compLeftContinuousBounded ℝ u := by
      rw [← sub_eq_iff_eq_add]
      refine BoundedContinuousFunction.ext fun t => ?_
      have h0 := eq_mul_stepKernel (v := fun s => (v s).snd - u s) (fun s => by
        refine ((h2 s).sub (hu'.2 s)).congr_deriv ?_
        simp [F₂, hu]
        ring) t
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        ContinuousLinearMap.compLeftContinuousBounded_apply, rowPath_apply, rowParts_snd,
        rowParts_fst, hκv]
      conv_lhs => rw [← rowLeft_add_rowRight (v t)]
      rw [hu'.1, sub_zero] at h0
      rw [← h0, map_sub]
      abel
    have hz : rowParts v = R (F₁ f + m u) := (hR _ _).1 (by rw [hside _ hv] at h1; exact h1)
    rw [← hz, ← hv]
  · intro hv
    set y := R (F₁ f + m u)
    have hpv : rowParts v = y := by rw [hv, map_add, hpu, add_zero, rowParts_rowPath hκ0]
    refine ⟨?_, fun t => ?_⟩
    · rw [hside y hv]
      have hy := (hR _ y).2 rfl
      rw [← hpv] at hy ⊢
      exact hy
    · have hd' := ((hasDerivAt_stepKernel t).const_mul y.1).add (hu'.2 t)
      simp [hv, hκv, F₂, ← hu] at hd' ⊢
      exact hd'.congr_deriv (by ring)

end Clamp

/-- A solution of the equation at one parameter solves it with a vanishing further component. -/
theorem isWeakPath_rowPiece (c σ Ψ : ℝ → ℝ) {p g : ℝ → X}
    (h : IsWeakPath i A 0 (fun s => g s - -Φ (Ψ s) (r₀, p s)) p) :
    IsWeakPath (rowTest i) (rowOperator A) 0
      (fun s => rowLeft (g s) - -clampedField c σ Φ r₀ (Ψ s) (rowLeft (p s)))
      fun s => rowLeft (p s) := by
  refine isWeakPath_withRow_iff.2 ⟨?_, fun t => ?_⟩
  · convert h using 1
    · funext t
      simp [clampedField]
    · simp
  · simpa [clampedField] using hasDerivAt_const t (0 : ℝ)

/-- **The trajectory as a piece with one more component**: on the early ray the row is uniquely
solvable, so the piece keeps one line of kernel and stays onto. -/
theorem exists_rowTrajectory (hd : Differentiable ℝ (Φ 0))
    (hflat : ∀ r x, Φ 0 (r, x) = Φ 0 (r₀, x)) (c : ℝ) {p d : ℝ → X}
    (h₁ : ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X),
      (∀ s, B₁ s = -((fderiv ℝ (Φ 0) (r₀, p s)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ 0 (p s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₁ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d s) ∧ IsWeak i A₁ B₁ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k) :
    ∃ B : ℝ →ᵇ (WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ)),
      (∀ s, B s = -(fderiv ℝ (clampedField (fun _ => c) (fun _ => 1) Φ r₀ 0) (rowLeft (p s)) +
        rowBracket (Λ 0) (rowLeft (p s)))) ∧
      (∀ f : ℝ →ᵇ WithLp 2 (X × ℝ), ∃ v : ℝ →ᵇ WithLp 2 (X × ℝ),
        IsWeak (rowTest i) (rowOperator (fun _ => A₁) 0) B f v) ∧
      ∃ k : ℝ →ᵇ WithLp 2 (X × ℝ), k ≠ 0 ∧ (∀ s, k s = rowLeft (d s)) ∧
        IsWeak (rowTest i) (rowOperator (fun _ => A₁) 0) B 0 k ∧
        ∀ v : ℝ →ᵇ WithLp 2 (X × ℝ), IsWeak (rowTest i) (rowOperator (fun _ => A₁) 0) B 0 v →
          ∃ c : ℝ, v = c • k := by
  obtain ⟨B₁, hB₁, honto, k₁, hk0, hk, hkw, hker⟩ := h₁
  set L : X →L[ℝ] WithLp 2 (X × ℝ) := rowLeft with hL
  set F₁ : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] (ℝ →ᵇ X) :=
    (WithLp.fstL 2 ℝ X ℝ).compLeftContinuousBounded ℝ with hF₁
  set F₂ : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] (ℝ →ᵇ ℝ) :=
    (WithLp.sndL 2 ℝ X ℝ).compLeftContinuousBounded ℝ with hF₂
  set B : ℝ →ᵇ (WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ)) :=
    ((ContinuousLinearMap.compL ℝ _ X _ L).comp
      ((ContinuousLinearMap.compL ℝ _ X X).flip
        (WithLp.fstL 2 ℝ X ℝ))).compLeftContinuousBounded ℝ B₁ +
    BoundedContinuousFunction.const ℝ (-(rowRight.comp (WithLp.sndL 2 ℝ X ℝ))) with hBdef
  have hflat0 := fderiv_flat hd hflat
  have hB : ∀ s, B s = -(fderiv ℝ (clampedField (fun _ => c) (fun _ => 1) Φ r₀ 0) (L (p s)) +
      rowBracket (Λ 0) (L (p s))) := fun s => by
    refine ContinuousLinearMap.ext fun u => ?_
    have hv : fderiv ℝ (clampedField (fun _ => c) (fun _ => 1) Φ r₀ 0) (L (p s)) u = _ :=
      fderiv_clampedField_apply (c := fun _ => c) (σ := fun _ => 1) (r₀ := r₀)
        (G := fun _ => Φ 0) (fun _ => hd) 0 (L (p s)) u
    simp [hBdef, hL, hB₁, (hflat0 r₀ r₀ (p s)).1] at hv ⊢
    rw [hv]
    simp
    abel
  obtain ⟨P, hP⟩ := exists_endRow
  have htraj : ∀ f v : ℝ →ᵇ WithLp 2 (X × ℝ),
      IsWeak (rowTest i) (rowOperator (fun _ => A₁) 0) B f v ↔
        IsWeak i A₁ B₁ (F₁ f) (F₁ v) ∧ F₂ v = P (F₂ f) := fun f v => by
    refine (isWeakPath_clampedLinear_iff (A := fun _ => A₁) (Φ := fun _ => Φ 0)
      (Λ := fun _ => Λ 0) (r₀ := r₀) (c := fun _ => c) (σ := fun _ => 1) (d := 0) (B' := B₁)
      (fun _ => hd) (x := fun t => L (p t)) (fun t => by rw [hB]; simp; rfl)
      (fun t => by simp [hB₁, hL]) f v).trans (and_congr (iff_of_eq
        (congrArg₂ (IsWeakPath i (fun _ => A₁) B₁) (funext fun t => ?_) rfl)) ?_)
    · simp [hF₁, hL, (hflat0 r₀ r₀ (p t)).1]
    · rw [← hP]
      refine forall_congr' fun t => iff_of_eq (congrArg (fun a => HasDerivAt _ a t) ?_)
      simp [hF₂]
  refine ⟨B, hB, fun f => ?_, L.compLeftContinuousBounded ℝ k₁, fun h => hk0 ?_,
    fun s => by simp [hk, hL], ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := honto (F₁ f)
    refine ⟨L.compLeftContinuousBounded ℝ v +
      rowRight.compLeftContinuousBounded ℝ (P (F₂ f)), (htraj f _).2 ⟨?_, ?_⟩⟩
    · convert hv using 1
      funext t
      simp [hF₁, hL]
    · ext t
      simp [hF₂, hL]
  · ext t
    have h' := congrArg (fun v : ℝ →ᵇ WithLp 2 (X × ℝ) => (v t).fst) h
    simpa [hL] using h'
  · refine (htraj 0 _).2 ⟨?_, ?_⟩
    · convert hkw using 1
      · simp
      · funext t
        simp [hF₁, hL]
    · rw [map_zero, map_zero]
      ext t
      simp [hF₂, hL]
  · obtain ⟨h1, h2⟩ := (htraj 0 v).1 hv
    rw [map_zero] at h1 h2
    rw [map_zero] at h2
    obtain ⟨a, ha⟩ := hker _ h1
    refine ⟨a, BoundedContinuousFunction.ext fun t => ?_⟩
    have e1 := congrArg (fun u : ℝ →ᵇ X => u t) ha
    have e2 := congrArg (fun u : ℝ →ᵇ ℝ => u t) h2
    simp [hF₁, hF₂] at e1 e2
    conv_lhs => rw [← rowLeft_add_rowRight (v t)]
    simp [hL, e1, e2, map_smul]

/-- The weight of the glued end grows at most at its rate. -/
theorem weightExponent_pair_le {δ : ℝ} (hδ : 0 ≤ δ) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    weightExponent 0 δ t + weightExponent (-δ) 0 (t + 2 * T) ≤ δ * |t| := by
  have hb : ∀ u : ℝ, u * Real.smoothTransition u ≤ max u 0 := fun u => by
    rcases le_total u 0 with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos hu]; simp
    · exact le_max_of_le_left (mul_le_of_le_one_right hu (Real.smoothTransition.le_one u))
  have e1 : weightExponent 0 δ t ≤ δ * max t 0 := by
    simpa [weightExponent] using mul_le_mul_of_nonneg_left (hb t) hδ
  have e2 : weightExponent (-δ) 0 (t + 2 * T) ≤ δ * max (-(t + 2 * T)) 0 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb _) hδ)
    simp [weightExponent]
    ring
  refine (add_le_add e1 e2).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, abs_of_nonpos ht, zero_add]
    exact max_le (by linarith) (neg_nonneg.2 ht)
  · rw [max_eq_left ht, abs_of_nonneg ht, max_eq_right (by linarith), add_zero]

/-- **Back to the parameter and the paths**: a bound and solutions bordered by a functional for
the linearisation with one more component give them for the paths and the parameter. -/
theorem exists_clampedParts {l : ℝ} (hd : ∀ t, Differentiable ℝ (Φ t))
    (hflat : ∀ t, t ≤ 0 ∨ l ≤ t → ∀ r x, Φ t (r, x) = Φ t (r₀, x))
    {B : ℝ →ᵇ (WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ))} {x : ℝ → WithLp 2 (X × ℝ)} {s : ℝ}
    (hx : ∀ t, (x t).snd = s * stepKernel t) {φ φd : ℝ → ℝ} (hφd : ∀ t, HasDerivAt φ (φd t) t)
    (hφ0 : 0 ≤ φ 0) {κ : ℝ →ᵇ ℝ} (hκ : ∀ t, κ t = stepKernel t * exp (φ t))
    (hB : ∀ t, B t = -(fderiv ℝ (clampedField (stepClamp l) (fun u => -stepRate u) Φ r₀ t) (x t) +
      rowBracket (Λ t) (x t)) - φd t • ContinuousLinearMap.id ℝ (WithLp 2 (X × ℝ)))
    {Q₁ : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] ℝ} {c : ℝ}
    (hbd : ∀ f u : ℝ →ᵇ WithLp 2 (X × ℝ), IsWeakPath (rowTest i) (rowOperator A) B f u →
      ‖u‖ ≤ c * (‖f‖ + ‖Q₁ u‖))
    (hsol : ∀ (f : ℝ →ᵇ WithLp 2 (X × ℝ)) (y : ℝ), ∃ u : ℝ →ᵇ WithLp 2 (X × ℝ),
      IsWeakPath (rowTest i) (rowOperator A) B f u ∧ Q₁ u = y) :
    ∃ (B' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
      (∀ t, B' t = -((fderiv ℝ (Φ t) (r₀ + s, (x t).fst)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ t (x t).fst) - φd t • ContinuousLinearMap.id ℝ X) ∧
      (∀ t, col t = exp (φ t) • fderiv ℝ (Φ t) (r₀ + s, (x t).fst) (1, 0)) ∧
      (∀ (f : ℝ →ᵇ X) (z : ℝ × (ℝ →ᵇ X)),
        IsWeakPath i A B' (fun t => f t + z.1 • col t) z.2 →
        |z.1| + ‖z.2‖ ≤ 2 * max c 0 * (‖f‖ + ‖Q₁ (rowPath κ z)‖)) ∧
      ∀ (f : ℝ →ᵇ X) (y : ℝ), ∃ z : ℝ × (ℝ →ᵇ X),
        IsWeakPath i A B' (fun t => f t + z.1 • col t) z.2 ∧ Q₁ (rowPath κ z) = y := by
  set L : X →L[ℝ] WithLp 2 (X × ℝ) := rowLeft with hL
  set B' : ℝ →ᵇ (X →L[ℝ] X) :=
    ((ContinuousLinearMap.compL ℝ X _ X (WithLp.fstL 2 ℝ X ℝ)).comp
      ((ContinuousLinearMap.compL ℝ X _ _).flip L)).compLeftContinuousBounded ℝ B with hB'def
  set col : ℝ →ᵇ X := -(WithLp.fstL 2 ℝ X ℝ).compLeftContinuousBounded ℝ
    (mulOp B (rowRight.compLeftContinuousBounded ℝ κ)) with hcoldef
  have harg : ∀ t, fderiv ℝ (Φ t) (r₀ + stepClamp l t * (x t).snd, (x t).fst) =
      fderiv ℝ (Φ t) (r₀ + s, (x t).fst) := fun t => by
    rw [hx]
    exact (stepClamp_apply hd hflat t s _).2
  have hB' : ∀ t, B' t = -((fderiv ℝ (Φ t) (r₀ + stepClamp l t * (x t).snd, (x t).fst)).comp
      (ContinuousLinearMap.inr ℝ ℝ X) + Λ t (x t).fst) - φd t • ContinuousLinearMap.id ℝ X :=
    fun t => by
      refine ContinuousLinearMap.ext fun u => ?_
      simp [hB'def, hB, hL, fderiv_clampedField_apply hd]
  have hcol : ∀ t, col t = exp (φ t) • fderiv ℝ (Φ t) (r₀ + s, (x t).fst) (1, 0) := fun t => by
    rw [← stepClamp_column hd hflat t (r₀ + s) (x t).fst]
    simp [hcoldef, hB, fderiv_clampedField_apply hd, show ((0, 0) : ℝ × X) = 0 from rfl, hκ]
    rw [harg]
    simp only [smul_smul]
    congr 1
    ring
  have hiff := fun f u : ℝ →ᵇ WithLp 2 (X × ℝ) => isWeakPath_clampedLinear_iff (i := i) (A := A)
    hd (c := stepClamp l) (σ := fun u => -stepRate u) (d := φd) (Λ := Λ) (r₀ := r₀) (x := x)
    (B' := B') hB hB' f u
  have hside : ∀ (f : ℝ →ᵇ X) (z : ℝ × (ℝ →ᵇ X)),
      (fun t => ((L.compLeftContinuousBounded ℝ f) t).fst +
        (((rowPath κ z) t).snd * stepClamp l t) •
          fderiv ℝ (Φ t) (r₀ + stepClamp l t * (x t).snd, (x t).fst) (1, 0)) =
        fun t => f t + z.1 • col t := fun f z => funext fun t => by
    rw [hcol, harg]
    conv_rhs => rw [← stepClamp_column hd hflat t (r₀ + s) (x t).fst]
    simp [hL, hκ]
    module
  refine ⟨B', col, fun t => by rw [hB', harg], hcol, fun f z hz => ?_, fun f y => ?_⟩
  · have hrow : IsWeakPath (rowTest i) (rowOperator A) B (L.compLeftContinuousBounded ℝ f)
        (rowPath κ z) := by
      refine (hiff _ _).2 ⟨?_, fun t => ?_⟩
      · rw [hside]
        simpa using hz
      · have h := (((hasDerivAt_stepKernel t).mul (hφd t).exp).const_mul z.1)
        simp [hκ, hL] at h ⊢
        exact h.congr_deriv (by ring)
    have hb := hbd _ _ hrow
    have hf : ‖(L.compLeftContinuousBounded ℝ f : ℝ →ᵇ WithLp 2 (X × ℝ))‖ ≤ ‖f‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => by
        simpa [hL, norm_rowLeft] using f.norm_coe_le_norm t
    have h1 : |z.1| ≤ ‖rowPath κ z‖ := by
      have h := (WithLp.norm_snd_le _ ((rowPath κ z) 0)).trans
        ((rowPath κ z).norm_coe_le_norm 0)
      rw [snd_rowPath, hκ, stepKernel_zero, one_mul, norm_eq_abs, abs_mul,
        abs_of_pos (exp_pos _)] at h
      exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_exp hφ0)).trans h
    have h2 : ‖z.2‖ ≤ ‖rowPath κ z‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => by
        have h := (WithLp.norm_fst_le _ ((rowPath κ z) t)).trans
          ((rowPath κ z).norm_coe_le_norm t)
        rwa [fst_rowPath] at h
    have hc := mul_le_mul_of_nonneg_right (le_max_left c 0)
      (add_nonneg (norm_nonneg (L.compLeftContinuousBounded ℝ f : ℝ →ᵇ WithLp 2 (X × ℝ)))
        (norm_nonneg (Q₁ (rowPath κ z))))
    have hc' := mul_le_mul_of_nonneg_left (add_le_add hf (le_refl ‖Q₁ (rowPath κ z)‖))
      (le_max_right c 0)
    linarith
  · obtain ⟨u, hu, hQu⟩ := hsol (L.compLeftContinuousBounded ℝ f) y
    obtain ⟨hu1, hu2⟩ := (hiff _ _).1 hu
    set z : ℝ × (ℝ →ᵇ X) := ((u 0).snd * exp (-φ 0),
      (WithLp.fstL 2 ℝ X ℝ).compLeftContinuousBounded ℝ u) with hz
    have huz : rowPath κ z = u := by
      refine BoundedContinuousFunction.ext fun t => ?_
      have h0 := eq_mul_stepKernel (v := fun r => (u r).snd * exp (-φ r)) (fun r => by
        refine ((hu2 r).mul (hφd r).neg.exp).congr_deriv ?_
        simp [hL]
        ring) t
      conv_rhs => rw [← rowLeft_add_rowRight (u t)]
      rw [rowPath_apply, hκ]
      refine congrArg₂ (· + ·) (by simp [hz]) (congrArg _ ?_)
      calc (u 0).snd * exp (-φ 0) * (stepKernel t * exp (φ t))
          = ((u t).snd * exp (-φ t)) * exp (φ t) := by rw [h0]; ring
        _ = (u t).snd := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    refine ⟨z, ?_, by rw [huz, hQu]⟩
    rw [← huz, hside] at hu1
    simpa using hu1

variable [CompleteSpace X] {p d p' g g' : ℝ → X} {b : X}

/-- The half-line when the parameter moves the field on `[0, l]`. -/
theorem exists_gluedParameter_window {l : ℝ} (hl : 1 ≤ l)
    (hpieces : ∃ (μ C : ℝ) (d' : ℝ → X), 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hA : ∀ s, s ≤ 0 → A s = A₁)
    (hΦr : (∀ s, l ≤ s → Φ s = Φ l) ∧ ∀ s, s ≤ 0 → Φ s = Φ 0)
    (hflat : ∀ s, s ≤ 0 ∨ l ≤ s → ∀ r x, Φ s (r, x) = Φ s (r₀, x))
    (hΛr : ∀ s, s ≤ 0 → Λ s = Λ 0) (hΦd : ∀ s, Differentiable ℝ (Φ s))
    (hΦc : Continuous (Function.uncurry Φ))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t (x y : ℝ × X), ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x.2 - Λ t y.2‖ ≤ k * ‖x.2 - y.2‖)
    (hwp : IsWeakPath i (fun _ => A₁) 0 (fun s => g s - -Φ 0 (r₀, p s)) p)
    (hwp' : IsWeakPath i A 0 (fun s => g' s - -Φ s (r₀, p' s)) p')
    (hR₀ : ∀ (B' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
      (∀ t, B' t = -((fderiv ℝ (Φ t) (r₀, p' t)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ t (p' t))) →
      (∀ t, col t = fderiv ℝ (Φ t) (r₀, p' t) (1, 0)) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] ℝ × (ℝ →ᵇ X), ∀ f (z : ℝ × (ℝ →ᵇ X)),
        IsWeakPath i A B' (fun t => f t + z.1 • col t) z.2 ↔ z = R f)
    (h₁ : ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X),
      (∀ s, B₁ s = -((fderiv ℝ (Φ 0) (r₀, p s)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ 0 (p s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₁ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d s) ∧ IsWeak i A₁ B₁ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k) :
    ∃ (δ μ C c T₀ : ℝ) (sp : ℝ → ℝ) (w v P₀ : ℝ → ℝ →ᵇ X)
      (Q : ℝ → ℝ × (ℝ →ᵇ X) →L[ℝ] ℝ),
      0 < δ ∧ δ < 1 / 2 ∧ 2 * δ < μ ∧ 2 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
        (∀ t, P₀ T t = preglue b p p' T (t + T)) ∧
        (∀ t, v T t = exp (-(weightExponent 0 δ t + weightExponent (-δ) 0 (t + 2 * T))) • w T t) ∧
        IsWeakPath i A 0 (fun t => preglue 0 g g' T (t + T) + Φ t (r₀ + sp T, P₀ T t + v T t) +
          Λ t (P₀ T t) (v T t)) (fun t => P₀ T t + v T t) ∧
        |sp T| ≤ C * exp (-μ * T) ∧ ‖w T‖ ≤ C * exp (-μ * T) ∧
        (∀ T', T ≤ T' → |sp T - sp T'| ≤ C * exp (-μ * T) * |T - T'| ∧
          ‖w T - w T'‖ ≤ C * exp (-μ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C * exp (-μ * T) * |T - T'|) ∧
        ∃ (B'' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
          (∀ t, B'' t = -((fderiv ℝ (Φ t) (r₀ + sp T, P₀ T t + v T t)).comp
              (ContinuousLinearMap.inr ℝ ℝ X) + Λ t (P₀ T t + v T t)) -
            (deriv (weightExponent 0 δ) t + deriv (weightExponent (-δ) 0) (t + 2 * T)) •
              ContinuousLinearMap.id ℝ X) ∧
          (∀ t, col t = exp (weightExponent 0 δ t + weightExponent (-δ) 0 (t + 2 * T)) •
            fderiv ℝ (Φ t) (r₀ + sp T, P₀ T t + v T t) (1, 0)) ∧
          (∀ (f : ℝ →ᵇ X) (z : ℝ × (ℝ →ᵇ X)),
            IsWeakPath i A B'' (fun t => f t + z.1 • col t) z.2 →
            |z.1| + ‖z.2‖ ≤ c * (‖f‖ + ‖Q T z‖)) ∧
          ∀ (f : ℝ →ᵇ X) (y : ℝ), ∃ z : ℝ × (ℝ →ᵇ X),
            IsWeakPath i A B'' (fun t => f t + z.1 • col t) z.2 ∧ Q T z = y := by
  obtain ⟨μ, C₀, d', hμ, hp, hq⟩ := hpieces
  obtain ⟨Kc, hKc⟩ := exists_abs_stepClamp_le l
  obtain ⟨hrd, hrc, hrD, hrΛ, hrb⟩ := clampedField_regular hΦd hΦc hΦD hΛc hΦb
    (continuous_stepClamp l) hKc (σ := fun s => -stepRate s) continuous_stepRate.neg
    (fun s => (abs_neg _).trans_le (abs_stepRate_le s)) r₀
  have hrest := stepClamp_rest (zero_le_one.trans hl)
  have hσ0 : -stepRate 0 = 1 := by rw [stepRate_of_le le_rfl, neg_neg]
  set Φr := clampedField (stepClamp l) (fun s => -stepRate s) Φ r₀ with hΦrdef
  have hrr : (∀ s, l ≤ s → Φr s = Φr l) ∧ ∀ s, s ≤ 0 → Φr s = Φr 0 :=
    ⟨fun s hs => funext fun x => by
      simp [hΦrdef, clampedField, hrest.1 s hs, hΦr.1 s hs, stepRate_of_ge (hl.trans hs),
        stepRate_of_ge hl],
    fun s hs => funext fun x => by
      simp [hΦrdef, clampedField, hrest.2 s hs, hΦr.2 s hs, stepRate_of_le hs,
        stepRate_of_le le_rfl]⟩
  have hconst : clampedField (fun _ => stepClamp l 0) (fun _ => 1) Φ r₀ 0 = Φr 0 :=
    funext fun x => by simp [hΦrdef, clampedField, hσ0]
  obtain ⟨Br₁, hBr₁, hrow₁⟩ := exists_rowTrajectory (hΦd 0) (hflat 0 (Or.inl le_rfl))
    (stepClamp l 0) h₁
  simp only [hconst] at hBr₁
  obtain ⟨δ, μ', -, -, Q₁, -, w, v, P₀, T₀, C', c, ρ, hδ, hδ', hδμ, -, -, -, -, hρ, hT₀, -, -,
    hall⟩ := exists_gluedEnd_field_before (i := rowTest i) (A := rowOperator A)
      (A₁ := rowOperator (fun _ => A₁) 0) (Φ := Φr) (Λ := fun t => rowBracket (Λ t))
      (p := fun s => rowLeft (p s)) (d := fun s => rowLeft (d s))
      (p' := fun s => rowLeft (p' s)) (g := fun s => rowLeft (g s))
      (g' := fun s => rowLeft (g' s)) (b := rowLeft b)
      (P' := fun T s => rowLeft (preglue b p p' T (s + T)))
      (gs := fun T s => rowLeft (preglue 0 g g' T (s + T)))
      ⟨μ, C₀, fun s => rowLeft (d' s), hμ, hp.rowLeft, by simpa using hq.rowLeft⟩
      (fun s hs => by simp only [rowOperator, hA s hs]) hrr
      (fun s hs => by simp only [hΛr s hs]) hrd hrc hrD hrΛ hrb
      (isWeakPath_rowPiece _ _ (fun _ => 0) hwp) (isWeakPath_rowPiece _ _ (fun s => s) hwp')
      (fun T _ s => (map_preglue_linear (rowLeft : X →L[ℝ] WithLp 2 (X × ℝ)).toLinearMap b p p' T
        (s + T)).symm)
      (fun T _ s => by
        simpa using (map_preglue_linear (rowLeft : X →L[ℝ] WithLp 2 (X × ℝ)).toLinearMap 0 g g' T
          (s + T)).symm)
      (fun B' hB' => exists_rowSolution hΦd hflat hB' hR₀) ⟨Br₁, hBr₁, hrow₁⟩
  obtain ⟨D, hD, hwb⟩ := exists_weightExponent_end_bounds
  set φ : ℝ → ℝ → ℝ := fun T t =>
    weightExponent 0 δ t + weightExponent (-δ) 0 (t + 2 * max T 0) with hφ
  set dφ : ℝ → ℝ → ℝ := fun T t => deriv (weightExponent 0 δ) t +
    deriv (weightExponent (-δ) 0) (t + 2 * max T 0) with hdφ
  have hφd : ∀ T t, HasDerivAt (φ T) (dφ T t) t := fun T t =>
    ((hwb δ hδ.le t).2.1.1).add ((hwb δ hδ.le _).1.1.comp_add_const t (2 * max T 0))
  have hφ0 : ∀ T t, 0 ≤ φ T t := fun T t =>
    add_nonneg (hwb δ hδ.le t).2.1.2.1 (hwb δ hδ.le _).1.2.1
  set κ : ℝ → ℝ →ᵇ ℝ := fun T => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => stepKernel t * exp (φ T t))
    (continuous_stepKernel.mul (continuous_iff_continuousAt.2 fun t => (hφd T t).exp.continuousAt))
    (exp 2) (fun t => by
      rw [norm_of_nonneg (mul_nonneg (stepKernel_pos t).le (exp_pos _).le)]
      refine (mul_le_mul (stepKernel_le t) (exp_le_exp.2 (weightExponent_pair_le hδ.le
        (le_max_right T 0) t)) (exp_pos _).le (by positivity)).trans ?_
      rw [mul_assoc, ← exp_add]
      exact mul_le_of_le_one_right (exp_pos _).le
        (exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))) with hκ
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, ∀ T, T₂ ≤ T → C' * exp (-μ' * T) ≤ ρ :=
    eventually_atTop.1 (((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -μ' < 0 by linarith))).const_mul C').eventually_le_const (by simpa using hρ))
  set F₁ : (ℝ →ᵇ WithLp 2 (X × ℝ)) →L[ℝ] (ℝ →ᵇ X) :=
    (WithLp.fstL 2 ℝ X ℝ).compLeftContinuousBounded ℝ with hF₁
  refine ⟨δ, μ', C', 2 * max c 0, max T₀ T₂, fun T => (v T 0).snd, fun T => F₁ (w T),
    fun T => F₁ (v T), fun T => F₁ (P₀ T),
    fun T => (Q₁.comp (shiftPath (-(2 * T)))).comp (rowPath (κ T)), hδ, hδ', hδμ,
    hT₀.trans (le_max_left _ _), fun T hT => ?_⟩
  obtain ⟨hP₀, hv, heq, hw, -, hlip, -, hlin⟩ := hall T ((le_max_left _ _).trans hT)
  have hT0 : 0 ≤ T := le_trans zero_le_two (hT₀.trans ((le_max_left _ _).trans hT))
  have hφT : φ T = fun t => weightExponent 0 δ t + weightExponent (-δ) 0 (t + 2 * T) := by
    simp [hφ, max_eq_left hT0]
  have hdφT : dφ T = fun t => deriv (weightExponent 0 δ) t +
      deriv (weightExponent (-δ) 0) (t + 2 * T) := by
    simp [hdφ, max_eq_left hT0]
  have hvw : ∀ t, ‖v T t‖ ≤ ‖w T t‖ := fun t => by
    rw [hv, norm_smul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.2 (neg_nonpos.2 ((hφ0 T t).trans_eq (congrFun hφT t))))
  -- the parameter
  obtain ⟨h1, h2⟩ := isWeakPath_withRow_iff.1 heq
  have hsnd : ∀ t, (P₀ T t + v T t).snd = (v T 0).snd * stepKernel t := fun t => by
    have h := eq_mul_stepKernel (v := fun s => (P₀ T s + v T s).snd) (fun s => by
      refine (h2 s).congr_deriv ?_
      simp [hP₀, hΦrdef, clampedField]) t
    simpa [hP₀] using h
  refine ⟨fun t => by simp [hF₁, hP₀], fun t => by simp [hF₁, hv], ?_,
    (((norm_eq_abs _).symm.trans_le (WithLp.norm_snd_le _ _)).trans
      ((hvw 0).trans ((w T).norm_coe_le_norm 0))).trans hw,
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t =>
      (WithLp.norm_fst_le _ _).trans ((w T).norm_coe_le_norm t)).trans hw,
    fun T' hT' => ⟨?_, ?_, ?_⟩, ?_⟩
  · convert h1 using 1
    · funext t
      simp [hΦrdef, clampedField, hF₁, hP₀, ← (stepClamp_apply hΦd hflat t (v T 0).snd _).1,
        ← hsnd t]
    · funext t
      simp [hF₁]
  · refine le_trans ?_ (hlip T' hT').2
    rw [← norm_eq_abs, ← WithLp.sub_snd]
    exact (WithLp.norm_snd_le _ _).trans ((v T - v T').norm_coe_le_norm 0)
  · refine le_trans ?_ (hlip T' hT').1
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t =>
      (WithLp.norm_fst_le _ (w T t - w T' t)).trans ((w T - w T').norm_coe_le_norm t)
  · refine le_trans ?_ (hlip T' hT').2
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t =>
      (WithLp.norm_fst_le _ (v T t - v T' t)).trans ((v T - v T').norm_coe_le_norm t)
  -- the linearised equation
  obtain ⟨B₀, hB₀⟩ := exists_linearisedTerm hrD hrΛ hrb hrr (p := ⇑(P₀ T + v T))
    (P₀ T + v T).continuous (P₀ T + v T).norm_coe_le_norm
  have hdc : Continuous (dφ T) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_weightExponent _ _)).2.continuous).add
      ((contDiff_infty_iff_deriv.1 (contDiff_weightExponent _ _)).2.continuous.comp
        (continuous_id.add continuous_const))
  set dT : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (dφ T) hdc
    (D * δ + D * δ) fun t => (norm_eq_abs _).trans_le ((abs_add_le _ _).trans
      (add_le_add (hwb δ hδ.le t).2.1.2.2.2.1 (hwb δ hδ.le _).1.2.2.2.1)) with hdT
  set Br := B₀ - (ContinuousLinearMap.toSpanSingleton ℝ
    (ContinuousLinearMap.id ℝ (WithLp 2 (X × ℝ)))).compLeftContinuousBounded ℝ dT with hBr
  have hBrv : ∀ t, Br t = -(fderiv ℝ (Φr t) (P₀ T t + v T t) +
      rowBracket (Λ t) (P₀ T t + v T t)) -
        dφ T t • ContinuousLinearMap.id ℝ (WithLp 2 (X × ℝ)) := fun t => by
    simp [hBr, hB₀, hdT, ContinuousLinearMap.toSpanSingleton_apply]
  obtain ⟨hbd, hsol⟩ := hlin (v T) Br
    (fun t => ((hvw t).trans ((w T).norm_coe_le_norm t)).trans
      (hw.trans (hT₂ T ((le_max_right _ _).trans hT))))
    (fun t => by rw [hBrv, hdφT])
  obtain ⟨B'', col, hB'', hcol, hbd', hsol'⟩ := exists_clampedParts hΦd hflat hsnd (hφd T)
    (hφ0 T 0) (κ := κ T) (fun t => rfl) hBrv (Q₁ := Q₁.comp (shiftPath (-(2 * T)))) hbd hsol
  refine ⟨B'', col, fun t => ?_, fun t => ?_, hbd', hsol'⟩
  · rw [hB'', hdφT]
    simp [hF₁]
  · rw [hcol, hφT]
    simp [hF₁]

/-- **A trajectory followed by a solution with a parameter, glued**, when the parameter moves the
field on `[a₀, a₁]`: the window at the time `a₀`. -/
theorem exists_gluedParameter_before {a₀ a₁ : ℝ}
    (hpieces : ∃ (μ C : ℝ) (d' : ℝ → X), 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hA : ∀ s, s ≤ a₀ → A s = A₁)
    (hΦr : (∀ s, a₁ ≤ s → Φ s = Φ a₁) ∧ ∀ s, s ≤ a₀ → Φ s = Φ a₀)
    (hflat : ∀ s, s ≤ a₀ ∨ a₁ ≤ s → ∀ r x, Φ s (r, x) = Φ s (r₀, x))
    (hΛr : ∀ s, s ≤ a₀ → Λ s = Λ a₀) (hΦd : ∀ s, Differentiable ℝ (Φ s))
    (hΦc : Continuous (Function.uncurry Φ))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t (x y : ℝ × X), ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x.2 - Λ t y.2‖ ≤ k * ‖x.2 - y.2‖)
    (hwp : IsWeakPath i (fun _ => A₁) 0 (fun s => g s - -Φ a₀ (r₀, p s)) p)
    (hwp' : IsWeakPath i A 0 (fun s => g' s - -Φ s (r₀, p' s)) p')
    (hR₀ : ∀ (B' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
      (∀ t, B' t = -((fderiv ℝ (Φ t) (r₀, p' t)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ t (p' t))) →
      (∀ t, col t = fderiv ℝ (Φ t) (r₀, p' t) (1, 0)) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] ℝ × (ℝ →ᵇ X), ∀ f (z : ℝ × (ℝ →ᵇ X)),
        IsWeakPath i A B' (fun t => f t + z.1 • col t) z.2 ↔ z = R f)
    (h₁ : ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X),
      (∀ s, B₁ s = -((fderiv ℝ (Φ a₀) (r₀, p s)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ a₀ (p s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₁ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d s) ∧ IsWeak i A₁ B₁ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k) :
    ∃ (δ μ C c T₀ : ℝ) (sp : ℝ → ℝ) (w v P₀ : ℝ → ℝ →ᵇ X)
      (Q : ℝ → ℝ × (ℝ →ᵇ X) →L[ℝ] ℝ),
      0 < δ ∧ δ < 1 / 2 ∧ 2 * δ < μ ∧ 2 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
        (∀ t, P₀ T t = preglue b p p' T (t + T)) ∧
        (∀ t, v T t = exp (-(weightExponent 0 δ (t - a₀) +
          weightExponent (-δ) 0 (t + a₀ + 2 * T))) • w T t) ∧
        IsWeakPath i A 0 (fun t => preglue 0 g g' T (t + T) + Φ t (r₀ + sp T, P₀ T t + v T t) +
          Λ t (P₀ T t) (v T t)) (fun t => P₀ T t + v T t) ∧
        |sp T| ≤ C * exp (-μ * T) ∧ ‖w T‖ ≤ C * exp (-μ * T) ∧
        (∀ T', T ≤ T' → |sp T - sp T'| ≤ C * exp (-μ * T) * |T - T'| ∧
          ‖w T - w T'‖ ≤ C * exp (-μ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C * exp (-μ * T) * |T - T'|) ∧
        ∃ (B'' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
          (∀ t, B'' t = -((fderiv ℝ (Φ t) (r₀ + sp T, P₀ T t + v T t)).comp
              (ContinuousLinearMap.inr ℝ ℝ X) + Λ t (P₀ T t + v T t)) -
            (deriv (weightExponent 0 δ) (t - a₀) +
              deriv (weightExponent (-δ) 0) (t + a₀ + 2 * T)) • ContinuousLinearMap.id ℝ X) ∧
          (∀ t, col t = exp (weightExponent 0 δ (t - a₀) +
              weightExponent (-δ) 0 (t + a₀ + 2 * T)) •
            fderiv ℝ (Φ t) (r₀ + sp T, P₀ T t + v T t) (1, 0)) ∧
          (∀ (f : ℝ →ᵇ X) (z : ℝ × (ℝ →ᵇ X)),
            IsWeakPath i A B'' (fun t => f t + z.1 • col t) z.2 →
            |z.1| + ‖z.2‖ ≤ c * (‖f‖ + ‖Q T z‖)) ∧
          ∀ (f : ℝ →ᵇ X) (y : ℝ), ∃ z : ℝ × (ℝ →ᵇ X),
            IsWeakPath i A B'' (fun t => f t + z.1 • col t) z.2 ∧ Q T z = y := by
  obtain ⟨μ, C, d', hμ, hp, hq⟩ := hpieces
  obtain ⟨B₁, hB₁, honto, k, hk0, hk, hkw, hker⟩ := h₁
  set l := max (a₁ - a₀) 1
  have hl : a₁ ≤ l + a₀ := by linarith [le_max_left (a₁ - a₀) 1]
  have hσ : ∀ u : ℝ →ᵇ X, shiftPath (-a₀) (shiftPath a₀ u) = u :=
    shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel a₀)
  have hσ' : ∀ u : ℝ →ᵇ X, shiftPath a₀ (shiftPath (-a₀) u) = u :=
    shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel a₀)
  have hn : ∀ u : ℝ →ᵇ X, ‖shiftPath a₀ u‖ = ‖u‖ := fun u =>
    (norm_shiftPath_le a₀ u).antisymm (by
      conv_lhs => rw [← hσ u]
      exact norm_shiftPath_le _ _)
  obtain ⟨δ, μ', C', c, T₀, sp, w, v, P₀, Q, hδ, hδ', hδμ, -, hall⟩ :=
    exists_gluedParameter_window (i := i) (A := fun t => A (t + a₀)) (A₁ := A₁)
      (Φ := fun t => Φ (t + a₀)) (Λ := fun t => Λ (t + a₀)) (r₀ := r₀)
      (p := fun s => p (s + -a₀)) (d := fun s => d (s + -a₀)) (p' := fun s => p' (s + a₀))
      (g := fun s => g (s + -a₀)) (g' := fun s => g' (s + a₀)) (b := b) (le_max_right _ 1)
      ⟨μ, 3 * C * exp (μ * |a₀|), fun s => d' (s + a₀), hμ,
        by simpa using hp.comp_add hμ.le (-a₀),
        by simpa [neg_add_rev, add_comm] using hq.comp_add hμ.le (-a₀)⟩
      (fun s hs => hA _ (by linarith))
      ⟨fun s hs => by rw [hΦr.1 _ (by linarith), hΦr.1 _ hl],
        fun s hs => by rw [zero_add, hΦr.2 _ (by linarith)]⟩
      (fun s hs => hflat _ (hs.imp (by intro h; linarith) (by intro h; linarith)))
      (fun s hs => by rw [zero_add, hΛr _ (by linarith)]) (fun s => hΦd _)
      (hΦc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (hΦD.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (hΛc.comp (continuous_id.add continuous_const))
      (fun r => (hΦb r).imp fun k hk => ⟨hk.1, fun t => hk.2 (t + a₀)⟩)
      (by convert isWeakPath_comp_add hwp (-a₀) using 1 <;> funext t <;> simp) (isWeakPath_comp_add hwp' a₀)
      (fun B' col hB' hcol => by
        obtain ⟨R, hR⟩ := hR₀ (shiftPath (-a₀) B') (shiftPath (-a₀) col)
          (fun t => by simp [hB']) fun t => by simp [hcol]
        refine ⟨((ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ X)).prod
            ((shiftPath a₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ X)))).comp
          (R.comp (shiftPath (-a₀))), fun f z => ?_⟩
        rw [show z = _ ↔ (z.1, shiftPath (-a₀) z.2) = R (shiftPath (-a₀) f) from ⟨
          fun h => by simp [h, hσ], fun h => by simp [← h, hσ']⟩, ← hR]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · convert isWeakPath_comp_add h (-a₀) using 1 <;> funext t <;> simp
        · convert isWeakPath_comp_add h a₀ using 1 <;> funext t <;> simp)
      ⟨shiftPath (-a₀) B₁, fun s => by simp [hB₁],
        fun f => by
          obtain ⟨u, hu⟩ := honto (shiftPath a₀ f)
          exact ⟨shiftPath (-a₀) u,
            by unfold IsWeak; convert isWeakPath_comp_add hu (-a₀) using 1 <;> funext t <;> simp⟩,
        shiftPath (-a₀) k, fun h => hk0 (by rw [← hσ' k, h, map_zero]),
        fun s => by simp [hk],
        by unfold IsWeak; convert isWeakPath_comp_add hkw (-a₀) using 1 <;> funext t <;> simp,
        fun u hu => by
          obtain ⟨e, he⟩ := hker (shiftPath a₀ u)
            (by unfold IsWeak; convert isWeakPath_comp_add hu a₀ using 1 <;> funext t <;> simp)
          exact ⟨e, by rw [← hσ u, he, map_smul]⟩⟩
  have hC' : ∀ T, C' * exp (-μ' * (T + a₀)) = C' * exp (-μ' * a₀) * exp (-μ' * T) := fun T => by
    rw [mul_assoc, ← exp_add, ← mul_add, add_comm T a₀]
  refine ⟨δ, μ', C' * exp (-μ' * a₀), c, max 2 (T₀ - a₀), fun T => sp (T + a₀),
    fun T => shiftPath (-a₀) (w (T + a₀)), fun T => shiftPath (-a₀) (v (T + a₀)),
    fun T => shiftPath (-a₀) (P₀ (T + a₀)),
    fun T => (Q (T + a₀)).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ X)).prod
      ((shiftPath a₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ X)))),
    hδ, hδ', hδμ, le_max_left _ _, fun T hT => ?_⟩
  obtain ⟨hP₀, hv, heq, hsp, hw, hlip, B'', col, hB'', hcol, hbd, hsol⟩ :=
    hall (T + a₀) (by linarith [(le_max_right 2 (T₀ - a₀)).trans hT])
  have hcut : ∀ t, t + -a₀ + (T + a₀) = t + T := fun t => by ring
  have hfar : ∀ t, t + -a₀ + 2 * (T + a₀) = t + a₀ + 2 * T := fun t => by ring
  have hpg : ∀ (β : X) (x x' : ℝ → X) t,
      preglue β (fun s => x (s + -a₀)) (fun s => x' (s + a₀)) (T + a₀) (t + -a₀ + (T + a₀)) =
        preglue β x x' T (t + T) := fun β x x' t => by
    simp only [preglue, hcut, show t + T + (T + a₀) + -a₀ = t + T + T by ring,
      show t + T - (T + a₀) + a₀ = t + T - T by ring]
  refine ⟨fun t => by rw [shiftPath_apply, hP₀, hpg],
    fun t => by rw [shiftPath_apply, shiftPath_apply, hv, hfar, sub_eq_add_neg t a₀],
    by convert isWeakPath_comp_add heq (-a₀) using 1 <;> funext t <;> simp [hpg],
    hsp.trans_eq (hC' T), ((norm_shiftPath_le _ _).trans hw).trans_eq (hC' T),
    fun T' hT' => ?_, shiftPath (-a₀) B'', shiftPath (-a₀) col,
    fun t => by simp [hB'', hfar, sub_eq_add_neg],
    fun t => by simp [hcol, hfar, sub_eq_add_neg], fun f z hz => ?_, fun f y => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hlip (T' + a₀) (by linarith)
    rw [hC', add_sub_add_right_eq_sub] at h1 h2 h3
    exact ⟨h1, by rw [← map_sub]; exact (norm_shiftPath_le _ _).trans h2,
      by rw [← map_sub]; exact (norm_shiftPath_le _ _).trans h3⟩
  · have hz' := hbd (shiftPath a₀ f) (z.1, shiftPath a₀ z.2)
      (by convert isWeakPath_comp_add hz a₀ using 1 <;> funext t <;> simp)
    simpa [hn] using hz'
  · obtain ⟨z, hz, hQ⟩ := hsol (shiftPath a₀ f) y
    exact ⟨(z.1, shiftPath (-a₀) z.2),
      by convert isWeakPath_comp_add hz (-a₀) using 1 <;> funext t <;> simp,
      by simpa [hσ'] using hQ⟩

/-- **A solution with a parameter followed by a trajectory, glued**, when the parameter moves the
field on `[a₀, a₁]`: the half-line before reversed in time. -/
theorem exists_gluedParameter_after {d' : ℝ → X} {a₀ a₁ : ℝ}
    (hpieces : ∃ (μ C : ℝ) (d : ℝ → X), 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hA : ∀ s, a₁ ≤ s → A s = A₁)
    (hΦr : (∀ s, a₁ ≤ s → Φ s = Φ a₁) ∧ ∀ s, s ≤ a₀ → Φ s = Φ a₀)
    (hflat : ∀ s, s ≤ a₀ ∨ a₁ ≤ s → ∀ r x, Φ s (r, x) = Φ s (r₀, x))
    (hΛr : ∀ s, a₁ ≤ s → Λ s = Λ a₁) (hΦd : ∀ s, Differentiable ℝ (Φ s))
    (hΦc : Continuous (Function.uncurry Φ))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t (x y : ℝ × X), ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x.2 - Λ t y.2‖ ≤ k * ‖x.2 - y.2‖)
    (hwp : IsWeakPath i A 0 (fun s => g s - -Φ s (r₀, p s)) p)
    (hwp' : IsWeakPath i (fun _ => A₁) 0 (fun s => g' s - -Φ a₁ (r₀, p' s)) p')
    (hR₀ : ∀ (B' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
      (∀ t, B' t = -((fderiv ℝ (Φ t) (r₀, p t)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ t (p t))) →
      (∀ t, col t = fderiv ℝ (Φ t) (r₀, p t) (1, 0)) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] ℝ × (ℝ →ᵇ X), ∀ f (z : ℝ × (ℝ →ᵇ X)),
        IsWeakPath i A B' (fun t => f t + z.1 • col t) z.2 ↔ z = R f)
    (h₁ : ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X),
      (∀ s, B₁ s = -((fderiv ℝ (Φ a₁) (r₀, p' s)).comp (ContinuousLinearMap.inr ℝ ℝ X) +
        Λ a₁ (p' s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₁ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d' s) ∧ IsWeak i A₁ B₁ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k) :
    ∃ (δ μ C c T₀ : ℝ) (sp : ℝ → ℝ) (w v P₀ : ℝ → ℝ →ᵇ X)
      (Q : ℝ → ℝ × (ℝ →ᵇ X) →L[ℝ] ℝ),
      0 < δ ∧ δ < 1 / 2 ∧ 2 * δ < μ ∧ 2 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
        (∀ t, P₀ T t = preglue b p p' T (t - T)) ∧
        (∀ t, v T t = exp (-(weightExponent (-δ) 0 (t - a₁) +
          weightExponent 0 δ (t + a₁ - 2 * T))) • w T t) ∧
        IsWeakPath i A 0 (fun t => preglue 0 g g' T (t - T) + Φ t (r₀ + sp T, P₀ T t + v T t) +
          Λ t (P₀ T t) (v T t)) (fun t => P₀ T t + v T t) ∧
        |sp T| ≤ C * exp (-μ * T) ∧ ‖w T‖ ≤ C * exp (-μ * T) ∧
        (∀ T', T ≤ T' → |sp T - sp T'| ≤ C * exp (-μ * T) * |T - T'| ∧
          ‖w T - w T'‖ ≤ C * exp (-μ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C * exp (-μ * T) * |T - T'|) ∧
        ∃ (B'' : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
          (∀ t, B'' t = -((fderiv ℝ (Φ t) (r₀ + sp T, P₀ T t + v T t)).comp
              (ContinuousLinearMap.inr ℝ ℝ X) + Λ t (P₀ T t + v T t)) -
            (deriv (weightExponent (-δ) 0) (t - a₁) +
              deriv (weightExponent 0 δ) (t + a₁ - 2 * T)) • ContinuousLinearMap.id ℝ X) ∧
          (∀ t, col t = exp (weightExponent (-δ) 0 (t - a₁) +
              weightExponent 0 δ (t + a₁ - 2 * T)) •
            fderiv ℝ (Φ t) (r₀ + sp T, P₀ T t + v T t) (1, 0)) ∧
          (∀ (f : ℝ →ᵇ X) (z : ℝ × (ℝ →ᵇ X)),
            IsWeakPath i A B'' (fun t => f t + z.1 • col t) z.2 →
            |z.1| + ‖z.2‖ ≤ c * (‖f‖ + ‖Q T z‖)) ∧
          ∀ (f : ℝ →ᵇ X) (y : ℝ), ∃ z : ℝ × (ℝ →ᵇ X),
            IsWeakPath i A B'' (fun t => f t + z.1 • col t) z.2 ∧ Q T z = y := by
  obtain ⟨μ, C, d₀, hμ, hp, hq⟩ := hpieces
  obtain ⟨B₁, hB₁, honto, k, hk0, hk, hkw, hker⟩ := h₁
  have hD : ∀ t (x : ℝ × X), fderiv ℝ (fun y => -Φ (-t) y) x = -fderiv ℝ (Φ (-t)) x :=
    fun t x => fderiv_fun_neg
  obtain ⟨δ, μ', C', c, T₀, sp, w, v, P₀, Q, hδ, hδ', hδμ, hT₀, hall⟩ :=
    exists_gluedParameter_before (i := i) (A := fun t => -A (-t)) (A₁ := -A₁)
      (Φ := fun t y => -Φ (-t) y) (Λ := fun t => -Λ (-t)) (r₀ := r₀)
      (p := fun s => p' (-s)) (d := fun s => -d' (-s)) (p' := fun s => p (-s))
      (g := fun s => -g' (-s)) (g' := fun s => -g (-s)) (b := b) (a₀ := -a₁) (a₁ := -a₀)
      ⟨μ, C, fun s => -d₀ (-s), hμ, hq, by simpa using hp⟩
      (fun s hs => by rw [hA _ (by linarith)])
      ⟨fun s hs => by
          funext x
          rw [hΦr.2 _ (by linarith), neg_neg],
        fun s hs => by
          funext x
          rw [hΦr.1 _ (by linarith), neg_neg]⟩
      (fun s hs r x => by
        rw [hflat _ (hs.symm.imp (by intro h; linarith) (by intro h; linarith)) r x])
      (fun s hs => by rw [hΛr _ (by linarith), neg_neg]) (fun s => (hΦd _).neg)
      (hΦc.comp (continuous_fst.neg.prodMk continuous_snd)).neg
      (by
        simpa only [hD, Function.uncurry_def, Pi.neg_def, Function.comp_def] using
          (hΦD.comp (continuous_fst.neg.prodMk continuous_snd)).neg)
      (hΛc.comp continuous_neg).neg
      (fun r => (hΦb r).imp fun k hk => ⟨hk.1, fun t x y hx hy => by
        simp only [hD, neg_sub_neg, norm_sub_rev _ (Φ (-t) x),
          norm_sub_rev _ (fderiv ℝ (Φ (-t)) x), neg_apply, norm_sub_rev _ (Λ (-t) x.2)]
        exact hk.2 (-t) x y hx hy⟩)
      (by convert isWeakPath_comp_neg hwp' using 1 <;> funext s <;> simp [sub_eq_add_neg, add_comm])
      (by convert isWeakPath_comp_neg hwp using 1 <;> funext s <;> simp [sub_eq_add_neg, add_comm])
      (fun B' col hB' hcol => by
        obtain ⟨R, hR⟩ := hR₀ (-revPath B') (-revPath col)
          (fun t => by simp [hB', ContinuousLinearMap.neg_comp]; abel)
          fun t => by simp [hcol]
        refine ⟨((ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ X)).prod
            (revPath.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ X)))).comp (R.comp (-revPath)),
          fun f z => ?_⟩
        show _ ↔ z = ((R (-revPath f)).1, revPath (R (-revPath f)).2)
        rw [show z = ((R (-revPath f)).1, revPath (R (-revPath f)).2) ↔
            (z.1, revPath z.2) = R (-revPath f) from ⟨
          fun h => by subst h; exact Prod.ext rfl (revPath_revPath _),
          fun h => Prod.ext (congrArg Prod.fst h :)
            ((revPath_revPath z.2).symm.trans (congrArg (fun q => revPath q.2) h))⟩, ← hR]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · convert isWeakPath_comp_neg h using 1 <;> funext t <;> simp [add_comm]
        · convert isWeakPath_comp_neg h using 1 <;> funext t <;> simp [add_comm])
      ⟨-revPath B₁, fun s => by simp [hB₁, ContinuousLinearMap.neg_comp]; abel,
        fun f => by
          obtain ⟨u, hu⟩ := honto (-revPath f)
          refine ⟨revPath u, ?_⟩
          unfold IsWeak
          convert isWeakPath_comp_neg hu using 1 <;> funext t <;> simp,
        -revPath k, fun h => hk0 (by simpa using congrArg revPath h),
        fun s => by simp [hk],
        by
          unfold IsWeak
          have := (isWeakPath_comp_neg hkw).smul (-1 : ℝ)
          convert this using 1 <;> funext t <;> simp,
        fun u hu => by
          obtain ⟨e, he⟩ := hker (revPath u) (by
            unfold IsWeak
            convert isWeakPath_comp_neg hu using 1 <;> funext t <;> simp)
          exact ⟨-e, by rw [← revPath_revPath u, he, map_smul]; simp⟩⟩
  have hw1 : ∀ T t, weightExponent 0 δ (-t - -a₁) + weightExponent (-δ) 0 (-t + -a₁ + 2 * T) =
      weightExponent (-δ) 0 (t - a₁) + weightExponent 0 δ (t + a₁ - 2 * T) := fun T t => by
    rw [show -t - -a₁ = -(t - a₁) by ring, show -t + -a₁ + 2 * T = -(t + a₁ - 2 * T) by ring,
      weightExponent_apply_neg, weightExponent_apply_neg, neg_zero, neg_neg]
  have hw2 : ∀ T t, deriv (weightExponent 0 δ) (-t - -a₁) +
      deriv (weightExponent (-δ) 0) (-t + -a₁ + 2 * T) =
      -(deriv (weightExponent (-δ) 0) (t - a₁) + deriv (weightExponent 0 δ) (t + a₁ - 2 * T)) :=
    fun T t => by
      rw [show -t - -a₁ = -(t - a₁) by ring, show -t + -a₁ + 2 * T = -(t + a₁ - 2 * T) by ring,
        deriv_weightExponent_neg_zero δ (t - a₁), deriv_weightExponent_neg_zero, neg_neg]
      ring
  have hpg : ∀ (β : X) (x x' : ℝ → X) T t,
      preglue β (fun s => x' (-s)) (fun s => x (-s)) T (-t + T) = preglue β x x' T (t - T) :=
    fun β x x' T t => by
      rw [show -t + T = -(t - T) by ring, preglue_neg]
      simp
  refine ⟨δ, μ', C', c, T₀, sp, fun T => revPath (w T), fun T => revPath (v T),
    fun T => revPath (P₀ T),
    fun T => (Q T).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ X)).prod
      (revPath.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ X)))),
    hδ, hδ', hδμ, hT₀, fun T hT => ?_⟩
  obtain ⟨hP₀, hv, heq, hsp, hw, hlip, B'', col, hB'', hcol, hbd, hsol⟩ := hall T hT
  refine ⟨fun t => by rw [revPath_apply, hP₀, hpg],
    fun t => by rw [revPath_apply, revPath_apply, hv, hw1], ?_,
    hsp, by rwa [norm_revPath], fun T' hT' => ?_, -revPath B'', -revPath col,
    fun t => by
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, revPath_apply, hB'', hw2]
      simp [ContinuousLinearMap.neg_comp, add_smul]
      abel,
    fun t => by
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, revPath_apply, hcol, hw1]
      simp,
    fun f z hz => ?_, fun f y => ?_⟩
  · convert isWeakPath_comp_neg heq using 1 <;> funext t
    · simp
    · simp
    · simp only [revPath_apply, neg_neg, show -t + T = -(t - T) by ring, preglue_zero_neg,
        neg_apply]
      abel
    · simp
  · obtain ⟨h1, h2, h3⟩ := hlip T' hT'
    exact ⟨h1, by rwa [← map_sub, norm_revPath], by rwa [← map_sub, norm_revPath]⟩
  · have hz' := hbd (-revPath f) (z.1, revPath z.2)
      (by convert isWeakPath_comp_neg hz using 1 <;> funext t <;> simp [add_comm])
    simpa using hz'
  · obtain ⟨z, hz, hQ⟩ := hsol (-revPath f) y
    exact ⟨(z.1, revPath z.2),
      by convert isWeakPath_comp_neg hz using 1 <;> funext t <;> simp [add_comm],
      by simpa using hQ⟩

end FarTopology.InstantonClosed

end
