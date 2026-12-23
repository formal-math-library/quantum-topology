/-
The trace expectation onto a finite volume as a conditional expectation.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.TailNorm

/-!
# The trace expectation

The trace expectation onto a finite volume `X` is the conditional expectation with respect to the
trace state: the only linear map onto the algebra of `X` that is linear over this algebra and keeps
the tracial state.  It is a contraction, and on a tensor product of operators it is the partial
trace.  With it the norm of almost local elements has the usual form.

* `Checks.Quantum.existsUnique_conditionalExpectation`: the conditional expectation.
* `Checks.Quantum.isTraceExpectation_iff`: the trace expectation is its graph.
* `Checks.Quantum.norm_conditionalExpectation_le`: it is a contraction.
* `Checks.Quantum.isTraceExpectation_productOp`: the partial trace.
* `Checks.Quantum.tailNorm_eq`, `Checks.Quantum.tailNorm_isNorm`: the norm of almost local
  elements.
-/

open Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra CStarAlgebra

namespace Checks.Quantum

section Expectation

variable {V : Type*} [DecidableEq V] [Countable V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- A linear map `E` is a conditional expectation onto a finite volume for the trace state: its
values lie in the algebra of the volume, it is linear over this algebra on both sides, and it keeps
every tracial state. -/
structure IsConditionalExpectation (ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A)
    (X : Finset V) (E : A →ₗ[ℂ] A) : Prop where
  /-- Its values lie in the volume. -/
  mem_range : ∀ a, E a ∈ Set.range (ι X)
  /-- It is linear over the algebra of the volume. -/
  mul_mul : ∀ a b c, E (ι X b * a * ι X c) = ι X b * E a * ι X c
  /-- It keeps the trace. -/
  tracial : ∀ τ : A →ₗ[ℂ] ℂ, IsState τ → (∀ x y, τ (x * y) = τ (y * x)) → ∀ a, τ (E a) = τ a

/-- **The trace expectation is the graph of the conditional expectation.** -/
theorem isTraceExpectation_iff (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {X : Finset V}
    {E : A →ₗ[ℂ] A} (hE : IsConditionalExpectation ι X E) {a b : A} :
    hι.IsTraceExpectation X a b ↔ b = E a := by
  have h : hι.IsTraceExpectation X a (E a) := ⟨hE.mem_range a, fun τ hτ hc c => by
    have h := hE.mul_mul a 1 c
    rw [map_one, one_mul, one_mul] at h
    rw [← h, hE.tracial τ hτ hc]⟩
  exact ⟨fun hb => (hι.existsUnique_isTraceExpectation X a).unique hb h, fun hb => hb ▸ h⟩

/-- **The conditional expectation onto a finite volume.** For the trace state there is exactly
one. -/
theorem existsUnique_conditionalExpectation (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (X : Finset V) : ∃! E : A →ₗ[ℂ] A, IsConditionalExpectation ι X E := by
  choose E hE hu using hι.existsUnique_isTraceExpectation X
  simp only at hE hu
  let F : A →ₗ[ℂ] A :=
    { toFun := E
      map_add' := fun a b => by
        obtain ⟨x, hx⟩ := (hE a).1
        obtain ⟨y, hy⟩ := (hE b).1
        exact (hu _ _ ⟨⟨x + y, by rw [map_add, hx, hy]⟩, fun τ hτ hc c => by
          rw [add_mul, add_mul, map_add, map_add, (hE a).2 τ hτ hc, (hE b).2 τ hτ hc]⟩).symm
      map_smul' := fun r a => by
        obtain ⟨x, hx⟩ := (hE a).1
        exact (hu _ _ ⟨⟨r • x, by rw [map_smul, hx, RingHom.id_apply]⟩, fun τ hτ hc c => by
          rw [RingHom.id_apply, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
            (hE a).2 τ hτ hc]⟩).symm }
  have hF : IsConditionalExpectation ι X F := by
    refine ⟨fun a => (hE a).1, fun a b c => ?_, fun τ hτ hc a => ?_⟩
    · obtain ⟨x, hx⟩ := (hE a).1
      refine (hu _ _ ⟨⟨b * x * c, by rw [map_mul, map_mul, hx]; rfl⟩, fun τ hτ hc d => ?_⟩).symm
      have h : ∀ y, τ (ι X b * y * ι X c * ι X d) = τ (y * ι X (c * d * b)) := fun y => by
        rw [map_mul (ι X), map_mul (ι X), ← mul_assoc, ← mul_assoc, hc _ (ι X b)]
        simp only [mul_assoc]
      exact (h (E a)).trans (((hE a).2 τ hτ hc _).trans (h a).symm)
    · have h := (hE a).2 τ hτ hc 1
      rwa [map_one, mul_one, mul_one] at h
  exact ⟨F, hF, fun F' hF' => LinearMap.ext fun a =>
    (isTraceExpectation_iff hι hF).1 ((isTraceExpectation_iff hι hF').2 rfl)⟩

/-- **The conditional expectation is a contraction.** -/
theorem norm_conditionalExpectation_le (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {X : Finset V}
    {E : A →ₗ[ℂ] A} (hE : IsConditionalExpectation ι X E) (a : A) : ‖E a‖ ≤ ‖a‖ := by
  obtain ⟨⟨b, hb⟩, h⟩ := (isTraceExpectation_iff hι hE).2 (rfl : E a = E a)
  obtain ⟨τ, ⟨hτ, hc⟩, -⟩ := hι.existsUnique_tracial
  rw [← hb] at h ⊢
  rw [hι.norm_apply]
  exact hτ.norm_le_of_tracial_eq hc (ι X) fun c => h τ hτ hc c

omit [Countable V] [NeZero n] in
/-- The algebras of disjoint volumes commute. -/
theorem commute_apply_apply {X Z : Finset V} (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hd : Disjoint X Z) (b : VolumeOp (fun _ => n) X) (z : VolumeOp (fun _ => n) Z) :
    Commute (ι X b) (ι Z z) :=
  hι.commute_of_mem_regionAlgebra (Finset.disjoint_coe.2 hd)
    (hι.apply_mem_regionAlgebra subset_rfl b) (hι.apply_mem_regionAlgebra subset_rfl z)

omit [Countable V] in
/-- A tracial state is a product over disjoint volumes. -/
theorem tracial_mul {X Z : Finset V} (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (hd : Disjoint X Z)
    {τ : A →ₗ[ℂ] ℂ} (hτ : IsState τ) (hc : ∀ x y, τ (x * y) = τ (y * x))
    (b : VolumeOp (fun _ => n) X) (z : VolumeOp (fun _ => n) Z) :
    τ (ι X b * ι Z z) = τ (ι X b) * τ (ι Z z) := by
  have hcomm := commute_apply_apply hι hd
  let f : VolumeOp (fun _ => n) X →ₗ[ℂ] ℂ :=
    τ.comp ((LinearMap.mulRight ℂ (ι Z z)).comp (ι X).toAlgHom.toLinearMap)
  have hf : ∀ b, f b = τ (ι X b * ι Z z) := fun b => rfl
  let g : VolumeOp (fun _ => n) X →ₗ[ℂ] ℂ := τ.comp (ι X).toAlgHom.toLinearMap
  have hg : ∀ b, g b = τ (ι X b) := fun b => rfl
  have h1 : f 1 = τ (ι Z z) := by rw [hf, map_one, one_mul]
  have h := trace_unique (f + (1 - f 1) • g)
    (by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hg, map_one, hτ.apply_one]
      ring)
    (fun a b => by
      have h2 : f (a * b) = f (b * a) := by
        rw [hf, hf, map_mul (ι X), map_mul (ι X), mul_assoc, hc, mul_assoc, ← (hcomm a z).eq,
          ← mul_assoc]
      have h3 : g (a * b) = g (b * a) := by rw [hg, hg, map_mul (ι X), map_mul (ι X), hc]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, h2, h3]) b
  rw [← tracial_apply_local hτ hc, LinearMap.add_apply, LinearMap.smul_apply, hf, hg, h1,
    smul_eq_mul] at h
  linear_combination h

omit [Countable V] in
/-- **The partial trace.** The trace expectation of a tensor product of operators is that of the
operators in the volume times the normalised traces of the others. -/
theorem isTraceExpectation_productOp (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {X Λ : Finset V}
    (h : X ⊆ Λ) (u : V → Matrix (Fin n) (Fin n) ℂ) :
    hι.IsTraceExpectation X (ι Λ (productOp fun x => u x))
      ((∏ x ∈ Λ \ X, (u x).trace / n) • ι X (productOp fun x => u x)) := by
  refine ⟨⟨_, map_smul (ι X) _ _⟩, fun τ hτ hc c => ?_⟩
  have hcomm := commute_apply_apply hι (Finset.disjoint_sdiff (s := X) (t := Λ)) c
    (productOp fun x => u x)
  have hZ : τ (ι (Λ \ X) (productOp fun x => u x)) = ∏ x ∈ Λ \ X, (u x).trace / n := by
    rw [tracial_apply_local hτ hc]
    simp only [opMatrix_productOp]
    rw [← Fintype.prod_sum fun (x : ↥(Λ \ X)) j => u x j j, Fintype.card_pi, Nat.cast_prod,
      ← Finset.prod_div_distrib, ← Finset.prod_coe_sort (Λ \ X) fun x => (u x).trace / n]
    simp only [Fintype.card_fin, Matrix.trace, Matrix.diag_apply]
  rw [productOp_eq_mul h Finset.sdiff_subset Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h),
    map_mul (ι Λ), hι.apply_includeOp, hι.apply_includeOp, mul_assoc, ← hcomm.eq, ← mul_assoc,
    ← map_mul (ι X), tracial_mul hι Finset.disjoint_sdiff hτ hc, hZ, smul_mul_assoc, map_smul,
    map_mul (ι X), smul_eq_mul, mul_comm]

end Expectation

section Plane

variable {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- **The norm of almost local elements** by the conditional expectations onto the squares. -/
theorem tailNorm_eq (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {E : ℕ → A →ₗ[ℂ] A}
    (hE : ∀ N : ℕ, IsConditionalExpectation ι
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N) (E N)) (f : ℝ → ℝ) (a : A) :
    hι.tailNorm f a = ENNReal.ofReal ‖a‖ +
      ⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal (‖a - E N a‖ / f N) := by
  rw [tailNorm]
  congr 1
  refine iSup_congr fun N => ?_
  simp only [isTraceExpectation_iff hι (hE N)]
  rw [iSup_comm]
  simp

/-- **The norm of almost local elements is a norm** on the elements where it is finite. -/
theorem tailNorm_isNorm (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (f : ℝ → ℝ) (a b : A) (z : ℂ) :
    hι.tailNorm f (a + b) ≤ hι.tailNorm f a + hι.tailNorm f b ∧
      hι.tailNorm f (z • a) = ENNReal.ofReal ‖z‖ * hι.tailNorm f a ∧
      (hι.tailNorm f a = 0 ↔ a = 0) := by
  choose E hE _ using fun N : ℕ => existsUnique_conditionalExpectation hι
    (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N)
  simp only [tailNorm_eq hι hE]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_add_add_comm]
    refine add_le_add ((ENNReal.ofReal_le_ofReal (norm_add_le a b)).trans ENNReal.ofReal_add_le)
      (iSup₂_le fun N hN => ?_)
    refine le_trans ?_ (add_le_add (le_iSup₂ (f := fun (N : ℕ) (_ : 1 ≤ N) =>
      ENNReal.ofReal (‖a - E N a‖ / f N)) N hN) (le_iSup₂ (f := fun (N : ℕ) (_ : 1 ≤ N) =>
      ENNReal.ofReal (‖b - E N b‖ / f N)) N hN))
    rcases le_or_gt (f N) 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h)]
      exact zero_le
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      rw [← add_div, map_add, add_sub_add_comm]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) h.le
  · simp only [map_smul, ← smul_sub, norm_smul, mul_div_assoc,
      ENNReal.ofReal_mul (norm_nonneg z), ENNReal.mul_iSup, mul_add]
  · refine ⟨fun h => ?_, fun h => by simp [h]⟩
    exact norm_le_zero_iff.1 (ENNReal.ofReal_eq_zero.1 (add_eq_zero.1 h).1)

end Plane

end Checks.Quantum
