import Canon.AlgebraicTopology.KTheory.Twisted.DonovanKaroubi
import Canon.Lemmas.Algebra.IdempotentTrace
import Canon.Lemmas.FurtherNotions.SphereSpectrum
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

open Matrix CategoryTheory Bundle KTheory PointedTopCat
open scoped Topology

noncomputable section

namespace DonovanKaroubiSanity

/-- The trivial real line bundle over a point. -/
abbrev line : EmbeddedBundle Unit Unit := .trivial Unit Unit

/-- The zero bundle `X × 0 ⊆ X × ℝ^ι`. -/
def zeroBundle (X : Type) [TopologicalSpace X] (ι : Type) [Fintype ι] : EmbeddedBundle X ι :=
  ⟨ContinuousMap.const X 0, fun _ => ⟨transpose_zero, IsIdempotentElem.zero⟩⟩

/-- A real vector fixed by `P x` lies, complexified, in `V_x ⊗ ℂ`. -/
lemma mem_complexFibre {X ι : Type} [TopologicalSpace X] [Fintype ι] {V : EmbeddedBundle X ι}
    {x : X} {w : ι → ℝ} (h : V.proj x *ᵥ w = w) : (fun i => (w i : ℂ)) ∈ complexFibre V x := by
  refine ⟨fun i => (w i : ℂ), funext fun i => ?_⟩
  have := congrFun h i
  simp only [mulVec, dotProduct] at this
  simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, this]

/-- The complexified fibre of a zero projection is zero. -/
lemma complexFibre_of_eq_zero {X ι : Type} [TopologicalSpace X] [Fintype ι]
    {V : EmbeddedBundle X ι} {x : X} (h : V.proj x = 0) : complexFibre V x = ⊥ := by
  simp [complexFibre, h]

/-- The generator `e = 1` of the fibre of the trivial line. -/
def e : complexFibre line () :=
  ⟨fun _ => ((1 : ℝ) : ℂ), mem_complexFibre (by rw [show line.proj () = 1 from rfl, one_mulVec])⟩

/-- `a = -a` forces `a = 0` over `ℂ`. -/
lemma eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℂ M] [NoZeroSMulDivisors ℂ M]
    {a : M} (h : a = -a) : a = 0 := by
  have h2 : (2 : ℂ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel a
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The square of a generator is `Σ sᵢ vᵢ²`. -/
lemma ι_sq {X ι : Type} [TopologicalSpace X] [Fintype ι] (V : EmbeddedBundle X ι) (s : ι → ℤˣ)
    (x : X) (v : complexFibre V x) : CliffordAlgebra.ι (cliffordForm V s x) v *
      CliffordAlgebra.ι (cliffordForm V s x) v =
      algebraMap ℂ _ (∑ i, ((s i : ℤ) : ℂ) * ((v : ι → ℂ) i * (v : ι → ℂ) i)) := by
  rw [CliffordAlgebra.ι_sq_scalar]; simp [cliffordForm]

/-- The action of `ι v` on `W_x` is Clifford multiplication `c(v) = Σ vᵢ γᵢ`. -/
lemma action_ι_val {X ι κ : Type} [TopologicalSpace X] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : EmbeddedBundle X ι} {s : ι → ℤˣ} (E : CliffordModuleBundle V s κ) (x : X)
    (v : complexFibre V x) (z : LinearMap.range (E.W x).mulVecLin) :
    ((E.action x (CliffordAlgebra.ι _ v) z : _) : κ → ℂ) = cliffordMul (E.γ x) v *ᵥ z := by
  simp only [CliffordModuleBundle.action]; rw [CliffordAlgebra.lift_ι_apply]; rfl

/-- In `τ_ℝ` the generator squares to `-1` (`v² = -|v|²`). -/
theorem donovanKaroubi_line_sq :
    (CliffordAlgebra.ι _ e * CliffordAlgebra.ι _ e : line.cliffordAlgebra ()) = -1 := by
  rw [ι_sq]; simp [e]

/-- The twisting of the trivial line over a point is not trivial: `Cl₁` is not Morita trivial. -/
theorem not_isTwistingTrivial_line : ¬ line.HasMoritaTrivialization := by
  rintro ⟨n, E, hE⟩
  set Q := cliffordForm line (fun _ => (-1 : ℤˣ)) ()
  have hCl : (1 : CliffordAlgebra Q) ≠ 0 := by
    intro h
    let f : complexFibre line () →ₗ[ℂ] ℂ :=
      Complex.I • (LinearMap.proj () ∘ₗ (complexFibre line ()).subtype)
    have hf : ∀ v, f v * f v = algebraMap ℂ ℂ (Q v) := fun v => by
      simp only [f, Q, cliffordForm, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Submodule.subtype_apply, QuadraticMap.comp_apply,
        QuadraticMap.weightedSumSquares_apply, Finset.univ_unique, Finset.sum_singleton,
        smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, PUnit.default_eq_unit,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linear_combination ((v : Unit → ℂ) () * (v : Unit → ℂ) ()) * Complex.I_sq
    simpa using congrArg (CliffordAlgebra.lift Q ⟨f, hf⟩) h
  have hcomm : ∀ c : CliffordAlgebra Q,
      c * CliffordAlgebra.ι Q e = CliffordAlgebra.ι Q e * c := by
    intro c
    induction c using CliffordAlgebra.induction with
    | algebraMap r => exact Algebra.commutes r _
    | ι v =>
      have hv : v = (v : Unit → ℂ) () • e := Subtype.ext (funext fun u => by simp [e])
      rw [hv, map_smul, smul_mul_assoc, mul_smul_comm]
    | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  set F := LinearMap.range (E.W ()).mulVecLin
  let εF : Module.End ℂ F := E.ε.mulVecLin.restrict fun z ⟨u, hu⟩ =>
    ⟨E.ε *ᵥ u, by rw [← hu]; simp only [mulVecLin_apply, mulVec_mulVec, E.W_ε]⟩
  obtain ⟨c, hc⟩ := (hE ()).2 εF
  set G := E.γ () ()
  have hact : ∀ z : F, ((E.action () (CliffordAlgebra.ι Q e) z : F) : Fin n → ℂ) = G *ᵥ z := by
    intro z; rw [action_ι_val]; simp [cliffordMul, G, e]
  have h1 : ∀ z : F, E.ε *ᵥ (G *ᵥ (z : Fin n → ℂ)) = G *ᵥ (E.ε *ᵥ z) := by
    intro z
    have := congrArg (fun φ => ((φ z : F) : Fin n → ℂ)) (congrArg (E.action ()) (hcomm c))
    simp only [map_mul, hc, Module.End.mul_apply] at this
    rw [hact] at this
    simpa [εF, hact] using this
  have h2 : ∀ z : F, G *ᵥ (z : Fin n → ℂ) = 0 := by
    intro z
    have ha : G *ᵥ (E.ε *ᵥ (z : Fin n → ℂ)) = -(E.ε *ᵥ (G *ᵥ z)) := by
      rw [mulVec_mulVec, E.γ_ε, neg_mulVec, ← mulVec_mulVec]
    have h0 : E.ε *ᵥ (G *ᵥ (z : Fin n → ℂ)) = 0 := by
      exact eq_zero_of_eq_neg ((h1 z).trans ha)
    rw [← one_mulVec (G *ᵥ _), ← E.ε_sq, ← mulVec_mulVec, h0, mulVec_zero]
  have h3 : ∀ z : F, (z : Fin n → ℂ) = 0 := by
    rintro ⟨z, u, rfl⟩
    have hq := E.clifford () e e.2
    have hce : cliffordMul (E.γ ()) (e : Unit → ℂ) = G := by simp [cliffordMul, e, G]
    rw [hce] at hq
    have hz := congrArg (· *ᵥ u) hq
    simp only [← mulVec_mulVec, smul_mulVec] at hz
    have hG := h2 ⟨_, u, rfl⟩
    simp only [mulVecLin_apply] at hG hz ⊢
    rw [hG, mulVec_zero] at hz
    simpa [e] using hz.symm
  have hsub : Subsingleton F := ⟨fun a b => Subtype.ext ((h3 a).trans (h3 b).symm)⟩
  exact hCl ((hE ()).1 (Subsingleton.elim _ _))

/-- Over the empty space every Donovan–Karoubi twisting is trivial (by the zero bundle). -/
theorem isTwistingTrivial_of_isEmpty {X ι : Type} [TopologicalSpace X] [IsEmpty X] [Fintype ι]
    (V : EmbeddedBundle X ι) : V.HasMoritaTrivialization :=
  ⟨0, { W := 0, W_idem := fun _ => IsIdempotentElem.zero, ε := 1, ε_sq := one_mul 1,
        W_ε := fun x => isEmptyElim x, γ := 0, γ_W := fun x => isEmptyElim x,
        γ_ε := fun x => isEmptyElim x, clifford := fun x => isEmptyElim x },
    fun x => isEmptyElim x⟩

/-- `ℂ^{1|0}` with zero Clifford multiplication, over a bundle whose fibres vanish. -/
def unitTB {X ι : Type} [TopologicalSpace X] [Fintype ι] (V : EmbeddedBundle X ι) (s : ι → ℤˣ)
    (hV : ∀ x, complexFibre V x = ⊥) : CliffordModuleBundle V s (Fin 1) where
  W := ContinuousMap.const X 1
  W_idem _ := IsIdempotentElem.one
  ε := 1
  ε_sq := one_mul 1
  W_ε _ := by simp
  γ := ContinuousMap.const X 0
  γ_W _ _ := by simp
  γ_ε _ _ := by simp
  clifford x v hv := by
    rw [hV x, Submodule.mem_bot] at hv
    subst hv
    simp [cliffordMul]

/-- If `V_x ⊗ ℂ = 0` and `W_x = ℂ`, then `Cl(0) = ℂ → End(ℂ)` is bijective. -/
theorem action_bijective_of_bot {X ι : Type} [TopologicalSpace X] [Fintype ι]
    {V : EmbeddedBundle X ι} {s : ι → ℤˣ} (E : CliffordModuleBundle V s (Fin 1)) (x : X)
    (hW : E.W x = 1) (hV : complexFibre V x = ⊥) : Function.Bijective (E.action x) := by
  have hM : ∀ m : complexFibre V x, m = 0 := fun m =>
    Subtype.ext ((Submodule.mem_bot ℂ).1 (hV ▸ m.2))
  have hA : ∀ a : CliffordAlgebra (cliffordForm V s x), ∃ c : ℂ, a = algebraMap ℂ _ c := by
    intro a
    induction a using CliffordAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι m => exact ⟨0, by rw [hM m, map_zero, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      exact ⟨c * d, by rw [map_mul]⟩
    | add a b ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      exact ⟨c + d, by rw [map_add]⟩
  have hmem : (fun _ => (1 : ℂ)) ∈ LinearMap.range (E.W x).mulVecLin :=
    ⟨fun _ => 1, by rw [Matrix.mulVecLin_apply, hW, Matrix.one_mulVec]⟩
  let w0 : LinearMap.range (E.W x).mulVecLin := ⟨fun _ => 1, hmem⟩
  have hu : ∀ u : LinearMap.range (E.W x).mulVecLin, u = (u : Fin 1 → ℂ) 0 • w0 := by
    intro u
    apply Subtype.ext
    funext i
    fin_cases i
    simp [w0]
  constructor
  · intro a b hab
    obtain ⟨c, rfl⟩ := hA a
    obtain ⟨d, rfl⟩ := hA b
    rw [AlgHom.commutes, AlgHom.commutes] at hab
    have h := congrArg (fun u : LinearMap.range (E.W x).mulVecLin => (u : Fin 1 → ℂ) 0)
      (LinearMap.congr_fun hab w0)
    simp [w0, Module.algebraMap_end_apply] at h
    rw [h]
  · intro f
    refine ⟨algebraMap ℂ _ ((f w0 : Fin 1 → ℂ) 0), ?_⟩
    rw [AlgHom.commutes]
    refine LinearMap.ext fun u => ?_
    rw [Module.algebraMap_end_apply]
    calc ((f w0 : Fin 1 → ℂ) 0) • u
        = (f w0 : Fin 1 → ℂ) 0 • ((u : Fin 1 → ℂ) 0 • w0) := by rw [← hu u]
      _ = (u : Fin 1 → ℂ) 0 • ((f w0 : Fin 1 → ℂ) 0 • w0) := smul_comm _ _ _
      _ = (u : Fin 1 → ℂ) 0 • f w0 := by rw [← hu (f w0)]
      _ = f ((u : Fin 1 → ℂ) 0 • w0) := (map_smul f _ _).symm
      _ = f u := by rw [← hu u]

lemma unitTB_isMoritaTrivialization {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (V : EmbeddedBundle X ι) (s : ι → ℤˣ) (hV : ∀ x, complexFibre V x = ⊥) :
    (unitTB V s hV).IsMoritaTrivialization :=
  fun x => action_bijective_of_bot _ x rfl (hV x)

/-- Degenerate: the twisting of the zero bundle is trivial, over any `X`. -/
theorem zeroBundle_isTwistingTrivial (X : Type) [TopologicalSpace X] (ι : Type) [Fintype ι] :
    (zeroBundle X ι).HasMoritaTrivialization :=
  have hV : ∀ x, complexFibre (zeroBundle X ι) x = ⊥ := fun _ => complexFibre_of_eq_zero rfl
  ⟨1, unitTB _ _ hV, unitTB_isMoritaTrivialization _ _ hV⟩

/-- The Clifford generator `γ = [[0, i], [i, 0]]` on `ℂ^{1|1}`. -/
def spinorGamma : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

/-- The grading `diag(1, -1)` of `ℂ^{1|1}`. -/
def spinorGrading : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma spinorGamma_sq : spinorGamma * spinorGamma = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinorGamma, Matrix.mul_apply, Fin.sum_univ_two]

lemma spinorGrading_sq : spinorGrading * spinorGrading = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinorGrading, Matrix.mul_apply, Fin.sum_univ_two]

/-- `ℂ^{1|1}` with `e ↦ γ` is a `τ_ℝ`-twisted bundle over a point. -/
def spinorLine : CliffordModuleBundle line (fun _ => -1) (Fin 2) where
  W := ContinuousMap.const _ 1
  W_idem _ := IsIdempotentElem.one
  ε := spinorGrading
  ε_sq := spinorGrading_sq
  W_ε _ := by simp
  γ := ContinuousMap.const _ fun _ => spinorGamma
  γ_W _ _ := by simp
  γ_ε _ _ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinorGamma, spinorGrading, Matrix.mul_apply, Fin.sum_univ_two]
  clifford _ v _ := by
    simp [cliffordMul, smul_smul, spinorGamma_sq]

/-- A `τ_ℝ`-twisted bundle exists over a point: `ℂ^{1|1}` with `γ = [[0, i], [i, 0]]`. -/
theorem nonempty_twistedBundle_line : Nonempty (CliffordModuleBundle line (fun _ => -1) (Fin 2)) :=
  ⟨spinorLine⟩

/-- On `ℂ^{1|1}` the generator `e` acts as the matrix `γ` (the action extends `c`). -/
theorem spinorLine_action_ι (z : LinearMap.range (spinorLine.W ()).mulVecLin) :
    ((spinorLine.action () (CliffordAlgebra.ι _ e) z : _) : Fin 2 → ℂ) = spinorGamma *ᵥ z := by
  rw [action_ι_val]
  simp [cliffordMul, spinorLine, e]

/-- A purely even `τ_ℝ`-twisted bundle over a point is zero: Clifford multiplication is odd. -/
theorem W_eq_zero_of_even {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : CliffordModuleBundle line (fun _ => -1) κ) (hε : E.ε = 1) : E.W () = 0 := by
  have hγ : E.γ () () = 0 := by
    have := E.γ_ε () (); rw [hε, mul_one, one_mul] at this
    ext i j; exact eq_zero_of_eq_neg (by simpa using congrFun (congrFun this i) j)
  have hq := E.clifford () e e.2
  simp [cliffordMul, hγ, e] at hq
  exact hq

/-- Degenerate: the zero bundle `W = 0` is a twisted bundle for every `V` and signs `s`. -/
theorem nonempty_zero_twistedBundle {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (V : EmbeddedBundle X ι) (s : ι → ℤˣ) :
    ∃ E : CliffordModuleBundle V s (Fin 1), ∀ x, E.W x = 0 :=
  ⟨{ W := 0, W_idem := fun _ => IsIdempotentElem.zero, ε := 1, ε_sq := one_mul 1,
     W_ε := fun _ => by simp, γ := 0, γ_W := fun _ _ => by simp, γ_ε := fun _ _ => by simp,
     clifford := fun _ _ _ => by simp }, fun _ => rfl⟩

/-- Inside `X × ℂ¹` a twisted bundle is zero or the whole line at each point. -/
theorem W_eq_zero_or_one {X ι : Type} [TopologicalSpace X] [Fintype ι] {V : EmbeddedBundle X ι}
    {s : ι → ℤˣ} (E : CliffordModuleBundle V s (Fin 1)) (x : X) : E.W x = 0 ∨ E.W x = 1 := by
  have h : E.W x 0 0 * E.W x 0 0 = E.W x 0 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (E.W_idem x).eq 0) 0
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h with h | h
  · exact .inl (by ext i j; fin_cases i; fin_cases j; simpa using h)
  · exact .inr (by ext i j; fin_cases i; fin_cases j; simpa using h)

/-- `(a A + b B)² = (σ₁ a² + σ₂ b²) 1` when `A² = σ₁`, `B² = σ₂` and `A`, `B` anticommute. -/
lemma sq_add_smul {A B : Matrix (Fin 2) (Fin 2) ℂ} {σ₁ σ₂ : ℂ} (hA : A * A = σ₁ • 1)
    (hB : B * B = σ₂ • 1) (hAB : A * B + B * A = 0) (a b : ℂ) :
    (a • A + b • B) * (a • A + b • B) = (σ₁ * (a * a) + σ₂ * (b * b)) • 1 := by
  have h : (b * a) • (B * A) = -((a * b) • (A * B)) := eq_neg_of_add_eq_zero_right (by
    rw [mul_comm b a, ← smul_add, hAB, smul_zero])
  simp only [add_mul, mul_add, smul_mul_smul_comm, hA, hB, smul_smul]
  rw [h, add_assoc, neg_add_cancel_left, ← add_smul]
  congr 1; ring

/-- If `e₁, e₂` span `V_x ⊗ ℂ` and are `Q`-orthogonal, and `1, c(e₁), c(e₂), c(e₁)c(e₂)` form a
basis of `M₂(ℂ)`, then `Cl(V_x ⊗ ℂ) → End(ℂ²)` is bijective. -/
theorem action_bijective_of_basis {X ι : Type} [TopologicalSpace X] [Fintype ι]
    {V : EmbeddedBundle X ι} {s : ι → ℤˣ} (E : CliffordModuleBundle V s (Fin 2)) (x : X)
    (hW : E.W x = 1)
    (e₁ e₂ : complexFibre V x) (hspan : ∀ v : complexFibre V x, ∃ a b : ℂ, v = a • e₁ + b • e₂)
    (h₁₂ : QuadraticMap.polar (cliffordForm V s x) e₁ e₂ = 0)
    (hind : ∀ c₀ c₁ c₂ c₃ : ℂ, c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₁ • cliffordMul (E.γ x) e₁ +
      c₂ • cliffordMul (E.γ x) e₂ + c₃ • (cliffordMul (E.γ x) e₁ * cliffordMul (E.γ x) e₂) = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0)
    (hgen : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, ∃ c₀ c₁ c₂ c₃ : ℂ, c₀ • 1 +
      c₁ • cliffordMul (E.γ x) e₁ + c₂ • cliffordMul (E.γ x) e₂ +
      c₃ • (cliffordMul (E.γ x) e₁ * cliffordMul (E.γ x) e₂) = N) :
    Function.Bijective (E.action x) := by
  let Q := cliffordForm V s x
  set x₁ := CliffordAlgebra.ι (cliffordForm V s x) e₁
  set x₂ := CliffordAlgebra.ι (cliffordForm V s x) e₂
  let S : Submodule ℂ (CliffordAlgebra Q) := Submodule.span ℂ (Set.range ![1, x₁, x₂, x₁ * x₂])
  have g0 : (1 : CliffordAlgebra Q) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have g1 : x₁ ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have g2 : x₂ ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have g3 : x₁ * x₂ ∈ S := Submodule.subset_span ⟨3, rfl⟩
  have alg : ∀ r : ℂ, algebraMap ℂ (CliffordAlgebra Q) r ∈ S := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem _ g0
  have r1 : x₁ * x₁ = algebraMap ℂ _ (Q e₁) := CliffordAlgebra.ι_sq_scalar _ e₁
  have r2 : x₂ * x₂ = algebraMap ℂ _ (Q e₂) := CliffordAlgebra.ι_sq_scalar _ e₂
  have r3 : x₂ * x₁ = -(x₁ * x₂) := eq_neg_of_add_eq_zero_right
    ((CliffordAlgebra.ι_mul_ι_add_swap e₁ e₂).trans (by rw [h₁₂, map_zero]))
  have hmul : ∀ y ∈ S, x₁ * y ∈ S ∧ x₂ * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      fin_cases k
      · exact ⟨by simpa using g1, by simpa using g2⟩
      · refine ⟨?_, ?_⟩
        · show x₁ * x₁ ∈ S; rw [r1]; exact alg _
        · show x₂ * x₁ ∈ S; rw [r3]; exact S.neg_mem g3
      · refine ⟨g3, ?_⟩
        show x₂ * x₂ ∈ S; rw [r2]; exact alg _
      · refine ⟨?_, ?_⟩
        · show x₁ * (x₁ * x₂) ∈ S
          rw [← mul_assoc, r1, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          exact S.smul_mem _ g2
        · show x₂ * (x₁ * x₂) ∈ S
          rw [← mul_assoc, r3, neg_mul, mul_assoc, r2, Algebra.algebraMap_eq_smul_one,
            mul_smul_comm, mul_one]
          exact S.neg_mem (S.smul_mem _ g1)
    | zero => simp only [mul_zero]; exact ⟨S.zero_mem, S.zero_mem⟩
    | add y z _ _ hy hz =>
      simp only [mul_add]; exact ⟨S.add_mem hy.1 hz.1, S.add_mem hy.2 hz.2⟩
    | smul c y _ hy =>
      simp only [mul_smul_comm]; exact ⟨S.smul_mem c hy.1, S.smul_mem c hy.2⟩
  have hS : ∀ a, a ∈ S := fun a => by
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r => exact alg r
    | add a b ha hb => exact S.add_mem ha hb
    | ι_mul y m hy =>
      obtain ⟨α, β, rfl⟩ := hspan m
      rw [map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc]
      exact S.add_mem (S.smul_mem _ (hmul y hy).1) (S.smul_mem _ (hmul y hy).2)
  have hdec : ∀ a, ∃ c₀ c₁ c₂ c₃ : ℂ, a = c₀ • 1 + c₁ • x₁ + c₂ • x₂ + c₃ • (x₁ * x₂) := by
    intro a
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hS a)
    exact ⟨c 0, c 1, c 2, c 3, by rw [← hc]; simp [Fin.sum_univ_four]⟩
  have hact : ∀ (c₀ c₁ c₂ c₃ : ℂ) (z : LinearMap.range (E.W x).mulVecLin),
      ((E.action x (c₀ • 1 + c₁ • x₁ + c₂ • x₂ + c₃ • (x₁ * x₂)) z : _) : Fin 2 → ℂ) =
        (c₀ • 1 + c₁ • cliffordMul (E.γ x) e₁ + c₂ • cliffordMul (E.γ x) e₂ +
          c₃ • (cliffordMul (E.γ x) e₁ * cliffordMul (E.γ x) e₂)) *ᵥ z := by
    intro c₀ c₁ c₂ c₃ z
    simp only [x₁, x₂, map_add, map_smul, map_one, map_mul, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply, Submodule.coe_add,
      Submodule.coe_smul, add_mulVec, smul_mulVec, one_mulVec, action_ι_val, mulVec_mulVec]
  have hmem : ∀ j : Fin 2, (Pi.single j 1 : Fin 2 → ℂ) ∈ LinearMap.range (E.W x).mulVecLin :=
    fun j => ⟨Pi.single j 1, by rw [mulVecLin_apply, hW, one_mulVec]⟩
  constructor
  · refine (injective_iff_map_eq_zero (E.action x)).2 fun a ha => ?_
    obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := hdec a
    obtain ⟨h0, h1, h2, h3⟩ := hind c₀ c₁ c₂ c₃ (by
      ext i j
      have := hact c₀ c₁ c₂ c₃ ⟨_, hmem j⟩
      rw [ha] at this
      simpa [Matrix.mulVec_single_one] using (congrFun this i).symm)
    simp [h0, h1, h2, h3]
  · intro f
    let b : Fin 2 → LinearMap.range (E.W x).mulVecLin := fun j => ⟨_, hmem j⟩
    obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := hgen (Matrix.of fun i j => ((f (b j) : _) : Fin 2 → ℂ) i)
    refine ⟨c₀ • 1 + c₁ • x₁ + c₂ • x₂ + c₃ • (x₁ * x₂), LinearMap.ext fun z => Subtype.ext ?_⟩
    rw [hact, hc]
    have hz : z = ∑ j, (z : Fin 2 → ℂ) j • b j := by
      apply Subtype.ext; funext i
      fin_cases i <;> simp [b, Fin.sum_univ_two]
    conv_rhs => rw [hz]
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- The second Clifford generator `[[0, 1], [-1, 0]]` for `Cl(ℝ², -|v|²)`. -/
def gammaB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The generator `(1, 0)` or `(0, 1)` of a rank-two fibre `ℝ^{α ⊕ β}`, `α`, `β` singletons. -/
def basisVec {α β : Type} (left : Bool) : α ⊕ β → ℝ :=
  Sum.elim (fun _ => if left then 1 else 0) fun _ => if left then 0 else 1

/-- `ℝ ⊕ ℝ` over a point. -/
abbrev lineSumLine : EmbeddedBundle Unit (Unit ⊕ Unit) := line.sum line

lemma lineSumLine_proj : lineSumLine.proj () = 1 := by
  simp [EmbeddedBundle.sum, EmbeddedBundle.trivial]

/-- The generators of the fibre of `ℝ ⊕ ℝ`. -/
def f₁ : complexFibre lineSumLine () :=
  ⟨_, mem_complexFibre (w := basisVec true) (by rw [lineSumLine_proj, one_mulVec])⟩

/-- The generators of the fibre of `ℝ ⊕ ℝ`. -/
def f₂ : complexFibre lineSumLine () :=
  ⟨_, mem_complexFibre (w := basisVec false) (by rw [lineSumLine_proj, one_mulVec])⟩

/-- `ℂ^{1|1}` as a graded `Cl(ℝ², -|v|²)`-module, `γ₁ = [[0, i], [i, 0]]`,
`γ₂ = [[0, 1], [-1, 0]]`. -/
def twoSpinor : CliffordModuleBundle lineSumLine (fun _ => -1) (Fin 2) where
  W := ContinuousMap.const _ 1
  W_idem _ := IsIdempotentElem.one
  ε := spinorGrading
  ε_sq := spinorGrading_sq
  W_ε _ := by simp
  γ := ContinuousMap.const _ (Sum.elim (fun _ => spinorGamma) fun _ => gammaB)
  γ_W _ _ := by simp
  γ_ε _ i := by
    rcases i with _ | _ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [spinorGamma, gammaB, spinorGrading, Matrix.mul_apply, Fin.sum_univ_two]
  clifford _ v _ := by
    have hA : spinorGamma * spinorGamma = (-1 : ℂ) • 1 := by rw [spinorGamma_sq, neg_one_smul]
    have hB : gammaB * gammaB = (-1 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gammaB, Matrix.mul_apply, Fin.sum_univ_two]
    have hAB : spinorGamma * gammaB + gammaB * spinorGamma = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [spinorGamma, gammaB, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [ContinuousMap.const_apply, mul_one, cliffordMul, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr]
    rw [sq_add_smul hA hB hAB]
    simp [QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type] <;> ring

/-- `τ_{ℝ²}` is trivial over a point: `ℂ^{1|1}` is a Morita trivialization of `Cl₂`. -/
theorem isTwistingTrivial_lineSumLine : lineSumLine.HasMoritaTrivialization := by
  refine ⟨2, twoSpinor, fun x => ?_⟩
  have h₁ : cliffordMul (twoSpinor.γ ()) f₁ = spinorGamma := by
    simp [cliffordMul, twoSpinor, f₁, basisVec, Fintype.sum_sum_type]
  have h₂ : cliffordMul (twoSpinor.γ ()) f₂ = gammaB := by
    simp [cliffordMul, twoSpinor, f₂, basisVec, Fintype.sum_sum_type]
  refine action_bijective_of_basis twoSpinor () rfl f₁ f₂ (fun v =>
    ⟨(v : Unit ⊕ Unit → ℂ) (Sum.inl ()), (v : Unit ⊕ Unit → ℂ) (Sum.inr ()),
      Subtype.ext (funext fun k => by rcases k with ⟨⟩ | ⟨⟩ <;> simp [f₁, f₂, basisVec])⟩)
    ?_ ?_ ?_
  · simp [QuadraticMap.polar, cliffordForm, f₁, f₂, basisVec, Fintype.sum_sum_type]
  · intro c₀ c₁ c₂ c₃ h
    rw [h₁, h₂] at h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [spinorGamma, gammaB, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    have hc₁ : c₁ * Complex.I = 0 := by linear_combination (h01 + h10) / 2
    have hc₃ : c₃ * Complex.I = 0 := by linear_combination (h11 - h00) / 2
    refine ⟨by linear_combination (h00 + h11) / 2,
      (mul_eq_zero.1 hc₁).resolve_right Complex.I_ne_zero, by linear_combination (h01 - h10) / 2,
      (mul_eq_zero.1 hc₃).resolve_right Complex.I_ne_zero⟩
  · intro N
    rw [h₁, h₂]
    refine ⟨(N 0 0 + N 1 1) / 2, -(Complex.I / 2) * (N 0 1 + N 1 0), (N 0 1 - N 1 0) / 2,
      Complex.I / 2 * (N 0 0 - N 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinorGamma, gammaB, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination (-(N 0 0 - N 1 1) / 2) * Complex.I_sq
      | linear_combination ((N 0 0 - N 1 1) / 2) * Complex.I_sq
      | linear_combination (-(N 0 1 + N 1 0) / 2) * Complex.I_sq
      | linear_combination ((N 0 1 + N 1 0) / 2) * Complex.I_sq

/-- In any model of `Pic^g K` the twisting of the trivial line over a point is not null. -/
theorem PicardModel.twist_line_not_null (Pic : PicardModel) :
    ¬ (Pic.twist line).Homotopic (.const Unit (zeroSpace Pic.spectrum).pt) :=
  fun h => not_isTwistingTrivial_line ((Pic.twist_null_iff line).1 h)

/-- Degenerate: the twist of the zero bundle is null, over every compact Hausdorff `M`. -/
theorem PicardModel.twist_zeroBundle_null (Pic : PicardModel) (M : Type) [TopologicalSpace M]
    [CompactSpace M] [T2Space M] (ι : Type) [Fintype ι] :
    (Pic.twist (zeroBundle M ι)).Homotopic (.const M (zeroSpace Pic.spectrum).pt) :=
  (Pic.twist_null_iff _).2 (zeroBundle_isTwistingTrivial M ι)

/-- `twist_add` on `ℝ ⊕ ℝ` over a point: the loop product of `twist ℝ` with itself is null
(`τ_{ℝ²}` is trivial, `Cl₂ ≅ M₂(ℂ)`), while `twist ℝ` is not: `[twist ℝ]` has order two. -/
theorem PicardModel.loopMul_twist_line_null (Pic : PicardModel) :
    ((loopMul Pic.spectrum).comp ((Pic.twist line).prodMk (Pic.twist line))).Homotopic
        (.const Unit (zeroSpace Pic.spectrum).pt) ∧
      ¬ (Pic.twist line).Homotopic (.const Unit (zeroSpace Pic.spectrum).pt) :=
  ⟨(Pic.twist_add line line).symm.trans ((Pic.twist_null_iff _).2 isTwistingTrivial_lineSumLine),
    PicardModel.twist_line_not_null Pic⟩

section LoopMul

open unitInterval

/-- Reparametrisation `t ↦ min 1 ((2 - s) t)`: at `s = 0` that of `γ ⬝ refl`, at `s = 1` the
identity. -/
def transReflParam (p : I × I) : I := Set.projIcc 0 1 zero_le_one ((2 - p.1) * p.2)

lemma continuous_transReflParam : Continuous transReflParam :=
  continuous_projIcc.comp (by fun_prop)

/-- Reparametrisation `t ↦ max 0 (1 - (2 - s)(1 - t))`: at `s = 0` that of `refl ⬝ γ`, at
`s = 1` the identity. -/
def reflTransParam (p : I × I) : I := Set.projIcc 0 1 zero_le_one (1 - (2 - p.1) * (1 - p.2))

lemma continuous_reflTransParam : Continuous reflTransParam :=
  continuous_projIcc.comp (by fun_prop)

/-- A continuous family `ρ_s` of reparametrisations fixing `0` and `1`, applied to every loop:
a homotopy from `γ ↦ γ ∘ ρ₀` to `γ ↦ γ ∘ ρ₁` on the loop space. -/
def reparamHomotopy {Z : Type} [TopologicalSpace Z] {z : Z} (ρ : I × I → I) (hρ : Continuous ρ)
    (h₀ : ∀ s, ρ (s, 0) = 0) (h₁ : ∀ s, ρ (s, 1) = 1) :
    C(I × Path z z, Path z z) where
  toFun p := p.2.reparam (fun t => ρ (p.1, t)) (hρ.comp (by fun_prop)) (h₀ _) (h₁ _)
  continuous_toFun := Path.continuous_uncurry_iff.1 <|
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (hρ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

lemma reparam_transReflParam_zero {Z : Type} [TopologicalSpace Z] {z : Z} (γ : Path z z) :
    γ.reparam (fun t => transReflParam (0, t)) (continuous_transReflParam.comp (by fun_prop))
      (by simp [transReflParam]) (by simp [transReflParam]) = γ.trans (Path.refl z) := by
  ext t
  simp only [Path.coe_reparam, Function.comp_apply, Path.trans_apply, Path.refl_apply,
    transReflParam, Set.Icc.coe_zero, sub_zero]
  split_ifs with h
  · congr 1
    rw [Set.projIcc_of_mem _ ⟨by nlinarith [t.2.1], by linarith⟩]
  · rw [Set.projIcc_of_right_le _ (by linarith)]
    exact γ.target

lemma reparam_transReflParam_one {Z : Type} [TopologicalSpace Z] {z : Z} (γ : Path z z) :
    γ.reparam (fun t => transReflParam (1, t)) (continuous_transReflParam.comp (by fun_prop))
      (by simp [transReflParam]) (by norm_num [transReflParam]) = γ := by
  ext t
  norm_num [transReflParam]

lemma reparam_reflTransParam_zero {Z : Type} [TopologicalSpace Z] {z : Z} (γ : Path z z) :
    γ.reparam (fun t => reflTransParam (0, t)) (continuous_reflTransParam.comp (by fun_prop))
      (by norm_num [reflTransParam]) (by simp [reflTransParam]) = (Path.refl z).trans γ := by
  ext t
  simp only [Path.coe_reparam, Function.comp_apply, Path.trans_apply, Path.refl_apply,
    reflTransParam, Set.Icc.coe_zero, sub_zero]
  split_ifs with h
  · rw [Set.projIcc_of_le_left _ (by linarith)]
    exact γ.source
  · congr 1
    rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith [t.2.2]⟩]
    exact Subtype.ext (by simp only; ring)

lemma reparam_reflTransParam_one {Z : Type} [TopologicalSpace Z] {z : Z} (γ : Path z z) :
    γ.reparam (fun t => reflTransParam (1, t)) (continuous_reflTransParam.comp (by fun_prop))
      (by norm_num [reflTransParam]) (by simp [reflTransParam]) = γ := by
  ext t
  norm_num [reflTransParam]

/-- The basepoint of `Y₀` goes to the constant loop under `Y₀ ≅ ΩY₁`. -/
lemma iso_hom_pt (Y : LoopSequence.{0} ⊤) :
    ((Y.iso 0 le_top).hom.right.hom :
      C((zeroSpace Y).right, Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt))
      (zeroSpace Y).pt = Path.refl _ :=
  ConcreteCategory.congr_hom (Under.w (Y.iso 0 le_top).hom) PUnit.unit

/-- `Y₀ → ΩY₁ → Y₀` is the identity. -/
lemma iso_inv_hom_apply (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) :
    ((Y.iso 0 le_top).inv.right.hom :
      C(Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt, (zeroSpace Y).right))
      ((Y.iso 0 le_top).hom.right.hom a) = a :=
  ConcreteCategory.congr_hom (congrArg CommaMorphism.right (Y.iso 0 le_top).hom_inv_id) a

/-- Right unit law of the loop product, up to homotopy: `μ(a, *) ≃ a`. -/
theorem loopMul_unit_right (Y : LoopSequence.{0} ⊤) :
    ((loopMul Y).comp ((ContinuousMap.id _).prodMk (.const _ (zeroSpace Y).pt))).Homotopic
      (ContinuousMap.id _) := by
  let e := Y.iso 0 le_top
  let f : C((zeroSpace Y).right, Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt) :=
    e.hom.right.hom
  let g : C(Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt, (zeroSpace Y).right) :=
    e.inv.right.hom
  let H := reparamHomotopy (z := (Y.obj ⟨1, le_top⟩).pt) transReflParam
    continuous_transReflParam (fun _ => by simp [transReflParam])
    (fun s => by norm_num [transReflParam]; linarith [s.2.2])
  refine ⟨⟨g.comp (H.comp ((ContinuousMap.id I).prodMap f)),
    fun a => ?_, fun a => ?_⟩⟩
  · show g (H (0, f a)) = g ((f a).trans (f (zeroSpace Y).pt))
    exact congrArg g ((reparam_transReflParam_zero _).trans
      (congrArg (fun q => (f a).trans q) (iso_hom_pt Y).symm))
  · show g (H (1, f a)) = a
    exact (congrArg _ (reparam_transReflParam_one _)).trans (iso_inv_hom_apply Y a)

/-- Left unit law of the loop product, up to homotopy: `μ(*, a) ≃ a`. -/
theorem loopMul_unit_left (Y : LoopSequence.{0} ⊤) :
    ((loopMul Y).comp ((ContinuousMap.const _ (zeroSpace Y).pt).prodMk (.id _))).Homotopic
      (ContinuousMap.id _) := by
  let e := Y.iso 0 le_top
  let f : C((zeroSpace Y).right, Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt) :=
    e.hom.right.hom
  let g : C(Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt, (zeroSpace Y).right) :=
    e.inv.right.hom
  let H := reparamHomotopy (z := (Y.obj ⟨1, le_top⟩).pt) reflTransParam
    continuous_reflTransParam (fun s => by norm_num [reflTransParam]; linarith [s.2.2])
    (fun _ => by simp [reflTransParam])
  refine ⟨⟨g.comp (H.comp ((ContinuousMap.id I).prodMap f)),
    fun a => ?_, fun a => ?_⟩⟩
  · show g (H (0, f a)) = g ((f (zeroSpace Y).pt).trans (f a))
    exact congrArg g ((reparam_reflTransParam_zero _).trans
      (congrArg (fun q => q.trans (f a)) (iso_hom_pt Y).symm))
  · show g (H (1, f a)) = a
    exact (congrArg _ (reparam_reflTransParam_one _)).trans (iso_inv_hom_apply Y a)

/-- π₀ form of the unit laws: `μ(a, *)` and `μ(*, a)` lie in the path component of `a`. -/
theorem loopMul_unit_joined (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) :
    Joined (loopMul Y (a, (zeroSpace Y).pt)) a ∧ Joined (loopMul Y ((zeroSpace Y).pt, a)) a :=
  ⟨⟨(loopMul_unit_right Y).some.evalAt a⟩, ⟨(loopMul_unit_left Y).some.evalAt a⟩⟩

/-- The infinite loop sequence of the spheres. -/
abbrev spheres : LoopSequence.{0} ⊤ := MetricSpectrum.sphereSpectrum.loopSequence

/-- **The zeroth space of an Ω-spectrum need not be path connected**: that of the spheres is not. -/
theorem not_pathConnectedSpace_zeroSpace : ¬ PathConnectedSpace (zeroSpace spheres).right :=
  fun h => MetricSpectrum.not_joined (h.joined _ _)

/-- The loop product of the spheres is no projection, not even up to homotopy. -/
theorem loopMul_spheres_not_homotopic :
    ¬ (loopMul spheres).Homotopic ⟨Prod.fst, continuous_fst⟩ ∧
      ¬ (loopMul spheres).Homotopic ⟨Prod.snd, continuous_snd⟩ := by
  let x : (zeroSpace spheres).right :=
    MetricSpectrum.sphereSpectrum.ι 0 0 (-MetricSpectrum.basePoint 0 : MetricSpectrum.Sphere 0)
  obtain ⟨h₁, h₂⟩ := loopMul_unit_joined spheres x
  exact ⟨fun ⟨H⟩ => MetricSpectrum.not_joined
      (Joined.trans ⟨(H.evalAt ((zeroSpace spheres).pt, x)).symm⟩ h₂),
    fun ⟨H⟩ => MetricSpectrum.not_joined
      (Joined.trans ⟨(H.evalAt (x, (zeroSpace spheres).pt)).symm⟩ h₁)⟩

end LoopMul

/-- `τ₀` sends the class of the trivial line over a point to a non-null map. -/
theorem TwistingMap.tau_line_not_null {Pic : PicardModel} (T : Pic.TwistingMap) :
    ¬ (((LoopSequence.forget ⊤).map T.τ).right.hom.comp (T.classify line)).Homotopic
      (.const Unit (zeroSpace Pic.spectrum).pt) :=
  fun h => PicardModel.twist_line_not_null Pic ((T.comm line).symm.trans h)

/-- The class of the zero bundle in `ko₀` is null, that of the trivial line is not. -/
theorem TwistingMap.classify_zero_null {Pic : PicardModel} (T : Pic.TwistingMap) :
    (T.classify (zeroBundle Unit Unit)).Homotopic (.const Unit (zeroSpace T.ko).pt) ∧
      ¬ (T.classify line).Homotopic (.const Unit (zeroSpace T.ko).pt) := by
  refine ⟨(T.classify_null_iff _).2 rfl, fun h => ?_⟩
  have := congrFun (congrArg DFunLike.coe ((T.classify_null_iff line).1 h)) ()
  simpa [EmbeddedBundle.trivial] using congrFun (congrFun this ()) ()

/-- `KO^{-k}(pt)` for `k = 0, …, 8` is `ℤ, ℤ/2, ℤ/2, 0, ℤ, 0, 0, 0, ℤ` (orders, `0` for `ℤ`). -/
theorem koCoeffOrder_range_nine :
    (List.range 9).map koCoeffOrder = [0, 2, 2, 1, 0, 1, 1, 1, 0] := by decide

/-- From `pi_succ`: `π₄ ko₀ ≅ KO^{-4}(pt) = ℤ`. -/
theorem TwistingMap.pi4_ko {Pic : PicardModel} (T : Pic.TwistingMap) :
    Nonempty (π_ 4 (zeroSpace T.ko).right (zeroSpace T.ko).pt ≃* Multiplicative ℤ) :=
  T.pi_succ 3

/-- From `pi_succ`: `π₃ ko₀ ≅ KO^{-3}(pt) = 0`. -/
theorem TwistingMap.pi3_ko_subsingleton {Pic : PicardModel} (T : Pic.TwistingMap) :
    Subsingleton (π_ 3 (zeroSpace T.ko).right (zeroSpace T.ko).pt) :=
  let ⟨e⟩ := T.pi_succ 2
  ⟨fun a b => e.injective (show Multiplicative.toAdd (e a) = Multiplicative.toAdd (e b) from
    Subsingleton.elim (α := ZMod 1) _ _)⟩

/-- `loopZero` sends the base point of `Y₀` to the constant loop. -/
theorem loopZero_pt (Y : LoopSequence.{0} ⊤) : loopZero Y (zeroSpace Y).pt = Path.refl _ :=
  ConcreteCategory.congr_hom (Under.w (Y.iso 0 le_top).hom) PUnit.unit

/-- `loopOne` sends the base point of `Y₁` to the constant loop. -/
theorem loopOne_pt (Y : LoopSequence.{0} ⊤) :
    loopOne Y (Y.obj ⟨1, le_top⟩).pt = Path.refl _ :=
  ConcreteCategory.congr_hom (Under.w (Y.iso 1 le_top).hom) PUnit.unit

/-- The square of the base point of `Y₀` is constant at the base point of `Y₂`. -/
theorem loopSquare_pt (Y : LoopSequence.{0} ⊤) (p : unitInterval × unitInterval) :
    loopSquare Y (zeroSpace Y).pt p = (Y.obj ⟨2, le_top⟩).pt := by
  simp only [loopSquare, ContinuousMap.coe_mk, loopZero_pt, Path.refl_apply, loopOne_pt]

/-- `squareCoord` sends `0` to the centre `1/2`, and `1`, `-1` to the ends of `[0, 1]`. -/
theorem squareCoord_values :
    (squareCoord 0 : ℝ) = 1 / 2 ∧ squareCoord 1 = 1 ∧ squareCoord (-1) = 0 := by
  refine ⟨?_, Set.projIcc_of_right_le _ (by norm_num), Set.projIcc_of_le_left _ (by norm_num)⟩
  rw [squareCoord, Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- `sphereMap` sends `∞` to the base point and `z ∈ ℂ` to the square at the clamped point. -/
theorem sphereMap_apply (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) (z : ℂ) :
    sphereMap Y a OnePoint.infty = (Y.obj ⟨2, le_top⟩).pt ∧
      sphereMap Y a z = loopSquare Y a (squareCoord z.re, squareCoord z.im) :=
  ⟨rfl, rfl⟩

/-- `η` of the base point is null. -/
theorem eta_pt_null (Y : LoopSequence.{0} ⊤) :
    (eta Y (zeroSpace Y).pt).Homotopic (.const _ (Y.obj ⟨2, le_top⟩).pt) := by
  have he : eta Y (zeroSpace Y).pt = .const _ (Y.obj ⟨2, le_top⟩).pt := by
    ext w
    simp only [eta, sphereMap, ContinuousMap.comp_apply, OnePoint.continuousMapMk,
      ContinuousMap.coe_mk, ContinuousMap.const_apply]
    cases EulerCircleBundle.hopfMap w with
    | infty => rfl
    | coe z => exact loopSquare_pt Y _
  rw [he]

/-- In any model of `picg K` some point `a` off the base point has `η · [a]` not null. -/
theorem PicardModel.exists_eta_not_null (Pic : PicardModel) :
    ∃ a : (zeroSpace Pic.spectrum).right, a ≠ (zeroSpace Pic.spectrum).pt ∧
      ¬ (eta Pic.spectrum a).Homotopic (.const _ (Pic.spectrum.obj ⟨2, le_top⟩).pt) := by
  obtain ⟨a, ha⟩ := Pic.eta_ne_zero
  exact ⟨a, fun h => ha (h ▸ eta_pt_null Pic.spectrum), ha⟩

/-- The Hopf map `S³ → S² = ℂ ∪ {∞}` is not constant: `(0, 1) ↦ 0/1 = 0`, `(1, 0) ↦ ∞`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.3.2.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §40.5 (before Question 40.18); Lemma 3.42
(2); Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Proposition 12.2.22; Cohen,
Bundles, Manifolds, and Homotopy. -/
theorem hopfMap_ne_const (c : OnePoint ℂ) :
    EulerCircleBundle.hopfMap ≠ ContinuousMap.const _ c := by
  intro h
  have h₁ := DFunLike.congr_fun h ⟨EuclideanSpace.single 1 1, by
    simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩
  have h₀ := DFunLike.congr_fun h ⟨EuclideanSpace.single 0 1, by
    simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩
  simp only [EulerCircleBundle.hopfMap, ContinuousMap.coe_mk, ContinuousMap.const_apply,
    PiLp.single_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, div_one] at h₁ h₀
  exact OnePoint.coe_ne_infty 0 (h₁.trans h₀.symm)

/-- `η · [a]` through the Hopf map, for any `Y` and no model of `picg K`: at `(0, 1)` (Hopf value
`0`) it is the centre `(1/2, 1/2)` of the square of `a`, at `(1, 0)` (Hopf value `∞`) the base
point of `Y₂`; so `η · [a]` is not constant once that centre is off the base point. -/
theorem eta_poles (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) :
    eta Y a ⟨EuclideanSpace.single 1 1, by
        simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩ =
        loopSquare Y a (squareCoord 0, squareCoord 0) ∧
      eta Y a ⟨EuclideanSpace.single 0 1, by
        simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩ =
        (Y.obj ⟨2, le_top⟩).pt ∧
      (loopSquare Y a (squareCoord 0, squareCoord 0) ≠ (Y.obj ⟨2, le_top⟩).pt →
        ∀ y, eta Y a ≠ ContinuousMap.const _ y) := by
  have h₁ : eta Y a ⟨EuclideanSpace.single 1 1, by
      simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩ =
      loopSquare Y a (squareCoord 0, squareCoord 0) := by
    simp only [eta, ContinuousMap.comp_apply, EulerCircleBundle.hopfMap, ContinuousMap.coe_mk,
      PiLp.single_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, div_one]
    rfl
  have h₀ : eta Y a ⟨EuclideanSpace.single 0 1, by
      simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩ =
      (Y.obj ⟨2, le_top⟩).pt := by
    simp only [eta, ContinuousMap.comp_apply, EulerCircleBundle.hopfMap, ContinuousMap.coe_mk,
      PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    rfl
  refine ⟨h₁, h₀, fun hne y hy => hne ?_⟩
  rw [← h₁, ← h₀, hy, ContinuousMap.const_apply, ContinuousMap.const_apply]

/-- A bundle is isomorphic to itself, by `A = B = P`. -/
theorem EmbeddedBundle.isomorphic_self {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (V : EmbeddedBundle X ι) : V.Isomorphic V :=
  ⟨V.proj, V.proj, fun x => by
    have h := (V.isProj x).2.eq
    simp only [h, and_self]⟩

/-- `ℝ` and `ℝ²` over a point are not stably isomorphic: `tr (B A) = 1 + n ≠ 2 + n = tr (A B)`. -/
theorem line_not_stablyIsomorphic_plane :
    ¬ line.StablyIsomorphic (EmbeddedBundle.trivial Unit (Fin 2)) := by
  rintro ⟨n, A, B, h⟩
  obtain ⟨-, -, h₁, h₂⟩ := h ()
  have := Matrix.trace_mul_comm (B ()) (A ())
  rw [h₁, h₂] at this
  simp only [EmbeddedBundle.sum, EmbeddedBundle.trivial, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at this
  norm_num at this

/-- `ℝ` is stably isomorphic to itself (with `n = 0`). -/
theorem line_stablyIsomorphic_self : line.StablyIsomorphic line :=
  ⟨0, EmbeddedBundle.isomorphic_self _⟩

/-- `classify ℝ` and `classify ℝ²` over a point are not homotopic. Also provable from the old
fields (`comm`, `twist_null_iff`: rank mod 2); it reads `classify_homotopic_iff` but does not
separate new from old; `exists_classify_sub` does. -/
theorem TwistingMap.classify_line_not_homotopic_plane {Pic : PicardModel} (T : Pic.TwistingMap) :
    ¬ (T.classify line).Homotopic (T.classify (EmbeddedBundle.trivial Unit (Fin 2))) :=
  fun h => line_not_stablyIsomorphic_plane ((T.classify_homotopic_iff _ _).1 h)

/-- Every point `y` of `ko₀` is a difference: `μ (y, classify V') ` is joined to `classify V`. -/
theorem TwistingMap.exists_classify_sub {Pic : PicardModel} (T : Pic.TwistingMap)
    (y : (zeroSpace T.ko).right) :
    ∃ (n m : ℕ) (V : EmbeddedBundle Unit (Fin n)) (V' : EmbeddedBundle Unit (Fin m)),
      Joined (loopMul T.ko (y, T.classify V' ())) (T.classify V ()) := by
  obtain ⟨n, m, V, V', h⟩ := T.classify_surj (.const Unit y)
  exact ⟨n, m, V, V', ⟨h.some.evalAt ()⟩⟩

/-- The unit circle `{z : ℂ | ‖z‖ = 1}`, the base of the models. -/
abbrev UnitCircle : Type := Metric.sphere (0 : ℂ) 1

/-- The coordinates `(x, y)` of a point `z = x + iy` of the circle. -/
def circleVec (z : UnitCircle) : Fin 2 → ℝ := ![(z : ℂ).re, (z : ℂ).im]

/-- `x² + y² = 1` on the circle. -/
lemma circle_sq (z : UnitCircle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  have h : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2, one_pow]
  rwa [Complex.normSq_apply] at h

lemma circleVec_dot (z : UnitCircle) : circleVec z ⬝ᵥ circleVec z = 1 := by
  simpa [circleVec, dotProduct, Fin.sum_univ_two] using circle_sq z

lemma continuous_circleVec (i : Fin 2) : Continuous fun z : UnitCircle => circleVec z i := by
  have h0 : Continuous fun z : UnitCircle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h1 : Continuous fun z : UnitCircle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  fin_cases i
  · exact h0
  · exact h1

/-- The projection `u uᵀ` onto the radial line `ℝ·(x, y)` at `z = x + iy`. -/
def radialMat (z : UnitCircle) : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (circleVec z) (circleVec z)

lemma radialMat_isProj (z : UnitCircle) :
    (radialMat z)ᵀ = radialMat z ∧ IsIdempotentElem (radialMat z) :=
  ⟨transpose_vecMulVec _ _, by
    show radialMat z * radialMat z = radialMat z
    rw [radialMat, vecMulVec_mul_vecMulVec, circleVec_dot, one_smul]⟩

/-- The radial line bundle `{(z, t·(x, y))} ⊆ S¹ × ℝ²`: a non-constant projection family
(isomorphic to the trivial line). -/
def radial : EmbeddedBundle UnitCircle (Fin 2) :=
  ⟨⟨radialMat, continuous_matrix fun i j =>
    (continuous_circleVec i).mul (continuous_circleVec j)⟩, radialMat_isProj⟩

lemma radial_proj (z : UnitCircle) : radial.proj z = radialMat z := rfl

/-- `tr (radial.proj z) = 1`: the radial line has rank `1`. -/
theorem radial_trace (z : UnitCircle) : (radial.proj z).trace = 1 := by
  simpa [radial_proj, radialMat, Matrix.trace, vecMulVec_apply, dotProduct] using circleVec_dot z

/-- The real Pauli matrix `Z = [[1, 0], [0, -1]]`. -/
def zR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The real Pauli matrix `X = [[0, 1], [1, 0]]`. -/
def xR : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

lemma zR_sq : zR * zR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zR, Matrix.mul_apply, Fin.sum_univ_two]

lemma xR_sq : xR * xR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xR, Matrix.mul_apply, Fin.sum_univ_two]

lemma zR_xR : zR * xR + xR * zR = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zR, xR]

lemma zR_transpose : zRᵀ = zR := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zR]

lemma xR_transpose : xRᵀ = xR := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xR]

lemma zR_trace : zR.trace = 0 := by rw [zR, Matrix.trace_fin_two_of]; norm_num

lemma xR_trace : xR.trace = 0 := by rw [xR, Matrix.trace_fin_two_of]; norm_num

/-- `(a A + b B)² = (σ₁ a² + σ₂ b²) 1` over `ℝ` (real analogue of `sq_add_smul`). -/
lemma sq_add_smul_real {A B : Matrix (Fin 2) (Fin 2) ℝ} {σ₁ σ₂ : ℝ} (hA : A * A = σ₁ • 1)
    (hB : B * B = σ₂ • 1) (hAB : A * B + B * A = 0) (a b : ℝ) :
    (a • A + b • B) * (a • A + b • B) = (σ₁ * (a * a) + σ₂ * (b * b)) • 1 := by
  have h : (b * a) • (B * A) = -((a * b) • (A * B)) := eq_neg_of_add_eq_zero_right (by
    rw [mul_comm b a, ← smul_add, hAB, smul_zero])
  simp only [add_mul, mul_add, smul_mul_smul_comm, hA, hB, smul_smul]
  rw [h, add_assoc, neg_add_cancel_left, ← add_smul]
  congr 1; ring

/-- The reflection `x Z + y X` across the half-angle line, an involution. -/
def halfTurn (z : UnitCircle) : Matrix (Fin 2) (Fin 2) ℝ := (z : ℂ).re • zR + (z : ℂ).im • xR

lemma halfTurn_sq (z : UnitCircle) : halfTurn z * halfTurn z = 1 := by
  rw [halfTurn, sq_add_smul_real (σ₁ := 1) (σ₂ := 1) (by rw [zR_sq, one_smul])
    (by rw [xR_sq, one_smul]) zR_xR]
  rw [show (1 : ℝ) * ((z : ℂ).re * (z : ℂ).re) + 1 * ((z : ℂ).im * (z : ℂ).im) = 1 by
    linear_combination circle_sq z, one_smul]

/-- The projection `(1/2)(1 + x Z + y X)` onto the half-angle line
`ℝ·(cos (θ/2), sin (θ/2))` at `z = e^{iθ}`: the fibre of the Möbius bundle. -/
def mobiusMat (z : UnitCircle) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 + halfTurn z)

lemma mobiusMat_sq (z : UnitCircle) : mobiusMat z * mobiusMat z = mobiusMat z := by
  rw [mobiusMat, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    halfTurn_sq, show (1 : Matrix (Fin 2) (Fin 2) ℝ) + halfTurn z + (halfTurn z + 1) =
      (2 : ℝ) • (1 + halfTurn z) by rw [two_smul]; abel, smul_smul]
  norm_num

lemma mobiusMat_transpose (z : UnitCircle) : (mobiusMat z)ᵀ = mobiusMat z := by
  rw [mobiusMat, transpose_smul, transpose_add, transpose_one, halfTurn, transpose_add,
    transpose_smul, transpose_smul, zR_transpose, xR_transpose]

lemma continuous_halfTurn : Continuous halfTurn := by
  have h0 : Continuous fun z : UnitCircle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h1 : Continuous fun z : UnitCircle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hz : Continuous fun _ : UnitCircle => zR := continuous_const
  have hx : Continuous fun _ : UnitCircle => xR := continuous_const
  exact (h0.smul hz).add (h1.smul hx)

lemma continuous_mobiusMat : Continuous mobiusMat := by
  have h1 : Continuous fun _ : UnitCircle => (1 : Matrix (Fin 2) (Fin 2) ℝ) := continuous_const
  exact (h1.add continuous_halfTurn).const_smul (1 / 2 : ℝ)

/-- The Möbius line bundle over `S¹`: the rank-one subbundle of `S¹ × ℝ²` whose fibre at
`e^{iθ}` is the line of angle `θ/2`; `w₁ ≠ 0`, the standard non-trivial real line bundle. -/
def mobius : EmbeddedBundle UnitCircle (Fin 2) :=
  ⟨⟨mobiusMat, continuous_mobiusMat⟩, fun z => ⟨mobiusMat_transpose z, mobiusMat_sq z⟩⟩

lemma mobius_proj (z : UnitCircle) : mobius.proj z = mobiusMat z := rfl

/-- `tr (mobius.proj z) = 1`: the Möbius bundle has rank `1`. -/
theorem mobius_trace (z : UnitCircle) : (mobius.proj z).trace = 1 := by
  rw [mobius_proj, mobiusMat, trace_smul, trace_add, trace_one, halfTurn, trace_add, trace_smul,
    trace_smul, zR_trace, xR_trace]
  norm_num

/-- The fibre of the Möbius bundle at `z = 1` is the `x`-axis, at `z = -1` the `y`-axis. -/
theorem mobius_proj_one_negOne :
    mobius.proj ⟨1, by simp⟩ = !![1, 0; 0, 0] ∧ mobius.proj ⟨-1, by simp⟩ = !![0, 0; 0, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [mobius_proj, mobiusMat, halfTurn, zR, xR]

lemma spinorGamma_sq' : spinorGamma * spinorGamma = (-1 : ℂ) • 1 := by
  rw [spinorGamma_sq, neg_one_smul]

lemma gammaB_sq' : gammaB * gammaB = (-1 : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gammaB]

lemma spinorGamma_gammaB : spinorGamma * gammaB + gammaB * spinorGamma = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinorGamma, gammaB]

lemma spinorGamma_grading : spinorGamma * spinorGrading = -(spinorGrading * spinorGamma) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinorGamma, spinorGrading, Matrix.mul_apply, Fin.sum_univ_two]

lemma gammaB_grading : gammaB * spinorGrading = -(spinorGrading * gammaB) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gammaB, spinorGrading, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S¹ × ℂ^{1|1}` as a bundle of graded `Cl(mobius_z ⊗ ℂ, -|v|²)`-modules: the constant Clifford
multiplication `γ₁ = [[0, i], [i, 0]]`, `γ₂ = [[0, 1], [-1, 0]]` of `Cl(ℝ², -|v|²)`, restricted to
the Möbius fibre `V_z ⊆ ℝ²` at every `z` (a bundle of modules over a non-trivial twisting). -/
def mobiusSpinor : CliffordModuleBundle mobius (fun _ => -1) (Fin 2) where
  W := ContinuousMap.const _ 1
  W_idem _ := IsIdempotentElem.one
  ε := spinorGrading
  ε_sq := spinorGrading_sq
  W_ε _ := by simp
  γ := ContinuousMap.const _ ![spinorGamma, gammaB]
  γ_W _ _ := by simp
  γ_ε _ i := by
    fin_cases i
    · exact spinorGamma_grading
    · exact gammaB_grading
  clifford _ v _ := by
    simp only [ContinuousMap.const_apply, mul_one, cliffordMul, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sq_add_smul spinorGamma_sq' gammaB_sq' spinorGamma_gammaB]
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
    ring

/-- On `mobiusSpinor`, the generator `e` of a fibre vector `v` acts by `c(v) = v₀ γ₁ + v₁ γ₂`
(the action is the given Clifford multiplication). -/
theorem mobiusSpinor_action_ι (z : UnitCircle) (v : complexFibre mobius z)
    (u : LinearMap.range (mobiusSpinor.W z).mulVecLin) :
    ((mobiusSpinor.action z (CliffordAlgebra.ι _ v) u : _) : Fin 2 → ℂ) =
      ((v : Fin 2 → ℂ) 0 • spinorGamma + (v : Fin 2 → ℂ) 1 • gammaB) *ᵥ u := by
  rw [action_ι_val]
  simp [cliffordMul, mobiusSpinor, Fin.sum_univ_two]

/-- The quadratic form `Q` of a Clifford algebra `Cl(M, Q)`, read off the type of an element. -/
def cliffordFormOf {M : Type} [AddCommGroup M] [Module ℂ M] {Q : QuadraticForm ℂ M}
    (_ : CliffordAlgebra Q) : QuadraticForm ℂ M := Q

@[simp]
lemma cliffordFormOf_apply {M : Type} [AddCommGroup M] [Module ℂ M] {Q : QuadraticForm ℂ M}
    (a : CliffordAlgebra Q) : cliffordFormOf a = Q := rfl

/-- `cliffordForm V s x` is the weighted sum of squares `Σ sᵢ vᵢ²`. -/
@[simp]
theorem cliffordForm_apply {X ι : Type} [TopologicalSpace X] [Fintype ι] (V : EmbeddedBundle X ι)
    (s : ι → ℤˣ) (x : X) (v : complexFibre V x) :
    cliffordForm V s x v =
      QuadraticMap.weightedSumSquares ℂ (fun i => ((s i : ℤ) : ℂ)) (v : ι → ℂ) := rfl

/-- An idempotent matrix factors through the coordinates of its range. -/
theorem exists_factorisation {ι : Type} [Fintype ι] {P : Matrix ι ι ℝ} (hP : IsIdempotentElem P) :
    ∃ (n : ℕ) (E : Matrix ι (Fin n) ℝ) (F : Matrix (Fin n) ι ℝ), F * E = 1 ∧ E * F = P := by
  classical
  let W := LinearMap.range P.mulVecLin
  let b := Module.finBasis ℝ W
  let E : (Fin (Module.finrank ℝ W) → ℝ) →ₗ[ℝ] ι → ℝ := W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let F : (ι → ℝ) →ₗ[ℝ] Fin (Module.finrank ℝ W) → ℝ :=
    b.equivFun.toLinearMap ∘ₗ P.mulVecLin.rangeRestrict
  refine ⟨_, LinearMap.toMatrix' E, LinearMap.toMatrix' F, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_one]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    have h : P.mulVecLin.rangeRestrict (b.equivFun.symm v : ι → ℝ) = b.equivFun.symm v := by
      obtain ⟨u, hu⟩ := (b.equivFun.symm v).2
      refine Subtype.ext ?_
      change P *ᵥ _ = _
      rw [← hu, mulVecLin_apply, mulVec_mulVec, hP.eq]
    exact (congrArg b.equivFun h).trans (b.equivFun.apply_symm_apply v)
  · rw [← LinearMap.toMatrix'_comp]
    refine (congrArg _ (LinearMap.ext fun u => ?_)).trans (LinearMap.toMatrix'_toLin' P)
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply (P.mulVecLin.rangeRestrict u))

/-- **Embedded bundles are locally trivial.** -/
theorem exists_isomorphic_trivial {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (V : EmbeddedBundle X ι) (x : X) :
    ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧
      (V.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).Isomorphic
        (.trivial U (Fin n)) := by
  classical
  obtain ⟨n, E, F, hFE, hEF⟩ := exists_factorisation (V.isProj x).2
  let M (y : X) : Matrix (Fin n) (Fin n) ℝ := F * V.proj y * E
  have hM : Continuous M :=
    (continuous_const.matrix_mul V.proj.continuous).matrix_mul continuous_const
  have hMx : M x = 1 := by
    simp only [M]
    rw [← hEF, ← Matrix.mul_assoc, hFE, Matrix.one_mul, hFE]
  let t (y : X) : ℝ := (V.proj y).trace - (V.proj x).trace
  have ht : Continuous t := V.proj.continuous.matrix_trace.sub continuous_const
  let U : Set X := {y | (M y).det ≠ 0} ∩ t ⁻¹' Metric.ball 0 1
  refine ⟨U, n, (isOpen_ne_fun hM.matrix_det continuous_const).inter
    (Metric.isOpen_ball.preimage ht), ⟨?_, ?_⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, hMx, det_one]
    exact one_ne_zero
  · rw [Set.mem_preimage, show t x = 0 from sub_self _]
    exact Metric.mem_ball_self one_pos
  have hP (y : U) : V.proj y * V.proj y = V.proj y := (V.isProj y).2
  have hdet (y : U) : (M y).det ≠ 0 := y.2.1
  let A : C(U, Matrix (Fin n) ι ℝ) :=
    ⟨fun y => F * V.proj y,
      continuous_const.matrix_mul (V.proj.continuous.comp continuous_subtype_val)⟩
  let B : C(U, Matrix ι (Fin n) ℝ) :=
    ⟨fun y => V.proj y * E * ((M y).det⁻¹ • (M y).adjugate),
      ((V.proj.continuous.comp continuous_subtype_val).matrix_mul continuous_const).matrix_mul
        (((hM.matrix_det.comp continuous_subtype_val).inv₀ hdet).smul
          (hM.comp continuous_subtype_val).matrix_adjugate)⟩
  have hAB (y : U) : A y * B y = 1 := by
    change F * V.proj y * (V.proj y * E * ((M y).det⁻¹ • (M y).adjugate)) = 1
    have : F * V.proj y * (V.proj y * E) = M y := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc F, hP]
    rw [← Matrix.mul_assoc, this, Matrix.mul_smul, mul_adjugate, smul_smul,
      inv_mul_cancel₀ (hdet y), one_smul]
  have hPB (y : U) : V.proj y * B y = B y := by
    change V.proj y * (V.proj y * E * ((M y).det⁻¹ • (M y).adjugate)) =
      V.proj y * E * ((M y).det⁻¹ • (M y).adjugate)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  have hAP (y : U) : A y * V.proj y = A y := by
    change F * V.proj y * V.proj y = F * V.proj y
    rw [Matrix.mul_assoc, hP]
  refine ⟨A, B, fun y => ⟨?_, ?_, ?_, hAB y⟩⟩
  · exact ((Matrix.one_mul (A y * V.proj y)).trans (hAP y)).symm.trans (Matrix.mul_assoc _ _ _).symm
  · exact ((Matrix.mul_one (V.proj y * B y)).trans (hPB y)).symm
  · change B y * A y = V.proj y
    have hD : IsIdempotentElem (V.proj y - B y * A y) := by
      have h : B y * A y * (B y * A y) = B y * A y := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A y), hAB, Matrix.one_mul]
      rw [IsIdempotentElem, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP,
        ← Matrix.mul_assoc (V.proj y), hPB, Matrix.mul_assoc (B y), hAP, h, sub_self, sub_zero]
    have hx : (V.proj x).trace = n := by
      rw [← hEF, trace_mul_comm, hFE, trace_one, Fintype.card_fin]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (V.proj y).trace = m :=
      ⟨_, trace_eq_rank_of_isIdempotentElem (hP y)⟩
    have hmn : m = n := by
      have h : |((m - n : ℤ) : ℝ)| < 1 := by
        have h := y.2.2
        rwa [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          show t y = ((m - n : ℤ) : ℝ) by simp [t, hm, hx]] at h
      exact Int.ofNat_inj.1 (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h)))
    have hi : IsIdempotentElem (toLin' (V.proj y - B y * A y)) := by
      rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, hD.eq]
    refine (sub_eq_zero.1 ((LinearEquiv.map_eq_zero_iff toLin').1
      (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi ?_))).symm
    rw [trace_toLin'_eq, trace_sub, trace_mul_comm, hAB, trace_one, Fintype.card_fin, hm, hmn,
      sub_self]

/-- Isomorphic bundles are stably isomorphic. -/
theorem stablyIsomorphic_of_isomorphic {X ι κ : Type} [TopologicalSpace X] [Fintype ι]
    [Fintype κ] {V : EmbeddedBundle X ι} {V' : EmbeddedBundle X κ} (h : V.Isomorphic V') :
    V.StablyIsomorphic V' := by
  obtain ⟨A, B, h⟩ := h
  refine ⟨0, ⟨fun x => fromBlocks (A x) 0 0 1, A.continuous.matrix_fromBlocks continuous_const
    continuous_const continuous_const⟩, ⟨fun x => fromBlocks (B x) 0 0 1,
      B.continuous.matrix_fromBlocks continuous_const continuous_const continuous_const⟩,
    fun x => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x
  simp [EmbeddedBundle.sum, EmbeddedBundle.trivial, fromBlocks_multiply, ← h₁, ← h₂, h₃, h₄]

/-- The point `e^{iθ}` of the circle. -/
def circlePoint (θ : ℝ) : UnitCircle :=
  ⟨Complex.exp (θ * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩

/-- The unit vector `(cos θ/2, sin θ/2)` of the Möbius bundle at `e^{iθ}`, as a column. -/
def halfAngle (θ : ℝ) : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun i _ => ![Real.cos (θ / 2), Real.sin (θ / 2)] i

theorem mobius_proj_halfAngle (θ : ℝ) :
    mobius.proj (circlePoint θ) * halfAngle θ = halfAngle θ := by
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h := Real.sin_sq_add_cos_sq (θ / 2)
  rw [mobius_proj]
  ext i j
  fin_cases i <;>
    simp [mobiusMat, halfTurn, zR, xR, halfAngle, circlePoint, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
  · linear_combination Real.cos (θ / 2) * h
  · ring

/-- **The Möbius bundle is not trivial**, not even after adding trivial bundles. -/
theorem mobius_not_stablyIsomorphic_line :
    ¬ mobius.StablyIsomorphic (.trivial UnitCircle Unit) := by
  rintro ⟨n, A, B, h⟩
  let U (θ : ℝ) : Matrix (Fin 2 ⊕ Fin n) (Unit ⊕ Fin n) ℝ := fromBlocks (halfAngle θ) 0 0 1
  have hU (θ : ℝ) :
      (mobius.sum (.trivial UnitCircle (Fin n))).proj (circlePoint θ) * U θ = U θ := by
    simp [U, EmbeddedBundle.sum, EmbeddedBundle.trivial, fromBlocks_multiply, mobius_proj_halfAngle]
  have hUU (θ : ℝ) : (U θ)ᵀ * U θ = 1 := by
    have h1 : (halfAngle θ)ᵀ * halfAngle θ = 1 := by
      ext i j
      simp [halfAngle, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two]
    simp [U, fromBlocks_transpose, fromBlocks_multiply, h1]
  let f (θ : ℝ) : ℝ := (A (circlePoint θ) * U θ).det
  have hf (θ : ℝ) : f θ ≠ 0 := by
    refine det_ne_zero_of_left_inverse (B := (U θ)ᵀ * B (circlePoint θ)) ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B _), (h (circlePoint θ)).2.2.1, hU, hUU]
  have hc : Continuous f := by
    have hz : Continuous circlePoint := Continuous.subtype_mk (by fun_prop) _
    have hh : Continuous halfAngle := continuous_matrix fun i _ => by
      fin_cases i <;> simp only [halfAngle, Matrix.of_apply] <;> simp <;> fun_prop
    exact ((A.continuous.comp hz).matrix_mul (hh.matrix_fromBlocks continuous_const continuous_const
      continuous_const)).matrix_det
  have hend : f (2 * Real.pi) = -f 0 := by
    have hz : circlePoint (2 * Real.pi) = circlePoint 0 :=
      Subtype.ext (by simp [circlePoint, Complex.exp_two_pi_mul_I])
    have hh : halfAngle (2 * Real.pi) = -halfAngle 0 := by
      ext i j
      fin_cases i <;> simp [halfAngle]
    have hV : U (2 * Real.pi) =
        U 0 * (fromBlocks (-1) 0 0 1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) := by
      simp [U, fromBlocks_multiply, hh]
    change (A (circlePoint (2 * Real.pi)) * U (2 * Real.pi)).det = -(A (circlePoint 0) * U 0).det
    have hd : (fromBlocks (-1 : Matrix Unit Unit ℝ) 0 0
        (1 : Matrix (Fin n) (Fin n) ℝ)).det = -1 := by
      rw [det_fromBlocks_zero₂₁, det_one, det_unique, mul_one, Matrix.neg_apply, one_apply_eq]
    rw [hz, hV, ← Matrix.mul_assoc, det_mul, hd, mul_neg_one]
  obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0) (by
    rcases le_total (f 0) 0 with h | h
    · exact ⟨0, h⟩
    · exact ⟨2 * Real.pi, by rw [hend]; linarith⟩) (by
    rcases le_total 0 (f 0) with h | h
    · exact ⟨0, h⟩
    · exact ⟨2 * Real.pi, by rw [hend]; linarith⟩)
  exact hf θ hθ

end DonovanKaroubiSanity
