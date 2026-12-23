import Canon.Algebra.Central.Involution
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

open Module Matrix

namespace InvolutionSanity

/-- The symplectic form `ω(x, y) = x₀ y₁ - x₁ y₀` on `ℚ²`. -/
def omega : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The standard dot product `⟨x, y⟩ = x₀ y₀ + x₁ y₁` on `ℚ²`. -/
def dot : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma omega_apply (x y : Fin 2 → ℚ) : omega x y = x 0 * y 1 - x 1 * y 0 := rfl

lemma dot_apply (x y : Fin 2 → ℚ) : dot x y = x 0 * y 0 + x 1 * y 1 := rfl

lemma omega_nondegenerate : omega.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    simp [omega_apply] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]

lemma dot_nondegenerate : dot.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    simp [dot_apply] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]

lemma omega_skew : omega.IsSymm ∨ ∀ v w, omega w v = -omega v w :=
  Or.inr fun v w => by simp only [omega_apply]; ring

lemma dot_symm : dot.IsSymm ∨ ∀ v w, dot w v = -dot v w :=
  Or.inl ⟨fun v w => by simp only [dot_apply]; ring⟩

/-- `diag(2, 1)` on `ℚ²`. -/
def diag21 : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' (Matrix.diagonal ![2, 1])

/-- `diag(1, 2)` on `ℚ²`. -/
def diag12 : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' (Matrix.diagonal ![1, 2])

/-- The nilpotent `x ↦ (x₁, 0)` on `ℚ²` and its transpose `x ↦ (0, x₀)`. -/
def nil01 : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 1; 0, 0]

/-- The transpose `x ↦ (0, x₀)` of `nil01`. -/
def nil10 : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 0; 1, 0]

/-- For the symplectic form on `ℚ²`, the adjoint of `diag(2,1)` is `diag(1,2)` (the adjugate),
not the transpose. -/
theorem adjointInvolution_omega_diag :
    letI := omega.adjointInvolution omega_nondegenerate omega_skew
    star diag21 = diag12 := by
  refine ((omega.isAdjointPair_iff_eq_of_nondegenerate omega_nondegenerate _ _).1 ?_).symm
  intro x y
  simp [omega_apply, diag21, diag12, Matrix.mulVec_diagonal]
  ring

/-- For the dot product on `ℚ²`, the adjoint of `x ↦ (x₁, 0)` is its transpose `x ↦ (0, x₀)`. -/
theorem adjointInvolution_dot_transpose :
    letI := dot.adjointInvolution dot_nondegenerate dot_symm
    star nil01 = nil10 := by
  refine ((dot.isAdjointPair_iff_eq_of_nondegenerate dot_nondegenerate _ _).1 ?_).symm
  intro x y
  simp [dot_apply, nil01, nil10, dotProduct, Fin.sum_univ_two]

/-- The adjoint involution is `K`-linear: `(c • α)* = c • α*`. -/
theorem adjointInvolution_smul (c : ℚ) (α : Module.End ℚ (Fin 2 → ℚ)) :
    letI := omega.adjointInvolution omega_nondegenerate omega_skew
    star (c • α) = c • star α := by
  refine ((omega.isAdjointPair_iff_eq_of_nondegenerate omega_nondegenerate _ _).1 ?_).symm
  exact (omega.isAdjointPairLeftAdjointOfNondegenerate omega_nondegenerate α).smul c

/-- A bilinear form over a field with trivial involution, as a sesquilinear form. -/
def ofBilin {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : LinearMap.BilinForm ℚ V) :
    SesqForm ℚ V where
  toFun u v := φ u v
  map_add_left u u' v := by simp
  map_add_right u v v' := by simp
  map_smul_left a u v := by simp
  map_smul_right b u v := by simp [mul_comm]

/-- Over `ℚ` with trivial involution, the symplectic form is skew-hermitian and not hermitian. -/
theorem ofBilin_omega_skewHermitian :
    (ofBilin omega).IsSkewHermitian ∧ ¬ (ofBilin omega).IsHermitian := by
  refine ⟨fun u v => ?_, fun h => ?_⟩
  · show omega v u = -star (omega u v)
    rw [star_trivial, omega_apply, omega_apply]; ring
  · have := h (Pi.single 0 1) (Pi.single 1 1)
    change omega _ _ = star (omega _ _) at this
    simp [omega_apply] at this
    norm_num at this

/-- Over `ℚ` (characteristic `0`) with trivial involution, a skew-hermitian form is alternating. -/
theorem skewHermitian_alternating_rat {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : SesqForm ℚ V) (h : ψ.IsSkewHermitian) (u : V) : ψ u u = 0 := by
  have := h u u
  rw [star_trivial] at this
  linarith

/-- The form `ψ(u, v) = u v` on `ZMod 2` with trivial involution. -/
def mulForm2 : letI : StarRing (ZMod 2) := starRingOfComm; SesqForm (ZMod 2) (ZMod 2) :=
  letI : StarRing (ZMod 2) := starRingOfComm
  { toFun := fun u v => u * v
    map_add_left := fun _ _ _ => add_mul _ _ _
    map_add_right := fun _ _ _ => mul_add _ _ _
    map_smul_left := fun _ _ _ => mul_assoc _ _ _
    map_smul_right := fun b u v => by
      show u * (b * v) = u * v * b
      ring }

/-- In characteristic `2` a skew-hermitian form need not be alternating: `ψ(u,v) = uv` on
`ZMod 2` is skew-hermitian with `ψ(1,1) = 1`. -/
theorem mulForm2_skewHermitian_not_alternating :
    letI : StarRing (ZMod 2) := starRingOfComm
    mulForm2.IsSkewHermitian ∧ mulForm2 1 1 ≠ 0 := by
  let _ : StarRing (ZMod 2) := starRingOfComm
  refine ⟨fun u v => ?_, by decide⟩
  show v * u = -(u * v)
  rw [ZMod.neg_eq_self_mod_two, mul_comm]

/-- Over a field with trivial involution, the adjoint involution of a nondegenerate bilinear form
(as a sesquilinear form) is Mathlib's left adjoint. -/
theorem adjointInvolution_ofBilin {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (φ : LinearMap.BilinForm ℚ V) (hφ : φ.Nondegenerate) (α : Module.End ℚ V) :
    (ofBilin φ).adjointInvolution α = φ.leftAdjointOfNondegenerate hφ α := by
  have hex : ∃ β : Module.End ℚ V, ∀ u v, ofBilin φ (β u) v = ofBilin φ u (α v) :=
    ⟨_, φ.isAdjointPairLeftAdjointOfNondegenerate hφ α⟩
  rw [SesqForm.adjointInvolution, dif_pos hex]
  exact (φ.isAdjointPair_iff_eq_of_nondegenerate hφ _ _).1 hex.choose_spec

/-- For the symplectic form on `ℚ²` as a skew-hermitian form, `τ(diag(2,1)) = diag(1,2)`. -/
theorem adjointInvolution_omega_diag' :
    (ofBilin omega).adjointInvolution diag21 = diag12 := by
  rw [adjointInvolution_ofBilin omega omega_nondegenerate]
  exact adjointInvolution_omega_diag

/-- The degenerate form `ψ(u, v) = u₀ v₀` on `ℚ²`. -/
def first : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The coordinate swap `x ↦ (x₁, x₀)` on `ℚ²`. -/
def swap : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 1; 1, 0]

/-- Junk value: for the degenerate form `ψ(u, v) = u₀ v₀` no `β` satisfies
`ψ (β u) v = ψ u (swap v) = u₀ v₁` (take `u = e₀`, `v = e₁`), so `τ(swap) = 0`. -/
theorem adjointInvolution_degenerate : (ofBilin first).adjointInvolution swap = 0 := by
  rw [SesqForm.adjointInvolution, dif_neg]
  rintro ⟨β, hβ⟩
  have h := hβ (Pi.single 0 1) (Pi.single 1 1)
  change first _ _ = first _ _ at h
  simp [first, swap] at h

lemma skew_inf_rat (e : ℚ) :
    Submodule.span ℚ {x : ℚ | star x = -x} ⊓ LinearMap.range (LinearMap.mulLeft ℚ e) = ⊥ := by
  refine eq_bot_iff.2 (inf_le_left.trans ((Submodule.span_le).2 fun b hb => ?_))
  have h : star b = -b := hb
  rw [star_trivial] at h
  simp only [SetLike.mem_coe, Submodule.mem_bot]; linarith

/-- `ℚ` with the trivial involution (that is, `M₁(ℚ)` with the transpose) has type (C) (first
kind, orthogonal in Albert's sense; Milne's Siegel case). -/
theorem rat_isOfAlbertType_C : IsOfAlbertType ℚ ℚ .C := by
  refine ⟨fun c => star_trivial _, fun z _ => star_trivial z, fun e _ _ he => ?_⟩
  rw [skew_inf_rat, finrank_bot]
  refine Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨e, Submodule.subset_span (star_trivial e), ⟨1, mul_one e⟩⟩, ?_⟩
  exact fun h => he (congrArg Subtype.val h)

/-- `ℚ` with the trivial involution is neither of Albert type (BD) nor of Albert type (A). -/
theorem rat_not_isOfAlbertType_BD_A :
    ¬ IsOfAlbertType ℚ ℚ .BD ∧ ¬ IsOfAlbertType ℚ ℚ .A := by
  refine ⟨fun ⟨_, _, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · have := h 1 (Subalgebra.one_mem _) (IsIdempotentElem.one) one_ne_zero
    rw [skew_inf_rat, finrank_bot] at this
    exact Nat.not_lt_zero _ this
  · obtain ⟨z, _, hz⟩ := h 1 (Subalgebra.one_mem _) IsIdempotentElem.one (star_one _) one_ne_zero
    exact hz (star_trivial _)

/-- Degenerate case: the zero algebra has every type (the empty product of models). -/
theorem zero_isOfAlbertType (t : AlbertType) : IsOfAlbertType ℚ (Fin 0 → ℚ) t := by
  refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
  cases t
  · exact fun e _ _ _ he => absurd (Subsingleton.elim e 0) he
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun e _ _ he => absurd (Subsingleton.elim e 0) he⟩
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun e _ _ he => absurd (Subsingleton.elim e 0) he⟩

/-- Hamilton's quaternions `ℍ = (-1, -1)_ℝ` with canonical conjugation, as the quaternion
algebra `QuaternionAlgebra ℝ (-1) 0 (-1)` (Mathlib's `Quaternion ℝ` is a non-reducible alias of
it, which defeats `simp` on its components). -/
abbrev Hamilton := QuaternionAlgebra ℝ (-1) 0 (-1)

/-- The Hamilton quaternions over `ℝ`, with quaternion conjugation as involution, have type (BD)
(first kind, symplectic in Albert's sense): `dim Sym = 1 < 3 = dim Skew`. -/
theorem quaternion_isOfAlbertType_BD : IsOfAlbertType ℝ Hamilton .BD := by
  refine ⟨fun c => by simp [QuaternionAlgebra.algebraMap_eq], fun z hz => ?_,
    fun e _ he he0 => ?_⟩
  · rw [Subalgebra.mem_center_iff] at hz
    have hi := hz ⟨0, 1, 0, 0⟩
    have hj := hz ⟨0, 0, 1, 0⟩
    simp only [QuaternionAlgebra.ext_iff, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hi hj
    refine QuaternionAlgebra.star_eq_self.2 (QuaternionAlgebra.ext rfl ?_ ?_ ?_) <;> simp <;>
      linarith
  · have : IsDomain Hamilton := inferInstanceAs (IsDomain (Quaternion ℝ))
    obtain rfl : e = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1 he).resolve_left he0
    have key : ∀ U V : Submodule ℝ Hamilton, V = ⊤ → U ⊓ V = U :=
      fun U V h => by rw [h, inf_top_eq]
    rw [key _ _ (LinearMap.range_eq_top.2 fun x => ⟨x, one_mul x⟩),
      key _ _ (LinearMap.range_eq_top.2 fun x => ⟨x, one_mul x⟩)]
    set S := Submodule.span ℝ {x : Hamilton | star x = x}
    set T := Submodule.span ℝ {x : Hamilton | star x = -x}
    have hS : finrank ℝ S ≤ 1 := by
      have hle : S ≤ Submodule.span ℝ {1} := (Submodule.span_le).2 fun x hx => by
        rw [Set.mem_ofPred_eq, QuaternionAlgebra.star_eq_self] at hx
        rw [SetLike.mem_coe, hx, Submodule.mem_span_singleton]
        exact ⟨x.re, by ext <;> simp⟩
      exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _ |>.trans (by simp))
    have hST : S ⊔ T = ⊤ := eq_top_iff.2 fun x _ => by
      rw [← QuaternionAlgebra.re_add_im x]
      refine Submodule.add_mem_sup (Submodule.subset_span ?_) (Submodule.subset_span ?_)
      · simp
      · exact QuaternionAlgebra.star_eq_neg.2 (by simp)
    have h4 := Submodule.finrank_add_le_finrank_add_finrank S T
    rw [hST, finrank_top, QuaternionAlgebra.finrank_eq_four] at h4
    omega

/-- `ℂ` over `ℝ` with complex conjugation has type (A) (second kind) and not type (BD). -/
theorem complex_isOfAlbertType_A :
    IsOfAlbertType ℝ ℂ .A ∧ ¬ IsOfAlbertType ℝ ℂ .BD := by
  have hI : (Complex.I : ℂ) ∈ Subalgebra.center ℝ ℂ := by
    rw [Subalgebra.center_eq_top]; trivial
  have hsI : star Complex.I = -Complex.I := by simp [Complex.star_def]
  refine ⟨⟨fun c => by simp [Complex.star_def],
    fun e _ _ he he0 => ⟨Complex.I, hI, fun h => ?_⟩⟩, fun ⟨_, h, _⟩ => ?_⟩
  · rw [star_mul, he, hsI] at h
    have h2 : e * Complex.I * 2 = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact he0 h4
      · exact Complex.I_ne_zero h4
    · norm_num at h3
  · have := h _ hI
    rw [hsI] at this
    have h2 : Complex.I * 2 = 0 := by linear_combination -this
    simp at h2

/-- `ℚ` is a separable `ℚ`-algebra. -/
theorem rat_isSeparableAlgebra : Algebra.IsSeparableAlgebra ℚ ℚ where
  finite := inferInstance
  isSemisimpleRing := inferInstance
  etale_center := Algebra.Etale.of_equiv
    (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ (Subalgebra.center_eq_top ℚ ℚ).symm))

/-- The noncommutative algebra `M₂(ℚ)` is a separable `ℚ`-algebra (its centre is `ℚ`). -/
theorem matrix_isSeparableAlgebra : Algebra.IsSeparableAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  finite := inferInstance
  isSemisimpleRing := inferInstance
  etale_center := Algebra.Etale.of_equiv
    ((Algebra.botEquiv ℚ (Matrix (Fin 2) (Fin 2) ℚ)).symm.trans
      (Subalgebra.equivOfEq _ _
        (le_antisymm bot_le (Algebra.IsCentral.out (K := ℚ) (D := Matrix (Fin 2) (Fin 2) ℚ)))))

/-- The polynomial ring `ℚ[X]` is not a separable `ℚ`-algebra: it is not finite-dimensional. -/
theorem polynomial_not_isSeparableAlgebra : ¬ Algebra.IsSeparableAlgebra ℚ (Polynomial ℚ) :=
  fun h => Polynomial.not_finite h.finite

/-- The scalar `c`, as an `M₂(ℚ)`-linear endomorphism of `ℚ²`. -/
def scalarEnd (c : ℚ) : (Fin 2 → ℚ) →ₗ[Matrix (Fin 2) (Fin 2) ℚ] (Fin 2 → ℚ) where
  toFun v := c • v
  map_add' _ _ := smul_add _ _ _
  map_smul' M v := by
    simp only [smul_eq_mulVec, RingHom.id_apply]
    exact (Matrix.mulVec_smul M c v).symm

/-- On the simple module `ℚ²` of `M₂(ℚ)`, the reduced determinant of the scalar `c` is `c`
(the reduced norm of `c` in `M₂(ℚ)` acting on a simple module), not `c² = det_ℚ (c • id)`. -/
theorem reducedDet_scalar (c : ℚ) :
    LinearMap.reducedDet (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _) 0 (scalarEnd c) =
      c := by
  unfold LinearMap.reducedDet
  set W := LinearMap.range (DistribSMul.toLinearMap ℚ (Fin 2 → ℚ)
    ((AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _) (Matrix.single 0 0 1))) with hW
  have hWspan : W = Submodule.span ℚ {Pi.single 0 1} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨Pi.single 0 1, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
  have hfin : finrank ℚ W = 1 := by
    rw [hWspan]; exact finrank_span_singleton (by simp)
  have hres : ∀ h, ((scalarEnd c).restrictScalars ℚ).restrict (p := W) (q := W) h =
      c • LinearMap.id := fun _ => by ext x; rfl
  rw [hres, LinearMap.det_smul, LinearMap.det_id, hfin, pow_one, mul_one]

/-- Degenerate case: on the zero module the reduced determinant is `1`. -/
theorem reducedDet_zero_module (g : PUnit →ₗ[Matrix (Fin 2) (Fin 2) ℚ] PUnit) :
    LinearMap.reducedDet (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _) 0 g = 1 :=
  LinearMap.det_eq_one_of_subsingleton _

/-- The `ℚ × ℚ`-module `(ℚ × ℚ) ⧸ (0,1)(ℚ × ℚ) ≅ ℚ × 0`, which is not free. -/
abbrev ProdQuot := (ℚ × ℚ) ⧸ (Ideal.span {((0 : ℚ), (1 : ℚ))} : Ideal (ℚ × ℚ))

/-- A nonzero `ℚ × ℚ`-module killed by `(0,1)` has no finite basis. -/
theorem isEmpty_basis_of_annihilated {M : Type*} [AddCommGroup M] [Module (ℚ × ℚ) M] (m : M)
    (hm : m ≠ 0) (hann : ∀ x : M, ((0 : ℚ), (1 : ℚ)) • x = 0) (s : Finset M) :
    IsEmpty (Basis s (ℚ × ℚ) M) := by
  refine ⟨fun b => ?_⟩
  by_cases hs : Nonempty s
  · obtain ⟨j⟩ := hs
    have h := congrArg (fun x => b.repr x j) (hann (b j))
    simp at h
  · have : ∀ x : M, x = 0 := fun x => by
      rw [← b.linearCombination_repr x]
      have : b.repr x = 0 := Finsupp.ext fun i => (hs ⟨i⟩).elim
      simp [this]
    exact hm (this m)

/-- Degenerate case documenting the junk value at a product centre: over `F = B = ℚ × ℚ`, split
by `M₁(F) ≃ F`, on `V = ℚ × 0`, the reduced determinant of `2` is `1`, not the source's
componentwise `(2, 1)`, because `u(E₀₀) V = V` is not free over `F`. -/
theorem reducedDet_product_junk :
    letI : DecidableEq (Fin 1) := fun a b => decidableEq_of_subsingleton a b
    LinearMap.reducedDet (Matrix.uniqueAlgEquiv : Matrix (Fin 1) (Fin 1) (ℚ × ℚ) ≃ₐ[ℚ × ℚ] _) 0
      ((2 : ℚ × ℚ) • LinearMap.id : ProdQuot →ₗ[ℚ × ℚ] ProdQuot) = 1 := by
  let : DecidableEq (Fin 1) := fun a b => decidableEq_of_subsingleton a b
  unfold LinearMap.reducedDet
  rw [LinearMap.det, dif_neg, MonoidHom.one_apply]
  rintro ⟨s, ⟨b⟩⟩
  refine (isEmpty_basis_of_annihilated
    ⟨Ideal.Quotient.mk _ 1, ⟨Ideal.Quotient.mk _ 1, by simp⟩⟩ ?_ ?_ s).false b
  · intro h
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem] at h'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h'
    have := congrArg Prod.fst hc
    simp at this
  · rintro ⟨x, hx⟩
    ext1
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    show Ideal.Quotient.mk _ (((0 : ℚ), (1 : ℚ)) * y) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

end InvolutionSanity
