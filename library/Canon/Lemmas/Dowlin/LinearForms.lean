/-
Ideals spanned by linear forms and by combinations of squares of variables.
-/
import Canon.Lemmas.Dowlin.CircleAlgebra
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Linear forms and sums of squares in a polynomial ring

The ideal of a space of linear forms is prime, and contains no other linear form
(`Dowlin.mem_span_of_linear_mul_mem`): a linear form outside the space is regular modulo it.  As
the polynomial ring is free over its subring of polynomials in the squares of the variables, the
same holds for combinations of squares (`Dowlin.mem_span_expand_of_mul_mem`).

## Main results

* `Dowlin.ker_le_of_congr`: a kernel from a map back.
* `Dowlin.mem_span_of_linear_mul_mem`, `Dowlin.mem_span_expand_of_mul_mem`.
* `Dowlin.mem_span_of_mem_ideal_span`: elements of the lowest degree of a homogeneous ideal.
-/

open MvPolynomial

namespace Dowlin

variable {K : Type*} [Field K] {σ C : Type*}

/-- If `θ` undoes `φ` on the variables modulo `I`, the kernel of `φ` is in `I`. -/
theorem ker_le_of_congr {τ : Type*} (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (θ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (I : Ideal (MvPolynomial σ K))
    (h : ∀ s, θ (φ (X s)) - X s ∈ I) {f : MvPolynomial σ K} (hf : φ f = 0) : f ∈ I := by
  have key : (Ideal.Quotient.mkₐ K I).comp (θ.comp φ) = Ideal.Quotient.mkₐ K I :=
    algHom_ext fun s => by simpa using Ideal.Quotient.eq.2 (h s)
  have h' := AlgHom.congr_fun key f
  simp only [AlgHom.comp_apply, hf, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h'
  exact Ideal.Quotient.eq_zero_iff_mem.1 h'.symm

/-- The homogeneous components of a multiple of a homogeneous polynomial. -/
theorem homogeneousComponent_mul_of_isHomogeneous {x : MvPolynomial σ K} {i : ℕ}
    (hx : x.IsHomogeneous i) (d : ℕ) (r : MvPolynomial σ K) :
    homogeneousComponent d (r * x) =
      if i ≤ d then homogeneousComponent (d - i) r * x else 0 := by
  induction r using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : (monomial m c : MvPolynomial σ K).IsHomogeneous m.degree :=
      isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (hm.mul hx), homogeneousComponent_of_mem hm]
    split_ifs <;> first | rfl | omega
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq]
    split_ifs <;> simp [add_mul]

/-- An element of degree `d` of an ideal spanned by polynomials of degree at least `d` is a
combination of those of degree `d`. -/
theorem mem_span_of_mem_ideal_span {G : Set (MvPolynomial σ K)} {d : ℕ}
    (hG : ∀ g ∈ G, ∃ i, d ≤ i ∧ g.IsHomogeneous i) {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous d) (hmem : f ∈ Ideal.span G) :
    f ∈ Submodule.span K {g | g ∈ G ∧ g.IsHomogeneous d} := by
  suffices h : ∀ r, homogeneousComponent d (r * f) ∈
      Submodule.span K {g | g ∈ G ∧ g.IsHomogeneous d} by
    have h' := h 1
    rwa [one_mul, homogeneousComponent_eq_self hf] at h'
  clear hf
  induction hmem using Submodule.span_induction with
  | mem g hg =>
    intro r
    obtain ⟨i, hi, hgi⟩ := hG g hg
    rw [homogeneousComponent_mul_of_isHomogeneous hgi]
    split_ifs with hid
    · obtain rfl : i = d := le_antisymm hid hi
      rw [Nat.sub_self, homogeneousComponent_zero, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hg, hgi⟩)
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => intro r; rw [mul_add, map_add]; exact add_mem (hx r) (hy r)
  | smul a x _ hx => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hx _

section Linear

variable [Fintype σ]

instance finite_homogeneousSubmodule_one :
    Module.Finite K ↥(homogeneousSubmodule σ K 1) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ K 1)

/-- The ideal of a space of linear forms is the kernel of a map to a polynomial ring that is
injective on the linear forms modulo the space. -/
theorem exists_ker_eq_span_linear {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ homogeneousSubmodule σ K 1) :
    ∃ (r : ℕ) (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin r) K),
      (∀ f, ψ f = 0 ↔ f ∈ Ideal.span (W : Set (MvPolynomial σ K))) ∧
        ∀ f ∈ homogeneousSubmodule σ K 1, ψ f = 0 → f ∈ W := by
  classical
  let H := homogeneousSubmodule σ K 1
  let W' : Submodule K H := W.comap H.subtype
  let b := Module.finBasis K (H ⧸ W')
  let lin : (H ⧸ W') →ₗ[K] MvPolynomial (Fin _) K := b.constr K fun k => X k
  choose lift hlift using fun k => W'.mkQ_surjective (b k)
  let sec : (H ⧸ W') →ₗ[K] H := b.constr K lift
  let ψ : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin _) K :=
    aeval fun s => lin (W'.mkQ ⟨X s, isHomogeneous_X K s⟩)
  let θ : MvPolynomial (Fin _) K →ₐ[K] MvPolynomial σ K :=
    aeval fun k => (lift k : MvPolynomial σ K)
  have hlin : ∀ h : H, ψ h = lin (W'.mkQ h) := by
    rintro ⟨f, hf⟩
    have hsum : (⟨f, hf⟩ : H) =
        ∑ a, coeff (Finsupp.single a 1) f • (⟨X a, isHomogeneous_X K a⟩ : H) :=
      Subtype.ext (by simpa using eq_sum_of_isHomogeneous_one hf)
    rw [hsum]
    simp [ψ, map_sum]
  have hθ : θ.toLinearMap ∘ₗ lin = H.subtype ∘ₗ sec :=
    b.ext fun k => by simp [θ, lin, sec]
  have hsec : W'.mkQ ∘ₗ sec = LinearMap.id := b.ext fun k => by simpa [sec] using hlift k
  have hzero : ∀ f : MvPolynomial σ K, ∀ hf : f ∈ H, f ∈ W → ψ f = 0 := by
    intro f hf hfW
    rw [hlin ⟨f, hf⟩, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W').2 (show (⟨f, hf⟩ : H) ∈ W' from hfW), map_zero]
  refine ⟨_, ψ, fun f => ⟨fun hf => ker_le_of_congr ψ θ _ (fun s => ?_) hf, fun hf => ?_⟩,
    fun f hf h => ?_⟩
  · let x : H := ⟨X s, isHomogeneous_X K s⟩
    have h₁ : θ (ψ (X s)) = (sec (W'.mkQ x) : MvPolynomial σ K) := by
      rw [show ψ (X s) = lin (W'.mkQ x) from hlin x]
      exact LinearMap.congr_fun hθ (W'.mkQ x)
    have h₂ : sec (W'.mkQ x) - x ∈ W' := (Submodule.Quotient.eq W').1
      (LinearMap.congr_fun hsec (W'.mkQ x))
    rw [h₁]
    exact Ideal.subset_span h₂
  · have hle : Ideal.span (W : Set (MvPolynomial σ K)) ≤ RingHom.ker ψ :=
      Ideal.span_le.2 fun g hg => hzero g (hW hg) hg
    exact hle hf
  · rw [hlin ⟨f, hf⟩] at h
    have hinj : ∀ q, lin q = 0 → q = 0 := by
      intro q hq
      refine b.ext_elem fun k => ?_
      have hk := congrArg (coeff (Finsupp.single k 1)) hq
      simp only [lin, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
        coeff_sum, coeff_smul, coeff_X, Finsupp.single_left_inj one_ne_zero] at hk
      simpa using hk
    exact (Submodule.Quotient.mk_eq_zero W').1 (hinj _ h)

/-- **A linear form outside a space of linear forms is regular modulo it.** -/
theorem mem_span_of_linear_mul_mem {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ homogeneousSubmodule σ K 1) {f v : MvPolynomial σ K}
    (hf : f ∈ homogeneousSubmodule σ K 1) (hfW : f ∉ W)
    (h : f * v ∈ Ideal.span (W : Set (MvPolynomial σ K))) :
    v ∈ Ideal.span (W : Set (MvPolynomial σ K)) := by
  obtain ⟨r, ψ, hker, hinj⟩ := exists_ker_eq_span_linear hW
  rw [← hker, map_mul] at h
  exact (hker v).1 ((mul_eq_zero.1 h).resolve_left fun h0 => hfW (hinj f hf h0))

end Linear

section Squares

/-- Half of an exponent, rounded down. -/
noncomputable def halfExp (m : C →₀ ℕ) : C →₀ ℕ := m.mapRange (· / 2) rfl

variable [Fintype C] [DecidableEq C]

/-- The coefficients of a polynomial over the polynomials in the squares of the variables, at the
square-free monomials. -/
noncomputable def squareParts :
    MvPolynomial C K →ₗ[K] ((C → Bool) → MvPolynomial C K) :=
  (basisMonomials C K).constr K fun m => Pi.single (parity m) (monomial (halfExp m) 1)

omit [DecidableEq C] in
/-- The value of `squareParts` on a monomial. -/
theorem squareParts_monomial [DecidableEq C] (m : C →₀ ℕ) (r : K) :
    squareParts (monomial m r) = Pi.single (parity m) (monomial (halfExp m) r) := by
  have h : monomial m r = r • basisMonomials C K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, squareParts, Module.Basis.constr_basis, ← Pi.single_smul, smul_monomial,
    smul_eq_mul, mul_one]

/-- `squareParts` commutes with the polynomials in the squares. -/
theorem squareParts_expand_mul (a v : MvPolynomial C K) (ℓ : C → Bool) :
    squareParts (expand 2 a * v) ℓ = a * squareParts v ℓ := by
  induction a using MvPolynomial.induction_on' with
  | monomial m c =>
    induction v using MvPolynomial.induction_on' with
    | monomial k r =>
      rw [expand_monomial, monomial_mul, squareParts_monomial, squareParts_monomial]
      have hp : parity (2 • m + k) = parity k := funext fun a => by simp [parity]
      have hh : halfExp (2 • m + k) = m + halfExp k := by
        ext a
        simp only [halfExp, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul]
        omega
      rw [hp, hh]
      simp only [Pi.single_apply]
      split_ifs <;> simp [monomial_mul]
    | add p q hp hq => rw [mul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hp, hq, mul_add]
  | add p q hp hq => simp [add_mul, hp, hq]

/-- A polynomial from its parts. -/
theorem sum_monomial_mul_expand_squareParts (v : MvPolynomial C K) :
    ∑ ℓ, monomial (labelExp ℓ) 1 * expand 2 (squareParts v ℓ) = v := by
  induction v using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [squareParts_monomial, Fintype.sum_eq_single (parity m) fun ℓ hℓ => by
      rw [Pi.single_eq_of_ne hℓ, map_zero, mul_zero],
      Pi.single_eq_same, expand_monomial, monomial_mul, one_mul]
    congr 2
    ext a
    simp only [Finsupp.add_apply, labelExp_apply, halfExp, Finsupp.smul_apply,
      Finsupp.mapRange_apply, smul_eq_mul, parity]
    rcases Nat.mod_two_eq_zero_or_one (m a) with h | h <;> simp [h] <;> omega
  | add p q hp hq => simp [mul_add, Finset.sum_add_distrib, hp, hq]

/-- **A combination of squares outside a space of them is regular modulo it.** -/
theorem mem_span_expand_of_mul_mem {U : Submodule K (MvPolynomial C K)}
    (hU : U ≤ homogeneousSubmodule C K 1) {f v : MvPolynomial C K}
    (hf : f ∈ homogeneousSubmodule C K 1) (hfU : f ∉ U)
    (h : expand 2 f * v ∈ (Ideal.span (U : Set (MvPolynomial C K))).map (expand 2)) :
    v ∈ (Ideal.span (U : Set (MvPolynomial C K))).map (expand 2) := by
  set I := Ideal.span (U : Set (MvPolynomial C K))
  have hparts : ∀ x ∈ I.map (expand 2), ∀ ℓ, squareParts x ℓ ∈ I := by
    intro x hx
    suffices h' : ∀ r ℓ, squareParts (r * x) ℓ ∈ I by simpa using h' 1
    rw [Ideal.map] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro r ℓ
      rw [mul_comm, squareParts_expand_mul]
      exact I.mul_mem_right _ ha
    | zero => simp
    | add y z _ _ hy hz =>
      intro r ℓ
      rw [mul_add, map_add]
      exact add_mem (hy r ℓ) (hz r ℓ)
    | smul a y _ hy => intro r ℓ; rw [smul_eq_mul, ← mul_assoc]; exact hy _ ℓ
  rw [← sum_monomial_mul_expand_squareParts v]
  refine sum_mem fun ℓ _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
  have h' := hparts _ h ℓ
  rw [squareParts_expand_mul] at h'
  exact mem_span_of_linear_mul_mem hU hf hfU h'

end Squares

end Dowlin
