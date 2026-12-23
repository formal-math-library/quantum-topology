import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.LaurentPolynomial.FoxMilnor
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# The value at `1` of an Alexander polynomial

Let `G` be a group whose abelianisation is infinite cyclic, `φ : G → ℤ` the projection.  Then
`T - 1` acts surjectively on the Alexander module `M` of `(G, φ)`: modulo `(T - 1) M` the
conjugation action of `G` on the kernel of `φ` is trivial, so that `g ↦ [g * t ^ (-φ g)]` is a
homomorphism from `G` to the commutative group `M / (T - 1) M`; it kills the commutator subgroup,
which is the kernel of `φ`.  If `M` is finitely generated, Nakayama's lemma gives a Laurent
polynomial `a` with `a(1) = 1` and `a • M = 0`.  Consequently:

* a finitely generated Alexander module is a torsion module (`Alexander.Module.isTorsion`);
* an Alexander polynomial `Δ` of a group or of a space is `0` (when the Alexander module has no
  finite presentation) or satisfies `Δ(1) = ± 1` (`Alexander.IsAlexanderPolynomial.eval₂_one`);
* in the second case `Δ(-1)` is odd (`Alexander.IsAlexanderPolynomial.odd_eval₂_neg_one`): the
  determinant of a knot is odd.
-/

open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- For `t` with `φ t` the generator, every `g : G` is the product of an element of the kernel of
`φ` and a power of `t`. -/
theorem mul_zpow_neg_mem_ker {t : G} (ht : φ t = Multiplicative.ofAdd 1) (g : G) :
    g * t ^ (-(φ g).toAdd) ∈ φ.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_zpow, ht]
  apply Multiplicative.toAdd.injective
  simp

/-- **The variable minus one acts surjectively on the Alexander module.**  If the kernel of `φ`
is the commutator subgroup of `G`, that is, if the abelianisation of `G` is infinite cyclic, then
`x ↦ T • x - x` is a surjective endomorphism of the Alexander module of `(G, φ)`. -/
theorem Module.surjective_T_smul_sub (hker : φ.ker = commutator G) :
    Function.Surjective fun x : Alexander.Module φ hφ => (T 1 : ℤ[T;T⁻¹]) • x - x := by
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  set S : Submodule ℤ[T;T⁻¹] (Alexander.Module φ hφ) :=
    LinearMap.range (LinearMap.lsmul ℤ[T;T⁻¹] (Alexander.Module φ hφ) (T 1 - 1)) with hS
  have h1 : ∀ y : Alexander.Module φ hφ, S.mkQ ((T 1 : ℤ[T;T⁻¹]) • y) = S.mkQ y := by
    intro y
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, by rw [LinearMap.lsmul_apply, sub_smul, one_smul]⟩
  have hT : ∀ (n : ℤ) (x : Alexander.Module φ hφ),
      S.mkQ ((T n : ℤ[T;T⁻¹]) • x) = S.mkQ x := by
    intro n x
    induction n using Int.induction_on with
    | zero => rw [T_zero, one_smul]
    | succ i ih => rw [add_comm, T_add, mul_smul, h1, ih]
    | pred i ih =>
      rw [← h1, ← mul_smul, ← T_add]
      have : (1 : ℤ) + (-(i : ℤ) - 1) = -i := by ring
      rw [this, ih]
  let Ψ : G →* Multiplicative ((Alexander.Module φ hφ) ⧸ S) :=
    { toFun := fun g => Multiplicative.ofAdd
        (S.mkQ (Module.mk φ hφ ⟨g * t ^ (-(φ g).toAdd), mul_zpow_neg_mem_ker φ ht g⟩))
      map_one' := by
        have : (⟨1 * t ^ (-(φ 1).toAdd), mul_zpow_neg_mem_ker φ ht 1⟩ : φ.ker) = 1 := by
          apply Subtype.ext
          simp
        rw [this, Module.mk_one, map_zero]
        rfl
      map_mul' := fun g h => by
        have key : (⟨g * h * t ^ (-(φ (g * h)).toAdd), mul_zpow_neg_mem_ker φ ht (g * h)⟩ : φ.ker) =
            ⟨g * t ^ (-(φ g).toAdd), mul_zpow_neg_mem_ker φ ht g⟩ *
              ⟨t ^ (φ g).toAdd * (h * t ^ (-(φ h).toAdd)) * (t ^ (φ g).toAdd)⁻¹,
                (MonoidHom.normal_ker φ).conj_mem _ (mul_zpow_neg_mem_ker φ ht h) _⟩ := by
          apply Subtype.ext
          change g * h * t ^ (-(φ (g * h)).toAdd) =
            g * t ^ (-(φ g).toAdd) *
              (t ^ (φ g).toAdd * (h * t ^ (-(φ h).toAdd)) * (t ^ (φ g).toAdd)⁻¹)
          rw [map_mul, toAdd_mul, neg_add, zpow_add, zpow_neg, zpow_neg]
          group
        have h2 := T_smul_mk φ hφ (t ^ (φ g).toAdd)
          ⟨h * t ^ (-(φ h).toAdd), mul_zpow_neg_mem_ker φ ht h⟩
        rw [key, Module.mk_mul, map_add, ← h2, hT]
        rfl }
  intro x
  induction x using Module.induction_on with
  | h k =>
    have hk : (k : G) ∈ commutator G := hker ▸ k.2
    have hΨ : Ψ k = 1 := Abelianization.commutator_subset_ker Ψ hk
    have hk1 : φ k = 1 := k.2
    have hk2 : (⟨(k : G) * t ^ (-(φ k).toAdd), mul_zpow_neg_mem_ker φ ht k⟩ : φ.ker) = k := by
      apply Subtype.ext
      simp [hk1]
    have h3 : S.mkQ (Module.mk φ hφ k) = 0 := by
      have := congrArg Multiplicative.toAdd hΨ
      rw [← hk2]
      exact this
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
    obtain ⟨y, hy⟩ := h3
    refine ⟨y, ?_⟩
    rw [← hy, LinearMap.lsmul_apply, sub_smul, one_smul]

section Order

variable {M : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- **Nakayama's lemma for `T - 1`.**  If `T - 1` acts surjectively on a finitely generated
module `M` over the Laurent polynomials, then `M` is annihilated by a Laurent polynomial whose
value at `1` is `1`. -/
theorem exists_eval₂_one_eq_one_and_forall_smul_eq_zero [Module.Finite ℤ[T;T⁻¹] M]
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) :
    ∃ a : ℤ[T;T⁻¹], eval₂ (RingHom.id ℤ) 1 a = 1 ∧ ∀ x : M, a • x = 0 := by
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) ⊤ (Module.Finite.fg_top (R := ℤ[T;T⁻¹]) (M := M)) (by
      intro x _
      obtain ⟨y, rfl⟩ := h x
      have : (T 1 : ℤ[T;T⁻¹]) • y - y = (T 1 - 1 : ℤ[T;T⁻¹]) • y := by rw [sub_smul, one_smul]
      change (T 1 : ℤ[T;T⁻¹]) • y - y ∈ _
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
  refine ⟨a, ?_, fun x => ha' x Submodule.mem_top⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
  have h2 := congrArg (eval₂ (RingHom.id ℤ) 1) hc
  rw [map_sub, map_mul, map_sub, map_one, eval₂_T, one_zpow, Units.val_one, sub_self,
    zero_mul, sub_eq_zero] at h2
  exact h2

/-- A finitely generated module over the Laurent polynomials on which `T - 1` acts surjectively
is a torsion module. -/
theorem isTorsion_of_surjective [Module.Finite ℤ[T;T⁻¹] M]
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) :
    Module.IsTorsion ℤ[T;T⁻¹] M := by
  obtain ⟨a, ha, ha'⟩ := exists_eval₂_one_eq_one_and_forall_smul_eq_zero h
  have h0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact zero_ne_one ha
  exact fun {x} => ⟨⟨a, mem_nonZeroDivisors_of_ne_zero h0⟩, ha' x⟩

/-- **Orders take the value `± 1` at `1`.**  Let `M` be a module over the Laurent polynomials
with a finite presentation, on which `T - 1` acts surjectively.  Then every order `Δ` of `M`
satisfies `Δ(1) = ± 1`; in particular `Δ ≠ 0`. -/
theorem eval₂_one_of_isOrder_of_isPresentationMatrix
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] M Δ) {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] M P) :
    eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1 := by
  obtain ⟨p, hp, hker⟩ := hP
  have : Module.Finite ℤ[T;T⁻¹] M := Module.Finite.of_surjective p hp
  obtain ⟨a, ha1, ha'⟩ := exists_eval₂_one_eq_one_and_forall_smul_eq_zero h
  have hdvd := hΔ.1.dvd_prod_of_smul_eq_zero p hker hp (fun _ => a) (fun i => ha' _)
  rw [Finset.prod_const] at hdvd
  have h3 := map_dvd (eval₂ (RingHom.id ℤ) 1) hdvd
  rw [map_pow, ha1, one_pow] at h3
  exact Int.isUnit_iff.1 (isUnit_of_dvd_one h3)

/-- Let `M` be a module over the Laurent polynomials on which `T - 1` acts surjectively.  Every
nonzero order `Δ` of `M` satisfies `Δ(1) = ± 1`.  (The order is `0` when `M` has no finite
presentation.) -/
theorem eval₂_one_of_isOrder_of_ne_zero
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1 := by
  by_cases hex : ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]),
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] M P
  · obtain ⟨s, r, P, hP⟩ := hex
    exact eval₂_one_of_isOrder_of_isPresentationMatrix h hΔ hP
  · refine absurd ?_ h0
    have hz : _root_.Module.IsOrderB ℤ[T;T⁻¹] M 0 :=
      _root_.Module.isOrder_zero_of_forall_not_isPresentationMatrix
        fun s r P hP => hex ⟨s, r, P, hP⟩
    exact associated_zero_iff_eq_zero Δ |>.1 (hΔ.associated hz)

end Order

/-- **Knot modules are torsion modules.**  If the kernel of `φ` is the commutator subgroup of
`G` and the Alexander module of `(G, φ)` is finitely generated, then it is a torsion module. -/
theorem Module.isTorsion (hker : φ.ker = commutator G)
    [Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ)] :
    Module.IsTorsion ℤ[T;T⁻¹] (Alexander.Module φ hφ) :=
  isTorsion_of_surjective (Module.surjective_T_smul_sub φ hφ hker)

/-- **The value at `1` of the Alexander polynomial of a group.**  A nonzero Alexander polynomial
`Δ` of a group satisfies `Δ(1) = ± 1`. -/
theorem IsAlexanderPolynomialOfGroup.eval₂_one {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomialOfGroup G Δ) (h0 : Δ ≠ 0) :
    eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1 := by
  obtain ⟨φ, hφ, hker, hΔ⟩ := h
  exact eval₂_one_of_isOrder_of_ne_zero (Module.surjective_T_smul_sub φ hφ hker) hΔ h0

/-- **The value at `1` of the Alexander polynomial.**  A nonzero Alexander polynomial `Δ` of a
space, for instance of the complement of a knot, satisfies `Δ(1) = ± 1`. -/
theorem IsAlexanderPolynomial.eval₂_one {C : Type*} [TopologicalSpace C] {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial C Δ) (h0 : Δ ≠ 0) :
    eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1 := by
  obtain ⟨-, x, hx⟩ := h
  exact IsAlexanderPolynomialOfGroup.eval₂_one hx h0

/-- **The determinant is odd.**  The value at `-1` of a nonzero Alexander polynomial of a space
is an odd integer. -/
theorem IsAlexanderPolynomial.odd_eval₂_neg_one {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) (h0 : Δ ≠ 0) :
    Odd (eval₂ (RingHom.id ℤ) (-1) Δ) :=
  odd_eval₂_neg_one_of_eval₂_one (h.eval₂_one h0)

end Alexander
