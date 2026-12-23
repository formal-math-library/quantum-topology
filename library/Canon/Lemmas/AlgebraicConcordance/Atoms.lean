/-
Rational forms up to Witt equivalence are sums of rank one forms over number fields.
-/
import Canon.Lemmas.AlgebraicConcordance.Forms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.FieldSimp

/-!
# The rank one decomposition of rational forms

An atom is a monic irreducible polynomial `p ≠ X` with `p ∣ p(-X)` and a nonzero element `c` of
`E = ℚ[X]/(p)` fixed by `σ : x ↦ -x`.  Its form on `E` is `Tr (c (1 + x⁻¹) a σ(b))`: its
symmetric part is `2 Tr (c a σ(b))` and its skew-adjoint automorphism is multiplication by `x`.

## Main definitions

* `AlgConc.Atom`, `AlgConc.Atom.form`.

## Main results

* `AlgConc.exists_atom_decomposition`: every admissible rational form is Witt equivalent to an
  orthogonal sum of atoms.

This file contains lemmas and auxiliary definitions only.
-/

open Module Polynomial

namespace AlgConc

variable {p : ℚ[X]}

/-- The endomorphism of `ℚ[X]/(p)` that negates the root. -/
noncomputable def negRoot (h : p ∣ p.comp (-X)) : AdjoinRoot p →ₐ[ℚ] AdjoinRoot p :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ (AdjoinRoot p)) (-AdjoinRoot.root p) <| by
    obtain ⟨q, hq⟩ := h
    have := congrArg (aeval (AdjoinRoot.root p)) hq
    rw [aeval_comp, map_neg, aeval_X, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self, zero_mul] at this
    exact this

/-- The negation of the root on the class of a polynomial. -/
theorem negRoot_mk (h : p ∣ p.comp (-X)) (f : ℚ[X]) :
    negRoot h (AdjoinRoot.mk p f) = AdjoinRoot.mk p (f.comp (-X)) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, aeval_comp, map_neg, aeval_X,
    ← aeval_algHom_apply, show negRoot h (AdjoinRoot.root p) = -AdjoinRoot.root p from
      AdjoinRoot.liftAlgHom_root _ _ _ _]

/-- The image of the root. -/
theorem negRoot_root (h : p ∣ p.comp (-X)) :
    negRoot h (AdjoinRoot.root p) = -AdjoinRoot.root p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Negating the root twice. -/
theorem negRoot_negRoot (h : p ∣ p.comp (-X)) (a : AdjoinRoot p) : negRoot h (negRoot h a) = a := by
  induction a using AdjoinRoot.induction_on with
  | ih f => rw [negRoot_mk, negRoot_mk, comp_assoc]; simp

/-- The automorphism of `ℚ[X]/(p)` that negates the root. -/
noncomputable def negRootEquiv (h : p ∣ p.comp (-X)) : AdjoinRoot p ≃ₐ[ℚ] AdjoinRoot p :=
  AlgEquiv.ofAlgHom (negRoot h) (negRoot h) (AlgHom.ext (negRoot_negRoot h))
    (AlgHom.ext (negRoot_negRoot h))

/-- A rank one hermitian form over the field of a symmetric irreducible polynomial. -/
structure Atom where
  /-- The polynomial. -/
  p : ℚ[X]
  irreducible : Irreducible p
  monic : p.Monic
  ne_X : p ≠ X
  dvd_comp : p ∣ p.comp (-X)
  /-- The value of the hermitian form. -/
  c : AdjoinRoot p
  c_ne : c ≠ 0
  c_fix : negRoot dvd_comp c = c

namespace Atom

variable (a : Atom)

instance : Fact (Irreducible a.p) := ⟨a.irreducible⟩

instance : FiniteDimensional ℚ (AdjoinRoot a.p) := a.monic.finite_adjoinRoot

instance : CharZero (AdjoinRoot a.p) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot a.p)).injective

/-- The root is not zero. -/
theorem root_ne_zero : AdjoinRoot.root a.p ≠ 0 := by
  intro h
  rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h
  exact a.ne_X (eq_of_monic_of_associated a.monic monic_X
    (a.irreducible.associated_of_dvd Polynomial.irreducible_X h))

/-- The bilinear form `Tr (c (1 + x⁻¹) y σ(z))` of an atom. -/
noncomputable def form : LinearMap.BilinForm ℚ (AdjoinRoot a.p) :=
  LinearMap.BilinForm.comp (Algebra.traceForm ℚ (AdjoinRoot a.p))
    (LinearMap.mulLeft ℚ (a.c * (1 + (AdjoinRoot.root a.p)⁻¹)))
    (negRoot a.dvd_comp).toLinearMap

/-- The value of the form. -/
theorem form_apply (y z : AdjoinRoot a.p) : a.form y z =
    Algebra.trace ℚ (AdjoinRoot a.p)
      (a.c * (1 + (AdjoinRoot.root a.p)⁻¹) * y * negRoot a.dvd_comp z) := rfl

/-- The trace is invariant under negating the root. -/
theorem trace_negRoot (y : AdjoinRoot a.p) :
    Algebra.trace ℚ (AdjoinRoot a.p) (negRoot a.dvd_comp y) =
      Algebra.trace ℚ (AdjoinRoot a.p) y :=
  Algebra.trace_eq_of_algEquiv (negRootEquiv a.dvd_comp) y

/-- The form with its arguments exchanged. -/
theorem form_swap (y z : AdjoinRoot a.p) : a.form z y =
    Algebra.trace ℚ (AdjoinRoot a.p)
      (a.c * (1 - (AdjoinRoot.root a.p)⁻¹) * y * negRoot a.dvd_comp z) := by
  rw [form_apply, ← a.trace_negRoot]
  congr 1
  simp only [map_mul, map_add, map_one, map_inv₀, a.c_fix, negRoot_root, negRoot_negRoot]
  ring

/-- A linear functional `b ↦ Tr (e σ(b))` vanishes only for `e = 0`. -/
theorem eq_zero_of_trace (e : AdjoinRoot a.p)
    (h : ∀ b, Algebra.trace ℚ (AdjoinRoot a.p) (e * negRoot a.dvd_comp b) = 0) : e = 0 :=
  (traceForm_nondegenerate ℚ (AdjoinRoot a.p)).1 e fun y => by
    rw [Algebra.traceForm_apply]
    have := h (negRoot a.dvd_comp y)
    rwa [negRoot_negRoot] at this

/-- The form of an atom is admissible. -/
theorem isAdmissible_form : IsAdmissible a.form := by
  have h2 : (2 : AdjoinRoot a.p) ≠ 0 := two_ne_zero
  constructor <;> intro x hx
  · have h := a.eq_zero_of_trace (2 * a.c * (AdjoinRoot.root a.p)⁻¹ * x) fun b => by
      have := sub_eq_zero.2 (hx b)
      rw [form_apply, a.form_swap x b, ← map_sub] at this
      rw [← this]
      congr 1
      ring
    simpa [h2, a.c_ne, a.root_ne_zero] using h
  · have h := a.eq_zero_of_trace (2 * a.c * x) fun b => by
      have := hx b
      rw [form_apply, a.form_swap x b, ← map_add] at this
      rw [← this]
      congr 1
      ring
    simpa [h2, a.c_ne] using h

end Atom

section Cyclic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
  {s : V →ₗ[ℚ] V} (hs : ∀ x y, B (s x) y - B y (s x) = B x y + B y x)

include hs in
/-- Polynomials in the skew-adjoint map move across the skew part by negating the variable. -/
theorem skew_aeval (f : ℚ[X]) (x y : V) :
    B (aeval s f x) y - B y (aeval s f x) =
      B x (aeval s (f.comp (-X)) y) - B (aeval s (f.comp (-X)) y) x := by
  induction f using Polynomial.induction_on generalizing x y with
  | C r => simp [Module.algebraMap_end_apply]
  | add f g hf hg =>
    simp only [map_add, add_comp, LinearMap.add_apply]
    linear_combination hf x y + hg x y
  | monomial n r h =>
    have e1 : aeval s (C r * X ^ (n + 1)) x = aeval s (C r * X ^ n) (s x) := by
      rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    have e2 : aeval s ((C r * X ^ (n + 1)).comp (-X)) y =
        -s (aeval s ((C r * X ^ n).comp (-X)) y) := by
      have : (C r * X ^ (n + 1)).comp (-X) = -X * (C r * X ^ n).comp (-X) := by
        simp only [mul_comp, C_comp, pow_comp, X_comp]
        ring
      rw [this, map_mul, Module.End.mul_apply, map_neg, aeval_X, LinearMap.neg_apply]
    rw [e1, e2, h]
    set z := aeval s ((C r * X ^ n).comp (-X)) y
    simp only [map_neg, LinearMap.neg_apply]
    linear_combination hs x z - hs z x

include hs in
/-- Polynomials in the skew-adjoint map move across the symmetric part by negating the
variable. -/
theorem symm_aeval (f : ℚ[X]) (x y : V) :
    B (aeval s f x) y + B y (aeval s f x) =
      B x (aeval s (f.comp (-X)) y) + B (aeval s (f.comp (-X)) y) x := by
  rw [← hs]
  have hc : s (aeval s f x) = aeval s f (s x) := by
    have : s * aeval s f = aeval s f * s := by
      have h := congrArg (aeval s) (mul_comm X f)
      rwa [map_mul, map_mul, aeval_X] at h
    exact LinearMap.congr_fun this x
  rw [hc, skew_aeval hs]
  linear_combination hs x (aeval s (f.comp (-X)) y)

variable [FiniteDimensional ℚ V]

include hs in
/-- An admissible form whose automorphism leaves only trivial subspaces invariant is an atom. -/
theorem exists_atom_of_irreducible [Nontrivial V] (hB : IsAdmissible B)
    (hirr : ∀ W : Submodule ℚ V, (∀ w ∈ W, s w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (a : Atom) (e : AdjoinRoot a.p ≃ₗ[ℚ] V), ∀ y z, B (e y) (e z) = a.form y z := by
  have hcomm : ∀ (f : ℚ[X]) x, aeval s f (s x) = s (aeval s f x) := fun f x => by
    have : aeval s f * s = s * aeval s f := by
      have h := congrArg (aeval s) (mul_comm f X)
      rwa [map_mul, map_mul, aeval_X] at h
    exact LinearMap.congr_fun this x
  have hs0 : ∀ x, s x = 0 → x = 0 := fun x hx => hB.symm x fun y => by rw [← hs, hx]; simp
  set p := minpoly ℚ s with hpdef
  have hint : IsIntegral ℚ s := Algebra.IsIntegral.isIntegral s
  have hmon : p.Monic := minpoly.monic hint
  have hp0 : aeval s p = 0 := minpoly.aeval ℚ s
  have hkill : ∀ f : ℚ[X], (∃ x, x ≠ 0 ∧ aeval s f x = 0) → p ∣ f := by
    rintro f ⟨x, hx, hfx⟩
    refine minpoly.dvd ℚ s ?_
    have hinv : ∀ w ∈ LinearMap.ker (aeval s f), s w ∈ LinearMap.ker (aeval s f) := by
      intro w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hcomm, hw, map_zero]
    rcases hirr _ hinv with h | h
    · exact absurd ((Submodule.mem_bot ℚ).1 (h ▸ LinearMap.mem_ker.2 hfx)) hx
    · exact LinearMap.ker_eq_top.1 h
  have hirred : Irreducible p := by
    refine ⟨minpoly.not_isUnit ℚ s, fun f g hfg => ?_⟩
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    by_cases hg : aeval s g u = 0
    · obtain ⟨q, hq⟩ := hkill g ⟨u, hu, hg⟩
      have hg0 : g ≠ 0 := fun h => hmon.ne_zero (by rw [hfg, h, mul_zero])
      refine Or.inl (IsUnit.of_mul_eq_one q (mul_left_cancel₀ hg0 ?_))
      rw [mul_one]
      nth_rw 2 [hq]
      rw [hfg]
      ring
    · obtain ⟨q, hq⟩ := hkill f ⟨_, hg, by
        rw [← Module.End.mul_apply, ← map_mul, ← hfg, hp0, LinearMap.zero_apply]⟩
      have hf0 : f ≠ 0 := fun h => hmon.ne_zero (by rw [hfg, h, zero_mul])
      refine Or.inr (IsUnit.of_mul_eq_one q (mul_left_cancel₀ hf0 ?_))
      rw [mul_one, ← mul_assoc, ← hfg, ← hq]
  have hX : p ≠ X := by
    intro h
    rw [h, aeval_X] at hp0
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    exact hu (hs0 u (LinearMap.congr_fun hp0 u))
  have hdvd : p ∣ p.comp (-X) := by
    refine minpoly.dvd ℚ s (LinearMap.ext fun y => ?_)
    refine hB.skew _ fun x => ?_
    have := skew_aeval hs p x y
    rw [hp0] at this
    simp only [LinearMap.zero_apply, map_zero, sub_self] at this
    exact (sub_eq_zero.1 this.symm).symm
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have : Fact (Irreducible p) := ⟨hirred⟩
  have : FiniteDimensional ℚ (AdjoinRoot p) := hmon.finite_adjoinRoot
  -- evaluation at `u`
  let ev : AdjoinRoot p →ₗ[ℚ] V :=
    (LinearMap.applyₗ u).comp ((aeval s).toLinearMap.comp (AdjoinRoot.modByMonicHom hmon))
  have hev : ∀ f, ev (AdjoinRoot.mk p f) = aeval s f u := fun f => by
    show aeval s (AdjoinRoot.modByMonicHom hmon (AdjoinRoot.mk p f)) u = _
    rw [AdjoinRoot.modByMonicHom_mk, aeval_modByMonic_eq_self_of_root hp0]
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    induction y using AdjoinRoot.induction_on with
    | ih f =>
      rw [hev] at hy
      exact AdjoinRoot.mk_eq_zero.2 (hkill f ⟨u, hu, hy⟩)
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    refine (hirr _ ?_).resolve_left fun h => hu ?_
    · rintro _ ⟨y, rfl⟩
      induction y using AdjoinRoot.induction_on with
      | ih f => exact ⟨AdjoinRoot.mk p (X * f), by
          rw [hev, hev, map_mul, aeval_X, Module.End.mul_apply]⟩
    · have := h ▸ LinearMap.mem_range_self ev (AdjoinRoot.mk p 1)
      rw [Submodule.mem_bot, hev, map_one, Module.End.one_apply] at this
      exact this
  let e := LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩
  have hroot : ∀ y, s (ev y) = ev (AdjoinRoot.root p * y) := fun y => by
    induction y using AdjoinRoot.induction_on with
    | ih f => rw [← AdjoinRoot.mk_X, ← map_mul, hev, hev, map_mul, aeval_X, Module.End.mul_apply]
  -- the symmetric part is a trace
  let φ : Dual ℚ (AdjoinRoot p) := ((B + B.flip).flip u).comp ev
  let c₀ := ((Algebra.traceForm ℚ (AdjoinRoot p)).toDual (traceForm_nondegenerate ℚ _)).symm φ
  have hc₀ : ∀ y, Algebra.trace ℚ (AdjoinRoot p) (c₀ * y) = B (ev y) u + B u (ev y) := fun y => by
    have := LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := traceForm_nondegenerate ℚ (AdjoinRoot p)) φ y
    rw [Algebra.traceForm_apply] at this
    exact this.trans (by simp [φ])
  have hS : ∀ y z, B (ev y) (ev z) + B (ev z) (ev y) =
      Algebra.trace ℚ (AdjoinRoot p) (c₀ * y * negRoot hdvd z) := by
    intro y z
    induction y using AdjoinRoot.induction_on with
    | ih f =>
      induction z using AdjoinRoot.induction_on with
      | ih g =>
        rw [hev g, add_comm, symm_aeval hs, mul_assoc, negRoot_mk, ← map_mul, hc₀, hev, hev,
          mul_comm, map_mul, Module.End.mul_apply, add_comm]
  have hev1 : ev 1 = u := by
    rw [← map_one (AdjoinRoot.mk p), hev, map_one, Module.End.one_apply]
  have hfix : negRoot hdvd c₀ = c₀ := by
    have h0 : ∀ y, Algebra.trace ℚ (AdjoinRoot p) ((negRoot hdvd c₀ - c₀) * y) = 0 := by
      intro y
      have e1 := hS 1 (negRoot hdvd y)
      have e2 := hS (negRoot hdvd y) 1
      rw [negRoot_negRoot, mul_one, hev1] at e1
      rw [map_one (negRoot hdvd), mul_one, hev1,
        ← Algebra.trace_eq_of_algEquiv (negRootEquiv hdvd),
        show negRootEquiv hdvd (c₀ * negRoot hdvd y) = negRoot hdvd c₀ * y by
          show negRoot hdvd _ = _; rw [map_mul, negRoot_negRoot]] at e2
      rw [sub_mul, map_sub, ← e1, ← e2]
      simp [add_comm]
    exact sub_eq_zero.1 ((traceForm_nondegenerate ℚ (AdjoinRoot p)).1 _ fun y => by
      rw [Algebra.traceForm_apply]; exact h0 y)
  have hc0 : c₀ ≠ 0 := by
    intro h
    refine hu (hB.symm u fun v => ?_)
    obtain ⟨y, rfl⟩ := hsurj v
    have := hc₀ y
    rw [h, zero_mul, map_zero] at this
    linear_combination -this
  have : CharZero (AdjoinRoot p) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot p)).injective
  have h2 : (2 : AdjoinRoot p) ≠ 0 := two_ne_zero
  let a : Atom := ⟨p, hirred, hmon, hX, hdvd, c₀ / 2, div_ne_zero hc0 h2, by
    rw [map_div₀, hfix, map_ofNat]⟩
  refine ⟨a, e, fun (y : AdjoinRoot p) (z : AdjoinRoot p) => ?_⟩
  have hr : (AdjoinRoot.root p : AdjoinRoot p) ≠ 0 := a.root_ne_zero
  have e1 := hS y z
  have e2 : B (ev y) (ev z) - B (ev z) (ev y) =
      Algebra.trace ℚ (AdjoinRoot p) (c₀ * ((AdjoinRoot.root p)⁻¹ * y) * negRoot hdvd z) := by
    rw [← hS, ← hs, hroot, mul_inv_cancel_left₀ hr]
  show B (ev y) (ev z) = Algebra.trace ℚ (AdjoinRoot p)
    (c₀ / 2 * (1 + (AdjoinRoot.root p)⁻¹) * y * negRoot hdvd z)
  have e3 : c₀ / 2 * (1 + (AdjoinRoot.root p)⁻¹) * y * negRoot hdvd z = (1 / 2 : ℚ) •
      (c₀ * y * negRoot hdvd z + c₀ * ((AdjoinRoot.root p)⁻¹ * y) * negRoot hdvd z) := by
    rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]
    ring
  rw [e3, map_smul, map_add, ← e1, ← e2, smul_eq_mul]
  ring

end Cyclic

universe u

/-- **Decomposition.**  An admissible rational form is Witt equivalent to a sum of atoms. -/
theorem exists_atom_decomposition {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V) (hB : IsAdmissible B) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Atom), Witt B (piForm fun i => (A i).form) := by
  induction hn : finrank ℚ V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    rcases subsingleton_or_nontrivial V with hV | hV
    · refine ⟨Empty, inferInstance, Empty.elim, ⊥, fun x hx y hy => ?_, ?_⟩
      · rw [(Submodule.mem_bot ℚ).1 hx]
        simp
      · rw [finrank_bot, Module.finrank_prod, finrank_zero_of_subsingleton,
          finrank_zero_of_subsingleton]
    obtain ⟨s, hs, -⟩ := exists_skewAdjoint hB
    -- a minimal invariant subspace
    have hex : ∃ d, ∃ U : Submodule ℚ V, U ≠ ⊥ ∧ (∀ u ∈ U, s u ∈ U) ∧ finrank ℚ U = d :=
      ⟨_, ⊤, top_ne_bot, fun u _ => trivial, rfl⟩
    classical
    obtain ⟨U, hU0, hU, hd⟩ := Nat.find_spec hex
    have hmin : ∀ W : Submodule ℚ V, W ≤ U → (∀ w ∈ W, s w ∈ W) → W = ⊥ ∨ W = U := by
      intro W hW hWs
      by_cases hW0 : W = ⊥
      · exact Or.inl hW0
      refine Or.inr (Submodule.eq_of_le_of_finrank_le hW ?_)
      rw [hd]
      exact Nat.find_min' hex ⟨W, hW0, hWs, rfl⟩
    have hpos : 0 < finrank ℚ U :=
      Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hU0)
    rcases hmin (U ⊓ perp B U) inf_le_left
      (fun w hw => ⟨hU w hw.1, map_mem_perp hs hU hw.2⟩) with h | h
    · -- the subspace splits off
      obtain ⟨hBU, hBP, hdim, hW⟩ := exists_splitting hs hU hB h
      obtain ⟨ι, _, A, hA⟩ := ih _ (by omega) (B.restrict (perp B U)) hBP rfl
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU0
      obtain ⟨a, e, he⟩ := exists_atom_of_irreducible (B := B.restrict U)
        (s := (s : V →ₗ[ℚ] V).restrict hU) (fun x y => hs x y) hBU fun W hW => by
          rcases hmin (W.map U.subtype) (Submodule.map_subtype_le U W) (by
            rintro _ ⟨w, hw, rfl⟩
            exact ⟨_, hW w hw, rfl⟩) with h | h
          · exact Or.inl (Submodule.map_injective_of_injective U.subtype_injective
              (h.trans (Submodule.map_bot _).symm))
          · refine Or.inr (Submodule.map_injective_of_injective U.subtype_injective ?_)
            rw [h, Submodule.map_subtype_top]
      let A' : Option ι → Atom := fun i => i.elim a A
      have hA' : ∀ i, IsAdmissible (A' i).form := fun i => (A' i).isAdmissible_form
      refine ⟨Option ι, inferInstance, A', ?_⟩
      refine Witt.trans hB.skew (hBU.prod hBP).skew (IsAdmissible.pi hA').skew hW ?_
      refine Witt.trans (hBU.prod hBP).skew
        (a.isAdmissible_form.prod (IsAdmissible.pi fun i => (A i).isAdmissible_form)).skew
        (IsAdmissible.pi hA').skew ((Witt.of_equiv e he).symm.prod hA) ?_
      let g : (AdjoinRoot a.p × ∀ i, AdjoinRoot (A i).p) ≃ₗ[ℚ] ∀ i, AdjoinRoot (A' i).p :=
        { toFun := fun x i => match i with
            | none => x.1
            | some i => x.2 i
          map_add' := fun x y => funext fun i => by cases i <;> rfl
          map_smul' := fun r x => funext fun i => by cases i <;> rfl
          invFun := fun x => (x none, fun i => x (some i))
          left_inv := fun x => rfl
          right_inv := fun x => funext fun i => by cases i <;> rfl }
      refine Witt.of_equiv g fun x y => ?_
      rw [piForm_apply, prodForm_apply, piForm_apply, Fintype.sum_option]
      rfl
    · -- the form vanishes on the subspace
      have hle : U ≤ perp B U := inf_eq_left.1 h
      obtain ⟨X, hdim, hBX, hW⟩ := exists_witt_reduction hs hU hB fun u hu v hv =>
        (eq_zero_of_mem_perp hs hU hu (hle hv)).1
      obtain ⟨ι, _, A, hA⟩ := ih _ (by omega) (B.restrict X) hBX rfl
      exact ⟨ι, inferInstance, A, Witt.trans hB.skew hBX.skew
        (IsAdmissible.pi fun i => (A i).isAdmissible_form).skew hW hA⟩

end AlgConc
