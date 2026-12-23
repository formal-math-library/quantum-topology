/-
The homology sequence of a short exact sequence of complexes with an action of `U`.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Algebra.Exact.Basic

/-!
# Maps and exact sequences on the homology of an endomorphism commuting with `U`

A linear map of modules that carries cycles to cycles and boundaries to boundaries, and commutes
with `U` up to boundaries, gives a map of `HeegaardFloer.polynomialHomology` linear over the
polynomials.  A split short exact sequence of such modules, the middle differential squaring to
zero, gives an exact triangle of such maps.

## Main results

* `FloerAnalysis.PolynomialHomology.exists_map`: the induced map.
* `FloerAnalysis.PolynomialHomology.exists_exact`: the exact triangle, with its three maps on
  cycles.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

namespace FloerAnalysis.PolynomialHomology

variable {R : Type*} [CommRing R]
  {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  {U δ : Module.End R M} {U' δ' : Module.End R N} {U'' δ'' : Module.End R P}

/-- Cycles with the same class differ by a boundary. -/
theorem sub_mem_range (h : Commute U δ) {v w : M} {hv : δ v = 0} {hw : δ w = 0}
    (he : cycleClass h v hv = cycleClass h w hw) : v - w ∈ LinearMap.range δ := by
  have := (Submodule.Quotient.eq _).1 he
  rw [Submodule.submoduleOf, Submodule.mem_comap, map_sub] at this
  exact (mem_span_range h).1 (by simpa [map_sub] using this)

/-- The class of a sum is the sum of the classes. -/
theorem cycleClass_add (h : Commute U δ) (v w : M) (hv : δ v = 0) (hw : δ w = 0) :
    cycleClass h (v + w) (by rw [map_add, hv, hw, add_zero]) =
      cycleClass h v hv + cycleClass h w hw :=
  congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ v w))

/-- A scalar acts on a class as on the cycle. -/
theorem C_smul_cycleClass (h : Commute U δ) (r : R) (v : M) (hv : δ v = 0) :
    (C r : R[X]) • cycleClass h v hv =
      cycleClass h (r • v) (by rw [map_smul, hv, smul_zero]) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- The variable acts on a class as `U` on the cycle. -/
theorem X_smul_cycleClass (h : Commute U δ) (v : M) (hv : δ v = 0) :
    (X : R[X]) • cycleClass h v hv =
      cycleClass h (U v) (by simpa using pow_apply_cycle h hv 1) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval'.X_smul_of _ _))

/-- A map that carries cycles to cycles and boundaries to boundaries and commutes with `U` up to
boundaries induces a map of the homology modules over the polynomials. -/
theorem exists_map (h : Commute U δ) (h' : Commute U' δ') (f : M →ₗ[R] N)
    (hcyc : ∀ v, δ v = 0 → δ' (f v) = 0) (hbd : ∀ v, f (δ v) ∈ LinearMap.range δ')
    (hU : ∀ v, δ v = 0 → f (U v) - U' (f v) ∈ LinearMap.range δ') :
    ∃ Φ : polynomialHomology U δ →ₗ[R[X]] polynomialHomology U' δ',
      ∀ v hv, Φ (cycleClass h v hv) = cycleClass h' (f v) (hcyc v hv) := by
  choose rep hrep hrep' using exists_cycleClass_eq h
  let g : polynomialHomology U δ → polynomialHomology U' δ' :=
    fun c => cycleClass h' (f (rep c)) (hcyc _ (hrep c))
  have hg : ∀ v hv, g (cycleClass h v hv) = cycleClass h' (f v) (hcyc v hv) := fun v hv => by
    obtain ⟨e, he⟩ := sub_mem_range h (hrep' (cycleClass h v hv))
    exact cycleClass_eq h' (by rw [← map_sub, ← he]; exact hbd e)
  have hadd : ∀ a b, g (a + b) = g a + g b := fun a b => by
    conv_lhs => rw [← hrep' a, ← hrep' b, ← cycleClass_add h _ _ (hrep a) (hrep b), hg]
    simp only [map_add]
    exact cycleClass_add h' _ _ _ _
  refine ⟨{ toFun := g, map_add' := hadd, map_smul' := fun Q a => ?_ }, hg⟩
  rw [RingHom.id_apply]
  induction Q using Polynomial.induction_on generalizing a with
  | C r =>
    conv_lhs => rw [← hrep' a, C_smul_cycleClass h, hg]
    simp only [map_smul]
    exact (C_smul_cycleClass h' r _ _).symm
  | add p q hp hq => rw [add_smul, hadd, hp, hq, add_smul]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, mul_smul (C r * X ^ n), mul_smul (C r * X ^ n), ih]
    congr 1
    conv_lhs => rw [← hrep' a, X_smul_cycleClass h, hg]
    rw [show g a = cycleClass h' (f (rep a)) (hcyc _ (hrep a)) from rfl, X_smul_cycleClass h']
    exact cycleClass_eq h' (hU _ (hrep a))

/-- A split short exact sequence of complexes, with middle differential of square zero, gives an
exact triangle on homology, linear over the polynomials; `r` splits `ι` and `s` splits `π`. -/
theorem exists_exact (hA : Commute U δ) (hB : Commute U' δ') (hC : Commute U'' δ'')
    (ι : M →ₗ[R] N) (π : N →ₗ[R] P) (s : P →ₗ[R] N) (r : N →ₗ[R] M)
    (hsq : ∀ v, δ' (δ' v) = 0) (hιδ : ∀ v, ι (δ v) = δ' (ι v))
    (hπδ : ∀ v, π (δ' v) = δ'' (π v)) (hιU : ∀ v, ι (U v) = U' (ι v))
    (hπU : ∀ v, π (U' v) = U'' (π v)) (hrι : ∀ v, r (ι v) = v) (hπι : ∀ v, π (ι v) = 0)
    (hπs : ∀ v, π (s v) = v) (hsplit : ∀ v, ι (r v) + s (π v) = v) :
    ∃ (i : polynomialHomology U δ →ₗ[R[X]] polynomialHomology U' δ')
      (p : polynomialHomology U' δ' →ₗ[R[X]] polynomialHomology U'' δ'')
      (k : polynomialHomology U'' δ'' →ₗ[R[X]] polynomialHomology U δ),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      (∀ v hv, i (cycleClass hA v hv) =
        cycleClass hB (ι v) (by rw [← hιδ, hv, map_zero])) ∧
      (∀ v hv, p (cycleClass hB v hv) =
        cycleClass hC (π v) (by rw [← hπδ, hv, map_zero])) := by
  have hker : ∀ v, π v = 0 → ι (r v) = v := fun v hv => by simpa [hv] using hsplit v
  have hdd : ∀ c, δ'' c = 0 → ι (r (δ' (s c))) = δ' (s c) := fun c hc =>
    hker _ (by rw [hπδ, hπs, hc])
  have hcycr : ∀ c, δ'' c = 0 → δ (r (δ' (s c))) = 0 := fun c hc => by
    have := congrArg r (show ι (δ (r (δ' (s c)))) = 0 by rw [hιδ, hdd c hc, hsq])
    rwa [hrι, map_zero] at this
  have hs' : ∀ e, s (δ'' e) = δ' (s e) - ι (r (δ' (s e))) := fun e => by
    have := hsplit (δ' (s e))
    rw [hπδ, hπs] at this
    exact eq_sub_of_add_eq' this
  obtain ⟨i, hi⟩ := exists_map hA hB ι (fun v hv => by rw [← hιδ, hv, map_zero])
    (fun v => ⟨ι v, (hιδ v).symm⟩) (fun v _ => by rw [hιU, sub_self]; exact zero_mem _)
  obtain ⟨p, hp⟩ := exists_map hB hC π (fun v hv => by rw [← hπδ, hv, map_zero])
    (fun v => ⟨π v, (hπδ v).symm⟩) (fun v _ => by rw [hπU, sub_self]; exact zero_mem _)
  obtain ⟨k, hk⟩ := exists_map hC hA (r ∘ₗ δ' ∘ₗ s) hcycr
    (fun e => ⟨-r (δ' (s e)), by
      have : δ' (s (δ'' e)) = ι (δ (-r (δ' (s e)))) := by
        rw [hs', map_sub, hsq, map_neg, map_neg, hιδ, zero_sub]
      simp only [LinearMap.comp_apply, this, hrι]⟩)
    (fun c hc => by
      set a := r (s (U'' c) - U' (s c)) with ha
      have hd : s (U'' c) = U' (s c) + ι a := by
        rw [ha, hker _ (by rw [map_sub, hπs, hπU, hπs, sub_self]), add_sub_cancel]
      refine ⟨a, ?_⟩
      have hcomm : δ' (U' (s c)) = ι (U (r (δ' (s c)))) := by
        rw [hιU, hdd c hc, ← Module.End.mul_apply, ← hB.eq, Module.End.mul_apply]
      simp only [LinearMap.comp_apply, hd, map_add, hcomm, ← hιδ, hrι, add_sub_cancel_left])
  refine ⟨i, p, k, fun b => ⟨fun hb => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩,
    fun a => ⟨fun ha => ?_, ?_⟩, hi, hp⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hB b
    rw [hp] at hb
    obtain ⟨e, he⟩ := (cycleClass_eq_zero hC).1 hb
    have h0 : π (v - δ' (s e)) = 0 := by rw [map_sub, hπδ, hπs, he, sub_self]
    refine ⟨cycleClass hA (r (v - δ' (s e))) ?_, (hi _ _).trans (cycleClass_eq hB ?_)⟩
    · have := congrArg r (show ι (δ (r (v - δ' (s e)))) = 0 by
        rw [hιδ, hker _ h0, map_sub, hv, hsq, sub_zero])
      rwa [hrι, map_zero] at this
    · rw [hker _ h0]
      exact ⟨-s e, by rw [map_neg]; abel⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hA a
    rw [hi, hp]
    exact (cycleClass_eq_zero hC).2 (by rw [hπι]; exact zero_mem _)
  · obtain ⟨c, hc, rfl⟩ := exists_cycleClass_eq hC x
    rw [hk] at hx
    obtain ⟨e, he⟩ := (cycleClass_eq_zero hA).1 hx
    simp only [LinearMap.comp_apply] at he
    refine ⟨cycleClass hB (s c - ι e) (by rw [map_sub, ← hιδ, he, hdd c hc, sub_self]),
      (hp _ _).trans (cycleClass_eq hC ?_)⟩
    rw [map_sub, hπs, hπι, sub_zero, sub_self]
    exact zero_mem _
  · rintro ⟨b, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hB b
    rw [hp, hk]
    refine (cycleClass_eq_zero hA).2 ⟨-r v, ?_⟩
    have : s (π v) = v - ι (r v) := eq_sub_of_add_eq' (hsplit v)
    simp only [LinearMap.comp_apply, this, map_sub, hv, ← hιδ, hrι, map_neg, zero_sub]
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hA a
    rw [hi] at ha
    obtain ⟨e, he⟩ := (cycleClass_eq_zero hB).1 ha
    refine ⟨cycleClass hC (π e) (by rw [← hπδ, he, hπι]), (hk _ _).trans (cycleClass_eq hA ?_)⟩
    have : s (π e) = e - ι (r e) := eq_sub_of_add_eq' (hsplit e)
    refine ⟨-r e, ?_⟩
    simp only [LinearMap.comp_apply, this, map_sub, he, ← hιδ, hrι, map_neg]
    abel
  · rintro ⟨x, rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_cycleClass_eq hC x
    rw [hk, hi]
    exact (cycleClass_eq_zero hB).2 ⟨s c, (hdd c hc).symm⟩

end FloerAnalysis.PolynomialHomology
