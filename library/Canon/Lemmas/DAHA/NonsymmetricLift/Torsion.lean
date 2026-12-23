/-
Torsion between stable subspaces over a quantum torus.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.Basic
import Canon.Lemmas.DAHA.RankOneDeformation.NoTorsion
import Mathlib.RingTheory.AdjoinRoot

/-!
# Stable subspaces differing by torsion agree

Over a field in which `q` is no root of unity, let `W` be a subspace stable under `X` and `Y`,
let `G` be finitely many vectors spanning with their `X`-translates a subspace stable under `Y`
modulo `W`, and let each of them be moved into `W` by a non-zero polynomial in `X`.  Then the
quotient is finite-dimensional, so it vanishes.

* `DAHA.RankOne.TorusRep.mem_of_aeval_mem`
-/

open Polynomial

namespace DAHA.RankOne.TorusRep

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {q : kˣ} (ρ : TorusRep k q V)

/-- Vectors moved into a stable subspace by non-zero polynomials in `X` lie in it, when with
their translates they span a space stable under `Y` modulo it. -/
theorem mem_of_aeval_mem (hq : ∀ n : ℕ, 0 < n → ((q : k) ^ 2) ^ n ≠ 1) (W : Submodule k V)
    (hW : ∀ i l, ∀ w ∈ W, ρ.mono i l w ∈ W) (G : Finset V)
    (hY : ∀ g ∈ G, ρ.mono 0 1 g ∈
      Submodule.span k {v | ∃ i, ∃ g ∈ G, ρ.mono i 0 g = v} ⊔ W)
    (hkill : ∀ g ∈ G, ∃ p : k[X], p ≠ 0 ∧ aeval (ρ.mono 1 0) p g ∈ W) :
    ∀ g ∈ G, g ∈ W := by
  let X' : Module.End k (V ⧸ W) := W.mapQ W (ρ.mono 1 0) fun w hw => hW 1 0 w hw
  let Xi : Module.End k (V ⧸ W) := W.mapQ W (ρ.mono (-1) 0) fun w hw => hW (-1) 0 w hw
  let Y' : Module.End k (V ⧸ W) := W.mapQ W (ρ.mono 0 1) fun w hw => hW 0 1 w hw
  let Yi : Module.End k (V ⧸ W) := W.mapQ W (ρ.mono 0 (-1)) fun w hw => hW 0 (-1) w hw
  have hinv : X' * Xi = 1 ∧ Xi * X' = 1 ∧ Y' * Yi = 1 ∧ Yi * Y' = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · refine LinearMap.ext fun x => ?_
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
      simp [X', Xi, Y', Yi, mono_mono_apply, mono_zero_zero_apply]
  let Xu : (Module.End k (V ⧸ W))ˣ := ⟨X', Xi, hinv.1, hinv.2.1⟩
  let Yu : (Module.End k (V ⧸ W))ˣ := ⟨Y', Yi, hinv.2.2.1, hinv.2.2.2⟩
  have hYX : Y' * X' = ((q : k) ^ 2)⁻¹ • (X' * Y') := LinearMap.ext fun x => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    simp [X', Y', mono_mono_apply, Submodule.Quotient.mk_smul, zpow_ofNat]
  have hpow : ∀ (f : k[X]) (v : V),
      aeval X' f (Submodule.Quotient.mk v) = Submodule.Quotient.mk (aeval (ρ.mono 1 0) f v) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial n c =>
      intro v
      have hn : ∀ m, (X' ^ m) (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk ((ρ.mono 1 0 ^ m) v) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
                       rfl
      simp [aeval_monomial, ← Algebra.smul_def, hn, Submodule.Quotient.mk_smul]
  let φ : V ⧸ W → k[X] →ₗ[k] V ⧸ W := fun x =>
    (LinearMap.applyₗ (R := k) x).comp (aeval X').toLinearMap
  let U : Submodule k (V ⧸ W) := G.sup fun g => LinearMap.range (φ (Submodule.Quotient.mk g))
  have hfd : FiniteDimensional k U := by
    refine Finset.sup_induction (p := fun Z : Submodule k (V ⧸ W) => FiniteDimensional k Z)
      inferInstance (fun a ha b hb => inferInstance) fun g hg => ?_
    obtain ⟨p, hp, hpg⟩ := hkill g hg
    have : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
    let χ : AdjoinRoot p →ₗ[k] V ⧸ W :=
      (Submodule.restrictScalars k (Ideal.span {p})).liftQ (φ (Submodule.Quotient.mk g))
        fun f hf => by
          obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
          simp [φ, hpow, (Submodule.Quotient.mk_eq_zero W).2 hpg]
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range χ) ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨AdjoinRoot.mk p f, rfl⟩
  have hUX : ∀ u ∈ U, X' u ∈ U := by
    have hle : U ≤ U.comap X' := Finset.sup_le fun g hg => by
      rintro _ ⟨f, rfl⟩
      refine Finset.le_sup (f := fun g => LinearMap.range (φ (Submodule.Quotient.mk g))) hg
        ⟨Polynomial.X * f, ?_⟩
      simp [φ]
    exact fun u hu => hle hu
  have hUg : ∀ g ∈ G, Submodule.Quotient.mk g ∈ U := fun g hg =>
    Finset.le_sup (f := fun g => LinearMap.range (φ (Submodule.Quotient.mk g))) hg
      ⟨1, by simp [φ]⟩
  have hUz : ∀ i, ∀ g ∈ G, Submodule.Quotient.mk (ρ.mono i 0 g) ∈ U := fun i => by
    induction i with
    | zero => simpa [mono_zero_zero_apply] using hUg
    | succ n ih =>
      intro g hg
      have h := hUX _ (ih g hg)
      simpa [X', mono_mono_apply, add_comm] using h
    | pred n ih =>
      intro g hg
      have h := DAHA.RankOne.inv_mem_of_stable Xu hUX (ih g hg)
      simpa [Xu, Xi, mono_mono_apply, sub_eq_add_neg, add_comm] using h
  have hUY : ∀ u ∈ U, Y' u ∈ U := by
    have hle : U ≤ U.comap Y' := Finset.sup_le fun g hg => by
      rintro _ ⟨f, rfl⟩
      induction f using Polynomial.induction_on with
      | C a =>
        obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.1 (hY g hg)
        have hz' : Submodule.Quotient.mk z ∈ U := by
          have hsub : Submodule.span k {v | ∃ i, ∃ g ∈ G, ρ.mono i 0 g = v} ≤ U.comap W.mkQ := by
            rw [Submodule.span_le]
            rintro _ ⟨i, g, hg, rfl⟩
            exact hUz i g hg
          exact hsub hz
        show Y' (φ _ (Polynomial.C a)) ∈ U
        simp only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_C,
          LinearMap.applyₗ_apply_apply, Module.algebraMap_end_apply, map_smul]
        refine U.smul_mem a ?_
        simp only [Y', Submodule.mapQ_apply]
        rwa [← hzw, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero W).2 hw, add_zero]
      | add f f' hf hf' => simpa only [map_add] using add_mem hf hf'
      | monomial n a h =>
        show Y' (φ _ (Polynomial.C a * Polynomial.X ^ (n + 1))) ∈ U
        rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X]
        simp only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, aeval_X,
          LinearMap.applyₗ_apply_apply, Module.End.mul_apply]
        rw [← Module.End.mul_apply, hYX, LinearMap.smul_apply, Module.End.mul_apply]
        refine U.smul_mem _ (hUX _ ?_)
        simpa [φ] using h
    exact fun u hu => hle hu
  intro g hg
  refine (Submodule.Quotient.mk_eq_zero W).1 (DAHA.RankOne.eq_zero_of_finiteDimensional Xu Yu
    (q := ((q : k) ^ 2)⁻¹) (fun n hn h => hq n hn ?_) hYX hUX hUY (hUg g hg))
  rwa [inv_pow, inv_eq_one] at h

end DAHA.RankOne.TorusRep
