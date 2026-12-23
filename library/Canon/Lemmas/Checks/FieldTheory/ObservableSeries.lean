/-
Quantum observables as formal series of classical observables.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A flat deformation consists of series of classical observables

A flat and complete module over `ℝ[[ħ]]` is known from its reduction modulo `ħ`: it is the module
of formal series with coefficients in the reduction.  So the values of a flat deformation of the
classical observables are, as modules, the series `∑ ħⁿ Oₙ` of classical observables of the same
open set and degree, and the reduction is the term of order zero.

## Main results

* `Checks.ObservableSeries.exists_linearEquiv_series`: complete modules without torsion.
* `Checks.ObservableSeries.exists_linearEquiv_observables`: the values of a flat deformation.
-/

open PowerSeries FormalHom TopologicalSpace

noncomputable section

namespace Checks.ObservableSeries

section Module

variable {K N V : Type*} [Field K] [AddCommGroup N] [Module K⟦X⟧ N] [AddCommGroup V] [Module K V]

/-- An additive map that reduces modulo `X` takes a combination with constant coefficients to the
combination of the values. -/
theorem map_linearCombination {ι : Type*} (ρ : N →+ V)
    (hm : ∀ (c : K⟦X⟧) a, ρ (c • a) = constantCoeff c • ρ a) (e : ι → N) (c : ι →₀ K) :
    ρ (Finsupp.linearCombination K⟦X⟧ e (Finsupp.mapRange C (map_zero C) c)) =
      Finsupp.linearCombination K (fun i => ρ (e i)) c := by
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (f := C) (h := fun i (a : K⟦X⟧) => a • e i)
      (fun i => zero_smul _ _), Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hm, constantCoeff_C]

/-- **A complete module without torsion is the module of series over its reduction modulo `X`.** -/
theorem exists_linearEquiv_series [IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) N]
    (hX : ∀ v : N, (X : K⟦X⟧) • v = 0 → v = 0) (ρ : N →+ V) (hρ : Function.Surjective ρ)
    (hm : ∀ (c : K⟦X⟧) a, ρ (c • a) = constantCoeff c • ρ a)
    (h0 : ∀ a, ρ a = 0 → ∃ b, a = (X : K⟦X⟧) • b) :
    ∃ f : N ≃ₗ[K⟦X⟧] Series V, ∀ a, (f a).coeff 0 = ρ a := by
  let b := Module.Basis.ofVectorSpace K V
  choose e he using fun i => hρ (b i)
  have hb : (fun i => ρ (e i)) = b := funext he
  have hspan : ∀ x : N, ∃ y : N, x = Finsupp.linearCombination K⟦X⟧ e
      (Finsupp.mapRange C (map_zero C) (b.repr (ρ x))) + (X : K⟦X⟧) • y := fun x => by
    obtain ⟨y, hy⟩ := h0 (x - Finsupp.linearCombination K⟦X⟧ e
      (Finsupp.mapRange C (map_zero C) (b.repr (ρ x)))) (by
        rw [map_sub, map_linearCombination ρ hm, hb, b.linearCombination_repr, sub_self])
    exact ⟨y, sub_eq_iff_eq_add'.1 hy⟩
  obtain ⟨g, hg⟩ := Series.exists_linearEquiv_of_span_of_indep hX e
    (fun x => ⟨_, hspan x⟩) fun c ⟨y, hy⟩ => linearIndependent_iff.1 b.linearIndependent c (by
      rw [← hb, ← map_linearCombination ρ hm, hy, hm, constantCoeff_X, zero_smul])
  let s : Series (Module.Basis.ofVectorSpaceIndex K V →₀ K) ≃ₗ[K⟦X⟧] Series V :=
    LinearEquiv.ofLinearMap (Series.ofHom (const b.repr.symm.toLinearMap))
      (Series.ofHom (const b.repr.toLinearMap))
      (by rw [← Series.ofHom_comp, const_comp_const, LinearEquiv.symm_comp, Series.ofHom_const_id])
      (by rw [← Series.ofHom_comp, const_comp_const, LinearEquiv.comp_symm, Series.ofHom_const_id])
  let f := g.symm.trans s
  let σ : N →+ V := (Pi.evalAddMonoidHom (fun _ : ℕ => V) 0).comp f.toAddEquiv.toAddMonoidHom
  have hσ : ∀ (c : K⟦X⟧) a, σ (c • a) = constantCoeff c • σ a := fun c a => by
    show (f (c • a)).coeff 0 = constantCoeff c • (f a).coeff 0
    rw [map_smul, Series.coeff_zero_smul]
  have hσe : (fun i => σ (e i)) = b := funext fun i => by
    show (s (g.symm (e i))).coeff 0 = b i
    rw [← hg, g.symm_apply_apply]
    show applySeries (const b.repr.symm.toLinearMap) _ 0 = b i
    rw [Series.coeff_mk, applySeries_single, const_zero]
    exact b.repr_symm_single_one i
  refine ⟨f, fun a => ?_⟩
  obtain ⟨y, hy⟩ := hspan a
  show σ a = ρ a
  rw [hy, map_add, map_add, map_linearCombination σ hσ, map_linearCombination ρ hm, hσe, hb, hσ, hm,
    constantCoeff_X, zero_smul, zero_smul]

end Module

universe u

open BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} [SecondCountableTopology M]

/-- **The values of a flat deformation are the formal series in `ħ` of classical observables** of
the same open set and degree; the reduction is the term of order zero. -/
theorem exists_linearEquiv_observables {I : Quantisation G}
    {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle} (h : I.IsFlatDeformation F e π) (U : Opens M)
    (p : ℤ) :
    ∃ (V : Submodule ℝ (Jet T.bundle))
      (f : (F.obj U).X p ≃ₗ[PowerSeries ℝ] FormalHom.Series V),
      (V : Set (Jet T.bundle)) = {O | IsClassicalObservable (U : Set M) p O} ∧
        ∀ a, ((f a).coeff 0 : Jet T.bundle) = π U p a := by
  have hr := h.isReductionModHbar
  let V : Submodule ℝ (Jet T.bundle) :=
    { (π U p).range with
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨(C c : PowerSeries ℝ) • a, by rw [hr.map_smul, constantCoeff_C]⟩ }
  have := h.flat U p
  have := h.isAdicComplete U p
  obtain ⟨f, hf⟩ := exists_linearEquiv_series (V := V)
    (fun v hv => (smul_eq_zero.1 hv).resolve_left X_ne_zero)
    ((π U p).codRestrict V fun a => ⟨a, rfl⟩) (fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩)
    (fun c a => Subtype.ext (hr.map_smul U p c a))
    fun a ha => (hr.eq_zero_iff U p a).1 (congrArg Subtype.val ha)
  exact ⟨V, f, hr.range_eq U p, fun a => congrArg Subtype.val (hf a)⟩

end Checks.ObservableSeries

end
