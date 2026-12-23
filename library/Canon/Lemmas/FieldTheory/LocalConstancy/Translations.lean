/-
Local constancy of classical observables on Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Basic
import Canon.Lemmas.FieldTheory.LocalConstancy.ClassicalBalls
import Canon.Lemmas.FieldTheory.LocalConstancy.Dilations
import Canon.Lemmas.FieldTheory.LocalConstancy.LineConstancy

/-!
# Classical observables of topological theories

The classical observables on `ℝⁿ` need not be locally constant when only the translations act
trivially up to homotopy.  They are on the line, by ellipticity alone, and in higher dimension when
the dilations act in this way too or when the homotopies keep the observables that vanish at the
zero field: then the linear functionals carry a trivialised action of the translations themselves.
The differential of the observables may be any Hamiltonian one.

## Main results

* `BVTheory.IsClassicalObservable.apply_zero`: only observables of degree zero have a value at the
  zero field.
* `BVTheory.IsHamiltonianDifferential.isLocallyConstantOnBalls`: local constancy.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace Set

noncomputable section

namespace BVTheory

/-- Classical observables of degree other than zero vanish at the zero field. -/
theorem IsClassicalObservable.apply_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    {E : FieldBundle n M} {U : Set M} {p : ℤ} {O : Jet E} (hO : IsClassicalObservable U p O)
    (hp : p ≠ 0) : O 0 = 0 :=
  (hO.isOfDegree 0).eq_zero (hO.isDistribution 0) (hO.hasCompactSupportIn 0).isCompact_distSupport
    fun α => by simpa [FieldBundle.wordDegree] using hp

namespace IsHamiltonianDifferential

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
  {d : Jet T.bundle → Jet T.bundle} (hd : IsHamiltonianDifferential T d)
  {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}
  (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul d)
include hd hF

/-- The classical observables reduce to themselves. -/
theorem isReduction : IsReduction (T.bracket 1).toFieldOp F (fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
      fun U p => (e U p).toAddMonoidHom where
  range_eq := hF.range_eq
  map_smul U p := (e U p).map_smul
  map_eq_zero {U _ p _} D _ h := by
    rw [hF.injective U p (h.trans (map_zero (e U p)).symm), map_zero, map_zero]
  map_d U p a h := by
    have hO : IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p (e U p a) :=
      (hF.range_eq U p).subset ⟨a, rfl⟩
    exact (congrArg (fun O : Jet T.bundle => O 0 = 0 ∧ O 1 = _) (hF.map_d U p a)).mpr
      (hd.linear_part U.isOpen hO h)
  map_extend := hF.map_extend
  map_mul := hF.map_mul
  mem_probe p s := ⟨s, rfl⟩
  exists_bounded_lift p B hB hb := by
    refine ⟨e ⊤ p ⁻¹' B, ?_, image_preimage_eq_of_subset hB⟩
    rintro ⟨_, s, rfl⟩
    obtain ⟨c, hc⟩ := hb s
    exact ⟨c, fun a ha => hc _ ha⟩

/-- **Classical observables of topological theories are locally constant**, for every Hamiltonian
differential: if the translations of `ℝⁿ` act smoothly on them, trivially up to homotopy, then the
maps of inclusions of balls are quasi-isomorphisms, for `n ≥ 2` if the homotopies keep the
observables that vanish at the zero field or if the dilations act in this way too. -/
theorem isLocallyConstantOnBalls (hadd : ∀ O O', d (O + O') = d O + d O')
    (τ : F.TranslationAction fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
    (H : τ.TrivialisingHomotopy)
    (hη : 2 ≤ n →
      (∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0) ∨
      ∃ δ : F.DilationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
        Nonempty δ.TrivialisingHomotopy) :
    F.IsLocallyConstantOnBalls := by
  have hlin (hA : IsConstantOnBalls (T.bracket 1).toFieldOp) : F.IsLocallyConstantOnBalls :=
    hA.isLocallyConstantOnBalls T.isEllipticComplex hadd (fun U _ _ hO => hd.mem U.isOpen hO)
      (fun _ _ _ _ hO hO' _ => hd.congr_le hO hO') (fun _ _ _ hO _ => hd.leading hO) hF
  by_cases h2 : 2 ≤ n
  · obtain hη | ⟨δ, ⟨K⟩⟩ := hη h2
    · have hO := fun U p a => (hF.range_eq U p).subset ⟨a, rfl⟩
      obtain ⟨A, η, hA⟩ := (hd.isReduction hF).exists_isTrivialisedAction T.isEllipticComplex
        (by omega) hF τ H fun i U p q h a => by
          obtain rfl | hp := eq_or_ne p 0
          · exact (hO U q _).apply_zero (by omega)
          · exact hη i U p q h a ((hO U p a).apply_zero hp)
      exact hlin (hA.isConstantOnBalls T.isEllipticComplex.apply_apply)
    · exact δ.isLocallyConstantOnBalls K τ
  obtain h0 | rfl : n = 0 ∨ n = 1 := by omega
  · exact F.isLocallyConstantOnBalls_of_eq_zero h0
  · exact hlin T.isEllipticComplex.isConstantOnBalls

end IsHamiltonianDifferential

end BVTheory
