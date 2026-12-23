/-
Integral sutured Floer complexes: counts, reduction modulo two, diagrams without circles.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.HomologyEndpoints
import Canon.Sutured.FloerModTwo

/-!
# Counts and reduction of the integral homology of a balanced diagram

The homology of all generators is that of the matrix of the signed counts.  When these reduce
to the counts modulo two and the differential squares to zero, homology modulo two that is not
zero makes the integral homology non-zero.  A diagram without circles has homology the integers.

## Main results

* `FarFloer.Sutured.nonempty_homology_univ_equiv_counts`: the matrix of all signed counts.
* `FarFloer.Sutured.nontrivial_homology_of_modTwo`: reduction modulo two.
* `FarFloer.Sutured.nonempty_homology_equiv_int_of_unique`: one generator and no counted class.
* `FarFloer.Sutured.nonempty_homology_equiv_int_of_size_eq_zero`: no circles.
-/

open scoped Manifold ContDiff DirectSum
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- A balanced diagram has finitely many generators. -/
theorem finite_generator : Finite D.Generator :=
  have := D.t2Space_surface
  (FloerAnalysis.finite_generators D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse).to_subtype

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The integral homology of all generators is that of the matrix of the signed counts on the
generators, which squares to zero when the differential does. -/
theorem nonempty_homology_univ_equiv_counts (J : T.Path) (or : T.Orientations)
    (hd : ∀ v, or.signedDifferential J.1 D.IsCounted univ
      (or.signedDifferential J.1 D.IsCounted univ v) = 0) :
    let δ := Finsupp.linearCombination ℤ fun x : D.Generator =>
      ∑ᶠ y, Finsupp.single y (or.signedCount J.1 x y (D.IsCounted x y))
    Nonempty (T.homology J or univ ≃+ FarFloer.CyclesModBoundaries δ) ∧ ∀ v, δ (δ v) = 0 := by
  intro δ
  have := finite_generator (D := D)
  let S : ↥(univ : Set D.Generator) ≃ D.Generator := Equiv.Set.univ _
  obtain ⟨E⟩ := FarFloer.nonempty_equiv_directSum_of_fibres (fun _ : D.Generator => ())
    (fun x y : D.Generator => or.signedCount J.1 x y (D.IsCounted x y))
    (fun _ => ↥(univ : Set D.Generator))
    (fun _ => S.trans (Equiv.subtypeUnivEquiv fun _ => rfl).symm)
    fun x y hxy => absurd rfl hxy
  let E' : FarFloer.CyclesModBoundaries δ ≃+ ⨁ _ : Unit, T.homology J or univ := E.toAddEquiv
  refine ⟨⟨(E'.trans (DirectSum.id _ _)).symm⟩, ?_⟩
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) S.symm
  have hS : ∀ v : D.Generator →₀ ℤ,
      or.signedDifferential J.1 D.IsCounted univ (L v) = L (δ v) := fun v => by
    have : Fintype D.Generator := Fintype.ofFinite _
    have : Fintype ↥(univ : Set D.Generator) := Fintype.ofFinite _
    refine LinearMap.congr_fun (f := or.signedDifferential J.1 D.IsCounted univ ∘ₗ L.toLinearMap)
      (g := L.toLinearMap ∘ₗ δ) (Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_) v
    simp only [δ, L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CoherentOrientation.signedDifferential,
      Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
      FarFloer.finsum_single_apply]
    rfl
  exact fun v => L.injective (by rw [map_zero, ← hS, ← hS]; exact hd _)

/-- **Homology modulo two that is not zero makes the integral homology non-zero**, when the
signed counts reduce to the counts modulo two and the differential squares to zero. -/
theorem nontrivial_homology_of_modTwo (J : T.Path) (or : T.Orientations)
    (hcast : ∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y))
    (hd : ∀ v, or.signedDifferential J.1 D.IsCounted univ
      (or.signedDifferential J.1 D.IsCounted univ v) = 0)
    (h : Nontrivial (D.homologyModTwo T J)) : Nontrivial (T.homology J or univ) := by
  obtain ⟨⟨e⟩, hd₀⟩ := nonempty_homology_univ_equiv_counts J or hd
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have := finite_generator (D := D)
  exact not_subsingleton_iff_nontrivial.2 h (FarFloer.subsingleton_cyclesModBoundaries_modTwo
    _ _ hcast hd₀ (e.toEquiv.subsingleton_congr.1 hn))

/-- **One generator and no counted class give homology the integers.** -/
theorem nonempty_homology_equiv_int_of_unique [Unique D.Generator]
    (hcount : ∀ x y : D.Generator, ∀ φ, ¬ D.IsCounted x y φ) (J : T.Path) (or : T.Orientations) :
    Nonempty (T.homology J or univ ≃+ ℤ) := by
  have h0 : or.signedDifferential J.1 D.IsCounted univ = 0 := by
    have h : ∀ x y : D.Generator, or.signedCount J.1 x y (D.IsCounted x y) = 0 := fun x y =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (hcount x y φ)
    refine Finsupp.lhom_ext fun x a => ?_
    simp [CoherentOrientation.signedDifferential, h]
  unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
  rw [h0]
  exact ⟨((Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans (Submodule.topEquiv.trans
      ((Finsupp.domLCongr (Equiv.Set.univ D.Generator)).trans
        (Finsupp.uniqueLinearEquiv ℤ ℤ (default : D.Generator)))))).toAddEquiv⟩

/-- **A diagram without circles has homology the integers.** -/
theorem nonempty_homology_equiv_int_of_size_eq_zero (hD : D.size = 0) (J : T.Path)
    (or : T.Orientations) : Nonempty (T.homology J or univ ≃+ ℤ) := by
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  exact nonempty_homology_equiv_int_of_unique (D.not_isCounted_of_size_eq_zero hD) J or

end FarFloer.Sutured
