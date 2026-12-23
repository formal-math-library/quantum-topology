/-
The hat complex of a pointed diagram squares to zero when the analysis of index one and two holds.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Juxtaposition
import Canon.Lemmas.FloerAnalysis.HAT.BrokenFibre
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# Assembly of the square of the hat differential

For a pointed diagram, suppose that there are finitely many generators, that classes have one
Maslov index and that juxtaposition adds the indices of classes avoiding the basepoints and gives
such classes; that finitely many classes of index one avoiding the basepoints carry discs, each
finitely many up to translation; and that the broken pairs over every class of index two avoiding
the basepoints are the boundary points of a compact one-manifold.  Then the sums that define the
hat differential are finite and its square is zero (Ozsváth and Szabó, Theorem 4.1).

## Main results

* `FloerAnalysis.HatAssembly.finite_counted`: the discs that the differential counts are finite.
* `FloerAnalysis.HatAssembly.comp_self_eq_zero`: the square is zero.
-/

open scoped Manifold ContDiff
open HeegaardFloer

namespace FloerAnalysis.HatAssembly

variable {D : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The Maslov index of a class between generators. -/
private abbrev Idx {x y : D.Generator} (φ : Cls x y) (μ : ℤ) : Prop :=
  IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ

/-- The classes that avoid the basepoints. -/
private abbrev WFree {x y : D.Generator} (φ : Cls x y) : Prop :=
  IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ

/-- The discs of a class up to translation. -/
private abbrev Moduli (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    {x y : D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
    (torus (Set.range ∘ D.upper)) x.1 y.1 φ

/-- A class is counted by the differential exactly when its index is one and it avoids the
basepoints, as it has only one index. -/
theorem counted_iff
    (huniq : ∀ (x y : D.Generator) (φ : Cls x y) (μ ν : ℤ), Idx φ μ → Idx φ ν → μ = ν)
    (x y : D.Generator) (φ : Cls x y) :
    (Idx φ 1 ∧ (∀ μ, Idx φ μ → μ = 1) ∧ WFree φ) ↔ (WFree φ ∧ Idx φ 1) :=
  ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, fun μ hμ => huniq x y φ μ 1 hμ h.2, h.1⟩⟩

/-- The pairs of a counted class from `x` to `y` and a disc of it up to translation are finitely
many, when finitely many classes of index one avoiding the basepoints carry discs, each finitely
many up to translation. -/
theorem finite_counted
    (hcls : ∀ x y : D.Generator,
      {φ : Cls x y | WFree φ ∧ Idx φ 1 ∧ (Moduli J φ).Nonempty}.Finite)
    (horb : ∀ (x y : D.Generator) (φ : Cls x y), WFree φ → Idx φ 1 → (Moduli J φ).Finite)
    (x y : D.Generator) :
    Finite (Σ φ : {φ : Cls x y // Idx φ 1 ∧ (∀ μ, Idx φ μ → μ = 1) ∧ WFree φ},
      (Moduli J φ.1)) := by
  have := (hcls x y).to_subtype
  have (φ : {φ : Cls x y | WFree φ ∧ Idx φ 1 ∧ (Moduli J φ).Nonempty}) :
      Finite (Moduli J φ.1) := (horb x y φ.1 φ.2.1 φ.2.2.1).to_subtype
  refine Finite.of_injective
    (β := Σ φ : {φ : Cls x y | WFree φ ∧ Idx φ 1 ∧ (Moduli J φ).Nonempty}, (Moduli J φ.1))
    (fun p => ⟨⟨p.1.1, p.1.2.2.2, p.1.2.1, p.2.1, p.2.2⟩, p.2⟩) ?_
  rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
  cases h
  rfl

/-- **The square of the hat differential is zero.** -/
theorem comp_self_eq_zero [Finite D.Generator]
    (huniq : ∀ (x y : D.Generator) (φ : Cls x y) (μ ν : ℤ), Idx φ μ → Idx φ ν → μ = ν)
    (hjux : ∀ (x y z : D.Generator) (φ : Cls x y) (ψ : Cls y z), WFree φ → Idx φ 1 → WFree ψ →
      Idx ψ 1 → WFree (juxtapose φ ψ) ∧ Idx (juxtapose φ ψ) 2)
    (hcls : ∀ x y : D.Generator,
      {φ : Cls x y | WFree φ ∧ Idx φ 1 ∧ (Moduli J φ).Nonempty}.Finite)
    (horb : ∀ (x y : D.Generator) (φ : Cls x y), WFree φ → Idx φ 1 → (Moduli J φ).Finite)
    (hends : ∀ (x z : D.Generator) (φ : Cls x z), WFree φ → Idx φ 2 →
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 1) W),
        Nonempty (↥((𝓡∂ 1).boundary W) ≃
          Σ (y : D.Generator) (φ₁ : {φ₁ : Cls x y // WFree φ₁ ∧ Idx φ₁ 1})
            (φ₂ : {φ₂ : Cls y z // WFree φ₂ ∧ Idx φ₂ 1 ∧ juxtapose φ₁.1 φ₂ = φ}),
            ↥(Moduli J φ₁.1) × ↥(Moduli J φ₂.1))) :
    hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.w D.w J ∘ₗ
      hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.w D.w J = 0 := by
  have hfin := finite_counted hcls horb
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := ‹Finite D.Generator›
  have : ∀ x y : ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)), Finite
      (Σ φ : {φ : Cls x y // Idx φ 1 ∧ (∀ μ, Idx φ μ → μ = 1) ∧ WFree φ}, (Moduli J φ.1)) :=
    hfin
  refine HatDifferential.comp_self_eq_zero
    (M := fun x y : D.Generator =>
      Σ φ : {φ : Cls x y // Idx φ 1 ∧ (∀ μ, Idx φ μ → μ = 1) ∧ WFree φ}, (Moduli J φ.1))
    (fun x y => HatDifferential.diskCount_eq_natCard (hfin x y))
    (C := fun x z : D.Generator => Cls x z)
    (fun x z t => juxtapose t.2.1.1.1 t.2.2.1.1) ?_
  refine BrokenFibre.natCard_fibre_eq_zero (C := fun x y : D.Generator => Cls x y)
    (M := fun x y φ => (Moduli J φ))
    (P := fun x y φ => Idx φ 1 ∧ (∀ μ, Idx φ μ → μ = 1) ∧ WFree φ)
    (Q := fun x y φ => WFree φ ∧ Idx φ 1) (fun x y z φ ψ => juxtapose φ ψ)
    (counted_iff huniq) (R := fun x z φ => WFree φ ∧ Idx φ 2)
    (fun x y z φ ψ hφ hψ => hjux x y z φ ψ hφ.1 hφ.2 hψ.1 hψ.2) fun x z φ hφ => ?_
  obtain ⟨W, i₁, i₂, i₃, i₄, ⟨e⟩⟩ := hends x z φ hφ.1 hφ.2
  exact ⟨W, i₁, i₂, i₃, i₄, ⟨e.trans (Equiv.sigmaCongrRight fun y =>
    Equiv.sigmaCongrRight fun φ₁ => Equiv.sigmaCongrLeft'
      (Equiv.subtypeEquivRight fun φ₂ => and_assoc.symm))⟩⟩

end FloerAnalysis.HatAssembly
