import Canon.Lemmas.DerivedGeometry.DG.ConnectionRecognition
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylQuasiIso
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylResolution
import Canon.Lemmas.InfinityCat.LocalizationInverse

/-!
# Connections on the line and complexes of Weyl modules after localising

Reading modules with connection on the line as complexes of modules over the Weyl algebra has an
inverse up to natural quasi-isomorphisms, so it identifies the localisations at the
quasi-isomorphisms: every map out of the modules with connection that inverts them comes from one
out of all complexes, and a localisation of the complexes restricts to one of the modules with
connection.

## Main results

* `DerivedGeometry.DeRhamLine.exists_extension_weylComplexes`.
* `DerivedGeometry.DeRhamLine.isLocalizationAt_toWeylComplex_comp`.
* `DerivedGeometry.DeRhamLine.moduleQuasiIsos_iff`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat CobordismGeneral.Localisation
open DerivedGeometry.ConnectionTuples (moduleQuasiIsos)

noncomputable section

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k]

/-- The quasi-isomorphisms of complexes of modules over the Weyl algebra. -/
abbrev weylQuasiIsos (k : Type u) [Field k] :
    MorphismProperty (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) :=
  fun _ _ f => QuasiIso f

/-- The quasi-isomorphisms of modules with connection on the line, read on complexes. -/
theorem moduleQuasiIsos_iff {M N : ConnectionModule (lineDerivation k)} (f : M ⟶ N) :
    moduleQuasiIsos (lineDerivation k) f ↔ QuasiIso ((toWeylComplex k).map f) :=
  isQuasiIso_single_map_iff f

/-- A map out of the modules with connection on the line that inverts the quasi-isomorphisms
extends to all complexes of modules over the Weyl algebra, inverting the quasi-isomorphisms. -/
theorem exists_extension_weylComplexes {D : SSet.{u + 1}} [Quasicategory D]
    {Λ : nerve (ConnectionModule (lineDerivation k)) ⟶ D}
    (hΛ : ∀ e, nerveEdges (moduleQuasiIsos (lineDerivation k)) e →
      D.IsInvertibleEdge (Λ.app _ e)) :
    ∃ L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ D,
      (∀ e, nerveEdges (weylQuasiIsos k) e → D.IsInvertibleEdge (L.app _ e)) ∧
        AreNaturallyEquivalent (nerveMap (toWeylComplex k) ≫ L) Λ := by
  obtain ⟨G, α, β, -, hβ, hG⟩ := exists_connectionReplacement k
  refine ⟨nerveMap G ≫ Λ, fun e he => hΛ _ ((moduleQuasiIsos_iff _).2 (hG (ComposableArrows.hom e) he)), ?_⟩
  have h := natEquiv_nerveMap_comp_of_app hΛ β fun M => (moduleQuasiIsos_iff (β.app M)).2 (hβ M)
  rw [show nerveMap (toWeylComplex k ⋙ G) = nerveMap (toWeylComplex k) ≫ nerveMap G from rfl,
    Category.assoc, show nerveMap (𝟭 (ConnectionModule (lineDerivation k))) = 𝟙 _ from rfl,
    Category.id_comp] at h
  exact areNaturallyEquivalent_of_natEquiv h

/-- **A localisation of the complexes of modules over the Weyl algebra localises the modules with
connection on the line.** -/
theorem isLocalizationAt_toWeylComplex_comp {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) loc) :
    IsLocalizationAt (nerveEdges (moduleQuasiIsos (lineDerivation k)))
      (nerveMap (toWeylComplex k) ≫ loc) := by
  obtain ⟨G, α, β, hα, hβ, hG⟩ := exists_connectionReplacement k
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt
    (nerveEdges (moduleQuasiIsos (lineDerivation k)))
  have := hL
  have hA := natEquiv_nerveMap_comp_of_app hi.1 β fun M => (moduleQuasiIsos_iff (β.app M)).2 (hβ M)
  have hB := natEquiv_nerveMap_comp_of_app hloc.1 α hα
  rw [show nerveMap (𝟭 (ConnectionModule (lineDerivation k))) = 𝟙 _ from rfl, Category.id_comp]
    at hA
  rw [show nerveMap (𝟭 (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ)) = 𝟙 _ from rfl,
    Category.id_comp] at hB
  obtain ⟨e, he, hie⟩ := exists_isEquivalence_of_inverse_functors hi hloc (toWeylComplex k) G
    (fun _ _ f hf => (moduleQuasiIsos_iff f).1 hf)
    (fun _ _ f hf => (moduleQuasiIsos_iff _).2 (hG f hf))
    hA hB
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hi he) hie

end DerivedGeometry.DeRhamLine
