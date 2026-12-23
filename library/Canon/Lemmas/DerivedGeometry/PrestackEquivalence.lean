import Canon.Lemmas.FurtherTheory.PrestackYoneda.AffinePoints
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.LeftFibrationPowers
import Canon.Lemmas.FurtherNotions.SheafLimits.FibrationsAlong

/-!
# Equivalences of prestacks

A map of prestacks is an equivalence exactly when its map on points is a weak homotopy equivalence
over every animated algebra.

## Main results

* `DerivedGeometry.Prestack.isInvertibleEdge_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory SSet
  CoherentNerve InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- **Whitehead's theorem for prestacks.** A map of prestacks is an equivalence exactly when its map
on points is a weak homotopy equivalence over every animated algebra. -/
theorem isInvertibleEdge_iff (f : X ⟶ Y) :
    IsInvertibleEdge (X := prestacks k) (nerveEdge f) ↔
      ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
        (pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const (X := Δ[0]) A)) := by
  have (X Y : Prestack k) : KanComplex (sHom X Y) := kanComplex_overSHom X.obj Y.obj Y.property
  refine ⟨fun h A => ?_, fun h => ?_⟩
  · obtain ⟨φ, hφ, -, hc⟩ := Spec.exists_forall_trivialFibrations_sHom A
    have hφ' (Z : Prestack k) := HigherCat.isWeakEquivalence_of_rlp_monomorphisms (hφ Z)
    have hf := IsHomotopyEquivalence.isWeakEquivalence
      (SatakeTheory.HomotopyEquivalence.isHomotopyEquivalence_whiskerLeft (Spec A) f
        (FurtherNotions.SheafLimits.exists_inverse_of_isInvertibleEdge f h))
    exact (hφ' X).of_comp_left (hc f ▸ hf.comp (hφ' Y))
  · obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
      leftFibrations.exists_inverse_over X.property Y.property f.hom.left (Over.w f.hom) h
    let g' : Y ⟶ X := ObjectProperty.homMk (Over.homMk g hg)
    obtain ⟨e, he₁, he₀⟩ :=
      SSet.LFib.exists_edge_of_homotopy (f := f ≫ g') (g := 𝟙 X) Φ hΦ₀ hΦ₁ hΦ
    obtain ⟨e', -⟩ := isInvertibleEdge_of_kanComplex (Edge.mk (X := sHom X X)
      (x₀ := homEquiv' X X (f ≫ g')) (x₁ := homEquiv' X X (𝟙 X)) e he₁ he₀)
    obtain ⟨t, ht₁, ht₀⟩ :=
      SSet.LFib.exists_edge_of_homotopy (f := 𝟙 Y) (g := g' ≫ f) Ψ hΨ₀ hΨ₁ hΨ
    obtain ⟨c, hc, ⟨I⟩⟩ :=
      exists_invStruct_of_homotopies f g' e'.edge e'.src_eq e'.tgt_eq t ht₁ ht₀
    obtain rfl : c = nerveEdge f := SSet.Edge.ext hc
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end DerivedGeometry.Prestack
