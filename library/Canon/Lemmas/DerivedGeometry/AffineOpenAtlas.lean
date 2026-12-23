import Canon.DerivedGeometry.AffineOpenCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Zariski atlases on affine schemes over a prestack

Affine opens cover a prestack as soon as every point with values in a field comes from one of them.
This is the same as being a Zariski atlas: over each affine scheme `T` with a map to the prestack
the fibre products of `T` with the affine opens have images that cover the underlying classical
scheme.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Volume I, Chapter 2,
Section 3.1.

## Main results

* `DerivedGeometry.Prestack.hasAffineOpenCover_iff`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Covers by affine Zariski opens are Zariski atlases.**  The affine opens cover `Y` exactly
when, for every affine scheme `T` over `Y`, given by its point `x`, every point `r` of the
underlying classical scheme is in the image of the fibre product of `T` with an affine open `y`.
The points of this fibre product are the points `z` of `Y` to which both `x` and `y` are pushed
forward. -/
theorem hasAffineOpenCover_iff {Y : Prestack k} : HasAffineOpenCover Y ↔
    ∀ (x : Y.points _⦋0⦌) (r : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj x)),
      ∃ y, IsAffineOpenPoint Y y ∧ ∃ (z : Y.points _⦋0⦌) (e : Edge x z), Nonempty (Edge y z) ∧
        r ∈ Set.range (PrimeSpectrum.comap
          (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom) := by
  refine ⟨fun h x r => ?_, fun h x hx => ?_⟩
  · obtain ⟨z, e, hz, he⟩ := exists_field_point Y.property x r
    have hz' : IsField (pointRing (animatedAlgebras.piZero k) Y.proj z.pt) :=
      (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv.isField hz
    obtain ⟨y, hy, f⟩ := h z.pt hz'
    have := hz'.nontrivial
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj z.pt)) :=
      inferInstance
    exact ⟨y, hy, z.pt, e, f, q, he q⟩
  · -- the spectrum of the field of `x` is a point, so `x` lies in the open of `y`
    let := hx.toField
    obtain ⟨y, ⟨P, hP, hy, hinit⟩, z, e, ⟨f⟩, q, hq⟩ := h x ⊥
    obtain ⟨W, hW⟩ := hP x
    have hyP : y ∈ P := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy
    have hr : ∀ r, r ∈ W := fun r =>
      Subsingleton.elim _ r ▸ (hW z e).1 (hP.mem_of_edge f hyP) ⟨q, rfl⟩
    have hxP : x ∈ P := (hW x (Edge.id x)).2 fun r _ => hr r
    obtain ⟨g⟩ := hinit.nonempty_edge ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hxP⟩
    exact ⟨y, ⟨P, hP, hy, hinit⟩, ⟨g.map (InfinityCat.fullSubcomplex Y.points P).ι⟩⟩

end DerivedGeometry.Prestack
