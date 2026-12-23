import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction.Iterated
import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction.Sanity
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions.SumProd

universe u

open CategoryTheory Limits Simplicial

noncomputable section

namespace SSet.SConstructionSanity

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

/-- The iterated S-construction of the zero ∞-category `Δ[0]`: every iterate `(S•∞)ⁿΔ[0]` is the
constant simplicial object at `Δ[0]`, included in `Fun(N Ar[k], Δ[0])` as its unique point. -/
def iteratedSPoint : IteratedSConstruction (Δ[0] : SSet.{u}) where
  iterate _ := (Functor.const _).obj Δ[0]
  iterate_zero := rfl
  incl _ _ := ptIhom (𝟙 _)
  mono_incl _ _ := ⟨fun _ _ _ => sub_point _ _⟩
  range_incl _ k := (range_eq_top (sub_ihom sub_point) _).trans (gap_point k.unop.len).symm
  incl_naturality _ _ _ _ := sub_ihom sub_point _ _

/-- Without zero objects, `(S•∞)¹C` has no vertices (uses `(S•∞)⁰C = C`). -/
theorem iterate_one_isEmpty (C : SSet.{u}) (hC : ∀ z, ¬ IsZeroVertex C z)
    (I : IteratedSConstruction C) (k : SimplexCategoryᵒᵖ)
    (v : ((I.iterate 1).obj k) _⦋0⦌) : False := by
  have hv : (I.incl 0 k).app _ v ∈ (Subcomplex.range (I.incl 0 k)).obj _ := ⟨v, rfl⟩
  rw [I.range_incl] at hv
  have h0 : (I.iterate 0).obj k = C := by rw [I.iterate_zero]; rfl
  revert hv
  generalize (I.incl 0 k).app _ v = w
  revert w
  rw [h0]
  intro w hw
  exact hC _ ((hw (𝟙 _)).1 ⟨⟨(0, 0), le_rfl⟩⟩ rfl)

end SSet.SConstructionSanity

