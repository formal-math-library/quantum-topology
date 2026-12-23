/-
Planar isotopies in the holes of a picture, as morphisms of embedded cobordisms.
-/
import Canon.BarNatan.PlanarAlgebra.EmbeddedOperation
import Canon.Lemmas.BarNatan.ArcDrawing.PlacingTrack
import Canon.Lemmas.BarNatan.EmbeddedLocal.Isotopies

/-!
# The operation of a picture on planar isotopies

The operation of a picture of a planar arc diagram on embedded cobordisms takes planar isotopies in
the holes to planar isotopies of the disc.

## Main results

* `RefinedNotions.planarIsotopies_op_map`
-/

open CategoryTheory Set BarNatan RefinedNotions.EmbeddedLocal

namespace RefinedNotions

/-- **Planar isotopies in the holes** of a picture give planar isotopies. -/
theorem planarIsotopies_op_map {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}
    (P : ArcPicture ks p) [(EmbeddedCob3l.forget P.strictMono_arg rfl).Faithful]
    {X Y : ∀ i, EmbeddedCob3l (range (markedPoint (ks i)))} {f : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, planarIsotopies _ (f i)) : planarIsotopies _ (P.op.map f) := by
  choose Θ h hS hfe using fun i => planarIsotopies_iff_trackIso.1 (hf i)
  obtain ⟨e, he, heS, heq⟩ := P.exists_forget_map_placing_eq h hS
  obtain rfl : f = fun i => EmbeddedCob3l.homMk (trackIso (h i) (hS i)).hom := funext hfe
  refine (planarIsotopies_iff P.strictMono_arg rfl).2 ⟨e, he, heS, ?_⟩
  exact (congrArg (EmbeddedCob3l.forget P.strictMono_arg rfl).map (P.op_map_homMk _)).trans
    ((EmbeddedCob3l.forget_map_homMk' P.strictMono_arg rfl _).trans
      (congrArg (fun g => Cob3l.homMk (Cob3.cob g)) heq))

end RefinedNotions
