/-
The map of a geometric braid on the homology of a cable.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.Cable

/-!
# The map of a braid of the parallels of a cable

A geometric braid `b` of the parallels of a cable that keeps their directions sweeps out a cobordism
`S¹ × b` from the cable to itself.  Its maps are automorphisms of the `gl_N` homology of the cable.

## Main definitions

* `FurtherNotions.IsBraidMap K T b f`: the braid `b` acts on the homology of the cable by `f`.
-/

open scoped Manifold DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- For any lasagna algebra `A`: the cobordism `S¹ × b` exists, and its maps are the `f`. -/
def IsBraidMap.InTheory {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k)
    (f : ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d) : Prop :=
  (∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b) ∧
    ∀ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b →
      ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
            (A.evaluate E (fun _ => d) fun _ => v) =
          DirectSum.of (fun p => A.space (cable T k) p) d (f d v)

/-- The geometric braid `b` of the parallels of the cable `L(k⁺, k⁻)` **acts on the `gl_N` homology
of the cable** by the automorphisms `f`, one for every bidegree: they are the maps of the cobordism
`S¹ × b` from the cable to itself.  The braids of equally directed parallels make the action of the
braid groups `Br_m × Br_n` of the source (`FurtherNotions.existsUnique_braidGroup_action`), and every
braid acts by exactly one such family (`FurtherNotions.IsBraidMap.existsUnique`).

See more: hrw-kirby-color-khovanov p.71
Convention: for every `N`, where HRW take `N = 2`; `b` leads each parallel to the place of one with its direction, and opposite parallels may wind about each other; `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`. -/
def IsBraidMap {R : Type} [CommRing R] {N : ℕ}
    (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k)
    (f : ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d) : Prop :=
  IsBraidMap.InTheory K.1 T b f

end FurtherNotions

end
