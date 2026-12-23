/-
Closures of braids in the skein of the annulus.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.Annulus.Closure
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# Closed braids in the annulus

The closed braid of a word winds counterclockwise around the core of the annulus and carries the
vertical field. Its class depends only on the braid (`Homfly.AnnulusLoop.braidClass_mk`).

## Main definitions

* `Homfly.Annulus.braidClosure x v z β`: the closure of a braid in the skein of the annulus.
* `Homfly.Annulus.closureSpan x v z n`: the span of the closures of the braids on `n` strands.
-/

noncomputable section

namespace Homfly.Annulus

open Braid Braid.ClosedBraid in
/-- The isotopy class in the thickened annulus of the closure of a braid: the geometric braid of
a word is run through once in every counterclockwise turn around the core, its radii are moved
into `(1, 2)` by `r ↦ 1 + r / (1 + r)`, and it carries the vertical field. The class of this
closed braid is lifted from the words to the braid group, as two words of one braid give one
class. -/
def closureClass {n : ℕ} (β : Braid.BraidGroup n) :
    Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) :=
  Quotient.liftOn' (show FreeGroup (Fin (n - 1)) ⧸ Subgroup.normalClosure (artinRelators n) from β)
    (Quot.lift
      (fun w : List (Fin (n - 1) × Bool) => Quot.mk _
        ⟨AnnulusLoop.curves (strandPerm w) (fun k θ => (strandPos w k θ).1)
            (fun k θ => (strandPos w k θ).2) (cycleMin (strandPerm w)),
          AnnulusLoop.isSurfaceTangle_curves (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩)
            (isConfLoop_strandPos w) (existsUnique_sameCycle_cycleMin _)⟩)
      fun _ _ h => AnnulusLoop.wordClass_eq_of_mk_eq
        (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩)
        (congrArg (BraidGroup.mk n) (Quot.sound h)))
    fun x y => Quot.induction_on₂ x y fun _ _ h => AnnulusLoop.wordClass_eq_of_mk_eq
      (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩) (Quotient.sound' h)

/-- The closure of the braid of a word is the closed braid of the word, so the class is
`Homfly.AnnulusLoop.braidClass`. -/
theorem closureClass_eq_braidClass {n : ℕ} (β : Braid.BraidGroup n) :
    closureClass β =
      AnnulusLoop.braidClass (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩) β := by
  obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
  rw [AnnulusLoop.braidClass_mk]
  rfl

variable {R : Type*} [CommRing R]

/-- The closure of a braid in the skein `C` of the annulus: its top ends are joined to its bottom
ends around the core, so that all strands run the same way around it, with the blackboard
framing. It is the class of the link that closes a picture of the braid, for every picture
(`Homfly.Annulus.eq_braidClosure_iff`), and the braid without strands closes to the empty diagram.
In three-space it is the closed braid with the vertical field (`Homfly.pushMap_braidClosure_eq_mk`).

See more: birman-brendle-braids-survey p.12
See more: morton-manchon-geometrical-relations-plethysms p.5
Convention: the closed braid lies in the solid torus A × ℝ around its axis, with the vertical field, and stands for its class in C; strands run counterclockwise, slot 0 outermost, a generator σ closes to a positive crossing, as for Braid.IsClosedBraid. -/
def braidClosure (x v : Rˣ) (z : R) {n : ℕ} (β : Braid.BraidGroup n) :
    ClosedSkein region x v z :=
  ClosedSkein.proj region x v z (Finsupp.single (closureClass β) 1)

/-- The submodule `C^(n)` of the skein of the annulus spanned by the closures of the braids on `n`
strands. For invertible `z`, as in the cited papers, the closures of all oriented `n`-tangles span
the same submodule (`ComparisonTheorems.AnnulusClosure.closureSpan_eq_tangleClosureSpan`). It is the image
of the Hecke algebra of the braids on `n` strands under the closure map
(`Homfly.Annulus.range_closure`).

See more: aiston-morton-idempotents-hecke p.6
See more: lukac-idempotents-hecke-algebra p.4
Convention: by the Hecke relation the closures of all oriented n-tangles without closed components are combinations of closures of braids, which are taken as the spanning set. -/
def closureSpan (x v : Rˣ) (z : R) (n : ℕ) : Submodule R (ClosedSkein region x v z) :=
  Submodule.span R (Set.range fun β : Braid.BraidGroup n => braidClosure x v z β)

end Homfly.Annulus
