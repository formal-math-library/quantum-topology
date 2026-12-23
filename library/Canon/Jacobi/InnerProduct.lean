import Canon.Jacobi.FullOpenLift
import Canon.Jacobi.Connected
import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.Jacobi.Triangle
import Canon.Lemmas.LMO.GlueGraft

/-!
# The inner product of open Jacobi diagrams

Two open Jacobi diagrams with the same number of legs are paired by gluing all the legs of the
first to all the legs of the second, in each possible way: the results are graphs without legs,
and their sum is the inner product of the two diagrams, an element of the space of
vertex-oriented trivalent graphs modulo the antisymmetry and IHX relations. The diagrams are
those of Bar-Natan, Le and Thurston: a connected component need not have a leg.

## Main definitions

* `Jacobi.Space.legPairing`: the sum of all ways of gluing the legs of two graphs with named
  legs, a bilinear map on the spaces of such graphs.
* `Jacobi.FullOpenSpace.innerProduct`: the inner product on the space `B` of all open diagrams.
-/

noncomputable section

namespace Jacobi

variable {L M L' M' : Type*}

/-- The involution of the legs of two graphs, with legs `L` and `M`, given by a bijection `φ`
between them: it exchanges each leg `l` of the first graph with the leg `φ l` of the second. -/
def pairLegs (φ : L ≃ M) : L ⊕ M → L ⊕ M :=
  Sum.elim (fun l => Sum.inr (φ l)) fun y => Sum.inl (φ.symm y)

theorem pairLegs_pairLegs (φ : L ≃ M) (x : L ⊕ M) : pairLegs φ (pairLegs φ x) = x := by
  rcases x with l | y <;> simp [pairLegs]

theorem pairLegs_ne (φ : L ≃ M) (x : L ⊕ M) : pairLegs φ x ≠ x := by
  rcases x with l | y <;> simp [pairLegs]

instance (φ : L ≃ M) : IsEmpty {x : L ⊕ M // pairLegs φ x = x} :=
  ⟨fun x => pairLegs_ne φ x.1 x.2⟩

/-- The disjoint union of two graphs with renamed legs is their disjoint union with renamed
legs. -/
theorem Diagram.sum_relabelLegs {V W : Type*} (e : L ≃ L') (f : M ≃ M') (D : Diagram V L)
    (E : Diagram W M) :
    (D.relabelLegs e).sum (E.relabelLegs f) = (D.sum E).relabelLegs (Equiv.sumCongr e f) := by
  rw [Diagram.relabelLegs, Diagram.relabelLegs, Diagram.sum_map, Diagram.relabelLegs]
  congr 1
  ext z
  rcases z with ⟨v | w, i⟩ | l | m <;> rfl

variable (k : Type*) [CommRing k] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The sum of all ways of gluing all the legs of a graph with legs `L` to all the legs of a
graph with legs `M`, as a bilinear map on the spaces of such graphs: the classes of two graphs
go to the sum, over the bijections `φ` from `L` to `M`, of the class of the graph without legs
obtained from their disjoint union by gluing each leg `l` to the leg `φ l`. A gluing in which a
circle without vertices closes counts as zero. Without bijections the sum is empty. -/
def Space.legPairing : Space k L →ₗ[k] Space k M →ₗ[k] Space k Empty :=
  ∑ φ : L ≃ M, (Space.union k).compr₂
    ((Space.relabelLegs k (Equiv.equivEmpty _)).comp
      (Space.contract k 0 (pairLegs φ) (pairLegs_pairLegs φ)))

variable {k}

theorem Space.legPairing_apply (x : Space k L) (y : Space k M) :
    Space.legPairing k x y = ∑ φ : L ≃ M, Space.relabelLegs k (Equiv.equivEmpty _)
      (Space.contract k 0 (pairLegs φ) (pairLegs_pairLegs φ) (Space.union k x y)) := by
  simp [Space.legPairing, LinearMap.sum_apply]

variable [Fintype L'] [DecidableEq L'] [Fintype M'] [DecidableEq M']

/-- The sum of all gluings does not depend on the names of the legs. -/
theorem Space.legPairing_relabelLegs (e : L ≃ L') (f : M ≃ M') (x : Space k L) (y : Space k M) :
    Space.legPairing k (Space.relabelLegs k e x) (Space.relabelLegs k f y) =
      Space.legPairing k x y := by
  have hunion : (Space.union k).compl₁₂ (Space.relabelLegs k e) (Space.relabelLegs k f) =
      (Space.union k).compr₂ (Space.relabelLegs k (Equiv.sumCongr e f)) :=
    Space.hom_ext fun n D => Space.hom_ext fun m E => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Space.relabelLegs_of,
        Space.union_of_of, Space.relabelLegs_cls, Diagram.sum_relabelLegs]
  have hcomm : ∀ (φ : L ≃ M) (z : L ⊕ M), pairLegs (Equiv.equivCongr e f φ)
      (Equiv.sumCongr e f z) = Equiv.sumCongr e f (pairLegs φ z) := by
    rintro φ (l | y) <;> simp [pairLegs, Equiv.equivCongr]
  rw [Space.legPairing_apply, Space.legPairing_apply]
  refine (Fintype.sum_equiv (Equiv.equivCongr e f) _ _ fun φ => ?_).symm
  have h := LinearMap.congr_fun₂ hunion x y
  rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply] at h
  rw [h, Space.contract_relabelLegs k 0 (Equiv.sumCongr e f) (pairLegs_pairLegs φ)
    (pairLegs_pairLegs _) (hcomm φ), Space.relabelLegs_relabelLegs]
  exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- The inner product `⟨C, C'⟩` on the space `B` of open Jacobi diagrams, with values in the
space `A(∅)` of vertex-oriented trivalent graphs without legs modulo the antisymmetry and IHX
relations, as a bilinear map. On the classes of two open diagrams `C` and `C'` it is the sum,
over all bijections `φ` from the legs of `C` to the legs of `C'`, of the class of the graph
obtained from the disjoint union of `C` and `C'` by gluing each leg `l` of `C` to the leg `φ l`
of `C'`, so that the two edges that end at these legs become one edge; it is zero when `C` and
`C'` do not have the same number of legs. For a fixed `C` this is the map `ι(C)` from `B` to
`A(∅)`. The space `B` is that of Bar-Natan, Le and Thurston: a connected component of a diagram
need not have a leg, and such a component passes unchanged into every glued graph.

See more: bar-natan-le-thurston-wheels p.17
See more: bar-natan-le-thurston-wheels p.17

Convention: defined for all pairs of diagrams and extended bilinearly; a circle closed by a strut of C and a strut of C' counts as zero (the source's C has no struts, so none arises); two diagrams pair to a finite sum of graphs, so the values lie in A(∅) before completion, and a series is paired term by term. -/
def FullOpenSpace.innerProduct (k : Type*) [CommRing k] :
    FullOpenSpace k →ₗ[k] FullOpenSpace k →ₗ[k] Space k Empty :=
  FullOpenSpace.lift
    (fun n _ C => FullOpenSpace.lift
      (fun n' _ C' => Space.legPairing k (Space.of k n C) (Space.of k n' C'))
      (fun n' _ D e g => by
        rw [← Space.relabelLegs_of, Space.of_relabel, ← Space.relabelLegs_refl (Space.of k n C),
          Space.legPairing_relabelLegs, Space.relabelLegs_refl])
      (fun n' _ D v i j hij => by rw [Space.of_swap_slots _ _ _ hij, map_neg])
      (fun n' _ D v w hvw h => by rw [Space.of_ihx _ _ hvw h, map_add]))
    (fun n _ D e g => FullOpenSpace.hom_ext fun n' _ C' => by
      rw [FullOpenSpace.lift_of, FullOpenSpace.lift_of, ← Space.relabelLegs_of,
        Space.of_relabel, ← Space.relabelLegs_refl (Space.of k n' C'),
        Space.legPairing_relabelLegs, Space.relabelLegs_refl])
    (fun n _ D v i j hij => FullOpenSpace.hom_ext fun n' _ C' => by
      rw [LinearMap.neg_apply, FullOpenSpace.lift_of, FullOpenSpace.lift_of,
        Space.of_swap_slots _ _ _ hij, map_neg, LinearMap.neg_apply])
    (fun n _ D v w hvw h => FullOpenSpace.hom_ext fun n' _ C' => by
      rw [LinearMap.add_apply, FullOpenSpace.lift_of, FullOpenSpace.lift_of,
        FullOpenSpace.lift_of, Space.of_ihx _ _ hvw h, map_add, LinearMap.add_apply])

end Jacobi

end
