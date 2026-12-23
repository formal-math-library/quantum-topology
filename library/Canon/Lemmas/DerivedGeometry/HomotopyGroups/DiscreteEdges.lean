import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups

/-!
# Edges between discrete animated algebras

A map of algebras gives an edge between their discrete animated algebras, and along any edge from
the discrete algebra of the ground ring the map on `π₀` is the structure map, up to isomorphism.

## Main results

* `DerivedGeometry.DiscreteValues.ofAlgebraEdge`: the edge of a map of algebras.
* `DerivedGeometry.DiscreteValues.algebraMap_of_piZeroMap`: `π₀` of an edge from the ground ring.
-/

namespace DerivedGeometry.DiscreteValues

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat animatedAlgebras MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

noncomputable section

variable {k : Type u} [CommRing k]

/-- The discrete animated algebra of a one-term chain is that of its algebra. -/
theorem discreteSimplex_mk₀ (A : Type u) [CommRing A] [Algebra k A] :
    discreteSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k A)) =
      animatedAlgebras.ofAlgebra (k := k) A := by
  apply Subtype.ext
  show (curry (algebraPointsMap k)).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k A)) =
    SSet.diagramVertex (spacesOfFunctor (pointsFunctor (k := k) A))
  rw [← algebraPointsMap_const k (CommAlgCat.of k A),
    ← homOfVertex_curry (algebraPointsMap k) (ComposableArrows.mk₀ (CommAlgCat.of k A)),
    SSet.diagramVertex_homOfVertex_eq]

/-- The edge of a map of algebras between their discrete animated algebras. -/
def ofAlgebraEdge {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) :
    SSet.Edge (animatedAlgebras.ofAlgebra (k := k) A) (animatedAlgebras.ofAlgebra (k := k) B) :=
  SSet.Edge.mk (discreteEdge (CommAlgCat.ofHom f))
    (((NatTrans.naturality_apply (animatedAlgebras.ofAlgebraFunctor k) _ _).symm.trans
      (congrArg _ (by exact ComposableArrows.ext₀ rfl))).trans (discreteSimplex_mk₀ A))
    (((NatTrans.naturality_apply (animatedAlgebras.ofAlgebraFunctor k) _ _).symm.trans
      (congrArg _ (by exact ComposableArrows.ext₀ rfl))).trans (discreteSimplex_mk₀ B))

/-- A map to a nerve takes the ends of an edge to the objects of the arrow of that edge. -/
theorem app_endpoints {X : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (G : X ⟶ nerve C)
    {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    (show ComposableArrows C 0 from G.app _ a).obj (0 : Fin 1) =
        (show ComposableArrows C 1 from G.app _ e.edge).obj (0 : Fin 2) ∧
      (show ComposableArrows C 0 from G.app _ b).obj (0 : Fin 1) =
        (show ComposableArrows C 1 from G.app _ e.edge).obj (1 : Fin 2) := by
  have h₀ : G.app _ a = (nerve C).δ 1 (G.app _ e.edge) := (e.map G).src_eq.symm
  have h₁ : G.app _ b = (nerve C).δ 0 (G.app _ e.edge) := (e.map G).tgt_eq.symm
  exact ⟨congrArg (fun c : ComposableArrows C 0 => c.obj (0 : Fin 1)) h₀,
    congrArg (fun c : ComposableArrows C 0 => c.obj (0 : Fin 1)) h₁⟩

/-- `π₀` of a discrete animated algebra is the algebra. -/
theorem nonempty_piZero_ofAlgebra (A : Type u) [CommRing A] [Algebra k A] :
    Nonempty ((piZeroChain (animatedAlgebras.ofAlgebra (k := k) A)).obj (0 : Fin 1) ≅
      CommAlgCat.of k A) := by
  rw [← discreteSimplex_mk₀]
  exact ⟨(componentsAlgebraIso (m := op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k A))).app (0 : Fin 1)⟩

/-- Along any edge from the discrete algebra of the ground ring, a property of maps of rings that
respects isomorphisms holds for the map on `π₀` only if it holds for the structure map of `π₀` of
the target. -/
theorem algebraMap_piZero_of_piZeroMap
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {c : (animatedAlgebras k) _⦋0⦌}
    (e : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) k) c) (he : P (piZeroMap e.edge)) :
    P (algebraMap k ((piZeroChain c).obj (0 : Fin 1))) := by
  obtain ⟨i⟩ := nonempty_piZero_ofAlgebra (k := k) k
  obtain ⟨h₀, h₁⟩ := app_endpoints (piZero k) e
  let a := CommAlgCat.algEquivOfIso (eqToIso h₀.symm ≪≫ i)
  let b := CommAlgCat.algEquivOfIso (eqToIso h₁.symm)
  have h : algebraMap k ((piZeroChain c).obj (0 : Fin 1)) =
      (b.toRingEquiv.toRingHom.comp (piZeroMap e.edge)).comp a.symm.toRingEquiv.toRingHom := by
    refine RingHom.ext fun r => ?_
    let φ := (b.toAlgHom.comp
      ((piZeroChain e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom).comp a.symm.toAlgHom
    exact (φ.commutes r).symm
  rw [h]
  exact hP.2 _ _ (hP.1 _ _ he)

/-- Along any edge from the discrete algebra of the ground ring to that of `A`, a property of
maps of rings that respects isomorphisms holds for the map on `π₀` only if it holds for the
structure map. -/
theorem algebraMap_of_piZeroMap {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A : Type u} [CommRing A] [Algebra k A]
    (e : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) k) (animatedAlgebras.ofAlgebra (k := k) A))
    (he : P (piZeroMap e.edge)) : P (algebraMap k A) := by
  obtain ⟨j⟩ := nonempty_piZero_ofAlgebra (k := k) A
  let b := CommAlgCat.algEquivOfIso j
  rw [← b.toAlgHom.comp_algebraMap]
  exact hP.1 _ b.toRingEquiv (algebraMap_piZero_of_piZeroMap hP e he)

end

end DerivedGeometry.DiscreteValues
