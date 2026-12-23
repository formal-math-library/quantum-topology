import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# The ring of the point of a dg point

`π₀` of the animated algebra of a dg point is `H₀` of its dg algebra, and along an edge of dg
points lying over a map of dg algebras the rings of the points map as `H₀` does.

* `DerivedGeometry.Prestack.dgPoints.piZeroEquiv`: the identification;
* `DerivedGeometry.Prestack.dgPoints.pointMap_piZeroEquiv`: its naturality.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

theorem eqToHom_apply_heq {A B : CommAlgCat.{u} k} (h : A = B) (x : A) :
    (eqToHom h).hom x ≍ x := by
  subst h
  rfl

theorem trans_algEquivOfEq_heq {H : Type u} [CommRing H] [Algebra k H] {A B : CommAlgCat.{u} k}
    (e : H ≃ₐ[k] A) (h : A = B) (x : H) :
    e.trans (CommAlgCat.algEquivOfIso (eqToIso h)) x ≍ e x := by
  subst h
  rfl

/-- The component of a cycle at a vertex of a simplex is its component at the algebra there. -/
theorem piZeroClass_vertex_heq {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (i : Fin (m.unop.len + 1)) (v : (DGAlgebra k) _⦋0⦌)
    (hv : simplexAlgebra σ i = simplexAlgebra v (0 : Fin 1))
    (a : zeroCycles (simplexAlgebra σ i).1) (b : zeroCycles (simplexAlgebra v (0 : Fin 1)).1)
    (hab : a ≍ b) : piZeroClass σ i a ≍ piZeroClass v (0 : Fin 1) b := by
  have h : ∀ (A B : SemifreeObj k) (_ : A = B) (a : zeroCycles A.1) (b : zeroCycles B.1), a ≍ b →
      (π₀.mk (componentPoint (a := ⟨1⟩) (MvPolynomial.aeval fun _ => a :
        MvPolynomial (Fin 1) k →ₐ[k] _))) ≍ (π₀.mk (componentPoint (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => b : MvPolynomial (Fin 1) k →ₐ[k] _))) := by
    rintro A _ rfl a b h
    rw [eq_of_heq h]
  exact h _ _ hv a b hab

/-- The component of the image of a cycle along an edge. -/
theorem piZeroClass_edge_heq [Algebra ℚ k] (σ : (DGAlgebra k).obj (op ⦋1⦌))
    (w : (DGAlgebra k) _⦋0⦌) (hw : simplexAlgebra σ (1 : Fin 2) = simplexAlgebra w (0 : Fin 1))
    (a : zeroCycles (simplexAlgebra σ (0 : Fin 2)).1)
    (b : zeroCycles (simplexAlgebra w (0 : Fin 1)).1)
    (hab : zeroCyclesMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) a ≍ b) :
    ((animatedAlgebras.piZeroChain ((toAnimated k).app _ σ)).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom (piZeroClass σ (0 : Fin 2) a) ≍
      piZeroClass w (0 : Fin 1) b :=
  (heq_of_eq (piZeroChain_map_piZeroClass σ (Fin.zero_le (1 : Fin 2)) a)).trans
    (piZeroClass_vertex_heq σ 1 w hw _ _ hab)

/-- The map of an edge of the nerve of algebras is that of its chain. -/
theorem homEquiv_apply_heq {u₀ u₁ : ComposableArrows (CommAlgCat.{u} k) 0}
    (e : Edge (X := nerve (CommAlgCat.{u} k)) u₀ u₁)
    (c : ComposableArrows (CommAlgCat.{u} k) 1) (hc : e.edge = c)
    (w : (nerveEquiv u₀ : CommAlgCat.{u} k))
    (w' : c.obj (0 : Fin 2)) (h : w ≍ w') :
    (nerve.homEquiv e).hom w ≍ (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom w' := by
  subst hc
  rw [nerve.homEquiv_apply, CommAlgCat.hom_comp, CommAlgCat.hom_comp, AlgHom.comp_apply,
    AlgHom.comp_apply]
  refine (eqToHom_apply_heq _ _).trans (heq_of_eq (congrArg _ ?_))
  exact eq_of_heq ((eqToHom_apply_heq _ _).trans h)

namespace Prestack

variable {Y : Prestack k}

/-- `π₀` of the animated algebra of a dg point is `H₀` of its algebra. -/
def dgPoints.piZeroEquiv [Algebra ℚ k] (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ≃ₐ[k]
      pointRing (animatedAlgebras.piZero k) Y.proj w.1.1 :=
  (zeroHomologyEquiv ((dgPoints.algebra Y).app _ w) (0 : Fin 1)).trans
    (CommAlgCat.algEquivOfIso (eqToIso
      (congrArg (fun v => nerveEquiv ((animatedAlgebras.piZero k).app _ v))
        (show Y.proj.app _ w.1.1 = (toAnimated k).app _ ((dgPoints.algebra Y).app _ w) from
          w.2)).symm))

/-- The map of points of an edge is that of its simplex of animated algebras. -/
theorem pointMap_apply_heq {p q : Y.points _⦋0⦌} (ε : Edge p q) (τ : (animatedAlgebras k) _⦋1⦌)
    (hτ : Y.proj.app _ ε.edge = τ) (w : pointRing (animatedAlgebras.piZero k) Y.proj p)
    (w' : (animatedAlgebras.piZeroChain τ).obj (0 : Fin 2)) (h : w ≍ w') :
    (pointMap (animatedAlgebras.piZero k) Y.proj ε).hom w ≍
      ((animatedAlgebras.piZeroChain τ).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom w' :=
  homEquiv_apply_heq (ε.map (Y.proj ≫ animatedAlgebras.piZero k))
    ((animatedAlgebras.piZero k).app _ τ) (congrArg ((animatedAlgebras.piZero k).app _) hτ) w w' h

/-- The class of a cycle in the ring of the point of a dg point. -/
theorem dgPoints.piZeroEquiv_heq [Algebra ℚ k] (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ w)).1) :
    dgPoints.piZeroEquiv w (toZeroHomology _ a) ≍
      piZeroClass ((dgPoints.algebra Y).app _ w) (0 : Fin 1) a := by
  unfold dgPoints.piZeroEquiv
  refine (trans_algEquivOfEq_heq
    (zeroHomologyEquiv ((dgPoints.algebra Y).app _ w) (0 : Fin 1)) _ _).trans ?_
  exact heq_of_eq
    (zeroHomologyEquiv_toZeroHomology ((dgPoints.algebra Y).app _ w) (0 : Fin 1) a)

/-- Along an edge of dg points over a map of algebras the rings of the points map as `H₀`
does. -/
theorem dgPoints.pointMap_piZeroEquiv [Algebra ℚ k] {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge) (ε : Edge v.1.1 w.1.1)
    (hε : ε.edge = E.edge.1.1)
    (x : (algebraOf ((dgPoints.algebra Y).app _ v)).1.zeroHomology) :
    (pointMap (animatedAlgebras.piZero k) Y.proj ε).hom (dgPoints.piZeroEquiv v x) =
      dgPoints.piZeroEquiv w (zeroHomologyMap f x) := by
  obtain ⟨a, rfl⟩ : ∃ a, toZeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 a = x :=
    Ideal.Quotient.mk_surjective x
  rw [zeroHomologyMap_toZeroHomology]
  let σ : (DGAlgebra k).obj (op ⦋1⦌) := (algebraEdge f).edge
  have hτ : Y.proj.app _ ε.edge = (toAnimated k).app _ σ :=
    (congrArg (Y.proj.app _) hε).trans (E.edge.2.trans (congrArg ((toAnimated k).app _) hE))
  have h₀ : dgPoints.piZeroEquiv v (toZeroHomology _ a) ≍ piZeroClass σ (0 : Fin 2) a :=
    (dgPoints.piZeroEquiv_heq v a).trans (piZeroClass_vertex_heq σ 0 _ rfl a a HEq.rfl).symm
  have hl := pointMap_apply_heq ε ((toAnimated k).app _ σ) hτ
    (dgPoints.piZeroEquiv v (toZeroHomology _ a)) (piZeroClass σ (0 : Fin 2) a) h₀
  have hr := piZeroClass_edge_heq σ ((dgPoints.algebra Y).app _ w) rfl a (zeroCyclesMap f a)
    (heq_of_eq (congrArg (fun g => zeroCyclesMap g a) (simplexMap_algebraEdge f)))
  exact eq_of_heq (hl.trans (hr.trans (dgPoints.piZeroEquiv_heq w (zeroCyclesMap f a)).symm))

end Prestack

end DerivedGeometry

end
