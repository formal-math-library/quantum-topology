/-
The dots of the components and isotopies.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TrackInverse

/-!
# The dots of the components and isotopies

The graph of an isotopy pulls the dot of a component back to a polynomial without constant term.
A cycle that the dots of all components send to boundaries is sent by every polynomial in them to
its constant term times the cycle, up to a boundary.  In the slab, the track of an isotopy is
invertible.

## Main results

* `TopologicalFour.BallSurfaces.constantCoeff_pullback_X_eq_zero`;
* `TopologicalFour.BallSurfaces.componentAction_apply_sub_mem`;
* `TopologicalFour.BallSurfaces.isIsotopicRelBoundary_reverse_stack`.
-/

noncomputable section

open CategoryTheory MvPolynomial
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (EqOnHomology formalChains isPlanar_diagram khovanovDifferential
  componentAction componentPoint pointComponent markedCircle KhovanovGenerator)
open Canon.LinkCobordism (drawnBracket)
open Knot.LinkCobordism (toHom_toCollared_stack toHom_toCollared_eq isIsotopicRelBoundary_toSlab)

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

section polynomials

variable {ι : Type*}

/-- A product of sums of two variables is homogeneous of the number of factors. -/
theorem isHomogeneous_prod_map_X_add_X {V : Type*} (E : Multiset (V × V)) :
    (E.map fun e : V × V => X (R := ℤ) e.1 + X e.2).prod.IsHomogeneous (Multiset.card E) := by
  induction E using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one V ℤ
  | cons e E ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm]
    exact ((isHomogeneous_X ℤ e.1).add (isHomogeneous_X ℤ e.2)).mul ih

/-- The pull-back of a variable along a graph of Euler characteristic zero has no constant
term. -/
theorem constantCoeff_pullback_X_eq_zero {κ : Type*} (g : SaddleGraph ι κ) (h : g.euler = 0)
    (j : κ) : constantCoeff (g.pullback (X j)) = 0 := by
  classical
  have hcard : Multiset.card g.edges = Fintype.card g.born := by
    simp only [SaddleGraph.euler] at h
    omega
  have hp : (g.poly * rename g.root (X j)).IsHomogeneous (Fintype.card g.born + 1) := by
    rw [rename_X, ← hcard]
    exact (isHomogeneous_prod_map_X_add_X _).mul (isHomogeneous_X ℤ _)
  -- the constant term sees only the monomials in the births
  have hev : ∀ p : MvPolynomial (ι ⊕ g.born) ℤ,
      map constantCoeff (sumAlgEquiv ℤ g.born ι (rename Sum.swap p)) =
        aeval (Sum.elim (fun _ => 0) (X (R := ℤ))) p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, rename_X, aeval_X]
      cases i <;> simp
  rw [SaddleGraph.pullback, SaddleGraph.bornCoeff, ← coeff_map, hev]
  refine (IsHomogeneous.aeval hp (n := 1) (Sum.elim (fun _ => 0) (X (R := ℤ)))
    fun i => ?_).coeff_eq_zero ?_
  · cases i
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  · simp [Finsupp.degree_eq_sum]

end polynomials

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}

/-- A cycle that the dots of all components send to boundaries is sent by every polynomial in them
to its constant term times the cycle, up to boundaries. -/
theorem componentAction_apply_sub_mem {Z : Canon.DrawnDiagram}
    {z : Canon.LinkHomology.Chains GaussianInt Z.diagram}
    (hX : ∀ i, componentAction GaussianInt Z (MvPolynomial.X i) z ∈
      LinearMap.range (khovanovDifferential GaussianInt Z.diagram))
    (p : MvPolynomial (Fin Z.link.numComponents) ℤ) :
    componentAction GaussianInt Z p z - constantCoeff p • z ∈
      LinearMap.range (khovanovDifferential GaussianInt Z.diagram) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [constantCoeff_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    simp
  | add p q hp hq => simpa [add_smul, sub_add_sub_comm] using add_mem hp hq
  | mul_X p i _ =>
    rw [map_mul (constantCoeff (R := ℤ)), constantCoeff_X, mul_zero, zero_smul, sub_zero, map_mul,
      Module.End.mul_apply]
    obtain ⟨w, hw⟩ := hX i
    refine ⟨componentAction GaussianInt Z p w, ?_⟩
    rw [← hw]
    exact LinearMap.congr_fun
      (Canon.LinkHomology.khovanovDifferential_comp_componentAction GaussianInt Z p) w

/-- A track seen backwards, followed by the track, is the product in the slab. -/
theorem isIsotopicRelBoundary_reverse_stack {I : Knot.LinkCobordism F.link G.link}
    (hI : I.IsTrack) :
    (Knot.LinkCobordism.cylinder G.link).toSlab.IsIsotopicRelBoundary
      (I.reverse.stack I).toSlab := by
  have : IsIso I.toCollared.toHom :=
    Canon.LinkCobordism.IsTrack.isIso_toHom hI.isTrack_toSlab
  have h : I.toCollared.toHom ≫ I.reverse.toCollared.toHom = 𝟙 _ :=
    (toHom_toCollared_stack I I.reverse).symm.trans
      ((toHom_toCollared_eq hI.isotopicB_stack_reverse).symm.trans
        (Knot.LinkCob.toPeriodOne.map_id ⟨F.n, F.link⟩))
  have h' : I.reverse.toCollared.toHom ≫ I.toCollared.toHom = 𝟙 _ := by
    rw [← cancel_epi I.toCollared.toHom, ← Category.assoc, h, Category.id_comp, Category.comp_id]
  exact Canon.LinkCobordism.IsIsotopicRelCollars.isIsotopicRelBoundary
    (Quotient.exact (((Knot.LinkCob.toPeriodOne.map_id ⟨G.n, G.link⟩).trans h'.symm).trans
      (toHom_toCollared_stack I.reverse I).symm))

end TopologicalFour.BallSurfaces
