import Canon.Bridge.Proofs.DerivedGeometry.ModuleSquarePushout
import Canon.Lemmas.DerivedGeometry.AnimatedDG.EquivalentEdges
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# The corner of a pushout of dg algebras, on homology

Let `ψ : B → T` and `φ : B → B'` be maps of semifree algebras and `E` a cell extension of `B` with a
map `r : E → T` bijective on homology and `E.incl ≫ r = ψ`.  In any pushout square on `ψ` and `φ`
the corner receives a map bijective on homology from the cobase change of `E`, compatibly with the
side at `T`.

## Main results

* `DerivedGeometry.exists_pushCorner`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CoherentNerve CommDGAlgCat

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The corner of a pushout.** It is the cobase change up to maps bijective on homology. -/
theorem exists_pushCorner {B B' T : (semifreeAlgebras k).Obj} (ψ : B.1 ⟶ T.1) (φ : B.1 ⟶ B'.1)
    (E : CellExtension B.1) (r : E.semifreeTotal.1 ⟶ T.1) (hr : E.incl ≫ r = ψ)
    (hrb : IsHomologyBijective r)
    (s : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k)
    (hψ : s.app _ (unitSquareEdge 0 0 1 0).edge = (algebraEdge ψ).edge)
    (hφ : s.app _ (unitSquareEdge 0 0 0 1).edge = (algebraEdge φ).edge)
    (hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) :
    ∃ (P : (semifreeAlgebras k).Obj) (g : T.1 ⟶ P.1) (a : E.total ⟶ T.1)
      (q : (E.push φ).total ⟶ P.1),
      s.app _ (unitSquareEdge 1 0 1 1).edge = (algebraEdge g).edge ∧
        IsHomologyBijective a ∧ IsHomologyBijective q ∧
        homologyZeroMap (a ≫ g) = homologyZeroMap (E.pushHom φ ≫ q) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (Δ[1] : SSet.{u + 1}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  let ε := (unitSquareEdge.{u + 1} 1 0 1 1).map s
  let P : (semifreeAlgebras k).Obj :=
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj from s.app _ (unitSquareVertex 1 1)).obj ⟨⟨0⟩⟩
  have hT : CoherentNerve.vertexOf T = s.app _ (unitSquareVertex 1 0) :=
    ((algebraEdge ψ).tgt_eq.symm.trans
      ((congrArg _ hψ.symm).trans ((unitSquareEdge.{u + 1} 0 0 1 0).map s).tgt_eq))
  obtain ⟨f, hf⟩ := exists_edgeOfHom_eq (X := T) (Y := P)
    (ε.ofEq hT.symm (CoherentNerve.eq_vertexOf_obj _))
  obtain ⟨g, rfl⟩ := exists_homOfMap_eq f
  have hg : s.app _ (unitSquareEdge 1 0 1 1).edge = (edgeOfHom T P (homOfMap g)).edge :=
    (congrArg SSet.Edge.edge hf).symm
  obtain ⟨a, q, ha, hq, h⟩ := exists_quasiIso_of_areNaturallyEquivalent
    (areNaturallyEquivalent_pushSquare ψ φ E r hr hrb.isInvertibleEdge_algebraEdge hψ hφ hs)
    (unitSquareEdge.{u + 1} 1 0 1 1) (S := E.semifreeTotal) (Q := (E.push φ).semifreeTotal) g
    (E.pushHom φ) hg (by
      refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ?_)
      simp
      rfl)
  exact ⟨P, g, a, q, hg, ha, hq, RingHom.ext fun x => Subtype.ext
    (congrArg Subtype.val (h 0 ⟨x.1, x.2⟩) :)⟩

end DerivedGeometry
