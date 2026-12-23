/-
The planar algebra of formal complexes of embedded cobordisms.
-/
import Canon.BarNatan.PlanarAlgebra.Proofs.Transfer
import Canon.Lemmas.BarNatan.ArcDrawing.DrawnBracket
import Canon.Lemmas.BarNatan.ArcDrawing.OperationForget
import Canon.Lemmas.BarNatan.PlanarAlgebra.EmbeddedAlgebra

/-!
# The planar algebra `Kob` of embedded cobordisms

The pictures of planar arc diagrams act on formal complexes of curves in the disc and of surfaces in
the cylinder.  With these operations the complexes form a planar algebra, and the Khovanov bracket
of drawn tangle diagrams is a morphism of planar algebras.

## Main results

* `RefinedNotions.exists_planarAlgebra_embedded`: the theorem for embedded cobordisms.
-/

open CategoryTheory Set BarNatan

namespace RefinedNotions

/-- **The planar algebra `Kob` of embedded cobordisms.**

1. The formal complexes over the categories of embedded cobordisms form a planar algebra: a planar
   arc diagram acts by any picture of it.  Complexes count as equal if they have the same summands,
   up to planar isotopy and up to their order, and the same matrices.
2. These operations respect homotopy equivalence.
3. Hence the complexes form a planar algebra up to homotopy equivalence, and the Khovanov bracket of
   drawn tangle diagrams is a morphism to it from the oriented planar algebra of tangles.
First proved or stated (we believe): Bar-Natan (2005), Khovanov's homology for tangles and cobordisms. -/
theorem exists_planarAlgebra_embedded :
    (∃ A : PlanarAlgebraB fun k => Quotient (equalComplexes (range (markedPoint k))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (P : PictureOf D (markedPoint k))
        (Ω : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i)))))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (P.complexOp Ω)) ∧
    (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (P : PictureOf D (markedPoint k))
      (Ω Ω' : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i)))))),
        (∀ i, Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range (markedPoint (ks i))))))
          ⟨Ω i⟩ ⟨Ω' i⟩)) →
        Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range (markedPoint k)))))
          ⟨P.complexOp Ω⟩ ⟨P.complexOp Ω'⟩)) ∧
    ∃ B : PlanarAlgebraB fun k =>
        Quotient (isIsomorphicSetoid (KomH (Mat_ (EmbeddedCob3l (range (markedPoint k)))))),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (P : PictureOf D (markedPoint k))
        (Ω : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i)))))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨P.complexOp Ω⟩) ∧
      ∃ Φ : ∀ s, OrientedTangle s → Quotient (isIsomorphicSetoid
          (KomH (Mat_ (EmbeddedCob3l (range (markedPoint s.length)))))),
        (∀ (s : List Bool) (T : OrientedTangleDiagram s)
          (P : TanglePicture T (markedPoint s.length)) (lo : LinearOrder (Fin T.numCrossings))
          (so : LinearOrder (Fin T.numCrossings → Bool)),
          Φ s (Quot.mk _ T) = Quotient.mk _ ⟨drawnBracket T P lo so⟩) ∧
        ∃ (C : OrientedPlanarAlgebra OrientedTangle)
          (B' : OrientedPlanarAlgebra fun s => Quotient (isIsomorphicSetoid
            (KomH (Mat_ (EmbeddedCob3l (range (markedPoint s.length))))))),
          OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ := by
  have := fun k => EmbeddedLocal.isEquivalence_forget (strictMono_arg_markedPoint k) rfl
    norm_markedPoint
  obtain ⟨h, B, hB, Φ, hΦ, h'⟩ := exists_planarAlgebra_kob_of_isEquivalence
    fun k => EmbeddedCob3l.forget (strictMono_arg_markedPoint k) rfl
  have key : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (P : PictureOf D (markedPoint k)), Nonempty (P.op ⋙
        EmbeddedCob3l.forget (strictMono_arg_markedPoint k) rfl ≅
          Functor.pi (fun i => EmbeddedCob3l.forget (strictMono_arg_markedPoint (ks i)) rfl) ⋙
            D.toArcDiagram.coblOp D.planar) := fun D P => by
    obtain ⟨D, rfl⟩ := D.exists_mk
    exact (ArcPicture.exists_op_comp_forget_iso P.shows.1 _).nonempty
  exact ⟨exists_planarAlgebra_equalComplexes, fun D P => h _ P.op (key D P), B,
    fun D P => hB _ P.op (key D P), Φ, fun s T P lo so => hΦ s T lo so _
      (nonempty_komMapMat_drawnBracket_iso _ T P lo so), h'⟩

end RefinedNotions
