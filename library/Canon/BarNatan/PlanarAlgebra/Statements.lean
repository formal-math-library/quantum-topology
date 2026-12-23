/-
The planar algebra of formal complexes of cobordisms and the Khovanov bracket as a morphism of
planar algebras.
-/
import Canon.BarNatan.Bracket
import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.PlanarAlgebra
import Canon.BarNatan.TangleAlgebra

/-!
# The planar algebra `Kob` and the Khovanov bracket

The statement of Bar-Natan's theorem that the formal complexes over the additive closures of the
categories `Cob3l k` form a planar algebra, also when taken up to homotopy equivalence, and that
the Khovanov bracket is a morphism from the oriented planar algebra of tangles to the latter.
-/

open CategoryTheory

namespace BarNatan

/-- **`Kob` is a planar algebra and the Khovanov bracket is a morphism of planar algebras.**
A planar arc diagram `D` acts on formal complexes by `D.complexOp`, in the manner of a tensor
product of complexes.  The cobordisms of the categories `Cob3l k` are those of
`BarNatan.Cobordism`, surfaces known by their boundary and the genera of their components: the
choice of morphisms that Section 11.3 of the source describes and for which it says that all its
results hold.  Nothing is lost by it: modulo the local relations, forgetting how a surface lies in
the cylinder is an equivalence from the category of embedded cobordisms to `Cob3l k`
(`RefinedNotions.EmbeddedLocal.isEquivalence_forget`), and the three parts hold over those categories
too, where a planar arc diagram acts by any picture of it.  There part 1 holds for the complexes
themselves: two of them count as equal if they have the same summands, up to planar isotopy and up
to their order, and the same matrices (`RefinedNotions.exists_planarAlgebra_embedded`).  Every planar
arc diagram has a picture (`RefinedNotions.nonempty_pictureOf`).

1. The isomorphism classes of formal complexes over the additive closures of the categories
   `Cob3l k` form a planar algebra whose operations are induced by these.
2. The operation of a planar arc diagram sends families of complexes that are isomorphic hole by
   hole in the categories `KomH` of complexes modulo homotopy to complexes that are isomorphic
   in `KomH`; so the isomorphism classes of the objects of the categories `KomH` form a planar
   algebra whose operations are induced by the same operations.
3. There is a map from the oriented tangles to the classes of part 2 which sends the tangle of
   every oriented tangle diagram `T` to the class of the Khovanov bracket of `T`, regarded as a
   complex over the categories `Cob3l` by `toKob`, for every choice of the orders used to form
   the bracket, and which is a morphism of oriented planar algebras from the oriented planar
   algebra `C` of oriented tangles to the planar algebra of 2 regarded as an oriented planar
   algebra, `B'`.

Convention: the complexes of the source up to equality are read as complexes up to isomorphism of complexes, for which the unit and associativity laws of a planar algebra hold; the bracket is formed with auxiliary orders of the crossings and of the states, over all of which part 3 quantifies.

Catalogue: qt-thm-kob-is-a-planar-algebra-and-the-khovanov-bracket-is-a-planar -/
theorem exists_planarAlgebra_kob :
    (∃ A : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (Kom (Mat_ (Cob3l k)))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (D.complexOp Ω)) ∧
    (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (Ω Ω' : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        (∀ i, Nonempty (Iso (C := KomH (Mat_ (Cob3l (ks i)))) ⟨Ω i⟩ ⟨Ω' i⟩)) →
        Nonempty (Iso (C := KomH (Mat_ (Cob3l k))) ⟨D.complexOp Ω⟩ ⟨D.complexOp Ω'⟩)) ∧
    ∃ B : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l k)))),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.complexOp Ω⟩) ∧
      ∃ Φ : ∀ s, OrientedTangle s →
          Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l s.length)))),
        (∀ (s : List Bool) (T : OrientedTangleDiagram s)
          (lo : LinearOrder (Fin T.numCrossings))
          (so : LinearOrder (Fin T.numCrossings → Bool)),
          Φ s (Quot.mk _ T) =
            Quotient.mk _ ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩) ∧
        ∃ (C : OrientedPlanarAlgebra OrientedTangle)
          (B' : OrientedPlanarAlgebra fun s =>
            Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l s.length))))),
          OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ :=
  sorry

end BarNatan
