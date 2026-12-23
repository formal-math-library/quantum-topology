import Canon.DefectTQFT.Orbifold.Proofs.Family.ClosedTheory
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.DualInvariance
import Canon.DefectTQFT.Orbifold.Proofs.Validity
import Canon.DefectTQFT.Orbifold.Theory.Statements
import Canon.Lemmas.DefectTQFT.Orbifold.DecorationUnique

/-!
# The generalised orbifold of a defect theory: proof

The orbifold datum decorates every triangulation, the value on a decorated triangulated bordism
depends only on its class and the triangulations of its ends, and so the images of the decorated
cylinders form a closed theory.

## Main results

* `DefectTQFT.exists_orbifoldTheory_proved`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace DefectTQFT

universe u w

-- `ReflQuiver.toQuiver`, which the proof imports, would otherwise give the morphisms of the
-- bordism category their quiver, and the type would differ from the statement's
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The generalised orbifold of a defect theory is a closed theory.**

Route: extension of triangulations of the ends, `exists_bordismTriangulation` and
`DefectTQFT.nonempty_orderedTriangulation`; the decorated duals as objects and bordisms,
`OrbifoldDatum.nonempty_decoration`; Pachner's theorem with boundary and orientations,
`BordismTriangulation.IsFull.signedMoves` after `BordismTriangulation.exists_normalNumbering`,
with the dual of one move in `OrbifoldDatum.move_of_exchange`, together
`OrbifoldDatum.moves_bordism`; the datum leaves each of them invariant,
`OrbifoldDatum.map_eq_map_of_move`. Departures: a limit over triangulations is the image of a
cylinder idempotent (`StateResolution.toFunctor`), and a bordism acts between the values of its
two ends, instead of through the bordism bent to one out of the empty manifold; gluing and
disjoint union are `OrbifoldLabels.Decoration.family` and `OrbifoldLabels.Decoration.tensorData`,
assembled in `exists_orbifoldTheory_of_decoration`. -/
theorem exists_orbifoldTheory_proved {m : ℕ} {k : Type w} [Field k]
    {D : DefectData.{u} (m + 1)}
    (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.Braided] (A : OrbifoldDatum Z) :
    Nonempty A.toOrbifoldLabels.Decoration ∧
    ∃ T : BordismB.TQFT m (ModuleCat.{w} k),
      IsOrbifoldTheory A T ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} (W : BordismB X Y)
        (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y),
        Nonempty (BordismTriangulation W τ₁ τ₂)) ∧
      (∀ X : BordismB.ClosedOrientedManifold m, Nonempty (OrderedTriangulation X)) ∧
      ∀ Δ : A.toOrbifoldLabels.Decoration,
        (∀ {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
          {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
          (t : BordismTriangulation W τ₁ τ₂) (t' : BordismTriangulation W' τ₁ τ₂),
          @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W') →
            Z.map (Δ.bordism t).toHom = Z.map (Δ.bordism t').toHom) ∧
        (∀ {X : BordismB.ClosedOrientedManifold m} {W : BordismB X X} {τ : OrderedTriangulation X}
          (t : BordismTriangulation W τ τ), @Eq (X ⟶ X) (BordismB.Hom.mk W) (𝟙 X) →
            Z.map (Δ.bordism t).toHom ≫ Z.map (Δ.bordism t).toHom = Z.map (Δ.bordism t).toHom) ∧
        ∀ (W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
            (𝟙_ (BordismB.ClosedOrientedManifold m)))
          {τ₁ τ₂ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
          (t : BordismTriangulation W τ₁ τ₂),
          letI := T.laxBraided
          letI := T.isIso_ε
          ∃ (h₁ : 𝟙_ (DefectObj D) = Δ.obj τ₁) (h₂ : 𝟙_ (DefectObj D) = Δ.obj τ₂),
            ε T.toFunctor ≫ T.map (BordismB.Hom.mk W) ≫ inv (ε T.toFunctor) =
              ε Z ≫ Z.map (eqToHom h₁ ≫ (Δ.bordism t).toHom ≫ eqToHom h₂.symm) ≫
                Functor.OplaxMonoidal.η Z := by
  obtain ⟨Δ⟩ := A.nonempty_decoration
  obtain ⟨T, hT, h₁, h₂, h₃⟩ :=
    exists_orbifoldTheory_of_decoration A Δ fun t t' h => A.map_bordism_eq Δ t t' h
  exact ⟨⟨Δ⟩, T, hT, h₁, h₂, fun Δ' => Subsingleton.elim Δ Δ' ▸ h₃⟩

end DefectTQFT

end
