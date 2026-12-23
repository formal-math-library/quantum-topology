import Canon.DefectTQFT.Orbifold.Theory

/-!
# The generalised orbifold of a defect theory: statement
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace DefectTQFT

universe u w

/-- **The generalised orbifold of a defect theory is a closed theory.** For defect data of
dimension `n = m + 1`, a defect theory `Z` and an orbifold datum `A` for it, the decorated duals
are objects and bordisms and there is a closed theory that is the `A`-orbifold of `Z`: every
bordism has a triangulation extending given ones of its ends; on the decorated duals, which are
unique, the value of `Z` depends only on the class of the bordism and the triangulations of the
ends; on a cylinder with one triangulation at both ends it is idempotent; and on a closed manifold
the value of the orbifold is that of `Z` on any decorated triangulation.

First proved or stated (we believe): Carqueville, Runkel, Schaumann (2019), Orbifolds of n-dimensional defect TQFTs.
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.51
Convention: closed manifolds and bordisms are smooth, the triangulations of class C¹, and decorated bordisms are piecewise linear.
Catalogue: qt-thm-w-generalised-orbifold-of-a-defect-tqft-is-a-close -/
theorem exists_orbifoldTheory {m : ℕ} {k : Type w} [Field k] {D : DefectData.{u} (m + 1)}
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
                Functor.OplaxMonoidal.η Z :=
  sorry

end DefectTQFT

end
