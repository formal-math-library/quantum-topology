/-
The family of all unions of given atoms, for the comparison through closings.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Assembly
import Mathlib.Algebra.Free

/-!
# Unions of atoms

Given atoms, surfaces with a triangulation and a vector in either theory, the bracketed lists of
atoms and empty surfaces form a family with products for vectors.  It is closed under unions and
reaches the unit by cylinders, so the comparison asks only for the closings of this family, for
atoms spanning the spaces of connected surfaces and for a bound on dimensions.

## Main definitions

* `FieldTheoryResults.Orbifold.listSurface`: the union of a bracketed list.
* `FieldTheoryResults.Orbifold.listVector`: its vector in a theory on plain surfaces.
* `FieldTheoryResults.Orbifold.IsStateSum.listTriangulation`, `IsStateSum.listValue`: its triangulation and
  its vector in a state sum.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic_of_atoms`: the comparison.
-/

open scoped Manifold TensorProduct
open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u u' w

namespace FieldTheoryResults.Orbifold

variable {I : Type w} (A : I → BordismB.ExtendedSurface)

/-- The union of a bracketed list of atoms and empty surfaces. -/
def listSurface : FreeMagma (Option I) → BordismB.ExtendedSurface
  | .of none => BordismB.ExtendedSurface.empty
  | .of (some a) => A a
  | .mul l l' => (listSurface l).sum (listSurface l')

variable {k : Type v} [Field k] {C' : Type u'} [Category.{v} C'] [MonoidalCategory C']
  [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'}
  {r' : k} (Z' : RTTheory k θ' r')

/-- The product of the vectors of the atoms of a list. -/
def listVector (v : ∀ a, Z'.obj (DecoratedSurface.ofExtended (A a))) :
    ∀ l, Z'.obj (DecoratedSurface.ofExtended (listSurface A l))
  | .of none => Z'.unit.hom.hom (1 : k)
  | .of (some a) => v a
  | .mul l l' => ((Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj
      (ofExtended_sum (listSurface A l) (listSurface A l')))).hom
        (listVector v l ⊗ₜ[k] listVector v l')

namespace IsStateSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} (hV : IsStateSum D Z V)

/-- A cylinder takes the product of fixed vectors to their product at any union of the
triangulations. -/
theorem cylinder_unionIso {S S' : BordismB.ExtendedSurface} (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) (x : Z.obj (D.dualSurface S τ))
    (x' : Z.obj (D.dualSurface S' τ')) (hx : (V (trivialCylinder S) τ τ).hom x = x)
    (hx' : (V (trivialCylinder S') τ' τ').hom x' = x')
    (τ'' : OrderedTriangulation (S.sum S').surface)
    (hτ'' : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b)
    (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'') :
    (V (trivialCylinder (S.sum S')) (hV.unionTriangulation S S' τ τ') τ'').hom
        ((hV.unionIso S S' τ τ').hom.hom (x ⊗ₜ[k] x')) =
      ((Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)).hom (x ⊗ₜ[k] x') := by
  have e := congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[k] x'))
    (hV.cylinder_sum τ τ τ' τ' _ τ'' (hV.isSum_unionTriangulation S S' τ τ') hτ''
      (hV.dualSurface_unionTriangulation S S' τ τ') h)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hx, hx'] at e
  exact e.symm

include hV in
/-- A cylinder takes the unit vector of one triangulation of the empty surface to that of
another. -/
theorem cylinder_unit (τ σ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
    (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ)
    (h' : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty σ) :
    (V (trivialCylinder BordismB.ExtendedSurface.empty) τ σ).hom
        ((Z.unit.hom ≫ eqToHom (congrArg Z.obj h)).hom (1 : k)) =
      (Z.unit.hom ≫ eqToHom (congrArg Z.obj h')).hom (1 : k) := by
  rw [← hV.cylinder_empty τ σ h h', ← ModuleCat.comp_apply, Category.assoc]

/-- The triangulation of a list: the chosen unions of those of the atoms. -/
def listTriangulation (σ : ∀ a, OrderedTriangulation (A a).surface) :
    ∀ l, OrderedTriangulation (listSurface A l).surface
  | .of none => hV.base _
  | .of (some a) => σ a
  | .mul l l' => hV.unionTriangulation _ _ (listTriangulation σ l) (listTriangulation σ l')

/-- The vector of a list in the state sum: the product of those of the atoms. -/
def listValue (σ : ∀ a, OrderedTriangulation (A a).surface)
    (w : ∀ a, Z.obj (D.dualSurface (A a) (σ a))) :
    ∀ l, Z.obj (D.dualSurface (listSurface A l) (hV.listTriangulation A σ l))
  | .of none => (Z.unit.hom ≫ eqToHom (congrArg Z.obj (hV.dualSurface_empty (hV.base _)))).hom
      (1 : k)
  | .of (some a) => w a
  | .mul l l' => (hV.unionIso _ _ _ _).hom.hom (listValue σ w l ⊗ₜ[k] listValue σ w l')

variable (σ : ∀ a, OrderedTriangulation (A a).surface)
  (w : ∀ a, Z.obj (D.dualSurface (A a) (σ a)))

/-- Cylinders fix the vectors of lists when they fix those of atoms. -/
theorem listValue_fixed (hfix : ∀ a, (V (trivialCylinder (A a)) (σ a) (σ a)).hom (w a) = w a) :
    ∀ l, (V (trivialCylinder (listSurface A l)) (hV.listTriangulation A σ l)
      (hV.listTriangulation A σ l)).hom (hV.listValue A σ w l) = hV.listValue A σ w l
  | .of none => hV.cylinder_unit _ _ (hV.dualSurface_empty _) (hV.dualSurface_empty _)
  | .of (some a) => hfix a
  | .mul l l' =>
    hV.cylinder_unionIso _ _ _ _ (listValue_fixed hfix l) (listValue_fixed hfix l') _
      (hV.isSum_unionTriangulation _ _ _ _) (hV.dualSurface_unionTriangulation _ _ _ _)

/-- **The comparison from atoms.**  Let atoms have triangulations and vectors in both theories,
fixed by the cylinders, such that all unions of atoms have the same closings and the images of
their vectors span the spaces of connected surfaces.  A state sum that respects gluings and
unions and whose spaces are no bigger gives that theory: every orbifold is monoidally isomorphic
to it. -/
theorem isMonoidallyIsomorphic_of_atoms
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (hunion : ∀ {S T S' T' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S T)
      (W' : BordismB.ExtendedBordismB S' T') (τ : OrderedTriangulation S.surface)
      (σ : OrderedTriangulation T.surface) (τ' : OrderedTriangulation S'.surface)
      (σ' : OrderedTriangulation T'.surface) (τ'' : OrderedTriangulation (S.sum S').surface)
      (σ'' : OrderedTriangulation (T.sum T').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      (∃ a b, OrderedTriangulation.IsSum (X := T.surface) (Y := T'.surface) σ'' σ σ' a b) →
      ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
        (h' : (D.dualSurface T σ).sum (D.dualSurface T' σ') = D.dualSurface (T.sum T') σ''),
        (V W τ σ ⊗ₘ V W' τ' σ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (W.sum W') τ'' σ'')
    (v : ∀ a, Z'.obj (DecoratedSurface.ofExtended (A a)))
    (hfix : ∀ a, (V (trivialCylinder (A a)) (σ a) (σ a)).hom (w a) = w a)
    (hclose : ∀ l (W : BordismB.ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty)
      τ (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ),
      (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom
          ((V W (hV.listTriangulation A σ l) τ).hom (hV.listValue A σ w l)) =
        Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom (listVector A Z' v l)))
    (hconn : ∀ S : BordismB.ExtendedSurface, ConnectedSpace S.surface.carrier →
      Submodule.span k (Set.range fun q : Σ a, BordismB.ExtendedBordismB (A a) S =>
        (Z'.map (plainBordism q.2)).hom (v q.1)) = ⊤)
    (hrangeFin : ∀ S τ, Module.Finite k (LinearMap.range (V (trivialCylinder S) τ τ).hom))
    (hdim : ∀ S τ, Module.finrank k (LinearMap.range (V (trivialCylinder S) τ τ).hom) ≤
      Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)))
    (O : OrbifoldRTTheory D Z) : O.IsMonoidallyIsomorphic Z' := by
  refine hV.isMonoidallyIsomorphic_of_connected hcomp hunion (listSurface A)
    (hV.listTriangulation A σ) (listVector A Z' v) (hV.listValue A σ w)
    (hV.listValue_fixed A σ w hfix) (fun l l' => ?_) ?_ hclose (fun S hS => ?_) hrangeFin hdim O
  · refine ⟨.mul l l', trivialCylinder ((listSurface A l).sum (listSurface A l')), ?_,
      fun τ'' hτ'' h => ?_⟩
    · exact congrArg (fun f => ModuleCat.Hom.hom f (listVector A Z' v (.mul l l')))
        (map_plain_id Z' ((listSurface A l).sum (listSurface A l')))
    · exact hV.cylinder_unionIso _ _ _ _ (hV.listValue_fixed A σ w hfix l)
        (hV.listValue_fixed A σ w hfix l') τ'' hτ'' h
  · refine ⟨.of none, trivialCylinder BordismB.ExtendedSurface.empty, ?_, fun τ h => ?_⟩
    · exact congrArg (fun f => ModuleCat.Hom.hom f (listVector A Z' v (.of none)))
        (map_plain_id Z' BordismB.ExtendedSurface.empty)
    · exact hV.cylinder_unit (hV.base _) τ (hV.dualSurface_empty _) h
  · refine eq_top_mono (Submodule.span_mono ?_) (hconn S hS)
    rintro x ⟨q, rfl⟩
    exact ⟨⟨FreeMagma.of (some q.1), q.2⟩, rfl⟩

end IsStateSum

end FieldTheoryResults.Orbifold

end
