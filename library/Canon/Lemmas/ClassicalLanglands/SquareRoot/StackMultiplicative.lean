import Canon.ClassicalLanglands.WeilPairing.Natural
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet

/-!
# Short exact families and classes of determinants

Natural multiplicativity isomorphisms of determinants of cohomology show that for a short exact
sequence of families of vector bundles over a stack the class of the determinant line bundle of
the middle family is the product of the classes of the two outer ones.

## Main results

* `StackFamily.detClass_eq_mul_of_isNaturalMultiplicativity`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry.DetCohomology

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}
  {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop} (bc : DetBaseChange f P)

namespace StackFamily

/-- Natural multiplicativity gives the middle family of a short exact sequence of families the
product of the classes of the outer families. -/
theorem detClass_eq_mul_of_isNaturalMultiplicativity {μ}
    (hμ : IsNaturalMultiplicativity f μ) (hP : ∀ S E, P S E → E.IsVectorBundle)
    (huniq : ∀ {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules} (hE : P S E)
      (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)),
      IsDetBaseChange φ E β → β = bc.map φ hE)
    (F G K : StackFamily f π P) (i : ∀ y, G.obj y ⟶ F.obj y) (q : ∀ y, F.obj y ⟶ K.obj y)
    (w : ∀ y, i y ≫ q y = 0) (hex : ∀ y, (ShortComplex.mk (i y) (q y) (w y)).ShortExact)
    (hi : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (i b) ≫ (F.map g).hom =
        (G.map g).hom ≫ i a)
    (hq : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (q b) ≫ (K.map g).hom =
        (F.map g).hom ≫ q a) :
    F.detClass bc = G.detClass bc * K.detClass bc := by
  let T (y : Y) := ShortComplex.mk (i y) (q y) (w y)
  refine F.detClass_eq_mul bc G K (fun y => μ (π.obj y) (T y) (hex y) (hP _ _ (G.prop y))
    (hP _ _ (F.prop y)) (hP _ _ (K.prop y))) fun {a b} g => ?_
  let e : (T b).map (Scheme.Modules.pullback (totalMap f (π.map g))) ≅ T a :=
    ShortComplex.isoMk (G.map g) (F.map g) (K.map g) (hi g).symm (hq g).symm
  have hex' := ShortComplex.shortExact_of_iso e.symm (hex a)
  have v₁ := hP _ _ (bc.prop_pullback (π.map g) (G.prop b))
  have v₂ := hP _ _ (bc.prop_pullback (π.map g) (F.prop b))
  have v₃ := hP _ _ (bc.prop_pullback (π.map g) (K.prop b))
  have hnat := hμ.1 (π.obj a) _ (T a) hex' v₁ v₂ v₃ (hex a) (hP _ _ (G.prop a))
    (hP _ _ (F.prop a)) (hP _ _ (K.prop a)) e
  obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsq⟩ := hμ.2 (π.obj b) (π.obj a) (π.map g) (T b) (hex b)
    (hP _ _ (G.prop b)) (hP _ _ (F.prop b)) (hP _ _ (K.prop b)) hex' v₁ v₂ v₃
  show (Scheme.Modules.pullback (π.map g).left).map _ ≫ tensorPullback (π.map g).left _ _ ≫
      tensorMap (bc.map (π.map g) (G.prop b) ≫ detCohomologyMap (G.map g))
        (bc.map (π.map g) (K.prop b) ≫ detCohomologyMap (K.map g)) =
    (bc.map (π.map g) (F.prop b) ≫ detCohomologyMap (F.map g)) ≫ _
  rw [← huniq _ (G.prop b) _ hb₁, ← huniq _ (F.prop b) _ hb₂, ← huniq _ (K.prop b) _ hb₃]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (b₂.hom ≫ ·) hnat).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hsq).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((tensorMap_comp _ _ _ _).trans ?_)
  rfl

end StackFamily

end AlgebraicGeometry.DetCohomology
