import Canon.CategoryTheory.Monoidal.BalancedQuotient.Functor
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Formalism
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Characters and equivariant structures on the functions

Let a functor of groups `K` on the `k`-algebras act on a functor `Y`. The functions on `Y` are the
sheaf with the module `R` at every point of `Y(R)`. A character of `K` gives a lifting of the action
to it. Characters with different values at an element with a fixed point give liftings that are not
isomorphic.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.functions Y`: the sheaf of functions.
* `ComplementaryLemmas.FunctorSheaves.characterSheaf Y χ hχ`: the functions with the action by a character.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

open ModuleFamilies

variable {k : Type u} [CommRing k] (Y : CommAlgCat.{u} k ⥤ Type u)

/-- The sheaf with the module `R` at every point of `Y(R)`. -/
def functions : Y.Elements ⥤ LargeModule k where
  obj p := LargeModule.of k p.1
  map f := LargeModule.ofHom (M := LargeModule.of k _) (N := LargeModule.of k _) f.1.hom.toLinearMap

variable {Y}

/-- The multiplication by a function `c` on the sheaf of functions. -/
def scale (c : ∀ R : CommAlgCat.{u} k, Y.obj R → R)
    (hc : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (y : Y.obj R), c S (Y.map f y) = f.hom (c R y)) :
    functions Y ⟶ functions Y where
  app p := LargeModule.ofHom (M := LargeModule.of k p.1) (N := LargeModule.of k p.1)
    (LinearMap.mulLeft k (c p.1 p.2))
  naturality p p' f := LargeModule.hom_ext <| LinearMap.ext fun r : p.1 =>
    ((map_mul f.1.hom (c p.1 p.2) r).trans (congrArg (· * f.1.hom r)
      ((hc f.1 p.2).symm.trans (congrArg (c p'.1) f.2)))).symm

lemma scale_one {c : ∀ R : CommAlgCat.{u} k, Y.obj R → R} {hc} (h : ∀ R y, c R y = 1) :
    scale c hc = 𝟙 _ :=
  NatTrans.ext <| funext fun p => LargeModule.hom_ext <| LinearMap.ext fun r : p.1 =>
    (congrArg (· * r) (h p.1 p.2)).trans (one_mul r)

lemma scale_comp {c c' c'' : ∀ R : CommAlgCat.{u} k, Y.obj R → R} {hc hc' hc''}
    (h : ∀ R y, c'' R y = c' R y * c R y) : scale c hc ≫ scale c' hc' = scale c'' hc'' :=
  NatTrans.ext <| funext fun p => LargeModule.hom_ext <| LinearMap.ext fun r : p.1 =>
    ((congrArg (· * r) (h p.1 p.2)).trans (mul_assoc (c' p.1 p.2) (c p.1 p.2) r)).symm

variable (Y) {K : CommAlgCat.{u} k ⥤ GrpCat.{u}} [ModObj (functorGrp K).X Y]
  (χ : ∀ R : CommAlgCat.{u} k, K.obj R →* R)
  (hχ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : K.obj R), χ S (K.map f g) = f.hom (χ R g))

/-- The functions on `Y` with the lifting of the action of `K` by a character of `K`. -/
def characterSheaf : ShriekSheafFormalism.EquivariantSheaf (formalism (CommAlgCat.{u} k) k)
    (functorGrp K).X (Y := Y) ⊤ where
  obj :=
    { obj := functions Y
      hom := fun T g _ _ _ => scale (Y := T) (fun R t => χ R (g.app R t)) fun f t =>
        (congrArg (χ _) (NatTrans.naturality_apply g f t)).trans (hχ f _)
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        subst_vars
        rfl
      hom_one := fun T _ _ => scale_one (Y := T) fun R _ => map_one (χ R)
      hom_comp := fun T _ _ _ _ _ _ _ _ => scale_comp (Y := T) fun R _ => map_mul (χ R) _ _ }
  property := trivial

variable {Y χ hχ} in
/-- If the functions with the action by a character are isomorphic to the functions with the trivial
action, then the character is trivial at every element with a fixed point. -/
theorem eq_one_of_iso {χ₁ : ∀ R : CommAlgCat.{u} k, K.obj R →* R} {h₁} (h : ∀ R g, χ₁ R g = 1)
    (e : characterSheaf Y χ₁ h₁ ≅ characterSheaf Y χ hχ) {R : CommAlgCat.{u} k} (g : K.obj R)
    (y : Y.obj R) (hy : γ[(functorGrp K).X, Y].app R (g, y) = y) : χ R g = 1 := by
  let f (y : Y.obj R) : R →ₗ[k] R := LargeModule.hom (M := LargeModule.of k R)
    (N := LargeModule.of k R) (e.hom.hom.hom.app (Y.elementsMk R y))
  let f' (y : Y.obj R) : R →ₗ[k] R := LargeModule.hom (M := LargeModule.of k R)
    (N := LargeModule.of k R) (e.inv.hom.hom.app (Y.elementsMk R y))
  have hf (r : R) : f y (f' y r) = r := by
    have := congrArg (fun t => t.hom.hom.app (Y.elementsMk R y)) e.inv_hom_id
    exact LinearMap.congr_fun (congrArg LargeModule.hom this) r
  have key (r : R) : χ R g * f y r = f (γ[(functorGrp K).X, Y].app R (g, y)) (χ₁ R g * r) := by
    have := e.hom.hom.comm (Y := (functorGrp K).X ⊗ Y) (fst _ _) (snd _ _)
      γ[(functorGrp K).X, Y] (by simp [Hom.smul_def])
    exact LinearMap.congr_fun (congrArg (fun t => LargeModule.hom (M := LargeModule.of k R)
      (N := LargeModule.of k R) (NatTrans.app t
        (Functor.elementsMk ((functorGrp K).X ⊗ Y) R (g, y)))) this) r
  have := key (f' y 1)
  rwa [hy, h, one_mul, hf, mul_one] at this

end ComplementaryLemmas.FunctorSheaves
