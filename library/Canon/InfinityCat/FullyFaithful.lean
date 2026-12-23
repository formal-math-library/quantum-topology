import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.InfinityFoundations.HomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Fully faithful functors between infinity-categories

A functor is fully faithful when it induces homotopy equivalences on all mapping spaces.  The
mapping spaces of a simplicial set are those of an infinity-category that receives an inner anodyne
map from it.

## Main definitions

* `InfinityCat.IsFullyFaithful F`: the map `F` induces a homotopy equivalence of mapping spaces
  for every pair of objects of its source.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The map from `C(x, y)` to `D(F x, F y)` that carries an arrow to its composite with `F`. -/
noncomputable def mapSpaceMap (F : C ⟶ D) (x y : C _⦋0⦌) :
    C.mapSpace x y ⟶ D.mapSpace (F.app _ x) (F.app _ y) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map F) (𝟙 _) (F ⊗ₘ F)
    (by
      have key (v : Δ[1] _⦋0⦌) : (lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C) ≫ F =
          (ihom Δ[1]).map F ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app D := by
        rw [Category.assoc, ← ihom.ev_naturality, ← Category.assoc, lift_whiskerLeft,
          Category.id_comp, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, key]
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, key])
    (by simp only [lift_map, const_comp, comp_lift, Category.id_comp])

/-- A map `F : C ⟶ D` of simplicial sets is *fully faithful* if for every two objects `x` and `y`
of `C` it induces an isomorphism, in the homotopy category of spaces, from the mapping space of
`x` and `y` to that of their images.  The mapping spaces are taken in infinity-categories `C'` and
`D'` that receive inner anodyne maps from `C` and `D`, between which `F` extends to a map `F'`.  If
`C` and `D` are infinity-categories themselves, this says that `C(x, y) ⟶ D(F x, F y)` is a
homotopy equivalence for every `x` and `y`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.148.
See more: lurie-htt p.61 ; Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17,
2024), Definition 6.8.2(i); Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.10.1;
Lurie, Kerodon
Convention: for quasicategories the mapping spaces are Kan complexes and model those of the homotopy category enriched in spaces, so a weak homotopy equivalence between them is a homotopy equivalence; for other simplicial sets they are those of a quasicategory that receives an inner anodyne map. -/
def IsFullyFaithful (F : C ⟶ D) : Prop :=
  ∃ (C' D' : SSet.{u}) (i : C ⟶ C') (j : D ⟶ D') (F' : C' ⟶ D'),
    Quasicategory C' ∧ Quasicategory D' ∧ innerAnodyneExtensions i ∧ innerAnodyneExtensions j ∧
      i ≫ F' = F ≫ j ∧ ∀ x y : C _⦋0⦌,
        InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F' (i.app _ x) (i.app _ y))

end InfinityCat
