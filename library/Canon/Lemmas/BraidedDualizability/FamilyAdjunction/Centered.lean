/-
Centered bimodules of families of vector spaces along maps of index types.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Braided
import Canon.Lemmas.BraidedDualizability.FamilyDual.Bimodules
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.PrTensor.Centered

/-!
# Centered bimodules of families

* `FamilyDual.famCentered`: the families indexed by `J` as a centered bimodule category between
  two algebras of families, along maps of index types under which the maps to the two braided
  categories agree.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {S T K K' J : Type u}

attribute [local instance] famPreadditive famLinear

/-- A pair of degree `(s, t)` passed across a vector space, to equal degrees. -/
noncomputable def centeringAt (X : Fam k S) (Y : Fam k T) {s s' : S} {t t' : T} (hs : s = s')
    (ht : t = t') (M : ModuleCat.{u} k) : (X s ⊗ Y t) ⊗ M ≅ M ⊗ (X s' ⊗ Y t') :=
  β_ (X s ⊗ Y t) M ≪≫ whiskerLeftIso M (eqToIso (by rw [hs, ht]))

/-- Between equal degrees it is the braiding. -/
theorem centeringAt_rfl (X : Fam k S) (Y : Fam k T) (s : S) (t : T) (M : ModuleCat.{u} k) :
    (centeringAt X Y (rfl : s = s) (rfl : t = t) M).hom = (β_ (X s ⊗ Y t) M).hom := by
  simp [centeringAt]

/-- A tensor product of pairs is passed across a vector space in two steps. -/
theorem centeringAt_tensor (X X' : Fam k S) (Y Y' : Fam k T) {s s' : S} {t t' : T} (hs : s = s')
    (ht : t = t') (M : ModuleCat.{u} k) :
    (centeringAt (X ⊗ X') (Y ⊗ Y') hs ht M).hom =
      tensorδ (X s) (Y t) (X' s) (Y' t) ▷ M ≫ (α_ (X s ⊗ Y t) (X' s ⊗ Y' t) M).hom ≫
        (X s ⊗ Y t) ◁ (centeringAt X' Y' hs ht M).hom ≫
          (α_ (X s ⊗ Y t) M (X' s' ⊗ Y' t')).inv ≫
            (centeringAt X Y hs ht M).hom ▷ (X' s' ⊗ Y' t') ≫
              (α_ M (X s' ⊗ Y t') (X' s' ⊗ Y' t')).hom ≫
                M ◁ tensorμ (X s') (Y t') (X' s') (Y' t') := by
  subst hs ht
  rw [centeringAt_rfl, centeringAt_rfl, centeringAt_rfl]
  have h := BraidedCategory.braiding_tensor_left_hom (X s ⊗ Y t) (X' s ⊗ Y' t) M
  have n := BraidedCategory.braiding_naturality_left (tensorμ (X s) (Y t) (X' s) (Y' t)) M
  have i :
      tensorδ (X s) (Y t) (X' s) (Y' t) ▷ M ≫ tensorμ (X s) (Y t) (X' s) (Y' t) ▷ M = 𝟙 _ := by
    simp [← comp_whiskerRight]
  calc (β_ ((X s ⊗ X' s) ⊗ (Y t ⊗ Y' t)) M).hom
      = tensorδ (X s) (Y t) (X' s) (Y' t) ▷ M ≫
          (β_ ((X s ⊗ Y t) ⊗ (X' s ⊗ Y' t)) M).hom ≫
            M ◁ tensorμ (X s) (Y t) (X' s) (Y' t) := by rw [← n, reassoc_of% i]
    _ = _ := by rw [h]; simp only [Category.assoc]

/-- The tensorator of an algebra of families in one degree is the middle-four exchange. -/
theorem famAlg_μ_f (f : K → S) (g : K → T) (p q : Fam k S × Fam k T) (i : K) :
    ((famAlg (k := k) f g).monoidal.toLaxMonoidal.μ p q).f i =
      tensorμ (p.1 (f i)) (p.2 (g i)) (q.1 (f i)) (q.2 (g i)) := by
  refine (?_ : _ = 𝟙 _ ≫ tensorμ (p.1 (f i)) (p.2 (g i)) (q.1 (f i)) (q.2 (g i))).trans
    (Category.id_comp _)
  rfl

/-- The inverse tensorator of an algebra of families in one degree. -/
theorem famAlg_δ_f (f : K → S) (g : K → T) (p q : Fam k S × Fam k T) (i : K) :
    ((famAlg (k := k) f g).monoidal.toOplaxMonoidal.δ p q).f i =
      tensorδ (p.1 (f i)) (p.2 (g i)) (q.1 (f i)) (q.2 (g i)) := by
  refine (?_ : _ = tensorδ (p.1 (f i)) (p.2 (g i)) (q.1 (f i)) (q.2 (g i)) ≫ 𝟙 _).trans
    (Category.comp_id _)
  rfl

/-- The families indexed by `J` as a centered bimodule category between algebras of families,
along maps compatible with their maps of index types. With `f = g = id` or `f' = g' = id` its
source or target is the regular algebra (`regular_eq_famAlg`). -/
@[reducible]
noncomputable def famCentered (f : K → S) (g : K → T) (f' : K' → S) (g' : K' → T) (a : J → K)
    (b : J → K') (hf : ∀ j, f (a j) = f' (b j)) (hg : ∀ j, g (a j) = g' (b j)) :
    CenteredBimod (famAlg (k := k) f g) (famAlg (k := k) f' g') where
  toBimodCatB := famBimod a b
  centering p m := isoMk fun j => centeringAt p.1 p.2 (hf j) (hg j) (m j)
  centering_naturality {p p' m m'} φ h := funext fun j => by
    change ((φ.1 (f (a j)) ⊗ₘ φ.2 (g (a j))) ⊗ₘ h j) ≫
        (centeringAt p'.1 p'.2 (hf j) (hg j) (m' j)).hom =
      (centeringAt p.1 p.2 (hf j) (hg j) (m j)).hom ≫
        (h j ⊗ₘ (φ.1 (f' (b j)) ⊗ₘ φ.2 (g' (b j))))
    generalize hf j = hs, hg j = ht
    generalize f (a j) = s, g (a j) = t at hs ht
    subst hs ht
    rw [centeringAt_rfl, centeringAt_rfl]
    exact BraidedCategory.braiding_naturality _ _
  centering_left p c m := funext fun j => by
    change (centeringAt p.1 p.2 (hf j) (hg j) (c (a j) ⊗ m j)).hom =
      (α_ (p.1 (f (a j)) ⊗ p.2 (g (a j))) (c (a j)) (m j)).inv ≫
        (β_ (p.1 (f (a j)) ⊗ p.2 (g (a j))) (c (a j))).hom ▷ m j ≫
          (α_ (c (a j)) (p.1 (f (a j)) ⊗ p.2 (g (a j))) (m j)).hom ≫
            c (a j) ◁ (centeringAt p.1 p.2 (hf j) (hg j) (m j)).hom ≫
              (α_ (c (a j)) (m j) (p.1 (f' (b j)) ⊗ p.2 (g' (b j)))).inv
    generalize hf j = hs, hg j = ht
    generalize f (a j) = s, g (a j) = t at hs ht
    subst hs ht
    rw [centeringAt_rfl, centeringAt_rfl]
    exact BraidedCategory.braiding_tensor_right_hom _ _ _
  centering_right p m d := funext fun j => by
    change (centeringAt p.1 p.2 (hf j) (hg j) (m j ⊗ d (b j))).hom =
      (α_ (p.1 (f (a j)) ⊗ p.2 (g (a j))) (m j) (d (b j))).inv ≫
        (centeringAt p.1 p.2 (hf j) (hg j) (m j)).hom ▷ d (b j) ≫
          (α_ (m j) (p.1 (f' (b j)) ⊗ p.2 (g' (b j))) (d (b j))).hom ≫
            m j ◁ (β_ (p.1 (f' (b j)) ⊗ p.2 (g' (b j))) (d (b j))).hom ≫
              (α_ (m j) (d (b j)) (p.1 (f' (b j)) ⊗ p.2 (g' (b j)))).inv
    generalize hf j = hs, hg j = ht
    generalize f (a j) = s, g (a j) = t at hs ht
    subst hs ht
    rw [centeringAt_rfl, centeringAt_rfl]
    exact BraidedCategory.braiding_tensor_right_hom _ _ _
  centering_tensor p q m := funext fun j => by
    change (centeringAt (p.1 ⊗ q.1) (p.2 ⊗ q.2) (hf j) (hg j) (m j)).hom =
      ((famAlg (k := k) f g).monoidal.toOplaxMonoidal.δ p q).f (a j) ▷ m j ≫
        (α_ (p.1 (f (a j)) ⊗ p.2 (g (a j))) (q.1 (f (a j)) ⊗ q.2 (g (a j))) (m j)).hom ≫
          (p.1 (f (a j)) ⊗ p.2 (g (a j))) ◁ (centeringAt q.1 q.2 (hf j) (hg j) (m j)).hom ≫
            (α_ (p.1 (f (a j)) ⊗ p.2 (g (a j))) (m j)
              (q.1 (f' (b j)) ⊗ q.2 (g' (b j)))).inv ≫
              (centeringAt p.1 p.2 (hf j) (hg j) (m j)).hom ▷
                (q.1 (f' (b j)) ⊗ q.2 (g' (b j))) ≫
                (α_ (m j) (p.1 (f' (b j)) ⊗ p.2 (g' (b j)))
                  (q.1 (f' (b j)) ⊗ q.2 (g' (b j)))).hom ≫
                  m j ◁ ((famAlg (k := k) f' g').monoidal.toLaxMonoidal.μ p q).f (b j)
    rw [famAlg_δ_f, famAlg_μ_f]
    exact centeringAt_tensor p.1 q.1 p.2 q.2 (hf j) (hg j) (m j)

end BraidedDualizability.FamilyDual
