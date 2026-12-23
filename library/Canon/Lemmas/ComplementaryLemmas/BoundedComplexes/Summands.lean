/-
The summands of the composite of two bounded complexes of 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Complexes.CompositeTwoTerm
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex

/-!
# The summands of the composite of two complexes

A term of the composite of two bounded complexes is the direct sum of the composites of their terms:
besides the inclusions of the summands there are the projections.  So an additive functor carries
the inclusions to maps that are jointly epimorphic.
-/

open CategoryTheory Limits HomologicalComplex Bicategory FoamCat

noncomputable section

universe w v u

namespace ComplementaryLemmas.BoundedComplexes

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c d : B}

section Projections

variable (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)

open scoped Classical in
/-- The projection of a term of the composite onto a summand. -/
def proj (i j n : ℤ) (h : i + j = n) : (hcompComplex K L).1.X n ⟶ K.1.X i ≫ L.1.X j :=
  (exists_hcompComplex_desc (K := K) (L := L) fun s t (hst : s + t = n) =>
    if hs : s = i then eqToHom (show K.1.X s ≫ L.1.X t = K.1.X i ≫ L.1.X j by
      obtain rfl : t = j := by omega
      rw [hs]) else 0).choose

variable {K L}

/-- The inclusion of a summand followed by its projection is the identity. -/
theorem ι_proj (i j n : ℤ) (h : i + j = n) :
    hcompComplexι K L i j n h ≫ proj K L i j n h = 𝟙 _ :=
  ((exists_hcompComplex_desc _).choose_spec i j h).trans ((dif_pos rfl).trans rfl)

/-- The inclusion of a summand followed by the projection onto another one is zero. -/
theorem ι_proj_of_ne {i j s t n : ℤ} (h : i + j = n) (hst : s + t = n) (hs : i ≠ s) :
    hcompComplexι K L i j n h ≫ proj K L s t n hst = 0 :=
  ((exists_hcompComplex_desc _).choose_spec i j h).trans (dif_neg hs)

/-- A term of the composite is the sum of finitely many summands. -/
theorem sum_proj_ι (n : ℤ) :
    ∑ i ∈ K.2.toFinset, proj K L i (n - i) n (by omega) ≫ hcompComplexι K L i (n - i) n (by omega) =
      𝟙 ((hcompComplex K L).1.X n) := by
  refine hcompComplex_hom_ext fun i j hij => ?_
  obtain rfl : j = n - i := by omega
  rw [Category.comp_id, Preadditive.comp_sum]
  by_cases hi : IsZero (K.1.X i)
  · exact (isZero_summand (.inl hi)).eq_of_src _ _
  · rw [Finset.sum_eq_single_of_mem i (K.2.mem_toFinset.2 hi) fun s _ hs => ?_, ← Category.assoc,
      ι_proj, Category.id_comp]
    rw [← Category.assoc, ι_proj_of_ne _ _ hs.symm, zero_comp]

/-- Maps out of the image of a term of the composite under an additive functor agree if they agree
on the images of the summands. -/
theorem map_hom_ext {D : Type*} [Category D] [Preadditive D] (Φ : (a ⟶ c) ⥤ D) [Φ.Additive] {n : ℤ}
    {T : D} {s t : Φ.obj ((hcompComplex K L).1.X n) ⟶ T}
    (h : ∀ i j hij, Φ.map (hcompComplexι K L i j n hij) ≫ s =
      Φ.map (hcompComplexι K L i j n hij) ≫ t) : s = t := by
  rw [← Category.id_comp s, ← Category.id_comp t, ← Φ.map_id, ← sum_proj_ι, Φ.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Φ.map_comp, Category.assoc, Category.assoc, h]

end Projections

/-- The composite of two chain maps on a summand. -/
@[reassoc]
theorem ι_map {K K' : BoundedHomComplex a b} {L L' : BoundedHomComplex b c} (f : K.1 ⟶ K'.1)
    (g : L.1 ⟶ L'.1) (i j n : ℤ) (h : i + j = n) :
    hcompComplexι K L i j n h ≫ (hcompComplexMap f g).f n =
      f.f i ▷ L.1.X j ≫ K'.1.X i ◁ g.f j ≫ hcompComplexι K' L' i j n h := by
  have := precomposing_additive a b c
  have : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  exact ι_mapBifunctorMap f g (precomposing a b c) (ComplexShape.up ℤ) i j n h

/-- The associator on a summand. -/
@[reassoc]
theorem ι_associator (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (M : BoundedHomComplex c d) {i j l p q n : ℤ} (hp : i + j = p) (hq : j + l = q)
    (hn : p + l = n) :
    hcompComplexι K L i j p hp ▷ M.1.X l ≫ hcompComplexι (hcompComplex K L) M p l n hn ≫
        (hcompComplexAssociator K L M).hom.f n =
      (α_ (K.1.X i) (L.1.X j) (M.1.X l)).hom ≫ K.1.X i ◁ hcompComplexι L M j l q hq ≫
        hcompComplexι K (hcompComplex L M) i q n (by omega) := by
  have := precomposing_additive a b c
  have := precomposing_additive b c d
  have := precomposing_additive a b d
  have := precomposing_additive a c d
  have : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  have : ∀ g : b ⟶ c, ((precomposing b c d).obj g).Additive := precomposing_obj_additive b c d
  have : ∀ g : a ⟶ b, ((precomposing a b d).obj g).Additive := precomposing_obj_additive a b d
  have : ∀ g : a ⟶ c, ((precomposing a c d).obj g).Additive := precomposing_obj_additive a c d
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing b c d) L.2 M.2
  have : HasMapBifunctor (mapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ)) M.1
      (precomposing a c d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a c d) (hcompComplex K L).2 M.2
  have : HasMapBifunctor K.1 (mapBifunctor L.1 M.1 (precomposing b c d) (ComplexShape.up ℤ))
      (precomposing a b d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b d) K.2 (hcompComplex L M).2
  have := hasGoodTrifunctor₁₂Obj_of_isBounded (precomposing a b c) (precomposing a c d)
    K.1 L.1 M.1 K.2 L.2
  have := hasGoodTrifunctor₂₃Obj_of_isBounded (precomposing a b d) (precomposing b c d)
    K.1 L.1 M.1 L.2 M.2
  have h₁ := mapBifunctor₁₂.ι_eq (precomposing a b c) (precomposing a c d) K.1 L.1 M.1
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j l p n hp hn
  have h₂ := mapBifunctor₂₃.ι_eq (precomposing a b d) (precomposing b c d) K.1 L.1 M.1
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j l q n hq
    (show i + q = n by omega)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (hcompComplexAssociator K L M).hom.f n) h₁.symm).trans ?_
  refine (ι_mapBifunctorAssociatorX_hom _ K.1 L.1 M.1 (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) i j l n _).trans ?_
  exact congrArg ((α_ (K.1.X i) (L.1.X j) (M.1.X l)).hom ≫ ·) h₂

end ComplementaryLemmas.BoundedComplexes
