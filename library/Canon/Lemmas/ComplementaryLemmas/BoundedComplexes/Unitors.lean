/-
The units of the composites of bounded complexes of 1-morphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Coherence

/-!
# The unitors of the composites of complexes

The identity complex is a unit on both sides.  On the summands that are not zero the unitors are
those of the bicategory, so they satisfy the triangle law with the associator.
-/

open CategoryTheory Limits HomologicalComplex Bicategory FoamCat

noncomputable section

universe w v u

namespace ComplementaryLemmas.BoundedComplexes

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]

/-- The only term of the identity complex that is not zero is the identity. -/
def identityX (a : B) : (identityComplex a).1.X 0 ≅ 𝟙 a :=
  have : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙 a)

/-- The other terms of the identity complex are zero. -/
theorem isZero_identityComplex_X (a : B) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((identityComplex a).1.X i) :=
  have : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙 a) i hi

variable [LocallyPreadditive B] {a b c : B}

/-- The left unitor on the summand that is not zero. -/
@[reassoc]
theorem ι_leftUnitor (L : BoundedHomComplex a b) (j : ℤ) :
    hcompComplexι (identityComplex a) L 0 j j (zero_add j) ≫ (hcompComplexLeftUnitor L).hom.f j =
      (identityX a).hom ▷ L.1.X j ≫ (λ_ (L.1.X j)).hom := by
  have := precomposing_additive a a b
  have : ∀ x : a ⟶ a, ((precomposing a a b).obj x).Additive := precomposing_obj_additive a a b
  have : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  have : HasMapBifunctor ((single (a ⟶ a) (ComplexShape.up ℤ) 0).obj (𝟙 a)) L.1
      (precomposing a a b) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a a b) (identityComplex a).2 L.2
  have h : ((identityX a).inv ▷ L.1.X j ≫
      hcompComplexι (identityComplex a) L 0 j j (zero_add j)) ≫
        (mapBifunctorSingleIso (precomposing a a b) (𝟙 a) L.1).inv.f j = 𝟙 (𝟙 a ≫ L.1.X j) :=
    congrArg (fun φ => φ.f j) (mapBifunctorSingleIso (precomposing a a b) (𝟙 a) L.1).hom_inv_id
  rw [← cancel_epi ((identityX a).inv ▷ L.1.X j), ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ (λ_ (L.1.X j)).hom) h).trans (Category.id_comp _)

/-- The composite with the identity complex on the right has one summand in each degree. -/
theorem isIso_ι_identityComplex (K : BoundedHomComplex a b) (i : ℤ) :
    IsIso (hcompComplexι K (identityComplex b) i 0 i (add_zero i)) :=
  isIso_hcompComplexι _ fun s t hst hs => .inr (isZero_identityComplex_X b fun ht => hs (by omega))

/-- The identity complex is a right unit for the composites of bounded complexes. -/
def rightUnitor (K : BoundedHomComplex a b) : (hcompComplex K (identityComplex b)).1 ≅ K.1 :=
  have := isIso_ι_identityComplex K
  Hom.isoOfComponents
    (fun i => (asIso (hcompComplexι K (identityComplex b) i 0 i (add_zero i))).symm ≪≫
      whiskerLeftIso (K.1.X i) (identityX b) ≪≫ ρ_ (K.1.X i)) fun i i' hi => by
    have hd : (identityComplex b).1.d 0 (0 + 1) = 0 :=
      (isZero_identityComplex_X b (by omega)).eq_of_tgt _ _
    have := precomposing_obj_additive a b b (K.1.X i)
    have h0 : K.1.X i ◁ (0 : (identityComplex b).1.X 0 ⟶ (identityComplex b).1.X (0 + 1)) = 0 :=
      ((precomposing a b b).obj (K.1.X i)).map_zero _ _
    rw [← cancel_epi (hcompComplexι K (identityComplex b) i 0 i (add_zero i)), ← Category.assoc,
      ← Category.assoc, hcompComplexι_d i 0 i i' (0 + 1) i' (add_zero i) hi rfl hi, hd, h0]
    simp [← whisker_exchange_assoc]

/-- The right unitor on the summand that is not zero. -/
@[reassoc]
theorem ι_rightUnitor (K : BoundedHomComplex a b) (i : ℤ) :
    hcompComplexι K (identityComplex b) i 0 i (add_zero i) ≫ (rightUnitor K).hom.f i =
      K.1.X i ◁ (identityX b).hom ≫ (ρ_ (K.1.X i)).hom := by
  have := isIso_ι_identityComplex K
  exact IsIso.hom_inv_id_assoc _ _

/-- The right unitor is natural. -/
theorem rightUnitor_naturality {K K' : BoundedHomComplex a b} (f : K.1 ⟶ K'.1) :
    hcompComplexMap f (𝟙 (identityComplex b).1) ≫ (rightUnitor K').hom =
      (rightUnitor K).hom ≫ f := by
  ext i : 1
  have := isIso_ι_identityComplex K
  rw [← cancel_epi (hcompComplexι K (identityComplex b) i 0 i (add_zero i)), comp_f, comp_f,
    ι_map_assoc, ι_rightUnitor, ι_rightUnitor_assoc]
  simp [← whisker_exchange_assoc]

/-- **The triangle law** for the composites of bounded complexes. -/
theorem triangle (K : BoundedHomComplex a b) (L : BoundedHomComplex b c) :
    (hcompComplexAssociator K (identityComplex b) L).hom ≫
        hcompComplexMap (K := K) (K' := K) (𝟙 K.1) (hcompComplexLeftUnitor L).hom =
      hcompComplexMap (L := L) (L' := L) (rightUnitor K).hom (𝟙 L.1) := by
  ext n : 1
  refine hom_ext₃ fun i s l p hp hn => ?_
  by_cases hs : s = 0
  · subst hs
    obtain rfl : i = p := by omega
    rw [comp_f, ι_associator_assoc K (identityComplex b) L (q := l) hp (zero_add l) hn, ι_map,
      ι_map, ← comp_whiskerRight_assoc, ι_rightUnitor]
    simp only [id_f, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
    rw [← whiskerLeft_comp_assoc, ι_leftUnitor]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← associator_naturality_middle_assoc, Bicategory.triangle_assoc]
  · refine IsZero.eq_of_src ?_ _ _
    have := postcomposing_obj_additive (a := a) (L.1.X l)
    exact ((postcomposing a b c).obj (L.1.X l)).map_isZero
      (isZero_summand (.inr (isZero_identityComplex_X b hs)))

end ComplementaryLemmas.BoundedComplexes
