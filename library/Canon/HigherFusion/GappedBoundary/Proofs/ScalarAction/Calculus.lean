/-
The products of 3-morphisms with an endomorphism of the unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.SegalPair
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.UnitFactor

/-!
# Products with an endomorphism of the unit

In a symmetric monoidal complete 3-fold Segal space a pair of a closed endomorphism `φ` of the
unit and a 3-morphism `η` has exactly one product, and the product with `η` is the product with
the identity followed by `η`. A map of symmetric monoidal 3-fold spaces carries products to
products.

* `HigherFusion.exists_isUnitMultiple`, `HigherFusion.IsUnitMultiple.unique`: existence and
  uniqueness.
* `HigherFusion.IsUnitMultiple.comp`, `HigherFusion.IsUnitMultiple.exists_comp`: composition.
* `HigherFusion.IsUnitMultiple.map`: naturality.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Natural

variable {U X U' X' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {u' : U' ⟶ X'}

/-- The map of 2-morphisms of sources, ends up to paths, induced by a map. -/
def closedTwoZeroMap (a : U ⟶ U') : closedTwoZero U ⟶ closedTwoZero U' :=
  relHomMap (relHomMap a a (by simp)) (relHomMap a a (by simp)) (by simp)

/-- The closed 2-morphisms from the source are natural. -/
theorem closedTwoUnit_comp_closedTwoMap (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    closedTwoUnit u ≫ closedTwoMap a b h = closedTwoZeroMap a ≫ closedTwoUnit u' :=
  relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp)
    ((relHomMap_comp_eq (𝟙 U) u rfl a b h a a (by simp) (𝟙 U') u' rfl (by simp) h))

/-- The arrows of a source, ends up to paths, are natural. -/
theorem homSpaceMapOfEq_comp_toRelId {n : ℕ} {V V' : NUpleSimplicialSpace.{0} (n + 1)} (a : V ⟶ V')
    {e e' : V.Obj} {v v' : V'.Obj} (he : objMap a e = v) (he' : objMap a e' = v') :
    homSpaceMapOfEq a he he' ≫ homSpaceToRelHom (𝟙 V') v v' =
      homSpaceToRelHom (𝟙 V) e e' ≫ relHomMap a a (by simp) := by
  subst he he'
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · simp
  · ext : 1 <;> simp [objPoint_comp_curryMap]
  · simp

/-- The comparison with closed 2-morphisms is natural. -/
theorem twoHomMap_comp_toClosedTwo (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    {e e' : U.Obj} (g g' : (U.homSpace e e').Obj) :
    twoHomMap b (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)
        (objMap_homSpaceMap_square h g) (objMap_homSpaceMap_square h g') ≫
      toClosedTwo u' (objMap (homSpaceMap a e e') g) (objMap (homSpaceMap a e e') g') =
      toClosedTwo u g g' ≫ closedTwoMap a b h := by
  have hh : homSpaceMap u e e' ≫ homSpaceMapOfEq b (congrArg (fun t => objMap t e) h)
        (congrArg (fun t => objMap t e') h) =
      homSpaceMap a e e' ≫ homSpaceMap u' (objMap a e) (objMap a e') := by
    simp only [← homSpaceMapOfEq_rfl]
    exact (homSpaceMapOfEq_comp u b (x := e) (y := e') rfl rfl _ _
        (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)).symm.trans
      ((homSpaceMapOfEq_congr h _ _ rfl rfl).trans
        (homSpaceMapOfEq_comp a u' rfl rfl rfl rfl rfl rfl))
  have ha : homSpaceMap a e e' ≫ toRelId U' (objMap a e) (objMap a e') =
      toRelId U e e' ≫ relHomMap a a (by simp) :=
    (congrArg (· ≫ _) (homSpaceMapOfEq_rfl a e e').symm).trans
      (homSpaceMapOfEq_comp_toRelId a rfl rfl)
  have s₁ := homSpaceToRelHom_comp_relHomMap (homSpaceMap a e e') _ hh g g'
  unfold toClosedTwo twoHomMap closedTwoMap
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ relHomMap _ _ _) s₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (homSpaceToRelHom _ g g' ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)))
  exact relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ ha
    (homSpaceToRelHom_comp_relHomMap a b h e e').symm

/-- The 2-morphisms of a source, ends up to paths, are natural. -/
theorem twoHomMap_comp_toRelId (a : U ⟶ U') {e e' : U.Obj} {v v' : U'.Obj} (he : objMap a e = v)
    (he' : objMap a e' = v') {g g' : (U.homSpace e e').Obj} {k k' : (U'.homSpace v v').Obj}
    (hg : objMap (homSpaceMapOfEq a he he') g = k)
    (hg' : objMap (homSpaceMapOfEq a he he') g' = k') :
    twoHomMap a he he' hg hg' ≫
        toRelId _ k k' ≫ relHomMap (toRelId U' v v') (toRelId U' v v') (by simp) =
      (toRelId _ g g' ≫ relHomMap (toRelId U e e') (toRelId U e e') (by simp)) ≫
        closedTwoZeroMap a := by
  have ha := homSpaceMapOfEq_comp_toRelId a he he'
  have hb := homSpaceMapOfEq_comp_toRelId (homSpaceMapOfEq a he he') hg hg'
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ relHomMap _ _ _) hb).trans
    ((Category.assoc _ _ _).trans ((congrArg (toRelId _ g g' ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)))
  exact relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ ha ha

/-- The images in the sources are natural. -/
theorem twoHomImage_comp_zeroFactor {Y Y' : NUpleSimplicialSpace.{0} 3} (r : Y ⟶ U) (r' : Y' ⟶ U')
    (c : Y ⟶ Y') (a : U ⟶ U') (h : r ≫ a = c ≫ r') {p q : Y.Obj}
    (k k' : (Y.homSpace p q).Obj) :
    twoHomImage c k k' ≫ zeroFactor r' (objMap (homSpaceMap c p q) k)
        (objMap (homSpaceMap c p q) k') =
      zeroFactor r k k' ≫ closedTwoZeroMap a := by
  unfold zeroFactor twoHomImage
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (twoHomMap_square h (f := k) (f' := k')).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (twoHomMap r rfl rfl rfl rfl ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm)))
  exact twoHomMap_comp_toRelId a _ _ _ _

/-- Equal maps give the images of an arrow as heterogeneously equal arrows. -/
theorem heq_objMap_homSpaceMap {n : ℕ} {V V' : NUpleSimplicialSpace.{0} (n + 1)} {v v' : V ⟶ V'}
    (h : v = v') {p q : V.Obj} (k : (V.homSpace p q).Obj) :
    objMap (homSpaceMap v p q) k ≍ objMap (homSpaceMap v' p q) k := by
  subst h
  rfl

/-- The maps to closed 2-morphisms depend on the map and the names of the ends alone. -/
theorem twoHomMap_comp_toClosedTwo_congr {Y : NUpleSimplicialSpace.{0} 3} {q q' : Y ⟶ X}
    (hq : q = q') {p₁ p₂ : Y.Obj} {k k' : (Y.homSpace p₁ p₂).Obj} {e e' d d' : U.Obj} (he : e = d)
    (he' : e' = d') {g g' : (U.homSpace e e').Obj} {l l' : (U.homSpace d d').Obj} (hg : g ≍ l)
    (hg' : g' ≍ l') (h₁ : objMap q p₁ = objMap u e) (h₂ : objMap q p₂ = objMap u e')
    (h₃ : objMap (homSpaceMapOfEq q h₁ h₂) k = objMap (homSpaceMap u e e') g)
    (h₄ : objMap (homSpaceMapOfEq q h₁ h₂) k' = objMap (homSpaceMap u e e') g')
    (h₁' : objMap q' p₁ = objMap u d) (h₂' : objMap q' p₂ = objMap u d')
    (h₃' : objMap (homSpaceMapOfEq q' h₁' h₂') k = objMap (homSpaceMap u d d') l)
    (h₄' : objMap (homSpaceMapOfEq q' h₁' h₂') k' = objMap (homSpaceMap u d d') l') :
    twoHomMap q h₁ h₂ h₃ h₄ ≫ toClosedTwo u g g' =
      twoHomMap q' h₁' h₂' h₃' h₄' ≫ toClosedTwo u l l' := by
  subst he he' hq
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  rfl

/-- Two maps of 2-morphisms before a third map compose. -/
theorem twoHomMap_comp_assoc {A B X : NUpleSimplicialSpace.{0} 3} (g : A ⟶ B) (g' : B ⟶ X)
    {a b : A.Obj} {a' b' : B.Obj} {a'' b'' : X.Obj} (ha : objMap g a = a') (hb : objMap g b = b')
    (ha' : objMap g' a' = a'') (hb' : objMap g' b' = b'') {f f' : (A.homSpace a b).Obj}
    {h h' : (B.homSpace a' b').Obj} {k k' : (X.homSpace a'' b'').Obj}
    (hf : objMap (homSpaceMapOfEq g ha hb) f = h) (hf' : objMap (homSpaceMapOfEq g ha hb) f' = h')
    (hk : objMap (homSpaceMapOfEq g' ha' hb') h = k)
    (hk' : objMap (homSpaceMapOfEq g' ha' hb') h' = k') {W : NUpleSimplicialSpace.{0} 1}
    (T : (X.homSpace a'' b'').homSpace k k' ⟶ W) :
    twoHomMap g ha hb hf hf' ≫ twoHomMap g' ha' hb' hk hk' ≫ T =
      twoHomMap (g ≫ g') (show objMap (g ≫ g') a = a'' by subst ha ha'; rfl)
        (show objMap (g ≫ g') b = b'' by subst hb hb'; rfl)
        (by rw [homSpaceMapOfEq_comp g g' ha hb ha' hb']; subst hf hk; rfl)
        (by rw [homSpaceMapOfEq_comp g g' ha hb ha' hb']; subst hf' hk'; rfl) ≫ T :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ T) (twoHomMap_comp g g' ha hb ha' hb' hf hf' hk hk'))

/-- Retractions of 2-morphisms between images are natural. -/
theorem twoHomMap_comp_twoHomRetract {A B A' B' : NUpleSimplicialSpace.{0} 3} {p : A ⟶ B}
    {g : B ⟶ A} {p' : A' ⟶ B'} {g' : B' ⟶ A'} (h : p ≫ g = 𝟙 A) (h' : p' ≫ g' = 𝟙 A')
    (cA : A ⟶ A') (cB : B ⟶ B') (sp : p ≫ cB = cA ≫ p') (sg : g ≫ cA = cB ≫ g') {a b : A.Obj}
    (f f' : (A.homSpace a b).Obj) :
    twoHomMap cB (congrArg (fun t => objMap t a) sp) (congrArg (fun t => objMap t b) sp)
        (objMap_homSpaceMap_square sp f) (objMap_homSpaceMap_square sp f') ≫
      twoHomRetract (f := objMap (homSpaceMap cA a b) f) (f' := objMap (homSpaceMap cA a b) f') h' =
      twoHomRetract (f := f) (f' := f') h ≫ twoHomImage cA f f' := by
  unfold twoHomRetract twoHomImage
  refine (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).symm)
  exact twoHomMap_congr sg.symm _ _ _ _

/-- The factors at the unit are natural. -/
theorem twoHomMap_comp_sideFactor {A B A' B' : NUpleSimplicialSpace.{0} 3} {p : A ⟶ B}
    {q : B ⟶ X} {r : A ⟶ U} {p' : A' ⟶ B'} {q' : B' ⟶ X'} {r' : A' ⟶ U'}
    (h : p ≫ q = r ≫ u) (h' : p' ≫ q' = r' ≫ u') {a b : A.Obj} (f f' : (A.homSpace a b).Obj)
    (cA : A ⟶ A') (cB : B ⟶ B') (cU : U ⟶ U') (cX : X ⟶ X') (sp : p ≫ cB = cA ≫ p')
    (sq : q ≫ cX = cB ≫ q') (sr : r ≫ cU = cA ≫ r') (su : u ≫ cX = cU ≫ u') :
    twoHomMap cB (congrArg (fun t => objMap t a) sp) (congrArg (fun t => objMap t b) sp)
        (objMap_homSpaceMap_square sp f) (objMap_homSpaceMap_square sp f') ≫
      sideFactor (f := objMap (homSpaceMap cA a b) f) (f' := objMap (homSpaceMap cA a b) f') h' =
      sideFactor (f := f) (f' := f') h ≫ closedTwoMap cU cX su := by
  have he : ∀ {V₁ V₂ V₃ : NUpleSimplicialSpace.{0} 3} (v : V₁ ⟶ V₂) (w : V₂ ⟶ V₃)
      {c d : V₁.Obj} (k : (V₁.homSpace c d).Obj),
      objMap (homSpaceMap (v ≫ w) c d) k =
        objMap (homSpaceMap w (objMap v c) (objMap v d)) (objMap (homSpaceMap v c d) k) :=
    fun {_ _ _} v w {c d} k => congrArg (fun t => objMap t k) (homSpaceMap_comp v w c d)
  have e₁ := twoHomMap_comp_toClosedTwo cU cX su (objMap (homSpaceMap r a b) f)
    (objMap (homSpaceMap r a b) f')
  unfold sideFactor
  refine ((twoHomMap_comp_assoc _ _ _ _ _ _ _ _ _ _ _).trans ?_).trans
    ((congrArg (twoHomMap q _ _ _ _ ≫ ·) e₁).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (twoHomMap_comp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  refine twoHomMap_comp_toClosedTwo_congr sq.symm (congrArg (fun t => objMap t a) sr.symm)
    (congrArg (fun t => objMap t b) sr.symm) ?_ ?_ _ _ _ _ _ _ _ _
  · exact (heq_of_eq (he _ _ f).symm).trans ((heq_objMap_homSpaceMap sr.symm f).trans
      (heq_of_eq (he _ _ f)))
  · exact (heq_of_eq (he _ _ f').symm).trans ((heq_objMap_homSpaceMap sr.symm f').trans
      (heq_of_eq (he _ _ f')))

end Natural

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- A jointly fully faithful pair stays so when one leg is followed by a fully faithful functor. -/
theorem full_and_faithful_prod'_comp {K A B A' : Type*} [Category K] [Category A] [Category B]
    [Category A'] (F : K ⥤ A) (G : K ⥤ B) (T : A ⥤ A') {F' : K ⥤ A'}
    (hFG : (F.prod' G).Full ∧ (F.prod' G).Faithful) (hT : T.Full ∧ T.Faithful) (e : F' = F ⋙ T) :
    (F'.prod' G).Full ∧ (F'.prod' G).Faithful := by
  subst e
  obtain ⟨_, _⟩ := hFG
  obtain ⟨_, _⟩ := hT
  refine ⟨⟨fun {p q} m => ?_⟩, ⟨fun {p q} m m' hm => ?_⟩⟩
  · obtain ⟨c, hc⟩ := T.map_surjective m.1
    obtain ⟨t, ht⟩ := (F.prod' G).map_surjective (X := p) (Y := q) ((c, m.2))
    exact ⟨t, Prod.ext ((congrArg T.map (congrArg Prod.fst ht)).trans hc) (congrArg Prod.snd ht :)⟩
  · exact (F.prod' G).map_injective
      (Prod.ext (T.map_injective (congrArg Prod.fst hm :)) (congrArg Prod.snd hm :))

/-- The second Segal morphism takes the included cells back. -/
theorem hoCat_retract_comp {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
    (hg : inclSecond ≫ g = 𝟙 _) :
    hoCat.map (twoHomImage (C.map inclSecond) f f') ⋙
        hoCat.map (twoHomRetract (map_inclSecond_comp C hg)) = 𝟭 _ := by
  rw [← hoCat.map_comp, twoHomImage_comp_twoHomRetract, hoCat.map_id]

/-- The first factor of the included cells comes from the unit. -/
theorem hoCat_side_comp :
    hoCat.map (twoHomImage (C.map inclSecond) f f') ⋙
        hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C)) =
      hoCat.map (zeroFactor (C.map toZeroHom) f f') ⋙
        hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ)))) := by
  rw [← hoCat.map_comp, twoHomImage_comp_sideFactor, hoCat.map_comp]

variable (hC : IsSymmetricMonoidalComplete C)

include hC

/-- A 3-morphism over the second element is determined by and realises any pair of factors. -/
theorem full_and_faithful_factors :
    ((hoCat.map (sideFactor (f := f) (f' := f') (map_inclSecond_comp_segalMorphism_zero C))).prod'
        (hoCat.map (twoHomRetract (f := f) (f' := f')
          (map_inclSecond_comp C inclSecond_comp_segalMorphism_one)))).Full ∧
      ((hoCat.map (sideFactor (f := f) (f' := f')
          (map_inclSecond_comp_segalMorphism_zero C))).prod'
        (hoCat.map (twoHomRetract (f := f) (f' := f')
          (map_inclSecond_comp C inclSecond_comp_segalMorphism_one)))).Faithful := by
  let h := map_inclSecond_comp_segalMorphism_zero C
  let h' := map_inclSecond_comp C inclSecond_comp_segalMorphism_one
  have := (isPairSpan_twoHomMap (isPairSpan_segal hC)
    (congrArg (fun t => objMap t x) h) (congrArg (fun t => objMap t y) h)
    (objMap_retract h' x) (objMap_retract h' y) (objMap_homSpaceMap_square h f)
    (objMap_homSpaceMap_square h f') (objMap_homSpaceMap_retract h' f)
    (objMap_homSpaceMap_retract h' f')).isEquivalence
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ)))
    (hC.2 (0 : ℕ)).1 hC.1.isWeakEquivalence_toUnit_obj_zero (hC.2 (1 : ℕ)).1
    (objMap (homSpaceMap (C.map toZeroHom) x y) f) (objMap (homSpaceMap (C.map toZeroHom) x y) f')
  exact full_and_faithful_prod'_comp (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 0))
      (congrArg (fun t => objMap t x) h) (congrArg (fun t => objMap t y) h)
      (objMap_homSpaceMap_square h f) (objMap_homSpaceMap_square h f')))
    (hoCat.map (twoHomRetract (f := f) (f' := f') h')) _ ⟨this.full, this.faithful⟩ ⟨hfull, hfaith⟩
    (hoCat.map_comp _ _)

variable {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
  {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- Every 3-morphism has a product with every endomorphism of a closed 2-morphism of the unit. -/
theorem exists_isUnitMultiple (φ : a ⟶ a) (η : g ⟶ h)
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g) ≅ a) :
    ∃ θ : g ⟶ h, IsUnitMultiple φ η θ := by
  have := (full_and_faithful_factors hC (f := f) (f' := f')).1
  obtain ⟨t, ht, ρ, i', hs⟩ := exists_unitFactor
    (hoCat_retract_comp inclSecond_comp_segalMorphism_one) hoCat_side_comp η φ i
  exact ⟨eqToHom (twoHomRetract_obj _ g).symm ≫
      (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_foldMorphism))).map t ≫
        eqToHom (twoHomRetract_obj _ h), t, ht, by simp, ρ, i', hs⟩

/-- A product is unique. -/
theorem IsUnitMultiple.unique {η θ θ' : g ⟶ h} (H : IsUnitMultiple φ η θ)
    (H' : IsUnitMultiple φ η θ') : θ = θ' := by
  obtain ⟨t, ht, ht₂, ρ, i, hs⟩ := H
  obtain ⟨t', ht', ht₂', ρ', i', hs'⟩ := H'
  have := (full_and_faithful_factors hC (f := f) (f' := f')).2
  obtain rfl := unitFactor_unique (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
    hoCat_side_comp
    (subsingleton_hom_closedTwoZero (hC.2 _).1 hC.1.isWeakEquivalence_toUnit_obj_zero)
    (fun ψ χ => closedTwo_comm hC i ψ χ) ht ht' hs hs'
  rw [ht₂] at ht₂'
  simpa [cancel_epi, cancel_mono] using ht₂'

/-- Products are stable under composition on both sides. -/
theorem IsUnitMultiple.comp {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ)
    {g' h' : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (ξ : g' ⟶ g) (χ : h ⟶ h') :
    IsUnitMultiple φ (ξ ≫ η ≫ χ) (ξ ≫ θ ≫ χ) := by
  obtain ⟨t, ht, ht₂, ρ, i, hs⟩ := H
  have c0 := hC.1.isWeakEquivalence_toUnit_obj_zero
  have s0 := (hC.2 (0 : ℕ)).1
  obtain ⟨k₁, k₀⟩ := exists_unitFactor_comp (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
    hoCat_side_comp (subsingleton_hom_closedTwoZero s0 c0) (nonempty_iso_closedTwoZero s0 c0)
    ξ χ ht hs
  refine ⟨_, k₁, ?_, k₀⟩
  have e := fun {p q : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (m : p ⟶ q) =>
    Functor.congr_hom (hoCat_retract_comp (f := f) (f' := f') inclSecond_comp_foldMorphism) m
  simp only [Functor.comp_map, Functor.id_map] at e
  simp [e, ht₂]

/-- A product with a 3-morphism is the product with the identity followed by it. -/
theorem IsUnitMultiple.exists_comp {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) :
    ∃ ζ : g ⟶ g, IsUnitMultiple φ (𝟙 g) ζ ∧ θ = ζ ≫ η := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨ζ, hζ⟩ := exists_isUnitMultiple hC φ (𝟙 g) i
  refine ⟨ζ, hζ, H.unique hC ?_⟩
  simpa using hζ.comp hC (𝟙 g) η

omit hC in
/-- A map of symmetric monoidal 3-fold spaces carries products to products. -/
theorem IsUnitMultiple.map {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (Z : C ⟶ D)
    {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ))
        (Z.naturality _))).map φ)
      ((hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f')).map η)
      ((hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f')).map θ) := by
  obtain ⟨t, ht, ht₂, ρ, i, hs⟩ := H
  have hn := Z.naturality inclSecond
  let F := objMap (homSpaceMap (Z.app (1 : ℕ)) x y) f
  let F' := objMap (homSpaceMap (Z.app (1 : ℕ)) x y) f'
  let B : ((C.obj (2 : ℕ)).homSpace (objMap (C.map inclSecond) x)
        (objMap (C.map inclSecond) y)).homSpace (objMap (homSpaceMap (C.map inclSecond) x y) f)
        (objMap (homSpaceMap (C.map inclSecond) x y) f') ⟶
      ((D.obj (2 : ℕ)).homSpace (objMap (D.map inclSecond) (objMap (Z.app (1 : ℕ)) x))
        (objMap (D.map inclSecond) (objMap (Z.app (1 : ℕ)) y))).homSpace
          (objMap (homSpaceMap (D.map inclSecond) _ _) F)
          (objMap (homSpaceMap (D.map inclSecond) _ _) F') :=
    twoHomMap (Z.app (2 : ℕ)) (congrArg (fun t => objMap t x) hn)
      (congrArg (fun t => objMap t y) hn) (objMap_homSpaceMap_square hn f)
      (objMap_homSpaceMap_square hn f')
  have sI : hoCat.map (twoHomImage (C.map inclSecond) f f') ⋙ hoCat.map B =
      hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f') ⋙
        hoCat.map (twoHomImage (D.map inclSecond) F F') := by
    refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
    exact congrArg hoCat.map (twoHomMap_square hn)
  have sR : ∀ {k : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hk : inclSecond ≫ k = 𝟙 _),
      hoCat.map B ⋙ hoCat.map (twoHomRetract (f := F) (f' := F') (map_inclSecond_comp D hk)) =
        hoCat.map (twoHomRetract (f := f) (f' := f') (map_inclSecond_comp C hk)) ⋙
          hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f') := fun {k} hk => by
    refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
    exact congrArg hoCat.map (twoHomMap_comp_twoHomRetract (map_inclSecond_comp C hk)
      (map_inclSecond_comp D hk) (Z.app (1 : ℕ)) (Z.app (2 : ℕ)) hn (Z.naturality k) f f')
  have sS : hoCat.map B ⋙
      hoCat.map (sideFactor (f := F) (f' := F') (map_inclSecond_comp_segalMorphism_zero D)) =
      hoCat.map (sideFactor (f := f) (f' := f') (map_inclSecond_comp_segalMorphism_zero C)) ⋙
        hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _)) := by
    refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
    exact congrArg hoCat.map (twoHomMap_comp_sideFactor (map_inclSecond_comp_segalMorphism_zero C)
      (map_inclSecond_comp_segalMorphism_zero D) f f' (Z.app (1 : ℕ)) (Z.app (2 : ℕ))
      (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) hn (Z.naturality _) (Z.naturality _) (Z.naturality _))
  exact exists_unitFactor_map (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
    hoCat_side_comp (hoCat_retract_comp inclSecond_comp_segalMorphism_one) hoCat_side_comp
    (hoCat_retract_comp inclSecond_comp_foldMorphism)
    (hoCat_retract_comp inclSecond_comp_foldMorphism)
    (M := hoCat.map (closedTwoZeroMap (Z.app (0 : ℕ)))) sI
    (sR inclSecond_comp_segalMorphism_one) (sR inclSecond_comp_foldMorphism) sS
    ((hoCat.map_comp _ _).symm.trans
      ((congrArg hoCat.map (closedTwoUnit_comp_closedTwoMap _ _ (Z.naturality _))).trans
        (hoCat.map_comp _ _)))
    ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map (twoHomImage_comp_zeroFactor
      (C.map toZeroHom) (D.map toZeroHom) (Z.app (1 : ℕ)) (Z.app (0 : ℕ)) (Z.naturality toZeroHom)
      f f').symm).trans (hoCat.map_comp _ _)))
    ht ht₂ hs

end HigherFusion
