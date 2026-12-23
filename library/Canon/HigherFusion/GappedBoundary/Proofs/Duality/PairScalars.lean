/-
Products with endomorphisms of the unit on pairs of cells and on their folds.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.Lemmas.HigherFusion.GappedBoundary.PairTheory

/-!
# Products on pairs

For a symmetric monoidal complete 3-fold Segal space `D` the values at `⟨j⟩ ∧ ⟨2⟩` form another
one, with maps to `D` along every morphism from `⟨2⟩` to `⟨1⟩`. So if two 3-morphisms over `⟨2⟩`
have one first part, and the second part of one is the product of an endomorphism `φ` of the unit
with that of the other, their folds are in the same relation: the product with an object carries
products with `φ` to products with `φ`.

* `HigherFusion.IsUnitMultiple.eq_of_id`: a product with the identity is the morphism.
* `HigherFusion.PairScalars.isUnitMultiple_fold`: the statement on folds.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

/-- A product with the identity of a closed 2-morphism of the unit is the morphism itself. -/
theorem IsUnitMultiple.eq_of_id {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) {x y : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {η θ : g ⟶ h}
    (H : IsUnitMultiple (𝟙 a) η θ) : θ = η := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  refine H.unique hC ?_
  have h₁ : ∀ {k : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hk : inclSecond ≫ k = 𝟙 _),
      (hoCat.map (twoHomRetract (f := f) (f' := f') (map_inclSecond_comp C hk))).map
          ((hoCat.map (twoHomImage (C.map inclSecond) f f')).map η) =
        eqToHom (twoHomRetract_obj _ g) ≫ η ≫ eqToHom (twoHomRetract_obj _ h).symm := fun hk => by
    have e := Functor.congr_hom (hoCat_retract_comp (f := f) (f' := f') hk) η
    simpa using e
  refine ⟨_, h₁ inclSecond_comp_segalMorphism_one, h₁ inclSecond_comp_foldMorphism,
    (hoCat.map (zeroFactor (C.map toZeroHom) f f')).map η, i, ?_⟩
  have e := Functor.congr_hom (hoCat_side_comp (f := f) (f' := f')) η
  simpa using e

namespace PairScalars

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
  {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}

/-- An endomorphism of the unit as one of the pairs, with trivial first part. -/
def pairUnit (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))) ⟶
      closedTwo ((pairTheory D).map (SegalGamma.unitHom (1 : ℕ))) :=
  closedTwoMap (𝟙 _) (D.map inclSecond)
    ((D.map_comp _ _).symm.trans
      ((congrArg D.map (SegalGamma.hom_zero_ext _ _)).trans (Category.id_comp _).symm))

/-- The images of the endomorphisms of the unit among pairs along a map to `D`. -/
theorem pairUnit_comp_closedTwoMap {q : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}
    (hg : (pairLeg D g).app (1 : ℕ) = D.map g) (hq : inclSecond ≫ g = q) :
    pairUnit D ≫ closedTwoMap ((pairLeg D g).app (0 : ℕ)) ((pairLeg D g).app (1 : ℕ))
        ((pairLeg D g).naturality (SegalGamma.unitHom (1 : ℕ))) =
      closedGamma D q := by
  subst hq
  have key : ∀ {U U' U'' X X' X'' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {u' : U' ⟶ X'}
      {u'' : U'' ⟶ X''} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (a' : U' ⟶ U'')
      (b' : X' ⟶ X'') (h' : u' ≫ b' = a' ≫ u'') (c : U ⟶ U'') (d : X ⟶ X'')
      (hd : u ≫ d = c ≫ u''), a ≫ a' = c → b ≫ b' = d →
      closedTwoMap a b h ≫ closedTwoMap a' b' h' = closedTwoMap c d hd := by
    intro U U' U'' X X' X'' u u' u'' a b h a' b' h' c d hd ea eb
    subst ea eb
    unfold closedTwoMap
    refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ ?_ ?_) <;>
      exact (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ rfl rfl)
  exact key _ _ _ _ _ _ _ _ _ (by rw [pairLeg_app_zero]; exact Category.id_comp _)
    (by rw [hg]; exact (D.map_comp _ _).symm)

/-- **Products along a map of pairs.** -/
theorem isUnitMultiple_pairLeg {x y : ((pairTheory D).obj (1 : ℕ)).Obj}
    {f f' : (((pairTheory D).obj (1 : ℕ)).homSpace x y).Obj}
    {p q : hoCat ((((pairTheory D).obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : p ⟶ q}
    (H : IsUnitMultiple ((hoCat.map (pairUnit D)).map φ) η θ)
    {k : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)} (hg : (pairLeg D g).app (1 : ℕ) = D.map g)
    (hk : inclSecond ≫ g = k) :
    IsUnitMultiple ((hoCat.map (closedGamma D k)).map φ)
      ((hoCat.map (twoHomImage (D.map g) f f')).map η)
      ((hoCat.map (twoHomImage (D.map g) f f')).map θ) := by
  have H' := H.map (pairLeg D g)
  have e := Functor.congr_hom ((hoCat.map_comp _ _).symm.trans
    (congrArg hoCat.map (pairUnit_comp_closedTwoMap hg hk))) φ
  simp only [Functor.comp_map] at e
  rw [e] at H'
  have H'' := H'.conj (eqToIso (Functor.congr_obj ((hoCat.map_comp _ _).symm.trans
    (congrArg hoCat.map (pairUnit_comp_closedTwoMap hg hk))) a).symm)
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans, Category.comp_id] at H''
  revert H''
  generalize (hoCat.map (closedGamma D k)).map φ = ψ
  have key : ∀ (m : D.obj (1 * 2 : ℕ) ⟶ D.obj (1 : ℕ)) (_ : m = D.map g),
      IsUnitMultiple ψ ((hoCat.map (twoHomImage m f f')).map η)
          ((hoCat.map (twoHomImage m f f')).map θ) →
        IsUnitMultiple ψ ((hoCat.map (twoHomImage (D.map g) f f')).map η)
          ((hoCat.map (twoHomImage (D.map g) f f')).map θ) := by
    intro m hm
    subst hm
    exact id
  exact key _ hg

include hD

/-- An endomorphism of the unit through the value at `⟨0⟩` is trivial. -/
theorem map_closedGamma_of_zero {k : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}
    (hk : k = toZeroHom ≫ SegalGamma.unitHom (1 : ℕ)) :
    (hoCat.map (closedGamma D k)).map φ = 𝟙 _ := by
  have e := Functor.congr_hom ((congrArg hoCat.map ((congrArg (closedGamma D) hk).trans
    (closedGamma_comp _ _).symm)).trans (hoCat.map_comp _ _)) φ
  rw [Functor.comp_map, (subsingleton_hom_closedTwo (D.map (SegalGamma.unitHom (0 : ℕ)))
    (hD.2 _).1 hD.1.isWeakEquivalence_toUnit_obj_zero (hD.2 _).1
    hD.1.isWeakEquivalence_toUnit_obj_zero
    _ _).elim ((hoCat.map (closedGamma D toZeroHom)).map φ) (𝟙 _)] at e
  simpa using e

/-- **The fold carries products in the second part to products.** Of two 3-morphisms over `⟨2⟩`
with one first part, if the second part of one is the product of `φ` with that of the other, so
is the fold. -/
theorem isUnitMultiple_fold {x y : (D.obj (2 : ℕ)).Obj} {f f' : ((D.obj (2 : ℕ)).homSpace x y).Obj}
    {p q : hoCat (((D.obj (2 : ℕ)).homSpace x y).homSpace f f')} {η θ : p ⟶ q}
    (h₀ : (hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 0)) f f')).map θ =
      (hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 0)) f f')).map η)
    (h₁ : IsUnitMultiple φ
      ((hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 1)) f f')).map η)
      ((hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 1)) f f')).map θ)) :
    IsUnitMultiple φ
      ((hoCat.map (twoHomImage (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) f f')).map η)
      ((hoCat.map (twoHomImage (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) f f')).map θ) := by
  have hC := isSymmetricMonoidalComplete_pairTheory D hD
  obtain ⟨-, -, -, -, i, -⟩ := id h₁
  have s0 := (hC.2 (0 : ℕ)).1
  have c0 := hC.1.isWeakEquivalence_toUnit_obj_zero
  let z := (hoCat.map (zeroFactor ((pairTheory D).map toZeroHom) f f')).obj p
  have hU : closedTwoUnit (D.map (SegalGamma.unitHom (1 : ℕ))) ≫ pairUnit D =
      closedTwoUnit ((pairTheory D).map (SegalGamma.unitHom (1 : ℕ))) := by
    unfold pairUnit closedTwoMap closedTwoUnit
    refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ ?_ ?_)
    · rw [Category.id_comp]
      exact (relHomMap_congr _ rfl rfl).trans (relHomMap_id _)
    · refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ (Category.id_comp _) ?_)
      exact (D.map_comp _ _).symm.trans (congrArg D.map (SegalGamma.hom_zero_ext _ _))
  obtain ⟨w⟩ := nonempty_iso_closedTwoZero s0 c0 z ((hoCat.map (zeroFactor (D.map toZeroHom)
    (objMap (homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) x y) f)
    (objMap (homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) x y) f'))).obj
      ((hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 1)) f f')).obj p))
  obtain ⟨θ', hθ'⟩ := exists_isUnitMultiple hC ((hoCat.map (pairUnit D)).map φ) η
    ((hoCat.map (closedTwoUnit _)).mapIso w ≪≫
      eqToIso (Functor.congr_obj ((congrArg hoCat.map hU.symm).trans (hoCat.map_comp _ _)) _) ≪≫
        (hoCat.map (pairUnit D)).mapIso i)
  have m₀ := isUnitMultiple_pairLeg hθ' (g := SegalGamma.segalMorphism 2 0)
    (pairLeg_app_one D _ (by decide)) (k := toZeroHom ≫ SegalGamma.unitHom (1 : ℕ))
    inclSecond_comp_segalMorphism_zero
  have m₁ := isUnitMultiple_pairLeg hθ' (g := SegalGamma.segalMorphism 2 1)
    (pairLeg_app_one D _ (by decide)) inclSecond_comp_segalMorphism_one
  have m₂ := isUnitMultiple_pairLeg hθ' (g := SegalGamma.ofFun (m' := 1) ![1, 1])
    (pairLeg_app_one D _ (by decide)) (k := 𝟙 _) (SegalGamma.hom_ext (by decide))
  rw [map_closedGamma_of_zero hD rfl] at m₀
  have eid : hoCat.map (closedGamma D (@CategoryStruct.id SegalGamma _ (1 : ℕ))) = 𝟭 _ := by
    rw [closedGamma_eq_id rfl, hoCat.map_id]
  have e₁ := Functor.congr_hom eid φ
  rw [Functor.id_map] at e₁
  rw [e₁] at m₁ m₂
  have n₁ := m₁.conj (eqToIso (Functor.congr_obj eid a).symm)
  have n₂ := m₂.conj (eqToIso (Functor.congr_obj eid a).symm)
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans, Category.comp_id] at n₁ n₂
  let F₀ := hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 0)) f f')
  let F₁ := hoCat.map (twoHomImage (D.map (SegalGamma.segalMorphism 2 1)) f f')
  have hs : (F₀.prod' F₁).IsEquivalence :=
    (isPairSpan_twoHomMap (isPairSpan_segal hD) (a := x) (b := y) rfl rfl rfl rfl (f := f)
      (f' := f') rfl rfl rfl rfl).isEquivalence
  obtain rfl : θ' = θ := (F₀.prod' F₁).map_injective (Prod.ext
    ((m₀.eq_of_id hD).trans h₀.symm) (n₁.unique hD h₁))
  exact n₂

end PairScalars

end HigherFusion

end
