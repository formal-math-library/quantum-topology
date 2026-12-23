/-
The pentagon and triangle of the balancing of a crossed pair.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.MonoidalPair
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CentralTensorLinear

/-!
# The balancing of a crossed pair is a balancing

For a monoidal isomorphism `σ : U (R w, 𝟙) ≅ U (𝟙, L w)` the balancing
`U (c ⊗ R w, d) ≅ U (c, L w ⊗ d)` satisfies the pentagon and the triangle, so for central
algebras `I : A ⟶ X` and `J : X ⟶ B` it makes a cocontinuous bilinear monoidal functor
`I × J → E` balanced over `X` (`pairBalancedFunctor`).
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section Calculus

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {E : Type u} [Category.{v} E]
  [MonoidalCategory E] (F : P ⥤ E) [F.Monoidal]

/-- Inserting the image of a morphism. -/
theorem imageInsert_map (p r : P) {q q' : P} (g : q ⟶ q') :
    imageInsert F p (F.map g) r = F.map (p ◁ g ▷ r) := by
  rw [imageInsert, imageRight_map, imageLeft_map]

/-- The rearrangement that moves a left factor out of an inserted object. -/
def insertLeftIso (p r x : P) {P₀ : P} (G : p ⊗ x ≅ P₀) (q : P) :
    p ⊗ ((x ⊗ q) ⊗ r) ≅ P₀ ⊗ (q ⊗ r) :=
  whiskerLeftIso p (α_ x q r) ≪≫ (α_ p x (q ⊗ r)).symm ≪≫ whiskerRightIso G (q ⊗ r)

/-- The rearrangement that moves a right factor out of an inserted object. -/
def insertRightIso (p r y : P) {R₀ : P} (H : y ⊗ r ≅ R₀) (q : P) :
    p ⊗ ((q ⊗ y) ⊗ r) ≅ p ⊗ (q ⊗ R₀) :=
  whiskerLeftIso p (α_ q y r ≪≫ whiskerLeftIso q H)

variable {F}

/-- An inserted morphism tensored on the left is inserted with a larger left factor. -/
theorem imageInsert_imageLeft (p r x : P) {P₀ : P} (G : p ⊗ x ≅ P₀) {q q' : P}
    (f : F.obj q ⟶ F.obj q') :
    imageInsert F p (imageLeft F x f) r =
      F.map (insertLeftIso p r x G q).hom ≫ imageInsert F P₀ f r ≫
        F.map (insertLeftIso p r x G q').inv := by
  apply eq_map_conj
  have e₁ : imageInsert F p (imageLeft F x f) r ≫ F.map (p ◁ (α_ x q' r).hom) =
      F.map (p ◁ (α_ x q r).hom) ≫ imageLeft F p (imageLeft F x (imageRight F f r)) := by
    rw [← imageLeft_map, ← imageLeft_map, imageInsert, ← imageLeft_comp, imageRight_imageLeft,
      imageLeft_comp]
  have e₂ : F.map (α_ p x (q ⊗ r)).inv ≫ imageInsert F (p ⊗ x) f r =
      imageLeft F p (imageInsert F x f r) ≫ F.map (α_ p x (q' ⊗ r)).inv := by
    rw [← cancel_mono (F.map (α_ p x (q' ⊗ r)).hom), Category.assoc, Category.assoc,
      imageInsert_assoc_left, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  have e₃ : F.map (G.hom ▷ (q ⊗ r)) ≫ imageInsert F P₀ f r =
      imageInsert F (p ⊗ x) f r ≫ F.map (G.hom ▷ (q' ⊗ r)) :=
    map_whiskerRight_imageLeft F G.hom (imageRight F f r)
  simp only [insertLeftIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    F.map_comp, Category.assoc]
  rw [e₃, reassoc_of% e₂, reassoc_of% e₁]
  rfl

/-- An inserted morphism tensored on the right is inserted with a larger right factor. -/
theorem imageInsert_imageRight (p r y : P) {R₀ : P} (H : y ⊗ r ≅ R₀) {q q' : P}
    (f : F.obj q ⟶ F.obj q') :
    imageInsert F p (imageRight F f y) r =
      F.map (insertRightIso p r y H q).hom ≫ imageInsert F p f R₀ ≫
        F.map (insertRightIso p r y H q').inv := by
  apply eq_map_conj
  simp only [insertRightIso, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← imageLeft_map, ← imageLeft_map, imageInsert, imageInsert, ← imageLeft_comp,
    ← imageLeft_comp, F.map_comp, F.map_comp, ← Category.assoc (imageRight F _ r),
    imageRight_imageRight, Category.assoc, Category.assoc, map_whiskerLeft_imageRight]

end Calculus

section Pair

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal sectLCompMonoidal
  sectRCompMonoidal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] {W : Type u₄} [Category.{v₄} W] [MonoidalCategory W]
  {U : C × D ⥤ E} [U.Monoidal] {R : W ⥤ Center C} [R.Monoidal] {L : W ⥤ Center D} [L.Monoidal]
  (σ : firstLeg R U ≅ secondLeg L U) [hσ : NatTrans.IsMonoidal σ.hom]

/-- The comparison `(R w, 𝟙) ⊗ (R w', 𝟙) ≅ (R (w ⊗ w'), 𝟙)`. -/
noncomputable def pairSourceμ (w w' : W) :
    (((R.obj w).1, 𝟙_ D) : C × D) ⊗ ((R.obj w').1, 𝟙_ D) ≅ ((R.obj (w ⊗ w')).1, 𝟙_ D) where
  hom := Prod.mkHom (μ R w w').f (λ_ (𝟙_ D)).hom
  inv := Prod.mkHom (δ R w w').f (λ_ (𝟙_ D)).inv
  hom_inv_id := Prod.ext (congrArg Center.Hom.f (Functor.Monoidal.μ_δ R w w'))
      (Iso.hom_inv_id _)
  inv_hom_id := Prod.ext (congrArg Center.Hom.f (Functor.Monoidal.δ_μ R w w'))
      (Iso.inv_hom_id _)

/-- The comparison `(𝟙, L w) ⊗ (𝟙, L w') ≅ (𝟙, L (w ⊗ w'))`. -/
noncomputable def pairTargetμ (w w' : W) :
    ((𝟙_ C, (L.obj w).1) : C × D) ⊗ (𝟙_ C, (L.obj w').1) ≅ (𝟙_ C, (L.obj (w ⊗ w')).1) where
  hom := Prod.mkHom (λ_ (𝟙_ C)).hom (μ L w w').f
  inv := Prod.mkHom (λ_ (𝟙_ C)).inv (δ L w w').f
  hom_inv_id := Prod.ext (Iso.hom_inv_id _)
      (congrArg Center.Hom.f (Functor.Monoidal.μ_δ L w w'))
  inv_hom_id := Prod.ext (Iso.inv_hom_id _)
      (congrArg Center.Hom.f (Functor.Monoidal.δ_μ L w w'))

include hσ

/-- The isomorphism of a pair at a tensor product, from those at the factors. -/
theorem pairIso_tensor (w w' : W) :
    (pairIso σ (w ⊗ w')).hom =
      U.map (pairSourceμ w w').inv ≫ (imageLeft U _ (pairIso σ w').hom ≫
        imageRight U (pairIso σ w).hom _) ≫ U.map (pairTargetμ w w').hom := by
  have e := hσ.tensor w w'
  have h₁ : μ (firstLeg R U) w w' = μ U _ _ ≫ U.map (pairSourceμ (D := D) w w').hom := by
    simp [pairSourceμ, Functor.LaxMonoidal.comp_μ]
    exact congrArg (μ U _ _ ≫ ·) ((U.map_comp _ _).symm.trans (congrArg U.map
      (Prod.ext ((Category.id_comp _).trans (Category.id_comp _)) (Category.comp_id _))))
  have h₂ : μ (secondLeg L U) w w' = μ U _ _ ≫ U.map (pairTargetμ (C := C) w w').hom := by
    simp [pairTargetμ, Functor.LaxMonoidal.comp_μ]
    exact congrArg (μ U _ _ ≫ ·) ((U.map_comp _ _).symm.trans (congrArg U.map
      (Prod.ext (Category.comp_id _) ((Category.id_comp _).trans (Category.id_comp _)))))
  rw [h₁, h₂] at e
  rw [← imageRight_comp_imageLeft, ← cancel_epi (U.map (pairSourceμ w w').hom),
    ← U.map_comp_assoc, Iso.hom_inv_id, U.map_id, Category.id_comp, ← cancel_epi (μ U _ _)]
  refine (Category.assoc _ _ _).symm.trans (e.trans ?_)
  simp [imageLeft, imageRight, tensorHom_def]
  exact Category.assoc _ _ _

/-- The pentagon of the balancing of a pair. -/
theorem pairBalancing_pentagon (c : C) (w w' : W) (d : D) :
    U.map (Prod.mkHom (c ◁ (δ R w w').f ≫ (α_ c (R.obj w).1 (R.obj w').1).inv) (𝟙 d)) ≫
        (pairBalancing σ (c ⊗ (R.obj w).1) w' d).hom ≫
          (pairBalancing σ c w ((L.obj w').1 ⊗ d)).hom =
      (pairBalancing σ c (w ⊗ w') d).hom ≫
        U.map (Prod.mkHom (𝟙 c)
          ((δ L w w').f ▷ d ≫ (α_ (L.obj w).1 (L.obj w').1 d).hom)) := by
  let p : C × D := (c, 𝟙_ D)
  let r : C × D := (𝟙_ C, d)
  let G : p ⊗ (((R.obj w).1, 𝟙_ D) : C × D) ≅ (c ⊗ (R.obj w).1, 𝟙_ D) :=
    Iso.prod (Iso.refl _) (λ_ (𝟙_ D))
  let H : ((𝟙_ C, (L.obj w').1) : C × D) ⊗ r ≅ (𝟙_ C, (L.obj w').1 ⊗ d) :=
    Iso.prod (λ_ (𝟙_ C)) (Iso.refl _)
  have hA : (pairSource c (R.obj (w ⊗ w')).1 d).hom ≫ p ◁ (pairSourceμ w w').inv ▷ r ≫
      (insertLeftIso p r _ G ((R.obj w').1, 𝟙_ D)).hom ≫
        (pairSource (c ⊗ (R.obj w).1) (R.obj w').1 d).inv =
      Prod.mkHom (c ◁ (δ R w w').f ≫ (α_ c (R.obj w).1 (R.obj w').1).inv) (𝟙 d) := by
    ext <;> simp [pairSource, pairSourceμ, insertLeftIso, G, p, r]
    all_goals monoidal
  have hB : (pairTarget (c ⊗ (R.obj w).1) (L.obj w').1 d).hom ≫
      (insertLeftIso p r _ G (𝟙_ C, (L.obj w').1)).inv ≫
      (insertRightIso p r _ H ((R.obj w).1, 𝟙_ D)).hom ≫
        (pairSource c (R.obj w).1 ((L.obj w').1 ⊗ d)).inv = 𝟙 _ := by
    ext <;> simp [pairSource, pairTarget, insertLeftIso, insertRightIso, G, H, p, r]
  have hC : (pairTarget c (L.obj w).1 ((L.obj w').1 ⊗ d)).hom ≫
      (insertRightIso p r _ H (𝟙_ C, (L.obj w).1)).inv ≫ p ◁ (pairTargetμ w w').hom ▷ r ≫
      (pairTarget c (L.obj (w ⊗ w')).1 d).inv =
      Prod.mkHom (𝟙 c) ((α_ (L.obj w).1 (L.obj w').1 d).inv ≫ (μ L w w').f ▷ d) := by
    ext <;> simp [pairTarget, pairTargetμ, insertRightIso, H, p, r]
    all_goals monoidal
  have hC' : Prod.mkHom (𝟙 c) ((α_ (L.obj w).1 (L.obj w').1 d).inv ≫ (μ L w w').f ▷ d) ≫
      Prod.mkHom (𝟙 c) ((δ L w w').f ▷ d ≫ (α_ (L.obj w).1 (L.obj w').1 d).hom) = 𝟙 _ := by
    have hL : (μ L w w').f ≫ (δ L w w').f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.μ_δ L w w')
    refine Prod.ext (Category.comp_id _) ?_
    change ((α_ (L.obj w).1 (L.obj w').1 d).inv ≫ (μ L w w').f ▷ d) ≫ _ ≫ _ = 𝟙 _
    refine (Category.assoc _ _ _).trans ((congrArg ((α_ _ _ d).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((comp_whiskerRight _ _ d).symm.trans
        ((congrArg (· ▷ d) hL).trans (id_whiskerRight _ d)))))).trans ?_)
    simp
  rw [pairBalancing_hom σ c (w ⊗ w') d, pairIso_tensor σ w w', imageInsert_comp,
    imageInsert_comp, imageInsert_comp, imageInsert_map, imageInsert_map,
    imageInsert_imageLeft p r _ G, imageInsert_imageRight p r _ H,
    imageInsert_eq_pairBalancing, imageInsert_eq_pairBalancing]
  simp only [Category.assoc, ← U.map_comp_assoc, ← U.map_comp]
  rw [hA, hB]
  simp only [← Category.assoc] at hC
  simp only [← Category.assoc]
  rw [hC, hC']
  simp

/-- The isomorphism of a pair at the unit object is the image of a morphism. -/
theorem pairIso_unit :
    (pairIso σ (𝟙_ W)).hom = U.map (Prod.mkHom (η R).f (𝟙 (𝟙_ D)) ≫
      Prod.mkHom (𝟙 (𝟙_ C)) (ε L).f) := by
  have hη : (η R).f ≫ (ε R).f = 𝟙 _ := congrArg Center.Hom.f (Functor.Monoidal.η_ε R)
  have h₁ : ε (firstLeg R U) = ε U ≫ U.map (Prod.mkHom (ε R).f (𝟙 (𝟙_ D))) := by
    simp [Functor.LaxMonoidal.comp_ε]
    exact congrArg (ε U ≫ ·) ((U.map_comp _ _).symm.trans (congrArg U.map
      (Prod.ext ((Category.id_comp _).trans (Category.id_comp _)) (Category.comp_id _))))
  have h₂ : ε (secondLeg L U) = ε U ≫ U.map (Prod.mkHom (𝟙 (𝟙_ C)) (ε L).f) := by
    simp [Functor.LaxMonoidal.comp_ε]
    exact congrArg (ε U ≫ ·) ((U.map_comp _ _).symm.trans (congrArg U.map
      (Prod.ext (Category.comp_id _) ((Category.id_comp _).trans (Category.id_comp _)))))
  have e := hσ.unit
  rw [h₁, h₂] at e
  have e' : U.map (Prod.mkHom (ε R).f (𝟙 (𝟙_ D))) ≫ (pairIso σ (𝟙_ W)).hom =
      U.map (Prod.mkHom (𝟙 (𝟙_ C)) (ε L).f) :=
    (cancel_epi (ε U)).1 ((Category.assoc _ _ _).symm.trans e)
  refine Eq.trans ?_ ((congrArg (U.map (Prod.mkHom (η R).f (𝟙 (𝟙_ D))) ≫ ·) e').trans
    (U.map_comp _ _).symm)
  refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)).trans (Category.assoc _ _ _)
  exact (U.map_id _).symm.trans ((congrArg U.map
    (Prod.ext hη (Category.id_comp _)).symm).trans (U.map_comp _ _))

/-- The triangle of the balancing of a pair. -/
theorem pairBalancing_triangle (c : C) (d : D) :
    (pairBalancing σ c (𝟙_ W) d).hom ≫
        U.map (Prod.mkHom (𝟙 c) ((η L).f ▷ d ≫ (λ_ d).hom)) =
      U.map (Prod.mkHom (c ◁ (η R).f ≫ (ρ_ c).hom) (𝟙 d)) := by
  let p : C × D := (c, 𝟙_ D)
  let r : C × D := (𝟙_ C, d)
  have hC : (pairSource c (R.obj (𝟙_ W)).1 d).hom ≫
      p ◁ (Prod.mkHom (η R).f (𝟙 (𝟙_ D)) ≫ Prod.mkHom (𝟙 (𝟙_ C)) (ε L).f) ▷ r ≫
        (pairTarget c (L.obj (𝟙_ W)).1 d).inv =
      Prod.mkHom (c ◁ (η R).f ≫ (ρ_ c).hom) ((λ_ d).inv ≫ (ε L).f ▷ d) := by
    ext <;> simp [pairSource, pairTarget, p, r]
    all_goals monoidal
  have hC' : Prod.mkHom (c ◁ (η R).f ≫ (ρ_ c).hom) ((λ_ d).inv ≫ (ε L).f ▷ d) ≫
      Prod.mkHom (𝟙 c) ((η L).f ▷ d ≫ (λ_ d).hom) =
      Prod.mkHom (c ◁ (η R).f ≫ (ρ_ c).hom) (𝟙 d) := by
    have hL : (ε L).f ≫ (η L).f = 𝟙 _ := congrArg Center.Hom.f (Functor.Monoidal.ε_η L)
    refine Prod.ext (Category.comp_id _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg ((λ_ d).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((comp_whiskerRight _ _ d).symm.trans
        ((congrArg (· ▷ d) hL).trans (id_whiskerRight _ d)))))).trans ?_)
    exact (congrArg ((λ_ d).inv ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _)
  rw [pairBalancing_hom, pairIso_unit, imageInsert_map]
  simp only [Category.assoc, ← U.map_comp]
  simp only [← Category.assoc] at hC ⊢
  rw [hC, hC']

end Pair

section Balanced

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensor

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal sectLCompMonoidal
  sectRCompMonoidal endofunctorMonoidalCategory CentralAlg.leftAction CentralAlg.rightAction

universe w

variable {k : Type w} [Field k] {A X B : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X B}
  {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {P : I.carrier ⥤ J.carrier ⥤ E} [(Functor.uncurry.obj P).Monoidal]
  (hP : IsCocontinuousBilinear k P)
  (σ : firstLeg (I.right : X.carrier ⥤ Center I.carrier) (Functor.uncurry.obj P) ≅
    secondLeg J.left (Functor.uncurry.obj P))
  (hσ : IsCrossed (Functor.uncurry.obj P) σ)

omit [Preadditive E] [Linear k E] [MonoidalCategory E] [(Functor.uncurry.obj P).Monoidal] in
/-- The functor on pairs at a morphism of the first variable. -/
theorem uncurry_map_left {m m' : I.carrier} (f : m ⟶ m') (n : J.carrier) :
    (Functor.uncurry.obj P).map (Prod.mkHom f (𝟙 n)) = (P.map f).app n := by
  change (P.map f).app n ≫ (P.obj m').map (𝟙 n) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

omit [Preadditive E] [Linear k E] [MonoidalCategory E] [(Functor.uncurry.obj P).Monoidal] in
/-- The functor on pairs at a morphism of the second variable. -/
theorem uncurry_map_right (m : I.carrier) {n n' : J.carrier} (g : n ⟶ n') :
    (Functor.uncurry.obj P).map (Prod.mkHom (𝟙 m) g) = (P.obj m).map g := by
  change (P.map (𝟙 m)).app n ≫ (P.obj m).map g = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- A monoidal bilinear functor with a crossed pair is balanced over the middle category. -/
noncomputable def pairBalancedFunctor :
    TensorCat.BalancedFunctor k X.carrier I.carrier J.carrier E where
  functor := P
  isRightExactBilinear := hP.isRightExactBilinear
  balancing c a d := pairBalancing σ c a d
  balancing_naturality {m m' w w' n n'} f g h := by
    have hf : f ⊙ᵣₘ g = f ⊗ₘ ((I.right : X.carrier ⥤ Center I.carrier).map g).f :=
      (MonoidalRightAction.actionHom_def f g).trans (tensorHom_def _ _).symm
    have hg : g ⊙ₗₘ h = (J.left.map g).f ⊗ₘ h :=
      (MonoidalLeftAction.actionHom_def g h).trans (tensorHom_def _ _).symm
    have e := pairBalancing_naturality σ f g h
    rw [← hf, ← hg] at e
    exact (Category.assoc _ _ _).symm.trans (e.trans (congrArg (_ ≫ ·) rfl))
  pentagon m a a' n := by
    have := hσ.isMonoidal
    have e := pairBalancing_pentagon σ m a a' n
    rw [uncurry_map_left, uncurry_map_right] at e
    exact ((congrArg (fun t => (P.map t).app n ≫ _)
        (I.rightAction_actionAssocIso_hom m a a')).trans e).trans
      (congrArg (fun t => _ ≫ (P.obj m).map t) (J.leftAction_actionAssocIso_hom n a a').symm)
  triangle m n := by
    have := hσ.isMonoidal
    have e := pairBalancing_triangle σ m n
    rw [uncurry_map_left, uncurry_map_right] at e
    refine ((congrArg (fun t => _ ≫ (P.obj m).map t) ?_).trans e).trans
      (congrArg (fun t => (P.map t).app n) ?_)
    · change (((η J.left).f ≫ 𝟙 _) ▷ n) ≫ (λ_ n).hom = _
      rw [Category.comp_id]
    · change _ = (m ◁ ((η (I.right : X.carrier ⥤ Center I.carrier)).f ≫ 𝟙 _)) ≫ (ρ_ m).hom
      rw [Category.comp_id]

end Balanced

end BraidedDualizability.BrDual
