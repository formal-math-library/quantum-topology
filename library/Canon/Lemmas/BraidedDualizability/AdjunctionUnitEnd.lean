/-
Endomorphisms of unit objects acting on horizontal composites of centered bimodule categories
and moved through the constraints of composition of central algebras.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Lemmas.BraidedDualizability.UnitActionProducts

/-!
# Endomorphisms of units in the zigzags of adjunctions

* `BraidedDualizability.unitActLeft_hcomposite`, `BraidedDualizability.unitActMul_hcomposite`:
  on a horizontal composite a pair of endomorphisms of unit objects acts factorwise.
* `BraidedDualizability.unitEndMap_of_isAssociatedComposite`: they reach a triple composite in
  the same way through both bracketings of associated presentations.
* `BraidedDualizability.unitEndMap_of_isLeftUnitComposite`,
  `BraidedDualizability.unitEndMap_of_isRightUnitComposite`: unit constraints keep them.
* `BraidedDualizability.eq_of_unitAct_composite`: on a composite equivalent to the regular
  bimodule the right action of `s` is the left action of `r` only for `s = r`.
* `BraidedDualizability.eq_of_central_unitEnd_identified`: in an adjunction `F ⊣ G`,
  endomorphisms of the unit objects of `F`, `G`, `F` identified in turn by the unit and by the
  counit have equal first and last member.
* `BraidedDualizability.eq_zero_of_unitActMul_unit`,
  `BraidedDualizability.eq_zero_of_unitActLeft_counit`: in an adjunction `F ⊣ G` the unit,
  acted on from the right by `F ⊠ G`, and the counit, acted on from the left by `G ⊠ F`, are
  faithful on the central endomorphisms of the unit object of `F`.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section Aux

variable {X W : Type*} [Category X] [MonoidalCategory X] [Category W] [MonoidalCategory W]

/-- A unit constraint keeps an endomorphism of the unit. -/
theorem unitEndMap_eq_of_unit (U : X ⥤ W) [U.Monoidal] (i : U.obj (𝟙_ X) ≅ 𝟙_ W)
    {x : 𝟙_ X ⟶ 𝟙_ X} {s : 𝟙_ W ⟶ 𝟙_ W} (hn : U.map x ≫ i.hom = i.hom ≫ s)
    (hu : ε U ≫ i.hom = 𝟙 _) : unitEndMap U x = s := by
  have hη : η U = i.hom := by
    calc η U = η U ≫ ε U ≫ i.hom := by rw [hu, Category.comp_id]
      _ = i.hom := Functor.Monoidal.η_ε_assoc U _
  rw [unitEndMap, hη, hn, reassoc_of% hu]

variable {C₁ C₂ C₃ E₁₂ E₂₃ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category E₁₂]
  [Category E₂₃] [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃]
  [MonoidalCategory E₁₂] [MonoidalCategory E₂₃]

/-- Endomorphisms of three units reach a triple product in the same way through two
bracketings that agree at the unit objects. -/
theorem unitEndMap_eq_of_bracketings (T₁₂ : C₁ × C₂ ⥤ E₁₂) (T₂₃ : C₂ × C₃ ⥤ E₂₃)
    (P : E₁₂ × C₃ ⥤ W) (Q : C₁ × E₂₃ ⥤ W) [T₁₂.Monoidal] [T₂₃.Monoidal] [P.Monoidal]
    [Q.Monoidal]
    (φ : P.obj (T₁₂.obj (𝟙_ _, 𝟙_ _), 𝟙_ _) ≅ Q.obj (𝟙_ _, T₂₃.obj (𝟙_ _, 𝟙_ _)))
    (s₁ : 𝟙_ C₁ ⟶ 𝟙_ C₁) (s₂ : 𝟙_ C₂ ⟶ 𝟙_ C₂) (s₃ : 𝟙_ C₃ ⟶ 𝟙_ C₃)
    (hn : P.map (Prod.mkHom (T₁₂.map (Prod.mkHom s₁ s₂)) s₃) ≫ φ.hom =
      φ.hom ≫ Q.map (Prod.mkHom s₁ (T₂₃.map (Prod.mkHom s₂ s₃))))
    (hu : ε P ≫ P.map (Prod.mkHom (ε T₁₂) (𝟙 (𝟙_ C₃))) ≫ φ.hom =
      ε Q ≫ Q.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃))) :
    unitEndMap P (Prod.mkHom (unitEndMap T₁₂ (Prod.mkHom s₁ s₂)) s₃) =
      unitEndMap Q (Prod.mkHom s₁ (unitEndMap T₂₃ (Prod.mkHom s₂ s₃))) := by
  have eP : unitEndMap P (Prod.mkHom (unitEndMap T₁₂ (Prod.mkHom s₁ s₂)) s₃) ≫
      ε P ≫ P.map (Prod.mkHom (ε T₁₂) (𝟙 (𝟙_ C₃))) =
        (ε P ≫ P.map (Prod.mkHom (ε T₁₂) (𝟙 (𝟙_ C₃)))) ≫
          P.map (Prod.mkHom (T₁₂.map (Prod.mkHom s₁ s₂)) s₃) := by
    simp only [unitEndMap, Category.assoc, Functor.Monoidal.η_ε_assoc]
    rw [← P.map_comp, ← P.map_comp]
    congr 2
    ext <;> simp [Prod.mkHom]
  have eQ : unitEndMap Q (Prod.mkHom s₁ (unitEndMap T₂₃ (Prod.mkHom s₂ s₃))) ≫
      ε Q ≫ Q.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃)) =
        (ε Q ≫ Q.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃))) ≫
          Q.map (Prod.mkHom s₁ (T₂₃.map (Prod.mkHom s₂ s₃))) := by
    simp only [unitEndMap, Category.assoc, Functor.Monoidal.η_ε_assoc]
    rw [← Q.map_comp, ← Q.map_comp]
    congr 2
    ext <;> simp [Prod.mkHom]
  have : IsIso (ε Q ≫ Q.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃))) := by
    have : IsIso (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃)) :=
      (isIso_prod_iff C₁ E₂₃).2 ⟨inferInstanceAs (IsIso (𝟙 (𝟙_ C₁))),
          inferInstanceAs (IsIso (ε T₂₃))⟩
    infer_instance
  rw [← cancel_mono (ε Q ≫ Q.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃))), eQ, ← hu]
  simp only [Category.assoc]
  rw [reassoc_of% eP, hn]

end Aux

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

section HComposite

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q : CenteredBimod CC DD}

/-- On a horizontal composite a pair of endomorphisms of units acts from the left factorwise. -/
theorem unitActLeft_hcomposite (E : CenteredBimod.HComposite M N cC cD Q)
    (a : 𝟙_ C₁.carrier ⟶ 𝟙_ C₁.carrier) (b : 𝟙_ C₂.carrier ⟶ 𝟙_ C₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    unitActLeft (unitEndMap (Functor.uncurry.obj cC.balanced.functor) (Prod.mkHom a b))
        ((E.functor.functor.obj m).obj n) =
      (E.functor.functor.map (unitActLeft a m)).app n ≫
        (E.functor.functor.obj m).map (unitActLeft b n) := by
  have hu := E.leftIso_unitality m n
  have hn := E.leftIso_naturality a b (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at hn
  rw [← cancel_epi ((E.functor.functor.map (λₗ[C₁.carrier] m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
    (E.functor.functor.obj m).map (λₗ[C₂.carrier] n).hom)]
  calc _ = (E.leftIso (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) m n).hom ≫
        ((Functor.uncurry.obj cC.balanced.functor).map (Prod.mkHom a b) ⊵ₗ
          (E.functor.functor.obj m).obj n) ≫
          (η (Functor.uncurry.obj cC.balanced.functor) ⊵ₗ (E.functor.functor.obj m).obj n) ≫
            (λₗ ((E.functor.functor.obj m).obj n)).hom := by
        rw [← hu]
        simp only [unitActLeft, Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc, unitEndMap,
          Functor.Monoidal.η_ε_assoc]
    _ = _ := by
        erw [← reassoc_of% hn, hu]
        simp only [unitActLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc,
          NatTrans.naturality_assoc]
        simp [← Functor.map_comp]

/-- On a horizontal composite a pair of endomorphisms of units acts from the right factorwise. -/
theorem unitActMul_hcomposite (E : CenteredBimod.HComposite M N cC cD Q)
    (a : 𝟙_ D₁.carrier ⟶ 𝟙_ D₁.carrier) (b : 𝟙_ D₂.carrier ⟶ 𝟙_ D₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    unitActMul (unitEndMap (Functor.uncurry.obj cD.balanced.functor) (Prod.mkHom a b))
        ((E.functor.functor.obj m).obj n) =
      (E.functor.functor.map (unitActMul a m)).app n ≫
        (E.functor.functor.obj m).map (unitActMul b n) := by
  have hu := E.rightIso_unitality m n
  have hn := E.rightIso_naturality (𝟙 m) (𝟙 n) a b
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at hn
  rw [← cancel_epi ((E.functor.functor.map (ρᵣ[D₁.carrier] m).hom).app (n ⊙ᵣ 𝟙_ D₂.carrier) ≫
    (E.functor.functor.obj m).map (ρᵣ[D₂.carrier] n).hom)]
  calc _ = (E.rightIso m n (𝟙_ D₁.carrier) (𝟙_ D₂.carrier)).hom ≫
        ((E.functor.functor.obj m).obj n ⊴ᵣ
          (Functor.uncurry.obj cD.balanced.functor).map (Prod.mkHom a b)) ≫
          ((E.functor.functor.obj m).obj n ⊴ᵣ η (Functor.uncurry.obj cD.balanced.functor)) ≫
            (ρᵣ ((E.functor.functor.obj m).obj n)).hom := by
        rw [← hu]
        simp only [unitActMul, Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← MonoidalRightAction.actionHomRight_comp_assoc, unitEndMap,
          Functor.Monoidal.η_ε_assoc]
    _ = _ := by
        erw [← reassoc_of% hn, hu]
        simp only [unitActMul, Functor.map_comp, NatTrans.comp_app, Category.assoc,
          NatTrans.naturality_assoc]
        simp [← Functor.map_comp]

/-- Two natural families of endomorphisms of a horizontal composite are equal when they agree
on the objects `m ⊠ n`. -/
theorem hcomposite_ext (E : CenteredBimod.HComposite M N cC cD Q)
    (α : ∀ x : Q.carrier, x ⟶ x) (hα : ∀ {x y : Q.carrier} (f : x ⟶ y), f ≫ α y = α x ≫ f)
    (β : ∀ x : Q.carrier, x ⟶ x) (hβ : ∀ {x y : Q.carrier} (f : x ⟶ y), f ≫ β y = β x ≫ f)
    (h : ∀ m n, α ((E.functor.functor.obj m).obj n) = β ((E.functor.functor.obj m).obj n))
    (x : Q.carrier) : α x = β x := by
  have := Q.toBimodCatB.isLocallyPresentable
  let a : 𝟭 Q.carrier ⟶ 𝟭 Q.carrier := { app := α, naturality := fun _ _ f => hα f }
  let b : 𝟭 Q.carrier ⟶ 𝟭 Q.carrier := { app := β, naturality := fun _ _ f => hβ f }
  have e : a = b := E.isRelativeDeligneKellyProduct.natTrans_ext_balanced
    (isCocontinuousLinear_id k) (isCocontinuousLinear_id k) h
  exact congrArg (fun t => t.app x) e

end HComposite

section Constraints

variable {A₁ A₂ A₃ A₄ : BrTensCat k} {F : CentralAlg A₁ A₂} {G : CentralAlg A₂ A₃}
  {H : CentralAlg A₃ A₄} {FG : CentralAlg A₁ A₃} {GH : CentralAlg A₂ A₄} {T : CentralAlg A₁ A₄}

/-- Endomorphisms of the units of three factors reach an associated triple composite in the
same way through both bracketings. -/
theorem unitEndMap_of_isAssociatedComposite {c₁₂ : CentralAlg.Composite F G FG}
    {cL : CentralAlg.Composite FG H T} {c₂₃ : CentralAlg.Composite G H GH}
    {cR : CentralAlg.Composite F GH T} (h : IsAssociatedComposite c₁₂ cL c₂₃ cR)
    (s₁ : 𝟙_ F.carrier ⟶ 𝟙_ F.carrier) (s₂ : 𝟙_ G.carrier ⟶ 𝟙_ G.carrier)
    (s₃ : 𝟙_ H.carrier ⟶ 𝟙_ H.carrier) :
    unitEndMap (Functor.uncurry.obj cL.balanced.functor)
        (Prod.mkHom (unitEndMap (Functor.uncurry.obj c₁₂.balanced.functor) (Prod.mkHom s₁ s₂))
          s₃) =
      unitEndMap (Functor.uncurry.obj cR.balanced.functor)
        (Prod.mkHom s₁
          (unitEndMap (Functor.uncurry.obj c₂₃.balanced.functor) (Prod.mkHom s₂ s₃))) := by
  obtain ⟨φ, hn, -, hu, -, -, -⟩ := h
  let i := φ (𝟙_ F.carrier) (𝟙_ G.carrier) (𝟙_ H.carrier)
  refine unitEndMap_eq_of_bracketings (Functor.uncurry.obj c₁₂.balanced.functor)
    (Functor.uncurry.obj c₂₃.balanced.functor) (Functor.uncurry.obj cL.balanced.functor)
    (Functor.uncurry.obj cR.balanced.functor) i s₁ s₂ s₃
    ((Category.assoc _ _ _).trans (hn s₁ s₂ s₃)) ?_
  exact (congrArg₂ (fun a b => ε _ ≫ (a ≫ b) ≫ i.hom) rfl
    (CategoryTheory.Functor.map_id _ _)).trans
      ((congrArg (fun a => ε _ ≫ a ≫ i.hom) (Category.comp_id _)).trans (hu.trans
        (congrArg (fun a => ε _ ≫ a) ((congrArg (fun a => a ≫ _)
          ((congrArg (fun (a : cR.balanced.functor.obj (𝟙_ F.carrier) ⟶
              cR.balanced.functor.obj (𝟙_ F.carrier)) => a.app _)
            (CategoryTheory.Functor.map_id cR.balanced.functor _)))).trans
              (Category.id_comp _)).symm)))

variable {A B : BrTensCat k} {C : CentralAlg A B}

/-- The left unit constraint keeps endomorphisms of the unit. -/
theorem unitEndMap_of_isLeftUnitComposite
    {l : CentralAlg.Composite (CentralAlg.regular A) C C} (h : IsLeftUnitComposite l)
    (s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) :
    unitEndMap (Functor.uncurry.obj l.balanced.functor)
      (Prod.mkHom (𝟙 (𝟙_ (CentralAlg.regular A).carrier)) s) = s := by
  obtain ⟨ψ, hn, -, hu, -⟩ := h
  refine unitEndMap_eq_of_unit (Functor.uncurry.obj l.balanced.functor) (ψ (𝟙_ C.carrier))
    (Eq.trans ?_ (hn s)) hu
  exact congrArg (fun t => t ≫ (ψ (𝟙_ C.carrier)).hom) ((congrArg (fun a => a ≫ _)
    (congrArg (fun (a : l.balanced.functor.obj (𝟙_ (CentralAlg.regular A).carrier) ⟶
        l.balanced.functor.obj (𝟙_ (CentralAlg.regular A).carrier)) => a.app _)
      (CategoryTheory.Functor.map_id l.balanced.functor _))).trans (Category.id_comp _))

/-- The right unit constraint keeps endomorphisms of the unit. -/
theorem unitEndMap_of_isRightUnitComposite
    {r : CentralAlg.Composite C (CentralAlg.regular B) C} (h : IsRightUnitComposite r)
    (s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) :
    unitEndMap (Functor.uncurry.obj r.balanced.functor)
      (Prod.mkHom s (𝟙 (𝟙_ (CentralAlg.regular B).carrier))) = s := by
  obtain ⟨ψ, hn, -, hu, -⟩ := h
  refine unitEndMap_eq_of_unit (Functor.uncurry.obj r.balanced.functor) (ψ (𝟙_ C.carrier))
    (Eq.trans ?_ (hn s)) hu
  exact congrArg (fun t => t ≫ (ψ (𝟙_ C.carrier)).hom)
    ((congrArg (fun t => _ ≫ t) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- An endomorphism of the unit acts on the regular bimodule from the left as multiplication. -/
theorem unitActLeft_regular (s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier)
    (x : (CenteredBimod.regular C).carrier) :
    unitActLeft s x = unitLeftMul (C := C.carrier) s x :=
  rfl

/-- An endomorphism of the unit acts on the regular bimodule from the right as multiplication. -/
theorem unitActMul_regular (s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier)
    (x : (CenteredBimod.regular C).carrier) :
    unitActMul s x = unitRightMul (C := C.carrier) s x :=
  rfl

variable {D : CentralAlg A B} {P : CenteredBimod C D} {Q : CenteredBimod D C}
  {Z : CenteredBimod C C}

/-- Two endomorphisms `s` and `r` of the unit are equal when, on a composite `Z` equivalent to
the regular bimodule, the right action of `s` agrees on the generators with the left action
of `r`. -/
theorem eq_of_unitAct_composite (c : CenteredBimod.Composite P Q Z)
    (e : Bicategory.Equivalence Z (CenteredBimod.regular C))
    {s r : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier}
    (h : ∀ (p : P.carrier) (q : Q.carrier),
      (c.toComposite.functor.functor.obj p).map (unitActMul s q) =
        (c.toComposite.functor.functor.map (unitActLeft r p)).app q) :
    s = r := by
  have := Z.toBimodCatB.isLocallyPresentable
  let b := c.toComposite
  let α : 𝟭 Z.carrier ⟶ 𝟭 Z.carrier :=
    { app := fun z => unitActMul s z
      naturality := fun _ _ f => (unitActMul_naturality s f).symm }
  let β : 𝟭 Z.carrier ⟶ 𝟭 Z.carrier :=
    { app := fun z => unitActLeft r z
      naturality := fun _ _ f => (unitActLeft_naturality r f).symm }
  have hαβ : α = β := b.isRelativeDeligneKellyProduct.natTrans_ext_balanced
    (isCocontinuousLinear_id k) (isCocontinuousLinear_id k) fun p q => by
      change unitActMul s ((b.functor.functor.obj p).obj q) =
        unitActLeft r ((b.functor.functor.obj p).obj q)
      rw [← unitActMul_map (b.functor.functor.obj p) s q, unitActLeft_composite b r p q]
      exact h p q
  let F := e.hom.toHom.toBimoduleFunctor
  let x : (CenteredBimod.regular C).carrier := 𝟙_ C.carrier
  let y := e.inv.toHom.toBimoduleFunctor.toFunctor.obj x
  have i : F.toFunctor.obj y ≅ x :=
    { hom := e.counit.hom.1.app x
      inv := e.counit.inv.1.app x
      hom_inv_id := congrArg (fun t => t.1.app x) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app x) e.counit.inv_hom_id }
  have h1 : unitActMul s x = unitActLeft r x := by
    rw [← cancel_epi i.hom, ← unitActMul_naturality, ← unitActLeft_naturality, ← unitActMul_map,
      ← unitActLeft_map, show unitActMul s y = unitActLeft r y from
        congrArg (fun t => t.app y) hαβ]
  have hs : unitActMul s x = s := by
    change (ρ_ (𝟙_ C.carrier)).inv ≫ 𝟙_ C.carrier ◁ s ≫ (ρ_ (𝟙_ C.carrier)).hom = s
    rw [← unitors_equal, leftUnitor_naturality]
    simp [unitors_equal]
  have hr : unitActLeft r x = r := by
    change (λ_ (𝟙_ C.carrier)).inv ≫ r ▷ 𝟙_ C.carrier ≫ (λ_ (𝟙_ C.carrier)).hom = r
    rw [unitors_equal, rightUnitor_naturality]
    simp [← unitors_equal]
  exact hs.symm.trans (h1.trans hr)

/-- In a presentation of a composite the zero endomorphism of the unit of either factor is
sent to zero. -/
theorem unitEndMap_composite_zero (c : CentralAlg.Composite F G FG) :
    unitEndMap (Functor.uncurry.obj c.balanced.functor)
        (Prod.mkHom 0 (𝟙 (𝟙_ G.carrier))) = 0 ∧
      unitEndMap (Functor.uncurry.obj c.balanced.functor)
        (Prod.mkHom (𝟙 (𝟙_ F.carrier)) 0) = 0 := by
  have := (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ G.carrier)).1
  have := (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ F.carrier)).1
  have e₁ : (Functor.uncurry.obj c.balanced.functor).map
      (Prod.mkHom (0 : 𝟙_ F.carrier ⟶ 𝟙_ F.carrier) (𝟙 (𝟙_ G.carrier))) = 0 :=
    (congrArg (fun t => t ≫ _)
      ((c.balanced.functor.flip.obj (𝟙_ G.carrier)).map_zero _ _)).trans zero_comp
  have e₂ : (Functor.uncurry.obj c.balanced.functor).map
      (Prod.mkHom (𝟙 (𝟙_ F.carrier)) (0 : 𝟙_ G.carrier ⟶ 𝟙_ G.carrier)) = 0 :=
    (congrArg (fun t => _ ≫ t)
      ((c.balanced.functor.obj (𝟙_ F.carrier)).map_zero _ _)).trans comp_zero
  simp only [unitEndMap, e₁, e₂, zero_comp, comp_zero, and_self]

end Constraints

section Adjunction

variable {S : SubBrTens k} {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}

/-- In an adjunction `F ⊣ G`, if central endomorphisms `s`, `r` of the unit object of `F` and an
endomorphism `s'` of that of `G` are such that `(s, 1)` and `(1, s')` act alike on the unit
from the right and `(s', 1)` and `(1, r)` act alike on the counit from the left, then `s = r`:
the left zigzag, with all three of its constraints, carries the one to the other. -/
theorem eq_of_central_unitEnd_identified (h : CentralAdjunction S F G)
    {s r : 𝟙_ F.1.carrier ⟶ 𝟙_ F.1.carrier} (hs : IsCentralUnitEnd s) (hr : IsCentralUnitEnd r)
    (s' : 𝟙_ G.1.carrier ⟶ 𝟙_ G.1.carrier)
    (hu : ∀ m : h.unit.1.carrier,
      unitActMul (unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
          (Prod.mkHom s (𝟙 (𝟙_ G.1.carrier)))) m =
        unitActMul (unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
          (Prod.mkHom (𝟙 (𝟙_ F.1.carrier)) s')) m)
    (hv : ∀ n : h.counit.1.carrier,
      unitActLeft (unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
          (Prod.mkHom s' (𝟙 (𝟙_ F.1.carrier)))) n =
        unitActLeft (unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
          (Prod.mkHom (𝟙 (𝟙_ G.1.carrier)) r)) n) :
    s = r := by
  obtain ⟨T, cL, cR, l, rc, P, Q, Z, hA, hl, hrc, ⟨EP⟩, ⟨EQ⟩, ⟨cZ⟩, ⟨eZ, -, -⟩⟩ := h.left_zigzag
  have := P.1.toBimodCatB.isLocallyPresentable
  have := Q.1.toBimodCatB.isLocallyPresentable
  let tGF := fun e : 𝟙_ h.GF.1.carrier ⟶ 𝟙_ h.GF.1.carrier =>
    unitEndMap (Functor.uncurry.obj cL.balanced.functor) (Prod.mkHom e (𝟙 (𝟙_ F.1.carrier)))
  let tFG := fun e : 𝟙_ h.FG.1.carrier ⟶ 𝟙_ h.FG.1.carrier =>
    unitEndMap (Functor.uncurry.obj cR.balanced.functor) (Prod.mkHom (𝟙 (𝟙_ F.1.carrier)) e)
  let GFs := unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
    (Prod.mkHom s (𝟙 (𝟙_ G.1.carrier)))
  let GFs' := unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
    (Prod.mkHom (𝟙 (𝟙_ F.1.carrier)) s')
  let FGs' := unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
    (Prod.mkHom s' (𝟙 (𝟙_ F.1.carrier)))
  let FGr := unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
    (Prod.mkHom (𝟙 (𝟙_ G.1.carrier)) r)
  have hQs : ∀ q : Q.1.carrier, unitActMul s q = unitActLeft (tGF GFs) q := by
    have ht : tGF GFs = unitEndMap (Functor.uncurry.obj cR.balanced.functor)
        (Prod.mkHom s (𝟙 (𝟙_ h.FG.1.carrier))) :=
      (unitEndMap_of_isAssociatedComposite hA s _ _).trans (congrArg
        (fun e => unitEndMap (Functor.uncurry.obj cR.balanced.functor) (Prod.mkHom s e))
        (unitEndMap_id _))
    exact hcomposite_ext EQ
      (fun q => unitActMul s q) (fun f => (unitActMul_naturality s f).symm)
      (fun q => unitActLeft (tGF GFs) q) (fun f => (unitActLeft_naturality _ f).symm) fun f n => by
        rw [ht, unitActLeft_hcomposite EQ, unitActLeft_id]
        conv_lhs => rw [← unitEndMap_of_isRightUnitComposite hrc s]
        rw [unitActMul_hcomposite EQ, unitActMul_id]
        exact congrArg (fun e => (EQ.functor.functor.map e).app n ≫ _) (hs f).symm
  have hPr : ∀ p : P.1.carrier, unitActLeft r p = unitActMul (tFG FGr) p := by
    have ht : tFG FGr = unitEndMap (Functor.uncurry.obj cL.balanced.functor)
        (Prod.mkHom (𝟙 (𝟙_ h.GF.1.carrier)) r) :=
      (unitEndMap_of_isAssociatedComposite hA _ _ r).symm.trans (congrArg
        (fun e => unitEndMap (Functor.uncurry.obj cL.balanced.functor) (Prod.mkHom e r))
        (unitEndMap_id _))
    exact hcomposite_ext EP
      (fun p => unitActLeft r p) (fun f => (unitActLeft_naturality r f).symm)
      (fun p => unitActMul (tFG FGr) p) (fun f => (unitActMul_naturality _ f).symm) fun m f => by
        rw [ht, unitActMul_hcomposite EP, unitActMul_id]
        conv_lhs => rw [← unitEndMap_of_isLeftUnitComposite hl r]
        rw [unitActLeft_hcomposite EP, unitActLeft_id]
        exact congrArg (fun e => _ ≫ (EP.functor.functor.obj m).map e) (hr f)
  have hP : ∀ p : P.1.carrier, unitActMul (tGF GFs) p = unitActMul (tGF GFs') p :=
    hcomposite_ext EP (fun p => unitActMul (tGF GFs) p)
      (fun f => (unitActMul_naturality _ f).symm) (fun p => unitActMul (tGF GFs') p)
      (fun f => (unitActMul_naturality _ f).symm) fun m f => by
        rw [unitActMul_hcomposite EP, unitActMul_hcomposite EP, hu m]
  have hQ : ∀ q : Q.1.carrier, unitActLeft (tFG FGs') q = unitActLeft (tFG FGr) q :=
    hcomposite_ext EQ (fun q => unitActLeft (tFG FGs') q)
      (fun f => (unitActLeft_naturality _ f).symm) (fun q => unitActLeft (tFG FGr) q)
      (fun f => (unitActLeft_naturality _ f).symm) fun f n => by
        rw [unitActLeft_hcomposite EQ, unitActLeft_hcomposite EQ, hv n]
  have hmid : tGF GFs' = tFG FGs' := unitEndMap_of_isAssociatedComposite hA _ s' _
  refine eq_of_unitAct_composite cZ eZ fun p q => ?_
  rw [hQs q, ← composite_map_unitActMul cZ.toComposite (tGF GFs) p q, hP p, hmid,
    composite_map_unitActMul cZ.toComposite (tFG FGs') p q, hQ q,
    ← composite_map_unitActMul cZ.toComposite (tFG FGr) p q, hPr p]

/-- In an adjunction `F ⊣ G` the unit is faithful on the centre of `F`: a central endomorphism
of the unit object of `F` whose image in `F ⊠ G` acts by zero on the unit from the right is
zero. Both bracketings of the left zigzag enter. -/
theorem eq_zero_of_unitActMul_unit (h : CentralAdjunction S F G)
    {s : 𝟙_ F.1.carrier ⟶ 𝟙_ F.1.carrier} (hs : IsCentralUnitEnd s)
    (hz : ∀ m : h.unit.1.carrier,
      unitActMul (unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
        (Prod.mkHom s (𝟙 (𝟙_ G.1.carrier)))) m = 0) :
    s = 0 := by
  refine eq_of_central_unitEnd_identified h hs isCentralUnitEnd_zero 0 (fun m => ?_)
    fun n => ?_
  · rw [hz m, (unitEndMap_composite_zero h.compGF).2]
    exact (unitActMul_zero h.unit.1.toBimodCatB m).symm
  · rw [(unitEndMap_composite_zero h.compFG).1, (unitEndMap_composite_zero h.compFG).2]

/-- In an adjunction `F ⊣ G` the counit is faithful on the centre of `F`: a central
endomorphism of the unit object of `F` whose image in `G ⊠ F` acts by zero on the counit from
the left is zero. -/
theorem eq_zero_of_unitActLeft_counit (h : CentralAdjunction S F G)
    {s : 𝟙_ F.1.carrier ⟶ 𝟙_ F.1.carrier} (hs : IsCentralUnitEnd s)
    (hz : ∀ n : h.counit.1.carrier,
      unitActLeft (unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
        (Prod.mkHom (𝟙 (𝟙_ G.1.carrier)) s)) n = 0) :
    s = 0 := by
  refine (eq_of_central_unitEnd_identified h isCentralUnitEnd_zero hs 0 (fun m => ?_)
    fun n => ?_).symm
  · rw [(unitEndMap_composite_zero h.compGF).1, (unitEndMap_composite_zero h.compGF).2]
  · rw [hz n, (unitEndMap_composite_zero h.compFG).1]
    exact unitActLeft_zero h.counit.1.toBimodCatB n

end Adjunction

end BraidedDualizability
