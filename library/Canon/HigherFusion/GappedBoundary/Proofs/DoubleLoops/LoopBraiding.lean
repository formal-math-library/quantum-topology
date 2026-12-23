/-
The half-braiding of an endomorphism of an identity, read at the regular module category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.ArrowTwist

/-!
# The braiding of a loop with the endomorphisms of the regular module category

An endomorphism of the identity of `C` restricts to endomorphisms `ξ` of the regular module
category and `ζ` of an arrow module, with an interchange `ξ ≫ g ≅ g ≫ ζ` at the 1-morphisms
`g` between them.  If `ξ` is an object `z` and `ζ` acts by a half-braiding of `z`, the commutation
of `ξ` with the endomorphisms of the regular module category, read in `C`, is that half-braiding
up to an automorphism of `z`.

* `HigherFusion.loopBraiding`: the commutation, read in `C`.
* `HigherFusion.exists_iso_loopBraiding`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open FusionFieldTheory.Coherence (Pairs)
open Functor.LaxRightLinear Functor.OplaxRightLinear
open scoped MonoidalRightAction

noncomputable section

namespace HigherFusion

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{w, w, w + 1} k}

variable [(regularEnd P C).Monoidal]

/-- The commutation of `ξ`, which is the object `z`, with the endomorphism at `d`, read in
`C`. -/
def loopBraiding {z : C.carrier} {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    (u : ((regularEnd P C).obj z).unmop ≅ ξ) (d : C.carrier)
    (c : CategoryStruct.comp ξ ((regularEnd P C).obj d).unmop ≅
      CategoryStruct.comp ((regularEnd P C).obj d).unmop ξ) :
    d ⊗ z ⟶ z ⊗ d :=
  (regularEnd P C).preimage
    ((Functor.Monoidal.μIso (regularEnd P C) d z).inv ≫
      (Bicategory.whiskerRight u.hom ((regularEnd P C).obj d).unmop ≫ c.hom ≫
        Bicategory.whiskerLeft ((regularEnd P C).obj d).unmop u.inv).mop ≫
      (Functor.Monoidal.μIso (regularEnd P C) z d).hom)

attribute [local instance] rightAction precompAction

variable {X : C.carrier}

/-- The endomorphism at a triple that an interchange gives. -/
def interchangeEnd {z : C.carrier} {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    (u : ((regularEnd P C).obj z).unmop ≅ ξ) {H : bimodule X ⟶ bimodule X}
    {ζ : twoPt P (bimodule X) ⟶ twoPt P (bimodule X)}
    (v : (twoLabelFunctor P (bimodule X) (bimodule X)).obj H ≅ ζ)
    (b : ∀ n : (bimodule X).carrier, H.toFunctor.obj n ≅ n ⊙ᵣ z)
    (i : ∀ g : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X),
      CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ζ) (n : (bimodule X).carrier) :
    n ⊙ᵣ z ≅ n ⊙ᵣ z :=
  (regularHom P (bimodule X)).preimageIso
      ((actApp P n z).symm ≪≫ Bicategory.whiskerRightIso u _ ≪≫ i _ ≪≫
        Bicategory.whiskerLeftIso _ v.symm ≪≫ postApp P n H) ≪≫ b n

omit [(regularEnd P C).Monoidal] in
/-- The endomorphism at a triple is natural. -/
theorem interchangeEnd_naturality {z : C.carrier}
    {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    (u : ((regularEnd P C).obj z).unmop ≅ ξ) {H : bimodule X ⟶ bimodule X}
    {ζ : twoPt P (bimodule X) ⟶ twoPt P (bimodule X)}
    (v : (twoLabelFunctor P (bimodule X) (bimodule X)).obj H ≅ ζ)
    (b : ∀ n : (bimodule X).carrier, H.toFunctor.obj n ≅ n ⊙ᵣ z)
    (hb : ∀ {n n' : (bimodule X).carrier} (f : n ⟶ n'),
      H.toFunctor.map f ≫ (b n').hom = (b n).hom ≫ f ⊵ᵣ z)
    (i : ∀ g : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X),
      CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ζ)
    (hi : ∀ {g g' : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X)} (φ : g ⟶ g'),
      Bicategory.whiskerLeft ξ φ ≫ (i g').hom = (i g).hom ≫ Bicategory.whiskerRight φ ζ)
    {n n' : (bimodule X).carrier} (f : n ⟶ n') :
    f ⊵ᵣ z ≫ (interchangeEnd P u v b i n').hom = (interchangeEnd P u v b i n).hom ≫ f ⊵ᵣ z := by
  simp only [interchangeEnd, Iso.trans_hom, Category.assoc, ← hb]
  rw [← Category.assoc (f ⊵ᵣ z), ← Category.assoc
    ((regularHom P (bimodule X)).preimageIso _).hom]
  congr 1
  apply (regularHom P (bimodule X)).map_injective
  simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Category.assoc]
  have h : (regularHom P (bimodule X)).map (f ⊵ᵣ z) ≫ (actApp P n' z).inv =
      (actApp P n z).inv ≫
        Bicategory.whiskerLeft ((regularEnd P C).obj z).unmop
          ((regularHom P (bimodule X)).map f) := by
    rw [Iso.comp_inv_eq, Category.assoc, actApp_naturality_left, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Bicategory.whisker_exchange_assoc, reassoc_of% (hi _),
    ← Bicategory.whisker_exchange_assoc, postApp_naturality_left]

omit [(regularEnd P C).Monoidal] in
/-- Composition with endomorphisms of the regular module category is natural in them. -/
theorem actApp_naturality_right (n : (bimodule X).carrier) {c c' : C.carrier} (g : c ⟶ c') :
    Bicategory.whiskerRight ((regularEnd P C).map g).unmop ((regularHom P (bimodule X)).obj n) ≫
        (actApp P n c').hom =
      (actApp P n c).hom ≫ (regularHom P (bimodule X)).map (n ⊴ᵣ g) :=
  app_map_comp_of_uncurry (regularActIso P (bimodule X)) g n

variable (hX : GeneratesByRetracts X)
  (hcoh : ∀ x c d : C.carrier,
    (twice (regularEnd P C) (pairArrow P (X := X)) (Functor.Monoidal.μIso (regularEnd P C))
      (arrowActIso P) ((incl X).obj x) c d).right = (α_ x c d).hom)

/-- Swapping the last two acting objects by a morphism between their products. -/
abbrev swapAct (n : (bimodule X).carrier) {a b c d : C.carrier} (f : a ⊗ b ⟶ c ⊗ d) :
    (n ⊙ᵣ a) ⊙ᵣ b ⟶ (n ⊙ᵣ c) ⊙ᵣ d :=
  (αᵣ n a b).inv ≫ n ⊴ᵣ f ≫ (αᵣ n c d).hom

include hcoh in
/-- The two ways to act by `d` and by a loop at the triple `(0, 𝟙, 0)`. -/
theorem interchangeEnd_act {z : C.carrier}
    {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    (u : ((regularEnd P C).obj z).unmop ≅ ξ) {H : bimodule X ⟶ bimodule X}
    {ζ : twoPt P (bimodule X) ⟶ twoPt P (bimodule X)}
    (v : (twoLabelFunctor P (bimodule X) (bimodule X)).obj H ≅ ζ)
    (b : ∀ n : (bimodule X).carrier, H.toFunctor.obj n ≅ n ⊙ᵣ z)
    (i : ∀ g : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X),
      CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ζ)
    (hi : ∀ {g g' : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X)} (φ : g ⟶ g'),
      Bicategory.whiskerLeft ξ φ ≫ (i g').hom = (i g).hom ≫ Bicategory.whiskerRight φ ζ)
    (d : C.carrier)
    (c : CategoryStruct.comp ξ ((regularEnd P C).obj d).unmop ≅
      CategoryStruct.comp ((regularEnd P C).obj d).unmop ξ)
    (hc : (i (CategoryStruct.comp ((regularEnd P C).obj d).unmop
        ((regularHom P (bimodule X)).obj inclUnit))).hom =
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight c.hom _ ≫
        (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft _ (i ((regularHom P (bimodule X)).obj inclUnit)).hom ≫
            (Bicategory.associator _ _ _).inv) :
    (interchangeEnd P u v b i (inclUnit ⊙ᵣ d)).hom ≫ (b (inclUnit ⊙ᵣ d)).inv ≫
        secondLineator P inclUnit d H =
      swapAct inclUnit (loopBraiding P u d c) ≫
        ((interchangeEnd P u v b i inclUnit).hom ≫ (b inclUnit).inv) ⊵ᵣ d := by
  let L := regularEnd P C
  let V := regularHom P (bimodule X)
  have htw : ∀ p q : C.carrier, twice L (pairArrow P (X := X)) (Functor.Monoidal.μIso L)
      (arrowActIso P) inclUnit p q = (αᵣ inclUnit p q).inv := fun p q =>
    CommaMorphism.ext (((tensorRight q).map_isZero ((tensorRight p).map_isZero
      (Limits.isZero_zero C.carrier))).eq_of_src _ _) (hcoh _ p q)
  have htwi : ∀ p q : C.carrier, V.map (αᵣ inclUnit p q).inv =
      (actApp P (inclUnit ⊙ᵣ p) q).inv ≫
        Bicategory.whiskerLeft (L.obj q).unmop (actApp P inclUnit p).inv ≫
          (Bicategory.associator _ _ _).inv ≫
            Bicategory.whiskerRight (Functor.Monoidal.μIso L p q).hom.unmop _ ≫
              (actApp P inclUnit (p ⊗ q)).hom := fun p q => by
    exact (congrArg V.map (htw p q).symm).trans ((pairArrow P (X := X)).map_preimage _)
  apply V.map_injective
  have hact : ∀ {m m' : (bimodule X).carrier} (f : m ⟶ m'), V.map (f ⊵ᵣ d) =
      (actApp P m d).inv ≫ Bicategory.whiskerLeft (L.obj d).unmop (V.map f) ≫
        (actApp P m' d).hom := fun f => by
    rw [actApp_naturality_left, Iso.inv_hom_id_assoc]
  -- the associator, read upstairs
  have hα : V.map (αᵣ inclUnit z d).hom =
      (actApp P inclUnit (z ⊗ d)).inv ≫
        Bicategory.whiskerRight (Functor.Monoidal.μIso L z d).inv.unmop _ ≫
          (Bicategory.associator _ _ _).hom ≫
            Bicategory.whiskerLeft (L.obj d).unmop (actApp P inclUnit z).hom ≫
              (actApp P (inclUnit ⊙ᵣ z) d).hom := by
    rw [← cancel_epi (V.map (αᵣ inclUnit z d).inv), ← V.map_comp, Iso.inv_hom_id, V.map_id, htwi]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Bicategory.comp_whiskerRight_assoc, ← unmop_comp, Iso.hom_inv_id]
    simp
  -- the loop braiding, read upstairs
  have hβ : V.map (inclUnit ⊴ᵣ loopBraiding P u d c) =
      (actApp P inclUnit (d ⊗ z)).inv ≫
        Bicategory.whiskerRight (L.map (loopBraiding P u d c)).unmop _ ≫
          (actApp P inclUnit (z ⊗ d)).hom := by
    rw [actApp_naturality_right, Iso.inv_hom_id_assoc]
  have hLβ : L.map (loopBraiding P u d c) =
      (Functor.Monoidal.μIso L d z).inv ≫
        (Bicategory.whiskerRight u.hom (L.obj d).unmop ≫ c.hom ≫
          Bicategory.whiskerLeft (L.obj d).unmop u.inv).mop ≫
        (Functor.Monoidal.μIso L z d).hom := L.map_preimage _
  -- the interchange at a composite
  have hid : (i (V.obj (inclUnit ⊙ᵣ d))).hom =
      Bicategory.whiskerLeft ξ (actApp P inclUnit d).inv ≫
        (i (CategoryStruct.comp (L.obj d).unmop (V.obj inclUnit))).hom ≫
          Bicategory.whiskerRight (actApp P inclUnit d).hom ζ := by
    rw [← hi, Bicategory.whiskerLeft_inv_hom_assoc]
  simp only [swapAct, V.map_comp, hact, hα, hβ, hLβ, htwi, hid, secondLineator, interchangeEnd,
    V, Iso.trans_hom, Functor.preimageIso_hom, Functor.map_preimage, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, unmop_comp,
    Bicategory.whiskerLeft_hom_inv_assoc]
  rw [← Bicategory.comp_whiskerRight_assoc (Functor.Monoidal.μIso L d z).hom.unmop, ← unmop_comp,
    Iso.hom_inv_id, unmop_id, Bicategory.id_whiskerRight, Category.id_comp,
    ← Bicategory.comp_whiskerRight_assoc (Functor.Monoidal.μIso L z d).hom.unmop, ← unmop_comp,
    Iso.hom_inv_id, unmop_id, Bicategory.id_whiskerRight, Category.id_comp]
  simp only [Quiver.Hom.unmop_mop, L, hc, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc, ← Bicategory.associator_inv_naturality_left_assoc,
    Bicategory.associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, ← Bicategory.whisker_exchange_assoc,
    Bicategory.hom_inv_whiskerRight_assoc, Bicategory.associator_naturality_right_assoc,
    Iso.inv_hom_id_assoc]

include hX hcoh in
/-- **The braiding of a loop.**  For each `d` there is one endomorphism `χ` of `d` such that, for
every loop that is `z` with the half-braiding `γ`, the commutation read in `C` is, up to an
automorphism of `z`, the inverse half-braiding followed by `χ`. -/
theorem exists_iso_loopBraiding :
    ∃ χ : ∀ d : C.carrier, d ⟶ d, ∀ {z : C.carrier}
      {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
      (u : ((regularEnd P C).obj z).unmop ≅ ξ) {H : bimodule X ⟶ bimodule X}
      {ζ : twoPt P (bimodule X) ⟶ twoPt P (bimodule X)}
      (_ : (twoLabelFunctor P (bimodule X) (bimodule X)).obj H ≅ ζ)
      (γ : ∀ d, z ⊗ d ≅ d ⊗ z) (b : ∀ n : (bimodule X).carrier, H.toFunctor.obj n ≅ n ⊙ᵣ z)
      (_ : ∀ {n n' : (bimodule X).carrier} (f : n ⟶ n'),
        H.toFunctor.map f ≫ (b n').hom = (b n).hom ≫ f ⊵ᵣ z)
      (_ : ∀ d, δᵣ H.toFunctor inclUnit d ≫ (b inclUnit).hom ⊵ᵣ d ≫
        swapAct inclUnit (γ d).hom = (b (inclUnit ⊙ᵣ d)).hom)
      (i : ∀ g : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X),
        CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ζ)
      (_ : ∀ {g g' : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X)} (φ : g ⟶ g'),
        Bicategory.whiskerLeft ξ φ ≫ (i g').hom = (i g).hom ≫ Bicategory.whiskerRight φ ζ)
      (c : ∀ d, CategoryStruct.comp ξ ((regularEnd P C).obj d).unmop ≅
        CategoryStruct.comp ((regularEnd P C).obj d).unmop ξ)
      (_ : ∀ d, (i (CategoryStruct.comp ((regularEnd P C).obj d).unmop
          ((regularHom P (bimodule X)).obj inclUnit))).hom =
        (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (c d).hom _ ≫
          (Bicategory.associator _ _ _).hom ≫
            Bicategory.whiskerLeft _ (i ((regularHom P (bimodule X)).obj inclUnit)).hom ≫
              (Bicategory.associator _ _ _).inv),
      ∃ θ : z ≅ z, ∀ d, loopBraiding P u d (c d) ≫ θ.hom ▷ d =
        d ◁ θ.hom ≫ (γ d).inv ≫ z ◁ χ d := by
  choose χ hχ using fun d => exists_secondLineator_eq P hX d
  refine ⟨χ, fun {z ξ} u {H ζ} v γ b hb hbδ i hi c hc => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_iso_incl hX (fun n => interchangeEnd P u v b i n)
    (fun f => interchangeEnd_naturality P u v b hb i hi f)
  refine ⟨θ, fun d => ?_⟩
  have hω := hχ d H ⟨_, ⟨b inclUnit ≪≫ (inclActIso X _ z).symm⟩⟩
  have hi' := interchangeEnd_act P hcoh u v b i hi d (c d) (hc d)
  rw [hω] at hi'
  -- moving the lineator through the comparison with the action
  have hswap : (b (inclUnit ⊙ᵣ d)).inv ≫ δᵣ H.toFunctor inclUnit d ≫
      (b inclUnit).hom ⊵ᵣ d = swapAct inclUnit (γ d).inv := by
    rw [Iso.inv_comp_eq, ← hbδ d]
    simp [swapAct]
  have h := congrArg (· ≫ (b inclUnit).hom ⊵ᵣ d) hi'
  simp only [Category.assoc] at h
  rw [MonoidalRightAction.action_exchange, reassoc_of% hswap,
    ← MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    at h
  -- the right ends
  let κ : (incl X).obj (𝟙_ C.carrier ⊗ d) ⟶ (inclUnit : (bimodule X).carrier) ⊙ᵣ d :=
    (inclActIso X (𝟙_ C.carrier) d).hom
  have hn : κ ⊵ᵣ z ≫ (interchangeEnd P u v b i (inclUnit ⊙ᵣ d)).hom =
      ((incl X).obj (𝟙_ C.carrier ⊗ d)) ⊴ᵣ θ.hom ≫ κ ⊵ᵣ z := by
    rw [← hθ]
    exact interchangeEnd_naturality P u v b hb i hi κ
  have hr := congrArg CommaMorphism.right h
  have hn' : 𝟙 (𝟙_ C.carrier ⊗ d) ▷ z ≫ (interchangeEnd P u v b i (inclUnit ⊙ᵣ d)).hom.right =
      (𝟙_ C.carrier ⊗ d) ◁ θ.hom ≫ 𝟙 (𝟙_ C.carrier ⊗ d) ▷ z :=
    congrArg CommaMorphism.right hn
  simp only [id_whiskerRight] at hn'
  replace hn' := ((Category.id_comp _).symm.trans hn').trans (Category.comp_id _)
  have h₀ : (interchangeEnd P u v b i inclUnit).hom.right = 𝟙_ C.carrier ◁ θ.hom :=
    congrArg CommaMorphism.right (hθ (𝟙_ C.carrier))
  change (interchangeEnd P u v b i (inclUnit ⊙ᵣ d)).hom.right ≫
      (α_ _ _ _).hom ≫ 𝟙_ C.carrier ◁ (γ d).inv ≫ (α_ _ _ _).inv ≫
        (𝟙_ C.carrier ⊗ z) ◁ χ d =
    (α_ _ _ _).hom ≫ 𝟙_ C.carrier ◁ loopBraiding P u d (c d) ≫ (α_ _ _ _).inv ≫
      (interchangeEnd P u v b i inclUnit).hom.right ▷ d at hr
  rw [hn', h₀] at hr
  have h' := congrArg (fun t => (λ_ d).inv ▷ z ≫ t ≫ (λ_ z).hom ▷ d) hr.symm
  refine Eq.trans ?_ (h'.trans ?_) <;> monoidal

omit [(regularEnd P C).Monoidal] in
/-- The identity bimodule functor of the arrow module is an identity. -/
theorem nonempty_twoLabel_id :
    Nonempty ((twoLabelFunctor P (bimodule X) (bimodule X)).obj (𝟙 (bimodule X)) ≅
      𝟙 (twoPt P (bimodule X))) :=
  ⟨((twoTransfer P fun _ : Unit => bimodule X).idIso ()).symm⟩

/-- The identity loop commutes by the unit laws. -/
theorem loopBraiding_id (d : C.carrier) :
    loopBraiding P (Functor.Monoidal.εIso (regularEnd P C)).symm.unmop d
        (Bicategory.leftUnitor _ ≪≫ (Bicategory.rightUnitor _).symm) =
      (ρ_ d).hom ≫ (λ_ d).inv := by
  apply (regularEnd P C).map_injective
  rw [loopBraiding, Functor.map_preimage, Functor.map_comp, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_leftUnitor_inv]
  apply MonoidalOpposite.hom_ext
  simp only [unmop_comp, unmop_whiskerLeft, unmop_whiskerRight, unmop_hom_rightUnitor,
    unmop_inv_leftUnitor, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  simp

include hX hcoh in
/-- **The braiding of a loop is its half-braiding.**  The commutation of a loop with the
endomorphisms of the regular module category, read in `C`, is the inverse of its half-braiding up
to an automorphism of the object. -/
theorem exists_iso_loopBraiding_eq {z : C.carrier}
    {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    (u : ((regularEnd P C).obj z).unmop ≅ ξ) {H : bimodule X ⟶ bimodule X}
    {ζ : twoPt P (bimodule X) ⟶ twoPt P (bimodule X)}
    (v : (twoLabelFunctor P (bimodule X) (bimodule X)).obj H ≅ ζ)
    (γ : ∀ d, z ⊗ d ≅ d ⊗ z)
    (hγ : ∀ {d d' : C.carrier} (f : d ⟶ d'), z ◁ f ≫ (γ d').hom = (γ d).hom ≫ f ▷ z)
    (hγ₁ : (γ (𝟙_ C.carrier)).hom = (ρ_ z).hom ≫ (λ_ z).inv)
    (b : ∀ n : (bimodule X).carrier, H.toFunctor.obj n ≅ n ⊙ᵣ z)
    (hb : ∀ {n n' : (bimodule X).carrier} (f : n ⟶ n'),
      H.toFunctor.map f ≫ (b n').hom = (b n).hom ≫ f ⊵ᵣ z)
    (hbδ : ∀ d, δᵣ H.toFunctor inclUnit d ≫ (b inclUnit).hom ⊵ᵣ d ≫
      swapAct inclUnit (γ d).hom = (b (inclUnit ⊙ᵣ d)).hom)
    (i : ∀ g : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X),
      CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ζ)
    (hi : ∀ {g g' : twoPt P (vectRegular C) ⟶ twoPt P (bimodule X)} (φ : g ⟶ g'),
      Bicategory.whiskerLeft ξ φ ≫ (i g').hom = (i g).hom ≫ Bicategory.whiskerRight φ ζ)
    (c : ∀ d, CategoryStruct.comp ξ ((regularEnd P C).obj d).unmop ≅
      CategoryStruct.comp ((regularEnd P C).obj d).unmop ξ)
    (hc : ∀ d, (i (CategoryStruct.comp ((regularEnd P C).obj d).unmop
        ((regularHom P (bimodule X)).obj inclUnit))).hom =
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (c d).hom _ ≫
        (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft _ (i ((regularHom P (bimodule X)).obj inclUnit)).hom ≫
            (Bicategory.associator _ _ _).inv) :
    ∃ θ : z ≅ z, ∀ d, loopBraiding P u d (c d) ≫ θ.hom ▷ d = d ◁ θ.hom ≫ (γ d).inv := by
  obtain ⟨χ, hχ⟩ := exists_iso_loopBraiding P hX hcoh
  obtain ⟨v₁⟩ := nonempty_twoLabel_id P (X := X)
  -- the identity loop determines `χ`
  obtain ⟨θ₁, hθ₁⟩ := hχ (Functor.Monoidal.εIso (regularEnd P C)).symm.unmop v₁
    (fun d => λ_ d ≪≫ (ρ_ d).symm) (fun n => (ρᵣ n).symm)
    (fun f => by
      change f ≫ (ρᵣ _).inv = (ρᵣ _).inv ≫ f ⊵ᵣ _
      rw [Iso.comp_inv_eq, Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
        Iso.inv_hom_id_assoc])
    (fun d => by
      change 𝟙 _ ≫ (ρᵣ inclUnit).inv ⊵ᵣ d ≫ swapAct inclUnit _ = (ρᵣ (inclUnit ⊙ᵣ d)).inv
      simp only [swapAct, Category.id_comp, Iso.trans_hom, Iso.symm_hom,
        MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHom_leftUnitor,
        Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]
      rw [← cancel_mono (ρᵣ (inclUnit ⊙ᵣ d)).hom, Category.assoc,
        ← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHomRight_comp,
        Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id, Iso.inv_hom_id])
    (fun g => Bicategory.leftUnitor g ≪≫ (Bicategory.rightUnitor g).symm)
    (fun φ => by simp)
    (fun _ => Bicategory.leftUnitor _ ≪≫ (Bicategory.rightUnitor _).symm)
    (fun d => by simp)
  obtain ⟨θ, hθ⟩ := hχ u v γ b hb hbδ i hi c hc
  have hχ₁ : ∀ d, χ d = (ρ_ d).inv ≫ d ◁ θ₁.inv ≫ (ρ_ d).hom ≫
      (λ_ d).inv ≫ θ₁.hom ▷ d ≫ (λ_ d).hom := fun d => by
    have h := congrArg (fun t => (ρ_ d).inv ≫ d ◁ θ₁.inv ≫ t ≫ (λ_ d).hom) (hθ₁ d)
    simp only [loopBraiding_id, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      whiskerLeft_inv_hom_assoc, id_whiskerLeft, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc] at h
    exact h.symm
  let S : z ≅ z := (ρ_ z).symm ≪≫ whiskerLeftIso z θ₁.symm ≪≫ ρ_ z
  have hS : S.hom = (λ_ z).inv ≫ θ₁.inv ▷ z ≫ (λ_ z).hom := by
    have h := congrArg (fun t => (ρ_ z).inv ≫ t ≫ (λ_ z).hom) (hγ θ₁.inv)
    simpa [S, hγ₁] using h
  refine ⟨θ ≪≫ S, fun d => ?_⟩
  have hz : ∀ t : d ⟶ d, (γ d).inv ≫ z ◁ t = t ▷ z ≫ (γ d).inv := fun t => by
    rw [Iso.inv_comp_eq, ← reassoc_of% (hγ t), Iso.hom_inv_id, Category.comp_id]
  have e₁ : ((ρ_ d).inv ≫ d ◁ θ₁.inv ≫ (ρ_ d).hom) ▷ z = d ◁ S.hom := by
    rw [hS]
    monoidal
  have e₂ : z ◁ ((λ_ d).inv ≫ θ₁.hom ▷ d ≫ (λ_ d).hom) = S.inv ▷ d := by
    simp only [S, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
    monoidal
  have e : χ d = ((ρ_ d).inv ≫ d ◁ θ₁.inv ≫ (ρ_ d).hom) ≫
      ((λ_ d).inv ≫ θ₁.hom ▷ d ≫ (λ_ d).hom) := by
    simpa using hχ₁ d
  rw [Iso.trans_hom, comp_whiskerRight, reassoc_of% (hθ d), e, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, reassoc_of% (hz _), e₁, e₂, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight,
    Category.comp_id, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end HigherFusion
