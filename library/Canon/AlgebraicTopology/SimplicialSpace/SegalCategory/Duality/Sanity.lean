import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Duality
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe u

open CategoryTheory Opposite Simplicial SimplexCategory SegalCategory

namespace SegalDualitySanity

/-- The 1-morphisms of the nerve of a category `C`, viewed as a Segal 1-category, are the
arrows of `C`. -/
theorem kMorphism_one_nerve (C : Type u) [Category.{u} C] :
    Nonempty (KMorphism 1 (m := 0) ((inclusion 1).obj (nerve C)) ≃ Arrow C) :=
  ⟨ComposableArrows.arrowEquiv⟩

/-- The 2-morphisms of a weak 2-category `B` (a bisimplicial set), included as a Segal
2-category, are the elements of `B_{1,1}`. -/
theorem kMorphism_two_inclusion (B : SimplicialObject SSet.{u}) :
    KMorphism 2 (m := 0) ((inclusion 2).obj B) = (B _⦋1⦌) _⦋1⦌ :=
  rfl

/-- In `τ≤1 X`, two 1-morphisms of `X` joined by a 2-morphism (an edge of `X₁`) are identified. -/
theorem truncation_one_identifies (X : SimplicialObject SSet.{u}) (e : (X _⦋1⦌) _⦋1⦌) :
    @Eq (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌)).obj ((truncation 1).obj X))
      (SSet.π₀.mk ((X _⦋1⦌).δ 1 e)) (SSet.π₀.mk ((X _⦋1⦌).δ 0 e)) :=
  SSet.π₀.sound (SSet.Edge.mk' e)

/-- The inclusion of a weak 1-category `B` is levelwise discrete: its space of `p`-simplices has
`q`-simplices `B_p` for every `q`. -/
theorem inclusion_one_levels (B : SSet.{u}) (p q : ℕ) :
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋q⦌)).obj
      (((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋p⦌)).obj ((inclusion 1).obj B)) =
      B _⦋p⦌ :=
  rfl

/-- `τ≤0 ∘ inclusion 0 ≅ 𝟭`: the path components of the constant simplicial set on `S` are `S`. -/
theorem truncation_inclusion_zero (S : Type u) :
    Nonempty ((truncation 0).obj ((inclusion 0).obj S) ≃ S) :=
  ⟨{ toFun := SSet.π₀.lift (X := (inclusion.{u} 0).obj S) id
        (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
     invFun := SSet.π₀.mk (X := (inclusion.{u} 0).obj S)
     left_inv := fun z => by
       obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
       rfl
     right_inv := fun _ => rfl }⟩

/-- The comparison `iterated B n ≌ NFoldSimplicialObject n B` commutes with level evaluation: for
`X : iterated B (n + 1)`, the level `p` restriction of its image is the image of `X _⦋p⦌`. -/
theorem iteratedEquivalence_level (B : Cat.{u, u + 1}) (n : ℕ)
    (X : SimplicialObject (SimplicialObject.iterated B n)) (p : ℕ) :
    Nonempty (NFoldSimplicialObject.level
        ((SimplicialObject.iteratedEquivalence B (n + 1)).functor.obj X) p ≅
      (SimplicialObject.iteratedEquivalence B n).functor.obj (X _⦋p⦌)) :=
  ⟨((SimplicialObject.iteratedEquivalence B n).counitIso.app _).symm ≪≫
    (SimplicialObject.iteratedEquivalence B n).functor.mapIso
      (((SimplicialObject.iteratedEquivalence B (n + 1)).unitIso.app X).symm.app (op ⦋p⦌))⟩

/-- In `h₂X` (`X` a Segal 2-category), 2-morphisms joined by a 3-morphism are identified. -/
theorem homotopyBisimplicial_identifies (X : SimplicialObject (SimplicialObject SSet.{u}))
    (p q : ℕ) (e : ((X _⦋p⦌) _⦋q⦌) _⦋1⦌) :
    @Eq ((((homotopyBisimplicial 0).obj X) _⦋p⦌) _⦋q⦌)
      (SSet.π₀.mk (((X _⦋p⦌) _⦋q⦌).δ 1 e)) (SSet.π₀.mk (((X _⦋p⦌) _⦋q⦌).δ 0 e)) :=
  SSet.π₀.sound (SSet.Edge.mk' e)

/-- For a Segal 3-category `X`, `(h₂X)_{p,q}` is the set of isomorphism classes of objects of the
homotopy category of the Segal category `X_{p,q}` (not its connected components). -/
theorem homotopyBisimplicial_one_isoClasses
    (X : SimplicialObject (SimplicialObject (SimplicialObject SSet.{u}))) (p q : ℕ) :
    (((homotopyBisimplicial 1).obj X) _⦋p⦌) _⦋q⦌ = Quotient (isIsomorphicSetoid
      (SSet.hoFunctor.obj (((SimplicialObject.whiskering _ _).obj SSet.π₀Functor).obj
        ((X _⦋p⦌) _⦋q⦌)))) :=
  rfl

/-- The one-object bicategory with trivial hom-categories, on the objects of the constant
bisimplicial set on a point. -/
abbrev pointBicategory : Bicategory.{u, u}
    (Obj ((SimplicialObject.const SSet.{u}).obj
      ((SimplicialObject.const (Type u)).obj PUnit))) where
  Hom _ _ := Discrete PUnit.{u + 1}
  id _ := ⟨⟨⟩⟩
  comp _ _ := ⟨⟨⟩⟩
  whiskerLeft _ _ _ _ := 𝟙 _
  whiskerRight _ _ := 𝟙 _
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Existence: the constant bisimplicial set on a point has a homotopy bicategory. -/
theorem homotopyBicategory_nonempty_point :
    Nonempty (HomotopyBicategory
      ((SimplicialObject.const SSet.{u}).obj ((SimplicialObject.const (Type u)).obj PUnit))) := by
  let T := (SimplicialObject.const SSet.{u}).obj ((SimplicialObject.const (Type u)).obj PUnit)
  have : Unique (((SSet.truncation 2).obj (T _⦋1⦌)) _⦋0⦌₂) :=
    { default := PUnit.unit, uniq := fun _ => rfl }
  have : Subsingleton (((SSet.truncation 2).obj (T _⦋1⦌)) _⦋1⦌₂) := ⟨fun _ _ => rfl⟩
  have hobj (a b : Obj T) (x y : (homProp T a b).FullSubcategory) : x = y :=
    ObjectProperty.FullSubcategory.ext
      (Subsingleton.elim (α := ((SSet.truncation 2).obj (T _⦋1⦌)).HomotopyCategory) _ _)
  have hhom (a b : Obj T) (x y : (homProp T a b).FullSubcategory) (f g : x ⟶ y) : f = g :=
    ObjectProperty.hom_ext _ ((SSet.Truncated.HomotopyCategory.subsingleton_hom
      ((SSet.truncation 2).obj (T _⦋1⦌)) x.obj y.obj).elim _ _)
  exact ⟨@HomotopyBicategory.mk T pointBicategory
    (fun a b =>
      { functor := (Functor.const _).obj ⟨(SSet.hoFunctor.obj.equiv _).symm PUnit.unit, rfl, rfl⟩
        inverse := (Functor.const _).obj ⟨PUnit.unit⟩
        unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
        counitIso := NatIso.ofComponents (fun y => eqToIso (hobj a b _ y))
          (fun _ => hhom a b _ _ _ _)
        functor_unitIso_comp _ := hhom a b _ _ _ _ })
    (fun _ _ _ => Iso.refl _)
    (fun _ _ _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
    (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)⟩

/-- A 1-cell isomorphic to an identity is a left and a right adjoint. -/
theorem isLeftAdjoint_and_isRightAdjoint_of_iso_id {B : Type u} [Bicategory.{u, u} B] {a : B}
    {f : a ⟶ a} (e : f ≅ 𝟙 a) : Bicategory.IsLeftAdjoint f ∧ Bicategory.IsRightAdjoint f := by
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit (f := f) (g := 𝟙 a)
    (e.symm ≪≫ (Bicategory.rightUnitor f).symm) (Bicategory.leftUnitor f ≪≫ e)
  let E' := Bicategory.Equivalence.mkOfAdjointifyCounit (f := 𝟙 a) (g := f)
    (e.symm ≪≫ (Bicategory.leftUnitor f).symm) (Bicategory.rightUnitor f ≪≫ e)
  exact ⟨Bicategory.IsLeftAdjoint.mk
      ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩,
    Bicategory.IsRightAdjoint.mk
      ⟨E'.unit.hom, E'.counit.hom, E'.left_triangle_hom, E'.right_triangle_hom⟩⟩

variable (T : SimplicialObject SSet.{u})

/-- In a homotopy bicategory the 1-cell of a degenerate edge `s₀ a` is a left and a right adjoint
(it is an identity up to isomorphism). -/
theorem HomotopyBicategory.isAdjoint_oneCell_degenerate (H : HomotopyBicategory T) (a : Obj T) :
    letI := H.bicat
    Bicategory.IsLeftAdjoint (H.oneCell ((T.σ 0).app (op ⦋0⦌) a)) ∧
      Bicategory.IsRightAdjoint (H.oneCell ((T.σ 0).app (op ⦋0⦌) a)) := by
  let _ := H.bicat
  have key : ∀ (b c : Obj T) (hb : b = a) (hc : c = a) (x : (homProp T b c).FullSubcategory),
      SSet.hoFunctor.obj.equiv _ x.obj = (T.σ 0).app (op ⦋0⦌) a →
      Bicategory.IsLeftAdjoint ((H.homEquiv b c).inverse.obj x) ∧
        Bicategory.IsRightAdjoint ((H.homEquiv b c).inverse.obj x) := by
    intro b c hb hc x hx
    subst hb hc
    exact isLeftAdjoint_and_isRightAdjoint_of_iso_id (H.idIso _ x hx)
  refine key _ _ ?_ ?_ _ (Equiv.apply_symm_apply _ _)
  · change ((T.σ 0 ≫ T.δ 1).app (op ⦋0⦌)) a = a
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, SimplicialObject.δ_comp_σ_succ]
    rfl
  · change ((T.σ 0 ≫ T.δ 0).app (op ⦋0⦌)) a = a
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, SimplicialObject.δ_comp_σ_self]
    rfl

/-- In a homotopy bicategory, a 2-simplex `σ` over `(a, a, b)` whose edge `d₂ σ` is degenerate has
isomorphic edges `d₀ σ ≅ d₁ σ` in `hT(a, b)` (`s₀ a ≫ d₀ σ ≅ d₁ σ` and `s₀ a ≅ 𝟙 a`). -/
theorem HomotopyBicategory.edge_iso_of_degenerate (H : HomotopyBicategory T) (a b : Obj T)
    (σ : (triProp T a a b).FullSubcategory)
    (hσ : SSet.hoFunctor.obj.equiv _ ((edge₀₁ T a a b).obj σ).obj = (T.σ 0).app (op ⦋0⦌) a) :
    Nonempty ((edge₁₂ T a a b).obj σ ≅ (edge₀₂ T a a b).obj σ) := by
  let _ := H.bicat
  let i : (H.homEquiv a b).inverse.obj ((edge₁₂ T a a b).obj σ) ≅
      (H.homEquiv a b).inverse.obj ((edge₀₂ T a a b).obj σ) :=
    (Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso (H.idIso a _ hσ).symm _ ≪≫ (H.compIso a a b).app σ
  exact ⟨(H.homEquiv a b).counitIso.symm.app _ ≪≫ (H.homEquiv a b).functor.mapIso i ≪≫
    (H.homEquiv a b).counitIso.app _⟩

/-- Degenerate case: `h₂⁽⁰⁾X` is a homotopy bicategory of `h₂X`. -/
theorem kthLevelBicategory_zero {m : ℕ} (X : Precat.{u} (m + 2)) :
    KthLevelBicategory 0 (m := m) X = HomotopyBicategory ((homotopyBisimplicial m).obj X) :=
  rfl

/-- The objects of `h₂⁽¹⁾X` (`X` a Segal 3-category) are the classes of 1-morphisms of `X`: the
path components of the space `X_{1,0,0}`. -/
theorem kthLevel_one_objects
    (X : SimplicialObject (SimplicialObject (SimplicialObject SSet.{u}))) :
    Obj ((iterHom 1 ⋙ homotopyBisimplicial 0).obj X) = SSet.π₀ (((X _⦋1⦌) _⦋0⦌) _⦋0⦌) :=
  rfl

/-- The morphisms tested for dualizability at level `k` are the `(k+1)`-morphisms of `X`: the
1-morphisms of a Segal `(m + 1)`-category `Z` are its `KMorphism 1`. -/
theorem oneMorphism_eq_kMorphism {m : ℕ} (Z : Precat.{u} (m + 1)) :
    OneMorphism Z = KMorphism 1 Z :=
  rfl

/-- A left dualizable `(k+1)`-morphism `f` carries the data of Def. 6.1: a dual `g`,
`ev : f ∘ g ⇒ 1`, `coev : 1 ⇒ g ∘ f` satisfying both zigzag identities. -/
theorem IsLeftDualizable.exists_dual {k m : ℕ} {X : Precat.{u} (m + 2 + k)}
    (H : KthLevelBicategory k X) (f : OneMorphism ((iterHom k).obj X))
    (hf : IsLeftDualizable H f) :
    letI := H.bicat
    ∃ (g : _ ⟶ _) (ev : g ≫ KthLevelBicategory.cell H f ⟶ 𝟙 _)
      (coev : 𝟙 _ ⟶ KthLevelBicategory.cell H f ≫ g),
      Bicategory.leftZigzag coev ev =
          (Bicategory.leftUnitor _).hom ≫ (Bicategory.rightUnitor _).inv ∧
        Bicategory.rightZigzag coev ev =
          (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv := by
  let _ := H.bicat
  obtain ⟨⟨⟨g, adj⟩⟩⟩ := hf
  exact ⟨g, adj.counit, adj.unit, adj.left_triangle, adj.right_triangle⟩

/-- A right dualizable `(k+1)`-morphism `g` is the dual in Def. 6.1 of some `f`: `ev : f ∘ g ⇒ 1`,
`coev : 1 ⇒ g ∘ f` satisfying both zigzag identities. -/
theorem IsRightDualizable.exists_dual {k m : ℕ} {X : Precat.{u} (m + 2 + k)}
    (H : KthLevelBicategory k X) (g : OneMorphism ((iterHom k).obj X))
    (hg : IsRightDualizable H g) :
    letI := H.bicat
    ∃ (f : _ ⟶ _) (ev : KthLevelBicategory.cell H g ≫ f ⟶ 𝟙 _)
      (coev : 𝟙 _ ⟶ f ≫ KthLevelBicategory.cell H g),
      Bicategory.leftZigzag coev ev =
          (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv ∧
        Bicategory.rightZigzag coev ev =
          (Bicategory.rightUnitor _).hom ≫ (Bicategory.leftUnitor _).inv := by
  let _ := H.bicat
  obtain ⟨⟨⟨f, adj⟩⟩⟩ := hg
  exact ⟨f, adj.counit, adj.unit, adj.left_triangle, adj.right_triangle⟩

/-- Degenerate case of Def. 7.4 (`m = 0`): the degeneracy `s₀ v` of a `k`-morphism `v` is a left
and a right dualizable `(k+1)`-morphism, for every choice of `h₂⁽ᵏ⁾X`. -/
theorem isDualizable_degenerate {k : ℕ} {X : Precat.{u} (0 + 2 + k)}
    (H : KthLevelBicategory k X) (v : KMorphism k (m := 0 + 2) X) :
    IsLeftDualizable H ((objects 1).map
        (((iterHom k).obj X : SimplicialObject (Precat.{u} 1)).σ 0) v) ∧
      IsRightDualizable H ((objects 1).map
        (((iterHom k).obj X : SimplicialObject (Precat.{u} 1)).σ 0) v) :=
  HomotopyBicategory.isAdjoint_oneCell_degenerate _ H (toπ₀ 0 _ v)

/-- The identity 1-morphism `1_a` is right dualizable, with dual `1_a`. -/
theorem isRightAdjoint_id {B : Type u} [Bicategory.{u, u} B] (a : B) :
    Bicategory.IsRightAdjoint (𝟙 a) ∧ Nonempty (Bicategory.Adjunction (𝟙 a) (𝟙 a)) :=
  ⟨Bicategory.IsRightAdjoint.mk (Bicategory.Adjunction.id a), ⟨Bicategory.Adjunction.id a⟩⟩

/-- Def. 6.1 data in a bicategory, `ev : g ≫ f ⟶ 𝟙 b` and `coev : 𝟙 a ⟶ f ≫ g` with both zigzag
identities, make `g` right dualizable. -/
theorem isRightAdjoint_of_ev_coev {B : Type u} [Bicategory.{u, u} B] {a b : B} (f : a ⟶ b)
    (g : b ⟶ a) (ev : g ≫ f ⟶ 𝟙 b) (coev : 𝟙 a ⟶ f ≫ g)
    (h₁ : Bicategory.leftZigzag coev ev =
      (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv)
    (h₂ : Bicategory.rightZigzag coev ev =
      (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv) :
    Bicategory.IsRightAdjoint g :=
  Bicategory.IsRightAdjoint.mk ⟨coev, ev, h₁, h₂⟩

/-- Agreement: Mathlib's `Bicategory.IsRightAdjoint g` is exactly the mirror of Def. 6.1,
right dualizability of `g : b ⟶ a`: some `f : a ⟶ b` with `ev : g ≫ f ⟶ 𝟙 b`,
`coev : 𝟙 a ⟶ f ≫ g` and both zigzag identities.
Catalogue: qt-def-right-dualizable-1-morphism-in-a-bicategory. -/
theorem isRightAdjoint_iff_ev_coev {B : Type u} [Bicategory.{u, u} B] {a b : B} (g : b ⟶ a) :
    Bicategory.IsRightAdjoint g ↔
      ∃ (f : a ⟶ b) (ev : g ≫ f ⟶ 𝟙 b) (coev : 𝟙 a ⟶ f ≫ g),
        Bicategory.leftZigzag coev ev =
            (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv ∧
          Bicategory.rightZigzag coev ev =
            (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv := by
  constructor
  · rintro ⟨⟨⟨f, adj⟩⟩⟩
    exact ⟨f, adj.counit, adj.unit, adj.left_triangle, adj.right_triangle⟩
  · rintro ⟨f, ev, coev, h₁, h₂⟩
    exact isRightAdjoint_of_ev_coev f g ev coev h₁ h₂

open MonoidalCategory in
/-- Agreement: Mathlib's `Xᘁ = HasRightDual.rightDual X` is the source's right dual `X*`:
it carries `ev : X* ⊗ X ⟶ 𝟙` and `coev : 𝟙 ⟶ X ⊗ X*` satisfying both zigzag identities, and every
object `Y` carrying such data is isomorphic to it (the right dual is unique up to isomorphism).
Catalogue: qt-not-right-dual-notation-x. -/
theorem rightDual_agreement {C : Type u} [Category.{u} C] [MonoidalCategory C] (X : C)
    [HasRightDual X] :
    (∃ (ev : HasRightDual.rightDual X ⊗ X ⟶ 𝟙_ C)
        (coev : 𝟙_ C ⟶ X ⊗ HasRightDual.rightDual X),
      HasRightDual.rightDual X ◁ coev ≫ (α_ _ _ _).inv ≫ ev ▷ HasRightDual.rightDual X =
          (ρ_ _).hom ≫ (λ_ _).inv ∧
        coev ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ev = (λ_ X).hom ≫ (ρ_ X).inv) ∧
      ∀ (Y : C) (ev : Y ⊗ X ⟶ 𝟙_ C) (coev : 𝟙_ C ⟶ X ⊗ Y),
        Y ◁ coev ≫ (α_ _ _ _).inv ≫ ev ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv →
        coev ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ev = (λ_ X).hom ≫ (ρ_ X).inv →
        Nonempty (Y ≅ HasRightDual.rightDual X) :=
  ⟨⟨ExactPairing.evaluation X _, ExactPairing.coevaluation X _,
      ExactPairing.coevaluation_evaluation X _, ExactPairing.evaluation_coevaluation X _⟩,
    fun _ ev coev h₁ h₂ => ⟨rightDualIso ⟨coev, ev, h₁, h₂⟩ HasRightDual.exact⟩⟩

/-- The constant bisimplicial set on `S`: in both simplicial directions the nerve of the discrete
category on `S`. -/
abbrev constSpace (S : Type u) : SimplicialObject SSet.{u} :=
  (SimplicialObject.const SSet.{u}).obj ((SimplicialObject.const (Type u)).obj S)

/-- The 2-truncation of `(constSpace S)₁`, the constant simplicial set on `S`. -/
abbrev constTr (S : Type u) : SSet.Truncated.{u} 2 :=
  (SSet.truncation 2).obj (constSpace S _⦋1⦌)

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Every edge of the constant simplicial set is degenerate: the morphism it induces in the
homotopy category is an `eqToHom`. -/
theorem const_homMk_eq {S : Type u} {x y : (constTr S) _⦋0⦌₂}
    (e : SSet.Truncated.Edge (X := constTr S) x y)
    (h : SSet.Truncated.HomotopyCategory.mk (V := constTr S) x = .mk y) :
    SSet.Truncated.HomotopyCategory.homMk e = eqToHom h := by
  obtain rfl : x = y := e.src_eq.symm.trans e.tgt_eq
  obtain rfl : e = SSet.Truncated.Edge.id _ := SSet.Truncated.Edge.ext e.src_eq
  exact (SSet.Truncated.HomotopyCategory.homMk_id x).trans (eqToHom_refl _ h).symm

/-- The morphisms of the homotopy category of the constant simplicial set on `S` that are
`eqToHom`s. -/
abbrev eqToHomProp (S : Type u) : MorphismProperty (constTr S).HomotopyCategory :=
  fun _ _ f => ∃ h, f = eqToHom h

instance eqToHomProp_isMultiplicative (S : Type u) : (eqToHomProp S).IsMultiplicative where
  id_mem p := ⟨rfl, (eqToHom_refl p rfl).symm⟩
  comp_mem f g hf hg := by
    obtain ⟨h₁, rfl⟩ := hf
    obtain ⟨h₂, rfl⟩ := hg
    exact ⟨h₁.trans h₂, eqToHom_trans h₁ h₂⟩

/-- Every morphism of the homotopy category of the constant simplicial set on `S` is an
`eqToHom`: the category is thin, with no morphisms between distinct objects. -/
theorem const_hom_eq_eqToHom (S : Type u) {p q : (constTr S).HomotopyCategory} (f : p ⟶ q) :
    ∃ h : p = q, f = eqToHom h := by
  have hW : eqToHomProp S = ⊤ :=
    SSet.Truncated.HomotopyCategory.morphismProperty_eq_top fun e =>
      ⟨congrArg SSet.Truncated.HomotopyCategory.mk (e.src_eq.symm.trans e.tgt_eq),
        const_homMk_eq e _⟩
  exact hW.symm.le f (by simp)

/-- The homotopy category of the constant simplicial set on `S` is thin. -/
theorem const_hom_subsingleton (S : Type u) (p q : (constTr S).HomotopyCategory) :
    Subsingleton (p ⟶ q) :=
  ⟨fun f g => by
    obtain ⟨h₁, rfl⟩ := const_hom_eq_eqToHom S f
    obtain ⟨h₂, rfl⟩ := const_hom_eq_eqToHom S g
    rfl⟩

/-- Any two objects of a discrete category on a proposition coincide. -/
theorem discreteProp_eq {p : Prop} (X Y : Discrete (ULift.{u} (PLift p))) : X = Y := by
  obtain ⟨⟨⟨_⟩⟩⟩ := X
  obtain ⟨⟨⟨_⟩⟩⟩ := Y
  rfl

/-- Any two parallel morphisms of a discrete category on a proposition coincide. -/
theorem discreteProp_hom_eq {p : Prop} {X Y : Discrete (ULift.{u} (PLift p))} (f g : X ⟶ Y) :
    f = g :=
  Subsingleton.elim _ _

variable (S : Type u)

/-- The objects of `h₂` of the constant bisimplicial set on `S` are those of `S`; this holds by
definition. -/
theorem obj_constSpace : Obj (constSpace S) = S :=
  rfl

/-- Any two objects of `hT(a, b)` coincide: both lie over the vertex `a` (source and target of
every vertex of `(constSpace S)₁` agree). -/
theorem homProp_obj_eq (a b : Obj (constSpace S))
    (x y : (homProp (constSpace S) a b).FullSubcategory) : x = y :=
  ObjectProperty.FullSubcategory.ext
    ((SSet.hoFunctor.obj.equiv _).injective (x.property.1.trans y.property.1.symm))

/-- `hT(a, b)` is thin. -/
theorem homProp_hom_eq (a b : Obj (constSpace S))
    {x y : (homProp (constSpace S) a b).FullSubcategory} (f g : x ⟶ y) : f = g :=
  ObjectProperty.hom_ext _ ((const_hom_subsingleton S x.obj y.obj).elim _ _)

/-- `hT(a, a)` is nonempty: the vertex `a` of `(constSpace S)₁ = S` lies over `(a, a)`. -/
theorem nonempty_homProp_diag (a : Obj (constSpace S)) :
    Nonempty (homProp (constSpace S) a a).FullSubcategory :=
  ⟨⟨(SSet.hoFunctor.obj.equiv _).symm a,
    congrArg (src (constSpace S)) (Equiv.apply_symm_apply (SSet.hoFunctor.obj.equiv _) a),
    congrArg (tgt (constSpace S)) (Equiv.apply_symm_apply (SSet.hoFunctor.obj.equiv _) a)⟩⟩

/-- The locally discrete bicategory on the objects of `constSpace S`: one 1-cell `a ⟶ b` when
`a = b`, none otherwise, identity 2-cells only — `h₂` of the discrete category on `S`. -/
abbrev discreteBicategory : Bicategory.{u, u} (Obj (constSpace S)) where
  Hom a b := Discrete (ULift.{u} (PLift (a = b)))
  id _ := ⟨⟨⟨rfl⟩⟩⟩
  comp f g := ⟨⟨⟨f.as.down.down.trans g.as.down.down⟩⟩⟩
  whiskerLeft _ _ _ _ := 𝟙 _
  whiskerRight _ _ := 𝟙 _
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

/-- The homotopy bicategory of the constant bisimplicial set on `S`: the locally discrete
bicategory on `S`, whose hom-category `a ⟶ b` is equivalent to the thin full subcategory
`hT(a, b)` (a point when `a = b`, empty otherwise); composition, associator and unitors are the
identities, so every coherence equation holds in a thin hom-category. -/
def constHomotopyBicategory : HomotopyBicategory (constSpace S) :=
  @HomotopyBicategory.mk (constSpace S) (discreteBicategory S)
    (fun a b =>
      { functor := Discrete.functor fun p =>
          ⟨(SSet.hoFunctor.obj.equiv _).symm a,
            congrArg (src (constSpace S))
              (Equiv.apply_symm_apply (SSet.hoFunctor.obj.equiv _) a),
            (congrArg (tgt (constSpace S))
              (Equiv.apply_symm_apply (SSet.hoFunctor.obj.equiv _) a)).trans p.down.down⟩
        inverse :=
          { obj := fun x => ⟨⟨⟨x.property.1.symm.trans x.property.2⟩⟩⟩
            map := fun _ => 𝟙 _ }
        unitIso := NatIso.ofComponents (fun _ => eqToIso (discreteProp_eq _ _))
          (fun _ => discreteProp_hom_eq _ _)
        counitIso := NatIso.ofComponents (fun y => eqToIso (homProp_obj_eq S a b _ y))
          (fun _ => homProp_hom_eq S a b _ _)
        functor_unitIso_comp _ := homProp_hom_eq S a b _ _ })
    (fun _ _ _ => eqToIso (discreteProp_eq _ _))
    (fun _ _ _ => NatIso.ofComponents (fun _ => eqToIso (discreteProp_eq _ _))
      (fun _ => discreteProp_hom_eq _ _))
    (fun _ _ _ _ _ _ _ _ _ => discreteProp_hom_eq _ _)
    (fun _ _ _ _ _ => discreteProp_hom_eq _ _)
    (fun _ _ _ _ _ => discreteProp_hom_eq _ _)

/-- The homotopy bicategory of the constant bisimplicial set on two objects. In both directions it
is the nerve of the discrete two-object category, and its `h₂` is the locally discrete bicategory
on two objects (p. 21, the construction preceding §7.1; the source's own Example 7.2, `h₂ Cat₃`,
is not constructible today). -/
def twoHomotopyBicategory : HomotopyBicategory (constSpace (ULift.{u} Bool)) :=
  constHomotopyBicategory _

/-- The model has two distinct objects — it is not the point. -/
theorem twoHomotopyBicategory_two_objects :
    (ULift.up true : Obj (constSpace (ULift.{u} Bool))) ≠ ULift.up false :=
  fun h => absurd (congrArg ULift.down h) (by decide)

/-- `hT(a, b)` is empty for the two distinct objects — there is no 1-cell `true ⟶ false`,
as in the discrete category on two objects. -/
theorem isEmpty_homProp_true_false :
    IsEmpty (homProp (constSpace (ULift.{u} Bool)) (ULift.up true)
      (ULift.up false)).FullSubcategory :=
  ⟨fun x => absurd (congrArg ULift.down (x.property.1.symm.trans x.property.2)) (by decide)⟩

/-- In the model, the 1-cell of the degenerate edge `s₀ a` is a left and a right adjoint
(the identity of the locally discrete bicategory). -/
theorem twoHomotopyBicategory_isAdjoint_oneCell (a : Obj (constSpace (ULift.{u} Bool))) :
    letI := twoHomotopyBicategory.bicat
    Bicategory.IsLeftAdjoint
        (twoHomotopyBicategory.oneCell (((constSpace (ULift.{u} Bool)).σ 0).app (op ⦋0⦌) a)) ∧
      Bicategory.IsRightAdjoint
        (twoHomotopyBicategory.oneCell (((constSpace (ULift.{u} Bool)).σ 0).app (op ⦋0⦌) a)) :=
  HomotopyBicategory.isAdjoint_oneCell_degenerate _ twoHomotopyBicategory a

end SegalDualitySanity
