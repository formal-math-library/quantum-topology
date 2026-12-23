import Canon.CategoryTheory.Monoidal.Fusion.InternalHom
import Mathlib.CategoryTheory.Adjunction.Unique


universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

section Adjunctions

variable {f : x ⟶ y}

def Adjunction.postcompAdjunction {fR : y ⟶ x} (adj : Bicategory.Adjunction f fR) (z : B) :
    postcomp z f ⊣ postcomp z fR where
  unit :=
    { app g := (ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ _ _ _).inv
      naturality g g' φ := by
        show φ ≫ (ρ_ g').inv ≫ g' ◁ adj.unit ≫ (α_ _ _ _).inv =
          ((ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ _ _ _).inv) ≫ φ ▷ f ▷ fR
        simp only [Category.assoc, ← associator_inv_naturality_left, whisker_exchange_assoc,
          rightUnitor_inv_naturality_assoc] }
  counit :=
    { app h := (α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom
      naturality h h' φ := by
        show (φ ▷ fR) ▷ f ≫ (α_ _ _ _).hom ≫ h' ◁ adj.counit ≫ (ρ_ h').hom =
          ((α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom) ≫ φ
        simp only [Category.assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, rightUnitor_naturality] }
  left_triangle_components g := by
    show ((ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ _ _ _).inv) ▷ f ≫ (α_ _ _ _).hom ≫
      (g ≫ f) ◁ adj.counit ≫ (ρ_ (g ≫ f)).hom = 𝟙 _
    calc _ = (ρ_ g).inv ▷ f ≫ (α_ g (𝟙 _) f).hom ≫ g ◁ leftZigzag adj.unit adj.counit ≫
          (α_ g f (𝟙 _)).inv ≫ (ρ_ (g ≫ f)).hom := by
            simp only [leftZigzag]; bicategory
      _ = (ρ_ g).inv ▷ f ≫ (α_ g (𝟙 _) f).hom ≫ g ◁ ((λ_ _).hom ≫ (ρ_ _).inv) ≫
          (α_ g f (𝟙 _)).inv ≫ (ρ_ (g ≫ f)).hom := by rw [adj.left_triangle]
      _ = _ := by bicategory
  right_triangle_components h := by
    show ((ρ_ (h ≫ fR)).inv ≫ (h ≫ fR) ◁ adj.unit ≫ (α_ _ _ _).inv) ≫
      ((α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom) ▷ fR = 𝟙 _
    calc _ = (ρ_ (h ≫ fR)).inv ≫ (α_ h fR (𝟙 _)).hom ≫ h ◁ rightZigzag adj.unit adj.counit ≫
          (α_ h (𝟙 _) fR).inv ≫ (ρ_ h).hom ▷ fR := by
            simp only [rightZigzag]; bicategory
      _ = (ρ_ (h ≫ fR)).inv ≫ (α_ h fR (𝟙 _)).hom ≫ h ◁ ((ρ_ _).hom ≫ (λ_ _).inv) ≫
          (α_ h (𝟙 _) fR).inv ≫ (ρ_ h).hom ▷ fR := by rw [adj.right_triangle]
      _ = _ := by bicategory

def Adjunction.precompAdjunction {fL : y ⟶ x} (adj : Bicategory.Adjunction fL f) (w : B) :
    precomp w f ⊣ precomp w fL where
  unit :=
    { app g := (λ_ g).inv ≫ adj.unit ▷ g ≫ (α_ _ _ _).hom
      naturality g g' φ := by
        show φ ≫ (λ_ g').inv ≫ adj.unit ▷ g' ≫ (α_ _ _ _).hom =
          ((λ_ g).inv ≫ adj.unit ▷ g ≫ (α_ _ _ _).hom) ≫ fL ◁ f ◁ φ
        simp only [Category.assoc, ← associator_naturality_right, ← whisker_exchange_assoc,
          leftUnitor_inv_naturality_assoc] }
  counit :=
    { app h := (α_ _ _ _).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom
      naturality h h' φ := by
        show f ◁ fL ◁ φ ≫ (α_ _ _ _).inv ≫ adj.counit ▷ h' ≫ (λ_ h').hom =
          ((α_ _ _ _).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom) ≫ φ
        simp only [Category.assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, leftUnitor_naturality] }
  left_triangle_components g := by
    show f ◁ ((λ_ g).inv ≫ adj.unit ▷ g ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      adj.counit ▷ (f ≫ g) ≫ (λ_ (f ≫ g)).hom = 𝟙 _
    calc _ = (f ◁ (λ_ g).inv ≫ (α_ f (𝟙 _) g).inv) ≫ rightZigzag adj.unit adj.counit ▷ g ≫
          (α_ (𝟙 _) f g).hom ≫ (λ_ (f ≫ g)).hom := by
            simp only [rightZigzag]; bicategory
      _ = (f ◁ (λ_ g).inv ≫ (α_ f (𝟙 _) g).inv) ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ▷ g ≫
          (α_ (𝟙 _) f g).hom ≫ (λ_ (f ≫ g)).hom := by rw [adj.right_triangle]
      _ = _ := by bicategory
  right_triangle_components h := by
    show ((λ_ (fL ≫ h)).inv ≫ adj.unit ▷ (fL ≫ h) ≫ (α_ _ _ _).hom) ≫
      fL ◁ ((α_ _ _ _).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom) = 𝟙 _
    calc _ = (λ_ (fL ≫ h)).inv ≫ (α_ (𝟙 _) fL h).inv ≫ leftZigzag adj.unit adj.counit ▷ h ≫
          (α_ fL (𝟙 _) h).hom ≫ fL ◁ (λ_ h).hom := by
            simp only [leftZigzag]; bicategory
      _ = (λ_ (fL ≫ h)).inv ≫ (α_ (𝟙 _) fL h).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) ▷ h ≫
          (α_ fL (𝟙 _) h).hom ≫ fL ◁ (λ_ h).hom := by rw [adj.left_triangle]
      _ = _ := by bicategory

theorem Adjunction.isLeftAdjoint_postcomp {fR : y ⟶ x} (adj : Bicategory.Adjunction f fR)
    (z : B) : (postcomp z f).IsLeftAdjoint :=
  ⟨_, ⟨adj.postcompAdjunction z⟩⟩

theorem Adjunction.isLeftAdjoint_precomp {fL : y ⟶ x} (adj : Bicategory.Adjunction fL f)
    (w : B) : (precomp w f).IsLeftAdjoint :=
  ⟨_, ⟨adj.precompAdjunction w⟩⟩

end Adjunctions

section RightEnd

variable {f : x ⟶ y} {fR : y ⟶ x}

abbrev printedRightInternalEnd (adj : Bicategory.Adjunction f fR) : Mon (x ⟶ x) :=
  { X := f ≫ fR, mon := adj.monObjCompRight }

variable [(postcomp x f).IsLeftAdjoint]

noncomputable def rightInternalEnd.isoComp (adj : Bicategory.Adjunction f fR) :
    (rightInternalEnd f).X ≅ f ≫ fR :=
  ((CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)).rightAdjointUniq
    (adj.postcompAdjunction x)).app f

theorem rightInternalEnd.isoComp_hom_ev (adj : Bicategory.Adjunction f fR) :
    (rightInternalEnd.isoComp adj).hom ▷ f ≫ (α_ f fR f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom =
      rightInternalEnd.ev f :=
  CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit
    (CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)) (adj.postcompAdjunction x) f

theorem rightInternalEnd.one_comp_isoComp_hom (adj : Bicategory.Adjunction f fR) :
    MonObj.one ≫ (rightInternalEnd.isoComp adj).hom = adj.unit := by
  let A1 := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)
  let A2 := adj.postcompAdjunction x
  let ev : (rightInternalEnd f).X ≫ f ⟶ f := A1.counit.app f
  let c2 : (f ≫ fR) ≫ f ⟶ f := A2.counit.app f
  let e : (rightInternalEnd f).X ≅ f ≫ fR := rightInternalEnd.isoComp adj
  have ext {a : x ⟶ x} {g₁ g₂ : a ⟶ f ≫ fR} (h : g₁ ▷ f ≫ c2 = g₂ ▷ f ≫ c2) : g₁ = g₂ :=
    (A2.homEquiv a f).symm.injective (by
      erw [CategoryTheory.Adjunction.homEquiv_counit, CategoryTheory.Adjunction.homEquiv_counit]
      exact h)
  have tr {a : x ⟶ x} (φ : a ≫ f ⟶ f) : A1.homEquiv a f φ ▷ f ≫ ev = φ := by
    have := (A1.homEquiv a f).symm_apply_apply φ
    rwa [CategoryTheory.Adjunction.homEquiv_counit] at this
  have K : e.hom ▷ f ≫ c2 = ev :=
    CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit A1 A2 f
  have T1 : MonObj.one (X := (rightInternalEnd f).X) ▷ f ≫ ev = (λ_ f).hom := tr _
  have hc2 : c2 = (α_ f fR f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom := rfl
  refine ext ?_
  rw [comp_whiskerRight, Category.assoc, K, T1, hc2]
  symm
  calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

theorem rightInternalEnd.mul_comp_isoComp_hom (adj : Bicategory.Adjunction f fR) :
    MonObj.mul ≫ (rightInternalEnd.isoComp adj).hom =
      MonoidalCategory.tensorHom (rightInternalEnd.isoComp adj).hom
        (rightInternalEnd.isoComp adj).hom ≫ ((α_ f fR (f ≫ fR)).hom ≫
        f ◁ (α_ fR f fR).inv ≫ f ◁ adj.counit ▷ fR ≫ f ◁ (λ_ fR).hom) := by
  let A1 := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)
  let A2 := adj.postcompAdjunction x
  let ev : (rightInternalEnd f).X ≫ f ⟶ f := A1.counit.app f
  let c2 : (f ≫ fR) ≫ f ⟶ f := A2.counit.app f
  let e : (rightInternalEnd f).X ≅ f ≫ fR := rightInternalEnd.isoComp adj
  have ext {a : x ⟶ x} {g₁ g₂ : a ⟶ f ≫ fR} (h : g₁ ▷ f ≫ c2 = g₂ ▷ f ≫ c2) : g₁ = g₂ :=
    (A2.homEquiv a f).symm.injective (by
      erw [CategoryTheory.Adjunction.homEquiv_counit, CategoryTheory.Adjunction.homEquiv_counit]
      exact h)
  have tr {a : x ⟶ x} (φ : a ≫ f ⟶ f) : A1.homEquiv a f φ ▷ f ≫ ev = φ := by
    have := (A1.homEquiv a f).symm_apply_apply φ
    rwa [CategoryTheory.Adjunction.homEquiv_counit] at this
  have K : e.hom ▷ f ≫ c2 = ev :=
    CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit A1 A2 f
  have T2 : MonObj.mul (X := (rightInternalEnd f).X) ▷ f ≫ ev =
      (α_ _ _ f).hom ≫ (rightInternalEnd f).X ◁ ev ≫ ev := tr _
  have hc2 : c2 = (α_ f fR f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom := rfl
  refine ext ?_
  have M : ((α_ f fR (f ≫ fR)).hom ≫ f ◁ (α_ fR f fR).inv ≫ f ◁ adj.counit ▷ fR ≫
      f ◁ (λ_ fR).hom) ▷ f ≫ c2 = (α_ (f ≫ fR) (f ≫ fR) f).hom ≫ (f ≫ fR) ◁ c2 ≫ c2 := by
    rw [hc2]
    calc _ = 𝟙 _ ⊗≫ f ◁ (adj.counit ▷ (fR ≫ f) ≫ 𝟙 y ◁ adj.counit) ⊗≫ 𝟙 _ := by
            bicategory
      _ = 𝟙 _ ⊗≫ f ◁ ((fR ≫ f) ◁ adj.counit ≫ adj.counit ▷ 𝟙 y) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by bicategory
  rw [comp_whiskerRight, Category.assoc, K, T2, comp_whiskerRight, Category.assoc, M,
    MonoidalCategory.tensorHom_def]
  change (α_ _ _ f).hom ≫ (rightInternalEnd f).X ◁ ev ≫ ev =
    (e.hom ▷ (rightInternalEnd f).X ≫ (f ≫ fR) ◁ e.hom) ▷ f ≫
      (α_ (f ≫ fR) (f ≫ fR) f).hom ≫ (f ≫ fR) ◁ c2 ≫ c2
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, K, associator_naturality_left_assoc, ← whisker_exchange_assoc, K]

theorem rightInternalEnd.isMonHom_isoComp_hom (adj : Bicategory.Adjunction f fR) :
    letI := adj.monObjCompRight
    IsMonHom (rightInternalEnd.isoComp adj).hom := by
  let _ := adj.monObjCompRight
  exact ⟨rightInternalEnd.one_comp_isoComp_hom adj, rightInternalEnd.mul_comp_isoComp_hom adj⟩

noncomputable def rightInternalEnd.monIsoComp (adj : Bicategory.Adjunction f fR) :
    rightInternalEnd f ≅ printedRightInternalEnd adj :=
  Mon.mkIso (rightInternalEnd.isoComp adj) (rightInternalEnd.one_comp_isoComp_hom adj)
    (rightInternalEnd.mul_comp_isoComp_hom adj)

theorem rightInternalEnd.monIsoComp_hom_hom (adj : Bicategory.Adjunction f fR) :
    (rightInternalEnd.monIsoComp adj).hom.hom = (rightInternalEnd.isoComp adj).hom :=
  rfl

theorem rightInternalEnd.monIsoComp_inv_hom (adj : Bicategory.Adjunction f fR) :
    (rightInternalEnd.monIsoComp adj).inv.hom = (rightInternalEnd.isoComp adj).inv :=
  rfl

end RightEnd

section LeftEnd

variable {f : x ⟶ y} {fL : y ⟶ x}

abbrev printedLeftInternalEnd (adj : Bicategory.Adjunction fL f) : Mon (y ⟶ y) :=
  { X := fL ≫ f, mon := adj.monObjCompLeft }

variable [(precomp y f).IsLeftAdjoint]

noncomputable def leftInternalEnd.isoComp (adj : Bicategory.Adjunction fL f) :
    (leftInternalEnd f).X ≅ fL ≫ f :=
  ((CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)).rightAdjointUniq
    (adj.precompAdjunction y)).app f

theorem leftInternalEnd.isoComp_hom_ev (adj : Bicategory.Adjunction fL f) :
    f ◁ (leftInternalEnd.isoComp adj).hom ≫ (α_ f fL f).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom =
      leftInternalEnd.ev f :=
  CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit
    (CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)) (adj.precompAdjunction y) f

theorem leftInternalEnd.one_comp_isoComp_hom (adj : Bicategory.Adjunction fL f) :
    MonObj.one ≫ (leftInternalEnd.isoComp adj).hom = adj.unit := by
  let A1 := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)
  let A2 := adj.precompAdjunction y
  let ev : f ≫ (leftInternalEnd f).X ⟶ f := A1.counit.app f
  let c2 : f ≫ fL ≫ f ⟶ f := A2.counit.app f
  let e : (leftInternalEnd f).X ≅ fL ≫ f := leftInternalEnd.isoComp adj
  have ext {a : y ⟶ y} {g₁ g₂ : a ⟶ fL ≫ f} (h : f ◁ g₁ ≫ c2 = f ◁ g₂ ≫ c2) : g₁ = g₂ :=
    (A2.homEquiv a f).symm.injective (by
      erw [CategoryTheory.Adjunction.homEquiv_counit, CategoryTheory.Adjunction.homEquiv_counit]
      exact h)
  have tr {a : y ⟶ y} (φ : f ≫ a ⟶ f) : f ◁ A1.homEquiv a f φ ≫ ev = φ := by
    have := (A1.homEquiv a f).symm_apply_apply φ
    rwa [CategoryTheory.Adjunction.homEquiv_counit] at this
  have K : f ◁ e.hom ≫ c2 = ev :=
    CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit A1 A2 f
  have T1 : f ◁ MonObj.one (X := (leftInternalEnd f).X) ≫ ev = (ρ_ f).hom := tr _
  have hc2 : c2 = (α_ f fL f).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom := rfl
  refine ext ?_
  rw [whiskerLeft_comp, Category.assoc, K, T1, hc2]
  symm
  calc _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

theorem leftInternalEnd.mul_comp_isoComp_hom (adj : Bicategory.Adjunction fL f) :
    MonObj.mul ≫ (leftInternalEnd.isoComp adj).hom =
      MonoidalCategory.tensorHom (leftInternalEnd.isoComp adj).hom
        (leftInternalEnd.isoComp adj).hom ≫ ((α_ fL f (fL ≫ f)).hom ≫
        fL ◁ (α_ f fL f).inv ≫ fL ◁ adj.counit ▷ f ≫ fL ◁ (λ_ f).hom) := by
  let A1 := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)
  let A2 := adj.precompAdjunction y
  let ev : f ≫ (leftInternalEnd f).X ⟶ f := A1.counit.app f
  let c2 : f ≫ fL ≫ f ⟶ f := A2.counit.app f
  let e : (leftInternalEnd f).X ≅ fL ≫ f := leftInternalEnd.isoComp adj
  have ext {a : y ⟶ y} {g₁ g₂ : a ⟶ fL ≫ f} (h : f ◁ g₁ ≫ c2 = f ◁ g₂ ≫ c2) : g₁ = g₂ :=
    (A2.homEquiv a f).symm.injective (by
      erw [CategoryTheory.Adjunction.homEquiv_counit, CategoryTheory.Adjunction.homEquiv_counit]
      exact h)
  have tr {a : y ⟶ y} (φ : f ≫ a ⟶ f) : f ◁ A1.homEquiv a f φ ≫ ev = φ := by
    have := (A1.homEquiv a f).symm_apply_apply φ
    rwa [CategoryTheory.Adjunction.homEquiv_counit] at this
  have K : f ◁ e.hom ≫ c2 = ev :=
    CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit A1 A2 f
  have T2 : f ◁ MonObj.mul (X := (leftInternalEnd f).X) ≫ ev =
      (α_ f _ _).inv ≫ ev ▷ (leftInternalEnd f).X ≫ ev := tr _
  have hc2 : c2 = (α_ f fL f).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom := rfl
  refine ext ?_
  have M : f ◁ ((α_ fL f (fL ≫ f)).hom ≫ fL ◁ (α_ f fL f).inv ≫ fL ◁ adj.counit ▷ f ≫
      fL ◁ (λ_ f).hom) ≫ c2 = (α_ f (fL ≫ f) (fL ≫ f)).inv ≫ c2 ▷ (fL ≫ f) ≫ c2 := by
    rw [hc2]
    calc _ = 𝟙 _ ⊗≫ ((f ≫ fL) ◁ adj.counit ≫ adj.counit ▷ 𝟙 x) ▷ f ⊗≫ 𝟙 _ := by
            bicategory
      _ = 𝟙 _ ⊗≫ (adj.counit ▷ (f ≫ fL) ≫ 𝟙 x ◁ adj.counit) ▷ f ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by bicategory
  rw [whiskerLeft_comp, Category.assoc, K, T2, whiskerLeft_comp, Category.assoc, M,
    MonoidalCategory.tensorHom_def]
  change (α_ f _ _).inv ≫ ev ▷ (leftInternalEnd f).X ≫ ev =
    f ◁ (e.hom ▷ (leftInternalEnd f).X ≫ (fL ≫ f) ◁ e.hom) ≫
      (α_ f (fL ≫ f) (fL ≫ f)).inv ≫ c2 ▷ (fL ≫ f) ≫ c2
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, K, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, K]

theorem leftInternalEnd.isMonHom_isoComp_hom (adj : Bicategory.Adjunction fL f) :
    letI := adj.monObjCompLeft
    IsMonHom (leftInternalEnd.isoComp adj).hom := by
  let _ := adj.monObjCompLeft
  exact ⟨leftInternalEnd.one_comp_isoComp_hom adj, leftInternalEnd.mul_comp_isoComp_hom adj⟩

noncomputable def leftInternalEnd.monIsoComp (adj : Bicategory.Adjunction fL f) :
    leftInternalEnd f ≅ printedLeftInternalEnd adj :=
  Mon.mkIso (leftInternalEnd.isoComp adj) (leftInternalEnd.one_comp_isoComp_hom adj)
    (leftInternalEnd.mul_comp_isoComp_hom adj)

theorem leftInternalEnd.monIsoComp_hom_hom (adj : Bicategory.Adjunction fL f) :
    (leftInternalEnd.monIsoComp adj).hom.hom = (leftInternalEnd.isoComp adj).hom :=
  rfl

theorem leftInternalEnd.monIsoComp_inv_hom (adj : Bicategory.Adjunction fL f) :
    (leftInternalEnd.monIsoComp adj).inv.hom = (leftInternalEnd.isoComp adj).inv :=
  rfl

end LeftEnd

end CategoryTheory.Bicategory
