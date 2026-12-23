/-
The naturality 2-cells of the Serre automorphisms are compatible with composition.
-/
import Canon.Lemmas.Bicategory.SquarePaste
import Canon.CategoryTheory.Bicategory.Monoidal.SerreNaturality

/-!
# The naturality 2-cells of the Serre automorphisms and composition
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The mate of a 2-cell is natural in the two vertical 1-cells. -/
theorem mateEquiv_whisker {c d e f : B} {g g' : c ⟶ e} {h h' : d ⟶ f} {l₁ : c ⟶ d}
    {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : g' ⟶ g)
    (ψ : h ⟶ h') (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ (φ ▷ l₂ ≫ α ≫ l₁ ◁ ψ) =
      r₁ ◁ φ ≫ mateEquiv adj₁ adj₂ α ≫ ψ ▷ r₂ := by
  simp only [mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ (r₁ ◁ g' ◁ adj₂.unit ≫ r₁ ◁ φ ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ ψ ▷ r₂ ≫ adj₁.counit ▷ (h' ≫ r₂)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (r₁ ◁ φ ▷ 𝟙 _ ≫ r₁ ◁ g ◁ adj₂.unit) ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          (adj₁.counit ▷ (h ≫ r₂) ≫ 𝟙 _ ◁ ψ ▷ r₂) ⊗≫ 𝟙 _ := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange, whisker_exchange]
    _ = _ := by
      bicategory

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The naturality square of the inverse right unitor at a composite. -/
theorem rInvNat_comp {X Y Z : B} (f : X ⟶ Y) (k : Y ⟶ Z) :
    𝟙 (f ≫ k) ▷ M.tensorUnit.rInvApp Z ≫ (M.rInvNat (f ≫ k)).hom =
      (sqVPaste (M.rInvNat f) (M.rInvNat k)).hom ≫
        M.tensorUnit.rInvApp X ◁
          ((tensorator M.tensor f k (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)).hom ≫
            M.tensor.map₂ (𝟙 (f ≫ k) ×ₘ (λ_ (𝟙 M.tensorUnit.unit)).hom)) :=
  M.tensorUnit.rightUnitor.inv.naturality_sqVPaste f k

/-- The naturality square of the right unitor at a composite. -/
theorem rNat_comp {X Y Z : B} (f : X ⟶ Y) (k : Y ⟶ Z) :
    ((tensorator M.tensor f k (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)).hom ≫
          M.tensor.map₂ (𝟙 (f ≫ k) ×ₘ (λ_ (𝟙 M.tensorUnit.unit)).hom)) ▷ M.tensorUnit.rApp Z ≫
        (M.tensorUnit.rNat (f ≫ k)).hom =
      (sqVPaste (M.tensorUnit.rNat f) (M.tensorUnit.rNat k)).hom ≫
        M.tensorUnit.rApp X ◁ 𝟙 (f ≫ k) :=
  M.tensorUnit.rightUnitor.hom.naturality_sqVPaste f k

/-- The naturality square of the inverse associator at a composite. -/
theorem assocInvNat_comp {X Y Z X' Y' Z' X'' Y'' Z'' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (h' : Z' ⟶ Z'') :
    ((tensorator M.tensor f f' (M.tensorHom g h) (M.tensorHom g' h')).hom ≫
          M.tensor.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator M.tensor g g' h h').hom)) ▷
          M.assocInvApp X'' Y'' Z'' ≫
        (M.assocInvNat (f ≫ f') (g ≫ g') (h ≫ h')).hom =
      (sqVPaste (M.assocInvNat f g h) (M.assocInvNat f' g' h')).hom ≫
        M.assocInvApp X Y Z ◁
          ((tensorator M.tensor (M.tensorHom f g) (M.tensorHom f' g') h h').hom ≫
            M.tensor.map₂ ((tensorator M.tensor f f' g g').hom ×ₘ 𝟙 (h ≫ h'))) := by
  have e := M.associator.inv.naturality_sqVPaste ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')
  rw [M.tensorRightAssoc_mapComp_inv] at e
  exact e

end CategoryTheory.Bicategory.MonoidalBicategory

namespace CategoryTheory.Bicategory.Braiding

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (β : Braiding S)

/-- The naturality square of the braiding at a composite. -/
theorem bNat_comp {A B A' B' A'' B'' : M} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') :
    (tensorator S.tensor f f' g g').hom ▷ β.bApp A'' B'' ≫ (β.bNat (f ≫ f') (g ≫ g')).hom =
      (sqVPaste (β.bNat f g) (β.bNat f' g')).hom ≫
        β.bApp A B ◁ (tensorator S.tensor g g' f f').hom := by
  have e := β.hom.naturality_sqVPaste (f ×ₘ g) (f' ×ₘ g')
  have e' : (((Prod.swap M M).toPseudofunctor.comp S.tensor).mapComp (f ×ₘ g) (f' ×ₘ g')).inv =
      (tensorator S.tensor g g' f f').hom := by
    refine Eq.trans (b := (tensorator S.tensor g g' f f').hom ≫
        S.tensor.map₂ (𝟙 ((Prod.swap M M).map ((f ×ₘ g) ≫ (f' ×ₘ g'))))) rfl ?_
    exact (whisker_eq _ (S.tensor.map₂_id _)).trans (Category.comp_id _)
  rw [e'] at e
  exact e

end CategoryTheory.Bicategory.Braiding

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

open MonoidalBicategory

variable {C : SymMonBicat.{w, v, u}} {D₁ D₂ D₃ : C.AdjointDualPair}
  {f : D₁.pair.left ⟶ D₂.pair.left} {k : D₂.pair.left ⟶ D₃.pair.left}

/-- The comparison of the evaluations of a composite transport. -/
def compEvIso (T₁ : D₁.TransportAlong D₂ f) (T₂ : D₂.TransportAlong D₃ k) :
    D₁.pair.ev ≅ C.monoidal.tensorHom (f ≫ k) (T₁.right ≫ T₂.right) ≫ D₃.pair.ev :=
  T₁.evIso ≪≫ whiskerLeftIso (C.monoidal.tensorHom f T₁.right) T₂.evIso ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator C.monoidal.tensor f k T₁.right T₂.right) D₃.pair.ev

/-- The comparison of the right adjoints of a composite transport. -/
def compEvRIso (T₁ : D₁.TransportAlong D₂ f) (T₂ : D₂.TransportAlong D₃ k) :
    D₁.evR ≫ C.monoidal.tensorHom (f ≫ k) (T₁.right ≫ T₂.right) ≅ D₃.evR :=
  whiskerLeftIso D₁.evR (tensorator C.monoidal.tensor f k T₁.right T₂.right).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso T₁.evRIso (C.monoidal.tensorHom k T₂.right) ≪≫
    T₂.evRIso

/-- For two composable transports of duality data, the comparison `compEvRIso T₁ T₂` of the right
adjoints is, up to unitors, the mate of the inverse of the comparison `compEvIso T₁ T₂` of the
evaluations. -/
theorem comp_mate (T₁ : D₁.TransportAlong D₂ f) (T₂ : D₂.TransportAlong D₃ k) :
    (compEvRIso T₁ T₂).hom ≫ (λ_ D₃.evR).inv =
      mateEquiv D₁.adj D₃.adj ((compEvIso T₁ T₂).inv ≫ (ρ_ D₁.pair.ev).inv) := by
  have e : (compEvIso T₁ T₂).inv ≫ (ρ_ D₁.pair.ev).inv =
      (tensorator C.monoidal.tensor f k T₁.right T₂.right).inv ▷ D₃.pair.ev ≫
        leftAdjointSquare.vcomp (T₁.evIso.inv ≫ (ρ_ D₁.pair.ev).inv)
          (T₂.evIso.inv ≫ (ρ_ D₂.pair.ev).inv) ≫
        D₁.pair.ev ◁ (λ_ (𝟙 C.monoidal.tensorUnit.unit)).hom := by
    simp only [compEvIso, leftAdjointSquare.vcomp, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
    congr 1
    bicategory
  rw [e, mateEquiv_whisker, mateEquiv_vcomp D₁.adj D₂.adj D₃.adj, ← T₁.mate, ← T₂.mate]
  simp only [compEvRIso, rightAdjointSquare.vcomp, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  congr 1
  bicategory

/-- The composite of two transports of duality data: the composite of the 1-cells between the
duals, with the pasted comparison 2-cells. -/
abbrev comp (T₁ : D₁.TransportAlong D₂ f) (T₂ : D₂.TransportAlong D₃ k) :
    D₁.TransportAlong D₃ (f ≫ k) :=
  ⟨T₁.right ≫ T₂.right, compEvIso T₁ T₂, compEvRIso T₁ T₂, comp_mate T₁ T₂⟩

/-- The identity square of a composite is the two identity squares pasted one above the
other. -/
theorem sqId_symm_comp {B : Type u} [Bicategory.{w, v} B] {a b c : B} (f : a ⟶ b) (k : b ⟶ c) :
    𝟙 (f ≫ k) ▷ 𝟙 c ≫ (FullyDualPair.sqId (f ≫ k)).symm.hom =
      (sqVPaste (FullyDualPair.sqId f).symm (FullyDualPair.sqId k).symm).hom ≫
        𝟙 a ◁ 𝟙 (f ≫ k) := by
  simp only [FullyDualPair.sqId, sqVPaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

section Laws

variable (T₁ : D₁.TransportAlong D₂ f) (T₂ : D₂.TransportAlong D₃ k)

/-- The square of the right adjoints of a composite transport is the two squares pasted one
above the other. -/
theorem comp_evRSq :
    (λ_ (𝟙 C.monoidal.tensorUnit.unit)).hom ▷ D₃.evR ≫ (T₁.comp T₂).evRSq.hom =
      (sqVPaste T₁.evRSq T₂.evRSq).hom ≫
        D₁.evR ◁ (tensorator C.monoidal.tensor f k T₁.right T₂.right).hom := by
  show _ ≫ (λ_ D₃.evR ≪≫ (compEvRIso T₁ T₂).symm).hom = _
  simp only [evRSq, compEvRIso, sqVPaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, Category.assoc]
  bicategory

/-- The square of the evaluations of a composite transport is the two squares pasted one above
the other. -/
theorem comp_evSq :
    (tensorator C.monoidal.tensor f k T₁.right T₂.right).hom ▷ D₃.pair.ev ≫
        (T₁.comp T₂).evSq.hom =
      (sqVPaste T₁.evSq T₂.evSq).hom ≫
        D₁.pair.ev ◁ (λ_ (𝟙 C.monoidal.tensorUnit.unit)).hom := by
  show _ ≫ ((compEvIso T₁ T₂).symm ≪≫ (ρ_ D₁.pair.ev).symm).hom = _
  simp only [evSq, compEvIso, sqVPaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, Category.assoc, hom_inv_whiskerRight_assoc]
  bicategory

/-- The second of the seven squares of `serreNaturality` for a composite transport. -/
theorem comp_sq₂ :
    ((tensorator C.monoidal.tensor f k (𝟙 C.monoidal.tensorUnit.unit)
            (𝟙 C.monoidal.tensorUnit.unit)).hom ≫
          C.monoidal.tensor.map₂ (𝟙 (f ≫ k) ×ₘ (λ_ (𝟙 C.monoidal.tensorUnit.unit)).hom)) ▷
          C.monoidal.tensorHom (𝟙 D₃.pair.left) D₃.evR ≫
        (C.monoidal.tensorNat (FullyDualPair.sqId (f ≫ k)).symm (T₁.comp T₂).evRSq).hom =
      (sqVPaste (C.monoidal.tensorNat (FullyDualPair.sqId f).symm T₁.evRSq)
          (C.monoidal.tensorNat (FullyDualPair.sqId k).symm T₂.evRSq)).hom ≫
        C.monoidal.tensorHom (𝟙 D₁.pair.left) D₁.evR ◁
          ((tensorator C.monoidal.tensor f k (C.monoidal.tensorHom f T₁.right)
              (C.monoidal.tensorHom k T₂.right)).hom ≫
            C.monoidal.tensor.map₂
              (𝟙 (f ≫ k) ×ₘ (tensorator C.monoidal.tensor f k T₁.right T₂.right).hom)) := by
  rw [comp_whiskerRight, Category.assoc,
    C.monoidal.tensorNat_legs (sqId_symm_comp f k) (comp_evRSq T₁ T₂), ← Category.assoc,
    C.monoidal.tensorNat_sqVPaste, Category.assoc, ← whiskerLeft_comp]

/-- The fourth of the seven squares of `serreNaturality` for a composite transport. -/
theorem comp_sq₄ :
    ((tensorator C.monoidal.tensor (C.monoidal.tensorHom f f) (C.monoidal.tensorHom k k)
            T₁.right T₂.right).hom ≫
          C.monoidal.tensor.map₂ ((tensorator C.monoidal.tensor f k f k).hom ×ₘ
            𝟙 (T₁.right ≫ T₂.right))) ▷
          C.monoidal.tensorHom (C.symmetric.braiding.bApp D₃.pair.left D₃.pair.left)
            (𝟙 D₃.pair.right) ≫
        (C.monoidal.tensorNat (C.symmetric.braiding.bNat (f ≫ k) (f ≫ k))
          (FullyDualPair.sqId (T₁.right ≫ T₂.right)).symm).hom =
      (sqVPaste
          (C.monoidal.tensorNat (C.symmetric.braiding.bNat f f) (FullyDualPair.sqId T₁.right).symm)
          (C.monoidal.tensorNat (C.symmetric.braiding.bNat k k)
            (FullyDualPair.sqId T₂.right).symm)).hom ≫
        C.monoidal.tensorHom (C.symmetric.braiding.bApp D₁.pair.left D₁.pair.left)
            (𝟙 D₁.pair.right) ◁
          ((tensorator C.monoidal.tensor (C.monoidal.tensorHom f f) (C.monoidal.tensorHom k k)
              T₁.right T₂.right).hom ≫
            C.monoidal.tensor.map₂ ((tensorator C.monoidal.tensor f k f k).hom ×ₘ
              𝟙 (T₁.right ≫ T₂.right))) := by
  rw [comp_whiskerRight, Category.assoc,
    C.monoidal.tensorNat_legs (C.symmetric.braiding.bNat_comp f f k k)
      (sqId_symm_comp T₁.right T₂.right), ← Category.assoc,
    C.monoidal.tensorNat_sqVPaste, Category.assoc, ← whiskerLeft_comp]

/-- The sixth of the seven squares of `serreNaturality` for a composite transport. -/
theorem comp_sq₆ :
    ((tensorator C.monoidal.tensor f k (C.monoidal.tensorHom f T₁.right)
            (C.monoidal.tensorHom k T₂.right)).hom ≫
          C.monoidal.tensor.map₂
            (𝟙 (f ≫ k) ×ₘ (tensorator C.monoidal.tensor f k T₁.right T₂.right).hom)) ▷
          C.monoidal.tensorHom (𝟙 D₃.pair.left) D₃.pair.ev ≫
        (C.monoidal.tensorNat (FullyDualPair.sqId (f ≫ k)).symm (T₁.comp T₂).evSq).hom =
      (sqVPaste (C.monoidal.tensorNat (FullyDualPair.sqId f).symm T₁.evSq)
          (C.monoidal.tensorNat (FullyDualPair.sqId k).symm T₂.evSq)).hom ≫
        C.monoidal.tensorHom (𝟙 D₁.pair.left) D₁.pair.ev ◁
          ((tensorator C.monoidal.tensor f k (𝟙 C.monoidal.tensorUnit.unit)
              (𝟙 C.monoidal.tensorUnit.unit)).hom ≫
            C.monoidal.tensor.map₂
              (𝟙 (f ≫ k) ×ₘ (λ_ (𝟙 C.monoidal.tensorUnit.unit)).hom)) := by
  rw [comp_whiskerRight, Category.assoc,
    C.monoidal.tensorNat_legs (sqId_symm_comp f k) (comp_evSq T₁ T₂), ← Category.assoc,
    C.monoidal.tensorNat_sqVPaste, Category.assoc, ← whiskerLeft_comp]

/-- The naturality 2-cell of the Serre automorphisms for a composite transport is the two
naturality 2-cells pasted one above the other: `s_{k ∘ f} = (k * s_f) ∘ (s_k * f)` up to
associators. -/
theorem serreNaturality_comp :
    (T₁.comp T₂).serreNaturality = sqVPaste T₁.serreNaturality T₂.serreNaturality :=
  (sqPaste7_eq_of_legs (C.monoidal.rInvNat_comp f k) (comp_sq₂ T₁ T₂)
    (C.monoidal.assocInvNat_comp f f T₁.right k k T₂.right) (comp_sq₄ T₁ T₂)
    (C.monoidal.assocNat_comp f f T₁.right k k T₂.right) (comp_sq₆ T₁ T₂)
    (C.monoidal.rNat_comp f k)).trans (sqPaste7_sqVPaste _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- If two 1-cells respect trivialisations of the Serre automorphisms, so does their composite,
for the composite transport. -/
theorem serreNaturality_comp_triv {t₁ : D₁.serre ≅ 𝟙 D₁.pair.left}
    {t₂ : D₂.serre ≅ 𝟙 D₂.pair.left} {t₃ : D₃.serre ≅ 𝟙 D₃.pair.left}
    (h₁ : f ◁ t₂.hom ≫ (ρ_ f).hom = T₁.serreNaturality.hom ≫ t₁.hom ▷ f ≫ (λ_ f).hom)
    (h₂ : k ◁ t₃.hom ≫ (ρ_ k).hom = T₂.serreNaturality.hom ≫ t₂.hom ▷ k ≫ (λ_ k).hom) :
    (f ≫ k) ◁ t₃.hom ≫ (ρ_ (f ≫ k)).hom =
      (T₁.comp T₂).serreNaturality.hom ≫ t₁.hom ▷ (f ≫ k) ≫ (λ_ (f ≫ k)).hom := by
  rw [serreNaturality_comp]
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (k ◁ t₃.hom ≫ (ρ_ k).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ T₂.serreNaturality.hom ⊗≫ (f ◁ t₂.hom ≫ (ρ_ f).hom) ▷ k ⊗≫ 𝟙 _ := by
      rw [h₂]
      bicategory
    _ = _ := by
      rw [h₁]
      bicategory

end Laws

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong
