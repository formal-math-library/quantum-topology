/-
The identity symmetric monoidal homomorphism data of a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat

/-!
# The identity symmetric monoidal homomorphism

* `SymBicatId.symId`: the identity symmetric monoidal homomorphism data of a symmetric monoidal
  bicategory, with every law of the data proved; it is strict (`law_symId_isStrict`).
-/

universe w₁ v₁ u₁

noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatId

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} {π : Pentagonator S}
  {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}

variable (S) in
/-- The source `(𝟭 × 𝟭) ⋙ ⊗` of the tensor comparison of the identity homomorphism. -/
abbrev lhs : M × M ⥤ᵖ M := ((Pseudofunctor.id M).prod (Pseudofunctor.id M)).comp S.tensor

variable (S) in
/-- The target `⊗ ⋙ 𝟭` of the tensor comparison of the identity homomorphism. -/
abbrev rhs : M × M ⥤ᵖ M := S.tensor.comp (Pseudofunctor.id M)

/-- Naturality of the unitor cell `ρ ≪≫ λ⁻¹` of a 1-cell in its argument. -/
theorem core_natNat {X Y : M} {x y : X ⟶ Y} (θ : x ⟶ y) :
    θ ▷ 𝟙 Y ≫ (ρ_ y ≪≫ (λ_ y).symm).hom = (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 X ◁ θ := by
  simp only [Iso.trans_hom, Iso.symm_hom]; bicategory

/-- Unity of the unitor cell `ρ ≪≫ λ⁻¹` against two presentations of one comparison. -/
theorem core_natId {X : M} {x : X ⟶ X} (e e' : x ≅ 𝟙 X) (h : e.hom = e'.hom) :
    (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 X ◁ e'.hom = e.hom ▷ 𝟙 X ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [← h]; simp only [Iso.trans_hom, Iso.symm_hom]; bicategory

/-- Functoriality of the unitor cell `ρ ≪≫ λ⁻¹` against two presentations of one comparison. -/
theorem core_natComp {X Y Z : M} {x : X ⟶ Z} {p : X ⟶ Y} {q : Y ⟶ Z} (e e' : x ≅ p ≫ q)
    (h : e.hom = e'.hom) :
    (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 X ◁ e'.hom =
      e.hom ▷ 𝟙 Z ≫ (α_ _ _ _).hom ≫ p ◁ (ρ_ q ≪≫ (λ_ q).symm).hom ≫ (α_ _ _ _).inv ≫
        (ρ_ p ≪≫ (λ_ p).symm).hom ▷ q ≫ (α_ _ _ _).hom := by
  rw [← h]; simp only [Iso.trans_hom, Iso.symm_hom]; bicategory

/-- The unit cells `ρ⁻¹` of `𝟙` are natural against composed unitor cells. -/
theorem core_unit {X Y : M} (x : X ⟶ Y) :
    x ◁ (ρ_ (𝟙 Y)).symm.hom ≫ ((α_ x (𝟙 Y) (𝟙 Y)).inv ≫ (ρ_ x ≪≫ (λ_ x).symm).hom ▷ 𝟙 Y ≫
        (α_ _ _ _).hom ≫ 𝟙 X ◁ (ρ_ x ≪≫ (λ_ x).symm).hom ≫ (α_ _ _ _).inv) =
      (ρ_ x ≪≫ (λ_ x).symm).hom ≫ (ρ_ (𝟙 X)).symm.hom ▷ x := by
  simp only [Iso.trans_hom, Iso.symm_hom]; bicategory

/-- The counit cells `ρ` of `𝟙` are natural against composed unitor cells. -/
theorem core_counit {X Y : M} (x : X ⟶ Y) :
    x ◁ (ρ_ (𝟙 Y)).hom ≫ (ρ_ x ≪≫ (λ_ x).symm).hom =
      ((α_ x (𝟙 Y) (𝟙 Y)).inv ≫ (ρ_ x ≪≫ (λ_ x).symm).hom ▷ 𝟙 Y ≫
        (α_ _ _ _).hom ≫ 𝟙 X ◁ (ρ_ x ≪≫ (λ_ x).symm).hom ≫ (α_ _ _ _).inv) ≫
        (ρ_ (𝟙 X)).hom ▷ x := by
  simp only [Iso.trans_hom, Iso.symm_hom]; bicategory

/-- (SHA1) over plain cells, for identity comparisons and unitor cells `u`. -/
theorem core_sha1 {X Y : M} (b : X ⟶ Y) (b' : Y ⟶ X) (t : b ≫ b' ⟶ 𝟙 X) :
    t ▷ 𝟙 X ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ b ◁ (idNat b').hom ≫ (α_ _ _ _).inv ≫
      (idNat b).hom ▷ b' ≫ (α_ _ _ _).hom ≫ 𝟙 X ◁ (𝟙 _ ≫ t ≫ 𝟙 _) ≫ (ρ_ _).hom := by
  simp only [idNat, Iso.trans_hom, Iso.symm_hom]; bicategory

/-- Naturality of the unitor cells in `lhs ⟶ rhs`. -/
theorem law_chiHom_naturality_naturality {a b : M × M} {f g : a ⟶ b} (η : f ⟶ g) :
    (lhs S).map₂ η ▷ 𝟙 (S.tensor.obj b) ≫ (ρ_ ((lhs S).map g) ≪≫ (λ_ ((rhs S).map g)).symm).hom =
      (ρ_ ((lhs S).map f) ≪≫ (λ_ ((rhs S).map f)).symm).hom ≫
        𝟙 (S.tensor.obj a) ◁ (rhs S).map₂ η := by
  exact core_natNat _

/-- Unity of the unitor cells in `lhs ⟶ rhs`. -/
theorem law_chiHom_naturality_id (a : M × M) :
    (ρ_ ((lhs S).map (𝟙 a)) ≪≫ (λ_ ((rhs S).map (𝟙 a))).symm).hom ≫
        𝟙 (S.tensor.obj a) ◁ ((rhs S).mapId a).hom =
      ((lhs S).mapId a).hom ▷ 𝟙 (S.tensor.obj a) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  refine core_natId _ _ ?_
  exact ((congrArg (· ≫ _) (S.tensor.map₂_id (𝟙 a))).trans (Category.id_comp _)).trans
    (Category.comp_id _).symm

/-- Functoriality of the unitor cells in `lhs ⟶ rhs`. -/
theorem law_chiHom_naturality_comp {a b c : M × M} (f : a ⟶ b) (g : b ⟶ c) :
    (ρ_ ((lhs S).map (f ≫ g)) ≪≫ (λ_ ((rhs S).map (f ≫ g))).symm).hom ≫
        𝟙 (S.tensor.obj a) ◁ ((rhs S).mapComp f g).hom =
      ((lhs S).mapComp f g).hom ▷ 𝟙 (S.tensor.obj c) ≫ (α_ _ _ _).hom ≫
        (lhs S).map f ◁ (ρ_ ((lhs S).map g) ≪≫ (λ_ ((rhs S).map g)).symm).hom ≫
        (α_ _ _ _).inv ≫ (ρ_ ((lhs S).map f) ≪≫ (λ_ ((rhs S).map f)).symm).hom ▷ (rhs S).map g ≫
        (α_ _ _ _).hom := by
  refine core_natComp _ _ ?_
  exact ((congrArg (· ≫ _) (S.tensor.map₂_id (f ≫ g))).trans (Category.id_comp _)).trans
    (Category.comp_id _).symm

/-- Naturality of the unitor cells in `rhs ⟶ lhs`. -/
theorem law_chiInv_naturality_naturality {a b : M × M} {f g : a ⟶ b} (η : f ⟶ g) :
    (rhs S).map₂ η ▷ 𝟙 (S.tensor.obj b) ≫ (ρ_ ((rhs S).map g) ≪≫ (λ_ ((lhs S).map g)).symm).hom =
      (ρ_ ((rhs S).map f) ≪≫ (λ_ ((lhs S).map f)).symm).hom ≫
        𝟙 (S.tensor.obj a) ◁ (lhs S).map₂ η := by
  exact core_natNat _

/-- Unity of the unitor cells in `rhs ⟶ lhs`. -/
theorem law_chiInv_naturality_id (a : M × M) :
    (ρ_ ((rhs S).map (𝟙 a)) ≪≫ (λ_ ((lhs S).map (𝟙 a))).symm).hom ≫
        𝟙 (S.tensor.obj a) ◁ ((lhs S).mapId a).hom =
      ((rhs S).mapId a).hom ▷ 𝟙 (S.tensor.obj a) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  refine core_natId _ _ ?_
  exact ((Category.comp_id _).trans (Category.id_comp _).symm).trans
    (congrArg (· ≫ _) (S.tensor.map₂_id (𝟙 a))).symm

/-- Functoriality of the unitor cells in `rhs ⟶ lhs`. -/
theorem law_chiInv_naturality_comp {a b c : M × M} (f : a ⟶ b) (g : b ⟶ c) :
    (ρ_ ((rhs S).map (f ≫ g)) ≪≫ (λ_ ((lhs S).map (f ≫ g))).symm).hom ≫
        𝟙 (S.tensor.obj a) ◁ ((lhs S).mapComp f g).hom =
      ((rhs S).mapComp f g).hom ▷ 𝟙 (S.tensor.obj c) ≫ (α_ _ _ _).hom ≫
        (rhs S).map f ◁ (ρ_ ((rhs S).map g) ≪≫ (λ_ ((lhs S).map g)).symm).hom ≫
        (α_ _ _ _).inv ≫ (ρ_ ((rhs S).map f) ≪≫ (λ_ ((lhs S).map f)).symm).hom ▷ (lhs S).map g ≫
        (α_ _ _ _).hom := by
  refine core_natComp _ _ ?_
  exact ((Category.comp_id _).trans (Category.id_comp _).symm).trans
    (congrArg (· ≫ _) (S.tensor.map₂_id (f ≫ g))).symm

variable (S) in
/-- The tensor comparison `χ : (𝟭 × 𝟭) ⋙ ⊗ ⟶ ⊗ ⋙ 𝟭` of the identity: identity components,
unitor naturality cells. -/
def chiHom : lhs S ⟶ rhs S where
  app _ := 𝟙 _
  naturality f := ρ_ ((lhs S).map f) ≪≫ (λ_ ((rhs S).map f)).symm
  naturality_naturality η := law_chiHom_naturality_naturality η
  naturality_id a := law_chiHom_naturality_id a
  naturality_comp f g := law_chiHom_naturality_comp f g

variable (S) in
/-- The inverse `χ• : ⊗ ⋙ 𝟭 ⟶ (𝟭 × 𝟭) ⋙ ⊗` of the tensor comparison of the identity. -/
def chiInv : rhs S ⟶ lhs S where
  app _ := 𝟙 _
  naturality f := ρ_ ((rhs S).map f) ≪≫ (λ_ ((lhs S).map f)).symm
  naturality_naturality η := law_chiInv_naturality_naturality η
  naturality_id a := law_chiInv_naturality_id a
  naturality_comp f g := law_chiInv_naturality_comp f g

/-- The unit cells `ρ⁻¹ : 𝟙 ⟶ 𝟙 ≫ 𝟙` form a modification `𝟙 ⟶ χ ≫ χ•`. -/
theorem law_chiUnit_naturality {a b : M × M} (f : a ⟶ b) :
    (lhs S).map f ◁ (ρ_ (𝟙 (S.tensor.obj b))).symm.hom ≫
        ((chiHom S ≫ chiInv S).naturality f).hom =
      ((𝟙 (lhs S) : lhs S ⟶ lhs S).naturality f).hom ≫
        (ρ_ (𝟙 (S.tensor.obj a))).symm.hom ▷ (lhs S).map f := by
  exact core_unit _

/-- The counit cells `ρ : 𝟙 ≫ 𝟙 ⟶ 𝟙` form a modification `χ• ≫ χ ⟶ 𝟙`. -/
theorem law_chiCounit_naturality {a b : M × M} (f : a ⟶ b) :
    (rhs S).map f ◁ (ρ_ (𝟙 (S.tensor.obj b))).hom ≫
        ((𝟙 (rhs S) : rhs S ⟶ rhs S).naturality f).hom =
      ((chiInv S ≫ chiHom S).naturality f).hom ≫
        (ρ_ (𝟙 (S.tensor.obj a))).hom ▷ (rhs S).map f := by
  exact core_counit _

variable (S) in
/-- The unit `𝟙 ≅ χ ≫ χ•` of the tensor comparison of the identity. -/
def chiUnit : 𝟙 (lhs S) ≅ chiHom S ≫ chiInv S :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (ρ_ (𝟙 (S.tensor.obj a))).symm)
    (fun f => law_chiUnit_naturality f)

variable (S) in
/-- The counit `χ• ≫ χ ≅ 𝟙` of the tensor comparison of the identity. -/
def chiCounit : chiInv S ≫ chiHom S ≅ 𝟙 (rhs S) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => ρ_ (𝟙 (S.tensor.obj a)))
    (fun f => law_chiCounit_naturality f)

/-- The triangle of the unitor equivalence `𝟙 ≃ 𝟙` at one object, over plain cells. -/
theorem core_tri (X : M) :
    (ρ_ (𝟙 X)).inv ▷ 𝟙 X ≫ (α_ (𝟙 X) (𝟙 X) (𝟙 X)).hom ≫ 𝟙 X ◁ (ρ_ (𝟙 X)).hom =
      (λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv := by
  bicategory

/-- The triangle law of the tensor comparison of the identity. -/
theorem law_chi_left_triangle :
    leftZigzagIso (chiUnit S) (chiCounit S) = λ_ (chiHom S) ≪≫ (ρ_ (chiHom S)).symm := by
  ext b
  simp [bicategoricalIsoComp, chiUnit, chiCounit, chiHom, chiInv]
  exact core_tri (S.tensor.obj b)

variable (S) in
/-- The tensor comparison of the identity as an equivalence. -/
def chi : Bicategory.Equivalence (lhs S) (rhs S) :=
  ⟨chiHom S, chiInv S, chiUnit S, chiCounit S, law_chi_left_triangle⟩

/-- `ω` of the identity: `(𝟙 ⊗ 𝟙) ≫ 𝟙 ≫ a ≅ a ≫ (𝟙 ⊗ 𝟙) ≫ 𝟙` by `tensorIdIso` and unitors. -/
def omega (A B C : M) :
    S.tensorHom (𝟙 (S.tensorObj A B)) (𝟙 C) ≫ 𝟙 _ ≫ S.assocApp A B C ≅
      S.assocApp A B C ≫ S.tensorHom (𝟙 A) (𝟙 (S.tensorObj B C)) ≫ 𝟙 _ :=
  whiskerRightIso (S.tensorIdIso _ _) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ ((S.tensorIdIso _ _).symm ≪≫ (ρ_ _).symm)

/-- `γ` of the identity: `l ≅ (𝟙 ⊗ 𝟙) ≫ 𝟙 ≫ l` by `tensorIdIso` and unitors. -/
def gamma (A : M) : U.lApp A ≅ S.tensorHom (𝟙 U.unit) (𝟙 A) ≫ 𝟙 _ ≫ U.lApp A :=
  (λ_ _).symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (S.tensorIdIso _ _).symm _

/-- `δ` of the identity: `(𝟙 ⊗ 𝟙) ≫ 𝟙 ≫ r ≅ r` by `tensorIdIso` and unitors. -/
def delta (A : M) : S.tensorHom (𝟙 A) (𝟙 U.unit) ≫ 𝟙 _ ≫ U.rApp A ≅ U.rApp A :=
  whiskerRightIso (S.tensorIdIso _ _) _ ≪≫ λ_ _ ≪≫ λ_ _

/-- Conjugating a whiskered cell by an iso `e : t ≅ 𝟙` removes it. -/
theorem core_cancel {P Y : M} {t : P ⟶ P} {a b : P ⟶ Y} (e : t ≅ 𝟙 P) (g : a ⟶ b) :
    e.inv ▷ a ≫ t ◁ g ≫ e.hom ▷ b = 𝟙 P ◁ g := by
  rw [whisker_exchange, inv_hom_whiskerRight_assoc]

/-- The modification law of `δ` over plain cells: `N` is the unitor cell conjugated by the unit
comparisons `e, e'`, `n` the naturality square of `r`. -/
theorem core_delta_nat {P P' Q Q' : M} {x : P ⟶ P'} {t : P ⟶ P} {t' : P' ⟶ P'} {r : P ⟶ Q}
    {r' : P' ⟶ Q'} {y : Q ⟶ Q'} (e : t ≅ 𝟙 P) (e' : t' ≅ 𝟙 P') (n : x ≫ r' ≅ r ≫ y)
    (N : x ≫ t' ≅ t ≫ x) (hN : N.hom = x ◁ e'.hom ≫ (ρ_ x).hom ≫ (λ_ x).inv ≫ e.inv ▷ x) :
    x ◁ (whiskerRightIso e' (𝟙 P' ≫ r') ≪≫ λ_ _ ≪≫ λ_ r').hom ≫ n.hom =
      (pasteNat N (pasteNat (ρ_ x ≪≫ (λ_ x).symm)
          ((Iso.refl (x ≫ r')).symm ≪≫ n ≪≫ Iso.refl (r ≫ y)))).hom ≫
        (whiskerRightIso e (𝟙 P ≫ r) ≪≫ λ_ _ ≪≫ λ_ r).hom ▷ y := by
  calc _ = x ◁ e'.hom ▷ (𝟙 P' ≫ r') ⊗≫ 𝟙 P ◁ n.hom ⊗≫ 𝟙 (r ≫ y) := by
          simp only [Iso.trans_hom, whiskerRightIso_hom]; bicategory
    _ = x ◁ e'.hom ▷ (𝟙 P' ≫ r') ⊗≫ (e.inv ▷ (x ≫ r') ≫ t ◁ n.hom ≫ e.hom ▷ (r ≫ y)) ⊗≫
          𝟙 (r ≫ y) := by rw [core_cancel]
    _ = _ := by
          simp only [pasteNat, hN, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
            whiskerLeftIso_hom, Iso.refl_hom, Iso.refl_inv]
          bicategory

/-- The tensor of unitor cells through the tensorator is the unitor cell conjugated by the unit
comparisons: the pseudofunctor unitor laws of `T`. -/
theorem core_tensorNat {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b : C}
    (p : a ⟶ b) (θ : p ≫ 𝟙 b ⟶ 𝟙 a ≫ p) (hθ : θ = (ρ_ p).hom ≫ (λ_ p).inv) :
    (T.mapComp p (𝟙 b)).inv ≫ T.map₂ θ ≫ (T.mapComp (𝟙 a) p).hom =
      T.map p ◁ (T.mapId b).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ (T.mapId a).inv ▷ T.map p := by
  subst hθ
  have h : T.map₂ (λ_ p).inv ≫ (T.mapComp (𝟙 a) p).hom =
      (λ_ (T.map p)).inv ≫ (T.mapId a).inv ▷ T.map p := by
    rw [← cancel_epi (T.map₂ (λ_ p).hom), T.map₂_hom_inv_assoc,
      Pseudofunctor.map₂_left_unitor]
    simp
  simp [h]

/-- The modification law of `γ` over plain cells: `N` is the unitor cell conjugated by the unit
comparisons `e, e'`, `n` the naturality square of `l`. -/
theorem core_gamma_nat {P P' Q Q' : M} {x : P ⟶ P'} {t : P ⟶ P} {t' : P' ⟶ P'} {l : P ⟶ Q}
    {l' : P' ⟶ Q'} {y : Q ⟶ Q'} (e : t ≅ 𝟙 P) (e' : t' ≅ 𝟙 P') (n : x ≫ l' ≅ l ≫ y)
    (N : x ≫ t' ≅ t ≫ x) (hN : N.hom = x ◁ e'.hom ≫ (ρ_ x).hom ≫ (λ_ x).inv ≫ e.inv ▷ x) :
    x ◁ ((λ_ l').symm ≪≫ (λ_ (𝟙 P' ≫ l')).symm ≪≫ whiskerRightIso e'.symm (𝟙 P' ≫ l')).hom ≫
        (pasteNat N (pasteNat (ρ_ x ≪≫ (λ_ x).symm)
          ((Iso.refl (x ≫ l')).symm ≪≫ n ≪≫ Iso.refl (l ≫ y)))).hom =
      n.hom ≫ ((λ_ l).symm ≪≫ (λ_ (𝟙 P ≫ l)).symm ≪≫ whiskerRightIso e.symm (𝟙 P ≫ l)).hom ▷ y := by
  calc _ = 𝟙 (x ≫ l') ⊗≫ x ◁ ((e'.inv ≫ e'.hom) ▷ (𝟙 P' ≫ l')) ⊗≫ (e.inv ▷ (x ≫ l') ≫ t ◁ n.hom) ⊗≫
          𝟙 ((t ≫ 𝟙 P ≫ l) ≫ y) := by
          simp only [pasteNat, hN, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
            whiskerLeftIso_hom, Iso.refl_hom, Iso.refl_inv]
          bicategory
    _ = 𝟙 (x ≫ l') ⊗≫ x ◁ (𝟙 (𝟙 P') ▷ (𝟙 P' ≫ l')) ⊗≫ (𝟙 P ◁ n.hom ≫ e.inv ▷ (l ≫ y)) ⊗≫
          𝟙 ((t ≫ 𝟙 P ≫ l) ≫ y) := by rw [Iso.inv_hom_id, ← whisker_exchange]
    _ = _ := by
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory

/-- Conjugating a right-whiskered cell by an iso `e : t ≅ 𝟙` removes it. -/
theorem core_cancel' {P R : M} {t : R ⟶ R} {u v : P ⟶ R} (e : t ≅ 𝟙 R) (g : u ⟶ v) :
    u ◁ e.inv ≫ g ▷ t ≫ v ◁ e.hom = g ▷ 𝟙 R := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]

/-- The modification law of `ω` over plain cells: `N₁, N₂` are unitor cells conjugated by the
unit comparisons, `n` the naturality square of `a`. -/
theorem core_omega_nat {P P' Q Q' : M} {X : P ⟶ P'} {Z : Q ⟶ Q'} {a : P ⟶ Q} {a' : P' ⟶ Q'}
    {t₁ : P ⟶ P} {t₁' : P' ⟶ P'} {t₂ : Q ⟶ Q} {t₂' : Q' ⟶ Q'} (e₁ : t₁ ≅ 𝟙 P)
    (e₁' : t₁' ≅ 𝟙 P') (e₂ : t₂ ≅ 𝟙 Q) (e₂' : t₂' ≅ 𝟙 Q') (n : X ≫ a' ≅ a ≫ Z)
    (N₁ : X ≫ t₁' ≅ t₁ ≫ X) (hN₁ : N₁.hom = X ◁ e₁'.hom ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ e₁.inv ▷ X)
    (N₂ : Z ≫ t₂' ≅ t₂ ≫ Z) (hN₂ : N₂.hom = Z ◁ e₂'.hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ e₂.inv ▷ Z) :
    X ◁ (whiskerRightIso e₁' (𝟙 P' ≫ a') ≪≫ λ_ _ ≪≫ λ_ a' ≪≫ (ρ_ a').symm ≪≫
        whiskerLeftIso a' (e₂'.symm ≪≫ (ρ_ t₂').symm)).hom ≫
        (pasteNat n (pasteNat N₂ (ρ_ Z ≪≫ (λ_ Z).symm))).hom =
      (pasteNat N₁ (pasteNat (ρ_ X ≪≫ (λ_ X).symm)
          ((Iso.refl (X ≫ a')).symm ≪≫ n ≪≫ Iso.refl (a ≫ Z)))).hom ≫
        (whiskerRightIso e₁ (𝟙 P ≫ a) ≪≫ λ_ _ ≪≫ λ_ a ≪≫ (ρ_ a).symm ≪≫
          whiskerLeftIso a (e₂.symm ≪≫ (ρ_ t₂).symm)).hom ▷ Z := by
  calc _ = 𝟙 _ ⊗≫ X ◁ (e₁'.hom ▷ (𝟙 P' ≫ a')) ⊗≫
          ((X ≫ a') ◁ e₂'.inv ≫ n.hom ▷ t₂' ≫ (a ≫ Z) ◁ e₂'.hom) ⊗≫ a ◁ (e₂.inv ▷ Z) ⊗≫
          𝟙 ((a ≫ t₂ ≫ 𝟙 Q) ≫ Z) := by
          simp only [pasteNat, hN₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
            whiskerLeftIso_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ X ◁ (e₁'.hom ▷ (𝟙 P' ≫ a')) ⊗≫ n.hom ▷ 𝟙 Q' ⊗≫ a ◁ (e₂.inv ▷ Z) ⊗≫
          𝟙 ((a ≫ t₂ ≫ 𝟙 Q) ≫ Z) := by rw [core_cancel']
    _ = 𝟙 _ ⊗≫ X ◁ (e₁'.hom ▷ (𝟙 P' ≫ a')) ⊗≫
          (e₁.inv ▷ (X ≫ a') ≫ t₁ ◁ n.hom ≫ e₁.hom ▷ (a ≫ Z)) ⊗≫ a ◁ (e₂.inv ▷ Z) ⊗≫
          𝟙 ((a ≫ t₂ ≫ 𝟙 Q) ≫ Z) := by rw [core_cancel]; bicategory
    _ = _ := by
          simp only [pasteNat, hN₁, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
            whiskerLeftIso_hom, Iso.refl_hom, Iso.refl_inv]
          bicategory

/-- The modification law of `ω` for the identity data. -/
theorem law_omega_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S.tensorHom (S.tensorHom f g) h ◁ (omega A' B' C').hom ≫
        (pasteNat (S.assocNat f g h)
          (pasteNat (S.tensorNat (idNat f) (tensorComparisonNat (chiHom S) g h))
            (tensorComparisonNat (chiHom S) f (S.tensorHom g h)))).hom =
      (pasteNat (S.tensorNat (tensorComparisonNat (chiHom S) f g) (idNat h))
          (pasteNat (tensorComparisonNat (chiHom S) (S.tensorHom f g) h)
            ((Pseudofunctor.id M).mapSquare (S.assocNat f g h)))).hom ≫
        (omega A B C).hom ▷ S.tensorHom f (S.tensorHom g h) := by
  refine core_omega_nat (S.tensorIdIso (S.tensorObj A B) C)
    (S.tensorIdIso (S.tensorObj A' B') C') (S.tensorIdIso A (S.tensorObj B C))
    (S.tensorIdIso A' (S.tensorObj B' C')) (S.assocNat f g h) _ ?_ _ ?_
  · exact core_tensorNat S.tensor (S.tensorHom f g ×ₘ h) _ (Prod.ext rfl rfl)
  · exact core_tensorNat S.tensor (f ×ₘ S.tensorHom g h) _ (Prod.ext rfl rfl)

/-- The modification law of `γ` for the identity data. -/
theorem law_gamma_naturality {A A' : M} (f : A ⟶ A') :
    S.tensorHom (𝟙 U.unit) f ◁ (gamma (U := U) A').hom ≫
        (pasteNat (S.tensorNat (λ_ (𝟙 U.unit) ≪≫ (ρ_ (𝟙 U.unit)).symm ≪≫
            whiskerLeftIso (𝟙 U.unit) ((Pseudofunctor.id M).mapId U.unit).symm) (idNat f))
          (pasteNat (tensorComparisonNat (chiHom S) (𝟙 U.unit) f)
            ((Pseudofunctor.id M).mapSquare (U.lNat f)))).hom =
      (U.lNat f).hom ≫ (gamma A).hom ▷ f := by
  refine core_gamma_nat (S.tensorIdIso U.unit A) (S.tensorIdIso U.unit A') (U.lNat f) _ ?_
  refine core_tensorNat S.tensor (𝟙 U.unit ×ₘ f) _ (Prod.ext ?_ rfl)
  change (λ_ (𝟙 U.unit)).hom ≫ (ρ_ (𝟙 U.unit)).inv ≫ 𝟙 U.unit ◁ 𝟙 (𝟙 U.unit) =
    (ρ_ (𝟙 U.unit)).hom ≫ (λ_ (𝟙 U.unit)).inv
  simp [unitors_equal, unitors_inv_equal]

/-- The modification law of `δ` for the identity data. -/
theorem law_delta_naturality {A A' : M} (f : A ⟶ A') :
    S.tensorHom f (𝟙 U.unit) ◁ (delta (U := U) A').hom ≫ (U.rNat f).hom =
      (pasteNat (S.tensorNat (idNat f) (λ_ (𝟙 U.unit) ≪≫ (ρ_ (𝟙 U.unit)).symm ≪≫
            whiskerLeftIso (𝟙 U.unit) ((Pseudofunctor.id M).mapId U.unit).symm))
          (pasteNat (tensorComparisonNat (chiHom S) f (𝟙 U.unit))
            ((Pseudofunctor.id M).mapSquare (U.rNat f)))).hom ≫ (delta A).hom ▷ f := by
  refine core_delta_nat (S.tensorIdIso A U.unit) (S.tensorIdIso A' U.unit) (U.rNat f) _ ?_
  refine core_tensorNat S.tensor (f ×ₘ 𝟙 U.unit) _ (Prod.ext rfl ?_)
  change (λ_ (𝟙 U.unit)).hom ≫ (ρ_ (𝟙 U.unit)).inv ≫ 𝟙 U.unit ◁ 𝟙 (𝟙 U.unit) =
    (ρ_ (𝟙 U.unit)).hom ≫ (λ_ (𝟙 U.unit)).inv
  simp [unitors_equal, unitors_inv_equal]

variable (U) in
/-- The identity monoidal homomorphism data of `M`. -/
def monoidalId : MonoidalHomomorphismData U U where
  toPseudofunctor := Pseudofunctor.id M
  χ := chi S
  ι := Bicategory.Equivalence.id U.unit
  ω := omega
  ω_naturality := law_omega_naturality
  γ := gamma
  γ_naturality := law_gamma_naturality
  δ := delta
  δ_naturality := law_delta_naturality

/-- The modification law of a unitor cell `u` over plain cells, `n` the square of `b`. -/
theorem core_u {P P' Q Q' : M} {x : P ⟶ P'} {b' : P' ⟶ Q'} {b : P ⟶ Q} {y : Q ⟶ Q'}
    (n : x ≫ b' ≅ b ≫ y) :
    x ◁ (ρ_ b' ≪≫ (λ_ b').symm).hom ≫ (pasteNat (ρ_ x ≪≫ (λ_ x).symm)
        ((Iso.refl (x ≫ b')).symm ≪≫ n ≪≫ Iso.refl (b ≫ y))).hom =
      (pasteNat n (ρ_ y ≪≫ (λ_ y).symm)).hom ≫ (ρ_ b ≪≫ (λ_ b).symm).hom ▷ y := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The modification law of `u = ρ ≪≫ λ⁻¹` for the identity data. -/
theorem law_u_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom f g ◁ (idNat (Sm.braiding.bApp A' B')).hom ≫
        (pasteNat (tensorComparisonNat (chiHom S) f g)
          ((Pseudofunctor.id M).mapSquare (Sm.braiding.bNat f g))).hom =
      (pasteNat (Sm.braiding.bNat f g) (tensorComparisonNat (chiHom S) g f)).hom ≫
        (idNat (Sm.braiding.bApp A B)).hom ▷ S.tensorHom g f := by
  exact core_u (Sm.braiding.bNat f g)

variable (Sm) in
/-- The identity braided monoidal homomorphism data of `M`: `u = ρ ≪≫ λ⁻¹`. -/
def braidedId : BraidedMonoidalHomomorphismData Sm.toBraidedMonoidalBicategory
    Sm.toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := monoidalId U
  u A B := idNat (Sm.braiding.bApp A B)
  u_naturality := law_u_naturality

variable (Sm) in
/-- (SHA1) for the identity data. -/
theorem law_sha1 (A B : M) :
    (Sm.syllepsis.fullTwistIso A B).hom ▷ 𝟙 (S.tensorObj A B) ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ _ ◁ (idNat (Sm.braiding.bApp B A)).hom ≫ (α_ _ _ _).inv ≫
      (idNat (Sm.braiding.bApp A B)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      𝟙 (S.tensorObj A B) ◁ (((Pseudofunctor.id M).mapComp _ _).inv ≫
        (Sm.syllepsis.fullTwistIso A B).hom ≫ ((Pseudofunctor.id M).mapId _).hom) ≫
      (ρ_ _).hom := by
  exact core_sha1 _ _ _

variable (Sm) in
/-- The *identity symmetric monoidal homomorphism* data `id_M` of a symmetric monoidal
bicategory `M`: the identity homomorphism of the underlying bicategory; `χ` the identity
transformation of `⊗`, whose components are identity 1-cells and whose naturality cells are
unit constraints; `ι` the identity 1-cell of the unit object; and the cells `ω`, `γ`, `δ`, `u`
built from unit constraints alone, with a tensor product of identity 1-cells identified with
the identity 1-cell through the unit comparison of `⊗`.

See more: schommer-pries-thesis-2d-extended-tqft p.125 -/
def symId : SymmetricMonoidalHomomorphismData Sm Sm where
  toBraidedMonoidalHomomorphismData := braidedId Sm
  sha1 := law_sha1 Sm

/-- The underlying homomorphism of `symId Sm` is `Pseudofunctor.id M`. -/
theorem symId_toPseudofunctor : (symId Sm).toPseudofunctor = Pseudofunctor.id M := rfl

/-- The unitor cell `ρ ≪≫ λ⁻¹` of `x` is a transport square along reflexivity. -/
theorem isTransportSquare_idNat {X Y : M} (x : X ⟶ Y) :
    IsTransportSquare (x := x) (y := x) rfl rfl (Iso.refl (𝟙 X)) (Iso.refl (𝟙 Y)) (idNat x) :=
  ⟨rfl, Iso.ext <| by
    change (ρ_ x).hom ≫ (λ_ x).inv =
      x ◁ 𝟙 (𝟙 Y) ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ 𝟙 (𝟙 X) ▷ x ≫ 𝟙 X ◁ 𝟙 x
    simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]⟩

/-- A square `n` whose sides are identified with identities by `ec, ec'` is a transport square
along reflexivity when it is the unitor cell conjugated by `ec, ec'`. -/
theorem core_ts {X Y : M} {x : X ⟶ Y} {c : X ⟶ X} {c' : Y ⟶ Y} (ec : c ≅ 𝟙 X) (ec' : c' ≅ 𝟙 Y)
    (n : x ≫ c' ≅ c ≫ x) (h : n.hom = x ◁ ec'.hom ≫ (ρ_ x).hom ≫ (λ_ x).inv ≫ ec.inv ▷ x) :
    IsTransportSquare (x := x) (y := x) rfl rfl ec ec' n :=
  ⟨rfl, Iso.ext <| by
    refine h.trans ?_
    change _ = x ◁ ec'.hom ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ ec.inv ▷ x ≫ c ◁ 𝟙 x
    simp only [whiskerLeft_id, Category.comp_id, Category.assoc]⟩

/-- `ω`'s transport-square equation over plain cells: `m, m'` are identity cells, `e, e'` the
unit comparisons. -/
theorem core_omega {P Q : M} (a : P ⟶ Q) {t : P ⟶ P} {t' : Q ⟶ Q} (m : t ≅ t)
    (hm : m.hom = 𝟙 t) (m' : t' ≅ t') (hm' : m'.hom = 𝟙 t') (e : t ≅ 𝟙 P) (e' : t' ≅ 𝟙 Q) :
    ((whiskerRightIso e (𝟙 P ≫ a) ≪≫ λ_ (𝟙 P ≫ a) ≪≫ λ_ a ≪≫ (ρ_ a).symm ≪≫
        whiskerLeftIso a (e'.symm ≪≫ (ρ_ t').symm)).symm ≪≫ (α_ t (𝟙 P) a).symm).hom =
      a ◁ (whiskerRightIso (m' ≪≫ e') (𝟙 Q) ≪≫ whiskerLeftIso (𝟙 Q) (Iso.refl (𝟙 Q)) ≪≫
          λ_ (𝟙 Q)).hom ≫ (ρ_ a).hom ≫ (λ_ a).inv ≫
        (whiskerRightIso (m ≪≫ e) (𝟙 P) ≪≫ whiskerLeftIso (𝟙 P) (Iso.refl (𝟙 P)) ≪≫
          λ_ (𝟙 P)).inv ▷ a := by
  have hmi : m.inv = 𝟙 t := by rw [← Iso.hom_inv_id m, hm, Category.id_comp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv,
    hm', hmi]
  bicategory

/-- `γ`'s transport-square equation over plain cells. -/
theorem core_gamma {P Q : M} (l : P ⟶ Q) {t : P ⟶ P} (m : t ≅ t) (hm : m.hom = 𝟙 t)
    (e : t ≅ 𝟙 P) :
    (ρ_ l ≪≫ ((λ_ l).symm ≪≫ (λ_ (𝟙 P ≫ l)).symm ≪≫ whiskerRightIso e.symm (𝟙 P ≫ l)) ≪≫
        (α_ t (𝟙 P) l).symm).hom =
      l ◁ (Iso.refl (𝟙 Q)).hom ≫ (ρ_ l).hom ≫ (λ_ l).inv ≫
        (whiskerRightIso (m ≪≫ e) (𝟙 P) ≪≫ whiskerLeftIso (𝟙 P) (Iso.refl (𝟙 P)) ≪≫
          λ_ (𝟙 P)).inv ▷ l := by
  have hmi : m.inv = 𝟙 t := by rw [← Iso.hom_inv_id m, hm, Category.id_comp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv,
    hmi]
  bicategory

/-- `δ`'s transport-square equation over plain cells. -/
theorem core_delta {P Q : M} (r : P ⟶ Q) {t : P ⟶ P} (m : t ≅ t) (hm : m.hom = 𝟙 t)
    (e : t ≅ 𝟙 P) :
    (ρ_ r ≪≫ (whiskerRightIso e (𝟙 P ≫ r) ≪≫ λ_ (𝟙 P ≫ r) ≪≫ λ_ r).symm ≪≫
        (α_ t (𝟙 P) r).symm).hom =
      r ◁ (Iso.refl (𝟙 Q)).hom ≫ (ρ_ r).hom ≫ (λ_ r).inv ≫
        (whiskerRightIso (m ≪≫ e) (𝟙 P) ≪≫ whiskerLeftIso (𝟙 P) (Iso.refl (𝟙 P)) ≪≫
          λ_ (𝟙 P)).inv ▷ r := by
  have hmi : m.inv = 𝟙 t := by rw [← Iso.hom_inv_id m, hm, Category.id_comp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv,
    hmi]
  bicategory

/-- `symId Sm` is strict. -/
theorem law_symId_isStrict : (symId Sm).IsStrict := by
  refine
    { mapId_eq := fun _ => ⟨rfl, rfl⟩
      mapComp_eq := fun _ _ => ⟨rfl, rfl⟩
      tensor_obj := fun _ _ => rfl
      χ_app := fun _ _ => rfl
      χ_naturality := fun _ _ => isTransportSquare_idNat _
      unit_obj := rfl
      ι_hom := rfl
      u_eq := fun _ _ => isTransportSquare_idNat _
      ω_eq := fun _ _ _ => core_ts _ _ _
        (core_omega _ _ (S.tensor.map₂_id _) _ (S.tensor.map₂_id _) _ _)
      γ_eq := fun _ => core_ts _ _ _ (core_gamma _ _ (S.tensor.map₂_id _) _)
      δ_eq := fun _ => core_ts _ _ _ (core_delta _ _ (S.tensor.map₂_id _) _) }

/-- The identity `id X` of a bundled symmetric monoidal bicategory (the field `id` of
`SymmetricMonoidalBicat.TricategoryData`). -/
def bicatId (X : SymmetricMonoidalBicat.{w₁, v₁, u₁}) :
    SymmetricMonoidalHomomorphismData X.str X.str :=
  symId X.str

/-- The field `id_toPseudofunctor` of `SymmetricMonoidalBicat.TricategoryData` for `bicatId`. -/
theorem bicatId_toPseudofunctor (X : SymmetricMonoidalBicat.{w₁, v₁, u₁}) :
    (bicatId X).toPseudofunctor = Pseudofunctor.id X.carrier := rfl

/-- The field `id_isStrict` of `SymmetricMonoidalBicat.TricategoryData` for `bicatId`. -/
theorem bicatId_isStrict (X : SymmetricMonoidalBicat.{w₁, v₁, u₁}) : (bicatId X).IsStrict :=
  law_symId_isStrict

end SymBicatId
