/-
The identity monoidal homomorphism data of a monoidal bicategory satisfy the unit axiom (HTA2).
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA

/-!
# The identity homomorphism satisfies (HTA2)

For a monoidal bicategory `M`, the identity monoidal homomorphism data `SymBicatId.monoidalId`
satisfy the unit axiom (HTA2) of a monoidal homomorphism: `SymBicatId.monoidalId_hta2`.

The left pasting of the axiom consists of the middle 2-unitor `µ` (in the form
`TwoUnitors.μFig`) and of *unit cells*: the naturality squares of the tensor comparison, the
cells `ω`, `γ` of the identity data, the naturality square of the associator at identities and
the cell `δ` of Figure 2.5, which for the identity is a zigzag of the right unitor and so a
unit cell by a triangle identity (`SymBicatId.core_deltaFig`). The cells `δ` and `γ` enter
through tensor products with unit cells of an identity; these are double unit cells again
(`tensorIso13_reduces_right`, `tensorIso13_reduces_left`). The unit cells are removed by the
reduction of `Canon.Lemmas.Bicategory.UnitReduction`; what is left on both sides is `µ`, up to
coherence (`SymBicatId.core_id_hta2`, over plain cells of a bicategory).

## Main results

* `CategoryTheory.Bicategory.tensorIso13_reduces_right`, `tensorIso13_reduces_left`: the tensor
  of two double unit cells `x ≅ x ≫ q ≫ q'` (of two double unit cells `x ≅ q ≫ q' ≫ x`) is a
  double unit cell.
* `SymBicatId.deltaFig_hom`: the cell `δ` of Figure 2.5 for the identity data.
* `SymBicatId.monoidalId_hta2`: (HTA2) for the identity data.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The image of a right double unit cell `x ⟶ x ≫ q ≫ q'` under a pseudofunctor, through its
composition constraints, is the right double unit cell of the images. -/
theorem core_map₂_rightUnit₃ (T : B ⥤ᵖ C) {a b : B} (x : a ⟶ b) {q q' : b ⟶ b} (ε : q ≅ 𝟙 b)
    (ε' : q' ≅ 𝟙 b) (φ : x ⟶ x ≫ q ≫ q')
    (hφ : φ = (ρ_ x).inv ≫ x ◁ ((λ_ (𝟙 b)).inv ≫ ε.inv ▷ 𝟙 b ≫ q ◁ ε'.inv)) :
    T.map₂ φ ≫ (T.mapComp x (q ≫ q')).hom ≫ T.map x ◁ (T.mapComp q q').hom =
      (ρ_ (T.map x)).inv ≫ T.map x ◁ ((λ_ (𝟙 (T.obj b))).inv ≫
        (T.map₂Iso ε ≪≫ T.mapId b).inv ▷ 𝟙 (T.obj b) ≫
        T.map q ◁ (T.map₂Iso ε' ≪≫ T.mapId b).inv) := by
  subst hφ
  have h : ∀ {a b : B} (p : a ⟶ b), T.map₂ (ρ_ p).inv ≫ (T.mapComp p (𝟙 b)).hom =
      (ρ_ (T.map p)).inv ≫ T.map p ◁ (T.mapId b).inv := by
    intro a b p
    rw [Pseudofunctor.mapComp_id_right_hom, ← T.map₂_comp_assoc, Iso.inv_hom_id, T.map₂_id,
      Category.id_comp]
  simp [reassoc_of% h]
  rw [whisker_exchange_assoc]
  simp

/-- The image of an inverse left unit cell `y ⟶ q ≫ y` under a pseudofunctor, through its
composition constraint, is the inverse left unit cell of the images. -/
theorem core_map₂_leftUnit_inv (T : B ⥤ᵖ C) {a b : B} {q : a ⟶ a} (y : a ⟶ b) (ε : q ≅ 𝟙 a) :
    T.map₂ ((λ_ y).inv ≫ ε.inv ▷ y) ≫ (T.mapComp q y).hom =
      (λ_ (T.map y)).inv ≫ (T.map₂Iso ε ≪≫ T.mapId a).inv ▷ T.map y := by
  have h : T.map₂ (λ_ y).inv ≫ (T.mapComp (𝟙 a) y).hom =
      (λ_ (T.map y)).inv ≫ (T.mapId a).inv ▷ T.map y := by
    rw [← cancel_epi (T.map₂ (λ_ y).hom), T.map₂_hom_inv_assoc,
      Pseudofunctor.map₂_left_unitor]
    simp
  simp [reassoc_of% h]

/-- The image of a left double unit cell `x ⟶ q ≫ q' ≫ x` under a pseudofunctor, through its
composition constraints, is the left double unit cell of the images. -/
theorem core_map₂_leftUnit₃ (T : B ⥤ᵖ C) {a b : B} (x : a ⟶ b) {q q' : a ⟶ a} (ε : q ≅ 𝟙 a)
    (ε' : q' ≅ 𝟙 a) (φ : x ⟶ q ≫ q' ≫ x)
    (hφ : φ = (λ_ x).inv ≫ ε'.inv ▷ x ≫ (λ_ (q' ≫ x)).inv ≫ ε.inv ▷ (q' ≫ x)) :
    T.map₂ φ ≫ (T.mapComp q (q' ≫ x)).hom ≫ T.map q ◁ (T.mapComp q' x).hom =
      (λ_ (T.map x)).inv ≫ (T.map₂Iso ε' ≪≫ T.mapId a).inv ▷ T.map x ≫
        (λ_ (T.map q' ≫ T.map x)).inv ≫
        (T.map₂Iso ε ≪≫ T.mapId a).inv ▷ (T.map q' ≫ T.map x) := by
  subst hφ
  have k₁ := core_map₂_leftUnit_inv T x ε'
  have k₂ := core_map₂_leftUnit_inv T (q' ≫ x) ε
  calc _ = T.map₂ ((λ_ x).inv ≫ ε'.inv ▷ x) ≫ (T.map₂ ((λ_ (q' ≫ x)).inv ≫ ε.inv ▷ (q' ≫ x)) ≫
          (T.mapComp q (q' ≫ x)).hom) ≫ T.map q ◁ (T.mapComp q' x).hom := by
        simp only [T.map₂_comp, Category.assoc]
    _ = (T.map₂ ((λ_ x).inv ≫ ε'.inv ▷ x) ≫ (T.mapComp q' x).hom) ≫
          (λ_ (T.map q' ≫ T.map x)).inv ≫
          (T.map₂Iso ε ≪≫ T.mapId a).inv ▷ (T.map q' ≫ T.map x) := by
        rw [k₂]
        simp only [Category.assoc]
        rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc (T.mapComp q' x).hom]
    _ = _ := by rw [k₁]; simp only [Category.assoc]

end Pseudofunctor

section Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- A right double unit cell followed by the trivialisations is the unit cell of identities. -/
theorem core_rightUnit₃_cancel {a b : C} (x : a ⟶ b) {t t' : b ⟶ b} (E : t ≅ 𝟙 b)
    (E' : t' ≅ 𝟙 b) :
    ((ρ_ x).inv ≫ x ◁ ((λ_ (𝟙 b)).inv ≫ E.inv ▷ 𝟙 b ≫ t ◁ E'.inv)) ≫
        x ◁ (E.hom ▷ t' ≫ 𝟙 b ◁ E'.hom) =
      (ρ_ x).inv ≫ x ◁ (λ_ (𝟙 b)).inv := by
  rw [Category.assoc, ← whiskerLeft_comp]
  congr 2
  calc _ = (λ_ (𝟙 b)).inv ≫ E.inv ▷ 𝟙 b ≫ (t ◁ E'.inv ≫ E.hom ▷ t') ≫ 𝟙 b ◁ E'.hom := by
        simp only [Category.assoc]
    _ = _ := by rw [whisker_exchange]; simp

/-- A left double unit cell followed by the trivialisations is the unit cell of identities. -/
theorem core_leftUnit₃_cancel {a b : C} (x : a ⟶ b) {t t' : a ⟶ a} (E : t ≅ 𝟙 a)
    (E' : t' ≅ 𝟙 a) :
    ((λ_ x).inv ≫ E'.inv ▷ x ≫ (λ_ (t' ≫ x)).inv ≫ E.inv ▷ (t' ≫ x)) ≫
        E.hom ▷ (t' ≫ x) ≫ 𝟙 a ◁ E'.hom ▷ x =
      (λ_ x).inv ≫ (λ_ (𝟙 a ≫ x)).inv := by
  calc _ = (λ_ x).inv ≫ E'.inv ▷ x ≫ (λ_ (t' ≫ x)).inv ≫ 𝟙 a ◁ E'.hom ▷ x := by simp
    _ = (λ_ x).inv ≫ (E'.inv ▷ x ≫ E'.hom ▷ x) ≫ (λ_ (𝟙 a ≫ x)).inv := by
        rw [← leftUnitor_inv_naturality]; simp only [Category.assoc]
    _ = _ := by simp

end Plain

section Tensor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The tensor of two right double unit cells `x ≅ x ≫ q ≫ q'` is a right double unit cell. -/
theorem tensorIso13_reduces_right {a a' b b' : M} {x : a ⟶ a'} {q₁ q₁' : a' ⟶ a'} {y : b ⟶ b'}
    {q₂ q₂' : b' ⟶ b'} [Triv q₁] [Triv q₁'] [Triv q₂] [Triv q₂'] (e₁ : x ≅ x ≫ q₁ ≫ q₁')
    (e₂ : y ≅ y ≫ q₂ ≫ q₂')
    (h₁ : e₁.hom = (ρ_ x).inv ≫ x ◁ ((λ_ (𝟙 a')).inv ≫ (Triv.iso (t := q₁)).inv ▷ 𝟙 a' ≫
      q₁ ◁ (Triv.iso (t := q₁')).inv))
    (h₂ : e₂.hom = (ρ_ y).inv ≫ y ◁ ((λ_ (𝟙 b')).inv ≫ (Triv.iso (t := q₂)).inv ▷ 𝟙 b' ≫
      q₂ ◁ (Triv.iso (t := q₂')).inv)) :
    Reduces (S.tensorIso13 e₁ e₂).hom
      ((ρ_ (S.tensorHom x y)).inv ≫ S.tensorHom x y ◁ (λ_ (𝟙 (S.tensorObj a' b'))).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, Category.id_comp]
  have key := core_map₂_rightUnit₃ S.tensor (x ×ₘ y) (Iso.prod Triv.iso Triv.iso)
    (Iso.prod Triv.iso Triv.iso) (e₁.hom ×ₘ e₂.hom) (Prod.ext h₁ h₂)
  refine (congrArg (· ≫ S.tensorHom x y ◁ ((Triv.iso (t := S.tensorHom q₁ q₂)).hom ▷
    S.tensorHom q₁' q₂' ≫ 𝟙 _ ◁ (Triv.iso (t := S.tensorHom q₁' q₂')).hom)) key).trans ?_
  exact core_rightUnit₃_cancel (S.tensorHom x y) _ _

/-- The tensor of two left double unit cells `x ≅ q ≫ q' ≫ x` is a left double unit cell. -/
theorem tensorIso13_reduces_left {a a' b b' : M} {x : a ⟶ a'} {q₁ q₁' : a ⟶ a} {y : b ⟶ b'}
    {q₂ q₂' : b ⟶ b} [Triv q₁] [Triv q₁'] [Triv q₂] [Triv q₂'] (e₁ : x ≅ q₁ ≫ q₁' ≫ x)
    (e₂ : y ≅ q₂ ≫ q₂' ≫ y)
    (h₁ : e₁.hom = (λ_ x).inv ≫ (Triv.iso (t := q₁')).inv ▷ x ≫ (λ_ (q₁' ≫ x)).inv ≫
      (Triv.iso (t := q₁)).inv ▷ (q₁' ≫ x))
    (h₂ : e₂.hom = (λ_ y).inv ≫ (Triv.iso (t := q₂')).inv ▷ y ≫ (λ_ (q₂' ≫ y)).inv ≫
      (Triv.iso (t := q₂)).inv ▷ (q₂' ≫ y)) :
    Reduces (S.tensorIso13 e₁ e₂).hom
      ((λ_ (S.tensorHom x y)).inv ≫ (λ_ (𝟙 (S.tensorObj a b) ≫ S.tensorHom x y)).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    whiskerLeft_id, Category.id_comp, Category.comp_id]
  have key := core_map₂_leftUnit₃ S.tensor (x ×ₘ y) (Iso.prod Triv.iso Triv.iso)
    (Iso.prod Triv.iso Triv.iso) (e₁.hom ×ₘ e₂.hom) (Prod.ext h₁ h₂)
  refine (congrArg (· ≫ (Triv.iso (t := S.tensorHom q₁ q₂)).hom ▷
    (S.tensorHom q₁' q₂' ≫ S.tensorHom x y) ≫
    𝟙 _ ◁ (Triv.iso (t := S.tensorHom q₁' q₂')).hom ▷ S.tensorHom x y) key).trans ?_
  exact core_leftUnit₃_cancel (S.tensorHom x y) _ _

end Tensor

end CategoryTheory.Bicategory

namespace SymBicatId

section Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The cell `δ` of Figure 2.5 over plain cells, for an adjoint equivalence `r ⊣ r'` with
inverted unit `η` and counit `ε`, a trivialised cell `t` and the Data's `δ` a unit cell: it is
a right unit cell, by the triangle identity. -/
theorem core_deltaFig {P Q : C} {r : P ⟶ Q} {r' : Q ⟶ P} {t : P ⟶ P} (η : r ≫ r' ≅ 𝟙 P)
    (ε : r' ≫ r ≅ 𝟙 Q) (htri : rightZigzag η.inv ε.hom = (ρ_ r').hom ≫ (λ_ r').inv)
    (e : t ≅ 𝟙 P) (u : r ≫ r' ≅ 𝟙 P) (hu : u.hom = η.hom) :
    ((λ_ r').symm ≪≫ whiskerRightIso ε.symm r' ≪≫ α_ r' r r' ≪≫
      whiskerLeftIso r' (whiskerRightIso
          (whiskerRightIso e (𝟙 P ≫ r) ≪≫ λ_ (𝟙 P ≫ r) ≪≫ λ_ r).symm r' ≪≫
        α_ t (𝟙 P ≫ r) r' ≪≫
        whiskerLeftIso t (α_ (𝟙 P) r r' ≪≫ whiskerLeftIso (𝟙 P) u ≪≫ ρ_ (𝟙 P)))).hom =
      (ρ_ r').inv ≫ r' ◁ ((λ_ (𝟙 P)).inv ≫ e.inv ▷ 𝟙 P) := by
  have htri' : r' ◁ η.inv ≫ (α_ r' r r').inv ≫ ε.hom ▷ r' = (ρ_ r').hom ≫ (λ_ r').inv := by
    rw [← htri]; unfold rightZigzag; bicategory
  have h₁ : (λ_ r').inv ≫ ε.inv ▷ r' ≫ (α_ r' r r').hom ≫ r' ◁ η.hom = (ρ_ r').inv := by
    rw [← cancel_epi (ρ_ r').hom, Iso.hom_inv_id, ← Category.assoc (ρ_ r').hom, ← htri']
    simp
  have hX : (((λ_ r).inv ≫ (λ_ (𝟙 P ≫ r)).inv) ≫ e.inv ▷ (𝟙 P ≫ r)) ▷ r' ≫
      (α_ t (𝟙 P ≫ r) r').hom ≫ t ◁ ((α_ (𝟙 P) r r').hom ≫ 𝟙 P ◁ η.hom ≫ (ρ_ (𝟙 P)).hom) =
      η.hom ≫ (λ_ (𝟙 P)).inv ≫ e.inv ▷ 𝟙 P := by
    calc _ = 𝟙 _ ⊗≫ (e.inv ▷ (r ≫ r') ≫ t ◁ η.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 P ◁ η.hom ≫ e.inv ▷ 𝟙 P) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by bicategory
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
    whiskerRightIso_inv, hu]
  rw [hX, ← h₁]
  simp only [whiskerLeft_comp, Category.assoc]

/-- (HTA2) for identity data, over plain cells: `c₀`, `c₁`, `c₂`, `T₁`, …, `T₄` are
trivialised unit cells, `n₁`, `n₄`, `n₅` unit squares, `d`, `w`, `g` double unit cells and
`m` an arbitrary 2-cell. After the reduction of the unit cells both pastings are `m`, up to
coherence. -/
theorem core_id_hta2 {P₀ P₁ P₂ : C} {c₀ : P₀ ⟶ P₀} {R : P₀ ⟶ P₁} {a : P₁ ⟶ P₂} {L : P₂ ⟶ P₀}
    {c₁ T₁ T₂ : P₁ ⟶ P₁} {T₃ T₄ c₂ : P₂ ⟶ P₂}
    [Triv c₀] [Triv c₁] [Triv c₂] [Triv T₁] [Triv T₂] [Triv T₃] [Triv T₄]
    (n₁ : c₀ ≫ R ⟶ R ≫ c₁) (hn₁ : Reduces n₁ ((λ_ R).hom ≫ (ρ_ R).inv))
    (y₁ : R ⟶ R) (hy₁ : y₁ = 𝟙 R)
    (d : R ⟶ R ≫ T₁ ≫ T₂) (hd : Reduces d ((ρ_ R).inv ≫ R ◁ (λ_ (𝟙 P₁)).inv))
    (w : T₂ ≫ c₁ ≫ a ⟶ a ≫ T₃ ≫ c₂)
    (hw : Reduces w ((λ_ (𝟙 P₁ ≫ a)).hom ≫ (λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ (ρ_ (𝟙 P₂)).inv))
    (n₄ : T₁ ≫ a ⟶ a ≫ T₄) (hn₄ : Reduces n₄ ((λ_ a).hom ≫ (ρ_ a).inv))
    (n₅ : c₂ ≫ L ⟶ L ≫ c₀) (hn₅ : Reduces n₅ ((λ_ L).hom ≫ (ρ_ L).inv))
    (y₅ : L ⟶ L) (hy₅ : y₅ = 𝟙 L)
    (g : T₄ ≫ T₃ ≫ L ⟶ L) (hg : Reduces g ((λ_ (𝟙 P₂ ≫ L)).hom ≫ (λ_ L).hom))
    (m : R ≫ a ≫ L ⟶ 𝟙 P₀) (m' : R ≫ a ≫ L ⟶ 𝟙 P₀) (hm : m' = m) :
    (𝟙 _ ⊗≫ (n₁ ≫ y₁ ▷ c₁) ▷ (a ≫ L) ⊗≫ d ▷ (c₁ ≫ a ≫ L) ⊗≫ (R ≫ T₁) ◁ w ▷ L ⊗≫
      R ◁ n₄ ▷ (T₃ ≫ c₂ ≫ L) ⊗≫ (R ≫ a ≫ T₄ ≫ T₃) ◁ (n₅ ≫ y₅ ▷ c₀) ⊗≫
      (R ≫ a) ◁ g ▷ c₀ ⊗≫ m ▷ c₀ ⊗≫ 𝟙 _ : c₀ ≫ R ≫ a ≫ L ⟶ c₀) =
      𝟙 _ ⊗≫ c₀ ◁ m' ⊗≫ 𝟙 _ := by
  subst hm hy₁ hy₅
  have hm := Reduces.atom m' rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight,
    Category.comp_id, Category.id_comp]
  apply Reduces.eq_of
  · apply_rules (maxDepth := 200) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · apply_rules (maxDepth := 200) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    bicategory

end Plain

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- The inverse naturality square of the tensor comparison of the identity is a unit square. -/
theorem chiNat_inv_reduces {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    Reduces (f := 𝟙 (S.tensorObj A B) ≫ S.tensorHom f g)
      (g := S.tensorHom f g ≫ 𝟙 (S.tensorObj A' B')) ((monoidalId U).χNat f g).inv
      ((λ_ (S.tensorHom f g)).hom ≫ (ρ_ (S.tensorHom f g)).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  exact Category.comp_id _

/-- The cell `δ` of Figure 2.5 for the identity is a right double unit cell. -/
theorem deltaFig_hom (A : M) :
    ((monoidalId U).δFig A).hom = (ρ_ (U.rInvApp A)).inv ≫ U.rInvApp A ◁ ((λ_ (𝟙 _)).inv ≫
      (Triv.iso (t := S.tensorHom (𝟙 A) (𝟙 U.unit))).inv ▷ 𝟙 _ ≫
      S.tensorHom (𝟙 A) (𝟙 U.unit) ◁ (Triv.iso (t := 𝟙 (S.tensorObj A U.unit))).inv) := by
  rw [Triv.iso_tensorHom_id, Triv.iso_id]
  simp only [Iso.refl_inv, whiskerLeft_id, Category.comp_id]
  exact core_deltaFig (U.rUnitIso A) (U.rCounitIso A)
    (U.rightUnitor.appAdjunction A).right_triangle (S.tensorIdIso A U.unit) _
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The cell `δ ⊗ 1` of the identity is a right double unit cell. -/
theorem tensorIso13_deltaFig_reduces (A B : M) :
    Reduces (f := S.tensorHom (U.rInvApp A) (𝟙 B))
      (g := S.tensorHom (U.rInvApp A) (𝟙 B) ≫
        S.tensorHom (S.tensorHom (𝟙 A) (𝟙 U.unit)) (𝟙 B) ≫
        S.tensorHom (𝟙 (S.tensorObj A U.unit)) (𝟙 B))
      (S.tensorIso13 ((monoidalId U).δFig A) (λ_ (𝟙 B ≫ 𝟙 B) ≪≫ λ_ (𝟙 B)).symm).hom
      ((ρ_ (S.tensorHom (U.rInvApp A) (𝟙 B))).inv ≫
        S.tensorHom (U.rInvApp A) (𝟙 B) ◁ (λ_ (𝟙 _)).inv) := by
  refine tensorIso13_reduces_right S (x := U.rInvApp A) (q₁ := S.tensorHom (𝟙 A) (𝟙 U.unit))
    (q₁' := 𝟙 (S.tensorObj A U.unit)) (y := 𝟙 B) (q₂ := 𝟙 B) (q₂' := 𝟙 B)
    ((monoidalId U).δFig A) _ (deltaFig_hom A) ?_
  simp only [Triv.iso_id, Iso.refl_inv, id_whiskerRight, whiskerLeft_id, Category.comp_id,
    Iso.symm_hom, Iso.trans_inv]
  bicategory

/-- The cell `γ` of the identity is a left double unit cell. -/
theorem gamma_hom (B : M) :
    (gamma (U := U) B).hom = (λ_ (U.lApp B)).inv ≫
      (Triv.iso (t := 𝟙 (S.tensorObj U.unit B))).inv ▷ U.lApp B ≫ (λ_ (𝟙 _ ≫ U.lApp B)).inv ≫
      (Triv.iso (t := S.tensorHom (𝟙 U.unit) (𝟙 B))).inv ▷ (𝟙 _ ≫ U.lApp B) := by
  rw [Triv.iso_tensorHom_id, Triv.iso_id]
  simp only [Iso.refl_inv, id_whiskerRight, Category.id_comp, gamma, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom]

/-- The cell `1 ⊗ γ` of the identity is a left double unit cell. -/
theorem tensorIso13_gamma_reduces (A B : M) :
    Reduces (S.tensorIso13 (λ_ (𝟙 A ≫ 𝟙 A) ≪≫ λ_ (𝟙 A)).symm (gamma (U := U) B)).hom
      ((λ_ (S.tensorHom (𝟙 A) (U.lApp B))).inv ≫
        (λ_ (𝟙 _ ≫ S.tensorHom (𝟙 A) (U.lApp B))).inv) := by
  refine tensorIso13_reduces_left S _ _ ?_ (gamma_hom B)
  simp [Triv.iso_id]

/-- The inverse of the cell `1 ⊗ γ` of the identity is a left double unit cell. -/
theorem tensorIso13_gamma_inv_reduces (A B : M) :
    Reduces (S.tensorIso13 (λ_ (𝟙 A ≫ 𝟙 A) ≪≫ λ_ (𝟙 A)).symm (gamma (U := U) B)).inv
      ((λ_ (𝟙 _ ≫ S.tensorHom (𝟙 A) (U.lApp B))).hom ≫
        (λ_ (S.tensorHom (𝟙 A) (U.lApp B))).hom) :=
  Reduces.iso_inv (S.tensorIso13 (λ_ (𝟙 A ≫ 𝟙 A) ≪≫ λ_ (𝟙 A)).symm (gamma (U := U) B))
    (λ_ (𝟙 _ ≫ S.tensorHom (𝟙 A) (U.lApp B)) ≪≫ λ_ (S.tensorHom (𝟙 A) (U.lApp B))).symm
    (tensorIso13_gamma_reduces A B)

/-- The identity monoidal homomorphism data of a monoidal bicategory satisfy (HTA2). -/
theorem monoidalId_hta2 (MB : MonoidalBicategory M) :
    (monoidalId MB.tensorUnit).HTA2 MB MB := by
  intro A B
  exact core_id_hta2 (c₀ := 𝟙 (MB.tensorObj A B))
    (c₁ := 𝟙 (MB.tensorObj (MB.tensorObj A MB.tensorUnit.unit) B))
    (c₂ := 𝟙 (MB.tensorObj A (MB.tensorObj MB.tensorUnit.unit B)))
    (T₁ := MB.tensorHom (MB.tensorHom (𝟙 A) (𝟙 MB.tensorUnit.unit)) (𝟙 B))
    (T₂ := MB.tensorHom (𝟙 (MB.tensorObj A MB.tensorUnit.unit)) (𝟙 B))
    (T₃ := MB.tensorHom (𝟙 A) (𝟙 (MB.tensorObj MB.tensorUnit.unit B)))
    (T₄ := MB.tensorHom (𝟙 A) (MB.tensorHom (𝟙 MB.tensorUnit.unit) (𝟙 B)))
    _ (chiNat_inv_reduces (MB.tensorUnit.rInvApp A) (𝟙 B))
    _ (MB.tensor.map₂_id _)
    _ (tensorIso13_deltaFig_reduces A B)
    _ (omega_reduces A MB.tensorUnit.unit B)
    _ (assocNat_id_reduces MB.toTensorAssociator A MB.tensorUnit.unit B)
    _ (chiNat_inv_reduces (𝟙 A) (MB.tensorUnit.lApp B))
    _ (MB.tensor.map₂_id _)
    _ (tensorIso13_gamma_inv_reduces A B)
    _ _ (by
      change (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (MB.twoUnitors.μFig A B).hom ≫ 𝟙 _ = (MB.twoUnitors.μFig A B).hom
      rw [whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id])

/-- The identity braided monoidal homomorphism data of a symmetric monoidal bicategory satisfy
(HTA2). -/
theorem braidedId_hta2 {MB : MonoidalBicategory M}
    (Sm : SymmetricMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) :
    (braidedId Sm).toMonoidalHomomorphismData.HTA2 MB MB :=
  monoidalId_hta2 MB

end SymBicatId
