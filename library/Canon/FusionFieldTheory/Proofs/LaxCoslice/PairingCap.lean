import Canon.FusionFieldTheory.Proofs.LaxCoslice.InclusionBending
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LeftFoldedSnake
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# A cap under the units with both folded snakes

For an object `x` with an evaluation into the unit and a 1-morphism `f` from the unit to `x`, a
left adjoint of `f` is a bending of a 1-morphism into the second object.  This gives an object
over two labels under the units, with first component `(x, f)`, and a pairing of it which is final
through the inclusion of either component, so it has a folded snake on both sides.

## Main results

* `FusionFieldTheory.UnderUnits.exists_pairingCap`
* `FusionFieldTheory.UnderUnits.exists_hasFoldedSnake`
-/

universe w' v' u' u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace BicatCoslice

variable {B : Type u'} [Bicategory.{w', v'} B] {o : B}

/-- A triangle out of an object renamed along an equality of 1-morphisms. -/
theorem eqToHom_comp_homMk {a : B} {fa fa' : o ⟶ a} (h : fa = fa')
    (e : (⟨a, fa⟩ : BicatCoslice o) = ⟨a, fa'⟩) {Y : BicatCoslice o} (g : a ⟶ Y.obj)
    (c : fa' ≫ g ⟶ Y.hom) :
    eqToHom e ≫ homMk (X := ⟨a, fa'⟩) g c = homMk g (eqToHom h ▷ g ≫ c) := by
  subst h
  simp

/-- A tight triangle with invertible 1-morphism is an isomorphism. -/
theorem IsTight.isIso_arrow {X Y : BicatCoslice o} {g : X.obj ⟶ Y.obj}
    {a : X.hom ≫ g ⟶ Y.hom} (h : IsTight (homMk g a)) (hg : IsInvertible g) :
    IsIso (homMk g a) := by
  have := h.isIso
  obtain ⟨g', ⟨i⟩, ⟨j⟩⟩ := hg
  exact isIso_homMk g g' i.symm j a

/-- A cell conjugate to an identity drops out. -/
theorem conj_id_eq {a b : B} {P Q z : a ⟶ b} (n : P ≅ Q) {e : P ⟶ P} (he : e = 𝟙 P)
    (ν : Q ⟶ z) : n.inv ≫ e ≫ n.hom ≫ ν = ν := by
  subst he
  simp

/-- A cell which factors through a bent one factors through it before bending. -/
theorem comp_bend_eq {a b c : B} {f f₁ : a ⟶ b} {φ : f₁ ⟶ f} {k l : b ⟶ c} {e : k ⟶ k}
    (he : e = 𝟙 k) {P z : a ⟶ c} (n : P ≅ f₁ ≫ k) (i : k ≅ l) {ν : f ≫ l ⟶ z} {δ : P ⟶ z}
    (hφ : φ ▷ l ≫ ν = f₁ ◁ i.inv ≫ n.inv ≫ δ) :
    (n.hom ≫ φ ▷ k ≫ f ◁ e) ≫ f ◁ i.hom ≫ ν = δ := by
  subst he
  simp [← Bicategory.whisker_exchange_assoc, hφ]

/-- An invertible cell and an equality cancel in a triangle of a composite. -/
theorem cancel_cell_eq {a b c d : B} {p p' : a ⟶ c} {f : a ⟶ b} {f' : a ⟶ b} {g : b ⟶ c}
    (n : p ≅ f' ≫ g) (h : f' = f) (κ : p ⟶ p') (k : c ⟶ d) {z : a ⟶ d}
    (β : p' ≫ k ⟶ z) :
    (n.hom ▷ k ≫ (eqToHom h ▷ g) ▷ k ≫ (α_ f g k).hom) ≫
        eqToHom h.symm ▷ (g ≫ k) ≫ (α_ f' g k).inv ≫ (n.inv ≫ κ) ▷ k ≫ β = κ ▷ k ≫ β := by
  subst h
  simp

end BicatCoslice

section Exchange

universe w₁ z₁ w₂ z₂ w₃ z₃ w₄ z₄

variable {T : Type z₁} [Category.{w₁} T] {K₀ : Type z₂} [Category.{w₂} K₀] {K₁ : Type z₃}
  [Category.{w₃} K₁] {D : Type z₄} [Category.{w₄} D] {L : T ⥤ K₀} {R : T ⥤ K₁} {K : K₀ ⥤ K₁}
  {H : K₀ ⥤ D} {Ψ : T ⥤ D}
  {B' : Type u'} [Bicategory.{w', v'} B'] {a b c d : B'} {H₀ : K₀ ⥤ (a ⟶ c)} {H₁ : K₁ ⥤ (a ⟶ c)}
  {G : (a ⟶ b) × T ⥤ K₁} {M : T ⥤ (b ⟶ d)} {k : c ⟶ d}

/-- Two presentations after a common functor, the second with a constant first part. -/
def exchangeAlong (J : K ⋙ H₁ ≅ H₀) (g : a ⟶ b)
    (S : L ⋙ K ≅ ((Functor.const _).obj g).prod' (𝟭 T) ⋙ G)
    (N : (G ⋙ H₁) ⋙ (Bicategory.postcomposing a c d).obj k ≅
      (𝟭 (a ⟶ b)).prod M ⋙ Bicategory.compFunctor a b d) :
    L ⋙ H₀ ⋙ (Bicategory.postcomposing a c d).obj k ≅
      M ⋙ (Bicategory.precomposing a b d).obj g :=
  Functor.isoWhiskerLeft L (Functor.isoWhiskerRight J.symm _) ≪≫
    NatIso.ofComponents (fun t ↦ ((Bicategory.postcomposing a c d).obj k).mapIso
      (H₁.mapIso (S.app t)) ≪≫ N.app (g, t)) fun {t t'} θ ↦ by
        have h₁ := S.hom.naturality θ
        have h₂ : (H₁.map (G.map ((𝟙 g, θ) : ((g, t) : _ × _) ⟶ (g, t')))) ▷ k ≫
              N.hom.app (g, t') =
            N.hom.app (g, t) ≫ (𝟙 g ▷ M.obj t ≫ g ◁ M.map θ) :=
          N.hom.naturality ((𝟙 g, θ) : ((g, t) : _ × _) ⟶ (g, t'))
        change H₁.map (K.map (L.map θ)) ▷ k ≫ H₁.map (S.hom.app t') ▷ k ≫ N.hom.app (g, t') =
          (H₁.map (S.hom.app t) ▷ k ≫ N.hom.app (g, t)) ≫ g ◁ M.map θ
        change K.map (L.map θ) ≫ S.hom.app t' =
          S.hom.app t ≫ G.map ((𝟙 g, θ) : ((g, t) : _ × _) ⟶ (g, t')) at h₁
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          ((Bicategory.comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ k)
            ((H₁.map_comp _ _).symm.trans ((congrArg H₁.map h₁).trans (H₁.map_comp _ _)))).trans
              (Bicategory.comp_whiskerRight _ _ _)))).trans ((Category.assoc _ _ _).trans
                ((congrArg (H₁.map (S.hom.app t) ▷ k ≫ ·) h₂).trans ?_)))
        refine (Category.assoc _ _ _).symm.trans (congrArg ((_ ≫ N.hom.app (g, t)) ≫ ·) ?_)
        rw [Bicategory.id_whiskerRight]
        exact Category.id_comp _

/-- The comparison back, followed by an image. -/
theorem exchangeAlong_inv_comp (J : K ⋙ H₁ ≅ H₀) (g : a ⟶ b)
    (S : L ⋙ K ≅ ((Functor.const _).obj g).prod' (𝟭 T) ⋙ G)
    (N : (G ⋙ H₁) ⋙ (Bicategory.postcomposing a c d).obj k ≅
      (𝟭 (a ⟶ b)).prod M ⋙ Bicategory.compFunctor a b d) (t : T) {q : K₀} (r : L.obj t ⟶ q) :
    (exchangeAlong J g S N).inv.app t ≫ H₀.map r ▷ k =
      N.inv.app (g, t) ≫ H₁.map (S.inv.app t ≫ K.map r) ▷ k ≫ J.hom.app q ▷ k := by
  have h : H₁.map (K.map r) ≫ J.hom.app q = J.hom.app (L.obj t) ≫ H₀.map r :=
    J.hom.naturality r
  change ((N.inv.app (g, t) ≫ H₁.map (S.inv.app t) ▷ k) ≫ J.hom.app (L.obj t) ▷ k) ≫
    H₀.map r ▷ k = _
  simp only [Category.assoc, ← Bicategory.comp_whiskerRight, H₁.map_comp]
  rw [← h]
  simp only [Bicategory.comp_whiskerRight]
  exact (Category.assoc _ _ _).trans (congrArg (N.inv.app (g, t) ≫ ·) (Category.assoc _ _ _).symm)

/-- A factorisation read through a comparison. -/
theorem factor_exchange (Ω : L ⋙ H ≅ Ψ) {t t' : T} (θ : t ⟶ t') {k : K₀} {u : L.obj t' ⟶ k}
    {φ : L.obj t ⟶ k} (hθ : L.map θ ≫ u = φ) {z : D} {β : H.obj k ⟶ z} {c : Ψ.obj t ⟶ z}
    (hφ : H.map φ ≫ β = Ω.hom.app t ≫ c) :
    Ψ.map θ ≫ Ω.inv.app t' ≫ H.map u ≫ β = c := by
  rw [← Category.assoc (Ψ.map θ), Ω.inv.naturality θ, Category.assoc]
  change Ω.inv.app t ≫ H.map (L.map θ) ≫ H.map u ≫ β = c
  rw [← Category.assoc (H.map _), ← H.map_comp, hθ, hφ, Iso.inv_hom_id_app_assoc]

/-- A factorisation in the first of two parts, the second constant. -/
theorem map_factor_fst {A : Type z₁} [Category.{w₁} A] {A' : Type z₂} [Category.{w₂} A']
    {A'' : Type z₃} [Category.{w₃} A''] {E : Type z₄} [Category.{w₄} E] (Q : A' ⥤ A)
    (G : A × A'' ⥤ E) (t : A'') {p q : A'} {θ : p ⟶ q} {o : A} {u : Q.obj q ≅ o}
    {φ : Q.obj p ⟶ o} (hθ : Q.map θ = φ ≫ u.inv) :
    (Q.prod' ((Functor.const A').obj t) ⋙ G).map θ ≫
        G.map ((u.hom, 𝟙 t) : ((Q.obj q, t) : A × A'') ⟶ (o, t)) =
      G.map ((φ, 𝟙 t) : ((Q.obj p, t) : A × A'') ⟶ (o, t)) := by
  refine (G.map_comp _ _).symm.trans (congrArg G.map (Prod.ext ?_ ?_))
  · show Q.map θ ≫ u.hom = φ
    rw [hθ, Category.assoc, u.inv_hom_id, Category.comp_id]
  · exact Category.comp_id _

/-- Reassociating a composite of three. -/
theorem comp_three_eq {A : Type z₁} [Category.{w₁} A] {p q r v n q' : A} {f₁ : p ⟶ q} {f₂ : q ⟶ r}
    {f₃ : r ⟶ v} {g₁ : p ⟶ q'} {g₂ : q' ⟶ v} {β : v ⟶ n} (h : g₁ ≫ g₂ = f₁ ≫ f₂ ≫ f₃) :
    f₁ ≫ f₂ ≫ f₃ ≫ β = g₁ ≫ g₂ ≫ β := by
  rw [reassoc_of% h]

end Exchange

namespace UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ k : SegalGamma, LabelBicat hC k}
  (hU : ∀ {k k' : SegalGamma} (g : k ⟶ k'), (labelMap hC g).obj (U k) = U k')
  {k k' : SegalGamma} {x y m : LabelBicat hC oneLabel}

/-- An image object, by its named parts, for any name of the image of the base. -/
theorem map_labelMap_obj_named {o : LabelBicat hC k} (g : k ⟶ k') {o' : LabelBicat hC k'}
    (ho : (labelMap hC g).obj o = o') {a : LabelBicat hC k} {a' : LabelBicat hC k'}
    (ha : (labelMap hC g).obj a = a') (fa : o ⟶ a) :
    (BicatCoslice.map (labelMap hC g) ho).obj ⟨a, fa⟩ =
      ⟨a', (labelHom hC g ho ha).obj fa⟩ := by
  subst ho ha
  rfl

/-- An image triangle, by its named parts, for any name of the image of the base. -/
theorem map_labelMap_homMk {o : LabelBicat hC k} (g : k ⟶ k') {o' : LabelBicat hC k'}
    (ho : (labelMap hC g).obj o = o') {a b : LabelBicat hC k} {a' b' : LabelBicat hC k'}
    (ha : (labelMap hC g).obj a = a') (hb : (labelMap hC g).obj b = b') (fa : o ⟶ a)
    (fb : o ⟶ b) (r : a ⟶ b) (c : fa ≫ r ⟶ fb) :
    (BicatCoslice.map (labelMap hC g) ho).map
        (BicatCoslice.homMk (X := ⟨a, fa⟩) (Y := ⟨b, fb⟩) r c) =
      eqToHom (map_labelMap_obj_named g ho ha fa) ≫
        BicatCoslice.homMk (X := ⟨a', (labelHom hC g ho ha).obj fa⟩)
          (Y := ⟨b', (labelHom hC g ho hb).obj fb⟩) ((labelHom hC g ha hb).obj r)
          ((labelHomCompNat hC g ho ha hb).inv.app (fa, r) ≫ (labelHom hC g ho hb).map c) ≫
        eqToHom (map_labelMap_obj_named g ho hb fb).symm := by
  subst ho ha hb
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- An image object, by its named parts. -/
theorem push_obj_named (g : k ⟶ k') {a : LabelBicat hC k} {a' : LabelBicat hC k'}
    (ha : (labelMap hC g).obj a = a') (fa : U k ⟶ a) :
    (push hU g).obj ⟨a, fa⟩ = ⟨a', (labelHom hC g (hU g) ha).obj fa⟩ :=
  map_labelMap_obj_named g (hU g) ha fa

/-- The fold of an object beside none has the 1-morphism of that object. -/
theorem inlFold_obj_eq (f : U oneLabel ⟶ x) :
    (labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair) ⋙
      labelHom hC gammaFold (hU gammaFold) (besideNone x).fold_eq).obj f = f := by
  have h := (push_obj_named hU gammaFold (besideNone x).fold_eq _).symm.trans
    ((congrArg (push hU gammaFold).obj
      (push_obj_named hU inlLabel (rfl : _ = (besideNone x).pair) f).symm).trans
        (push_fold_inl hU ⟨x, f⟩))
  injection h with _ h'

/-- The components of the identification of the fold of an object beside none are equalities. -/
theorem inlFoldIso_app (f : U oneLabel ⟶ x) :
    (inlFoldIso (x := x) hU).hom.app f = eqToHom (inlFold_obj_eq hU f) := by
  simp only [inlFoldIso, labelHomComp, labelHomOfId, Iso.trans_hom, eqToIso.hom,
    eqToHom_app, eqToHom_trans]

/-- A tight arrow from the first component beside the unit, an isomorphism on the first
component and final when read through it, exhibits a left counit. -/
theorem isLeftCounit_of_tight {P : BicatCoslice (U twoLabel)} {X : BicatCoslice (U oneLabel)}
    {d₀ : (push hU inlLabel).obj X ⟶ P} (hd : BicatCoslice.IsTight d₀)
    [IsIso ((push hU fstLabel).map d₀)] {e : (push hU gammaFold).obj P ⟶ base oneLabel}
    (hr : BicatCoslice.IsFinal (eqToHom (push_fold_inl hU X).symm ≫
      (push hU gammaFold).map d₀ ≫ e)) :
    IsLeftCounit hU P e := by
  intro d hd'
  let s := eqToHom (push_fst_inl hU X).symm ≫ (push hU fstLabel).map d₀
  have key : (push hU inlLabel).map s ≫ d = d₀ := by
    refine (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC) _ _).1
      (Prod.ext ?_ ?_)
    · simp only [Functor.map_comp]
      rw [hd'.1, push_map_push hU inlLabel_fst s, push_map_id]
      simp [s]
    · refine BicatCoslice.tight_eq_of_isInvertible (isInvertible_hom_snd_inl hU _) ?_
        (hd.map _ _)
      simp only [Functor.map_comp]
      refine BicatCoslice.IsTight.comp ?_ hd'.2
      rw [push_map_push hU inlLabel_snd s]
      exact (BicatCoslice.isTight_eqToHom _).comp ((isTight_push hU (g₁ := gammaToZero 1)
        (g₂ := SegalGamma.unitHom oneLabel) rfl _).comp (BicatCoslice.isTight_eqToHom _))
  have h : BicatCoslice.IsFinal (inv s ≫ eqToHom (push_fold_inl hU X).symm ≫
      (push hU gammaFold).map d₀ ≫ e) := BicatCoslice.IsFinal.iso_comp hr (inv s)
  have key' := congrArg (push hU gammaFold).map key
  simp only [Functor.map_comp, push_map_push hU inlLabel_fold, push_map_id] at key'
  suffices eqToHom (push_fold_inl hU ((push hU fstLabel).obj P)).symm ≫
      (push hU gammaFold).map d ≫ e =
        inv s ≫ eqToHom (push_fold_inl hU X).symm ≫ (push hU gammaFold).map d₀ ≫ e by
    rw [this]
    exact @h
  rw [← key']
  simp

variable {w : TensorObj hC x y m} (ev : m ⟶ U oneLabel)

/-- The comparison of the fold followed by a pairing, at one object. -/
theorem inclusionFoldIso_hom_app (f : U oneLabel ⟶ x) (t : (labelMap hC unitLabel).obj x ⟶ y) :
    (inclusionFoldIso hU w ev).hom.app (f, t) =
      (labelHomCompNat hC gammaFold (hU gammaFold) (besideNone x).fold_eq w.fold_eq).hom.app
          ((labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair)).obj f,
            (inclusionMap w).obj t) ▷ ev ≫
        ((inlFoldIso hU).hom.app f ▷
          (labelHom hC gammaFold (besideNone x).fold_eq w.fold_eq).obj
            ((inclusionMap w).obj t)) ▷ ev ≫
          (α_ _ _ _).hom :=
  foldPostIso_hom_app _ _ _ _ f t

/-- An inclusion with a given invertible cell, and its fold followed by a pairing. -/
theorem exists_inclusion_triangle (f : U oneLabel ⟶ x)
    (t : (labelMap hC unitLabel).obj x ⟶ y) {F : U twoLabel ⟶ w.pair}
    (κ : (inclusionHom hU w).obj (f, t) ≅ F)
    (β : (labelHom hC gammaFold (hU gammaFold) w.fold_eq).obj F ≫ ev ⟶ 𝟙 (U oneLabel)) :
    ∃ d : (push hU inlLabel).obj ⟨x, f⟩ ⟶ ⟨w.pair, F⟩, BicatCoslice.IsTight d ∧
      IsIso ((push hU fstLabel).map d) ∧
      eqToHom (push_fold_inl hU ⟨x, f⟩).symm ≫ (push hU gammaFold).map d ≫
          eqToHom (push_obj_named hU gammaFold w.fold_eq F) ≫
            BicatCoslice.homMk (X := ⟨m, _⟩) (Y := base oneLabel) ev β =
        BicatCoslice.homMk (X := ⟨x, f⟩) (Y := base oneLabel) ((inclusionBend w ev).obj t)
          ((inclusionFoldIso hU w ev).inv.app (f, t) ≫
            (labelHom hC gammaFold (hU gammaFold) w.fold_eq).map κ.hom ▷ ev ≫ β) := by
  let fA := (labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair)).obj f
  let d₁ : (⟨(besideNone x).pair, fA⟩ : BicatCoslice (U twoLabel)) ⟶ ⟨w.pair, F⟩ :=
    BicatCoslice.homMk ((inclusionMap w).obj t) κ.hom
  have ht : BicatCoslice.IsTight d₁ := ⟨_, _, rfl, κ.isIso_hom⟩
  refine ⟨eqToHom (push_obj_named hU inlLabel (rfl : _ = (besideNone x).pair) f) ≫ d₁,
    (BicatCoslice.isTight_eqToHom _).comp ht, ?_, ?_⟩
  · rw [Functor.map_comp, eqToHom_map]
    have h₁ : BicatCoslice.IsTight ((push hU fstLabel).map d₁) := ht.map _ _
    have h := map_labelMap_homMk fstLabel (hU fstLabel) (besideNone x).fst_eq w.fst_eq fA F
      ((inclusionMap w).obj t) κ.hom
    have hm : IsInvertible ((labelHom hC fstLabel (besideNone x).fst_eq w.fst_eq).obj
        ((inclusionMap w).obj t)) :=
      (isInvertible_id x).of_iso ((inclusionMapFst w).app t).symm
    rw [h] at h₁ ⊢
    have h₁' := (BicatCoslice.isTight_eqToHom (map_labelMap_obj_named fstLabel (hU fstLabel)
      (besideNone x).fst_eq fA).symm).comp
        (h₁.comp (BicatCoslice.isTight_eqToHom (map_labelMap_obj_named fstLabel (hU fstLabel)
          w.fst_eq F)))
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] at h₁'
    have := h₁'.isIso_arrow hm
    infer_instance
  · have hJ := inlFoldIso_app hU f
    rw [Functor.map_comp, eqToHom_map,
      map_labelMap_homMk gammaFold (hU gammaFold) (besideNone x).fold_eq w.fold_eq fA F
        ((inclusionMap w).obj t) κ.hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      BicatCoslice.homMk_comp]
    rw [BicatCoslice.eqToHom_comp_homMk (inlFold_obj_eq hU f).symm]
    refine congrArg (BicatCoslice.homMk _) ?_
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (Iso.app_inv (inclusionFoldIso hU w ev) (f, t)))
    refine ((Iso.eq_inv_comp _).2 ?_)
    rw [Iso.app_hom, inclusionFoldIso_hom_app, hJ]
    exact BicatCoslice.cancel_cell_eq ((labelHomCompNat hC gammaFold (hU gammaFold)
      (besideNone x).fold_eq w.fold_eq).app (fA, (inclusionMap w).obj t)) _ _ ev β

/-- A pairing which is natural in both parts is universal in the first one.  The presentations are
variables, so that comparing the pairs does not unfold the inclusions. -/
theorem exists_cell_bend {G : (U oneLabel ⟶ x) × ((labelMap hC unitLabel).obj x ⟶ y) ⥤
      (U twoLabel ⟶ w.pair)} {H₁ : (U twoLabel ⟶ w.pair) ⥤ (U oneLabel ⟶ m)}
    {M : ((labelMap hC unitLabel).obj x ⟶ y) ⥤ (x ⟶ U oneLabel)}
    (N : (G ⋙ H₁) ⋙ (Bicategory.postcomposing (U oneLabel) m (U oneLabel)).obj ev ≅
      (𝟭 (U oneLabel ⟶ x)).prod M ⋙ Bicategory.compFunctor _ _ _)
    {f f₁ : U oneLabel ⟶ x} {l : x ⟶ U oneLabel} (adj : Bicategory.Adjunction l f)
    {t : (labelMap hC unitLabel).obj x ⟶ y} (i : M.obj t ≅ l)
    (δ : H₁.obj (G.obj (f₁, t)) ≫ ev ⟶ 𝟙 (U oneLabel)) :
    ∃ φ : f₁ ⟶ f, H₁.map (G.map ((φ, 𝟙 t) : ((f₁, t) : _ × _) ⟶ (f, t))) ▷ ev ≫
        N.hom.app (f, t) ≫ f ◁ i.hom ≫ adj.counit = δ := by
  let δ' := f₁ ◁ i.inv ≫ N.inv.app (f₁, t) ≫ δ
  obtain ⟨γ, hγ⟩ : ∃ γ, adj.homEquiv₂.symm γ = δ' := ⟨_, adj.homEquiv₂.symm_apply_apply δ'⟩
  refine ⟨γ ≫ (λ_ f).hom, ?_⟩
  have h := N.hom.naturality ((γ ≫ (λ_ f).hom, 𝟙 t) : ((f₁, t) : _ × _) ⟶ (f, t))
  change H₁.map _ ▷ ev ≫ _ =
    _ ≫ ((γ ≫ (λ_ f).hom) ▷ _ ≫ f ◁ M.map (𝟙 t)) at h
  have hγ' : (γ ≫ (λ_ f).hom) ▷ l ≫ adj.counit = δ' := by
    rw [← hγ, Bicategory.Adjunction.homEquiv₂_symm_apply]
    simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact BicatCoslice.comp_bend_eq (M.map_id t) (N.app (f₁, t)) i hγ'

variable (w) in
/-- Exchanging the components, on the folds followed by a pairing. -/
def exchangeIso (f : U oneLabel ⟶ x) (t : (labelMap hC unitLabel).obj x ⟶ y) :
    (((Bicategory.precomposing (U oneLabel) _ x).obj
        (noneImage hU (noneImage hU f ≫ t))).prod' ((Functor.const _).obj t) ⋙
          inclusionHom hU w) ⋙ labelHom hC gammaFold (hU gammaFold) w.fold_eq ⋙
            (Bicategory.postcomposing (U oneLabel) m (U oneLabel)).obj ev ≅
      inclusionBend w.swap ev ⋙
        (Bicategory.precomposing (U oneLabel) y (U oneLabel)).obj (noneImage hU f ≫ t) :=
  exchangeAlong (K := labelHom hC TensorObj.swapLabel (hU _) (rfl : _ = w.swap.pair))
    (H₁ := labelHom hC gammaFold (hU gammaFold) w.swap.fold_eq)
    (G := inclusionHom hU w.swap)
    (labelHomComp hC (g := TensorObj.swapLabel) (SegalGamma.hom_ext (by decide)) (hU _)
      (rfl : _ = w.swap.pair) (hU gammaFold) w.swap.fold_eq (hU gammaFold) w.fold_eq)
    (noneImage hU f ≫ t) (inclusionSwapIso hU w f t) (inclusionFoldIso hU w.swap ev)

/-- A 1-morphism over no labels is invertible. -/
theorem isInvertible_noLabel {a b : LabelBicat hC noLabel} (r : a ⟶ b) : IsInvertible r := by
  obtain ⟨f, hf⟩ := exists_invertible_of_π₀_eq (π₀_eq_of_noLabel a b)
  exact hf.of_iso (unique_cell_gammaZero hC f r).1.some

/-- An image along none is invertible. -/
theorem isInvertible_labelHom_unitLabel {a b a' b' : LabelBicat hC oneLabel}
    (ha : (labelMap hC unitLabel).obj a = a') (hb : (labelMap hC unitLabel).obj b = b')
    (r : a ⟶ b) : IsInvertible ((labelHom hC unitLabel ha hb).obj r) :=
  (isInvertible_obj_labelHom (SegalGamma.unitHom oneLabel)
    ((labelMap_obj_comp hC (g := gammaToZero 1) rfl a).symm.trans ha)
    ((labelMap_obj_comp hC (g := gammaToZero 1) rfl b).symm.trans hb)
    (isInvertible_noLabel ((labelHom hC (gammaToZero 1) rfl rfl).obj r))).of_iso
      ((labelHomComp hC rfl rfl rfl _ _ ha hb).app r)

include hU in
/-- Bending before a pairing is an equivalence from any pair with the same first object when the
pairing is an evaluation. -/
theorem isEquivalence_bendBefore_pair {z t : LabelBicat hC oneLabel} (wS : TensorObj hC x z t)
    (hev : IsEvaluation w.swap ev) :
    (TensorObj.bendBefore wS.swap w.swap ev).IsEquivalence := by
  let p := (labelMap hC (SegalGamma.ofFun ![1, 2] : twoLabel ⟶ threeLabel)).obj w.pair
  have hP : w.pair = (labelMap hC headPair).obj p :=
    (obj_idLabel w.pair).symm.trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide)) w.pair)
  have hL : w.pair = (labelMap hC foldLast).obj p :=
    (obj_idLabel w.pair).symm.trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide)) w.pair)
  have hF : (besideNone m).pair = (labelMap hC foldHead).obj p :=
    (congrArg (labelMap hC inlLabel).obj w.fold_eq.symm).trans
      (labelMap_obj_eq (SegalGamma.hom_ext (by decide)) w.pair)
  let n := (labelHom hC inlLabel (rfl : _ = (besideNone m).pair) (hU inlLabel)).obj ev
  let i₀ : (labelHom hC fstLabel (besideNone m).fst_eq (unitPair hU).fst_eq).obj n ≅ ev :=
    (labelHomComp hC inlLabel_fst _ _ _ _ (obj_idLabel _) (obj_idLabel _) ≪≫
      labelHomOfId _ _ _ _).app ev
  let i₂ : (labelHom hC gammaFold (besideNone m).fold_eq (unitPair hU).fold_eq).obj n ≅ ev :=
    (labelHomComp hC inlLabel_fold _ _ _ _ (obj_idLabel _) (obj_idLabel _) ≪≫
      labelHomOfId _ _ _ _).app ev
  let jb := (labelHom hC unitLabel (rfl : _ = (labelMap hC unitLabel).obj m) (hU unitLabel)).obj ev
  let i₁ : (labelHom hC sndLabel (besideNone m).snd_eq (unitPair hU).snd_eq).obj n ≅ jb :=
    (labelHomComp hC inlLabel_snd _ _ _ _ _ _).app ev
  have h := isEquivalence_bendBefore_evaluation p w hP (besideNone m) hF w hL (unitPair hU)
    wS hev (isInvertible_labelHom_unitLabel _ _ ev : IsInvertible jb) i₀ i₁
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Bicategory.composeCongr (Iso.refl _) ((Functor.const _).mapIso i₂)) h

include hU in
/-- The bending through the inclusions is an equivalence when the pairing is an evaluation. -/
theorem isEquivalence_inclusionBend (hev : IsEvaluation w.swap ev) :
    (inclusionBend w ev).IsEquivalence := by
  have := isEquivalence_bendBefore_pair hU ev (besideNone x) hev
  exact Functor.isEquivalence_of_iso (inclusionBendIso w ev).symm

variable (w) in
/-- The bent second part restricts the triangle of the exchanged presentation. -/
theorem exists_cell_snd {f : U oneLabel ⟶ x} {l : x ⟶ U oneLabel}
    (adj : Bicategory.Adjunction l f) {t : (labelMap hC unitLabel).obj x ⟶ y}
    (i : (inclusionBend w ev).obj t ≅ l) {t' : (labelMap hC unitLabel).obj y ⟶ x}
    (i' : noneImage hU (noneImage hU f ≫ t) ≫ t' ≅ f)
    (t'' : (labelMap hC unitLabel).obj y ⟶ x)
    (c : (noneImage hU f ≫ t) ≫ (inclusionBend w.swap ev).obj t'' ⟶ 𝟙 (U oneLabel)) :
    ∃ θ : t'' ⟶ t', (noneImage hU f ≫ t) ◁ (inclusionBend w.swap ev).map θ ≫
        (exchangeIso hU w ev f t).inv.app t' ≫
          (labelHom hC gammaFold (hU gammaFold) w.fold_eq).map
            ((inclusionHom hU w).mapIso (Iso.prod i' (Iso.refl t))).hom ▷ ev ≫
          (inclusionFoldIso hU w ev).hom.app (f, t) ≫ f ◁ i.hom ≫ adj.counit = c := by
  obtain ⟨φ, hφ⟩ := exists_cell_bend ev (inclusionFoldIso @hU w ev) adj i
    ((exchangeIso @hU w ev f t).hom.app t'' ≫ c)
  obtain ⟨k, ⟨j₁⟩, ⟨j₂⟩⟩ :=
    isInvertible_labelHom_unitLabel (hU unitLabel) rfl (noneImage @hU f ≫ t)
  have := (Bicategory.precompEquivalenceOfIso j₁ j₂ x).isEquivalence_functor
  have : ((Bicategory.precomposing (U oneLabel) _ x).obj
    (noneImage @hU (noneImage @hU f ≫ t))).IsEquivalence := this
  obtain ⟨θ, hθ⟩ := ((Bicategory.precomposing (U oneLabel) _ x).obj
    (noneImage @hU (noneImage @hU f ≫ t))).map_surjective (X := t'') (Y := t') (φ ≫ i'.inv)
  refine ⟨θ, factor_exchange (exchangeIso @hU w ev f t) θ ?_ hφ⟩
  generalize inclusionHom @hU w = G
  as_aux_lemma => exact map_factor_fst _ G t hθ

/-- Equalities of objects keep left counits. -/
theorem IsLeftCounit.eqToHom_comp {P P' : BicatCoslice (U twoLabel)} (h : P' = P)
    {e : (push hU gammaFold).obj P ⟶ base oneLabel} (he : IsLeftCounit hU P e) :
    IsLeftCounit hU P' (eqToHom (congrArg (push hU gammaFold).obj h) ≫ e) := by
  subst h
  simpa using he

/-- The components of the comparison of two maps of labels are equalities. -/
theorem labelHomComp_hom_app {a b c : SegalGamma} {g : a ⟶ b} {g' : b ⟶ c} {h : a ⟶ c}
    (e : g ≫ g' = h) {P Q : LabelBicat hC a} {P' Q' : LabelBicat hC b} {P'' Q'' : LabelBicat hC c}
    (h₁ : (labelMap hC g).obj P = P') (h₂ : (labelMap hC g).obj Q = Q')
    (h₃ : (labelMap hC g').obj P' = P'') (h₄ : (labelMap hC g').obj Q' = Q'')
    (h₅ : (labelMap hC h).obj P = P'') (h₆ : (labelMap hC h).obj Q = Q'') (r : P ⟶ Q) :
    ∃ h₀, (labelHomComp hC e h₁ h₂ h₃ h₄ h₅ h₆).hom.app r = eqToHom h₀ := by
  have h₀ : (labelHom hC g h₁ h₂ ⋙ labelHom hC g' h₃ h₄).obj r =
      (labelHom hC h h₅ h₆).obj r := MarkedArr.ext' <| by
    rw [Functor.comp_obj, edge_labelHom, edge_labelHom, edge_labelHom,
      pinnedMap_cellsMap_comp (C := C) e]
    rfl
  exact ⟨h₀, by simp [labelHomComp]⟩

variable (w) in
/-- The exchange of the components, followed by a cell of pairs. -/
theorem exchangeIso_inv_comp (f : U oneLabel ⟶ x) (t : (labelMap hC unitLabel).obj x ⟶ y)
    (t' : (labelMap hC unitLabel).obj y ⟶ x) {F : U twoLabel ⟶ w.pair}
    (r : (inclusionHom hU w).obj (noneImage hU (noneImage hU f ≫ t) ≫ t', t) ⟶ F) :
    (exchangeIso hU w ev f t).inv.app t' ≫
        (labelHom hC gammaFold (hU gammaFold) w.fold_eq).map r ▷ ev =
      (inclusionFoldIso hU w.swap ev).inv.app (noneImage hU f ≫ t, t') ≫
        (labelHom hC gammaFold (hU gammaFold) w.swap.fold_eq).map
          ((inclusionSwapIso hU w f t).inv.app t' ≫
            (labelHom hC TensorObj.swapLabel (hU _) (rfl : _ = w.swap.pair)).map r) ▷ ev ≫
        (labelHomComp hC (g := TensorObj.swapLabel) (SegalGamma.hom_ext (by decide)) (hU _)
          (rfl : _ = w.swap.pair) (hU gammaFold) w.swap.fold_eq (hU gammaFold)
            w.fold_eq).hom.app F ▷ ev :=
  exchangeAlong_inv_comp (labelHomComp hC (g := TensorObj.swapLabel)
      (SegalGamma.hom_ext (by decide)) (hU _)
      (rfl : _ = w.swap.pair) (hU gammaFold) w.swap.fold_eq (hU gammaFold) w.fold_eq)
    (noneImage hU f ≫ t) (inclusionSwapIso hU w f t) (inclusionFoldIso hU w.swap ev) t' r

variable (w) in
/-- A bent second part and a left adjoint give a left counit on the first component. -/
theorem exists_left_side {f : U oneLabel ⟶ x} {l : x ⟶ U oneLabel}
    (adj : Bicategory.Adjunction l f) {t : (labelMap hC unitLabel).obj x ⟶ y}
    (i : (inclusionBend w ev).obj t ≅ l) :
    Nonempty ((⟨x, f⟩ : BicatCoslice (U oneLabel)) ≅
        (push hU fstLabel).obj ⟨w.pair, (inclusionHom hU w).obj (f, t)⟩) ∧
      IsLeftCounit hU ⟨w.pair, (inclusionHom hU w).obj (f, t)⟩
        (eqToHom (push_obj_named hU gammaFold w.fold_eq _) ≫
          BicatCoslice.homMk (X := ⟨m, _⟩) (Y := base oneLabel) ev
            ((inclusionFoldIso hU w ev).hom.app (f, t) ≫ f ◁ i.hom ≫ adj.counit)) := by
  obtain ⟨d, hd, hd₁, hr⟩ := exists_inclusion_triangle @hU ev f t (Iso.refl _)
    ((inclusionFoldIso @hU w ev).hom.app (f, t) ≫ f ◁ i.hom ≫ adj.counit)
  have := hd₁
  refine ⟨⟨eqToIso (push_fst_inl @hU _).symm ≪≫ asIso ((push @hU fstLabel).map d)⟩,
    isLeftCounit_of_tight @hU hd ?_⟩
  have he : (labelHom hC gammaFold (hU gammaFold) w.fold_eq).map
      (Iso.refl ((inclusionHom @hU w).obj (f, t))).hom ▷ ev = 𝟙 _ :=
    (congrArg (· ▷ ev) ((labelHom hC gammaFold (hU gammaFold) w.fold_eq).map_id _)).trans
      (Bicategory.id_whiskerRight _ _)
  have e := hr.trans (BicatCoslice.homMk_eq (X := (⟨x, f⟩ : BicatCoslice (U oneLabel)))
    (Y := base oneLabel) (a' := adj.counit) i
    (BicatCoslice.conj_id_eq ((inclusionFoldIso @hU w ev).app (f, t)) he
      (f ◁ i.hom ≫ adj.counit)).symm)
  intro Z
  rw [e]
  exact BicatCoslice.isFinal_of_adjunction (X := ⟨x, f⟩) adj

variable (w) in
/-- The same pairing is a left counit on the second component. -/
theorem exists_right_side {f : U oneLabel ⟶ x} {l : x ⟶ U oneLabel}
    (adj : Bicategory.Adjunction l f) {t : (labelMap hC unitLabel).obj x ⟶ y}
    (i : (inclusionBend w ev).obj t ≅ l) [(inclusionBend w.swap ev).IsEquivalence]
    {l' : y ⟶ U oneLabel} (adj' : Bicategory.Adjunction l' (noneImage hU f ≫ t)) :
    IsLeftCounit hU
      ((push hU TensorObj.swapLabel).obj ⟨w.pair, (inclusionHom hU w).obj (f, t)⟩)
      (eqToHom (push_swap_gammaFold hU ⟨w.pair, (inclusionHom hU w).obj (f, t)⟩) ≫
        eqToHom (push_obj_named hU gammaFold w.fold_eq _) ≫
          BicatCoslice.homMk (X := ⟨m, _⟩) (Y := base oneLabel) ev
            ((inclusionFoldIso hU w ev).hom.app (f, t) ≫ f ◁ i.hom ≫ adj.counit)) := by
  let g := noneImage @hU f ≫ t
  obtain ⟨k, ⟨j₁⟩, ⟨j₂⟩⟩ := isInvertible_labelHom_unitLabel (hU unitLabel) rfl g
  let Q := (Bicategory.precomposing (U oneLabel) ((labelMap hC unitLabel).obj y) x).obj
    (noneImage @hU g)
  have : Q.IsEquivalence :=
    (Bicategory.precompEquivalenceOfIso j₁ j₂ x).isEquivalence_functor
  obtain ⟨q, ⟨i'⟩⟩ : ∃ q, Nonempty (noneImage @hU g ≫ q ≅ f) :=
    ⟨_, ⟨Q.objObjPreimageIso f⟩⟩
  let K := labelHom hC TensorObj.swapLabel (hU _) (rfl : _ = w.swap.pair)
  let κ : (inclusionHom @hU w.swap).obj (g, q) ≅
      K.obj ((inclusionHom @hU w).obj (f, t)) :=
    ((inclusionSwapIso @hU w f t).app q).symm ≪≫
      K.mapIso ((inclusionHom @hU w).mapIso (Iso.prod i' (Iso.refl t)))
  let β := (inclusionFoldIso @hU w ev).hom.app (f, t) ≫ f ◁ i.hom ≫ adj.counit
  obtain ⟨h₀, hL⟩ := labelHomComp_hom_app (g := TensorObj.swapLabel) (g' := gammaFold)
    (h := gammaFold) (SegalGamma.hom_ext (by decide)) (hU _) (rfl : _ = w.swap.pair)
    (hU gammaFold) w.swap.fold_eq (hU gammaFold) w.fold_eq ((inclusionHom @hU w).obj (f, t))
  obtain ⟨d', hd', hd₁', hr'⟩ :=
    exists_inclusion_triangle @hU ev g q κ (eqToHom h₀ ▷ ev ≫ β)
  have := hd₁'
  have hS : IsLeftCounit @hU ⟨w.swap.pair, K.obj ((inclusionHom @hU w).obj (f, t))⟩
      (eqToHom (push_obj_named @hU gammaFold w.swap.fold_eq _) ≫
        BicatCoslice.homMk (X := ⟨m, _⟩) (Y := base oneLabel) ev (eqToHom h₀ ▷ ev ≫ β)) := by
    refine isLeftCounit_of_tight @hU hd' ?_
    intro Z
    rw [hr']
    let j := (inclusionBend w.swap ev).objObjPreimageIso l'
    obtain ⟨θ, hθ⟩ := exists_cell_snd @hU w ev adj i i' _ (g ◁ j.hom ≫ adj'.counit)
    refine BicatCoslice.IsFinal.of_restricts (X := ⟨y, g⟩) (e' := BicatCoslice.homMk
        (Y := base oneLabel) l' adj'.counit)
      (BicatCoslice.isFinal_of_adjunction (X := ⟨y, g⟩) adj')
      ⟨_, _, j.inv ≫ (inclusionBend w.swap ev).map θ, _, congrArg _ ?_, rfl⟩
    refine Eq.symm (Eq.trans ?_ ((Iso.inv_comp_eq (Bicategory.whiskerLeftIso g j)).2 hθ))
    rw [Bicategory.whiskerLeft_comp, Category.assoc]
    refine congrArg (g ◁ j.inv ≫ ·) (congrArg (g ◁ (inclusionBend w.swap ev).map θ ≫ ·) ?_)
    rw [← hL]
    exact comp_three_eq (exchangeIso_inv_comp @hU w ev f t q _)
  have h := IsLeftCounit.eqToHom_comp @hU (push_obj_named @hU TensorObj.swapLabel rfl
    ((inclusionHom @hU w).obj (f, t))) hS
  erw [← BicatCoslice.eqToHom_comp_homMk h₀ (congrArg (BicatCoslice.mk m) h₀)
    (Y := base oneLabel) ev β] at h
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc] at h
  erw [eqToHom_trans_assoc]
  exact h

/-- Exchanging the components twice gives the pair back. -/
theorem swap_swap (w : TensorObj hC x y m) : w.swap.swap = w := by
  have h : w.swap.swap.pair = w.pair :=
    (labelMap_obj_comp hC (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide)) w.pair).symm.trans
      (obj_idLabel w.pair)
  generalize w.swap.swap = v at h
  obtain ⟨p, h₁, h₂, h₃⟩ := v
  obtain ⟨q, k₁, k₂, k₃⟩ := w
  subst h
  rfl

variable (w) in
/-- **A cap with a left counit on both components.** -/
theorem exists_pairingCap (hev : IsEvaluation w.swap ev) (hev' : IsEvaluation w ev)
    {f : U oneLabel ⟶ x} {l : x ⟶ U oneLabel} (adj : Bicategory.Adjunction l f)
    (hadj : ∀ g : U oneLabel ⟶ y, ∃ l', Nonempty (Bicategory.Adjunction l' g)) :
    ∃ (F : U twoLabel ⟶ w.pair)
      (β : (labelHom hC gammaFold (hU gammaFold) w.fold_eq).obj F ≫ ev ⟶ 𝟙 (U oneLabel)),
      Nonempty ((⟨x, f⟩ : BicatCoslice (U oneLabel)) ≅ (push hU fstLabel).obj ⟨w.pair, F⟩) ∧
      IsLeftCounit hU ⟨w.pair, F⟩ (eqToHom (push_obj_named hU gammaFold w.fold_eq F) ≫
        BicatCoslice.homMk (X := ⟨m, _⟩) (Y := base oneLabel) ev β) ∧
      IsLeftCounit hU ((push hU TensorObj.swapLabel).obj ⟨w.pair, F⟩)
        (eqToHom (push_swap_gammaFold hU ⟨w.pair, F⟩) ≫
          eqToHom (push_obj_named hU gammaFold w.fold_eq F) ≫
            BicatCoslice.homMk (X := ⟨m, _⟩) (Y := base oneLabel) ev β) := by
  have := isEquivalence_inclusionBend @hU ev hev
  have := isEquivalence_inclusionBend @hU (w := w.swap) ev (by rwa [swap_swap])
  let t := (inclusionBend w ev).objPreimage l
  let i : (inclusionBend w ev).obj t ≅ l := (inclusionBend w ev).objObjPreimageIso l
  obtain ⟨l', ⟨adj'⟩⟩ := hadj (noneImage @hU f ≫ t)
  obtain ⟨h₁, h₂⟩ := exists_left_side @hU w ev adj i
  exact ⟨_, _, h₁, h₂, exists_right_side @hU w ev adj i adj'⟩

/-- An evaluation read on an equal pair, with an isomorphic pairing. -/
theorem isEvaluation_congr {a b c : LabelBicat hC oneLabel} {v : TensorObj hC a b c}
    (h : v.pair = w.pair) {ev' : c ⟶ U oneLabel} (hc : c = m) (i : ev' ≅ eqToHom hc ≫ ev)
    (hev : IsEvaluation w ev) : IsEvaluation v ev' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := v
  obtain ⟨q, k₁, k₂, k₃⟩ := w
  dsimp only at h
  subst h
  obtain rfl : a = x := h₁.symm.trans k₁
  obtain rfl : b = y := h₂.symm.trans k₂
  subst hc
  exact hev.of_iso ⟨p, h₁, h₂, h₃⟩ (fy := 𝟙 a) (fx := 𝟙 b) (j := 𝟙 (U oneLabel))
    (isInvertible_id _) (isInvertible_id _) (isInvertible_id _)
    ((Bicategory.leftUnitor ev).symm ≪≫ i.symm ≪≫ (Bicategory.rightUnitor ev').symm ≪≫
      (Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.idIso _).symm _)

/-- A triangle out of a renamed object. -/
theorem exists_eqToHom_comp {X X' Y : BicatCoslice (U oneLabel)} (h : X' = X)
    (g : X.obj ⟶ Y.obj) (c : X.hom ≫ g ⟶ Y.hom) :
    ∃ c', eqToHom h ≫ BicatCoslice.homMk g c =
      BicatCoslice.homMk (eqToHom (congrArg BicatCoslice.obj h) ≫ g) c' := by
  subst h
  exact ⟨X'.hom ◁ (λ_ g).hom ≫ c, (Category.id_comp _).trans
    (BicatCoslice.homMk_eq (λ_ g).symm (by simp))⟩

variable (w) in
/-- **An evaluation and left adjoints give a pairing with folded snakes on both components.** -/
theorem exists_hasFoldedSnake (hev : IsEvaluation w ev) (hev' : IsEvaluation w.swap ev)
    {f : U oneLabel ⟶ x} {l : x ⟶ U oneLabel} (adj : Bicategory.Adjunction l f)
    (hadj : ∀ g : U oneLabel ⟶ y, ∃ l', Nonempty (Bicategory.Adjunction l' g)) :
    ∃ (P : BicatCoslice (U twoLabel)) (e : (push hU gammaFold).obj P ⟶ base oneLabel),
      P.obj = w.pair ∧
      Nonempty ((⟨x, f⟩ : BicatCoslice (U oneLabel)) ≅ (push hU fstLabel).obj P) ∧
      HasFoldedSnake hU P e ∧
      HasFoldedSnake hU ((push hU TensorObj.swapLabel).obj P)
        (eqToHom (push_swap_gammaFold hU P) ≫ e) := by
  obtain ⟨F, β, h₁, h₂, h₃⟩ := exists_pairingCap hU w ev hev' hev adj hadj
  refine ⟨⟨w.pair, F⟩, _, rfl, h₁, hasFoldedSnake_of_isLeftCounit hU _ h₂ ?_,
    hasFoldedSnake_of_isLeftCounit hU _ h₃ ?_⟩
  · intro ev' a h
    obtain ⟨c, hc⟩ := exists_eqToHom_comp (push_obj_named hU gammaFold w.fold_eq F)
      (Y := base oneLabel) ev β
    obtain ⟨θ, -⟩ := BicatCoslice.homMk_eq_iff.1 (h.symm.trans hc)
    exact isEvaluation_congr (w := w.swap) (v := (pairObj hU ⟨w.pair, F⟩).swap) ev rfl _ θ hev'
  · intro ev' a h
    obtain ⟨c, hc⟩ := exists_eqToHom_comp
      ((push_swap_gammaFold hU ⟨w.pair, F⟩).trans (push_obj_named hU gammaFold w.fold_eq F))
      (Y := base oneLabel) ev β
    obtain ⟨θ, -⟩ := BicatCoslice.homMk_eq_iff.1
      (h.symm.trans ((eqToHom_trans_assoc _ _ _).trans hc))
    exact isEvaluation_congr (w := w)
      (v := (pairObj hU ((push hU TensorObj.swapLabel).obj ⟨w.pair, F⟩)).swap) ev
      (congrArg TensorObj.pair (swap_swap w)) _ θ hev

end UnderUnits

end FusionFieldTheory
