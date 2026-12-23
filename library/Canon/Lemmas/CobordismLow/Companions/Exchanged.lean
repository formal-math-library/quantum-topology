import Canon.Lemmas.CobordismLow.Companions.SymmetricCompanions

/-!
# Disjoint union with the summands exchanged

A tensor product with its factors exchanged carries companions of associators, unitors and
braiding. For framed bordisms this gives the data of the symmetric monoidal structure whose
disjoint union puts its second summand first.

## Main definitions

* `CobordismLow.FramedPoints.exchangedData`: the data of the exchanged disjoint union.
-/

open CategoryTheory Bicategory Set
open scoped CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

universe t s w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- A tensor product with its factors exchanged. -/
def exchangeTensor (T : B × B ⥤ᵖ B) : B × B ⥤ᵖ B where
  obj X := T.obj (X.2, X.1)
  map f := T.map (f.2 ×ₘ f.1)
  map₂ {_ _} {f g} η := T.map₂ (f := f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1)
  map₂_id f := T.map₂_id (f.2 ×ₘ f.1)
  map₂_comp {_ _} {f g h} η θ := T.map₂_comp (f := f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1)
    (h := h.2 ×ₘ h.1) (η.2 ×ₘ η.1) (θ.2 ×ₘ θ.1)
  mapId X := T.mapId (X.2, X.1)
  mapComp f g := T.mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)
  map₂_whisker_left {_ _ _} f {g h} η := T.map₂_whisker_left (f.2 ×ₘ f.1)
    (g := g.2 ×ₘ g.1) (h := h.2 ×ₘ h.1) (η.2 ×ₘ η.1)
  map₂_whisker_right {_ _ _} {f g} η h := T.map₂_whisker_right (f := f.2 ×ₘ f.1)
    (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1) (h.2 ×ₘ h.1)
  map₂_associator f g h := T.map₂_associator (f.2 ×ₘ f.1) (g.2 ×ₘ g.1) (h.2 ×ₘ h.1)
  map₂_left_unitor f := T.map₂_left_unitor (f.2 ×ₘ f.1)
  map₂_right_unitor f := T.map₂_right_unitor (f.2 ×ₘ f.1)

variable (T : B × B ⥤ᵖ B)

theorem mapId_leftAssoc (X : (B × B) × B) : ((tensorLeftAssoc T).mapId X).hom =
    T.map₂ ((T.mapId X.1).hom ×ₘ 𝟙 (𝟙 X.2)) ≫ (T.mapId (T.obj X.1, X.2)).hom :=
  rfl

theorem mapId_rightAssoc (X : (B × B) × B) : ((tensorRightAssoc T).mapId X).hom =
    T.map₂ (f := 𝟙 X.1.1 ×ₘ T.map (𝟙 (X.1.2, X.2))) (g := 𝟙 (X.1.1, T.obj (X.1.2, X.2)))
        (𝟙 (𝟙 X.1.1) ×ₘ (T.mapId (X.1.2, X.2)).hom) ≫
      (T.mapId (X.1.1, T.obj (X.1.2, X.2))).hom := by
  show T.map₂ (_ : _ ⟶ _) ≫ _ ≫ _ = _
  erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, Category.id_comp]
  rfl

theorem mapId_leftAssoc_exchange (X : (B × B) × B) :
    ((tensorLeftAssoc (exchangeTensor T)).mapId X).hom =
      ((tensorRightAssoc T).mapId ((X.2, X.1.2), X.1.1)).hom :=
  (mapId_leftAssoc _ X).trans (mapId_rightAssoc T ((X.2, X.1.2), X.1.1)).symm

theorem mapId_rightAssoc_exchange (X : (B × B) × B) :
    ((tensorRightAssoc (exchangeTensor T)).mapId X).hom =
      ((tensorLeftAssoc T).mapId ((X.2, X.1.2), X.1.1)).hom :=
  (mapId_rightAssoc _ X).trans (mapId_leftAssoc T ((X.2, X.1.2), X.1.1)).symm

variable {a b c : (B × B) × B} (f : a ⟶ b) (g : b ⟶ c)

theorem mapComp_leftAssoc : ((tensorLeftAssoc T).mapComp f g).hom =
    T.map₂ ((T.mapComp f.1 g.1).hom ×ₘ 𝟙 (f.2 ≫ g.2)) ≫
      (T.mapComp (T.map f.1 ×ₘ f.2) (T.map g.1 ×ₘ g.2)).hom :=
  rfl

theorem mapComp_rightAssoc : ((tensorRightAssoc T).mapComp f g).hom =
    T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ×ₘ f.2) ≫ (g.1.2 ×ₘ g.2)))
        (g := (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2)) ≫ (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2)))
        (𝟙 (f.1.1 ≫ g.1.1) ×ₘ (T.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).hom) ≫
      (T.mapComp (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2))).hom := by
  show T.map₂ (_ : _ ⟶ _) ≫ _ ≫ _ = _
  erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, Category.id_comp]
  rfl

theorem mapComp_leftAssoc_exchange :
    ((tensorLeftAssoc (exchangeTensor T)).mapComp f g).hom =
      ((tensorRightAssoc T).mapComp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom :=
  (mapComp_leftAssoc _ f g).trans
    (mapComp_rightAssoc T ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).symm

theorem mapComp_rightAssoc_exchange :
    ((tensorRightAssoc (exchangeTensor T)).mapComp f g).hom =
      ((tensorLeftAssoc T).mapComp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom :=
  (mapComp_rightAssoc _ f g).trans
    (mapComp_leftAssoc T ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).symm

variable (K : TensorCompanions.{t, s} B)

/-- The companions with the factors of the tensor product exchanged. -/
def TensorCompanions.exchange : TensorCompanions.{t, s} B where
  toCompanions := K.toCompanions
  tensor := exchangeTensor K.tensor
  sumTight φ ψ := K.sumTight ψ φ
  sumTight_refl a b := K.sumTight_refl b a
  sumTight_trans φ φ' ψ ψ' := K.sumTight_trans ψ ψ' φ φ'
  sumIso φ ψ := K.sumIso ψ φ
  sumIso_id a b := K.sumIso_id b a
  sumIso_comp φ φ' ψ ψ' := K.sumIso_comp ψ ψ' φ φ'
  sumCore p q := K.sumCore q p
  isOver_sumCore hp hq := K.isOver_sumCore hq hp
  cell_sumCore hp hq := K.cell_sumCore hq hp

theorem TensorCompanions.mapId_leftAssoc_exchange (X : (B × B) × B) :
    ((tensorLeftAssoc K.exchange.tensor).mapId X).hom =
      ((tensorRightAssoc K.tensor).mapId ((X.2, X.1.2), X.1.1)).hom :=
  Bicategory.mapId_leftAssoc_exchange K.tensor X

theorem TensorCompanions.mapId_rightAssoc_exchange (X : (B × B) × B) :
    ((tensorRightAssoc K.exchange.tensor).mapId X).hom =
      ((tensorLeftAssoc K.tensor).mapId ((X.2, X.1.2), X.1.1)).hom :=
  Bicategory.mapId_rightAssoc_exchange K.tensor X

theorem TensorCompanions.mapComp_leftAssoc_exchange {a b c : (B × B) × B} (f : a ⟶ b) (g : b ⟶ c) :
    ((tensorLeftAssoc K.exchange.tensor).mapComp f g).hom =
      ((tensorRightAssoc K.tensor).mapComp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
        ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom :=
  Bicategory.mapComp_leftAssoc_exchange K.tensor f g

theorem TensorCompanions.mapComp_rightAssoc_exchange {a b c : (B × B) × B} (f : a ⟶ b)
    (g : b ⟶ c) :
    ((tensorRightAssoc K.exchange.tensor).mapComp f g).hom =
      ((tensorLeftAssoc K.tensor).mapComp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
        ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom :=
  Bicategory.mapComp_rightAssoc_exchange K.tensor f g

theorem TensorCompanions.mapComp_sectR_exchange (u : B) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (((Bicategory.Prod.sectR u B).toPseudofunctor.comp K.exchange.tensor).mapComp f g).hom =
      (((Bicategory.Prod.sectL B u).toPseudofunctor.comp K.tensor).mapComp f g).hom := by
  exact congrArg (fun e : 𝟙 u ⟶ 𝟙 u ≫ 𝟙 u ↦ K.tensor.map₂ (f := (f ≫ g) ×ₘ 𝟙 u)
    (g := (f ×ₘ 𝟙 u) ≫ (g ×ₘ 𝟙 u)) (𝟙 (f ≫ g) ×ₘ e) ≫
      (K.tensor.mapComp (f ×ₘ 𝟙 u) (g ×ₘ 𝟙 u)).hom) unitors_inv_equal.symm

theorem TensorCompanions.mapComp_sectL_exchange (u : B) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (((Bicategory.Prod.sectL B u).toPseudofunctor.comp K.exchange.tensor).mapComp f g).hom =
      (((Bicategory.Prod.sectR u B).toPseudofunctor.comp K.tensor).mapComp f g).hom := by
  exact congrArg (fun e : 𝟙 u ⟶ 𝟙 u ≫ 𝟙 u ↦ K.tensor.map₂ (f := 𝟙 u ×ₘ (f ≫ g))
    (g := (𝟙 u ×ₘ f) ≫ (𝟙 u ×ₘ g)) (e ×ₘ 𝟙 (f ≫ g)) ≫
      (K.tensor.mapComp (𝟙 u ×ₘ f) (𝟙 u ×ₘ g)).hom) unitors_inv_equal

variable {K} (M : SymMonCompanions K)

/-- The associator of the exchanged tensor product. -/
def SymMonCompanions.exchangeAssoc :
    K.toCompanions.NaturalEquiv (tensorLeftAssoc K.exchange.tensor)
      (tensorRightAssoc K.exchange.tensor) where
  hom :=
    { app X := M.assoc.inv.app ((X.2, X.1.2), X.1.1)
      core f := M.assoc.inv.core ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
      isOver f := M.assoc.inv.isOver ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
      naturality₂ {_ _} {f g} η := M.assoc.inv.naturality₂
        (f := (f.2 ×ₘ f.1.2) ×ₘ f.1.1) (g := (g.2 ×ₘ g.1.2) ×ₘ g.1.1)
        ((η.2 ×ₘ η.1.2) ×ₘ η.1.1)
      naturality_id X := by
        have h := M.assoc.inv.naturality_id ((X.2, X.1.2), X.1.1)
        rw [TensorCompanions.mapId_leftAssoc_exchange, TensorCompanions.mapId_rightAssoc_exchange]
        exact h
      naturality_comp f g := by
        have h := M.assoc.inv.naturality_comp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
          ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)
        rw [TensorCompanions.mapComp_leftAssoc_exchange, TensorCompanions.mapComp_rightAssoc_exchange]
        exact h }
  inv :=
    { app X := M.assoc.hom.app ((X.2, X.1.2), X.1.1)
      core f := M.assoc.hom.core ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
      isOver f := M.assoc.hom.isOver ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
      naturality₂ {_ _} {f g} η := M.assoc.hom.naturality₂
        (f := (f.2 ×ₘ f.1.2) ×ₘ f.1.1) (g := (g.2 ×ₘ g.1.2) ×ₘ g.1.1)
        ((η.2 ×ₘ η.1.2) ×ₘ η.1.1)
      naturality_id X := by
        have h := M.assoc.hom.naturality_id ((X.2, X.1.2), X.1.1)
        rw [TensorCompanions.mapId_leftAssoc_exchange, TensorCompanions.mapId_rightAssoc_exchange]
        exact h
      naturality_comp f g := by
        have h := M.assoc.hom.naturality_comp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
          ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)
        rw [TensorCompanions.mapComp_leftAssoc_exchange, TensorCompanions.mapComp_rightAssoc_exchange]
        exact h }
  hom_inv_app X := M.assoc.inv_hom_app ((X.2, X.1.2), X.1.1)
  inv_hom_app X := M.assoc.hom_inv_app ((X.2, X.1.2), X.1.1)
  hom_inv_core f := M.assoc.inv_hom_core ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
  inv_hom_core f := M.assoc.hom_inv_core ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)

/-- The left unitor of the exchanged tensor product. -/
def SymMonCompanions.exchangeLeft : K.toCompanions.NaturalEquiv
    ((Bicategory.Prod.sectR M.unit B).toPseudofunctor.comp K.exchange.tensor)
    (Pseudofunctor.id B) where
  hom :=
    { app X := M.right.hom.app X
      core f := M.right.hom.core f
      isOver f := M.right.hom.isOver f
      naturality₂ η := M.right.hom.naturality₂ η
      naturality_id X := M.right.hom.naturality_id X
      naturality_comp f g := by
        rw [TensorCompanions.mapComp_sectR_exchange]
        exact M.right.hom.naturality_comp f g }
  inv :=
    { app X := M.right.inv.app X
      core f := M.right.inv.core f
      isOver f := M.right.inv.isOver f
      naturality₂ η := M.right.inv.naturality₂ η
      naturality_id X := M.right.inv.naturality_id X
      naturality_comp f g := by
        rw [TensorCompanions.mapComp_sectR_exchange]
        exact M.right.inv.naturality_comp f g }
  hom_inv_app X := M.right.hom_inv_app X
  inv_hom_app X := M.right.inv_hom_app X
  hom_inv_core f := M.right.hom_inv_core f
  inv_hom_core f := M.right.inv_hom_core f

/-- The right unitor of the exchanged tensor product. -/
def SymMonCompanions.exchangeRight : K.toCompanions.NaturalEquiv
    ((Bicategory.Prod.sectL B M.unit).toPseudofunctor.comp K.exchange.tensor)
    (Pseudofunctor.id B) where
  hom :=
    { app X := M.left.hom.app X
      core f := M.left.hom.core f
      isOver f := M.left.hom.isOver f
      naturality₂ η := M.left.hom.naturality₂ η
      naturality_id X := M.left.hom.naturality_id X
      naturality_comp f g := by
        rw [TensorCompanions.mapComp_sectL_exchange]
        exact M.left.hom.naturality_comp f g }
  inv :=
    { app X := M.left.inv.app X
      core f := M.left.inv.core f
      isOver f := M.left.inv.isOver f
      naturality₂ η := M.left.inv.naturality₂ η
      naturality_id X := M.left.inv.naturality_id X
      naturality_comp f g := by
        rw [TensorCompanions.mapComp_sectL_exchange]
        exact M.left.inv.naturality_comp f g }
  hom_inv_app X := M.left.hom_inv_app X
  inv_hom_app X := M.left.inv_hom_app X
  hom_inv_core f := M.left.hom_inv_core f
  inv_hom_core f := M.left.inv_hom_core f

/-- The braiding of the exchanged tensor product. -/
def SymMonCompanions.exchangeBraid : K.toCompanions.NaturalEquiv K.exchange.tensor
    ((Bicategory.Prod.swap B B).toPseudofunctor.comp K.exchange.tensor) where
  hom :=
    { app X := M.braid.hom.app (X.2, X.1)
      core f := M.braid.hom.core (f.2 ×ₘ f.1)
      isOver f := M.braid.hom.isOver (f.2 ×ₘ f.1)
      naturality₂ {_ _} {f g} η := M.braid.hom.naturality₂
        (f := f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1)
      naturality_id X := M.braid.hom.naturality_id (X.2, X.1)
      naturality_comp f g := M.braid.hom.naturality_comp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1) }
  inv :=
    { app X := M.braid.inv.app (X.2, X.1)
      core f := M.braid.inv.core (f.2 ×ₘ f.1)
      isOver f := M.braid.inv.isOver (f.2 ×ₘ f.1)
      naturality₂ {_ _} {f g} η := M.braid.inv.naturality₂
        (f := f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1)
      naturality_id X := M.braid.inv.naturality_id (X.2, X.1)
      naturality_comp f g := M.braid.inv.naturality_comp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1) }
  hom_inv_app X := M.braid.hom_inv_app (X.2, X.1)
  inv_hom_app X := M.braid.inv_hom_app (X.2, X.1)
  hom_inv_core f := M.braid.hom_inv_core (f.2 ×ₘ f.1)
  inv_hom_core f := M.braid.inv_hom_core (f.2 ×ₘ f.1)

end CategoryTheory.Bicategory

namespace CobordismLow

open FramedSurface
open FramedBordism (Relabelling SquareCore)

variable {X X' Y Y' Z Z' W W' : FramedPoints}

namespace FramedPoints.Bijection

theorem pentagon_exchange (A B C D : FramedPoints) :
    ((Bijection.refl D).disjUnion (assoc C B A).symm).trans
        ((assoc D (C.disjUnion B) A).symm.trans
          ((assoc D C B).symm.disjUnion (Bijection.refl A))) =
      (assoc D C (B.disjUnion A)).symm.trans (assoc (D.disjUnion C) B A).symm := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ ?_
  · simp [toFun_trans, toFun_assoc_symm, toFun_disjUnion_left, toFun_refl, assocInvPoint, hu]
  · rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [toFun_trans, toFun_assoc_symm, toFun_disjUnion_left, toFun_disjUnion_right,
        assocInvPoint, hv]
    · rcases mem_carrier_disjUnion.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
        simp [toFun_trans, toFun_assoc_symm, toFun_disjUnion_left, toFun_disjUnion_right,
          toFun_refl, assocInvPoint, hw]

theorem left_triangle_exchange (A B : FramedPoints) :
    (assoc B A FramedPoints.empty).symm.trans (rightUnit (B.disjUnion A)) =
      (Bijection.refl B).disjUnion (rightUnit A) := by
  rw [← right_triangle B A, ← trans_assoc, symm_trans, refl_trans]

theorem middle_triangle_exchange (A B : FramedPoints) :
    (assoc B FramedPoints.empty A).symm.trans ((rightUnit B).disjUnion (Bijection.refl A)) =
      (Bijection.refl B).disjUnion (leftUnit A) := by
  rw [← triangle B A, ← trans_assoc, symm_trans, refl_trans]

theorem right_triangle_exchange (A B : FramedPoints) :
    (assoc FramedPoints.empty B A).symm.trans ((leftUnit B).disjUnion (Bijection.refl A)) =
      leftUnit (B.disjUnion A) := by
  rw [← left_triangle B A, ← trans_assoc, symm_trans, refl_trans]

end FramedPoints.Bijection

namespace FramedBordism.SquareCore

variable (M : FramedBordism X X') (N : FramedBordism Y Y') (P : FramedBordism Z Z')
  (Q : FramedBordism W W')

theorem pentagon_exchange :
    ((ofMap (Relabelling.refl Q).toFun : SquareCore Q Q).disjUnion (assocInvCore P N M)).comp
        ((assocInvCore Q (P.disjUnion N) M).comp
          ((assocInvCore Q P N).disjUnion
            (ofMap (Relabelling.refl M).toFun : SquareCore M M))) =
      (assocInvCore Q P (N.disjUnion M)).comp (assocInvCore (Q.disjUnion P) N M) := by
  simp only [disjUnion_ofMap, comp_toFun]
  refine ofMap_congr fun q hq ↦ ?_
  simp only [Relabelling.toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
  · simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_left,
      Relabelling.toFun_refl, movePoint_assocInvPoint_left]
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_left,
        Relabelling.toFun_disjUnion_right, movePoint_assocInvPoint_left,
        movePoint_assocInvPoint_middle]
    · rcases (mem_disjUnion _ _).1 hr with ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ <;>
        simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_left,
          Relabelling.toFun_disjUnion_right, Relabelling.toFun_refl,
          movePoint_assocInvPoint_middle, movePoint_assocInvPoint_right]

theorem left_triangle_exchange :
    (assocInvCore N M (FramedBordism.id FramedPoints.empty)).comp
        (ofMap (Relabelling.rightUnit (N.disjUnion M)).toFun :
          SquareCore ((N.disjUnion M).disjUnion (FramedBordism.id FramedPoints.empty))
            (N.disjUnion M)) =
      (ofMap (Relabelling.refl N).toFun : SquareCore N N).disjUnion
        (ofMap (Relabelling.rightUnit M).toFun :
          SquareCore (M.disjUnion (FramedBordism.id FramedPoints.empty)) M) := by
  simp only [disjUnion_ofMap, comp_toFun]
  refine ofMap_congr fun q hq ↦ ?_
  simp only [Relabelling.toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
  · simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_left,
      Relabelling.toFun_refl, Relabelling.toFun_rightUnit, movePoint_assocInvPoint_left,
      movePoint_unshiftCoords]
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_right,
        Relabelling.toFun_rightUnit, movePoint_assocInvPoint_middle, movePoint_unshiftCoords]
    · exact absurd (sheet_empty_carrier ▸ hr) (notMem_empty r)

theorem middle_triangle_exchange :
    (assocInvCore N (FramedBordism.id FramedPoints.empty) M).comp
        ((ofMap (Relabelling.rightUnit N).toFun :
            SquareCore (N.disjUnion (FramedBordism.id FramedPoints.empty)) N).disjUnion
          (ofMap (Relabelling.refl M).toFun : SquareCore M M)) =
      (ofMap (Relabelling.refl N).toFun : SquareCore N N).disjUnion
        (ofMap (Relabelling.leftUnit M).toFun :
          SquareCore ((FramedBordism.id FramedPoints.empty).disjUnion M) M) := by
  simp only [disjUnion_ofMap, comp_toFun]
  refine ofMap_congr fun q hq ↦ ?_
  simp only [Relabelling.toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
  · simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_left,
      Relabelling.toFun_refl, Relabelling.toFun_rightUnit, movePoint_assocInvPoint_left,
      movePoint_unshiftCoords]
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, hr, rfl⟩ | ⟨r, -, rfl⟩
    · exact absurd (sheet_empty_carrier ▸ hr) (notMem_empty r)
    · simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_right,
        Relabelling.toFun_leftUnit, Relabelling.toFun_refl, movePoint_assocInvPoint_right,
        movePoint_unshiftCoords]

theorem right_triangle_exchange :
    (assocInvCore (FramedBordism.id FramedPoints.empty) N M).comp
        ((ofMap (Relabelling.leftUnit N).toFun :
            SquareCore ((FramedBordism.id FramedPoints.empty).disjUnion N) N).disjUnion
          (ofMap (Relabelling.refl M).toFun : SquareCore M M)) =
      (ofMap (Relabelling.leftUnit (N.disjUnion M)).toFun :
          SquareCore ((FramedBordism.id FramedPoints.empty).disjUnion (N.disjUnion M))
            (N.disjUnion M)) := by
  simp only [disjUnion_ofMap, comp_toFun]
  refine ofMap_congr fun q hq ↦ ?_
  simp only [Relabelling.toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact absurd (sheet_empty_carrier ▸ hp) (notMem_empty p)
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;>
      simp only [Relabelling.toFun_assoc_symm, Relabelling.toFun_disjUnion_left,
        Relabelling.toFun_disjUnion_right, Relabelling.toFun_leftUnit, Relabelling.toFun_refl,
        movePoint_assocInvPoint_middle, movePoint_assocInvPoint_right, movePoint_unshiftCoords]

end FramedBordism.SquareCore

namespace FramedPoints

open Bicategory

/-- The data of the exchanged disjoint union. -/
def exchangedData : SymMonCompanions tensorCompanions.exchange where
  unit := FramedPoints.empty
  assoc := symMonCompanions.exchangeAssoc
  left := symMonCompanions.exchangeLeft
  right := symMonCompanions.exchangeRight
  assoc_hom_canonical φ ψ χ := symMonCompanions.assoc_inv_canonical χ ψ φ
  assoc_inv_canonical φ ψ χ := symMonCompanions.assoc_hom_canonical χ ψ φ
  pentagon_app A B C D := Bijection.pentagon_exchange A B C D
  left_triangle_app A B := Bijection.left_triangle_exchange A B
  middle_triangle_app A B := Bijection.middle_triangle_exchange A B
  right_triangle_app A B := Bijection.right_triangle_exchange A B
  pentagon_core f g h k := SquareCore.pentagon_exchange f g h k
  left_triangle_core f g := SquareCore.left_triangle_exchange f g
  middle_triangle_core f g := SquareCore.middle_triangle_exchange f g
  right_triangle_core f g := SquareCore.right_triangle_exchange f g
  braid := symMonCompanions.exchangeBraid
  braid_canonical φ ψ := symMonCompanions.braid_canonical ψ φ
  symm_app A B := symMonCompanions.symm_app B A
  hexR_app A B C := symMonCompanions.hexS_app C B A
  hexS_app A B C := symMonCompanions.hexR_app C B A
  symm_core f g := symMonCompanions.symm_core g f
  hexR_core f g h := symMonCompanions.hexS_core h g f
  hexS_core f g h := symMonCompanions.hexR_core h g f

end FramedPoints

end CobordismLow
