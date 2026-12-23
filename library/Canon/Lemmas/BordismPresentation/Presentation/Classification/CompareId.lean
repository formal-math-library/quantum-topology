/-
Comparison of cells of two balanced pseudomonoids on one object along its identity.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Compare

/-!
# Comparison along an identity

A square whose legs are isomorphic to identities is the isomorphism of its other sides with unitors
inserted.  The squares of identities, pasted squares, tensor products of squares and the naturality
squares of the associator, the braiding and the unitors at identities are of this form.  So two
balanced pseudomonoids on one object whose cells are conjugate by isomorphisms of the
multiplications and the units are compared along the identity.

## Main results

* `Classification.idLegs`: the square of an isomorphism.
* `Classification.cellsCompare_id`: conjugate cells are compared along the identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace BordismPresentation.Classification

section Squares

variable {C : Type*} [Bicategory C] {a b c : C}

/-- The square with legs isomorphic to identities made of an isomorphism of the other sides. -/
def idLegs {u : a ⟶ a} {v : b ⟶ b} {x x' : a ⟶ b} (iu : u ≅ 𝟙 a) (iv : v ≅ 𝟙 b) (e : x ≅ x') :
    u ≫ x' ≅ x ≫ v :=
  whiskerRightIso iu x' ≪≫ λ_ x' ≪≫ e.symm ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x iv.symm

/-- Squares of isomorphisms commute with the cells which these isomorphisms conjugate. -/
theorem squareComm_idLegs {u : a ⟶ a} {v : b ⟶ b} {x x' y y' : a ⟶ b} (iu : u ≅ 𝟙 a)
    (iv : v ≅ 𝟙 b) (e₁ : x ≅ x') (e₂ : y ≅ y') {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : e₁.hom ≫ σ' = σ ≫ e₂.hom) : SquareComm (idLegs iu iv e₁) (idLegs iu iv e₂) σ σ' := by
  have h' : σ' ≫ e₂.inv = e₁.inv ≫ σ := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  simp only [SquareComm, idLegs, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, reassoc_of% h', whisker_exchange,
    rightUnitor_inv_naturality_assoc]

/-- Squares of isomorphisms are pasted to the square of their horizontal composite. -/
theorem pasteNat_idLegs {u : a ⟶ a} {v : b ⟶ b} {w : c ⟶ c} {x x' : a ⟶ b} {y y' : b ⟶ c}
    (iu : u ≅ 𝟙 a) (iv : v ≅ 𝟙 b) (iw : w ≅ 𝟙 c) (e : x ≅ x') (f : y ≅ y') :
    pasteNat (idLegs iu iv e) (idLegs iv iw f) =
      idLegs iu iw (whiskerRightIso e y ≪≫ whiskerLeftIso x' f) := by
  ext
  simp [pasteNat, idLegs, whisker_exchange_assoc]

/-- The square of an identity is the square of the identity isomorphism. -/
theorem idNat_id (a : C) :
    idNat (𝟙 a) = idLegs (Iso.refl (𝟙 a)) (Iso.refl (𝟙 a)) (Iso.refl (𝟙 a)) := by
  ext
  simp [idNat, idLegs]

/-- The naturality square of a transformation at an identity. -/
theorem naturality_id {D : Type*} [Bicategory D] {F G : D ⥤ᵖ C} (η : F ⟶ G) (x : D) :
    η.naturality (𝟙 x) = idLegs (F.mapId x) (G.mapId x) (Iso.refl (η.app x)) := by
  ext
  rw [← cancel_mono (η.app x ◁ (G.mapId x).hom), η.naturality_id]
  simp [idLegs]

/-- A homomorphism carries squares of isomorphisms to squares of isomorphisms. -/
theorem mapSquare_idLegs {D : Type*} [Bicategory D] (T : C ⥤ᵖ D) {u : a ⟶ a} {v : b ⟶ b}
    {x x' : a ⟶ b} (iu : u ≅ 𝟙 a) (iv : v ≅ 𝟙 b) (e : x ≅ x') :
    T.mapSquare (idLegs iu iv e) =
      idLegs (T.map₂Iso iu ≪≫ T.mapId a) (T.map₂Iso iv ≪≫ T.mapId b) (T.map₂Iso e) := by
  have hρ : T.map₂ (ρ_ x).inv = (ρ_ (T.map x)).inv ≫ T.map x ◁ (T.mapId b).inv ≫
      (T.mapComp x (𝟙 b)).inv := by
    rw [← cancel_mono (T.map₂ (ρ_ x).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
      T.map₂_right_unitor]
    simp
  ext
  simp only [Pseudofunctor.mapSquare, idLegs, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, T.map₂_comp, hρ, T.map₂_whisker_right,
    T.map₂_whisker_left, T.map₂_left_unitor]
  simp

end Squares

variable (N : SymMonBicat.{w, v, u}) {A : N.carrier}

/-- The tensor product of two squares of isomorphisms. -/
theorem tensorNat_idLegs {a b c d : N.carrier} {u : a ⟶ a} {u' : b ⟶ b} {x x' : a ⟶ b}
    {t : c ⟶ c} {t' : d ⟶ d} {y y' : c ⟶ d} (iu : u ≅ 𝟙 a) (iu' : u' ≅ 𝟙 b) (e : x ≅ x')
    (it : t ≅ 𝟙 c) (it' : t' ≅ 𝟙 d) (f : y ≅ y') :
    N.monoidal.tensorNat (idLegs iu iu' e) (idLegs it it' f) =
      idLegs (N.monoidal.tensorHomIso iu it ≪≫ N.monoidal.tensorIdIso a c)
        (N.monoidal.tensorHomIso iu' it' ≪≫ N.monoidal.tensorIdIso b d)
        (N.monoidal.tensorHomIso e f) :=
  have h : Iso.prod (idLegs iu iu' e) (idLegs it it' f) =
      idLegs (C := N.carrier × N.carrier) (a := (a, c)) (b := (b, d)) (u := u ×ₘ t)
        (v := u' ×ₘ t') (x := x ×ₘ y) (x' := x' ×ₘ y') (Iso.prod iu it) (Iso.prod iu' it')
        (Iso.prod e f) := Iso.ext (Prod.ext (by simp [idLegs]) (by simp [idLegs]))
  (congrArg (fun s : (u ×ₘ t) ≫ (x' ×ₘ y') ≅ (x ×ₘ y) ≫ (u' ×ₘ t') =>
    N.monoidal.tensor.mapSquare s) h).trans (mapSquare_idLegs (a := (a, c)) (b := (b, d))
      (u := u ×ₘ t) (v := u' ×ₘ t') (x := x ×ₘ y) (x' := x' ×ₘ y') N.monoidal.tensor
      (Iso.prod iu it) (Iso.prod iu' it') (Iso.prod e f))

/-- The tensor product of two identity isomorphisms is the identity isomorphism. -/
theorem tensorHomIso_refl {a b c d : N.carrier} (f : a ⟶ b) (g : c ⟶ d) :
    N.monoidal.tensorHomIso (Iso.refl f) (Iso.refl g) = Iso.refl _ :=
  Iso.ext (N.monoidal.tensor.map₂_id _)

/-- The associator square at identities. -/
theorem assocNat_id : N.monoidal.assocNat (𝟙 A) (𝟙 A) (𝟙 A) =
    idLegs
      (N.monoidal.tensorHomIso (N.monoidal.tensorIdIso A A) (Iso.refl _) ≪≫
        N.monoidal.tensorIdIso (N.monoidal.tensorObj A A) A)
      (N.monoidal.tensorHomIso (Iso.refl _) (N.monoidal.tensorIdIso A A) ≪≫
        N.monoidal.tensorIdIso A (N.monoidal.tensorObj A A))
      (Iso.refl (N.monoidal.assocApp A A A)) := by
  refine (naturality_id N.monoidal.associator.hom ((A, A), A)).trans ?_
  congr 1
  exact Iso.ext ((congrArg (· ≫ _) ((((Pseudofunctor.id N.carrier).prod
      N.monoidal.tensor).comp N.monoidal.tensor).map₂_id _)).trans (Category.id_comp _))

/-- The braiding square at identities. -/
theorem bNat_id : N.symmetric.braiding.bNat (𝟙 A) (𝟙 A) =
    idLegs (N.monoidal.tensorIdIso A A) (N.monoidal.tensorIdIso A A)
      (Iso.refl (N.symmetric.braiding.bApp A A)) := by
  refine (naturality_id N.symmetric.braiding.hom (A, A)).trans ?_
  congr 1
  exact Iso.ext ((congrArg (· ≫ _) (N.monoidal.tensor.map₂_id _)).trans (Category.id_comp _))

/-- The left unitor square at an identity. -/
theorem lNat_id : N.monoidal.tensorUnit.lNat (𝟙 A) =
    idLegs (N.monoidal.tensorIdIso N.monoidal.tensorUnit.unit A) (Iso.refl (𝟙 A))
      (Iso.refl (N.monoidal.tensorUnit.lApp A)) := by
  refine (naturality_id N.monoidal.tensorUnit.leftUnitor.hom A).trans ?_
  congr 1
  exact Iso.ext ((congrArg (· ≫ _) (N.monoidal.tensor.map₂_id _)).trans (Category.id_comp _))

/-- The right unitor square at an identity. -/
theorem rNat_id : N.monoidal.tensorUnit.rNat (𝟙 A) =
    idLegs (N.monoidal.tensorIdIso A N.monoidal.tensorUnit.unit) (Iso.refl (𝟙 A))
      (Iso.refl (N.monoidal.tensorUnit.rApp A)) := by
  refine (naturality_id N.monoidal.tensorUnit.rightUnitor.hom A).trans ?_
  congr 1
  exact Iso.ext ((congrArg (· ≫ _) (N.monoidal.tensor.map₂_id _)).trans (Category.id_comp _))

variable {m m' : N.monoidal.tensorObj A A ⟶ A} {e e' : N.monoidal.tensorUnit.unit ⟶ A}
  (a : m ≅ m') (b : e ≅ e')
  {α : N.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : N.monoidal.tensorHom e (𝟙 A) ≫ m ≅ N.monoidal.tensorUnit.lApp A}
  {r : N.monoidal.tensorHom (𝟙 A) e ≫ m ≅ N.monoidal.tensorUnit.rApp A}
  {c : m ≅ N.symmetric.braiding.bApp A A ≫ m} {t : 𝟙 A ≅ 𝟙 A}
  {α' : N.monoidal.tensorHom m' (𝟙 A) ≫ m' ≅
    N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m' ≫ m'}
  {l' : N.monoidal.tensorHom e' (𝟙 A) ≫ m' ≅ N.monoidal.tensorUnit.lApp A}
  {r' : N.monoidal.tensorHom (𝟙 A) e' ≫ m' ≅ N.monoidal.tensorUnit.rApp A}
  {c' : m' ≅ N.symmetric.braiding.bApp A A ≫ m'} {t' : 𝟙 A ≅ 𝟙 A}

/-- Cells conjugate by isomorphisms of the multiplications and the units are compared along the
identity. -/
theorem cellsCompare_id
    (hα : (whiskerRightIso (N.monoidal.tensorHomIso a (Iso.refl (𝟙 A))) m ≪≫
        whiskerLeftIso (N.monoidal.tensorHom m' (𝟙 A)) a).hom ≫ α'.hom =
      α.hom ≫ N.monoidal.assocApp A A A ◁
        (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 A)) a) m ≪≫
          whiskerLeftIso (N.monoidal.tensorHom (𝟙 A) m') a).hom)
    (hl : (whiskerRightIso (N.monoidal.tensorHomIso b (Iso.refl (𝟙 A))) m ≪≫
        whiskerLeftIso (N.monoidal.tensorHom e' (𝟙 A)) a).hom ≫ l'.hom = l.hom)
    (hr : (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 A)) b) m ≪≫
        whiskerLeftIso (N.monoidal.tensorHom (𝟙 A) e') a).hom ≫ r'.hom = r.hom)
    (hc : a.hom ≫ c'.hom = c.hom ≫ N.symmetric.braiding.bApp A A ◁ a.hom)
    (ht : t.hom = t'.hom) :
    CellsCompare N (𝟙 A) (idLegs (N.monoidal.tensorIdIso A A) (Iso.refl _) a)
      (idLegs (Iso.refl _) (Iso.refl _) b) α l r c t α' l' r' c' t' where
  assoc := by
    simp only [idNat_id, tensorNat_idLegs, tensorHomIso_refl, Iso.refl_trans, assocNat_id,
      pasteNat_idLegs]
    exact squareComm_idLegs _ _ _ _ (by simpa using hα)
  leftUnit := by
    simp only [idNat_id, tensorNat_idLegs, tensorHomIso_refl, Iso.refl_trans, lNat_id,
      pasteNat_idLegs]
    exact squareComm_idLegs _ _ _ _ (by simpa using hl)
  rightUnit := by
    simp only [idNat_id, tensorNat_idLegs, tensorHomIso_refl, Iso.refl_trans, rNat_id,
      pasteNat_idLegs]
    exact squareComm_idLegs _ _ _ _ (by simpa using hr)
  braid := by
    rw [bNat_id, pasteNat_idLegs]
    refine squareComm_idLegs _ _ _ _ ?_
    simpa using hc
  twist := by
    simp only [idNat_id]
    exact squareComm_idLegs _ _ _ _ (by simpa using ht.symm)

end BordismPresentation.Classification
