/-
The second axiom of a monoidal homomorphism without mates.
-/
import Canon.Lemmas.Bicategory.UnitSquares

/-!
# (HTA2) as a triangle of squares

(HTA2) is stated with the mate of the right unit cell `δ`.  Cancelling the mate gives its open
form: the pasting of the square of `ω_{A,1,B}` with that of `1 ⊗ γ` commutes with the square of
`δ ⊗ 1` (`unitRight`), the middle 2-unitor of the target and the image of that of the source
(`hta2_triangle`).

## Main results

* `LegsComm.cancel_left`: a square pasted above two squares cancels, if its left leg has a left
  inverse up to isomorphism and the 2-cells between the legs are whiskered.
* `mateSquare_sqVPaste`: a square below its mate is a unit square.
* `MonoidalHomomorphismData.hta2_triangle`: the open form of (HTA2).
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {D : Type u} [Bicategory.{w, v} D]

/-- Whiskering on the left with a 1-cell which has a left inverse up to isomorphism is
injective on 2-cells. -/
theorem whiskerLeft_cancel_of_retract {a b c : D} {f : b ⟶ a} {p : a ⟶ b} (e : f ≫ p ≅ 𝟙 b)
    {g h : b ⟶ c} {x y : g ⟶ h} (hxy : p ◁ x = p ◁ y) : x = y := by
  have : ∀ z : g ⟶ h, z =
      (λ_ g).inv ≫ e.inv ▷ g ≫ (α_ f p g).hom ≫ f ◁ (p ◁ z) ≫ (α_ f p h).inv ≫ e.hom ▷ h ≫
        (λ_ h).hom := by
    intro z
    calc z = (λ_ g).inv ≫ e.inv ▷ g ≫ ((f ≫ p) ◁ z ≫ e.hom ▷ h) ≫ (λ_ h).hom := by
          rw [whisker_exchange]; simp
      _ = _ := by simp
  rw [this x, hxy, ← this y]

/-- A square pasted above two squares cancels from a relation whose 2-cells between the legs
are whiskered with the legs of that square. -/
theorem LegsComm.cancel_left {a a' b b' c c' : D} {p : a ⟶ b} {q : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {u u₂ : b ⟶ c} {v v₂ : b' ⟶ c'} (F : p ≫ y ≅ x ≫ q)
    {n : u ≫ z ≅ y ≫ v} {m : u₂ ≫ z ≅ y ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂} {f : b ⟶ a}
    (e : f ≫ p ≅ 𝟙 b)
    (h : LegsComm (Bicategory.sqVPaste F n) (Bicategory.sqVPaste F m) (p ◁ s) (q ◁ t)) :
    LegsComm n m s t := by
  refine whiskerLeft_cancel_of_retract e ?_
  have hF : (F.hom ▷ v₂) ≫ (F.inv ▷ v₂) = 𝟙 _ := by rw [hom_inv_whiskerRight]
  unfold LegsComm at h
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  calc p ◁ (s ▷ z ≫ m.hom) = (α_ p u z).inv ≫ ((p ◁ s) ▷ z ≫ (α_ p u₂ z).hom ≫ p ◁ m.hom ≫
        (α_ p y v₂).inv ≫ F.hom ▷ v₂ ≫ (α_ x q v₂).hom) ≫ (α_ x q v₂).inv ≫ F.inv ▷ v₂ ≫
        (α_ p y v₂).hom := by
        simp [reassoc_of% hF]
    _ = p ◁ n.hom ⊗≫ F.hom ▷ v ⊗≫ x ◁ q ◁ t ⊗≫ F.inv ▷ v₂ ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = p ◁ n.hom ⊗≫ ((F.hom ▷ v ≫ (x ≫ q) ◁ t) ≫ F.inv ▷ v₂) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange, Category.assoc, hF]; bicategory

/-- A square below its mate is a unit square, through the counits of the legs, if the unit of
its right leg satisfies the triangle identity. -/
theorem mateSquare_sqVPaste {a a' b b' : D} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'}
    {r₂ : b' ⟶ b} {X : a ⟶ b} {X' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂) (ε₂ : r₂ ≫ l₂ ≅ 𝟙 b')
    (htri : leftZigzag η.hom ε₂.hom = (λ_ _).hom ≫ (ρ_ _).inv) (ε : r₁ ≫ l₁ ≅ 𝟙 a')
    (n : l₁ ≫ X' ≅ X ≫ l₂) :
    LegsComm (sqVPaste (mateSquare η ε n) n) (unitSquare X') ε.hom ε₂.hom := by
  unfold LegsComm
  symm
  simp only [sqVPaste, mateSquare, unitSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ n.hom ⊗≫ r₁ ◁ X ◁ η.hom ▷ l₂ ⊗≫ r₁ ◁ n.inv ▷ (r₂ ≫ l₂) ⊗≫
          (ε.hom ▷ (X' ≫ r₂ ≫ l₂) ≫ 𝟙 a' ◁ X' ◁ ε₂.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ n.hom ⊗≫ r₁ ◁ X ◁ η.hom ▷ l₂ ⊗≫
          r₁ ◁ (n.inv ▷ (r₂ ≫ l₂) ≫ (l₁ ≫ X') ◁ ε₂.hom) ⊗≫
          ε.hom ▷ (X' ≫ 𝟙 b') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ n.hom ⊗≫ r₁ ◁ X ◁ leftZigzag η.hom ε₂.hom ⊗≫
          r₁ ◁ n.inv ▷ 𝟙 b' ⊗≫ ε.hom ▷ (X' ≫ 𝟙 b') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ (n.hom ≫ n.inv) ⊗≫ ε.hom ▷ X' ⊗≫ 𝟙 _ := by
      rw [htri]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A transformation at an identity 1-cell, pasted with a square that is a whiskered inverse
unit comparison and conjugated by unit comparisons, is a unit square. -/
theorem core_unit_tensor {E : Type u₁} [Bicategory.{w₁, v₁} E] {F G : E ⥤ᵖ D}
    (η : Pseudofunctor.StrongTrans F G) {a : E} {W : F.obj a ⟶ F.obj a} (tI : W ≅ 𝟙 (F.obj a))
    (σ : W ≫ W ≅ W ≫ F.map (𝟙 a)) (φ : F.map (𝟙 a) ⟶ W) (ψ : W ⟶ F.map (𝟙 a))
    (g : G.map (𝟙 a) ⟶ 𝟙 (G.obj a)) (e : W ≫ η.app a ≅ η.app a) (hσ : σ.hom = W ◁ ψ)
    (he : e = whiskerRightIso tI _ ≪≫ λ_ _) (hg : g = (G.mapId a).hom) (hψ : ψ ≫ φ = 𝟙 W)
    (hF : (η.naturality (𝟙 a)).hom ≫ η.app a ◁ (G.mapId a).hom =
      (φ ≫ tI.hom) ▷ η.app a ≫ (λ_ (η.app a)).hom ≫ (ρ_ (η.app a)).inv) :
    LegsComm (conjSquare (pasteNat σ (η.naturality (𝟙 a))) e e) (unitSquare (η.app a)) tI.hom
      g := by
  subst he hg
  unfold LegsComm
  symm
  simp only [conjSquare, pasteNat, unitSquare, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, hσ]
  calc
    _ = 𝟙 _ ⊗≫ W ◁ (tI.inv ≫ ψ) ▷ η.app a ⊗≫ W ◁ (η.naturality (𝟙 a)).hom ⊗≫
          ((tI.hom ▷ η.app a ≫ (λ_ (η.app a)).hom) ▷ G.map (𝟙 a) ≫
            η.app a ◁ (G.mapId a).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ W ◁ (tI.inv ≫ ψ) ▷ η.app a ⊗≫
          W ◁ ((η.naturality (𝟙 a)).hom ≫ η.app a ◁ (G.mapId a).hom) ⊗≫
          tI.hom ▷ η.app a ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ W ◁ (tI.inv ≫ (ψ ≫ φ) ≫ tI.hom) ▷ η.app a ⊗≫
          tI.hom ▷ η.app a ⊗≫ 𝟙 _ := by rw [hF]; bicategory
    _ = _ := by rw [hψ, Category.id_comp, Iso.inv_hom_id]; bicategory

end Plain

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U')

/-- The square of `δ ⊗ 1`, to `χ`. -/
def unitRight (A B : M) :
    S'.tensorHom (U'.rApp (H.obj A)) (𝟙 (H.obj B)) ≫ H.χApp A B ≅
      H.tensorEnd (H.tensorEnd (𝟙 (H.obj A)) H.ι.hom) (𝟙 (H.obj B)) ≫
        H.map (S.tensorHom (U.rApp A) (𝟙 B)) :=
  conjSquare (H.tensorSquare (H.δEndSquare A) (H.idSquare B)) (Iso.refl _) (H.unitEnd A B)

/-- The right unit square below its mate is the identity square, through the counits. -/
theorem δSquare_sqVPaste (A : M) :
    LegsComm (Bicategory.sqVPaste (H.δSquare A) (H.δEndSquare A)) (H.idSquare A)
      (U'.rCounitIso (H.obj A)).hom
      ((H.mapComp (U.rInvApp A) (U.rApp A)).inv ≫ H.map₂ (U.rCounitIso A).hom) := by
  have htri := (H.toPseudofunctor.mapAdjunction
    (Equivalence.appAdjunction U.rightUnitor A)).left_triangle
  have h := mateSquare_sqVPaste (H.mapUnitIso (U.rUnitIso A).symm)
    (H.mapCounitIso (U.rCounitIso A)) htri (U'.rCounitIso (H.obj A)) (H.δEndSquare A)
  have h' : LegsComm (unitSquare (𝟙 (H.obj A))) (H.idSquare A) (𝟙 _) (H.mapId A).inv := by
    simp [LegsComm, unitSquare, idSquare, unitors_equal]
  have := h.comp h'
  simp only [Pseudofunctor.mapCounitIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
  exact this

/-- Two identity squares are one, through the unitor. -/
theorem idSquare_sqVPaste (X : M) :
    LegsComm (Bicategory.sqVPaste (H.idSquare X) (H.idSquare X)) (H.idSquare X)
      (λ_ (𝟙 (H.obj X))).hom ((H.mapComp (𝟙 X) (𝟙 X)).inv ≫ H.map₂ (λ_ (𝟙 X)).hom) := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, idSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Pseudofunctor.map₂_left_unitor, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (H.mapId X).inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (H.mapId X).inv ⊗≫ 𝟙 _ ◁ ((H.mapId X).inv ≫ (H.mapId X).hom) ▷ H.map (𝟙 X) ⊗≫
          𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- The tensor of the right unit square and the identity square below that of their mates is the
tensor of identity squares. -/
theorem tensorSquare_sqVPaste (A B : M) :
    LegsComm
      (Bicategory.sqVPaste (H.tensorSquare (H.δSquare A) (H.idSquare B))
        (H.tensorSquare (H.δEndSquare A) (H.idSquare B)))
      (H.tensorSquare (H.idSquare A) (H.idSquare B))
      ((tensorator S'.tensor _ _ _ _).hom ≫
        S'.tensor.map₂ ((U'.rCounitIso (H.obj A)).hom ×ₘ (λ_ (𝟙 (H.obj B))).hom))
      ((H.mapComp _ _).inv ≫ H.map₂ ((tensorator S.tensor _ _ _ _).hom ≫
        S.tensor.map₂ ((U.rCounitIso A).hom ×ₘ (λ_ (𝟙 B)).hom))) := by
  have hT : LegsComm
      (Bicategory.sqVPaste (S'.tensorNat (H.δSquare A) (H.idSquare B))
        (S'.tensorNat (H.δEndSquare A) (H.idSquare B)))
      (S'.tensorNat (Bicategory.sqVPaste (H.δSquare A) (H.δEndSquare A))
        (Bicategory.sqVPaste (H.idSquare B) (H.idSquare B)))
      (tensorator S'.tensor _ _ _ _).hom (tensorator S'.tensor _ _ _ _).hom :=
    S'.tensorNat_sqVPaste _ _ _ _
  have hT' := hT.comp (S'.tensorNat_legs (H.δSquare_sqVPaste A) (H.idSquare_sqVPaste B))
  have hn : LegsComm
      (Bicategory.sqVPaste (tensorComparisonNat H.χ.hom (U.rInvApp A) (𝟙 B))
        (tensorComparisonNat H.χ.hom (U.rApp A) (𝟙 B)))
      (tensorComparisonNat H.χ.hom (U.rInvApp A ≫ U.rApp A) (𝟙 B ≫ 𝟙 B)) _ _ :=
    H.χ.hom.naturality_sqVPaste (U.rInvApp A ×ₘ 𝟙 B : (A, B) ⟶ _) (U.rApp A ×ₘ 𝟙 B)
  have hn' : LegsComm (tensorComparisonNat H.χ.hom (U.rInvApp A ≫ U.rApp A) (𝟙 B ≫ 𝟙 B))
      (tensorComparisonNat H.χ.hom (𝟙 A) (𝟙 B)) _ _ :=
    H.χ.hom.naturality_naturality (f := ((U.rInvApp A ≫ U.rApp A) ×ₘ (𝟙 B ≫ 𝟙 B) : (A, B) ⟶ _))
      (g := (𝟙 A ×ₘ 𝟙 B : (A, B) ⟶ _)) ((U.rCounitIso A).hom ×ₘ (λ_ (𝟙 B)).hom)
  have hχ := hn.comp hn'
  erw [core_comp_map₂, core_comp_map₂] at hχ
  have hP : LegsComm _ _ _ _ := SymBicatComp.core_pasteNat_natural _ _ _ hT' hχ
  exact (congrArg (fun n => LegsComm n _ _ _) (pasteNat_sqVPaste _ _ _ _)).mp hP

/-- Tensored identity squares are the unit square of `χ`, through the unit comparisons. -/
theorem unitSquare_tensorSquare (A B : M) :
    LegsComm (conjSquare (H.tensorSquare (H.idSquare A) (H.idSquare B)) (H.unitEnd A B)
        (H.unitEnd A B))
      (unitSquare (H.χApp A B)) (S'.tensorIdIso (H.obj A) (H.obj B)).hom
      (H.map₂ (S.tensorIdIso A B).hom ≫ (H.mapId _).hom) := by
  have h := H.χ.hom.naturality_id (A, B)
  have hI : (S'.tensorNat (H.idSquare A) (H.idSquare B)).hom =
      S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B)) ◁
        S'.tensor.map₂ ((H.mapId A).inv ×ₘ (H.mapId B).inv) := by
    have h' := S'.tensor.map₂_whisker_left
      (𝟙 (H.obj A) ×ₘ 𝟙 (H.obj B) : (H.obj A, H.obj B) ⟶ _)
      (g := (𝟙 (H.obj A) ×ₘ 𝟙 (H.obj B) : (H.obj A, H.obj B) ⟶ _))
      (h := (H.map (𝟙 A) ×ₘ H.map (𝟙 B) : (H.obj A, H.obj B) ⟶ _))
      ((H.mapId A).inv ×ₘ (H.mapId B).inv)
    simp only [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
      Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_symm_eq]
    erw [h']
    simp
  have hψ : S'.tensor.map₂ ((H.mapId A).inv ×ₘ (H.mapId B).inv) ≫
      S'.tensor.map₂ ((H.mapId A).hom ×ₘ (H.mapId B).hom) =
        𝟙 (S'.tensor.map (𝟙 (H.obj A) ×ₘ 𝟙 (H.obj B))) := by
    rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg S'.tensor.map₂ (Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _))).trans
      (S'.tensor.map₂_id _)
  exact core_unit_tensor H.χ.hom (a := (A, B)) (S'.tensorIdIso _ _)
    (S'.tensorNat (H.idSquare A) (H.idSquare B))
    (S'.tensor.map₂ ((H.mapId A).hom ×ₘ (H.mapId B).hom))
    (S'.tensor.map₂ ((H.mapId A).inv ×ₘ (H.mapId B).inv))
    (H.map₂ (S.tensorIdIso A B).hom ≫ (H.mapId _).hom) (H.unitEnd A B) hI rfl rfl hψ h

/-- The 1-cell `r′• ⊗ 1` has a left inverse up to isomorphism. -/
def rInvTensorRetract (A B : M) :
    S'.tensorHom (U'.rApp (H.obj A)) (𝟙 (H.obj B)) ≫
        S'.tensorHom (U'.rInvApp (H.obj A)) (𝟙 (H.obj B)) ≅
      𝟙 (S'.tensorObj (S'.tensorObj (H.obj A) U'.unit) (H.obj B)) :=
  tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (U'.rUnitIso _) (λ_ _) ≪≫ S'.tensorIdIso _ _

end

/-- (HTA2) without mates: the pasting of the square of `ω_{A,1,B}` with that of `1 ⊗ γ` commutes
with the square of `δ ⊗ 1` and the two middle 2-unitors. -/
theorem hta2_triangle {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) (hH : H.HTA2 MB MB') (A B : M) :
    LegsComm (Bicategory.sqVPaste (H.unitMiddle A B) (H.unitLast A B)) (H.unitRight A B)
      (MB'.twoUnitors.middleApp (H.obj A) (H.obj B)).hom
      ((H.mapComp _ _).inv ≫ H.map₂ (MB.twoUnitors.middleApp A B).hom) := by
  let s := tensorator MB'.tensor (MB'.tensorUnit.rInvApp (H.obj A))
      (MB'.tensorUnit.rApp (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj B)) ≪≫
    MB'.tensorHomIso (MB'.tensorUnit.rCounitIso (H.obj A)) (λ_ (𝟙 (H.obj B))) ≪≫
    MB'.tensorIdIso (H.obj A) (H.obj B)
  let t := (H.mapComp (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 B))
      (MB.tensorHom (MB.tensorUnit.rApp A) (𝟙 B))).symm ≪≫
    H.map₂Iso (tensorator MB.tensor _ _ _ _ ≪≫
      MB.tensorHomIso (MB.tensorUnit.rCounitIso A) (λ_ (𝟙 B)) ≪≫ MB.tensorIdIso A B) ≪≫
    H.mapId _
  have hk : LegsComm (Bicategory.sqVPaste (H.unitFirst A B) (H.unitRight A B))
      (unitSquare (H.χApp A B)) s.hom t.hom := by
    have h := ((H.tensorSquare_sqVPaste A B).congr_ends (H.unitEnd A B) (H.unitEnd A B)
      (SquareComm.sqVPaste
        (conjSquare_squareComm (H.tensorSquare (H.δSquare A) (H.idSquare B)) (H.unitEnd A B)
          (Iso.refl _))
        (conjSquare_squareComm (H.tensorSquare (H.δEndSquare A) (H.idSquare B)) (Iso.refl _)
          (H.unitEnd A B)))
      (conjSquare_squareComm _ _ _)).comp (H.unitSquare_tensorSquare A B)
    simp only [s, t, Iso.trans_hom, Iso.symm_hom, TensorAssociator.tensorHomIso,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    simp only [Category.assoc, PrelaxFunctor.map₂_comp] at h ⊢
    exact h
  have h := (hta2_iff H).1 hH A B
  have hc := h.comp (hk.inv s t)
  refine LegsComm.cancel_left (H.unitFirst A B) (H.rInvTensorRetract A B) ?_
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mp hc
  · rw [Iso.comp_inv_eq]
    simp only [s, TwoUnitors.μFig, Iso.trans_hom, whiskerLeftIso_hom]
  · rw [Iso.comp_inv_eq]
    simp only [t, TwoUnitors.μFig, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv,
      PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Category.assoc,
      whiskerLeft_comp, Iso.inv_hom_id_assoc]

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
