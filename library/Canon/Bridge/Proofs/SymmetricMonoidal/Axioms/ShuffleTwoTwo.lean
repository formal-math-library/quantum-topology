/-
The equation of two objects moving past two for a bundled symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.ShuffleCells
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Sylleptic

/-!
# The equation (SM4)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

/-- The counit of an associator tensored with an object on the left, read backwards. -/
def leftCounitInv (c d a b : M.carrier) :
    𝟙 (M.monoidal.tensorObj c (M.monoidal.tensorObj d (M.monoidal.tensorObj a b))) ⟶
        (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp d a b)) ≫ (M.monoidal.tensorHom (𝟙 c)
        (M.monoidal.assocApp d a b)) :=
  (@WeakInverse.tensorLeft M.carrier _ _ _ (symMonData M) c _ _
    (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((d, a), b)))).counit.inv

/-- The pentagonator with one edge reversed, typed in the bundle. -/
def splitCell (a b c d : M.carrier) :
    M.monoidal.assocApp a b (M.monoidal.tensorObj c d) ≅ M.monoidal.assocInvApp
        (M.monoidal.tensorObj a b) c d ≫ (M.monoidal.tensorHom (M.monoidal.assocApp a b c) (𝟙 d))
        ≫ M.monoidal.assocApp a (M.monoidal.tensorObj b c) d ≫
      (M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d)) :=
  @SymmetricMonoidalBicategoryData.pentagonatorSplit M.carrier _ (symMonData M) a b c d

/-- The pentagonator with one edge reversed of the data is `splitCell`. -/
theorem symMonData_pentagonatorSplit (a b c d : M.carrier) :
    @SymmetricMonoidalBicategoryData.pentagonatorSplit M.carrier _ (symMonData M) a b c d =
      splitCell M a b c d := rfl

/-- The triangle of an associator tensored with an object on the left, read backwards. -/
theorem leftCounitInv_triangle (c d a b : M.carrier) :
    (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b)) ◁ leftCounitInv M c d a b ⊗≫
        (M.monoidal.whiskerTensorLeft c (M.monoidal.assocUnitIso d a b)).inv ▷
            (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b)) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  have hw := congrArg Iso.inv (whiskerTensorLeft_eq M c
    (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((d, a), b))))
  erw [hw]
  refine leftZigzag_inv _ _ ?_
  exact (congrArg₂ leftZigzag
    (tensorAdjunction_unit_left M (WeakInverse.ofEquivalence
      (appEquiv M.monoidal.associator ((d, a), b))) (M.monoidal.assocAdjunction d a b) rfl c).symm
    (tensorAdjunction_counit_left M (WeakInverse.ofEquivalence
      (appEquiv M.monoidal.associator ((d, a), b))) (M.monoidal.assocAdjunction d a b) rfl c).symm
    ).trans (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id c)
      (M.monoidal.assocAdjunction d a b)).left_triangle

set_option maxHeartbeats 1600000 in
/-- The equation (SM4). -/
theorem symMonData_sm4 (a b c d : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM4 M.carrier _ (symMonData M) a b c d := by
  have h := M.symmetric.shuffleTwoTwo a b c d
  simp only [SymmetricMonoidalBicategoryData.SM4, pentagonatorMixed_hom M,
    symMonData_pentagonatorSplit, symMonData_tensorHom, symMonData_tensorObj,
    symMonData_associator_hom, symMonData_associator_inv, symMonData_braiding,
    symMonData_hexagonatorForward, symMonData_hexagonatorReverse]
  let l₁ := M.monoidal.assocInvApp a (M.monoidal.tensorObj b c) d
  let l₂ := (M.monoidal.tensorHom (M.monoidal.assocInvApp a b c) (𝟙 d))
  let l₃ := (M.monoidal.tensorHom (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) c) (𝟙 d))
  let l₄ := M.monoidal.assocApp c (M.monoidal.tensorObj a b) d
  let l₅ := (M.monoidal.tensorHom (𝟙 c) (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d))
  let q := (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp d a b))
  let m₁ := (M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d))
  let m₂ := (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b (M.monoidal.tensorObj c d)))
  let m₃ := M.monoidal.assocInvApp a (M.monoidal.tensorObj c d) b
  let m₄ := (M.monoidal.tensorHom (M.symmetric.braiding.bApp a (M.monoidal.tensorObj c d)) (𝟙 b))
  let m₅ := (M.monoidal.tensorHom (M.monoidal.assocApp c d a) (𝟙 b))
  let m₆ := M.monoidal.assocApp c (M.monoidal.tensorObj d a) b
  let m₇ := (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b))
  let Φ : (l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ q ⟶
        M.monoidal.assocApp a (M.monoidal.tensorObj b c) d ≫ m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆) →
      (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ⟶ m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆ ≫ m₇) := fun m =>
    𝟙 _ ⊗≫ (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ◁ leftCounitInv M c d a b ⊗≫ l₁ ◁ m ▷ m₇ ⊗≫
      (M.monoidal.assocCounitIso a (M.monoidal.tensorObj b c) d).hom ▷ (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅
          ≫ m₆ ≫ m₇) ⊗≫ 𝟙 _
  refine Eq.trans ?_ (Eq.trans (congrArg Φ h) ?_)
  · have key := shuffleSide_short (F := (M.monoidal.assocCounitIso a
      (M.monoidal.tensorObj b c) d).hom) (leftCounitInv M c d a b)
      (M.symmetric.hexagonators.hexR (M.monoidal.tensorObj a b) c d).inv
          (M.monoidal.pentagonator.leftMate a b c d)
      (splitCell M c d a b).hom (M.monoidal.whiskerTensorLeft c (M.monoidal.assocUnitIso d a b)).inv
      (leftCounitInv_triangle M c d a b) (M.symmetric.hexagonators.hexS a b
          (M.monoidal.tensorObj c d)).hom
    refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) key.symm).trans ?_)
    · bicategory
    · simp only [Φ, l₁, l₂, l₃, l₄, l₅, q, m₁, m₂, m₃, m₄, m₅, m₆, m₇,
        Hexagonators.shuffleTwoTwoA, rightMate_eq, symMonData_pentagonatorSplit]
      bicategory
  · let o := M.monoidal.tensorObj
    let T := fun {w x y z : M.carrier} (f : w ⟶ x) (g : y ⟶ z) => M.monoidal.tensorHom f g
    let A := M.monoidal.assocApp
    let Ai := M.monoidal.assocInvApp
    let β := M.symmetric.braiding.bApp
    let f : l₂ ≫ l₃ ⟶
        (T (T (𝟙 a) (β b c)) (𝟙 d) ≫ T (Ai a c b) (𝟙 d) ≫ T (T (β a c) (𝟙 b)) (𝟙 d)) ≫
          T (A c a b) (𝟙 d) :=
      𝟙 _ ⊗≫ (l₂ ≫ l₃) ◁
          (M.monoidal.whiskerTensorRight (M.monoidal.assocCounitIso c a b).symm d).hom ⊗≫
        (M.monoidal.tensorRightIso3 (M.symmetric.hexagonators.hexS a b c) d).hom ▷
          T (A c a b) (𝟙 d) ⊗≫ 𝟙 _
    let nat : A (o a c) d b ≫ T (β a c) (𝟙 (o d b)) ⟶
        T (T (β a c) (𝟙 d)) (𝟙 b) ≫ A (o c a) d b :=
      (M.monoidal.assocNat (β a c) (𝟙 d) (𝟙 b) ≪≫ whiskerLeftIso _
        (M.monoidal.tensorHomIso (Iso.refl (β a c)) (M.monoidal.tensorIdIso d b))).inv
    have hinv : (whiskerRightIso (M.monoidal.tensorHomIso (Iso.refl (β a c))
          (M.monoidal.tensorIdIso d b).symm) (Ai (o c a) d b) ≪≫
          M.monoidal.assocInvNat (β a c) (𝟙 d) (𝟙 b)).hom =
        𝟙 _ ⊗≫ (M.monoidal.assocCounitIso (o a c) d b).inv ▷
            (T (β a c) (𝟙 (o d b)) ≫ Ai (o c a) d b) ⊗≫
          Ai (o a c) d b ◁ nat ▷ Ai (o c a) d b ⊗≫
          (Ai (o a c) d b ≫ T (T (β a c) (𝟙 d)) (𝟙 b)) ◁
            (M.monoidal.assocUnitIso (o c a) d b).inv ⊗≫ 𝟙 _ := by
      rw [← associatorInvNat_eq M]
      exact mate_hom_of_iso (e := appEquiv M.monoidal.associator ((o a c, d), b))
        (e' := appEquiv M.monoidal.associator ((o c a, d), b))
        (M.monoidal.assocNat (β a c) (𝟙 d) (𝟙 b))
        (M.monoidal.tensorHomIso (Iso.refl (β a c)) (M.monoidal.tensorIdIso d b).symm)
    let h : T (Ai a c d) (𝟙 b) ≫ T (T (β a c) (𝟙 d)) (𝟙 b) ≫ T (A c a d) (𝟙 b) ≫
        T (T (𝟙 c) (β a d)) (𝟙 b) ⟶ m₄ ≫ m₅ :=
      𝟙 _ ⊗≫ T (Ai a c d) (𝟙 b) ◁
          (M.monoidal.tensorRightIso3 (M.symmetric.hexagonators.hexR a c d).symm b).hom ⊗≫
        (M.monoidal.whiskerTensorRight (M.monoidal.assocCounitIso a c d).symm b).inv ▷
          (m₄ ≫ m₅) ⊗≫ 𝟙 _
    have key := shuffleSide_long (l₁ := l₁) (l₄ := l₄) (l₅ := l₅) (m₇ := m₇)
      (leftCounitInv M c d a b) f
      (M.monoidal.whiskerTensorLeft c (M.monoidal.assocUnitIso a b d)).hom
      (M.monoidal.pentagonator.app c a b d).hom
      (M.monoidal.tensorLeftIso3 c (M.symmetric.hexagonators.hexS a b d)).hom
      (whiskerRightIso (M.monoidal.tensorHomIso (M.monoidal.tensorIdIso c a).symm
          (Iso.refl (β b d))) (A c a (o d b)) ≪≫ M.monoidal.assocNat (𝟙 c) (𝟙 a) (β b d)).inv
      (M.monoidal.assocNat (β a c) (𝟙 b) (𝟙 d) ≪≫ whiskerLeftIso (A (o a c) b d)
          (M.monoidal.tensorHomIso (Iso.refl (β a c)) (M.monoidal.tensorIdIso b d))).hom
      (M.monoidal.tensorInterchange (β a c) (β b d)).hom
      (M.monoidal.pentagonator.leftMate a c b d)
      (M.monoidal.assocInvNat (𝟙 a) (𝟙 c) (β b d) ≪≫ whiskerLeftIso (Ai a c (o b d))
          (M.monoidal.tensorHomIso (M.monoidal.tensorIdIso a c) (Iso.refl (β b d)))).inv
      (M.monoidal.assocNat (𝟙 a) (β b c) (𝟙 d)).hom
      (M.monoidal.assocCounitIso a (o b c) d).hom
      (M.monoidal.assocUnitIso a (o c b) d).hom (M.monoidal.assocCounitIso a (o c b) d).hom
      (M.monoidal.assocAdjunction a (o c b) d).left_triangle
      (m₁₂ := m₁ ≫ m₂)
      ((M.monoidal.tensorLeftIso3 a (M.symmetric.hexagonators.hexR b c d).symm).hom ≫
        (α_ _ _ _).inv)
      (splitCell M c a d b).hom
      (M.monoidal.whiskerTensorLeft c (M.monoidal.assocUnitIso a d b)).inv
      (M.monoidal.assocNat (𝟙 c) (β a d) (𝟙 b)).inv
      (M.monoidal.assocCounitIso (o a c) d b).inv nat
      (M.monoidal.assocUnitIso (o c a) d b).inv
      ((M.monoidal.pentagonator.conjApp a c d b).inv ≫ (α_ _ _ _).hom)
      (M.monoidal.whiskerTensorLeft a (M.monoidal.assocUnitIso c d b)).inv h
    refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) key).trans ?_)
    · simp only [Φ, Hexagonators.shuffleTwoTwoB, rightMate_eq, symMonData_pentagonatorSplit,
        hinv, f, h, nat, o, T, A, Ai, β, l₁, l₂, l₃, l₄, l₅, q, m₁, m₂, m₃, m₄, m₅, m₆, m₇,
        Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory
    · let := symMonData M
      have e₁ : (SymmetricMonoidalBicategoryData.associatorInvNatThird a c (β b d)).inv =
          (M.monoidal.assocInvNat (𝟙 a) (𝟙 c) (β b d) ≪≫ whiskerLeftIso (Ai a c (o b d))
            (M.monoidal.tensorHomIso (M.monoidal.tensorIdIso a c) (Iso.refl (β b d)))).inv := by
        unfold SymmetricMonoidalBicategoryData.associatorInvNatThird
        rw [associatorInvNat_eq M]
        rfl
      have e₂ := (show (SymmetricMonoidalBicategoryData.associatorInvNatSecond a (β b c) d).inv = _
        from mate_inv (SymmetricMonoidalBicategoryData.associatorNat (𝟙 a) (β b c) (𝟙 d)))
      simp only [symMonData_tensorHom, symMonData_tensorObj, symMonData_associator_hom,
        symMonData_associator_inv, symMonData_associator_unit, symMonData_associator_counit,
        symMonData_associatorNat] at e₂
      have e₃ : (SymmetricMonoidalBicategoryData.associatorNatThird c a (β b d)).inv =
          (whiskerRightIso (M.monoidal.tensorHomIso (M.monoidal.tensorIdIso c a).symm
            (Iso.refl (β b d))) (A c a (o d b)) ≪≫
              M.monoidal.assocNat (𝟙 c) (𝟙 a) (β b d)).inv := rfl
      have e₄ : ∀ x y, SymmetricMonoidalBicategoryData.associatorNatFirst (β a c) x y =
          M.monoidal.assocNat (β a c) (𝟙 x) (𝟙 y) ≪≫ whiskerLeftIso (A (o a c) x y)
            (M.monoidal.tensorHomIso (Iso.refl (β a c)) (M.monoidal.tensorIdIso x y)) :=
        fun _ _ => rfl
      have e₅ : SymmetricMonoidalBicategoryData.interchange (β a c) (β b d) =
          M.monoidal.tensorInterchange (β a c) (β b d) := rfl
      have e₆ : (SymmetricMonoidalBicategoryData.associatorNatSecond c (β a d) b).inv =
          (M.monoidal.assocNat (𝟙 c) (β a d) (𝟙 b)).inv := rfl
      have e₇ := (tensorLeftIso3_eq M (M.symmetric.hexagonators.hexR b c d).symm a).symm
      have e₈ := (tensorRightIso3_eq M (M.symmetric.hexagonators.hexR a c d).symm b).symm
      have e₉ := congrArg Iso.inv (whiskerTensorLeft_eq M c
        (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((a, d), b))))
      have e₁₀ := congrArg Iso.inv (whiskerTensorRight_eq M
        (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((a, c), d))) b)
      simp only [o, T, A, Ai, β] at e₁ e₂ e₃ e₄ e₅ e₆
      simp only [f, h, nat, o, A, Ai, β, l₁, l₂, l₃, l₄, l₅, m₁, m₂, m₄, m₅, m₇]
      rw [pentagonatorMixed_inv M, e₁, e₂, e₃, e₄, e₄, e₅, e₆]
      erw [shift_tensorRight M a b c d, split_tensorLeft M a b c d, e₇, e₈]
      simp only [symMonData_associator_unit, symMonData_pentagonator]
      simp only [Iso.symm_inv] at e₁₀
      erw [← e₉]
      erw [← e₁₀]
      erw [show (WeakInverse.tensorLeft c (WeakInverse.ofEquivalence
        (appEquiv
            M.monoidal.associator ((d, a), b)))).counit.inv = leftCounitInv M c d a b from rfl]
      simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory

end Canon.Bridge
