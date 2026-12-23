/-
The algebra of the closings of fillings with rows.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Rows
import Canon.DGGPR.StateSpace.Proofs.Model.Coupons
import Canon.Lemmas.ModifiedTrace.HopfLink
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# The trace of a coupon against a closing

The feet round the holes are the loops of a filling, bracketed from the other end.  A coupon on a
row against a form on the row and the legs of the loops has as trace that of what the coupon reads
as, followed by the form.  When the linking loops have an epimorphic leg every form comes from a
coupon on the linking feet.

## Main definitions

* `FieldTheoryResults.DGGPR.powIso`: the powers of the coend with the two bracketings.
* `FieldTheoryResults.DGGPR.closingCap`: the form of a coupon on the linking feet.

## Main results

* `FieldTheoryResults.DGGPR.trace_closingForm_comp`: the trace of a coupon against a form.
* `FieldTheoryResults.DGGPR.exists_iso_bendPair`: bending a row in two parts.
* `FieldTheoryResults.DGGPR.exists_linkCoupon`: every form comes from a coupon on the linking feet.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Spanning DGGPR.StateSpace TensorCat
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot footColour holeRow linkRow holeLegs linkLegs nestedPower
  nestedPairing)

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Powers

variable (F : C)

/-- A factor joins a power on the right. -/
def powSnoc : (n : ℕ) → (BraidRep.tensorPow F n ⊗ F ≅ BraidRep.tensorPow F (n + 1))
  | 0 => λ_ F ≪≫ (ρ_ F).symm
  | n + 1 => α_ F (BraidRep.tensorPow F n) F ≪≫ whiskerLeftIso F (powSnoc n)

/-- The power bracketed to the left is the power bracketed to the right. -/
def powIso : (n : ℕ) → (GluingPattern.tensorPow F n ≅ BraidRep.tensorPow F n)
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (powIso n) F ≪≫ powSnoc F n

end Powers

section Legs

variable [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- A pair of ends joins a row of loops on the right. -/
theorem exists_rowMap_loopRow_snoc : ∀ (n : ℕ) (X : Fin (n + 1) → C),
    ∃ s : ((loopRow n fun j => X j.castSucc).tensor
        (.tensor (.of (X (Fin.last n), false)) (.of (X (Fin.last n), true)))) ⟶ loopRow (n + 1) X,
      (loopLegs i n (fun j => X j.castSucc) ⊗ₘ toRightCoendLeg i (X (Fin.last n))) ≫
          (powSnoc F n).hom =
        RibbonDiagramB.rowMap s ≫ loopLegs i (n + 1) X
  | 0, X => by
    refine ⟨((λ_ ((FreeMonoidalCategory.of (X 0, false)).tensor (.of (X 0, true)))).hom ≫
      (ρ_ _).inv :), ?_⟩
    change (𝟙 (𝟙_ C) ⊗ₘ toRightCoendLeg i (X 0)) ≫ (λ_ F).hom ≫ (ρ_ F).inv =
      ((λ_ (((X 0)ᘁ : C) ⊗ X 0)).hom ≫ (ρ_ (((X 0)ᘁ : C) ⊗ X 0)).inv) ≫
        (toRightCoendLeg i (X 0) ⊗ₘ 𝟙 (𝟙_ C))
    simp [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  | n + 1, X => by
    obtain ⟨s, hs⟩ := exists_rowMap_loopRow_snoc n fun j => X j.succ
    refine ⟨((α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ s) :), ?_⟩
    have key : ∀ {P L R M N L' N' : C} (f : P ⟶ F) (l : L ⟶ M) (r : R ⟶ N) (z : M ⊗ N ⟶ N')
        (m : L ⊗ R ⟶ L') (l' : L' ⟶ N'), (l ⊗ₘ r) ≫ z = m ≫ l' →
          ((f ⊗ₘ l) ⊗ₘ r) ≫ (α_ F M N).hom ≫ F ◁ z =
            ((α_ P L R).hom ≫ (𝟙 P ⊗ₘ m)) ≫ (f ⊗ₘ l') := fun f l r z m l' e => by
      rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, e,
        Category.comp_id, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    have e : ∀ {a b c d : FreeMonoidalCategory (C × Bool)} (r : b ⊗ c ⟶ d),
        RibbonDiagramB.rowMap ((α_ a b c).hom ≫ (𝟙 a ⊗ₘ r)) =
          (α_ (RibbonDiagramB.obj a) (RibbonDiagramB.obj b) (RibbonDiagramB.obj c)).hom ≫
            (𝟙 _ ⊗ₘ RibbonDiagramB.rowMap r) := fun r => by
      rw [RibbonDiagramB.rowMap_comp, RibbonDiagramB.rowMap_tensor, RibbonDiagramB.rowMap_id]
      rfl
    exact (key (toRightCoendLeg i (X 0)) _ _ _ _ _ hs).trans
      (congrArg (· ≫ (toRightCoendLeg i (X 0) ⊗ₘ loopLegs i (n + 1) fun j => X j.succ))
        (e (a := (FreeMonoidalCategory.of (X 0, false)).tensor (.of (X 0, true))) s).symm)

/-- **The feet round the holes are the loops.**  A rebracketing carries the legs on the feet
round the holes to the legs on the loops. -/
theorem exists_rowMap_holeRow (X Y : ℕ → C) : ∀ n : ℕ,
    ∃ s : labelRow (footColour X Y) (holeRow n) ⟶ loopRow n fun j => X j,
      holeLegs X Y (toRightCoendLeg i) n ≫ (powIso F n).hom =
        RibbonDiagramB.rowMap s ≫ loopLegs i n (fun j => X j)
  | 0 => ⟨𝟙 _, congrArg (· ≫ 𝟙 (𝟙_ C)) (RibbonDiagramB.rowMap_id FreeMonoidalCategory.unit).symm⟩
  | n + 1 => by
    obtain ⟨s, hs⟩ := exists_rowMap_holeRow X Y n
    obtain ⟨s', hs'⟩ := exists_rowMap_loopRow_snoc i n fun j => X j
    refine ⟨((s ⊗ₘ 𝟙 _) ≫ s' :), ?_⟩
    have key : ∀ {H L P N M R S : C} (h : H ⟶ N) (p : N ⟶ M) (r : H ⟶ L) (l : L ⟶ M) (f : P ⟶ F)
        (z : M ⊗ F ⟶ S) (r' : L ⊗ P ⟶ R) (l' : R ⟶ S), h ≫ p = r ≫ l →
          (l ⊗ₘ f) ≫ z = r' ≫ l' →
            (h ⊗ₘ f) ≫ p ▷ F ≫ z = ((r ⊗ₘ 𝟙 P) ≫ r') ≫ l' :=
      fun h p r l f z r' l' e e' => by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, e, Category.assoc, ← e',
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
    have e : ∀ {a b c d : FreeMonoidalCategory (C × Bool)} (r : a ⟶ b) (r' : b ⊗ c ⟶ d),
        RibbonDiagramB.rowMap ((r ⊗ₘ 𝟙 c) ≫ r') =
          (RibbonDiagramB.rowMap r ⊗ₘ 𝟙 (RibbonDiagramB.obj c)) ≫ RibbonDiagramB.rowMap r' :=
      fun r r' => by
        rw [RibbonDiagramB.rowMap_comp, RibbonDiagramB.rowMap_tensor, RibbonDiagramB.rowMap_id]
        rfl
    exact (key _ _ _ _ _ _ _ _ hs hs').trans
      (congrArg (· ≫ loopLegs i (n + 1) fun j => X j) (e s s').symm)

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] in
/-- The linking feet have the colours of the linking loops only. -/
theorem labelRow_linkRow (X X' Y : ℕ → C) : ∀ n : ℕ,
    labelRow (footColour X Y) (linkRow n) = labelRow (footColour X' Y) (linkRow n)
  | 0 => rfl
  | n + 1 => congrArg _ (labelRow_linkRow X X' Y n)

/-- The legs on the linking feet depend on the colours of the linking loops only. -/
theorem eqToHom_comp_linkLegs (X X' Y : ℕ → C) : ∀ n : ℕ,
    eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow X X' Y n)) ≫
        linkLegs X' Y (toRightCoendLeg i) n =
      linkLegs X Y (toRightCoendLeg i) n
  | 0 => Category.id_comp _
  | n + 1 => by
    have key : ∀ {P A A' N M : C} (e : A = A') (e' : P ⊗ A = P ⊗ A') (f : P ⟶ N) (l : A' ⟶ M)
        (l' : A ⟶ M), eqToHom e ≫ l = l' → eqToHom e' ≫ (f ⊗ₘ l) = f ⊗ₘ l' := by
      rintro P A _ N M rfl e' f l l' rfl
      simp
    exact key (congrArg RibbonDiagramB.obj (labelRow_linkRow X X' Y n)) _
      (toRightCoendLeg i (Y n)) _ _ (eqToHom_comp_linkLegs X X' Y n)

variable {i} [BraidedCategory C]

/-- The legs on the linking feet are epimorphisms when the legs of their colours are. -/
theorem epi_linkLegs {X Y : ℕ → C} (hY : ∀ j, Epi (toRightCoendLeg i (Y j))) : ∀ n : ℕ,
    Epi (linkLegs X Y (toRightCoendLeg i) n)
  | 0 => (inferInstance : Epi (𝟙 (𝟙_ C)))
  | n + 1 => by
    have := hY n
    have := epi_linkLegs (X := X) hY n
    exact DGGPR.epi_tensorHom_of_rigid (toRightCoendLeg i (Y n))
      (linkLegs X Y (toRightCoendLeg i) n)

variable (i) in
/-- The form of a coupon on linking feet of colours `Y` against a row and the feet round the
holes, of colours `X`. -/
def closingCap (w : F ⊗ F ⟶ 𝟙_ C) (X Y : ℕ → C) (n : ℕ) {Q : C}
    (h : Q ⟶ labelObj (footColour Y Y) (linkRow n)) :
    Q ⊗ labelObj (footColour X Y) (holeRow n) ⟶ 𝟙_ C :=
  ((h ≫ linkLegs Y Y (toRightCoendLeg i) n) ⊗ₘ holeLegs X Y (toRightCoendLeg i) n) ≫
    nestedPairing w n

omit [BraidedCategory C] in
/-- The form of a coupon on linking feet is its form against the legs of the feet. -/
theorem closingCap_eq {w : F ⊗ F ⟶ 𝟙_ C} (X Y : ℕ → C) (n : ℕ) {Q : C}
    (h : Q ⟶ labelObj (footColour Y Y) (linkRow n)) :
    closingCap i w X Y n h = Q ◁ holeLegs X Y (toRightCoendLeg i) n ≫
      (h ≫ linkLegs Y Y (toRightCoendLeg i) n) ▷ GluingPattern.tensorPow F n ≫
        nestedPairing w n := by
  rw [closingCap, MonoidalCategory.tensorHom_def', Category.assoc]

end Legs

section Trace

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Closing the row on the left, the form through the twisted evaluation followed by the
coevaluation gives back its morphism. -/
theorem leftPartialTrace_evaluation_coevaluation (hθ : IsRibbon θ) {Q : C}
    (f : (Qᘁ : C) ⟶ Qᘁ) :
    ModifiedTrace.leftPartialTrace θ Q
      (Q ◁ f ≫ ModifiedTrace.twistedEvaluation θ Q ≫ η_ Q (Qᘁ : C)) = f := by
  let _ := TensorCat.twistedPairing θ Q
  have hε : ModifiedTrace.twistedEvaluation θ Q = ε_ (Qᘁ : C) Q := rfl
  rw [ModifiedTrace.leftPartialTrace, ModifiedTrace.twistedCoevaluation_eq_coevaluation hθ, hε]
  have key : ∀ (P : C) [ExactPairing P Q] [ExactPairing Q P] (f : P ⟶ P),
      (λ_ P).inv ≫ η_ P Q ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (Q ◁ f ≫ ε_ P Q ≫ η_ Q P) ≫
        (α_ P Q P).inv ≫ ε_ Q P ▷ P ≫ (λ_ P).hom = f := by
    intro P _ _ f
    calc _ = 𝟙 P ⊗≫ (η_ P Q ▷ P ≫ (P ⊗ Q) ◁ f) ⊗≫ P ◁ ε_ P Q ⊗≫
          (P ◁ η_ Q P ⊗≫ ε_ Q P ▷ P) ⊗≫ 𝟙 P := by
          simp only [monoidalComp]
          monoidal
      _ = f ⊗≫ (η_ P Q ▷ P ⊗≫ P ◁ ε_ P Q) ⊗≫ (P ◁ η_ Q P ⊗≫ ε_ Q P ▷ P) ⊗≫ 𝟙 P := by
          rw [← whisker_exchange]
          simp only [monoidalComp]
          monoidal
      _ = f := by
          rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
          simp only [monoidalComp]
          monoidal
  exact key _ f

/-- **The trace of a coupon against a form.**  It is that of the bent coupon followed by the
form. -/
theorem trace_closingForm_comp (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {Q T : C}
    (hQT : isProjective C (Q ⊗ T)) (hP : isProjective C (Qᘁ : C)) (φ : 𝟙_ C ⟶ Q ⊗ T)
    (b : T ⟶ Qᘁ) :
    t ⟨Q ⊗ T, hQT⟩ ((Q ◁ b ≫ ModifiedTrace.twistedEvaluation θ Q) ≫ φ) =
      t ⟨(Qᘁ : C), hP⟩ (bend (k := k) Q T φ ≫ b) := by
  set f := bend (k := k) Q T φ
  have hη : bend (k := k) Q (Qᘁ : C) (η_ Q (Qᘁ : C)) = 𝟙 _ := by
    rw [bend_apply]
    simp [tensorLeftHomEquiv]
  have hφ : φ = η_ Q (Qᘁ : C) ≫ Q ◁ f := (bend (k := k) Q T).injective (by
    rw [bend_comp, hη, Category.id_comp])
  have hQP : isProjective C (Q ⊗ (Qᘁ : C)) := (ht.2.1.2 (Qᘁ : C) Q hP).2
  have e := ht.2.2.1 ⟨_, hQT⟩ ⟨_, hQP⟩
    ((Q ◁ b ≫ ModifiedTrace.twistedEvaluation θ Q) ≫ η_ Q (Qᘁ : C)) (Q ◁ f)
  rw [hφ, ← Category.assoc]
  refine e.trans ?_
  have hc : Q ◁ f ≫ (Q ◁ b ≫ ModifiedTrace.twistedEvaluation θ Q) ≫ η_ Q (Qᘁ : C) =
      Q ◁ (f ≫ b) ≫ ModifiedTrace.twistedEvaluation θ Q ≫ η_ Q (Qᘁ : C) := by simp
  rw [hc]
  set a := Q ◁ (f ≫ b) ≫ ModifiedTrace.twistedEvaluation θ Q ≫ η_ Q (Qᘁ : C)
  have hPQ : isProjective C ((Qᘁ : C) ⊗ Q) := (ht.2.1.2 (Qᘁ : C) Q hP).1
  have h1 := ht.2.2.1 ⟨_, hPQ⟩ ⟨_, hQP⟩ ((β_ (Qᘁ : C) Q).hom ≫ a) (β_ (Qᘁ : C) Q).inv
  have h2 := ht.2.2.2 ⟨_, hP⟩ Q hPQ ((β_ (Qᘁ : C) Q).hom ≫ a ≫ (β_ (Qᘁ : C) Q).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h1
  rw [← h1, h2, ModifiedTrace.rightPartialTrace_braiding_conj]
  exact congrArg _ (leftPartialTrace_evaluation_coevaluation ht.1 _)

omit [BraidedCategory C] in
/-- The dual of a row in two parts is the product of their duals, in the opposite order. -/
theorem exists_iso_bendPair {Q B A : C} (a : Q ≅ B ⊗ A) :
    ∃ u : ((Aᘁ : C) ⊗ (Bᘁ : C)) ≅ (Qᘁ : C), ∀ (X : C) (f : 𝟙_ C ⟶ Q ⊗ X),
      bendPair (k := k) B A X (f ≫ a.hom ▷ X) = u.hom ≫ bend (k := k) Q X f := by
  have hη : bend (k := k) Q (Qᘁ : C) (η_ Q (Qᘁ : C)) = 𝟙 _ := by
    rw [bend_apply]
    simp [tensorLeftHomEquiv]
  have nat : ∀ (X : C) (f : 𝟙_ C ⟶ Q ⊗ X),
      bendPair (k := k) B A X (f ≫ a.hom ▷ X) =
        bendPair (k := k) B A (Qᘁ : C) (η_ Q (Qᘁ : C) ≫ a.hom ▷ (Qᘁ : C)) ≫
          bend (k := k) Q X f := fun X f => by
    have hf : f = η_ Q (Qᘁ : C) ≫ Q ◁ bend (k := k) Q X f :=
      (bend (k := k) Q X).injective (by rw [bend_comp, hη, Category.id_comp])
    rw [← bendPair_comp, Category.assoc, ← whisker_exchange, ← Category.assoc, ← hf]
  set x : 𝟙_ C ⟶ (B ⊗ A) ⊗ ((Aᘁ : C) ⊗ (Bᘁ : C)) := (bendPair (k := k) B A _).symm (𝟙 _) with hx
  have h1 : bendPair (k := k) B A (Qᘁ : C) (η_ Q (Qᘁ : C) ≫ a.hom ▷ (Qᘁ : C)) ≫
      bend (k := k) Q _ (x ≫ a.inv ▷ _) = 𝟙 _ := by
    rw [← nat, Category.assoc, inv_hom_whiskerRight, Category.comp_id, hx,
      LinearEquiv.apply_symm_apply]
  refine ⟨⟨bendPair (k := k) B A (Qᘁ : C) (η_ Q (Qᘁ : C) ≫ a.hom ▷ (Qᘁ : C)),
    bend (k := k) Q _ (x ≫ a.inv ▷ _), h1, ?_⟩, nat⟩
  have h2 : x ≫ (B ⊗ A) ◁ bendPair (k := k) B A (Qᘁ : C) (η_ Q (Qᘁ : C) ≫ a.hom ▷ (Qᘁ : C)) =
      η_ Q (Qᘁ : C) ≫ a.hom ▷ (Qᘁ : C) :=
    (bendPair (k := k) B A _).injective (by
      rw [bendPair_comp, hx, LinearEquiv.apply_symm_apply, Category.id_comp])
  rw [← bend_comp, Category.assoc, ← whisker_exchange, reassoc_of% h2, hom_inv_whiskerRight,
    Category.comp_id, hη]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **Every form comes from a coupon on the linking feet.**  The coupon does not depend on the
colours round the holes. -/
theorem exists_linkCoupon {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
    (hnd : IsNondegeneratePairing w) {Y : ℕ → C} (hY : ∀ j, Epi (toRightCoendLeg i (Y j)))
    {Q : C} (hQ : Projective Q) (n : ℕ) (ψ : Q ⊗ GluingPattern.tensorPow F n ⟶ 𝟙_ C) :
    ∃ h : Q ⟶ labelObj (footColour Y Y) (linkRow n),
      (h ≫ linkLegs Y Y (toRightCoendLeg i) n) ▷ GluingPattern.tensorPow F n ≫
        nestedPairing w n = ψ := by
  obtain ⟨x, hx⟩ := DefectTQFT.HandlebodyModel.exists_nestedPairing_eq hnd n Q ψ
  have := epi_linkLegs (X := Y) hY n
  exact ⟨Projective.factorThru x (linkLegs Y Y (toRightCoendLeg i) n),
    by rw [Projective.factorThru_comp]; exact hx⟩

end Trace

end FieldTheoryResults.DGGPR

end
