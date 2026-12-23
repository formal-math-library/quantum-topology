import Canon.DGGPR.StateSpace.Proofs.Bichrome.Copairing
import Canon.DGGPR.StateSpace.Proofs.Bichrome.LinkedWord
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Trace

/-!
# The blue coupon of a word

When all cycles of a word are turned blue, its value against the legs of the linking feet is what
the coproduct of the integral makes of the blue coupon.  As this copairing is non-degenerate, every
form on the power of the coend is the value of some word.

## Main results

* `FieldTheoryResults.DGGPR.eval_turnWord_comp`: the turn of a pair is the coproduct of the coend.
* `FieldTheoryResults.DGGPR.exists_coupon_of_copairing`: the coupon, for any row of blue edges.
* `FieldTheoryResults.DGGPR.exists_blueCoupon`: the coupon of a form.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonDiagramB DGGPR
open DefectTQFT.HandlebodyModel (footColour linkRow linkLegs nestedPower nestedPairing)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A cycle turned blue adds a factor to what the blue coupon makes of the row. -/
theorem level_comp {F P B L R Q N : C} {leg : Q ⟶ F} {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F}
    {f : 𝟙_ C ⊗ L ⟶ Q ⊗ L} (hf : f ≫ leg ▷ L = Λ ▷ L) {turn : B ⊗ Q ⟶ Q ⊗ (B ⊗ F)}
    (ht : turn ≫ leg ▷ (B ⊗ F) = B ◁ (leg ≫ Δ) ≫ (α_ B F F).inv ≫ (β_ (B ⊗ F) F).hom)
    {z : B ⊗ F ⟶ N} {y : B ⟶ F ⊗ N}
    (hy : (ρ_ B).inv ≫ B ◁ (Λ ≫ Δ) ≫ (α_ B F F).inv ≫ z ▷ F = y ≫ (β_ N F).inv)
    (cap : (𝟙_ C ⊗ L) ⊗ R ⟶ 𝟙_ C) :
    ((P ⊗ B) ◁ (f ▷ R) ≫ ((P ⊗ B) ◁ (α_ Q L R).hom ≫ (α_ (P ⊗ B) Q (L ⊗ R)).inv ≫
        ((α_ P B Q).hom ⊗ₘ (λ_ L).inv ▷ R)) ≫ (P ◁ turn) ▷ ((𝟙_ C ⊗ L) ⊗ R) ≫
        (α_ P Q (B ⊗ F)).inv ▷ ((𝟙_ C ⊗ L) ⊗ R)) ≫ (((P ⊗ Q) ◁ z ⊗ₘ cap) ≫ (ρ_ _).hom) ≫
        (α_ P Q N).hom ≫ P ◁ (leg ▷ N) =
      (P ◁ y ⊗ₘ cap) ≫ (ρ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ (P ⊗ B) ◁ (f ▷ R) ⊗≫ P ◁ ((turn ≫ Q ◁ z) ▷ (L ⊗ R)) ⊗≫
          ((P ⊗ (Q ⊗ N)) ◁ (((λ_ L).inv ▷ R) ≫ cap) ≫ (P ◁ (leg ▷ N)) ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
        rw [MonoidalCategory.tensorHom_def ((P ⊗ Q) ◁ z)]
        monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ B) ◁ (f ▷ R) ⊗≫ P ◁ ((turn ≫ Q ◁ z ≫ leg ▷ N) ▷ (L ⊗ R)) ⊗≫
          (P ⊗ (F ⊗ N)) ◁ (((λ_ L).inv ▷ R) ≫ cap) ≫ (ρ_ _).hom := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ B) ◁ ((f ≫ leg ▷ L) ▷ R) ⊗≫
          P ◁ ((B ◁ Δ ≫ (α_ B F F).inv ≫ z ▷ F ≫ (β_ N F).hom) ▷ (L ⊗ R)) ⊗≫
          (P ⊗ (F ⊗ N)) ◁ (((λ_ L).inv ▷ R) ≫ cap) ≫ (ρ_ _).hom := by
        rw [whisker_exchange, reassoc_of% ht, ← BraidedCategory.braiding_naturality_left]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (((ρ_ B).inv ≫ B ◁ (Λ ≫ Δ) ≫ (α_ B F F).inv ≫ z ▷ F ≫ (β_ N F).hom) ▷
          (L ⊗ R)) ⊗≫ (P ⊗ (F ⊗ N)) ◁ (((λ_ L).inv ▷ R) ≫ cap) ≫ (ρ_ _).hom := by
        rw [hf]
        monoidal
    _ = _ := by
        rw [reassoc_of% hy, Iso.inv_hom_id, MonoidalCategory.tensorHom_def]
        monoidal

variable [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F}

/-- The value of the turn of a pair. -/
theorem eval_turnWord (B : FreeMonoidalCategory (C × Bool)) (X : C) :
    RibbonDiagramB.eval θ (turnWord i B X) =
      obj B ◁ ((Xᘁ : C) ◁ ((λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom) ≫
          (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv ≫ toRightCoendLeg i X ▷ ((Xᘁ : C) ⊗ X)) ≫
        (α_ (obj B) F ((Xᘁ : C) ⊗ X)).inv ≫ (β_ (obj B ⊗ F) ((Xᘁ : C) ⊗ X)).hom := by
  have h : RibbonDiagramB.eval θ (turnWord i B X) =
      (𝟙 (obj B) ⊗ₘ (((𝟙 (Xᘁ : C) ⊗ₘ ((λ_ X).inv ≫ (η_ X (Xᘁ : C) ⊗ₘ 𝟙 X))) ≫
        ((Xᘁ : C) ◁ (α_ X (Xᘁ : C) X).hom ≫ (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv)) ≫
          (toRightCoendLeg i X ⊗ₘ 𝟙 ((Xᘁ : C) ⊗ X)))) ≫
        (α_ (obj B) F ((Xᘁ : C) ⊗ X)).inv ≫ (β_ (obj B ⊗ F) ((Xᘁ : C) ⊗ X)).hom := rfl
  rw [h]
  simp only [id_tensorHom, tensorHom_id, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rfl

/-- **The turn of a pair** before the leg of the coend is its coproduct, with a crossing. -/
theorem eval_turnWord_comp (hΔ : ∀ X : C, toRightCoendLeg i X ≫ Δ =
      (Xᘁ : C) ◁ ((λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom) ≫
        (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv ≫ (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i X))
    (B : FreeMonoidalCategory (C × Bool)) (X : C) :
    RibbonDiagramB.eval θ (turnWord i B X) ≫ toRightCoendLeg i X ▷ (obj B ⊗ F) =
      obj B ◁ (toRightCoendLeg i X ≫ Δ) ≫ (α_ (obj B) F F).inv ≫ (β_ (obj B ⊗ F) F).hom := by
  have key : ∀ B' : C,
      (B' ◁ ((Xᘁ : C) ◁ ((λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom) ≫
          (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv ≫ toRightCoendLeg i X ▷ ((Xᘁ : C) ⊗ X)) ≫
        (α_ B' F ((Xᘁ : C) ⊗ X)).inv ≫ (β_ (B' ⊗ F) ((Xᘁ : C) ⊗ X)).hom) ≫
          toRightCoendLeg i X ▷ (B' ⊗ F) =
        B' ◁ (toRightCoendLeg i X ≫ Δ) ≫ (α_ B' F F).inv ≫ (β_ (B' ⊗ F) F).hom := fun B' => by
    simp only [Category.assoc]
    rw [hΔ, MonoidalCategory.tensorHom_def, ← BraidedCategory.braiding_naturality_right]
    monoidal
  exact (congrArg (· ≫ toRightCoendLeg i X ▷ (obj B ⊗ F)) (eval_turnWord B X)).trans (key (obj B))

/-- **The blue coupon of a row.**  With all cycles turned blue, the words have any value against
the legs of the linking feet. -/
theorem exists_coupon_of_copairing (hΔ : ∀ X : C, toRightCoendLeg i X ≫ Δ =
      (Xᘁ : C) ◁ ((λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom) ≫
        (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv ≫ (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i X))
    (hz : ∀ {S T : C} (y : S ⟶ T ⊗ F), ∃ z : S ⊗ F ⟶ T,
      (ρ_ S).inv ≫ S ◁ (Λ ≫ Δ) ≫ (α_ S F F).inv ≫ z ▷ F = y) :
    ∀ (n : ℕ) (B : FreeMonoidalCategory (C × Bool)) (y : obj B ⟶ nestedPower F n),
      ∃ x : obj (blueRow F n B) ⟶ 𝟙_ C,
        ∀ (P : FreeMonoidalCategory (C × Bool)) (A G : C) (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A)
          (cap : RibbonDiagramB C (guideRow (.of (A, true)) (.of (A, false))) .unit),
          f ≫ toRightCoendLeg i G ▷ A = Λ ▷ A →
          RibbonDiagramB.eval θ (cycleWord i cap (c := fun _ => G)
              (fun _ => .coupon (FreeMonoidalCategory.unit.tensor (.of (A, true)))
                ((cyclePair G).tensor (.of (A, true))) f) n P B x) ≫
            (FreeMonoidalCategory.project signedObj).map (linkStruct (fun _ => G) n P) ≫
              obj P ◁ linkLegs (fun _ => G) (fun _ => G) (toRightCoendLeg i) n =
            (obj P ◁ y ⊗ₘ RibbonDiagramB.eval θ cap) ≫ (ρ_ _).hom
  | 0, _, y => ⟨y, fun P A G f cap _ => by
      have key : ∀ {P B S : C} (y : B ⟶ 𝟙_ C) (cap : S ⟶ 𝟙_ C),
          (((𝟙 P ⊗ₘ y) ⊗ₘ cap) ≫ ((ρ_ (P ⊗ 𝟙_ C)).hom ≫ (ρ_ P).hom)) ≫ (ρ_ P).inv ≫
            P ◁ 𝟙 (𝟙_ C) = (P ◁ y ⊗ₘ cap) ≫ (ρ_ _).hom := fun y cap => by simp
      exact key _ _⟩
  | n + 1, B, y => by
    obtain ⟨z, hz'⟩ := hz (y ≫ (β_ (nestedPower F n) F).inv : obj B ⟶ nestedPower F n ⊗ F)
    obtain ⟨x, hx⟩ := exists_coupon_of_copairing hΔ hz n (B.tensor (.of (F, true))) z
    refine ⟨x, fun P A G f cap hf => ?_⟩
    have key : ∀ {P B L R Q N K S : C} {leg : Q ⟶ F} {f : 𝟙_ C ⊗ L ⟶ Q ⊗ L}
        (_ : f ≫ leg ▷ L = Λ ▷ L) {turn : B ⊗ Q ⟶ Q ⊗ (B ⊗ F)}
        (_ : turn ≫ leg ▷ (B ⊗ F) = B ◁ (leg ≫ Δ) ≫ (α_ B F F).inv ≫ (β_ (B ⊗ F) F).hom)
        {z : B ⊗ F ⟶ N} {y : B ⟶ F ⊗ N}
        (_ : (ρ_ B).inv ≫ B ◁ (Λ ≫ Δ) ≫ (α_ B F F).inv ≫ z ▷ F = y ≫ (β_ N F).inv)
        (cap : (𝟙_ C ⊗ L) ⊗ R ⟶ 𝟙_ C) (c : ((P ⊗ Q) ⊗ (B ⊗ F)) ⊗ ((𝟙_ C ⊗ L) ⊗ R) ⟶ S)
        (s : S ⟶ (P ⊗ Q) ⊗ K) (l : K ⟶ N)
        (_ : c ≫ s ≫ (P ⊗ Q) ◁ l = ((P ⊗ Q) ◁ z ⊗ₘ cap) ≫ (ρ_ _).hom),
        (((𝟙 (P ⊗ B) ⊗ₘ (((𝟙 _ ≫ f) ≫ 𝟙 _) ⊗ₘ 𝟙 R)) ≫ ((P ⊗ B) ◁ (α_ Q L R).hom ≫
          (α_ (P ⊗ B) Q (L ⊗ R)).inv ≫ ((α_ P B Q).hom ⊗ₘ (λ_ L).inv ▷ R)) ≫
          ((𝟙 P ⊗ₘ turn) ⊗ₘ 𝟙 ((𝟙_ C ⊗ L) ⊗ R)) ≫ (α_ P Q (B ⊗ F)).inv ▷ ((𝟙_ C ⊗ L) ⊗ R)) ≫ c) ≫
          (s ≫ (α_ P Q K).hom) ≫ P ◁ (leg ⊗ₘ l) = (P ◁ y ⊗ₘ cap) ≫ (ρ_ _).hom := by
      intro P B L R Q N K S leg f hf turn ht z y hy cap c s l e
      rw [← level_comp hf ht hy cap, ← e, tensorHom_def' leg l, MonoidalCategory.whiskerLeft_comp]
      simp only [id_tensorHom, tensorHom_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [associator_naturality_right_assoc]
    have hs : (FreeMonoidalCategory.project signedObj).map (linkStruct (fun _ => G) (n + 1) P) =
        (FreeMonoidalCategory.project signedObj).map
          (linkStruct (fun _ => G) n (P.tensor (cyclePair G))) ≫ (α_ (obj P) (obj (cyclePair G))
            (obj (labelRow (footColour (fun _ => G) fun _ => G) (linkRow n)))).hom :=
      Functor.map_comp _ _ _
    rw [hs]
    exact key hf (eval_turnWord_comp hΔ B G) hz' _ _ _ _ (hx (P.tensor (cyclePair G)) A G f cap hf)

section

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {hF : IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}

/-- **The blue coupon**: the words with all cycles turned blue have, against the linking loops, the
value of any form on the power of the coend beside the cap of the strands. -/
theorem exists_blueCoupon (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ) (n : ℕ) (x : BraidRep.tensorPow F n ⟶ 𝟙_ C) :
    ∃ x' : obj (blueRow F n .unit) ⟶ 𝟙_ C,
      ∀ (A G : C) (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A)
        (cap : RibbonDiagramB C (guideRow (.of (A, true)) (.of (A, false))) .unit),
        f ≫ toRightCoendLeg i G ▷ A = Λ ▷ A →
        (RibbonDiagramB.eval θ (linkedWord i cap (c := fun _ => G)
              (fun _ => .coupon (FreeMonoidalCategory.unit.tensor (.of (A, true)))
                ((cyclePair G).tensor (.of (A, true))) f) n x') ≫
            linkLegs (fun _ => G) (fun _ => G) (toRightCoendLeg i) n) ▷
              GluingPattern.tensorPow F n ≫ nestedPairing w n =
          ((λ_ (𝟙_ C)).hom ▷ ((𝟙_ C ⊗ A) ⊗ (Aᘁ : C)) ≫ (λ_ _).hom ≫ RibbonDiagramB.eval θ cap) ▷
            GluingPattern.tensorPow F n ≫ (λ_ _).hom ≫ (powIso F n).hom ≫ x := by
  obtain ⟨Δ, hΔ, hz⟩ := exists_integral_copairing hC h1 hθ hw hnd hI
  obtain ⟨y, hy⟩ := DefectTQFT.HandlebodyModel.exists_nestedPairing_eq hnd n (𝟙_ C)
    ((λ_ _).hom ≫ (powIso F n).hom ≫ x)
  obtain ⟨x', hx'⟩ := exists_coupon_of_copairing (θ := θ) hΔ hz n .unit y
  refine ⟨x', fun A G f cap hf => ?_⟩
  have key : ∀ {S T K N M : C} (c : (𝟙_ C ⊗ 𝟙_ C) ⊗ S ⟶ T) (s : T ⟶ 𝟙_ C ⊗ K) (l : K ⟶ N)
      (y : 𝟙_ C ⟶ N) (cap : S ⟶ 𝟙_ C) (w : N ⊗ M ⟶ 𝟙_ C),
      c ≫ s ≫ 𝟙_ C ◁ l = (𝟙_ C ◁ y ⊗ₘ cap) ≫ (ρ_ _).hom →
      ((c ≫ s ≫ (λ_ K).hom) ≫ l) ▷ M ≫ w =
        ((λ_ (𝟙_ C)).hom ▷ S ≫ (λ_ S).hom ≫ cap) ▷ M ≫ y ▷ M ≫ w := by
    intro S T K N M c s l y cap w e
    rw [← comp_whiskerRight_assoc]
    congr 2
    calc _ = (c ≫ s ≫ 𝟙_ C ◁ l) ≫ (λ_ N).hom := by simp
      _ = (𝟙_ C ◁ y ⊗ₘ cap) ≫ (ρ_ _).hom ≫ (λ_ N).hom := by rw [e, Category.assoc]
      _ = _ := by
        rw [tensorHom_def']
        monoidal
  have e : RibbonDiagramB.eval θ (linkedWord i cap (c := fun _ => G)
      (fun _ => .coupon (FreeMonoidalCategory.unit.tensor (.of (A, true)))
        ((cyclePair G).tensor (.of (A, true))) f) n x') = _ :=
    congrArg (_ ≫ ·) (Functor.map_comp (FreeMonoidalCategory.project signedObj)
      (linkStruct (fun _ => G) n .unit)
      (λ_ (labelRow (footColour (fun _ => G) fun _ => G) (linkRow n))).hom)
  rw [e]
  exact (key _ _ _ y (RibbonDiagramB.eval θ cap) (nestedPairing w n) (hx' .unit A G f cap hf)).trans
    (congrArg (_ ≫ ·) hy)

end

end FieldTheoryResults.DGGPR

end
