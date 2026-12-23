/-
The rows of feet of the two handlebodies and the value of the lanes that link them.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Pairing
import Canon.Lemmas.LatticeConjectures.Skein.Loop.LayeredLanes
import Canon.TensorCat.CoendHopfPairing

/-!
# Linking the feet of two handlebodies

The feet of the loops round the holes form pairs. The pairs of a second family of loops come to
them in the opposite order, each straddling the hole of its partner: its back foot passes behind
everything on the way and its front foot in front of everything. The value of these lanes followed
by the caps is the nested pairing by the linking pairing of the coend.

## Main definitions

* `DefectTQFT.HandlebodyModel.Foot`: the four feet at a hole.
* `DefectTQFT.HandlebodyModel.linkLanesValue`: the value of the lanes.
* `DefectTQFT.HandlebodyModel.capHoleValue`, `DefectTQFT.HandlebodyModel.capArchValue`: the two
  rows of caps.

## Main results

* `DefectTQFT.HandlebodyModel.isLaneValue_linkLanesValue`: the lanes are layered.
* `DefectTQFT.HandlebodyModel.linkLanesValue_comp_caps`: the value is the nested pairing.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TensorCat
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

/-- The four feet at a hole: the back and front foot of the linking loop and the left and right
foot of the loop round the hole. -/
inductive Foot
  | back
  | front
  | left
  | right
  deriving DecidableEq

/-- The partner of a foot. -/
def Foot.partner : Foot → Foot
  | .back => .front
  | .front => .back
  | .left => .right
  | .right => .left

/-- A foot with the number of its hole. -/
abbrev HoleFoot : Type := Foot × ℕ

/-- The partner of a foot at the same hole. -/
def footPartner (a : HoleFoot) : HoleFoot :=
  (a.1.partner, a.2)

/-- The depth of a foot: the back feet are behind, the front feet in front, the later holes
further out. -/
def footRank : HoleFoot → ℝ
  | (Foot.back, j) => -((j : ℝ) + 1)
  | (Foot.front, j) => (j : ℝ) + 2
  | (Foot.left, j) => 1 / (2 * (j : ℝ) + 3)
  | (Foot.right, j) => 1 - 1 / (2 * (j : ℝ) + 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The signed colour of a foot, for colours `X` round the holes and `Y` of the linking loops. -/
def footColour (X Y : ℕ → C) : HoleFoot → C × Bool
  | (Foot.back, j) => (Y j, false)
  | (Foot.front, j) => (Y j, true)
  | (Foot.left, j) => (X j, false)
  | (Foot.right, j) => (X j, true)

omit [Category.{v} C] [MonoidalCategory C] in
theorem footColour_footPartner (X Y : ℕ → C) (a : HoleFoot) :
    footColour X Y (footPartner a) = ((footColour X Y a).1, !(footColour X Y a).2) := by
  obtain ⟨_ | _ | _ | _, j⟩ := a <;> rfl

/-- The pair of linking feet at a hole. -/
abbrev linkPair (j : ℕ) : FreeMonoidalCategory HoleFoot :=
  (FreeMonoidalCategory.of (Foot.back, j)).tensor (.of (Foot.front, j))

/-- The pair of feet round a hole. -/
abbrev holePair (j : ℕ) : FreeMonoidalCategory HoleFoot :=
  (FreeMonoidalCategory.of (Foot.left, j)).tensor (.of (Foot.right, j))

/-- The linking feet, in the opposite order. -/
def linkRow : ℕ → FreeMonoidalCategory HoleFoot
  | 0 => .unit
  | n + 1 => (linkPair n).tensor (linkRow n)

/-- The feet round the holes. -/
def holeRow : ℕ → FreeMonoidalCategory HoleFoot
  | 0 => .unit
  | n + 1 => (holeRow n).tensor (holePair n)

/-- All feet, those of a hole together. -/
def slotRow : ℕ → FreeMonoidalCategory HoleFoot
  | 0 => .unit
  | n + 1 => (slotRow n).tensor
      (((FreeMonoidalCategory.of (Foot.left, n)).tensor (linkPair n)).tensor
          (.of (Foot.right, n)))

theorem labels_linkRow_succ (n : ℕ) :
    labels (linkRow (n + 1)) = [(Foot.back, n), (Foot.front, n)] ++ labels (linkRow n) := rfl

theorem labels_holeRow_succ (n : ℕ) :
    labels (holeRow (n + 1)) = labels (holeRow n) ++ [(Foot.left, n), (Foot.right, n)] :=
  rfl

theorem labels_slotRow_succ (n : ℕ) :
    labels (slotRow (n + 1)) =
      labels (slotRow n) ++ [(Foot.left, n), (Foot.back, n), (Foot.front, n), (Foot.right, n)] :=
  rfl

theorem lt_of_mem_labels_slotRow : ∀ {n : ℕ} {a : HoleFoot}, a ∈ labels (slotRow n) → a.2 < n
  | 0, _, h => absurd h List.not_mem_nil
  | n + 1, a, h => by
    rw [labels_slotRow_succ, List.mem_append] at h
    rcases h with h | h
    · exact (lt_of_mem_labels_slotRow h).trans (Nat.lt_succ_self n)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact Nat.lt_succ_self n

theorem footRank_left_mem (j : ℕ) : footRank (Foot.left, j) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : (2 : ℝ) < 2 * (j : ℝ) + 3 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  exact ⟨by simp only [footRank]; positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

theorem footRank_right_mem (j : ℕ) : footRank (Foot.right, j) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := footRank_left_mem j
  simp only [footRank, Set.mem_Ioo] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- A foot of an earlier hole lies between the linking feet of a later one. -/
theorem footRank_lt {n : ℕ} {a : HoleFoot} (h : a.2 < n) :
    footRank (Foot.back, n) < footRank a ∧ footRank a < footRank (Foot.front, n) := by
  obtain ⟨f, j⟩ := a
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hl := footRank_left_mem j
  have hr := footRank_right_mem j
  cases f <;> simp only [footRank, Set.mem_Ioo] at * <;> constructor <;>
    linarith [hl.1, hl.2, hr.1, hr.2]

theorem injective_footRank : Function.Injective footRank := by
  have hinv : ∀ i j : ℕ, 1 / (2 * (i : ℝ) + 3) = 1 / (2 * (j : ℝ) + 3) → i = j := fun i j h => by
    rw [one_div, one_div, inv_inj] at h
    exact_mod_cast (by linarith : (i : ℝ) = j)
  have hlt : ∀ i : ℕ, 1 / (2 * (i : ℝ) + 3) ≤ 1 / 3 := fun i =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  have hpos : ∀ i : ℕ, (0 : ℝ) < 1 / (2 * (i : ℝ) + 3) := fun i => by positivity
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have := hlt i; have := hlt j; have := hpos i; have := hpos j
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  cases a <;> cases b <;> simp only [footRank] at h <;> first
    | exact congrArg (Prod.mk _) (hinv i j (by linarith))
    | exact congrArg (Prod.mk _) (by exact_mod_cast (by linarith : (i : ℝ) = j))
    | exfalso; linarith

variable [BraidedCategory C] [RightRigidCategory C] (X Y : ℕ → C)

/-- The passage of the linking pair at a hole between the feet round the hole. -/
def slotPassage (j : ℕ) :
    labelObj (footColour X Y) ((linkPair j).tensor (holePair j)) ⟶
      labelObj (footColour X Y)
        (((FreeMonoidalCategory.of (Foot.left, j)).tensor (linkPair j)).tensor
          (.of (Foot.right, j))) :=
  (α_ (((Y j)ᘁ : C) ⊗ Y j) ((X j)ᘁ : C) (X j)).inv ≫
    (half (((Y j)ᘁ : C), Y j) ((X j)ᘁ : C)).hom ▷ X j

/-- The value of the lanes from the two rows side by side to the row of all feet. -/
def linkLanesValue : (n : ℕ) →
    (labelObj (footColour X Y) ((linkRow n).tensor (holeRow n)) ⟶
      labelObj (footColour X Y) (slotRow n))
  | 0 => (λ_ (𝟙_ C)).hom
  | n + 1 =>
    let pt := footColour X Y
    (α_ (labelObj pt (linkPair n)) (labelObj pt (linkRow n))
        (labelObj pt (holeRow n) ⊗ labelObj pt (holePair n))).hom ≫
      labelObj pt (linkPair n) ◁ ((α_ (labelObj pt (linkRow n)) (labelObj pt (holeRow n))
          (labelObj pt (holePair n))).inv ≫
        linkLanesValue n ▷ labelObj pt (holePair n)) ≫
      (α_ _ (labelObj pt (slotRow n)) _).inv ≫
      (half (((Y n)ᘁ : C), Y n) (labelObj pt (slotRow n))).hom ▷ labelObj pt (holePair n) ≫
      (α_ (labelObj pt (slotRow n)) _ _).hom ≫
      labelObj pt (slotRow n) ◁ slotPassage X Y n

section Lanes

variable [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- A pair passes a row that lies between its two parts by layered lanes: the half-braiding. -/
theorem isLaneValue_half_of_rank {P : FreeMonoidalCategory HoleFoot × FreeMonoidalCategory HoleFoot}
    {A : FreeMonoidalCategory HoleFoot}
    (h₁ : ∀ x ∈ labels P.1, ∀ a ∈ labels A, footRank x < footRank a)
    (h₂ : ∀ x ∈ labels P.2, ∀ a ∈ labels A, footRank a < footRank x) :
    IsLaneValue (footColour X Y) hθ footRank ((P.1.tensor P.2).tensor A)
      (A.tensor (P.1.tensor P.2))
      (half (sheetObj (footColour X Y) P) (labelObj (footColour X Y) A)).hom :=
  (isLaneValue_associator hθ P.1 P.2 A).comp
    (((isLaneValue_braiding hθ P.2 A h₂).whiskerLeft P.1).comp
      ((isLaneValue_associatorInv hθ P.1 A P.2).comp
        (((isLaneValue_braidingInv hθ P.1 A h₁).whiskerRight P.2).comp
          (isLaneValue_associator hθ A P.1 P.2))))

/-- **The lanes are layered.** -/
theorem isLaneValue_linkLanesValue : ∀ n : ℕ,
    IsLaneValue (footColour X Y) hθ footRank ((linkRow n).tensor (holeRow n)) (slotRow n)
      (linkLanesValue X Y n)
  | 0 => isLaneValue_rowMap (rank := footRank) hθ (W := (linkRow 0).tensor (holeRow 0))
      (W' := slotRow 0) ((λ_ FreeMonoidalCategory.unit).hom :
        labelRow (footColour X Y) ((linkRow 0).tensor (holeRow 0)) ⟶
          labelRow (footColour X Y) (slotRow 0)) rfl
  | n + 1 => by
    have hl : ∀ j, footRank (Foot.back, j) < footRank (Foot.left, j) ∧
        footRank (Foot.left, j) < footRank (Foot.front, j) := fun j => by
      have := footRank_left_mem j
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      simp only [footRank, Set.mem_Ioo] at *
      constructor <;> linarith
    have slot : IsLaneValue (footColour X Y) hθ footRank ((linkPair n).tensor (holePair n))
        (((FreeMonoidalCategory.of (Foot.left, n)).tensor (linkPair n)).tensor
          (.of (Foot.right, n)))
        (slotPassage X Y n) :=
      (isLaneValue_associatorInv hθ (linkPair n) (.of (Foot.left, n)) (.of (Foot.right, n))).comp
        ((isLaneValue_half_of_rank X Y (P := (.of (Foot.back, n), .of (Foot.front, n))) hθ
          (fun x hx a ha => by
            obtain rfl := List.mem_singleton.1 hx
            obtain rfl := List.mem_singleton.1 ha
            exact (hl n).1)
          fun x hx a ha => by
            obtain rfl := List.mem_singleton.1 hx
            obtain rfl := List.mem_singleton.1 ha
            exact (hl n).2).whiskerRight (.of (Foot.right, n)))
    refine (isLaneValue_associator hθ (linkPair n) (linkRow n)
      ((holeRow n).tensor (holePair n))).comp ((((isLaneValue_associatorInv hθ (linkRow n)
        (holeRow n) (holePair n)).comp ((isLaneValue_linkLanesValue n).whiskerRight
          (holePair n))).whiskerLeft (linkPair n)).comp ?_)
    refine (isLaneValue_associatorInv hθ (linkPair n) (slotRow n) (holePair n)).comp
      (((isLaneValue_half_of_rank X Y (P := (.of (Foot.back, n), .of (Foot.front, n))) hθ
        (fun x hx a ha => ?_) fun x hx a ha => ?_).whiskerRight (holePair n)).comp
        ((isLaneValue_associator hθ (slotRow n) (linkPair n) (holePair n)).comp
          (slot.whiskerLeft (slotRow n))))
    · obtain rfl := List.mem_singleton.1 hx
      exact (footRank_lt (lt_of_mem_labels_slotRow ha)).1
    · obtain rfl := List.mem_singleton.1 hx
      exact (footRank_lt (lt_of_mem_labels_slotRow ha)).2

end Lanes

/-- The caps on the linking feet. -/
def capHoleValue : (n : ℕ) →
    (labelObj (footColour X Y) (slotRow n) ⟶ labelObj (footColour X Y) (holeRow n))
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => capHoleValue n ⊗ₘ
      ((((X n)ᘁ : C) ◁ ε_ (Y n) ((Y n)ᘁ : C)) ≫ (ρ_ _).hom) ▷ X n

/-- The caps on the feet round the holes. -/
def capArchValue : (n : ℕ) → (labelObj (footColour X Y) (holeRow n) ⟶ 𝟙_ C)
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => (capArchValue n ⊗ₘ ε_ (X n) ((X n)ᘁ : C)) ≫ (λ_ _).hom

/-- At one hole the passage and the caps give the linking tangle. -/
theorem slotPassage_comp_caps (j : ℕ) :
    (slotPassage X Y j ≫
      ((((X j)ᘁ : C) ◁ ε_ (Y j) ((Y j)ᘁ : C)) ≫ (ρ_ _).hom) ▷ X j) ≫ ε_ (X j) ((X j)ᘁ : C) =
      rightCoendPairingTangle (Y j) (X j) := by
  have key : ∀ (Yd Y Xd X : C) (e : Yd ⊗ Y ⟶ 𝟙_ C) (d : Xd ⊗ X ⟶ 𝟙_ C),
      ((α_ (Yd ⊗ Y) Xd X).inv ≫ (half (Yd, Y) Xd).hom ▷ X) ≫
          (Xd ◁ e ≫ (ρ_ Xd).hom) ▷ X ≫ d =
        (α_ Yd Y (Xd ⊗ X)).hom ≫
          Yd ◁ ((α_ Y Xd X).inv ≫ ((β_ Y Xd).hom ≫ (β_ Xd Y).hom) ▷ X ≫ (α_ Y Xd X).hom) ≫
          (α_ Yd Y (Xd ⊗ X)).inv ≫ (e ⊗ₘ d) ≫ (λ_ (𝟙_ C)).hom := by
    intro Yd Y Xd X e d
    have h : Xd ◁ e ≫ (ρ_ Xd).hom = (α_ Xd Yd Y).inv ≫ (β_ Xd Yd).hom ▷ Y ≫
        (α_ Yd Xd Y).hom ≫ Yd ◁ (β_ Xd Y).hom ≫ (α_ Yd Y Xd).inv ≫ e ▷ Xd ≫
          (λ_ Xd).hom := by
      have h' := BraidedCategory.braiding_naturality_right Xd e
      rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc] at h'
      rw [← cancel_mono (λ_ Xd).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact h'
    rw [h]
    simp only [half, tensor_obj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (Yd ◁ (β_ Y Xd).hom) ▷ X ⊗≫
          ((β_ Xd Yd).inv ≫ (β_ Xd Yd).hom) ▷ (Y ⊗ X) ⊗≫
          Yd ◁ (β_ Xd Y).hom ▷ X ⊗≫ (e ▷ (Xd ⊗ X) ≫ 𝟙_ C ◁ d) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [Iso.inv_hom_id, ← MonoidalCategory.tensorHom_def]
          monoidal
  exact (Category.assoc _ _ _).trans (key _ _ _ _ _ _)

variable {F : C} {i : ∀ Z : C, (Zᘁ : C) ⊗ Z ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}

/-- The legs of the coend on the linking feet. -/
def linkLegs (i : ∀ Z : C, (Zᘁ : C) ⊗ Z ⟶ F) :
    (n : ℕ) → (labelObj (footColour X Y) (linkRow n) ⟶ nestedPower F n)
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => i (Y n) ⊗ₘ linkLegs i n

/-- The legs of the coend on the feet round the holes. -/
def holeLegs (i : ∀ Z : C, (Zᘁ : C) ⊗ Z ⟶ F) :
    (n : ℕ) → (labelObj (footColour X Y) (holeRow n) ⟶ GluingPattern.tensorPow F n)
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => holeLegs i n ⊗ₘ i (X n)

/-- **The lanes and the caps pair the two rows of legs by the nested linking pairing.** -/
theorem linkLanesValue_comp_caps (hw : IsRightCoendPairing F i w) : ∀ n : ℕ,
    linkLanesValue X Y n ≫ capHoleValue X Y n ≫ capArchValue X Y n =
      (linkLegs X Y i n ⊗ₘ holeLegs X Y i n) ≫ nestedPairing w n
  | 0 => by
    exact (by simp : (λ_ (𝟙_ C)).hom ≫ 𝟙 _ ≫ 𝟙 _ =
      (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)
  | n + 1 => by
    have ih := linkLanesValue_comp_caps hw n
    have hslot := (slotPassage_comp_caps X Y n).trans (hw.2 (Y n) (X n)).symm
    have key : ∀ {P Q L H S H' M N A B : C} (f : L ⊗ H ⟶ S) (κa : S ⟶ H') (κb : H' ⟶ 𝟙_ C)
        (h₁ : (P ⊗ S) ⟶ (S ⊗ P)) (g : P ⊗ Q ⟶ M) (c : M ⟶ Q) (d : Q ⟶ 𝟙_ C)
        (_ : h₁ ≫ (κa ≫ κb) ▷ P = P ◁ (κa ≫ κb) ≫ (ρ_ P).hom ≫ (λ_ P).inv)
        (iP : P ⟶ N) (iQ : Q ⟶ N) (l : L ⟶ A) (h : H ⟶ B) (nb : A ⊗ B ⟶ 𝟙_ C)
        (ω : N ⊗ N ⟶ 𝟙_ C) (_ : f ≫ κa ≫ κb = (l ⊗ₘ h) ≫ nb)
        (_ : (g ≫ c) ≫ d = (iP ⊗ₘ iQ) ≫ ω),
        ((α_ P L (H ⊗ Q)).hom ≫ P ◁ ((α_ L H Q).inv ≫ f ▷ Q) ≫ (α_ P S Q).inv ≫
          h₁ ▷ Q ≫ (α_ S P Q).hom ≫ S ◁ g) ≫ (κa ⊗ₘ c) ≫ (κb ⊗ₘ d) ≫ (λ_ _).hom =
          ((iP ⊗ₘ l) ⊗ₘ (h ⊗ₘ iQ)) ≫ (α_ N A (B ⊗ N)).hom ≫
            N ◁ ((α_ A B N).inv ≫ nb ▷ N ≫ (λ_ N).hom) ≫ ω := by
      intros P Q L H S H' M N A B f κa κb h₁ g c d hh iP iQ l h nb ω hf hg
      calc
        _ = (α_ P L (H ⊗ Q)).hom ≫ P ◁ ((α_ L H Q).inv ≫ f ▷ Q) ≫ (α_ P S Q).inv ≫
            h₁ ▷ Q ≫ (α_ S P Q).hom ≫ (κa ≫ κb) ▷ (P ⊗ Q) ≫ (λ_ _).hom ≫
              (g ≫ c) ≫ d := by
          simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
            Category.assoc, whisker_exchange_assoc]
          monoidal
        _ = (α_ P L (H ⊗ Q)).hom ≫ P ◁ ((α_ L H Q).inv ≫ f ▷ Q) ≫ (α_ P S Q).inv ≫
            (h₁ ≫ (κa ≫ κb) ▷ P) ▷ Q ≫ (α_ (𝟙_ C) P Q).hom ≫ (λ_ _).hom ≫
              (g ≫ c) ≫ d := by
          simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
        _ = (α_ P L (H ⊗ Q)).hom ≫ P ◁ ((α_ L H Q).inv ≫ (f ≫ κa ≫ κb) ▷ Q ≫
            (λ_ Q).hom) ≫ (g ≫ c) ≫ d := by
          rw [hh]
          monoidal
        _ = _ := by
          have e : (l ⊗ₘ (h ⊗ₘ iQ)) ≫ (α_ A B N).inv ≫ nb ▷ N ≫ (λ_ N).hom =
              ((α_ L H Q).inv ≫ ((l ⊗ₘ h) ≫ nb) ▷ Q ≫ (λ_ Q).hom) ≫ iQ := by
            rw [associator_inv_naturality_assoc, tensorHom_def (l ⊗ₘ h) iQ]
            simp only [Category.assoc, whisker_exchange_assoc, comp_whiskerRight,
              leftUnitor_naturality]
          rw [hf, hg, associator_naturality_assoc, ← id_tensorHom N, tensorHom_comp_tensorHom_assoc,
            Category.comp_id, e, ← id_tensorHom P, tensorHom_comp_tensorHom_assoc,
            Category.id_comp]
    refine key (linkLanesValue X Y n) (capHoleValue X Y n) (capArchValue X Y n) _
      (slotPassage X Y n) _ _ ?_ _ _ _ _ _ _ ih hslot
    have e : ∀ (p : C × C) {S : C} (κ : S ⟶ 𝟙_ C), (half p S).hom ≫ κ ▷ (p.1 ⊗ p.2) =
        (p.1 ⊗ p.2) ◁ κ ≫ (ρ_ (p.1 ⊗ p.2)).hom ≫ (λ_ (p.1 ⊗ p.2)).inv := fun p S κ => by
      have h := half_naturality p κ
      rw [half_unit] at h
      exact h.symm
    exact e (((Y n)ᘁ : C), Y n) _

end DefectTQFT.HandlebodyModel

end
