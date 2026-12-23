/-
Objects made by maxima alone and their images under maxima and minima.
-/
import Canon.Lemmas.Diagram.FlatFunctors
import Canon.Lemmas.Diagram.StepGeneration

/-!
# Objects made by maxima alone

For functors of maxima and minima on a sequence of categories, a model is an object that comes
from the empty row by maxima alone.  If exchanges of heights and zigzags that stay
in rows with objects that are not all isomorphic are isomorphisms at models, a minimum takes a
model to a model, or closes a circle on a maximum that can be moved down to it.  So models are
stable under the steps up to circles, and one vector generates the value of a word under the dots
as soon as the two ends of a bubble at a model do so.

## Main results

* `Diagram.FlatWord.FlatFunctors.IsModel.cupCases`
* `Diagram.FlatWord.FlatFunctors.exists_generator`
-/

open CategoryTheory

namespace Diagram.FlatWord.FlatFunctors

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  (F : FlatFunctors.{w, v, v'} K C) (Base : C 0 → Prop)

/-- The functor of a step that adds a pair at `i`. -/
abbrev pairUp (i n : ℕ) : C n ⥤ C (n + 2) := F.step (false, i) n

/-- The functor of a step that joins the pair at `i`. -/
abbrev pairDown (i n : ℕ) : C (n + 2) ⥤ C n := F.step (true, i) (n + 2)

/-- The models: the objects made from base objects by pairs alone. -/
inductive IsModel : ∀ n, C n → Prop
  | base {X Y : C 0} : Base X → Nonempty (Y ≅ X) → IsModel 0 Y
  | pairUp {n i : ℕ} {X : C n} {Y : C (n + 2)} :
      IsModel n X → i ≤ n → Nonempty (Y ≅ (F.pairUp i n).obj X) → IsModel (n + 2) Y

variable (C) in
/-- All objects of a row are isomorphic. -/
def IsDegenerate (n : ℕ) : Prop := ∀ X Y : C n, Nonempty (X ≅ Y)

/-- The isomorphisms of exchanges of heights and zigzags at models; those through a higher row are
asked only if it is not degenerate. -/
structure HasMoves : Prop where
  /-- Two pairs are added in either order. -/
  upUp {n i j : ℕ} {X : C n} : IsModel F Base n X → i ≤ j → j ≤ n →
    Nonempty ((F.pairUp (j + 2) (n + 2)).obj ((F.pairUp i n).obj X) ≅
      (F.pairUp i (n + 2)).obj ((F.pairUp j n).obj X))
  /-- A pair joined on the left of one that is added. -/
  downUpLeft {m i j : ℕ} {X : C (m + 2)} : IsModel F Base (m + 2) X → i ≤ j → j ≤ m →
    ¬ IsDegenerate C (m + 2 + 2) →
    Nonempty ((F.pairDown i (m + 2)).obj ((F.pairUp (j + 2) (m + 2)).obj X) ≅
      (F.pairUp j m).obj ((F.pairDown i m).obj X))
  /-- A pair joined on the right of one that is added. -/
  downUpRight {m i j : ℕ} {X : C (m + 2)} : IsModel F Base (m + 2) X → j ≤ i → i ≤ m →
    ¬ IsDegenerate C (m + 2 + 2) →
    Nonempty ((F.pairDown (i + 2) (m + 2)).obj ((F.pairUp j (m + 2)).obj X) ≅
      (F.pairUp j m).obj ((F.pairDown i m).obj X))
  /-- The two zigzags. -/
  zigzag {n j : ℕ} {X : C n} : IsModel F Base n X → j + 1 ≤ n → ¬ IsDegenerate C (n + 2) →
    Nonempty ((F.pairDown (j + 1) n).obj ((F.pairUp j n).obj X) ≅ X) ∧
      Nonempty ((F.pairDown j n).obj ((F.pairUp (j + 1) n).obj X) ≅ X)

variable {F Base}

theorem IsModel.of_iso {n : ℕ} {X Y : C n} (h : IsModel F Base n X) (e : Y ≅ X) :
    IsModel F Base n Y := by
  cases h with
  | base hX h => exact .base hX (h.map (e ≪≫ ·))
  | pairUp hX hi h => exact .pairUp hX hi (h.map (e ≪≫ ·))

/-- **A joined pair of a model gives a model or closes a circle.** -/
theorem IsModel.cupCases (hF : HasMoves F Base) {k : ℕ} {X : C k} (h : IsModel F Base k X) :
    ∀ (n i : ℕ) (hk : k = n + 2), i ≤ n →
      (∃ X₀, IsModel F Base n X₀ ∧ Nonempty ((hk ▸ X) ≅ (F.pairUp i n).obj X₀)) ∨
        IsModel F Base n ((F.pairDown i n).obj (hk ▸ X)) := by
  induction h with
  | base => intro n i hk; omega
  | @pairUp n j X₀ Y hX₀ hj hY ih =>
    intro n' i hk hi
    obtain rfl : n = n' := by omega
    obtain ⟨e⟩ := hY
    show (∃ X₁, IsModel F Base n X₁ ∧ Nonempty (Y ≅ (F.pairUp i n).obj X₁)) ∨
      IsModel F Base n ((F.pairDown i n).obj Y)
    have down : ∀ {Z : C n}, IsModel F Base n Z →
        Nonempty ((F.pairDown i n).obj ((F.pairUp j n).obj X₀) ≅ Z) →
        IsModel F Base n ((F.pairDown i n).obj Y) := fun hZ ⟨f⟩ =>
      hZ.of_iso ((F.pairDown i n).mapIso e ≪≫ f)
    by_cases hdeg : IsDegenerate C (n + 2)
    · exact Or.inl ⟨X₀, hX₀, hdeg _ _⟩
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl ⟨X₀, hX₀, ⟨e⟩⟩
    rcases eq_or_ne i (j + 1) with rfl | hij₁
    · exact Or.inr (down hX₀ (hF.zigzag hX₀ hi hdeg).1)
    rcases eq_or_ne j (i + 1) with rfl | hji₁
    · exact Or.inr (down hX₀ (hF.zigzag hX₀ hj hdeg).2)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      rcases ih m i rfl (by omega) with ⟨X₁, hX₁, ⟨f⟩⟩ | hdown
      · exact Or.inl ⟨(F.pairUp j m).obj X₁, .pairUp hX₁ (by omega) ⟨Iso.refl _⟩,
          (hF.upUp hX₁ (by omega) (by omega)).map fun g =>
            e ≪≫ (F.pairUp (j + 2) (m + 2)).mapIso f ≪≫ g⟩
      · exact Or.inr (down (.pairUp hdown (by omega) ⟨Iso.refl _⟩)
          (hF.downUpLeft hX₀ (by omega) (by omega) hdeg))
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      rcases ih m i rfl (by omega) with ⟨X₁, hX₁, ⟨f⟩⟩ | hdown
      · exact Or.inl ⟨(F.pairUp j m).obj X₁, .pairUp hX₁ (by omega) ⟨Iso.refl _⟩,
          (hF.upUp hX₁ (by omega) (by omega)).map fun g =>
            e ≪≫ (F.pairUp j (m + 2)).mapIso f ≪≫ g.symm⟩
      · exact Or.inr (down (.pairUp hdown (by omega) ⟨Iso.refl _⟩)
          (hF.downUpRight hX₀ (by omega) (by omega) hdeg))

/-- The dots at a bubble at a model generate from the image of a model. -/
def HasBubbles (F : FlatFunctors.{w, v, v'} K C) (Base : C 0 → Prop) : Prop :=
  ∀ (n i : ℕ) (X : C n), IsModel F Base n X → i ≤ n →
    ∃ (X' : C n) (ι : X' ⟶ (F.pairDown i n).obj ((F.pairUp i n).obj X)), IsModel F Base n X' ∧
      ∀ (B : List (Bool × ℕ)), IsPath n B 0 →
        ∀ S : Submodule K ((F.along ((true, i) :: B) (n + 2)).obj ((F.pairUp i n).obj X)),
          LinearMap.range ((F.along B n).map ι).hom ≤ S →
          (∀ v ∈ S, StepFunctors.dotEnd F ((true, i) :: B) ((F.pairUp i n).obj X)
            (B.length + 1, i) v ∈ S) → S = ⊤

/-- The squares of the dots at models vanish in the values. -/
def HasSquareZero (F : FlatFunctors.{w, v, v'} K C) (Base : C 0 → Prop) : Prop :=
  ∀ (n : ℕ) (X : C n), IsModel F Base n X → ∀ a, a < n → ∀ (B : List (Bool × ℕ)), IsPath n B 0 →
    StepFunctors.dotEnd F B X (B.length, a) * StepFunctors.dotEnd F B X (B.length, a) = 0

/-- **One vector generates the value of every word at a model, and the dots square to zero.** -/
theorem exists_generator (hc : F.IsCompatible) (hm : HasMoves F Base) (hb : HasBubbles F Base)
    (hs : HasSquareZero F Base)
    (hbase : ∀ X, IsModel F Base 0 X → ∃ g : (F.value 0).obj X, Submodule.span K {g} = ⊤)
    {A : List (Bool × ℕ)} {n : ℕ} (hA : IsPath n A 0) {X : C n} (hX : IsModel F Base n X) :
    ∃ g, StepFunctors.IsGenerator F A X g ∧ ∀ p, StepFunctors.IsPlace afterStep A n p →
      StepFunctors.dotEnd F A X p * StepFunctors.dotEnd F A X p = 0 := by
  refine StepFunctors.exists_generator hc (fun A n => IsPath n A 0) (fun _ h => h)
    (fun _ _ _ h => isPath_cons h) hbase ?_ hs A n hA X hX
  rintro ⟨_ | _, i⟩ k Y A hY hW
  · refine ⟨_, 𝟙 _, .pairUp hY hW.1 ⟨Iso.refl _⟩, fun B _ S hS _ => top_unique fun v _ => hS ?_⟩
    exact ⟨v, by rw [CategoryTheory.Functor.map_id]; rfl⟩
  · have hk : i + 2 ≤ k := hW.1
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    rcases hY.cupCases hm n i rfl (by omega) with ⟨X₀, hX₀, ⟨e⟩⟩ | hdown
    · obtain ⟨X', ι, hX', hgen⟩ := hb n i X₀ hX₀ (by omega)
      refine ⟨X', ι ≫ (F.pairDown i n).map e.inv, hX', fun B hB S hS hclosed => ?_⟩
      let j := ((F.along ((true, i) :: B) (n + 2)).map e.inv).hom
      have h := hgen B hB.2 (S.comap j) ?_ fun v hv => ?_
      · refine top_unique fun v _ => ?_
        obtain ⟨u, rfl⟩ := ((F.along ((true, i) :: B) (n + 2)).mapIso
          e.symm).toLinearEquiv.surjective v
        exact (h ▸ Submodule.mem_top : u ∈ S.comap j)
      · rintro _ ⟨v, rfl⟩
        refine hS ⟨v, ?_⟩
        rw [Functor.map_comp]
        rfl
      · show j _ ∈ S
        exact StepFunctors.dotEnd_map ((true, i) :: B) e.inv (B.length + 1, i) v ▸
          hclosed i (by omega) _ hv
    · refine ⟨_, 𝟙 _, hdown, fun B _ S hS _ => top_unique fun v _ => hS ?_⟩
      exact ⟨v, by rw [CategoryTheory.Functor.map_id]; rfl⟩

end Diagram.FlatWord.FlatFunctors
