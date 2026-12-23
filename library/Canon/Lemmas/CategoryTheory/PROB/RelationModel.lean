/-
Evaluation of words of presented braided categories as relations between lists.
-/
import Canon.CategoryTheory.Monoidal.Presentation

/-!
# Models of presented categories by relations

An interpretation of each operation as a relation between lists of values of the right lengths
extends to all words, with crossings exchanging blocks.  When the relations of the presentation
hold, congruent words have equal evaluations.
-/

universe u v

namespace CategoryTheory.PROB.Word

variable {G : ℕ → ℕ → Type u} {α : Type v}

/-- The relation between inputs and outputs given by a word. -/
def eval (J : ∀ {a b}, G a b → List α → List α → Prop) :
    {a b : ℕ} → Word G a b → List α → List α → Prop
  | _, _, op g => J g
  | _, _, Word.id a => fun X Y => X = Y ∧ X.length = a
  | _, _, comp f g => fun X Y => ∃ Z, eval J f X Z ∧ eval J g Z Y
  | _, _, tensor f g => fun X Y =>
      ∃ X₁ X₂ Y₁ Y₂, X = X₁ ++ X₂ ∧ Y = Y₁ ++ Y₂ ∧ eval J f X₁ Y₁ ∧ eval J g X₂ Y₂
  | _, _, braid a b => fun X Y =>
      ∃ u v, u.length = a ∧ v.length = b ∧ X = u ++ v ∧ Y = v ++ u
  | _, _, braidInv a b => fun X Y =>
      ∃ u v, u.length = a ∧ v.length = b ∧ X = v ++ u ∧ Y = u ++ v

variable {J : ∀ {a b}, G a b → List α → List α → Prop}

/-- Values are given on all inputs and outputs. -/
theorem eval_length
    (hJ : ∀ {a b} (g : G a b) {X Y}, J g X Y → X.length = a ∧ Y.length = b)
    {a b : ℕ} {w : Word G a b} : ∀ {X Y}, eval J w X Y → X.length = a ∧ Y.length = b := by
  induction w with
  | op g => exact fun h => hJ g h
  | id a => rintro X Y ⟨rfl, h⟩; exact ⟨h, h⟩
  | comp f g hf hg => rintro X Y ⟨Z, h, h'⟩; exact ⟨(hf h).1, (hg h').2⟩
  | tensor f g hf hg =>
    rintro X Y ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h, h'⟩
    simp [(hf h).1, (hf h).2, (hg h').1, (hg h').2]
  | braid a b => rintro X Y ⟨u, v, hu, hv, rfl, rfl⟩; simp [hu, hv, Nat.add_comm]
  | braidInv a b => rintro X Y ⟨u, v, hu, hv, rfl, rfl⟩; simp [hu, hv, Nat.add_comm]

/-- The identity word between equal numbers evaluates to equality. -/
theorem eval_cast {a b : ℕ} (h : a = b) (X Y : List α) :
    eval J (Word.cast (G := G) h) X Y ↔ X = Y ∧ X.length = a := by
  subst h
  exact Iff.rfl

/-- Congruent words evaluate alike in a model of the relations. -/
theorem eval_congr {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
    (hJ : ∀ {a b} (g : G a b) {X Y}, J g X Y → X.length = a ∧ Y.length = b)
    (hR : ∀ {a b} {f g : Word G a b}, R a b f g → ∀ X Y, eval J f X Y ↔ eval J g X Y)
    {a b : ℕ} {f g : Word G a b} (h : Congr R f g) :
    ∀ X Y, eval J f X Y ↔ eval J g X Y := by
  induction h with
  | rel h => exact hR h
  | refl f => exact fun _ _ => Iff.rfl
  | symm _ ih => exact fun X Y => (ih X Y).symm
  | trans _ _ ih ih' => exact fun X Y => (ih X Y).trans (ih' X Y)
  | comp_congr _ _ ih ih' =>
    exact fun X Y => exists_congr fun Z => and_congr (ih X Z) (ih' Z Y)
  | tensor_congr _ _ ih ih' =>
    exact fun X Y => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ih _ _) (ih' _ _)))
  | id_comp f =>
    exact fun X Y =>
      ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨X, ⟨rfl, (eval_length hJ h).1⟩, h⟩⟩
  | comp_id f =>
    exact fun X Y => ⟨fun ⟨_, h, rfl, _⟩ => h, fun h => ⟨Y, h, rfl, (eval_length hJ h).2⟩⟩
  | assoc f g h =>
    exact fun X Y => ⟨fun ⟨Z, ⟨W, h₁, h₂⟩, h₃⟩ => ⟨W, h₁, Z, h₂, h₃⟩,
      fun ⟨W, h₁, Z, h₂, h₃⟩ => ⟨Z, ⟨W, h₁, h₂⟩, h₃⟩⟩
  | tensor_id a b =>
    intro X Y
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩
      exact ⟨rfl, by simp [h₁, h₂]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨X.take a, X.drop a, X.take a, X.drop a, (List.take_append_drop ..).symm,
        (List.take_append_drop ..).symm, ⟨rfl, by simp [h]⟩, rfl, by simp [h]⟩
  | tensor_comp f g f' g' =>
    intro X Y
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨Z₁, h₁, k₁⟩, Z₂, h₂, k₂⟩
      exact ⟨Z₁ ++ Z₂, ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩, _, _, _, _, rfl, rfl, k₁, k₂⟩
    · rintro ⟨Z, ⟨X₁, X₂, Z₁, Z₂, rfl, rfl, h₁, h₂⟩, W₁, W₂, Y₁, Y₂, e, rfl, k₁, k₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e
        ((eval_length hJ h₁).2.trans (eval_length hJ k₁).1.symm)
      exact ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨Z₁, h₁, k₁⟩, Z₂, h₂, k₂⟩
  | tensor_assoc f g h =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨P, X₃, Q, Y₃, rfl, rfl, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h₁, h₂⟩, h₃⟩, hc⟩
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 hc
      exact ⟨X₁ ++ X₂ ++ X₃, (eval_cast _ _ _).2 ⟨rfl, by simp [(eval_length hJ h₁).1,
        (eval_length hJ h₂).1, (eval_length hJ h₃).1, Nat.add_assoc]⟩, X₁, X₂ ++ X₃, Y₁, Y₂ ++ Y₃, by simp,
        by simp, h₁, X₂, X₃, Y₂, Y₃, rfl, rfl, h₂, h₃⟩
    · rintro ⟨Z, hc, X₁, P, Y₁, Q, rfl, rfl, h₁, X₂, X₃, Y₂, Y₃, rfl, rfl, h₂, h₃⟩
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 hc
      exact ⟨Y₁ ++ (Y₂ ++ Y₃), ⟨X₁ ++ X₂, X₃, Y₁ ++ Y₂, Y₃, by simp, by simp,
        ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩, h₃⟩, (eval_cast _ _ _).2 ⟨rfl, by
          simp [(eval_length hJ h₁).2, (eval_length hJ h₂).2, (eval_length hJ h₃).2, Nat.add_assoc]⟩⟩
  | zero_tensor f =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨P, X₂, Q, Y₂, rfl, rfl, ⟨rfl, hP⟩, h⟩, hc⟩
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 hc
      obtain rfl := List.eq_nil_of_length_eq_zero hP
      exact ⟨X₂, (eval_cast _ _ _).2 ⟨rfl, by simp [(eval_length hJ h).1]⟩, h⟩
    · rintro ⟨Z, hc, h⟩
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 hc
      exact ⟨Y, ⟨[], X, [], Y, rfl, rfl, ⟨rfl, rfl⟩, h⟩,
        (eval_cast _ _ _).2 ⟨rfl, by simp [(eval_length hJ h).2]⟩⟩
  | tensor_zero f =>
    intro X Y
    constructor
    · rintro ⟨X₁, P, Y₁, Q, rfl, rfl, h, rfl, hP⟩
      simpa [List.eq_nil_of_length_eq_zero hP] using h
    · exact fun h => ⟨X, [], Y, [], by simp, by simp, h, rfl, rfl⟩
  | braid_inv a b =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨u, v, hu, hv, rfl, rfl⟩, u', v', hu', hv', e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj' e (hu.trans hu'.symm)
      exact ⟨rfl, by simp [hu, hv]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨X.drop a ++ X.take a, ⟨X.take a, X.drop a, by simp [h], by simp [h],
        (List.take_append_drop ..).symm, rfl⟩, X.take a, X.drop a, by simp [h], by simp [h], rfl,
        (List.take_append_drop ..).symm⟩
  | inv_braid a b =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨u, v, hu, hv, rfl, rfl⟩, u', v', hu', hv', e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hu.trans hu'.symm)
      exact ⟨rfl, by simp [hu, hv, Nat.add_comm]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨X.drop b ++ X.take b, ⟨X.drop b, X.take b, by simp [h], by simp [h],
        (List.take_append_drop ..).symm, rfl⟩, X.drop b, X.take b, by simp [h], by simp [h], rfl,
        (List.take_append_drop ..).symm⟩
  | braid_natural f g =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h₁, h₂⟩, u, v, hu, hv, e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e ((eval_length hJ h₁).2.trans hu.symm)
      exact ⟨X₂ ++ X₁, ⟨X₁, X₂, (eval_length hJ h₁).1, (eval_length hJ h₂).1, rfl, rfl⟩,
        _, _, _, _, rfl, rfl, h₂, h₁⟩
    · rintro ⟨Z, ⟨u, v, hu, hv, rfl, rfl⟩, X₁, X₂, Y₁, Y₂, e, rfl, h₁, h₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hv.trans (eval_length hJ h₁).1.symm)
      exact ⟨Y₂ ++ Y₁, ⟨_, _, Y₂, Y₁, rfl, rfl, h₂, h₁⟩,
        Y₂, Y₁, (eval_length hJ h₂).2, (eval_length hJ h₁).2, rfl, rfl⟩
  | braid_add_right a b c =>
    intro X Y
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₁.length = b ∧ v₂.length = c :=
        ⟨v.take b, v.drop b, by simp, by simp [hv], by simp [hv]⟩
      exact ⟨(u ++ v₁) ++ v₂, (eval_cast _ _ _).2 ⟨by simp, by simp [hu, hv₁, hv₂]⟩,
        (v₁ ++ u) ++ v₂, ⟨_, _, _, _, rfl, rfl, ⟨u, v₁, hu, hv₁, rfl, rfl⟩, rfl, hv₂⟩,
        v₁ ++ (u ++ v₂), (eval_cast _ _ _).2 ⟨by simp, by simp [hu, hv₁, hv₂]; omega⟩,
        v₁ ++ (v₂ ++ u), ⟨_, _, _, _, rfl, rfl, ⟨rfl, hv₁⟩, u, v₂, hu, hv₂, rfl, rfl⟩,
        (eval_cast _ _ _).2 ⟨by simp, by simp [hu, hv₁, hv₂]⟩⟩
    · rintro ⟨Z₀, h₀, Z₁, ⟨P, v₂, P', v₂', rfl, rfl, ⟨u, v₁, hu, hv₁, rfl, rfl⟩, rfl, hv₂⟩,
        Z₂, h₂, Z₃, ⟨Q, R, Q', R', e, rfl, ⟨rfl, hQ⟩, u', v', hu', hv', rfl, rfl⟩, h₃⟩
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 h₀
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 h₃
      obtain ⟨e₂, -⟩ := (eval_cast _ _ _).1 h₂
      rw [e, List.append_assoc] at e₂
      obtain ⟨rfl, e₃⟩ := List.append_inj e₂ (hv₁.trans hQ.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (hu.trans hu'.symm)
      exact ⟨u, v₁ ++ v₂, hu, by simp [hv₁, hv₂], by simp, by simp⟩
  | braid_add_left a b c =>
    intro X Y
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ : ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁.length = a ∧ u₂.length = b :=
        ⟨u.take a, u.drop a, by simp, by simp [hu], by simp [hu]⟩
      exact ⟨u₁ ++ (u₂ ++ v), (eval_cast _ _ _).2 ⟨by simp, by simp [hu₁, hu₂, hv, Nat.add_assoc]⟩,
        u₁ ++ (v ++ u₂), ⟨_, _, _, _, rfl, rfl, ⟨rfl, hu₁⟩, u₂, v, hu₂, hv, rfl, rfl⟩,
        (u₁ ++ v) ++ u₂, (eval_cast _ _ _).2 ⟨by simp, by simp [hu₁, hu₂, hv]⟩,
        (v ++ u₁) ++ u₂, ⟨_, _, _, _, rfl, rfl, ⟨u₁, v, hu₁, hv, rfl, rfl⟩, rfl, hu₂⟩,
        (eval_cast _ _ _).2 ⟨by simp, by simp [hu₁, hu₂, hv]; omega⟩⟩
    · rintro ⟨Z₀, h₀, Z₁, ⟨u₁, P, u₁', P', rfl, rfl, ⟨rfl, hu₁⟩, u₂, v, hu₂, hv, rfl, rfl⟩,
        Z₂, h₂, Z₃, ⟨Q, R, Q', R', e, rfl, ⟨p, q, hp, hq, rfl, rfl⟩, rfl, hR⟩, h₃⟩
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 h₀
      obtain ⟨rfl, -⟩ := (eval_cast _ _ _).1 h₃
      obtain ⟨e₂, -⟩ := (eval_cast _ _ _).1 h₂
      rw [e, ← List.append_assoc] at e₂
      obtain ⟨e₃, rfl⟩ := List.append_inj' e₂ (hu₂.trans hR.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (hu₁.trans hp.symm)
      exact ⟨u₁ ++ u₂, v, by simp [hu₁, hu₂], hv, by simp, by simp⟩

end CategoryTheory.PROB.Word
