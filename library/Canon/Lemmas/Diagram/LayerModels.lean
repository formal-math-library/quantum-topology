/-
Layers of a smoothed diagram acting on the models.
-/
import Canon.Lemmas.Diagram.CapModels

/-!
# Layers of a smoothed diagram

A layer adds or joins a pair, or stands over a crossing and is a vertical resolution or a turn
back in one of the two heights, each with a functor of its own.  If the vertical ones take models
to models, the turns back do so at models that the joined pair leaves models, and circles that
close on a layer generate, then one vector generates the value
of a word of layers at a model under the dots of its lines and these square to zero.  So a
relation between the dots next to a layer at models holds in every word.

## Main results

* `Diagram.LayerFunctors.exists_generator`
* `Diagram.LayerFunctors.dotEnd_eq`
-/

open CategoryTheory

namespace Diagram

open FlatWord (afterStep IsPath)

/-- A layer: a step of a flat word, or a resolution of a crossing, given by its kind (`true`: the
turn back), its height in the cube (`true`: one) and its place. -/
abbrev LayerStep := (Bool × ℕ) ⊕ ((Bool × Bool) × ℕ)

/-- The number of strands after a layer. -/
abbrev afterLayer : LayerStep → ℕ → ℕ := Sum.elim afterStep fun _ n => n

/-- The layers fit together and lead to no strands. -/
def IsLayerPath : List LayerStep → ℕ → Prop
  | [], n => n = 0
  | .inl s :: A, n => IsPath n [s] (afterStep s n) ∧ IsLayerPath A (afterStep s n)
  | .inr s :: A, n => s.2 + 2 ≤ n ∧ IsLayerPath A n

theorem IsLayerPath.tail : ∀ {s : LayerStep} {A : List LayerStep} {n : ℕ},
    IsLayerPath (s :: A) n → IsLayerPath A (afterLayer s n)
  | .inl _, _, _, h => h.2
  | .inr _, _, _, h => h.2

universe w v v' u

/-- Functors and dots for the layers. -/
abbrev LayerFunctors (K : Type w) [CommRing K] (C : ℕ → Type u) [∀ n, Category.{v} (C n)] :=
  StepFunctors.{w, v, v'} K C afterLayer

namespace LayerFunctors

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  (F : LayerFunctors.{w, v, v'} K C)

/-- The flat steps among the layers. -/
abbrev flat : FlatWord.FlatFunctors.{w, v, v'} K C :=
  F.withSteps afterStep (fun s n => F.step (.inl s) n) fun s n => F.stepShift (.inl s) n

/-- The image of `ι` generates the values at `(F.step s k).obj X` under the dot at `i` below the
layer `s`. -/
def Generates (s : LayerStep) (i : ℕ) {k : ℕ} {X : C k} {X' : C (afterLayer s k)}
    (ι : X' ⟶ (F.step s k).obj X) : Prop :=
  ∀ (B : List LayerStep), IsLayerPath (s :: B) k → ∀ S : Submodule K ((F.along (s :: B) k).obj X),
    LinearMap.range ((F.along B _).map ι).hom ≤ S →
    (∀ v ∈ S, F.dotEnd (s :: B) X (B.length + 1, i) v ∈ S) → S = ⊤

variable {F} in
/-- Generation passes to an isomorphic object. -/
theorem Generates.of_iso {s : LayerStep} {i k : ℕ} {X Y : C k} {X' : C (afterLayer s k)}
    {ι : X' ⟶ (F.step s k).obj X} (h : Generates F s i ι) (e : Y ≅ X) :
    Generates F s i (ι ≫ (F.step s k).map e.inv) := by
  intro B hB S hS hcl
  let j := ((F.along (s :: B) k).map e.inv).hom
  have h := h B hB (S.comap j) ?_ fun v hv => ?_
  · refine top_unique fun v _ => ?_
    obtain ⟨u, rfl⟩ := ((F.along (s :: B) k).mapIso e.symm).toLinearEquiv.surjective v
    exact (h ▸ Submodule.mem_top : u ∈ S.comap j)
  · rintro _ ⟨v, rfl⟩
    refine hS ⟨v, ?_⟩
    rw [Functor.map_comp]
    rfl
  · show j _ ∈ S
    exact StepFunctors.dotEnd_map (s :: B) e.inv (B.length + 1, i) v ▸ hcl _ hv

variable (Base : C 0 → Prop)

/-- The models. -/
abbrev IsModel : ∀ n, C n → Prop := F.flat.IsModel Base

/-- What is asked of the layers at models. -/
structure HasModels : Prop where
  /-- Exchanges of heights and zigzags. -/
  moves : F.flat.HasMoves Base
  /-- The values of models without strands are lines. -/
  base : ∀ X, F.IsModel Base 0 X → ∃ g : (F.value 0).obj X, Submodule.span K {g} = ⊤
  /-- The vertical resolution gives models. -/
  still {n i h} {X : C n} : i + 2 ≤ n → F.IsModel Base n X →
    F.IsModel Base n ((F.step (.inr ((false, h), i)) n).obj X)
  /-- The turn back gives models where the joined pair does. -/
  turn {m i h} {X : C (m + 2)} : i ≤ m → F.IsModel Base (m + 2) X →
    F.IsModel Base m ((F.flat.pairDown i m).obj X) →
      F.IsModel Base (m + 2) ((F.step (.inr ((true, h), i)) (m + 2)).obj X)
  /-- The dot at a pair that a minimum closes generates from the image of a model. -/
  bubble (n i : ℕ) (X : C n) : F.IsModel Base n X → i ≤ n →
    ∃ (X' : C n) (ι : X' ⟶ (F.flat.pairDown i n).obj ((F.flat.pairUp i n).obj X)),
      F.IsModel Base n X' ∧ Generates F (.inl (true, i)) i (k := n + 2) ι
  /-- The dot at a pair that a turn back closes generates from the image of a model. -/
  turnBubble (n i : ℕ) (h : Bool) (X : C n) : F.IsModel Base n X → i ≤ n →
    ∃ (X' : C (n + 2))
      (ι : X' ⟶ (F.step (.inr ((true, h), i)) (n + 2)).obj ((F.flat.pairUp i n).obj X)),
      F.IsModel Base (n + 2) X' ∧ Generates F (.inr ((true, h), i)) i (k := n + 2) ι
  /-- The squares of the dots vanish at models. -/
  square (n : ℕ) (X : C n) : F.IsModel Base n X → ∀ a, a < n → ∀ (B : List LayerStep),
    IsLayerPath B n → F.dotEnd B X (B.length, a) * F.dotEnd B X (B.length, a) = 0

variable {F Base}

/-- The image of a model under a layer receives a generating map from a model. -/
theorem HasModels.exists_generating (hM : F.HasModels Base) (s : LayerStep) (n : ℕ) (X : C n)
    (A : List LayerStep) (hX : F.IsModel Base n X) (hW : IsLayerPath (s :: A) n) :
    ∃ (X' : C (afterLayer s n)) (ι : X' ⟶ (F.step s n).obj X), F.IsModel Base _ X' ∧
      ∀ (B : List LayerStep), IsLayerPath (s :: B) n →
        ∀ S : Submodule K ((F.along (s :: B) n).obj X),
          LinearMap.range ((F.along B _).map ι).hom ≤ S →
          (∀ a, a < n → ∀ v ∈ S, F.dotEnd (s :: B) X (B.length + 1, a) v ∈ S) → S = ⊤ := by
  have trivially : ∀ {X' : C (afterLayer s n)} (e : X' ≅ (F.step s n).obj X)
      (B : List LayerStep) (S : Submodule K ((F.along (s :: B) n).obj X)),
      LinearMap.range ((F.along B _).map e.hom).hom ≤ S → S = ⊤ := fun e B S hS => by
    refine top_unique fun v _ => hS ?_
    obtain ⟨u, hu⟩ := ((F.along B _).mapIso e).toLinearEquiv.surjective v
    exact ⟨u, hu⟩
  rcases s with ⟨_ | _, i⟩ | ⟨⟨_ | _, h⟩, i⟩
  · exact ⟨_, 𝟙 _, .pairUp hX hW.1.1 ⟨Iso.refl _⟩,
      fun B _ S hS _ => trivially (Iso.refl _) B S hS⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have : i + 2 ≤ n := hW.1.1; omega⟩
    have hi : i ≤ m := by have : i + 2 ≤ m + 2 := hW.1.1; omega
    rcases hX.cupCases hM.moves m i rfl hi with ⟨X₀, hX₀, ⟨e⟩⟩ | hdown
    · obtain ⟨X', ι, hX', hgen⟩ := hM.bubble m i X₀ hX₀ hi
      exact ⟨X', ι ≫ (F.step (.inl (true, i)) (m + 2)).map e.inv, hX',
        fun B hB S hS hcl => hgen.of_iso e B hB S hS (hcl i (by omega))⟩
    · exact ⟨_, 𝟙 _, hdown, fun B _ S hS _ => trivially (Iso.refl _) B S hS⟩
  · exact ⟨_, 𝟙 _, hM.still hW.1 hX, fun B _ S hS _ => trivially (Iso.refl _) B S hS⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have : i + 2 ≤ n := hW.1; omega⟩
    have hi : i ≤ m := by have : i + 2 ≤ m + 2 := hW.1; omega
    rcases hX.cupCases hM.moves m i rfl hi with ⟨X₀, hX₀, ⟨e⟩⟩ | hdown
    · obtain ⟨X', ι, hX', hgen⟩ := hM.turnBubble m i h X₀ hX₀ hi
      exact ⟨X', ι ≫ (F.step (.inr ((true, h), i)) (m + 2)).map e.inv, hX',
        fun B hB S hS hcl => hgen.of_iso e B hB S hS (hcl i (by omega))⟩
    · exact ⟨_, 𝟙 _, hM.turn hi hX hdown, fun B _ S hS _ => trivially (Iso.refl _) B S hS⟩

/-- **One vector generates the value of a word of layers at a model, and the dots square to
zero.** -/
theorem exists_generator (hc : F.IsCompatible) (hM : F.HasModels Base) {A : List LayerStep}
    {n : ℕ} (hA : IsLayerPath A n) {X : C n} (hX : F.IsModel Base n X) :
    ∃ g, StepFunctors.IsGenerator F A X g ∧ ∀ p, StepFunctors.IsPlace afterLayer A n p →
      F.dotEnd A X p * F.dotEnd A X p = 0 :=
  StepFunctors.exists_generator hc IsLayerPath (fun _ h => h) (fun _ _ _ h => h.tail) hM.base
    hM.exists_generating hM.square A n hA X hX

/-- **A relation of the dots next to a layer at models holds in every word at a model.** -/
theorem dotEnd_eq (hc : F.IsCompatible) (hM : F.HasModels Base) {P B : List LayerStep}
    {s : LayerStep} {n : ℕ} {p q : ℕ × ℕ} (hA : IsLayerPath (P ++ s :: B) n) {X : C n}
    (hX : F.IsModel Base n X) (hp : p.1 ≤ B.length + 1) (hq : q.1 ≤ B.length + 1)
    (hs : ∀ Y, F.IsModel Base (lastRow afterLayer P n) Y →
      F.dotEnd (s :: B) Y p = F.dotEnd (s :: B) Y q) :
    F.dotEnd (P ++ s :: B) X p = F.dotEnd (P ++ s :: B) X q :=
  StepFunctors.dotEnd_eq_of_models hc IsLayerPath (fun _ _ _ h => h.tail) hM.exists_generating
    hp hq hs P n X hX hA rfl

end LayerFunctors

end Diagram
