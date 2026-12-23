/-
Linked colours along forward moves, and pulls which reduce by squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Neutral

/-!
# Mergings along forward moves

A forward composite which meets every colour and identifies only linked ones reflects the links, so
a merging after it is one.  A cell therefore reduces when forward moves of this kind carry it to
one which does, and a pull with inverse cells along a bijection of colours reduces.

## Main results

* `Push.IsColourMove.forward_pushAt`: pushes between equal pairs are forward.
* `Push.linked_map`, `Push.linked_of_map`: links along functions of colours.
* `Push.Forward.isMerging_comp`: mergings after forward composites.
* `Push.IsMergeBase.reduces_of_square`, `Push.IsMergeBase.reduces_pullAt_of_bijective`,
  `Push.IsMergeBase.reduces_of_mem`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A push between equal pairs along a move of colours is forward. -/
theorem IsColourMove.forward_pushAt {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T)
    {ps : List (Fin q × Fin q)} {ps' : List (Fin r × Fin r)} (h : T.source = ps)
    (h' : T.target = ps') :
    Forward D (⟨q, PUnit.unit, ps⟩ : State.{u} []) ⟨r, PUnit.unit, ps'⟩ T.map.toFun
      (T.pushAt h h') := by
  subst h h'
  rw [TailMove.pushAt_rfl]
  exact hT.forward

/-- A bare move carrying pairs is one of colours. -/
theorem IsBareMove.withPairs {q r : ℕ} {T : TailMove D q r} (hT : IsBareMove D T) :
    ∀ ps : List (Fin q × Fin q), IsColourMove D (T.withPairs ps)
  | [] => hT.isColourMove
  | (a, b) :: ps => (IsBareMove.withPairs hT ps).cons a b

/-- A bare move has no pairs after it. -/
theorem IsBareMove.target_eq {q r : ℕ} {T : TailMove D q r} (hT : IsBareMove D T) :
    T.target = [] := by
  rw [hT.isColourMove.target_eq, hT.source_eq]
  rfl

variable {q r : ℕ} {f : Fin q → Fin r} {ps : List (Fin q × Fin q)}

/-- Linked colours have linked images. -/
theorem linked_map {a b : Fin q} (h : (⟨q, PUnit.unit, ps⟩ : State.{u} []).Linked a b) :
    (⟨r, PUnit.unit, ps.map fun p => (f p.1, f p.2)⟩ : State.{u} []).Linked (f a) (f b) := by
  induction h with
  | rel a b h => exact .rel _ _ (List.mem_map.2 ⟨(a, b), h, rfl⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- When a function meets every colour and identifies only linked ones, colours with linked
images are linked. -/
theorem linked_of_map (hs : Function.Surjective f)
    (hl : ∀ a b, f a = f b → (⟨q, PUnit.unit, ps⟩ : State.{u} []).Linked a b) {a b : Fin q}
    (h : (⟨r, PUnit.unit, ps.map fun p => (f p.1, f p.2)⟩ : State.{u} []).Linked (f a) (f b)) :
    (⟨q, PUnit.unit, ps⟩ : State.{u} []).Linked a b := by
  suffices key : ∀ x y, (⟨r, PUnit.unit, ps.map fun p => (f p.1, f p.2)⟩ : State.{u} []).Linked
      x y → ∀ a b, f a = x → f b = y → (⟨q, PUnit.unit, ps⟩ : State.{u} []).Linked a b from
    key _ _ h a b rfl rfl
  intro x y h
  induction h with
  | rel x y h =>
    intro a b ha hb
    simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨⟨a', b'⟩, hp, rfl, rfl⟩ := h
    exact .trans _ _ _ (hl a a' ha) (.trans _ _ _ (.rel _ _ hp) (hl b' b hb.symm))
  | refl x => exact fun a b ha hb => hl a b (ha.trans hb.symm)
  | symm _ _ _ ih => exact fun a b ha hb => .symm _ _ (ih b a hb ha)
  | trans x y z _ _ ih ih' =>
    intro a b ha hb
    obtain ⟨c, hc⟩ := hs y
    exact .trans _ _ _ (ih a c ha hc) (ih' c b hc hb)

variable {s t m : State.{u} []}

/-- A merging after a forward composite which meets every colour and identifies only linked ones
is a merging. -/
theorem Forward.isMerging_comp {f : Fin s.count → Fin t.count} {y : s.value D ⟶ t.value D}
    (hy : Forward D s t f y) (hs : Function.Surjective f)
    (hl : ∀ a b, f a = f b → s.Linked a b) {g : Fin t.count → Fin m.count}
    {J : t.value D ⟶ m.value D} (hJ : IsMerging D t m g J) :
    IsMerging D s m (g ∘ f) (y ≫ J) where
  forward := hy.comp hJ.forward
  merged := hJ.merged
  linked a b e := by
    obtain ⟨q, ⟨⟩, ps⟩ := s
    obtain ⟨r, ⟨⟩, ps'⟩ := t
    have h : (⟨r, PUnit.unit, ps.map fun p => (f p.1, f p.2)⟩ : State.{u} []).Linked (f a) (f b) :=
      hy.pairs_eq ▸ hJ.linked _ _ e
    exact linked_of_map hs hl h
  surjective := hJ.surjective.comp hs

variable {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop} (hW : IsMergeBase D W)
include hW

omit hW in
/-- A cell of the class between merged states reduces. -/
theorem reduces_of_mem (hs : s.IsMerged) (ht : t.IsMerged) {z : s.value D ⟶ t.value D}
    (hz : W s t z) : Reduces D W z :=
  have hid : ∀ {m : State.{u} []}, m.IsMerged → IsMerging D m m id (𝟙 _) := fun hm =>
    ⟨.id _, hm, fun a b e => (show a = b from e) ▸ .refl _, fun a => ⟨a, rfl⟩⟩
  ⟨s, t, id, id, 𝟙 _, 𝟙 _, z, hid hs, hid ht, hz, by simp⟩

/-- A cell carried along forward composites to one which reduces does so, when that after it
meets every colour and identifies only linked ones. -/
theorem IsMergeBase.reduces_of_square {s' t' : State.{u} []} {z : s.value D ⟶ t.value D}
    {z' : s'.value D ⟶ t'.value D} (hz : Reduces D W z') {f : Fin s.count → Fin s'.count}
    {y : s.value D ⟶ s'.value D} (hy : Forward D s s' f y) {g : Fin t.count → Fin t'.count}
    {y' : t.value D ⟶ t'.value D} (hy' : Forward D t t' g y') (hs : Function.Surjective g)
    (hl : ∀ a b, g a = g b → t.Linked a b) (e : z ≫ y' = y ≫ z') : Reduces D W z := by
  obtain ⟨m, m', f₁, g₁, J, J', w, hJ, hJ', hw, e₁⟩ := hz
  obtain ⟨m₀, f₀, J₀, hJ₀⟩ := exists_isMerging D s
  obtain ⟨v, hv, e₀⟩ := hW.factor hJ₀ (hy.comp hJ.forward) hJ.merged
  refine ⟨m₀, m', f₀, g₁ ∘ g, J₀, y' ≫ J', v ≫ w, hJ₀, hy'.isMerging_comp hs hl hJ',
    hW.comp hv hw, ?_⟩
  rw [← Category.assoc, e, Category.assoc, e₁, ← Category.assoc, e₀, Category.assoc]

/-- A pull with inverse cells along a bijection of colours reduces when the push is forward. -/
theorem IsMergeBase.reduces_pullAt_of_bijective {T : TailMove D q r} (hT : T.IsInverse)
    (hb : Function.Bijective T.map.toFun) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps')
    (hf : Forward D (⟨q, PUnit.unit, ps⟩ : State.{u} []) ⟨r, PUnit.unit, ps'⟩ T.map.toFun
      (T.pushAt h h')) :
    Reduces D W (T.pullAt.{w, v, u₁, u} h h') :=
  hW.reduces_of_square (hW.reduces_forward (Forward.id _)) (Forward.id _) hf hb.2
    (fun _ _ e => hb.1 e ▸ .refl _)
    ((hT.pullAt_pushAt h h').trans (Category.comp_id _).symm)

end BordismPresentation.Push
