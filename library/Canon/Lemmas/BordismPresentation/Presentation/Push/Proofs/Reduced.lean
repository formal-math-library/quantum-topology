/-
Steps between states reduced to cells between merged states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# Steps reduced along forward moves

A forward move transposes, joins or adds colours and carries the pairs.  A merged state has all
its pairs at single colours, and each state has forward moves to a merged one which identify only
linked colours.  When forward moves to merged states are determined by their colours up to a
class of cells between merged states, each step reduces along them to such a cell, once the pulls
and the moves of pairs do, so that the steps between merged states lie in the class.

## Main definitions

* `Push.IsColourMove`, `Push.IsPairMove`: the two kinds of moves.
* `Push.Forward`: the composites of pushes along moves of colours, with their colours.
* `Push.IsMerging`, `Push.Reduces`: merging forward moves and the cells which reduce along them.
* `Push.IsMergeBase`, `Push.IsMergeClass`: what is asked of the class of cells.

## Main results

* `Push.exists_forward`: every function of colours has a forward move.
* `Push.IsMergeBase.factor`, `Push.IsMergeBase.reduces_comp`: cells reduce from any merging and
  compose.
* `Push.IsMergeClass.reduces`, `Push.IsMergeClass.mem_of_step`: the steps reduce.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The moves which transpose, join or add colours, also with further colours and pairs. -/
inductive IsColourMove : ∀ {q r : ℕ}, TailMove D q r → Prop
  /-- Two colours transposed. -/
  | transpose (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))) :
      IsColourMove (.transpose D q ps)
  /-- Two colours joined. -/
  | join (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))) : IsColourMove (.join D q ps)
  /-- A colour born. -/
  | birth (q : ℕ) (ps : List (Fin q × Fin q)) : IsColourMove (.birth D q ps)
  /-- A further colour. -/
  | behind {q r : ℕ} {T : TailMove D q r} : IsColourMove T → IsColourMove T.behind
  /-- A further pair. -/
  | cons {q r : ℕ} {T : TailMove D q r} (a b : Fin q) :
      IsColourMove T → IsColourMove (T.cons a b)

/-- The moves which insert a loop or reorder pairs, also with further colours and pairs. -/
inductive IsPairMove : ∀ {q r : ℕ}, TailMove D q r → Prop
  /-- A loop inserted. -/
  | loop {q : ℕ} (c : Fin q) (ps : List (Fin q × Fin q)) : IsPairMove (.loop D c ps)
  /-- Two pairs reordered. -/
  | reorder {q : ℕ} (a b c d : Fin q) (ps : List (Fin q × Fin q)) :
      IsPairMove (.reorder D a b c d ps)
  /-- A further colour. -/
  | behind {q r : ℕ} {T : TailMove D q r} : IsPairMove T → IsPairMove T.behind
  /-- A further pair. -/
  | cons {q r : ℕ} {T : TailMove D q r} (a b : Fin q) : IsPairMove T → IsPairMove (T.cons a b)

variable {D}

/-- Every generated move moves colours or pairs. -/
theorem IsTailMove.colour_or_pair {q r : ℕ} {T : TailMove D q r} (hT : IsTailMove D T) :
    IsColourMove D T ∨ IsPairMove D T := by
  induction hT with
  | transpose q ps => exact .inl (.transpose q ps)
  | join q ps => exact .inl (.join q ps)
  | birth q ps => exact .inl (.birth q ps)
  | loop c ps => exact .inr (.loop c ps)
  | reorder a b c d ps => exact .inr (.reorder a b c d ps)
  | behind _ ih => exact ih.imp .behind .behind
  | cons a b _ ih => exact ih.imp (.cons a b) (.cons a b)

/-- A move of colours carries each pair to the pair of the images. -/
theorem IsColourMove.target_eq {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T) :
    T.target = T.map.mapPairs T.source := by
  induction hT with
  | transpose | join | birth => rfl
  | behind _ ih =>
    simp only [TailMove.behind, ih, ColourMap.mapPairs, List.map_map]
    rfl
  | cons a b _ ih =>
    simp only [TailMove.cons, ih]
    rfl

/-- A move of colours is injective on them, or meets all and identifies only two. -/
theorem IsColourMove.injective_or_join {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T) :
    Function.Injective T.map.toFun ∨ (Function.Surjective T.map.toFun ∧
      ∀ {a b}, a ≠ b → T.map.toFun a = T.map.toFun b → ∀ c d,
        T.map.toFun c = T.map.toFun d → c = d ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a)) := by
  induction hT with
  | transpose q ps =>
    have h : ∀ x : Fin (q + 2), Forest.transposeFun q (Forest.transposeFun q x) = x := by
      intro x
      cases x using Fin.cases with
      | zero => rfl
      | succ x => cases x using Fin.cases <;> rfl
    exact .inl fun a b e => (h a).symm.trans ((congrArg (Forest.transposeFun q) e).trans (h b))
  | join q ps =>
    refine .inr ⟨fun c => ⟨c.succ, rfl⟩, ?_⟩
    have h : ∀ x y : Fin (q + 2), Forest.joinFun q x = Forest.joinFun q y →
        x = y ∨ (x = 0 ∧ y = Fin.succ 0) ∨ (x = Fin.succ 0 ∧ y = 0) := by
      intro x y e
      cases x using Fin.cases with
      | zero =>
        cases y using Fin.cases with
        | zero => exact .inl rfl
        | succ y => exact .inr (.inl ⟨rfl,
          congrArg Fin.succ (show (0 : Fin (q + 1)) = y from e).symm⟩)
      | succ x =>
        cases y using Fin.cases with
        | zero => exact .inr (.inr ⟨congrArg Fin.succ (show x = (0 : Fin (q + 1)) from e), rfl⟩)
        | succ y => exact .inl (congrArg Fin.succ (show x = y from e))
    intro a b hab e c d e'
    rcases h a b e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hab
    · exact h c d e'
    · exact (h c d e').imp_right Or.symm
  | birth q ps => exact .inl (Fin.succ_injective _)
  | @behind q r T _ ih =>
    have lift : ∀ x y, Forest.behindFun T.map.toFun x = Forest.behindFun T.map.toFun y →
        x = y ∨ ∃ x' y', x = x'.succ ∧ y = y'.succ ∧ T.map.toFun x' = T.map.toFun y' := by
      intro x y e
      cases x using Fin.cases with
      | zero =>
        cases y using Fin.cases with
        | zero => exact .inl rfl
        | succ y => exact absurd e.symm (Fin.succ_ne_zero _)
      | succ x =>
        cases y using Fin.cases with
        | zero => exact absurd e (Fin.succ_ne_zero _)
        | succ y => exact .inr ⟨x, y, rfl, rfl, Fin.succ_injective _ e⟩
    rcases ih with ih | ⟨ih, ih'⟩
    · refine .inl fun x y e => ?_
      rcases lift x y e with rfl | ⟨x', y', rfl, rfl, e'⟩
      · rfl
      · exact congrArg Fin.succ (ih e')
    · refine .inr ⟨fun y => ?_, ?_⟩
      · cases y using Fin.cases with
        | zero => exact ⟨0, rfl⟩
        | succ y =>
          obtain ⟨x, hx⟩ := ih y
          exact ⟨x.succ, congrArg Fin.succ hx⟩
      intro a b hab e c d e'
      rcases lift a b e with rfl | ⟨a', b', rfl, rfl, ea⟩
      · exact absurd rfl hab
      rcases lift c d e' with rfl | ⟨c', d', rfl, rfl, ec⟩
      · exact .inl rfl
      rcases ih' (fun h => hab (congrArg Fin.succ h)) ea c' d' ec with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl rfl, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)]
  | cons a b _ ih => exact ih

/-- A move of colours is one with the same colours at any pairs. -/
theorem IsColourMove.exists_source {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T)
    (h : T.source = []) : ∀ ps : List (Fin q × Fin q),
    ∃ T' : TailMove D q r, IsColourMove D T' ∧ T'.source = ps ∧ T'.map.toFun = T.map.toFun
  | [] => ⟨T, hT, h, rfl⟩
  | (a, b) :: ps => by
    obtain ⟨T', hT', hs, hf⟩ := hT.exists_source h ps
    exact ⟨T'.cons a b, hT'.cons a b, congrArg _ hs, hf⟩

variable (D)

/-- The composites of pushes along moves of colours, with their functions of colours. -/
inductive Forward : ∀ (s t : State.{u} []), (Fin s.count → Fin t.count) →
    (s.value D ⟶ t.value D) → Prop
  /-- An identity. -/
  | id (s : State.{u} []) : Forward s s _root_.id (𝟙 _)
  /-- A further push. -/
  | append {s : State.{u} []} {q r : ℕ} {T : TailMove D q r} {f : Fin s.count → Fin q}
      {y : s.value D ⟶ (⟨q, PUnit.unit, T.source⟩ : State.{u} []).value D} :
      Forward s ⟨q, PUnit.unit, T.source⟩ f y → IsColourMove D T →
        Forward s ⟨r, PUnit.unit, T.target⟩ (T.map.toFun ∘ f)
          (y ≫ T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit)

variable {D} {r s t : State.{u} []}

/-- A push along a move of colours is forward. -/
theorem IsColourMove.forward {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T) :
    Forward D (⟨q, PUnit.unit, T.source⟩ : State.{u} []) ⟨r, PUnit.unit, T.target⟩
      T.map.toFun
      (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit) :=
  (congrArg (Forward D _ _ _) (Category.id_comp _)).mp ((Forward.id _).append hT)

/-- Forward composites compose. -/
theorem Forward.comp {f : Fin r.count → Fin s.count} {g : Fin s.count → Fin t.count}
    {y : r.value D ⟶ s.value D} {z : s.value D ⟶ t.value D} (hy : Forward D r s f y)
    (hz : Forward D s t g z) : Forward D r t (g ∘ f) (y ≫ z) := by
  induction hz with
  | id => simpa using hy
  | append _ hT ih => exact (congrArg (Forward D _ _ _) (Category.assoc _ _ _)).mp (ih.append hT)

/-- The pairs after a forward composite are the images of those before. -/
theorem Forward.pairs_eq {f : Fin s.count → Fin t.count} {z : s.value D ⟶ t.value D}
    (hz : Forward D s t f z) : t.pairs = s.pairs.map fun p => (f p.1, f p.2) := by
  induction hz with
  | id => simp
  | @append _ _ T f _ _ hT ih =>
    change T.target = _
    rw [hT.target_eq, ColourMap.mapPairs, show T.source = _ from ih, List.map_map]
    rfl

/-- A forward composite to equal pairs. -/
theorem Forward.exists_congr {k : ℕ} {ps ps' : List (Fin k × Fin k)} {f : Fin s.count → Fin k}
    {z : s.value D ⟶ (⟨k, PUnit.unit, ps⟩ : State.{u} []).value D}
    (hz : Forward D s ⟨k, PUnit.unit, ps⟩ f z) (e : ps = ps') :
    ∃ z', Forward D s ⟨k, PUnit.unit, ps'⟩ f z' :=
  e ▸ ⟨z, hz⟩

/-- A forward composite has equal functions. -/
theorem Forward.congr_fun {f g : Fin s.count → Fin t.count} {z : s.value D ⟶ t.value D}
    (hz : Forward D s t f z) (e : f = g) : Forward D s t g z :=
  e ▸ hz

variable (D)

/-- A function of colours with a forward composite from every list of pairs. -/
def HasForward {q k : ℕ} (f : Fin q → Fin k) : Prop :=
  ∀ ps : List (Fin q × Fin q), ∃ z, Forward D (⟨q, PUnit.unit, ps⟩ : State.{u} [])
    ⟨k, PUnit.unit, ps.map fun p => (f p.1, f p.2)⟩ f z

variable {D}

/-- The identity has forward composites. -/
theorem hasForward_id (q : ℕ) : HasForward.{w, v, u₁, u} D (id : Fin q → Fin q) := fun ps =>
  (Forward.id (⟨q, PUnit.unit, ps⟩ : State.{u} [])).exists_congr (List.map_id' ps).symm

/-- Composites of functions with forward composites have them. -/
theorem HasForward.comp {q k l : ℕ} {f : Fin q → Fin k} {g : Fin k → Fin l}
    (hg : HasForward.{w, v, u₁, u} D g) (hf : HasForward.{w, v, u₁, u} D f) :
    HasForward.{w, v, u₁, u} D (g ∘ f) := fun ps => by
  obtain ⟨y, hy⟩ := hf ps
  obtain ⟨z, hz⟩ := hg (ps.map fun p => (f p.1, f p.2))
  exact (hy.comp hz).exists_congr List.map_map

/-- The functions of moves of colours without pairs have forward composites. -/
theorem IsColourMove.hasForward {q k : ℕ} {T : TailMove D q k} (hT : IsColourMove D T)
    (h : T.source = []) : HasForward.{w, v, u₁, u} D T.map.toFun := fun ps => by
  obtain ⟨T', hT', rfl, hf⟩ := hT.exists_source h ps
  exact (hT'.forward.congr_fun hf).exists_congr
    (hT'.target_eq.trans (by simp only [ColourMap.mapPairs, hf]))

variable (D)

/-- The functions composed of those of moves of colours without pairs. -/
inductive IsMoveFun : ∀ {q k : ℕ}, (Fin q → Fin k) → Prop
  /-- An identity. -/
  | id (q : ℕ) : IsMoveFun (_root_.id : Fin q → Fin q)
  /-- The function of a move. -/
  | move {q k : ℕ} {T : TailMove D q k} :
      IsColourMove D T → T.source = [] → IsMoveFun T.map.toFun
  /-- A composite. -/
  | comp {q k l : ℕ} {f : Fin q → Fin k} {g : Fin k → Fin l} :
      IsMoveFun f → IsMoveFun g → IsMoveFun (g ∘ f)

variable {D}

/-- These functions are closed under a further colour. -/
theorem IsMoveFun.behind {q k : ℕ} {f : Fin q → Fin k} (hf : IsMoveFun D f) :
    IsMoveFun D (Forest.behindFun f) := by
  induction hf with
  | id q =>
    convert IsMoveFun.id (D := D) (q + 1)
    funext i
    cases i using Fin.cases <;> rfl
  | @move q k T hT h =>
    exact IsMoveFun.move hT.behind (by simp [TailMove.behind, h])
  | @comp q k l f g _ _ ihf ihg =>
    convert ihf.comp ihg
    funext i
    cases i using Fin.cases <;> rfl

/-- Every function of colours is composed of those of moves. -/
theorem isMoveFun : ∀ {q k : ℕ} (f : Fin q → Fin k), IsMoveFun D f
  | 0, 0, f => by
    convert IsMoveFun.id (D := D) 0
  | 0, k + 1, f => by
    convert (isMoveFun (Fin.elim0 : Fin 0 → Fin k)).comp
      (IsMoveFun.move (IsColourMove.birth (D := D) k []) rfl)
  | q + 1, k, f => by
    have onto : ∀ {n : ℕ} (a : Fin n),
        IsMoveFun D (Fin.cases a _root_.id : Fin (n + 1) → Fin n) := by
      intro n
      induction n with
      | zero => exact fun a => a.elim0
      | succ n ih =>
        intro a
        cases a using Fin.cases with
        | zero => exact IsMoveFun.move (IsColourMove.join (D := D) n []) rfl
        | succ a =>
          convert (IsMoveFun.move (IsColourMove.transpose (D := D) n []) rfl).comp (ih a).behind
          rename_i i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases <;> rfl
    convert (isMoveFun (f ∘ Fin.succ)).behind.comp (onto (f 0))
    funext i
    cases i using Fin.cases <;> rfl

/-- **Every function of colours has forward composites from all pairs.** -/
theorem exists_forward {q k : ℕ} (f : Fin q → Fin k) : HasForward.{w, v, u₁, u} D f := by
  induction isMoveFun (D := D) f with
  | id q => exact hasForward_id q
  | move hT h => exact hT.hasForward h
  | comp _ _ ihf ihg => exact ihg.comp ihf

variable (D)

/-- All pairs are loops. -/
def State.IsMerged (s : State.{u} []) : Prop :=
  ∀ p ∈ s.pairs, p.1 = p.2

/-- Two colours joined by a sequence of pairs. -/
def State.Linked (s : State.{u} []) : Fin s.count → Fin s.count → Prop :=
  Relation.EqvGen fun a b => (a, b) ∈ s.pairs

/-- A forward composite to a merged state which identifies only linked colours. -/
structure IsMerging (s m : State.{u} []) (f : Fin s.count → Fin m.count)
    (J : s.value D ⟶ m.value D) : Prop where
  /-- It is forward. -/
  forward : Forward D s m f J
  /-- Its target is merged. -/
  merged : m.IsMerged
  /-- It identifies only linked colours. -/
  linked : ∀ a b, f a = f b → s.Linked a b
  /-- It meets every colour. -/
  surjective : Function.Surjective f

/-- A cell which reduces along mergings to a cell of the class. -/
def Reduces (W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop)
    {s t : State.{u} []} (z : s.value D ⟶ t.value D) : Prop :=
  ∃ (m m' : State.{u} []) (f : Fin s.count → Fin m.count) (g : Fin t.count → Fin m'.count)
    (J : s.value D ⟶ m.value D) (J' : t.value D ⟶ m'.value D)
    (w : m.value D ⟶ m'.value D),
    IsMerging D s m f J ∧ IsMerging D t m' g J' ∧ W m m' w ∧ z ≫ J' = J ≫ w

/-- What is asked of a class of cells between merged states for cells to reduce to it along
forward moves. -/
structure IsMergeBase (W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop) : Prop where
  /-- It is closed under composition. -/
  comp : ∀ {r s t : State.{u} []} {y : r.value D ⟶ s.value D} {z : s.value D ⟶ t.value D},
    W r s y → W s t z → W r t (y ≫ z)
  /-- It has the forward composites between merged states. -/
  forward : ∀ {m m' : State.{u} []} {f : Fin m.count → Fin m'.count}
    {z : m.value D ⟶ m'.value D}, m.IsMerged → Forward D m m' f z → W m m' z
  /-- Forward composites to merged states are determined by their colours up to the class. -/
  unique : ∀ {s m : State.{u} []} {f : Fin s.count → Fin m.count}
    {y z : s.value D ⟶ m.value D}, Forward D s m f y → Forward D s m f z → m.IsMerged →
      ∃ w, W m m w ∧ z = y ≫ w

/-- What is asked of a class of cells between merged states for all steps to reduce to it. -/
structure IsMergeClass (W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop) : Prop
    extends IsMergeBase D W where
  /-- A linked join and its split back reduce. -/
  split : ∀ {q r : ℕ} {T : TailMove D q r}, IsColourMove D T →
    (∃ a b, a ≠ b ∧ T.map.toFun a = T.map.toFun b ∧
      (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b) →
    Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit ≫
      T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit)
  /-- A pull which identifies no linked colours reduces. -/
  cut : ∀ {q r : ℕ} {T : TailMove D q r}, IsColourMove D T →
    (∀ a b, T.map.toFun a = T.map.toFun b →
      (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b → a = b) →
    Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit)
  /-- A push along a move of pairs reduces. -/
  pairPush : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
    Reduces D W (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit)
  /-- A pull along a move of pairs reduces. -/
  pairPull : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
    Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit)
  /-- A planar loop reduces. -/
  planar : ∀ {s : State.{u} []} {z : s.value D ⟶ s.value D}, IsPlanar D s z → Reduces D W z

variable {D}

/-- Forward composites carry linked colours to linked colours, so to equal ones when merged. -/
theorem Forward.eq_of_linked {f : Fin s.count → Fin t.count} {z : s.value D ⟶ t.value D}
    (hz : Forward D s t f z) (ht : t.IsMerged) {a b : Fin s.count} (h : s.Linked a b) :
    f a = f b := by
  induction h with
  | rel a b h =>
    refine ht (f a, f b) ?_
    rw [hz.pairs_eq]
    exact List.mem_map.2 ⟨(a, b), h, rfl⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (D) in
/-- Every state has a merging. -/
theorem exists_isMerging (s : State.{u} []) : ∃ m f J, IsMerging D s m f J := by
  classical
  obtain ⟨q, ⟨⟩, ps⟩ := s
  let s : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  let S : Setoid (Fin s.count) := ⟨s.Linked, Relation.EqvGen.is_equivalence _⟩
  let e := Fintype.equivFin (Quotient S)
  let f : Fin s.count → Fin (Fintype.card (Quotient S)) := fun a => e (Quotient.mk S a)
  obtain ⟨z, hz⟩ := exists_forward (D := D) f s.pairs
  refine ⟨_, f, z, hz, ?_, fun a b h => Quotient.exact (e.injective h),
    e.surjective.comp Quotient.mk_surjective⟩
  intro p hp
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hp
  exact congrArg e (Quotient.sound (Relation.EqvGen.rel _ _ hab))

variable {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop}

section Base

variable (hW : IsMergeBase D W)
include hW

/-- A forward composite to a merged state passes through each merging. -/
theorem IsMergeBase.factor {m m' : State.{u} []} {f : Fin s.count → Fin m.count}
    {f' : Fin s.count → Fin m'.count} {J : s.value D ⟶ m.value D} {z : s.value D ⟶ m'.value D}
    (hJ : IsMerging D s m f J) (hz : Forward D s m' f' z) (hm : m'.IsMerged) :
    ∃ w, W m m' w ∧ z = J ≫ w := by
  choose g hg using hJ.surjective
  have e : f' = (f' ∘ g) ∘ f := funext fun a =>
    hz.eq_of_linked hm (hJ.linked _ _ (hg (f a)).symm)
  obtain ⟨k, ⟨⟩, ps⟩ := m'
  obtain ⟨P, hP⟩ := exists_forward (D := D) (f' ∘ g) m.pairs
  have hps : m.pairs.map (fun p => ((f' ∘ g) p.1, (f' ∘ g) p.2)) = ps := by
    rw [hJ.forward.pairs_eq, List.map_map]
    refine (hz.pairs_eq.trans (List.map_congr_left fun p _ => ?_)).symm
    exact Prod.ext (congrFun e p.1) (congrFun e p.2)
  obtain ⟨P, hP⟩ := hP.exists_congr hps
  obtain ⟨w, hw, rfl⟩ := hW.unique (hJ.forward.comp hP) (hz.congr_fun e) hm
  exact ⟨P ≫ w, hW.comp (hW.forward hJ.merged hP) hw, Category.assoc _ _ _⟩

/-- A cell which reduces does so from any merging. -/
theorem IsMergeBase.reduce_from {z : s.value D ⟶ t.value D} (hz : Reduces D W z)
    {m : State.{u} []} {f : Fin s.count → Fin m.count} {J : s.value D ⟶ m.value D}
    (hJ : IsMerging D s m f J) : ∃ m' g J' w, IsMerging D t m' g J' ∧ W m m' w ∧
      z ≫ J' = J ≫ w := by
  obtain ⟨m₁, m', f₁, g, J₁, J', w, h₁, h', hw, e⟩ := hz
  obtain ⟨v, hv, rfl⟩ := hW.factor hJ h₁.forward h₁.merged
  exact ⟨m', g, J', v ≫ w, h', hW.comp hv hw, by simpa using e⟩

/-- Cells which reduce compose. -/
theorem IsMergeBase.reduces_comp {y : r.value D ⟶ s.value D} {z : s.value D ⟶ t.value D}
    (hy : Reduces D W y) (hz : Reduces D W z) : Reduces D W (y ≫ z) := by
  obtain ⟨m, m', f, g, J, J', w, hJ, hJ', hw, e⟩ := hy
  obtain ⟨m'', g', J'', w', hJ'', hw', e'⟩ := hW.reduce_from hz hJ'
  exact ⟨m, m'', f, g', J, J'', w ≫ w', hJ, hJ'', hW.comp hw hw', by
    rw [Category.assoc, e', ← Category.assoc, e, Category.assoc]⟩

/-- A forward composite reduces. -/
theorem IsMergeBase.reduces_forward {f : Fin s.count → Fin t.count} {z : s.value D ⟶ t.value D}
    (hz : Forward D s t f z) : Reduces D W z := by
  obtain ⟨m, f₀, J, hJ⟩ := exists_isMerging D s
  obtain ⟨m', g, J', hJ'⟩ := exists_isMerging D t
  obtain ⟨w, hw, e⟩ := hW.factor hJ (hz.comp hJ'.forward) hJ'.merged
  exact ⟨m, m', f₀, g, J, J', w, hJ, hJ', hw, e⟩

end Base

variable (hW : IsMergeClass D W)
include hW

/-- A pull along a move of colours reduces. -/
theorem IsMergeClass.reduces_pull {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T) :
    Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit) := by
  by_cases h : ∃ a b, a ≠ b ∧ T.map.toFun a = T.map.toFun b ∧
      (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b
  swap
  · exact hW.cut hT fun a b e hab => by_contra fun ne => h ⟨a, b, ne, e, hab⟩
  obtain ⟨m, f, J, hJ⟩ := exists_isMerging D (⟨r, PUnit.unit, T.target⟩ : State.{u} [])
  obtain ⟨m', g, J', w, hJ', hw, e⟩ := hW.reduce_from (hW.split hT h) hJ
  obtain ⟨a₀, b₀, hab, ec, hlink⟩ := h
  rcases hT.injective_or_join with hi | ⟨hs, hu⟩
  · exact absurd (hi ec) hab
  have hfib : ∀ a b, T.map.toFun a = T.map.toFun b →
      (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b := fun a b e' => by
    rcases hu hab ec a b e' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .refl _
    · exact hlink
    · exact .symm _ _ hlink
  have lift : ∀ x y, (⟨r, PUnit.unit, T.target⟩ : State.{u} []).Linked x y → ∀ a b,
      T.map.toFun a = x → T.map.toFun b = y →
        (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      intro a b ha hb
      simp only [hT.target_eq, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨⟨a', b'⟩, hp, rfl, rfl⟩ := h
      exact .trans _ _ _ (hfib a a' ha) (.trans _ _ _ (.rel _ _ hp) (hfib b' b hb.symm))
    | refl x => exact fun a b ha hb => hfib a b (ha.trans hb.symm)
    | symm _ _ _ ih => exact fun a b ha hb => .symm _ _ (ih b a hb ha)
    | trans x y z _ _ ih ih' =>
      intro a b ha hb
      obtain ⟨c, hc⟩ := hs y
      exact .trans _ _ _ (ih a c ha hc) (ih' c b hc hb)
  refine ⟨m, m', f, g ∘ T.map.toFun, J,
    T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ≫ J', w, hJ,
    ⟨hT.forward.comp hJ'.forward, hJ'.merged,
      fun a b e' => lift _ _ (hJ'.linked _ _ e') a b rfl rfl, hJ'.surjective.comp hs⟩, hw, ?_⟩
  rw [← Category.assoc]
  exact e

/-- **Every step without letters reduces.** -/
theorem IsMergeClass.reduces {z : s.value D ⟶ t.value D} (hz : Step D s t z) :
    Reduces D W z := by
  have key : ∀ {L : List PUnit.{u + 1}} {s t : State L} {z : s.value D ⟶ t.value D},
      Step D s t z → ∀ hL : L = [], match L, hL, s, t, z with
        | _, rfl, _, _, z => Reduces D W z := by
    intro L s t z hz
    induction hz with
    | id s =>
      rintro rfl
      exact hW.reduces_forward (.id s)
    | comp _ _ ih ih' =>
      rintro rfl
      exact hW.reduces_comp (ih rfl) (ih' rfl)
    | push c hT =>
      rintro rfl
      rcases hT.colour_or_pair with hT | hT
      · exact hW.reduces_forward hT.forward
      · exact hW.pairPush hT
    | pull c hT =>
      rintro rfl
      rcases hT.colour_or_pair with hT | hT
      · exact hW.reduces_pull hT
      · exact hW.pairPull hT
    | planar hz =>
      rintro rfl
      exact hW.planar hz
  exact key hz rfl

/-- **A step between merged states lies in the class.** -/
theorem IsMergeClass.mem_of_step (hs : s.IsMerged) (ht : t.IsMerged)
    {z : s.value D ⟶ t.value D} (hz : Step D s t z) : W s t z := by
  have hid : ∀ {m : State.{u} []}, m.IsMerged → IsMerging D m m id (𝟙 _) := fun hm =>
    ⟨.id _, hm, fun a b e => (show a = b from e) ▸ .refl _, fun a => ⟨a, rfl⟩⟩
  obtain ⟨m, g, J, w, hJ, hw, e⟩ := hW.reduce_from (hW.reduces hz) (hid hs)
  obtain ⟨v, hv, ev⟩ := hW.factor hJ (Forward.id t) ht
  have key : z = w ≫ v := by
    rw [← Category.comp_id z, ev, ← Category.assoc, e, Category.id_comp]
  exact key ▸ hW.comp hw hv

end BordismPresentation.Push
