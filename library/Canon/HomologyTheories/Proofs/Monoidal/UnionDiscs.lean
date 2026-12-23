/-
Open disks in disjoint unions of manifolds.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.UnionDiscs
import Canon.HomologyTheories.Proofs.Model.Category
import Canon.HomologyTheories.Proofs.Monoidal.ClopenPieces
import Canon.HomologyTheories.Proofs.Monoidal.DiscPoset

/-!
# Open disks in disjoint unions of manifolds

The preimage of an open disk along an embedding with open and closed image is an open disk, and
in a finite disjoint union of manifolds the open disks are the families of open disks of the
summands.  So for the push of a family along a map of pointed finite sets the open disks of the
target, with open disks of the discarded members, index families of disks over both ends and are
cofinal in both.

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Section 3.

## Main definitions and results

* `HomologyTheories.discPreimage`
* `HomologyTheories.PushDiscs`, `HomologyTheories.sourceDiscs`, `HomologyTheories.targetDiscs`
* `HomologyTheories.isCofinal_sourceDiscs`, `HomologyTheories.isCofinal_targetDiscs`
-/

universe u

open CategoryTheory Simplicial Opposite Limits Set TopologicalSpace Topology
open InfinityCat InfinityCat.OperadicNerve
open CategoryTheory (nerveMap)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The preimage of open disks along an embedding with open and closed image. -/
def discPreimage {A B : MfldCat.{u} n} (f : A ⟶ B) (hf : IsClopen (range f.1)) :
    DiscOpens B →o DiscOpens A where
  toFun V := ⟨⟨Opens.comap f.1 V.down.1,
    exists_homeomorph_preimage_fin_prod f.2 hf V.down.2⟩⟩
  monotone' _ _ h := Opens.comap_mono _ h

section Push

variable (X : Fam (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) {l : ℕ}
  (α : Fin X.1 → Option (Fin l)) (Y : Fin l → MfldCat.{u} n)
  (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
  (hY : ∀ j, InfinityCat.IsDisjointUnion (MfldCat.forget.{u} n)
    (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (inc j))

/-- Open disks of the target of a push and of the discarded members. -/
@[ext]
structure PushDiscs : Type (u + 1) where
  /-- The open disks of the members of the target. -/
  target : ∀ j, DiscOpens (Y j)
  /-- The open disks of the discarded members. -/
  discarded : ∀ i : {i : Fin X.1 // α i = none}, DiscOpens (X.2 i)

/-- Families of open disks are ordered member by member. -/
instance : Preorder (PushDiscs X α Y) :=
  Preorder.lift fun t => (t.target, t.discarded)

include hY in
/-- A point of a member of the target lies in one of its summands. -/
theorem exists_inc_eq {j : Fin l} (z : Y j) :
    ∃ (i : {i : Fin X.1 // α i = some j}) (x : X.2 i.1), (inc j i).1 x = z := by
  obtain ⟨i, x, hx⟩ := mem_iUnion.1 ((hY j).2.2.1.ge (mem_univ z))
  exact ⟨i, x, hx⟩

include hY in
/-- A point of a member of the target lies in one summand only. -/
theorem eq_of_inc_eq {j : Fin l} {i i' : {i : Fin X.1 // α i = some j}} {x : X.2 i.1}
    {x' : X.2 i'.1} (h : (inc j i).1 x = (inc j i').1 x') : i = i' := by
  by_contra hne
  exact disjoint_left.1 ((hY j).2.1 hne) ⟨x, rfl⟩ ⟨x', h.symm⟩

include hY in
/-- The image of a summand is open and closed. -/
theorem isClopen_range_inc (j : Fin l) (i : {i : Fin X.1 // α i = some j}) :
    IsClopen (range (inc j i).1) := by
  refine ⟨⟨?_⟩, (MfldCat.Hom.isOpenEmbedding _).isOpen_range⟩
  have h : (range (inc j i).1)ᶜ = ⋃ p : {p // p ≠ i}, range (inc j p.1).1 := by
    refine Set.ext fun z => ⟨fun hz => ?_, fun hz h => ?_⟩
    · obtain ⟨p, x, hp⟩ := exists_inc_eq X α Y inc hY z
      exact mem_iUnion.2 ⟨⟨p, fun e => hz (e ▸ ⟨x, hp⟩)⟩, x, hp⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hz
      exact disjoint_left.1 ((hY j).2.1 p.2) hp h
  exact h ▸ isOpen_iUnion fun p => (MfldCat.Hom.isOpenEmbedding _).isOpen_range

/-- The open disks of a member of the source given by those of the target. -/
def sourceDiscs (i : Fin X.1) : PushDiscs X α Y →o DiscOpens (X.2 i) :=
  match h : α i with
  | none => ⟨fun t => t.discarded ⟨i, h⟩, fun _ _ ht => ht.2 ⟨i, h⟩⟩
  | some j => (discPreimage (inc j ⟨i, h⟩) (isClopen_range_inc X α Y inc hY j ⟨i, h⟩)).comp
      ⟨fun t => t.target j, fun _ _ ht => ht.1 j⟩

/-- The open disks of a discarded member are given as such. -/
theorem sourceDiscs_of_eq_none {i : Fin X.1} (h : α i = none) (t : PushDiscs X α Y) :
    sourceDiscs X α Y inc hY i t = t.discarded ⟨i, h⟩ := by
  unfold sourceDiscs
  split
  · rfl
  · next j hj => exact absurd (h.symm.trans hj) (by simp)

/-- The open disks of a kept member are the preimages of those of the target. -/
theorem sourceDiscs_of_eq_some {i : Fin X.1} {j : Fin l} (h : α i = some j)
    (t : PushDiscs X α Y) :
    sourceDiscs X α Y inc hY i t =
      discPreimage (inc j ⟨i, h⟩) (isClopen_range_inc X α Y inc hY j ⟨i, h⟩) (t.target j) := by
  unfold sourceDiscs
  split
  · next hn => exact absurd (hn.symm.trans h) (by simp)
  · next j' hj' =>
    obtain rfl : j' = j := Option.some_injective _ (hj'.symm.trans h)
    rfl

/-- The open disks of a member of the target. -/
def targetDiscs (j : Fin l) : PushDiscs X α Y →o DiscOpens (Y j) :=
  ⟨fun t => t.target j, fun _ _ ht => ht.1 j⟩

include hY in
/-- Every family of open disks of the summands is the family of preimages of an open disk. -/
theorem exists_discOpens_preimage_eq (j : Fin l)
    (p : ∀ i : {i : Fin X.1 // α i = some j}, DiscOpens (X.2 i.1)) :
    ∃ V : DiscOpens (Y j),
      ∀ i, (inc j i).1 ⁻¹' (V.down.1 : Set (Y j)) = ((p i).down.1 : Set (X.2 i.1)) := by
  have hd : Pairwise fun i i' => Disjoint (range (inc j i).1) (range (inc j i').1) := (hY j).2.1
  refine ⟨⟨⟨⟨⋃ i, (inc j i).1 '' ((p i).down.1 : Set (X.2 i.1)), isOpen_iUnion fun i =>
    (MfldCat.Hom.isOpenEmbedding _).isOpenMap _ (p i).down.1.isOpen⟩,
      exists_homeomorph_iUnion_fin_prod (fun i => MfldCat.Hom.isOpenEmbedding _) hd
        (fun i => (p i).down.1.isOpen) fun i => (p i).down.2⟩⟩, fun i => Set.ext fun x => ?_⟩
  refine ⟨fun hx => ?_, fun hx => mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩
  obtain ⟨i', x', hx', he⟩ := mem_iUnion.1 hx
  obtain rfl : i' = i := eq_of_inc_eq X α Y inc hY he
  exact (inc j _).2.injective he ▸ hx'

include hY in
/-- The open disks of the target with those of the discarded members are the families of open
disks of the source. -/
theorem isCofinal_sourceDiscs : SSet.IsCofinal
    (Pi.lift fun i => nerveMap (sourceDiscs X α Y inc hY i).monotone.functor) := by
  have hle : ∀ a b, (∀ i, sourceDiscs X α Y inc hY i a ≤ sourceDiscs X α Y inc hY i b) →
      a ≤ b := by
    refine fun a b h => ⟨fun j z hz => ?_, fun i => ?_⟩
    · obtain ⟨i, x, rfl⟩ := exists_inc_eq X α Y inc hY z
      have hi := h i.1
      rw [sourceDiscs_of_eq_some X α Y inc hY i.2, sourceDiscs_of_eq_some X α Y inc hY i.2] at hi
      exact hi hz
    · have hi := h i.1
      rwa [sourceDiscs_of_eq_none X α Y inc hY i.2, sourceDiscs_of_eq_none X α Y inc hY i.2] at hi
  have hanti : ∀ {M : MfldCat.{u} n} {V W : DiscOpens M}, V ≤ W → W ≤ V → V = W :=
    fun h h' => ULift.ext _ _ (Subtype.ext (le_antisymm h h'))
  have := SSet.isIso_pi_lift_nerveMap (sourceDiscs X α Y inc hY) hle
    (fun a b h => by
      have h₁ := hle a b fun i => (h i).le
      have h₂ := hle b a fun i => (h i).ge
      exact PushDiscs.ext (funext fun j => hanti (h₁.1 j) (h₂.1 j))
        (funext fun i => hanti (h₁.2 i) (h₂.2 i))) fun p => ?_
  · exact SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)
  choose V hV using fun j => exists_discOpens_preimage_eq X α Y inc hY j fun i => p i.1
  refine ⟨⟨V, fun i => p i.1⟩, fun i => ?_⟩
  rcases h : α i with _ | j
  · exact sourceDiscs_of_eq_none X α Y inc hY h _
  · rw [sourceDiscs_of_eq_some X α Y inc hY h]
    exact ULift.ext _ _ (Subtype.ext (Opens.ext (hV j ⟨i, h⟩)))

/-- The open disks of the target with those of the discarded members are cofinal in those of
the target. -/
theorem isCofinal_targetDiscs : SSet.IsCofinal
    (Pi.lift fun j => nerveMap (targetDiscs X α Y j).monotone.functor) := by
  let e : ∀ j, (∀ j, DiscOpens (Y j)) →o DiscOpens (Y j) :=
    fun j => ⟨fun A => A j, fun _ _ h => h j⟩
  have hiso' := SSet.isIso_pi_lift_nerveMap e (fun a b h => h) (fun a b h => funext h)
    fun p => ⟨p, fun _ => rfl⟩
  let b : ∀ M : MfldCat.{u} n, DiscOpens M := fun M => ⟨⟨⊥, 0, ⟨by
    have : IsEmpty ((⊥ : Opens M) : Set M) := ⟨fun x => x.2⟩
    exact Homeomorph.empty⟩⟩⟩
  let : OrderBot (∀ i : {i : Fin X.1 // α i = none}, DiscOpens (X.2 i)) :=
    { bot := fun i => b (X.2 i.1)
      bot_le := fun V i => (bot_le : (⊥ : Opens (X.2 i.1)) ≤ (V i).down.1) }
  let p : PushDiscs X α Y →o ∀ j, DiscOpens (Y j) := ⟨fun t => t.target, fun _ _ h => h.1⟩
  let r : PushDiscs X α Y →o ∀ i : {i : Fin X.1 // α i = none}, DiscOpens (X.2 i) :=
    ⟨fun t => t.discarded, fun _ _ h => h.2⟩
  have hiso : ∀ {A B : SSet.{u + 1}} (g : A ⟶ B) (_ : IsIso g), SSet.IsCofinal g := fun g _ =>
    SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso g)
  have h := (SSet.isCofinal_nerveMap_of_orderBot_factor p r (fun _ _ h h' => ⟨h, h'⟩)
    (fun _ _ h h' => PushDiscs.ext h h') fun a b => ⟨⟨a, b⟩, rfl, rfl⟩).comp
      (hiso _ hiso')
  refine (congrArg SSet.IsCofinal (Pi.hom_ext _ _ fun j => ?_)).mp h
  rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun c =>
    SSet.preorderChain_ext fun _ => rfl

end Push

end HomologyTheories
