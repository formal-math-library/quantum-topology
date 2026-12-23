import Canon.CobordismLow.Structured.Proofs.Local.Faces
import Canon.CobordismProgram.Chains.Proofs.Cells
import Canon.CobordismProgram.Chains.Proofs.Slots

/-!
# Walks read at cut slabs

A walk with a slab chosen at each cut is a chain wherever all the slabs chosen are outer.  So it
gives a map to the chains from the faces of its index on whose levels each of their cuts is
outer: a cell of the shape of a configuration rather than of a box.

## Main definitions

* `CobordismProgram.Chains.Cut K`: the category of walks between any slabs.
* `CobordismProgram.Chains.validFaces F`: the faces on which the cuts of `F` are outer.
* `CobordismProgram.Chains.cutImage`, `cutElement`, `cutHom`: the chains read on the faces.

## Main results

* `CobordismProgram.Chains.hasMem_cutElement_iff`: when an image lies in a class.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists

namespace CobordismProgram.Chains

variable {k k' k'' K m : ℕ}

/-- A slab, at which a cut sees a walk. -/
@[ext]
structure Cut (K : ℕ) where
  /-- The slab. -/
  slab : ℕ

/-- Walks between slabs, read backwards, compose. -/
instance : Category (Cut K) where
  Hom a b := {l : List (Crossing K Unit) // Walk b.slab l a.slab}
  id _ := ⟨[], rfl⟩
  comp f g := ⟨g.1 ++ f.1, walk_append.2 ⟨_, g.2, f.2⟩⟩
  id_comp f := Subtype.ext (List.append_nil f.1)
  comp_id f := Subtype.ext (List.nil_append f.1)
  assoc f g h := Subtype.ext (List.append_assoc h.1 g.1 f.1).symm

/-- The crossings of an identity. -/
@[simp]
theorem Cut.val_id (a : Cut K) : (𝟙 a : a ⟶ a).1 = [] :=
  rfl

/-- The crossings of a composite. -/
@[simp]
theorem Cut.val_comp {a b c : Cut K} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = g.1 ++ f.1 :=
  rfl

/-- The side of a slab which is outer for new levels. -/
def outerSide (θ : Fin (k' + 1) →o Fin (k + 1)) (s : ℕ) : Walks k' :=
  ⟨decide (slabMap θ s = k' + 1)⟩

/-- The slab of the side is the slab. -/
theorem slab_outerSide {θ : Fin (k' + 1) →o Fin (k + 1)} {s : ℕ} (h : IsEnd k' (slabMap θ s)) :
    (outerSide θ s).slab = slabMap θ s := by
  rcases h with h | h <;> simp [outerSide, Walks.slab, h]

/-- A slab is outer for new levels when none of them is on either side of it. -/
theorem isEnd_slabMap_iff (θ : Fin (k' + 1) →o Fin (k + 1)) (s : ℕ) :
    IsEnd k' (slabMap θ s) ↔ (∀ j, (θ j : ℕ) < s) ∨ ∀ j, s ≤ (θ j : ℕ) := by
  have hle := slabMap_le θ s
  constructor
  · rintro (h | h)
    · exact Or.inr fun j ↦ not_lt.1 fun hj ↦ by
        have := (lt_slabMap_iff θ s j).2 hj
        omega
    · exact Or.inl fun j ↦ (lt_slabMap_iff θ s j).1 (by have := j.isLt; omega)
  · rintro (h | h)
    · refine Or.inr (le_antisymm hle ?_)
      have := (lt_slabMap_iff θ s (Fin.last k')).2 (h _)
      rw [Fin.val_last] at this
      omega
    · refine Or.inl (Nat.eq_zero_of_not_pos fun hpos ↦ ?_)
      have := (lt_slabMap_iff θ s 0).1 hpos
      have := h 0
      omega

variable {q : Fin 2 → SimplexCategory} {p p' : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A walk with a slab at each cut of a multi-index. -/
abbrev CutChain (q : Fin 2 → SimplexCategory) : Type :=
  ComposableArrows (Cut (q 1).len) (q 0).len

/-- The cuts of a walk kept by a map are outer for its levels. -/
def IsOuterAt (F : CutChain q) (g : op q ⟶ p) : Prop :=
  ∀ i, IsEnd (p.unop 1).len (slabMap (levels (g.unop 1)) (F.obj ((g.unop 0).toOrderHom i)).slab)

/-- The chain read along a map which keeps only outer cuts. -/
def cutImage (F : CutChain q) (g : op q ⟶ p) (h : IsOuterAt F g) : Chain p where
  obj i := outerSide (levels (g.unop 1)) (F.obj ((g.unop 0).toOrderHom i)).slab
  map {i j} f := ⟨pullSeq (levels (g.unop 1))
      (F.map (homOfLE ((g.unop 0).toOrderHom.monotone f.le))).1, by
    rw [slab_outerSide (h i), slab_outerSide (h j)]
    exact (F.map (homOfLE ((g.unop 0).toOrderHom.monotone f.le))).2.pullSeq _⟩
  map_id i := Walks.hom_ext (by
    change pullSeq _ (F.map (homOfLE _)).1 = []
    rw [show homOfLE ((g.unop 0).toOrderHom.monotone (𝟙 i : i ⟶ i).le) = 𝟙 _ from
      Subsingleton.elim _ _, F.map_id]
    rfl)
  map_comp {i j l} f f' := Walks.hom_ext (by
    rw [Walks.val_comp]
    change pullSeq _ (F.map (homOfLE _)).1 = pullSeq _ _ ++ pullSeq _ _
    rw [show homOfLE ((g.unop 0).toOrderHom.monotone (f ≫ f').le) =
      homOfLE ((g.unop 0).toOrderHom.monotone f.le) ≫
        homOfLE ((g.unop 0).toOrderHom.monotone f'.le) from Subsingleton.elim _ _, F.map_comp]
    exact List.flatMap_append)

/-- The components of a chain read are the pieces of the part of the walk between its ends. -/
theorem atoms_cutImage (F : CutChain q) (g : op q ⟶ p) (h : IsOuterAt F g) :
    atoms (cutImage F g h) = pieces (levels (g.unop 1)) (F.map (homOfLE
      ((g.unop 0).toOrderHom.monotone (Fin.zero_le (Fin.last _))))).1 :=
  rfl

/-- Composites keep outer cuts outer. -/
theorem IsOuterAt.comp {F : CutChain q} {g : op q ⟶ p} (h : IsOuterAt F g) (g' : p ⟶ p') :
    IsOuterAt F (g ≫ g') := fun i ↦ by
  rw [show levels ((g ≫ g').unop 1) = (levels (g.unop 1)).comp (levels (g'.unop 1)) from
    levels_comp (g'.unop 1) (g.unop 1), slabMap_comp]
  exact isEnd_slabMap _ (h ((g'.unop 0).toOrderHom i))

/-- Chains read along composites are images. -/
theorem pull_cutImage (F : CutChain q) (g : op q ⟶ p) (h : IsOuterAt F g) (g' : p ⟶ p') :
    (cutImage F g h).pull g' = cutImage F (g ≫ g') (h.comp g') := by
  have hlev : levels ((g ≫ g').unop 1) = (levels (g.unop 1)).comp (levels (g'.unop 1)) :=
    levels_comp (g'.unop 1) (g.unop 1)
  refine Chain.ext_of_val (congrArg Walks.top (Walks.slab_injective ?_ :
    ((cutImage F g h).pull g').obj 0 = (cutImage F (g ≫ g') (h.comp g')).obj 0)) fun i ↦ ?_
  · change Walks.slab (⟨(outerSide _ _).top⟩ : Walks _) = (outerSide _ _).slab
    rw [← slabMap_slab (levels (g'.unop 1)), slab_outerSide (h _),
      slab_outerSide (h.comp g' 0), hlev, slabMap_comp]
    rfl
  · change pullSeq (levels (g'.unop 1)) (pullSeq (levels (g.unop 1)) _) = pullSeq _ _
    rw [pullSeq_comp, hlev]
    rfl

variable {d : Local.Index 2}

open scoped Classical in
/-- The element read along a map out of the index. -/
noncomputable def cutElement (F : CutChain q) (u : Local.Index.mk 1 q ⟶ d) : Element d :=
  (labelMap u.1 (⟨0, Nat.one_pos⟩ : Fin (Local.Index.mk 1 q).1)).bind fun β ↦
    if h : IsOuterAt F u.2 then some (β, cutImage F u.2 h) else none

/-- The element read along a map keeping the label and outer cuts. -/
theorem cutElement_eq_some (F : CutChain q) {u : Local.Index.mk 1 q ⟶ d} {β : Fin d.1}
    (hβ : labelMap u.1 (0 : Fin 1) = some β) (h : IsOuterAt F u.2) :
    cutElement F u = some (β, cutImage F u.2 h) := by
  rw [cutElement]
  exact (congrArg (Option.bind · _) hβ).trans (dif_pos h)

/-- The element read along a map losing the label. -/
theorem cutElement_eq_none (F : CutChain q) {u : Local.Index.mk 1 q ⟶ d}
    (h : labelMap u.1 (0 : Fin 1) = none) : cutElement F u = none := by
  rw [cutElement]
  exact congrArg (Option.bind · _) h

/-- The faces on whose levels each of their cuts is outer, and those without the label. -/
def validFaces (F : CutChain q) : LowerSet (Local.Face 1 q) where
  carrier := {G | 0 ∈ G.2 → ∀ x ∈ G.1 0,
    (∀ v ∈ G.1 1, (v.rev : ℕ) < (F.obj x).slab) ∨ ∀ v ∈ G.1 1, (F.obj x).slab ≤ (v.rev : ℕ)}
  lower' _ _ hle h hl x hx := (h (hle.2 hl) x (hle.1 0 hx)).imp
    (fun h v hv ↦ h v (hle.1 1 hv)) fun h v hv ↦ h v (hle.1 1 hv)

/-- A map with the label and valid face keeps only outer cuts. -/
theorem isOuterAt_of_face_mem {F : CutChain q} {u : Local.Index.mk 1 q ⟶ d}
    (h : Local.face (d := d) u ∈ validFaces F) (hl : 0 ∈ Local.labels u) : IsOuterAt F u.2 := by
  intro i
  refine (isEnd_slabMap_iff _ _).2 ((h hl _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)).imp
    (fun h j ↦ ?_) fun h j ↦ ?_) <;>
  exact h ((u.2.unop 1).toOrderHom j.rev) (Finset.mem_image.2 ⟨j.rev, Finset.mem_univ _, rfl⟩)

/-- An image is read along the composite. -/
theorem pull_cutElement {d' : Local.Index 2} (F : CutChain q) (u : Local.Index.mk 1 q ⟶ d)
    (hu : Local.face (d := d) u ∈ validFaces F) (a : d ⟶ d') :
    cutElement F (u ≫ a) = (cutElement F u).pull a := by
  have hlabel : labelMap (u ≫ a).1 (0 : Fin 1) =
      (labelMap u.1 (0 : Fin 1)).bind (labelMap a.1) := by
    change ((HigherCat.Bridge.toCanonGamma.map (u.1 ≫ a.1)).toFun (0 : Fin 1)) = _
    rw [Functor.map_comp]
    rfl
  rcases e : labelMap u.1 (0 : Fin 1) with _ | β
  · rw [e] at hlabel
    rw [cutElement_eq_none F e, cutElement_eq_none F (u := u ≫ a) hlabel]
    rfl
  · have hl : (0 : Fin 1) ∈ Local.labels u := (mem_labels_iff u).2 (by rw [e]; simp)
    have h := isOuterAt_of_face_mem hu hl
    rw [cutElement_eq_some F e h]
    rw [e] at hlabel
    rcases e' : labelMap a.1 β with _ | γ
    · rw [show (some β).bind (labelMap a.1) = labelMap a.1 β from rfl, e'] at hlabel
      change _ = (labelMap a.1 β).map _
      rw [e']
      exact cutElement_eq_none F (u := u ≫ a) hlabel
    · rw [show (some β).bind (labelMap a.1) = labelMap a.1 β from rfl, e'] at hlabel
      rw [cutElement_eq_some F (u := u ≫ a) hlabel (h.comp a.2)]
      change _ = (labelMap a.1 β).map _
      rw [e']
      exact congrArg (fun t ↦ some (γ, t)) (pull_cutImage F u.2 h a.2).symm

/-- The map of a walk read at cuts. -/
noncomputable def cutHom (F : CutChain q) {s : LowerSet (Local.Face 1 q)} (hs : s ≤ validFaces F) :
    (Local.part s).toDiagram ⟶ chainsDiagram where
  app d :=
    { app := fun l ↦ ↾fun z ↦ (show Element d from
        cutElement F (show Local.Index.mk 1 q ⟶ d from z.1))
      naturality := fun _ _ _ ↦ rfl }
  naturality d d' a := by
    ext l ⟨z, hz⟩
    exact pull_cutElement F (show Local.Index.mk 1 q ⟶ d from z) (hs hz) a

/-- An element read lies in a class when the label is lost or its components do. -/
theorem hasMem_cutElement_iff (V : AtomClass) (F : CutChain q) (u : Local.Index.mk 1 q ⟶ d)
    (hu : Local.face (d := d) u ∈ validFaces F) :
    V.HasMem (cutElement F u) ↔ ∀ hl : 0 ∈ Local.labels u,
      V.Mem (atoms (cutImage F u.2 (isOuterAt_of_face_mem hu hl))) := by
  constructor
  · intro h hl
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 ((mem_labels_iff u).1 hl)
    exact h _ (cutElement_eq_some F hβ (isOuterAt_of_face_mem hu hl))
  · intro h y hy
    obtain ⟨β, hβ, hy'⟩ := Option.bind_eq_some_iff.1 hy
    have hl : (0 : Fin 1) ∈ Local.labels u :=
      (mem_labels_iff u).2 (by rw [show labelMap u.1 (0 : Fin 1) = some β from hβ]; simp)
    rw [cutElement_eq_some F hβ (isOuterAt_of_face_mem hu hl)] at hy
    exact Option.some.inj hy ▸ h hl

end CobordismProgram.Chains
