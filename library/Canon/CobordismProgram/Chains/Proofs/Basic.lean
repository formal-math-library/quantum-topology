import Canon.CobordismLow.DimensionOne.Proofs.Lists.Groupoid
import Canon.CobordismLow.DimensionOne.Proofs.Lists.Key
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Chains of walks

A wall in the plane that is never horizontal towards the left meets the levels of the last time
like the graph of a function of the first time.  Between two cuts of the first time it is then
recorded by a walk through the slabs between the levels from an outer slab to an outer slab.
These walks form a category, functorial in the levels, and its nerves make a diagram of sets on
`Γ × (Δᵒᵖ)²`: the free adjunction.  The levels are numbered from the top and the walks are read
from the right, so that the composition of walks appends the earlier one last.

## Main definitions

* `CobordismProgram.Chains.Walks k`, `pullWalks θ`: the categories of walks, and changes of levels.
* `CobordismProgram.Chains.Chain`, `chainElements`, `chainsDiagram`: chains, with and without
  labels.
* `CobordismProgram.Chains.atoms`, `AtomClass`, `stageClass`: the components of a chain, and the
  subdiagrams cut out by classes of lists of components, as those of bounded stage.

## Main results

* `CobordismProgram.Chains.atoms_pull`: components of images are pieces of components.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists

namespace CobordismProgram.Chains

variable {k k' k'' : ℕ}

/-! ### The category of walks -/

/-- An outer slab over `k + 1` levels, given by its side. -/
@[ext]
structure Walks (k : ℕ) where
  /-- `true` for the slab beyond the last level, `false` for the slab `0`. -/
  top : Bool

/-- The slab of a side. -/
def Walks.slab (a : Walks k) : ℕ := if a.top then k + 1 else 0

/-- The slab of a side is outer. -/
theorem Walks.isEnd_slab (a : Walks k) : IsEnd k a.slab := by
  obtain ⟨_ | _⟩ := a <;> simp [Walks.slab, IsEnd]

/-- Walks between outer slabs, read backwards, compose. -/
instance : Category (Walks k) where
  Hom a b := {l : List (Crossing k Unit) // Walk b.slab l a.slab}
  id _ := ⟨[], rfl⟩
  comp f g := ⟨g.1 ++ f.1, walk_append.2 ⟨_, g.2, f.2⟩⟩
  id_comp f := Subtype.ext (List.append_nil f.1)
  comp_id f := Subtype.ext (List.nil_append f.1)
  assoc f g h := Subtype.ext (List.append_assoc h.1 g.1 f.1).symm

/-- Morphisms are equal when their crossings are. -/
@[ext]
theorem Walks.hom_ext {a b : Walks k} {f g : a ⟶ b} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The crossings of an identity. -/
@[simp]
theorem Walks.val_id (a : Walks k) : (𝟙 a : a ⟶ a).1 = [] :=
  rfl

/-- The crossings of a composite. -/
@[simp]
theorem Walks.val_comp {a b c : Walks k} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = g.1 ++ f.1 :=
  rfl

/-- The map of slabs keeps sides. -/
theorem slabMap_slab (θ : Fin (k' + 1) →o Fin (k + 1)) (a : Walks k) :
    slabMap θ a.slab = (⟨a.top⟩ : Walks k').slab := by
  obtain ⟨_ | _⟩ := a <;> simp [Walks.slab]

/-- Walks seen by new levels. -/
def pullWalks (θ : Fin (k' + 1) →o Fin (k + 1)) : Walks k ⥤ Walks k' where
  obj a := ⟨a.top⟩
  map {a b} f := ⟨pullSeq θ f.1, by
    rw [← slabMap_slab θ a, ← slabMap_slab θ b]
    exact f.2.pullSeq θ⟩
  map_id _ := rfl
  map_comp f g := Walks.hom_ext (List.flatMap_append (xs := g.1) (ys := f.1) (f := runCrossing θ))

/-- The crossings of a walk seen by new levels. -/
@[simp]
theorem val_pullWalks_map (θ : Fin (k' + 1) →o Fin (k + 1)) {a b : Walks k} (f : a ⟶ b) :
    ((pullWalks θ).map f).1 = pullSeq θ f.1 :=
  rfl

/-- The identity of levels changes no walk. -/
theorem pullWalks_id : pullWalks (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) = 𝟭 (Walks k) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Walks.hom_ext (pullSeq_id f.1)

/-- Changes of levels compose. -/
theorem pullWalks_comp (θ : Fin (k' + 1) →o Fin (k + 1)) (ψ : Fin (k'' + 1) →o Fin (k' + 1)) :
    pullWalks (θ.comp ψ) = pullWalks θ ⋙ pullWalks ψ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Walks.hom_ext (pullSeq_comp θ ψ f.1).symm

/-- A map of levels, numbered from the top. -/
def levels {a b : SimplexCategory} (g : a ⟶ b) : Fin (a.len + 1) →o Fin (b.len + 1) :=
  (SimplexCategory.rev.map g).toOrderHom

/-- The levels of an identity. -/
theorem levels_id (a : SimplexCategory) : levels (𝟙 a) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun i ↦ Fin.rev_rev i)

/-- The levels of a composite. -/
theorem levels_comp {a b c : SimplexCategory} (g : a ⟶ b) (h : b ⟶ c) :
    levels (g ≫ h) = (levels h).comp (levels g) :=
  congrArg SimplexCategory.Hom.toOrderHom (SimplexCategory.rev.map_comp g h)

/-! ### Chains -/

/-- A chain over a multi-index: in each slot of direction `0` a walk over the levels of
direction `1`. -/
abbrev Chain (q : (Fin 2 → SimplexCategory)ᵒᵖ) : Type :=
  ComposableArrows (Walks (q.unop 1).len) (q.unop 0).len

/-- The image of a chain under a map of multi-indices. -/
def Chain.pull {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (g : q ⟶ q') (c : Chain q) : Chain q' :=
  (g.unop 0).toOrderHom.monotone.functor ⋙ c ⋙ pullWalks (levels (g.unop 1))

/-- The identity changes no chain. -/
theorem Chain.pull_id {q : (Fin 2 → SimplexCategory)ᵒᵖ} (c : Chain q) : c.pull (𝟙 q) = c := by
  change (OrderHom.id : Fin ((q.unop 0).len + 1) →o _).monotone.functor ⋙ c ⋙
    pullWalks (levels (𝟙 (q.unop 1))) = c
  rw [levels_id, pullWalks_id]
  rfl

/-- Images of images are images. -/
theorem Chain.pull_comp {q q' q'' : (Fin 2 → SimplexCategory)ᵒᵖ} (g : q ⟶ q') (h : q' ⟶ q'')
    (c : Chain q) : c.pull (g ≫ h) = (c.pull g).pull h := by
  change _ ⋙ c ⋙ pullWalks (levels (h.unop 1 ≫ g.unop 1)) = _
  rw [levels_comp, pullWalks_comp]
  rfl

/-- A labelled chain, or none. -/
abbrev Element (d : Local.Index 2) : Type :=
  Option (Fin d.1 × Chain d.2)

/-- The image of an element under a map of indices. -/
def Element.pull {d d' : Local.Index 2} (u : d ⟶ d') (z : Element d) : Element d' :=
  z.bind fun x ↦ (labelMap u.1 x.1).map (·, x.2.pull u.2)

/-- The chains with one label, or none, over the indices. -/
def chainElements : Local.Index 2 ⥤ Type where
  obj d := Element d
  map u := ↾Element.pull u
  map_id d := ConcreteCategory.hom_ext _ _ fun (z : Element d) ↦ by
    have h : labelMap (𝟙 d.1) = some := funext fun i => finSuccEquiv_succ i
    obtain _ | x := z
    · rfl
    · change (labelMap (𝟙 d.1) x.1).map (·, x.2.pull (𝟙 d.2)) = some x
      rw [h, Chain.pull_id]
      rfl
  map_comp {d d' d''} u v := ConcreteCategory.hom_ext _ _ fun (z : Element d) ↦ by
    have h : labelMap (u ≫ v).1 = fun β => (labelMap u.1 β).bind (labelMap v.1) := by
      funext β
      simp only [labelMap]
      rw [show (u ≫ v).1 = u.1 ≫ v.1 from rfl, Functor.map_comp]
      rfl
    obtain _ | x := z
    · rfl
    · change (labelMap (u ≫ v).1 x.1).map (·, x.2.pull (u.2 ≫ v.2)) =
        ((labelMap u.1 x.1).map (·, x.2.pull u.2)).bind
          fun y ↦ (labelMap v.1 y.1).map (·, y.2.pull v.2)
      rw [h, Chain.pull_comp]
      dsimp only
      obtain _ | β := labelMap u.1 x.1 <;> rfl

/-- The diagram of chains. -/
abbrev chainsDiagram : Local.Diagram 2 :=
  chainElements ⋙ discrete

/-! ### Components and stages -/

variable {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- All crossings of a chain, as one walk. -/
def total (c : Chain q) : List (Crossing (q.unop 1).len Unit) :=
  (c.map' 0 (q.unop 0).len).1

/-- The components of a chain. -/
def atoms (c : Chain q) : List (List (Crossing (q.unop 1).len Unit)) :=
  split (total c)

/-- The components of a chain are components. -/
theorem isList_of_mem_atoms {c : Chain q} {l : List (Crossing (q.unop 1).len Unit)}
    (h : l ∈ atoms c) : IsList l :=
  isList_of_mem_split (Walks.isEnd_slab _) (Walks.isEnd_slab _) (c.map' 0 (q.unop 0).len).2 h

/-- The components of a composite of walks are those of its factors. -/
theorem split_comp {a b c : Walks k} (f : a ⟶ b) (g : b ⟶ c) :
    split (f ≫ g).1 = split g.1 ++ split f.1 :=
  split_append g.2 b.isEnd_slab f.1

/-- The components of a walk seen by new levels are the pieces of its components. -/
theorem split_pullWalks (θ : Fin (k' + 1) →o Fin (k + 1)) {a b : Walks k} (f : a ⟶ b) :
    split ((pullWalks θ).map f).1 = (split f.1).flatMap (pieces θ) := by
  have hlist : ∀ l ∈ split f.1, IsList l := fun l hl ↦
    isList_of_mem_split b.isEnd_slab a.isEnd_slab f.2 hl
  have hflat : (split f.1).flatten = f.1 := flatten_cutAfter _ _
  rw [val_pullWalks_map]
  conv_lhs => rw [← hflat]
  generalize split f.1 = ls at hlist ⊢
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨⟨_, e, -, he, hw⟩, -⟩ := hlist l (List.mem_cons_self ..)
    have happ : pullSeq θ (l :: ls).flatten = pullSeq θ l ++ pullSeq θ ls.flatten := by
      simp [pullSeq]
    rw [happ, split_append (hw.pullSeq θ) (isEnd_slabMap θ he),
      ih fun m hm ↦ hlist m (List.mem_cons_of_mem _ hm)]
    rfl

/-- The components of an image are the pieces of a segment of those of the chain. -/
theorem atoms_pull (g : q ⟶ q') (c : Chain q) :
    atoms (c.pull g) = (split (c.map (homOfLE
      ((g.unop 0).toOrderHom.monotone (Fin.zero_le (Fin.last _))))).1).flatMap
        (pieces (levels (g.unop 1))) :=
  split_pullWalks (levels (g.unop 1))
    (c.map (homOfLE ((g.unop 0).toOrderHom.monotone (Fin.zero_le (Fin.last _)))))

/-- The components of a part of a chain are a segment of those of a larger part. -/
theorem split_infix (c : Chain q) {i j i' j' : Fin ((q.unop 0).len + 1)} (hij : i' ≤ j')
    (hi : i ≤ i') (hj : j' ≤ j) :
    split (c.map (homOfLE hij)).1 <:+: split (c.map (homOfLE (hi.trans (hij.trans hj)))).1 := by
  have e : c.map (homOfLE hi) ≫ c.map (homOfLE hij) ≫ c.map (homOfLE hj) =
      c.map (homOfLE (hi.trans (hij.trans hj))) := by
    rw [← c.map_comp, ← c.map_comp]
    rfl
  rw [← e, split_comp, split_comp]
  exact ⟨split (c.map (homOfLE hj)).1, split (c.map (homOfLE hi)).1, rfl⟩

/-! ### Classes of lists of components -/

/-- A class of lists of components which segments and changes of levels keep. -/
structure AtomClass where
  /-- The lists of the class. -/
  Mem : ∀ {k : ℕ}, List (List (Crossing k Unit)) → Prop
  mem_infix : ∀ {k : ℕ} {A B : List (List (Crossing k Unit))}, A <:+: B → Mem B → Mem A
  mem_pieces : ∀ {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1))
    {A : List (List (Crossing k Unit))}, (∀ l ∈ A, IsList l) → Mem A →
      Mem (A.flatMap (pieces θ))

/-- Classes of lists are ordered by inclusion. -/
instance : LE AtomClass where
  le V W := ∀ ⦃k : ℕ⦄ (A : List (List (Crossing k Unit))), V.Mem A → W.Mem A

/-- The components of an element lie in a class, if it has a chain. -/
def AtomClass.HasMem (V : AtomClass) {d : Local.Index 2} (z : Element d) : Prop :=
  ∀ x, z = some x → V.Mem (atoms x.2)

/-- Images stay in a class. -/
theorem AtomClass.HasMem.pull {V : AtomClass} {d d' : Local.Index 2} {z : Element d}
    (h : V.HasMem z) (u : d ⟶ d') : V.HasMem (z.pull u) := by
  intro y hy
  obtain ⟨x, rfl, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨β, -, rfl⟩ := Option.map_eq_some_iff.1 hy
  rw [atoms_pull]
  refine V.mem_pieces _ (fun l hl ↦ isList_of_mem_atoms ((split_infix x.2 _ (Fin.zero_le _)
    (Fin.le_last _)).subset hl)) (V.mem_infix (split_infix x.2 _ (Fin.zero_le _) (Fin.le_last _))
      (h x rfl))

/-- The chains with components in a class. -/
def AtomClass.sub (V : AtomClass) : Local.Sub chainsDiagram :=
  Local.Sub.ofMem (fun {d _} z ↦ V.HasMem (d := d) z) (fun _ _ h ↦ h) fun a _ _ h ↦ h.pull a

/-- Larger classes give larger subdiagrams. -/
theorem AtomClass.sub_mono {V W : AtomClass} (h : V ≤ W) : V.sub ≤ W.sub :=
  fun _ _ _ hz x hx ↦ h _ (hz x hx)

/-- The chains whose components all have a stage in a set. -/
def stageClass (D : LowerSet Stage) : AtomClass where
  Mem A := ∀ l ∈ A, stage l ∈ D
  mem_infix h hB l hl := hB l (h.subset hl)
  mem_pieces θ A hA h c hc := by
    obtain ⟨l, hl, hc⟩ := List.mem_flatMap.1 hc
    exact D.lower (stage_pieces_le θ (hA l hl) hc) (h l hl)

/-- Larger sets of stages give larger classes. -/
theorem stageClass_mono {D E : LowerSet Stage} (h : D ≤ E) : stageClass D ≤ stageClass E :=
  fun _ _ hA l hl ↦ h (hA l hl)

end CobordismProgram.Chains
