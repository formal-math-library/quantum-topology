/-
The members of families of subsets by themselves, and in their families.
-/
import Canon.FactorizationHomology.IntervalOperad
import Canon.Lemmas.Checks.CollarAlgebra.Members

/-!
# Members of families of subsets, by themselves

A member of a family of disc-like subsets is included in its family, and is a family by itself.  So
a diagram of singular manifolds on the members is joined, over the interval, to the diagram of its
values on the members by themselves, by embeddings that are onto.

## Main definitions and results

* `Checks.CollarAlgebra.partFunctor`: members by themselves, and in their families.
* `Checks.CollarAlgebra.MemberDiagram.parts`
* `Checks.CollarAlgebra.MemberDiagram.surjective_parts`
-/

open CategoryTheory Opposite Simplicial SSet Topology Set
open InfinityCat (FinPtd)
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

variable {J : Set ℝ}

variable (J) in
/-- The index maps of the families, whatever the first coordinate. -/
abbrev cylinderIndex : Fin 2 × Fam.{0} J ⥤ FinPtd.{1} :=
  CategoryTheory.Prod.snd (Fin 2) (Fam.{0} J) ⋙ Fam.index J

/-- A member by itself, or in its family. -/
def part (ε : Fin 2) (X : Fam.{0} J) (i : Fin X.card) : Element (Fam.index.{0} J) :=
  match ε with
  | 0 => ⟨Fam.single (X.down.2 i).2, (0 : Fin 1)⟩
  | 1 => ⟨X, i⟩

/-- The morphism of members of a morphism of families. -/
abbrev memberMap {X Y : Fam.{0} J} (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    (h : f.down.1 i = some j) : (⟨X, i⟩ : Element (Fam.index.{0} J)) ⟶ ⟨Y, j⟩ :=
  ⟨f, h⟩

/-- The inclusion of a member in its family. -/
def partIncl (ε : Fin 2) (X : Fam.{0} J) (i : Fin X.card) :
    part ε X i ⟶ (⟨X, i⟩ : Element (Fam.index.{0} J)) :=
  match ε with
  | 0 => memberMap (Fam.homMk (fun _ => some i)
      ⟨fun a b _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) a b) hne,
        fun _ _ h => by
          obtain rfl := Option.some_injective _ h
          exact subset_rfl⟩) rfl
  | 1 => 𝟙 _

/-- The inclusion of a member in its family is a monomorphism. -/
instance (ε : Fin 2) (X : Fam.{0} J) (i : Fin X.card) : Mono (partIncl ε X i) :=
  match ε with
  | 0 => ⟨fun {Z} g h e => Subtype.ext (Fam.hom_ext (funext fun k => by
      have e' : (g.1.down.1 k).bind (fun _ => some i) = (h.1.down.1 k).bind fun _ => some i :=
        congrFun (congrArg (fun f : Z ⟶ (⟨X, i⟩ : Element (Fam.index.{0} J)) => f.1.down.1) e) k
      revert e'
      generalize g.1.down.1 k = a
      generalize h.1.down.1 k = b
      intro e'
      match a, b, e' with
      | none, none, _ => rfl
      | some a, some b, _ => exact congrArg some (Subsingleton.elim (α := Fin 1) a b)))⟩
  | 1 => inferInstanceAs (Mono (𝟙 (⟨X, i⟩ : Element (Fam.index.{0} J))))

/-- A morphism of families gives morphisms of its members by themselves. -/
theorem exists_partMap {ε ε' : Fin 2} (hε : ε ≤ ε') {X Y : Fam.{0} J} (f : X ⟶ Y)
    {i : Fin X.card} {j : Fin Y.card} (h : f.down.1 i = some j) :
    ∃ g : part ε X i ⟶ part ε' Y j, g ≫ partIncl ε' Y j = partIncl ε X i ≫ memberMap f h := by
  match ε, ε' with
  | 0, 0 =>
    exact ⟨(⟨Fam.homMk (X := Fam.single (X.down.2 i).2) (Y := Fam.single (Y.down.2 j).2) some
      (Fam.isAdmissible_some_single _ _ (f.down.2.2 i j h)), rfl⟩ : part 0 X i ⟶ part 0 Y j),
      Subtype.ext (Fam.hom_ext (funext fun _ => h.symm))⟩
  | 0, 1 => exact ⟨partIncl 0 X i ≫ memberMap f h, Category.comp_id _⟩
  | 1, 1 => exact ⟨partIncl 1 X i ≫ memberMap f h, Category.comp_id _⟩
  | 1, 0 => exact absurd hε (by decide)

/-- The morphism of members by themselves of a morphism of families. -/
def partMap {ε ε' : Fin 2} (hε : ε ≤ ε') {X Y : Fam.{0} J} (f : X ⟶ Y) {i : Fin X.card}
    {j : Fin Y.card} (h : f.down.1 i = some j) : part ε X i ⟶ part ε' Y j :=
  (exists_partMap hε f h).choose

/-- The inclusions of members in their families are natural. -/
@[reassoc]
theorem partMap_comp_partIncl {ε ε' : Fin 2} (hε : ε ≤ ε') {X Y : Fam.{0} J} (f : X ⟶ Y)
    {i : Fin X.card} {j : Fin Y.card} (h : f.down.1 i = some j) :
    partMap hε f h ≫ partIncl ε' Y j = partIncl ε X i ≫ memberMap f h :=
  (exists_partMap hε f h).choose_spec

variable (J) in
/-- Members by themselves, and in their families. -/
def partFunctor : Element (cylinderIndex J) ⥤ Element (Fam.index.{0} J) where
  obj Z := part Z.base.1 Z.base.2 Z.idx
  map f := partMap (leOfHom f.1.1) f.1.2 f.2
  map_id _ := (cancel_mono (partIncl _ _ _)).1
    ((partMap_comp_partIncl _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp _ _ := (cancel_mono (partIncl _ _ _)).1 ((partMap_comp_partIncl _ _ _).trans
    ((Category.assoc _ _ _).trans ((congrArg (partMap _ _ _ ≫ ·)
      (partMap_comp_partIncl _ _ _)).trans (partMap_comp_partIncl_assoc _ _ _ _))).symm)

variable (J) in
/-- The subset that a member is. -/
def memberSet : Element (Fam.index.{0} J) ⥤ Disc.{0} J where
  obj Z := ULift.up (Z.base.down.2 Z.idx)
  map {Z Z'} f := ⟨⟨f.1.down.2.2 Z.idx Z'.idx f.2⟩⟩

variable (J) in
/-- A subset as the only member of a family. -/
def alone : Disc.{0} J ⥤ Element (Fam.index.{0} J) where
  obj U := ⟨(Disc.single J).obj U, (0 : Fin 1)⟩
  map f := ⟨(Disc.single J).map f, rfl⟩
  map_id U := Subtype.ext ((Disc.single J).map_id U)
  map_comp f g := Subtype.ext ((Disc.single J).map_comp f g)

/-- A morphism out of a member by itself is determined by its target. -/
theorem eq_of_part_zero {X : Fam.{0} J} {i : Fin X.card} {Z : Element (Fam.index.{0} J)}
    (f g : part 0 X i ⟶ Z) : f = g :=
  Subtype.ext (Fam.hom_ext (funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact f.2.trans g.2.symm))

variable (J) in
/-- At the start the members are by themselves. -/
theorem sectR_zero_comp_partFunctor :
    Element.map (cylinderIndex J) (CategoryTheory.Prod.sectR 0 (Fam.{0} J)) ⋙ partFunctor J =
      memberSet J ⋙ alone J :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => eq_of_part_zero _ _

variable (J) in
/-- At the end the members are in their families. -/
theorem sectR_one_comp_partFunctor :
    Element.map (cylinderIndex J) (CategoryTheory.Prod.sectR 1 (Fam.{0} J)) ⋙ partFunctor J =
      𝟭 (Element (Fam.index.{0} J)) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    ((Category.comp_id _).symm.trans
      (partMap_comp_partIncl (ε := 1) (ε' := 1) le_rfl f.1 f.2)).trans
        ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

namespace MemberDiagram

variable (a : MemberDiagram (Fam.index.{0} J))

/-- The diagram of the members by themselves, and in their families. -/
def parts : MemberDiagram (cylinderIndex J) where
  functor := partFunctor J ⋙ a.functor
  disjoint {X Y} f i i' j h h' hne := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', e⟩
    have key : ∀ (i : Fin X.2.card) (h : f.2.down.1 i = some j) x,
        (a.functor.map (partIncl Y.1 Y.2 j)).1
          (0, (a.functor.map (partMap (leOfHom f.1) f.2 h)).1 (0, x)) =
        (a.functor.map (memberMap f.2 h)).1 (0, (a.functor.map (partIncl X.1 X.2 i)).1 (0, x)) :=
      fun i h x => congrArg (fun g : a.functor.obj (part X.1 X.2 i) ⟶ a.functor.obj ⟨Y.2, j⟩ =>
        g.1 (0, x)) (((a.functor.map_comp _ _).symm.trans (congrArg a.functor.map
          (partMap_comp_partIncl (leOfHom f.1) f.2 h))).trans (a.functor.map_comp _ _))
    exact Set.disjoint_left.1 (a.disjoint f.2 i i' j h h' hne) ⟨_, (key i h x).symm⟩
      ⟨(a.functor.map (partIncl X.1 X.2 i')).1 (0, x'), (key i' h' x').symm.trans
        (congrArg (fun y => (a.functor.map (partIncl Y.1 Y.2 j)).1 (0, y)) e)⟩

end MemberDiagram

/-- The retraction of a family to one of its members. -/
def partProj (X : Fam.{0} J) (i : Fin X.card) :
    (⟨X, i⟩ : Element (Fam.index.{0} J)) ⟶ part 0 X i :=
  ⟨Fam.homMk (Y := Fam.single (X.down.2 i).2) (fun j => if j = i then some (0 : Fin 1) else none)
    ⟨fun j j' _ h h' hne => absurd ((by
        by_contra e
        simp [e] at h : j = i).trans (by
        by_contra e
        simp [e] at h' : j' = i).symm) hne,
      fun j _ h => by
        by_cases e : j = i
        · exact e ▸ subset_rfl
        · simp [e] at h⟩, if_pos rfl⟩

/-- The arrow along the interval at a family. -/
abbrev along (X : Fam.{0} J) : ((0, X) : Fin 2 × Fam.{0} J) ⟶ (1, X) :=
  (homOfLE (Fin.zero_le _), 𝟙 X)

/-- A member by itself is the member in its family. -/
theorem MemberDiagram.surjective_parts (a : MemberDiagram (Fam.index.{0} J)) (X : Fam.{0} J)
    (i : Fin X.card) : Function.Surjective fun x => (a.parts.functor.map
      (Element.hom (I := cylinderIndex J) (i := i) (j := i) (along X) rfl)).1 (0, x) := fun z => by
  let g : part 0 X i ⟶ (⟨X, i⟩ : Element (Fam.index.{0} J)) :=
    (partFunctor J).map (Element.hom (I := cylinderIndex J) (i := i) (j := i) (along X) rfl)
  let r := a.functor.map (partProj X i)
  have h : a.functor.map g ≫ r = 𝟙 _ := by
    rw [← Functor.map_comp, eq_of_part_zero (g ≫ partProj X i) (𝟙 _), CategoryTheory.Functor.map_id]
  refine ⟨r.1 (0, z), ?_⟩
  have e : r.1 (0, (a.functor.map g).1 (0, r.1 (0, z))) = r.1 (0, z) :=
    congrArg (fun t : a.functor.obj (part 0 X i) ⟶ a.functor.obj (part 0 X i) =>
      t.1 (0, r.1 (0, z))) h
  exact congrArg Prod.snd (r.2.1.injective (a₁ := (0, (a.functor.map g).1 (0, r.1 (0, z))))
    (a₂ := (0, z)) (Prod.ext rfl e))

end Checks.CollarAlgebra
