import Canon.CategoryTheory.Reedy.Inverse
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

universe v u v' u'

open CategoryTheory Limits Opposite Simplicial
open scoped MonoidalCategory.ExternalProduct

namespace HomotopicalAlgebra

/-- The inverse structure given by a degree under which nonidentity maps lower degree. -/
def inverseStructureOfDeg {C : Type u} [Category.{v} C] (deg : C → ℕ)
    (h : ∀ {X Y : C} (f : X ⟶ Y), ¬ MorphismProperty.identities C f → deg Y < deg X) :
    InverseStructure C where
  deg := deg
  lt₁ f _ hf' := h f hf'
  lt₂ _ hf hf' := (hf' hf).elim
  nonempty_unique {_ Y} f := ⟨{
    default := { Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := ⟨Y⟩ }
    uniq := by
      rintro ⟨Z, i, p, fac, hi, ⟨_⟩⟩
      simp only [Category.comp_id] at fac
      subst fac
      rfl }⟩

/-- `ωᵒᵖ` with `deg (op n) = n`. -/
def natOpInverse : InverseStructure ℕᵒᵖ :=
  inverseStructureOfDeg unop fun {X Y} f hf ↦ by
    refine lt_of_le_of_ne (leOfHom f.unop) fun h ↦ hf ?_
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    change y = x at h
    subst h
    obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact ⟨_⟩

/-- The one-object category with degree `0`. -/
def ptInverse : InverseStructure (Discrete PUnit.{1}) :=
  inverseStructureOfDeg (fun _ ↦ 0) fun {X Y} f hf ↦ by
    obtain ⟨⟨⟩⟩ := X
    obtain ⟨⟨⟩⟩ := Y
    exact (hf (by obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; exact ⟨_⟩)).elim

/-- `ωᵒᵖ`, with degree the identity, is an inverse category.
Catalogue: ht-def-inverse-category. -/
theorem exists_inverseStructure_natOp :
    ∃ r : InverseStructure ℕᵒᵖ, ∀ n : ℕ, r.deg (op n) = n :=
  ⟨natOpInverse, fun _ ↦ rfl⟩

/-- Test (second half): a category whose only morphisms are identities is an inverse category
with constant degree `0`.
Catalogue: ht-def-inverse-category. -/
theorem exists_inverseStructure_of_forall_identities {C : Type u} [Category.{v} C]
    (h : ∀ {X Y : C} (f : X ⟶ Y), MorphismProperty.identities C f) :
    ∃ r : InverseStructure C, ∀ X, r.deg X = 0 :=
  ⟨inverseStructureOfDeg (fun _ ↦ 0) fun f hf ↦ (hf (h f)).elim, fun _ ↦ rfl⟩

/-- Test (second half), discrete case: a discrete category is an inverse category with
constant degree `0`.
Catalogue: ht-def-inverse-category. -/
theorem exists_inverseStructure_discrete (J : Type u) :
    ∃ r : InverseStructure (Discrete J), ∀ X, r.deg X = 0 :=
  exists_inverseStructure_of_forall_identities fun {X Y} f ↦ by
    obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
    exact ⟨X⟩

/-- Non-instance: `ω` itself (the poset `ℕ`) is not an inverse category: the degree would have
to drop along `0 ⟶ 1 ⟶ 2 ⟶ ⋯`.
Catalogue: ht-def-inverse-category. -/
theorem isEmpty_inverseStructure_nat : IsEmpty (InverseStructure ℕ) := by
  refine ⟨fun r ↦ ?_⟩
  have idEq : ∀ {X Y : ℕ} {f : X ⟶ Y}, MorphismProperty.identities ℕ f → X = Y := by
    rintro _ _ _ ⟨_⟩; rfl
  have key : ∀ n : ℕ, r.deg n + n ≤ r.deg 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := r.lt₁ (homOfLE (show k ≤ k + 1 by omega)) trivial fun h ↦ by
        have := idEq h; omega
      omega
  have := key (r.deg 0 + 1)
  omega

namespace InverseStructure

variable {C : Type u} [Category.{v} C] (r : InverseStructure C) {D : Type u'} [Category.{v'} D]

/-- Characterisation: the degree is a functor to `ωᵒᵖ`: every morphism `X ⟶ Y` has
`deg Y ≤ deg X`.
Catalogue: ht-def-inverse-category. -/
theorem deg_le_of_hom {X Y : C} (f : X ⟶ Y) : r.deg Y ≤ r.deg X :=
  r.le₁ f trivial

/-- Degenerate case: at an object `i` of degree `0`, the boundary object `r.boundaryObject i X`
is terminal, because the slice category indexing its limit is empty.
Catalogue: ht-con-matching-object. -/
theorem nonempty_isTerminal_boundaryObject (i : C) (h : r.deg i = 0)
    (X : (ObjectProperty.FullSubcategory fun j : C ↦ r.deg j < r.deg i) ⥤ D)
    [HasLimit (StructuredArrow.proj i (ObjectProperty.ι _) ⋙ X)] :
    Nonempty (IsTerminal (r.boundaryObject i X)) := by
  have : IsEmpty (StructuredArrow i (ObjectProperty.ι fun j : C ↦ r.deg j < r.deg i)) :=
    ⟨fun A ↦ by have := A.right.property; omega⟩
  exact ⟨IsTerminal.ofUniqueHom
    (fun Z ↦ limit.lift _ ⟨Z, { app j := isEmptyElim j, naturality j := isEmptyElim j }⟩)
    (fun _ _ ↦ limit.hom_ext fun j ↦ isEmptyElim j)⟩

/-- For a tower `X` on `ωᵒᵖ`, the boundary object at `n + 1` is `X_n`.
Catalogue: ht-con-matching-object. -/
theorem nonempty_iso_boundaryObject_natOp (n : ℕ)
    (X : (ObjectProperty.FullSubcategory fun j : ℕᵒᵖ ↦
      natOpInverse.deg j < natOpInverse.deg (op (n + 1))) ⥤ D)
    [HasLimit (StructuredArrow.proj (op (n + 1)) (ObjectProperty.ι _) ⋙ X)] :
    Nonempty (natOpInverse.boundaryObject (op (n + 1)) X ≅
      X.obj ⟨op n, Nat.lt_succ_self n⟩) := by
  let A : StructuredArrow (op (n + 1)) (ObjectProperty.ι fun j : ℕᵒᵖ ↦
      natOpInverse.deg j < natOpInverse.deg (op (n + 1))) :=
    StructuredArrow.mk (show op (n + 1) ⟶ (ObjectProperty.ι fun j : ℕᵒᵖ ↦
      natOpInverse.deg j < natOpInverse.deg (op (n + 1))).obj ⟨op n, Nat.lt_succ_self n⟩ from
      (homOfLE n.le_succ).op)
  have hA : IsInitial A := IsInitial.ofUniqueHom
    (fun B ↦ StructuredArrow.homMk
      (ObjectProperty.homMk (homOfLE (Nat.lt_succ_iff.mp B.right.property)).op)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
    (fun _ _ ↦ StructuredArrow.ext _ _
      (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
  exact ⟨limit.isoLimitCone ⟨_, limitOfDiagramInitial hA _⟩⟩

/-- Helper lemma: at an object of degree `0` the matching category is empty.
Catalogue: ht-def-matching-object-matching-map-reedy-category-theory. -/
theorem isEmpty_matchingCategory_of_deg_eq_zero (i : C) (h : r.deg i = 0) :
    IsEmpty (r.MatchingCategory i) := by
  refine ⟨fun ⟨⟨_, ⟨j⟩, ⟨g, hW⟩⟩, hg⟩ ↦ ?_⟩
  by_cases hid : MorphismProperty.identities C g
  · obtain ⟨_⟩ := hid
    exact hg ⟨_⟩
  · have : r.deg j < r.deg i := r.lt₁ g hW hid
    omega

/-- Every element lies in the fibre over its own image under the matching map.
Catalogue: ht-def-matching-object-matching-map-reedy-category-theory. -/
theorem mem_matchingFiber_self (M : C ⥤ Type v') (K : C) [HasLimit (r.matchingForget K ⋙ M)]
    (x : M.obj K) : x ∈ r.matchingFiber M K (r.matchingMap M K x) :=
  rfl

/-- Degenerate case: at a kind `K` of degree `0` the matching object is a point, so the fibre is
all of `M K`.
Catalogue: ht-def-matching-object-matching-map-reedy-category-theory. -/
theorem matchingFiber_eq_univ_of_deg_eq_zero (M : C ⥤ Type v') (K : C) (h : r.deg K = 0)
    [HasLimit (r.matchingForget K ⋙ M)] (y : limit (r.matchingForget K ⋙ M)) :
    r.matchingFiber M K y = Set.univ := by
  have := r.isEmpty_matchingCategory_of_deg_eq_zero K h
  exact Set.eq_univ_of_forall fun _ ↦ by ext j; exact isEmptyElim j

/-- The fibres over distinct points of the matching object are disjoint (with
`mem_matchingFiber_self`, the fibres partition `M K`).
Catalogue: ht-def-matching-object-matching-map-reedy-category-theory. -/
theorem disjoint_matchingFiber (M : C ⥤ Type v') (K : C) [HasLimit (r.matchingForget K ⋙ M)]
    {y y' : limit (r.matchingForget K ⋙ M)} (h : y ≠ y') :
    Disjoint (r.matchingFiber M K y) (r.matchingFiber M K y') :=
  Set.disjoint_left.2 fun _ hx hx' ↦ h (hx.symm.trans hx')

/-- The identity of a fibrant diagram is a fibrant natural transformation, when the fibrations
contain the isomorphisms: its relative matching maps are invertible.
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
theorem isFibrantNatTrans_id [CategoryWithFibrations D] [(fibrations D).ContainsIdentities]
    [(fibrations D).RespectsIso] (X : C ⥤ D) [∀ i, HasLimit (r.matchingForget i ⋙ X)]
    [∀ i, HasPullback (limMap (Functor.whiskerLeft (r.matchingForget i) (𝟙 X)))
      (r.matchingMap X i)]
    (hX : r.IsReedyFibrant X) : r.IsFibrantNatTrans (𝟙 X) := by
  refine ⟨hX, hX, fun i ↦ ?_⟩
  have hf : limMap (Functor.whiskerLeft (r.matchingForget i) (𝟙 X)) = 𝟙 _ :=
    limit.hom_ext fun j ↦ by
      rw [limMap_π]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have : IsIso (limMap (Functor.whiskerLeft (r.matchingForget i) (𝟙 X))) := by
    rw [hf]; infer_instance
  have e : r.relativeMatchingMap i (𝟙 X) ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsIso (r.relativeMatchingMap i (𝟙 X)) := ⟨⟨pullback.snd _ _, e, by
    rw [← cancel_mono (pullback.snd _ _), Category.assoc, e]
    simp only [Category.comp_id, Category.id_comp]⟩⟩
  exact MorphismProperty.of_isIso _ _

/-- The identity of an `ℐ`-structure is fiberwise surjective: its relative matching maps are
sections of the (injective) second projection.
Catalogue: ht-def-reedy-epimorphism. -/
theorem isFiberwiseSurjective_id (M : C ⥤ Type v') [∀ K, HasLimit (r.matchingForget K ⋙ M)]
    [∀ K, HasPullback (limMap (Functor.whiskerLeft (r.matchingForget K) (𝟙 M)))
      (r.matchingMap M K)] :
    r.IsFiberwiseSurjective (𝟙 M) := fun K z ↦ by
  have e : r.relativeMatchingMap K (𝟙 M) ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  let s := pullback.snd (limMap (Functor.whiskerLeft (r.matchingForget K) (𝟙 M)))
    (r.matchingMap M K)
  have hinj : Function.Injective s := (mono_iff_injective s).1 inferInstance
  exact ⟨s z, hinj (ConcreteCategory.congr_hom e (s z))⟩

end InverseStructure

/-- A tower `X` on `ωᵒᵖ` is fibrant iff `X_0 ⟶ ⊤_` and every `X_{n+1} ⟶ X_n` are
fibrations (a tower of fibrations with fibrant base), when fibrations are invariant under
isomorphism.
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
theorem isReedyFibrant_natOp_iff {D : Type u'} [Category.{v'} D] [CategoryWithFibrations D]
    [HasTerminal D] [(fibrations D).RespectsIso] (X : ℕᵒᵖ ⥤ D)
    [∀ i, HasLimit (natOpInverse.matchingForget i ⋙ X)] :
    natOpInverse.IsReedyFibrant X ↔
      fibrations D (terminal.from (X.obj (op 0))) ∧
        ∀ n : ℕ, fibrations D (X.map (homOfLE (Nat.le_succ n)).op) := by
  have h0 : fibrations D (natOpInverse.matchingMap X (op 0)) ↔
      fibrations D (terminal.from (X.obj (op 0))) := by
    have := natOpInverse.isEmpty_matchingCategory_of_deg_eq_zero (op 0) rfl
    let t : IsTerminal (limit (natOpInverse.matchingForget (op 0) ⋙ X)) :=
      IsTerminal.ofUniqueHom
        (fun Z ↦ limit.lift _ ⟨Z, { app j := isEmptyElim j, naturality j := isEmptyElim j }⟩)
        (fun _ _ ↦ limit.hom_ext fun j ↦ isEmptyElim j)
    rw [← MorphismProperty.cancel_right_of_respectsIso (fibrations D)
      (natOpInverse.matchingMap X (op 0)) (t.uniqueUpToIso terminalIsTerminal).hom]
    exact Iff.of_eq (congrArg _ (terminal.hom_ext _ _))
  have hs : ∀ n : ℕ, fibrations D (natOpInverse.matchingMap X (op (n + 1))) ↔
      fibrations D (X.map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
    let A : natOpInverse.MatchingCategory (op (n + 1)) :=
      ⟨Under.mk (Y := ⟨op n⟩) ⟨(homOfLE n.le_succ).op, trivial⟩, fun h ↦ by obtain ⟨_⟩ := h⟩
    have hle : ∀ B : natOpInverse.MatchingCategory (op (n + 1)), B.obj.right.obj.unop ≤ n := by
      rintro ⟨⟨_, ⟨⟨j⟩⟩, ⟨g, _⟩⟩, hg⟩
      refine Nat.lt_succ_iff.mp (lt_of_le_of_ne (leOfHom g.unop) fun h ↦ hg ?_)
      change j = n + 1 at h
      subst h
      obtain rfl : g = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      exact ⟨_⟩
    have hA : IsInitial A := IsInitial.ofUniqueHom
      (fun B ↦ ObjectProperty.homMk (Under.homMk ⟨(homOfLE (hle B)).op, trivial⟩
        (WideSubcategory.hom_ext _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))))
      (fun _ _ ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
        (WideSubcategory.hom_ext _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))))
    have := isIso_π_of_isInitial hA (natOpInverse.matchingForget (op (n + 1)) ⋙ X)
    rw [← MorphismProperty.cancel_right_of_respectsIso (fibrations D)
      (natOpInverse.matchingMap X (op (n + 1)))
      (limit.π (natOpInverse.matchingForget (op (n + 1)) ⋙ X) A)]
    exact Iff.of_eq (congrArg _ (limit.lift_π _ _))
  constructor
  · intro h
    exact ⟨h0.1 (h _), fun n ↦ (hs n).1 (h _)⟩
  · rintro ⟨h, h'⟩ ⟨i⟩
    cases i with
    | zero => exact h0.2 h
    | succ n => exact (hs n).2 (h' n)

/-- The constant `Bool`-valued diagram on the point. -/
abbrev constBool : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj Bool

/-- The non-surjective transformation `constBool ⟶ constBool` with value `true`. -/
def constTrue : constBool ⟶ constBool where
  app _ := TypeCat.ofHom fun _ ↦ true

/-- Helper lemma: the relative matching map of `constTrue` is not surjective (its second
component is constantly `true`).
Catalogue: ht-def-reedy-epimorphism. -/
theorem not_surjective_relativeMatchingMap_constTrue :
    ¬ Function.Surjective (ptInverse.relativeMatchingMap ⟨⟨⟩⟩ constTrue) := by
  intro hs
  have := ptInverse.isEmpty_matchingCategory_of_deg_eq_zero ⟨⟨⟩⟩ rfl
  have w : TypeCat.ofHom (fun (_ : PUnit.{1}) ↦ ptInverse.matchingMap constBool ⟨⟨⟩⟩ true) ≫
      limMap (Functor.whiskerLeft (ptInverse.matchingForget ⟨⟨⟩⟩) constTrue) =
      TypeCat.ofHom (fun _ ↦ false) ≫ ptInverse.matchingMap constBool ⟨⟨⟩⟩ :=
    limit.hom_ext fun j ↦ isEmptyElim j
  obtain ⟨x, hx⟩ := hs (pullback.lift _ _ w PUnit.unit)
  have e : ptInverse.relativeMatchingMap ⟨⟨⟩⟩ constTrue ≫ pullback.snd _ _ = constTrue.app ⟨⟨⟩⟩ :=
    pullback.lift_snd _ _ _
  have h1 := ConcreteCategory.congr_hom e x
  have h2 := congrArg (pullback.snd (limMap (Functor.whiskerLeft (ptInverse.matchingForget ⟨⟨⟩⟩)
    constTrue)) (ptInverse.matchingMap constBool ⟨⟨⟩⟩)) hx
  have h3 := ConcreteCategory.congr_hom (pullback.lift_snd _ _ w) PUnit.unit
  exact Bool.noConfusion (h1.symm.trans (h2.trans h3))

/-- The constant tower `Bool` on `ωᵒᵖ`. -/
abbrev towerBool : ℕᵒᵖ ⥤ Type := (Functor.const _).obj Bool

/-- The tower `PUnit ← Bool ← Bool ← ⋯` (level `0` is the one-point subtype), with
identity transitions above level `0`. -/
def towerPtBool : ℕᵒᵖ ⥤ Type where
  obj n := {b : Bool // n.unop = 0 → b = true}
  map {_ n} _ := TypeCat.ofHom fun x ↦ ⟨if n.unop = 0 then true else x.1, fun h ↦ if_pos h⟩
  map_id n := by
    ext x
    change (if n.unop = 0 then true else x.1) = x.1
    split_ifs with h
    · exact (x.2 h).symm
    · rfl
  map_comp {m k n} f g := by
    ext x
    change (if n.unop = 0 then true else x.1) =
      if n.unop = 0 then true else if k.unop = 0 then true else x.1
    have : n.unop ≤ k.unop := leOfHom g.unop
    split_ifs <;> first | rfl | omega

/-- The pointwise surjection `towerBool ⟶ towerPtBool`, `!` at level `0` and the identity
above it. -/
def towerRho : towerBool ⟶ towerPtBool where
  app n := TypeCat.ofHom fun b ↦ ⟨if n.unop = 0 then true else b, fun h ↦ if_pos h⟩
  naturality {m n} f := by
    ext b
    apply Subtype.ext
    change (if n.unop = 0 then true else b) =
      if n.unop = 0 then true else if m.unop = 0 then true else b
    have : n.unop ≤ m.unop := leOfHom f.unop
    split_ifs <;> first | rfl | omega

/-- Helper lemma: `towerRho` is pointwise surjective.
Catalogue: ht-def-reedy-epimorphism. -/
theorem surjective_towerRho_app (n : ℕᵒᵖ) : Function.Surjective (towerRho.app n) := fun y ↦
  ⟨y.1, Subtype.ext (by
    change (if n.unop = 0 then true else y.1) = y.1
    split_ifs with h
    · exact (y.2 h).symm
    · rfl)⟩

/-- Helper lemma: the relative matching map of `towerRho` at `1` is the diagonal
`Bool ⟶ Bool ×_{∗} Bool`, which is not surjective.
Catalogue: ht-def-reedy-epimorphism. -/
theorem not_surjective_relativeMatchingMap_towerRho :
    ¬ Function.Surjective (natOpInverse.relativeMatchingMap (op 1) towerRho) := by
  intro hs
  let A : natOpInverse.MatchingCategory (op 1) :=
    ⟨Under.mk (Y := ⟨op 0⟩) ⟨(homOfLE (Nat.zero_le 1)).op, trivial⟩, fun h ↦ by obtain ⟨_⟩ := h⟩
  have hdeg : ∀ B : natOpInverse.MatchingCategory (op 1), B.obj.right.obj.unop = 0 := by
    rintro ⟨⟨_, ⟨⟨j⟩⟩, ⟨g, _⟩⟩, hg⟩
    refine Nat.lt_one_iff.mp (lt_of_le_of_ne (leOfHom g.unop) fun h ↦ hg ?_)
    change j = 1 at h
    subst h
    obtain rfl : g = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact ⟨_⟩
  have w : TypeCat.ofHom (fun (_ : PUnit.{1}) ↦ natOpInverse.matchingMap towerBool (op 1) false) ≫
      limMap (Functor.whiskerLeft (natOpInverse.matchingForget (op 1)) towerRho) =
      TypeCat.ofHom (fun _ ↦ (⟨true, fun _ ↦ rfl⟩ : towerPtBool.obj (op 1))) ≫
        natOpInverse.matchingMap towerPtBool (op 1) :=
    limit.hom_ext fun j ↦ by
      ext ⟨⟩
      change (natOpInverse.matchingMap towerBool (op 1) ≫ limMap _ ≫ limit.π _ j) false =
        (natOpInverse.matchingMap towerPtBool (op 1) ≫ limit.π _ j) ⟨true, fun _ ↦ rfl⟩
      rw [limMap_π, ReedyStructure.matchingMap, limit.lift_π_assoc, ReedyStructure.matchingMap,
        limit.lift_π]
      apply Subtype.ext
      change (if j.obj.right.obj.unop = 0 then true else false) =
        if j.obj.right.obj.unop = 0 then true else true
      rw [if_pos (hdeg j), if_pos (hdeg j)]
  obtain ⟨x, hx⟩ := hs (pullback.lift _ _ w PUnit.unit)
  have h1 := ConcreteCategory.congr_hom (pullback.lift_snd _ _ _ :
    natOpInverse.relativeMatchingMap (op 1) towerRho ≫ pullback.snd _ _ = towerRho.app (op 1)) x
  have h2 := congrArg (pullback.snd (limMap (Functor.whiskerLeft
    (natOpInverse.matchingForget (op 1)) towerRho))
      (natOpInverse.matchingMap towerPtBool (op 1))) hx
  have h3 := ConcreteCategory.congr_hom (pullback.lift_snd _ _ w) PUnit.unit
  have g1 := ConcreteCategory.congr_hom (pullback.lift_fst _ _ _ :
    natOpInverse.relativeMatchingMap (op 1) towerRho ≫ pullback.fst _ _ =
      natOpInverse.matchingMap towerBool (op 1)) x
  have g2 := congrArg (pullback.fst (limMap (Functor.whiskerLeft
    (natOpInverse.matchingForget (op 1)) towerRho))
      (natOpInverse.matchingMap towerPtBool (op 1))) hx
  have g3 := ConcreteCategory.congr_hom (pullback.lift_fst _ _ w) PUnit.unit
  have hx1 : x = true := congrArg Subtype.val (h1.symm.trans (h2.trans h3))
  have hx2 := congrArg (ConcreteCategory.hom
    (limit.π (natOpInverse.matchingForget (op 1) ⋙ towerBool) A)) (g1.symm.trans (g2.trans g3))
  have e : ∀ y, ConcreteCategory.hom (limit.π (natOpInverse.matchingForget (op 1) ⋙ towerBool) A)
      (ConcreteCategory.hom (natOpInverse.matchingMap towerBool (op 1)) y) = y := fun y ↦ by
    change (natOpInverse.matchingMap towerBool (op 1) ≫ limit.π _ A) y = y
    rw [ReedyStructure.matchingMap, limit.lift_π]
    rfl
  exact Bool.noConfusion (hx1.symm.trans ((e x).symm.trans (hx2.trans (e false))))

section Fibrations

local instance : CategoryWithFibrations Type := ⟨MorphismProperty.epimorphisms _⟩

/-- Non-instance: with fibrations the surjections, `constTrue : Bool ⟶ Bool` on the point is a
map between fibrant diagrams which is not a fibrant natural transformation.
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
theorem not_isFibrantNatTrans_constTrue :
    ptInverse.IsReedyFibrant constBool ∧ ¬ ptInverse.IsFibrantNatTrans constTrue := by
  have := ptInverse.isEmpty_matchingCategory_of_deg_eq_zero ⟨⟨⟩⟩ rfl
  refine ⟨fun ⟨⟨⟩⟩ ↦ (epi_iff_surjective _).2 fun y ↦ ⟨true, by ext j; exact isEmptyElim j⟩,
    fun h ↦ not_surjective_relativeMatchingMap_constTrue ?_⟩
  exact (epi_iff_surjective _).1 (h.2.2 ⟨⟨⟩⟩)

/-- The surjections are invariant under isomorphism. -/
local instance : (fibrations Type).RespectsIso :=
  inferInstanceAs (MorphismProperty.epimorphisms Type).RespectsIso

/-- Helper lemma: the constant tower `Bool` is fibrant (fibrations := surjections).
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
theorem isReedyFibrant_towerBool : natOpInverse.IsReedyFibrant towerBool :=
  (isReedyFibrant_natOp_iff towerBool).2
    ⟨(epi_iff_surjective _).2 fun _ ↦ ⟨true, Subsingleton.elim _ _⟩,
      fun _ ↦ (epi_iff_surjective _).2 fun y ↦ ⟨y, rfl⟩⟩

/-- Helper lemma: the tower `∗ ← Bool ← Bool ← ⋯` is fibrant (fibrations := surjections).
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
theorem isReedyFibrant_towerPtBool : natOpInverse.IsReedyFibrant towerPtBool :=
  (isReedyFibrant_natOp_iff towerPtBool).2
    ⟨(epi_iff_surjective _).2 fun _ ↦ ⟨⟨true, fun _ ↦ rfl⟩, Subsingleton.elim _ _⟩,
      fun n ↦ (epi_iff_surjective _).2 fun y ↦ ⟨⟨y.1, fun h ↦ absurd h n.succ_ne_zero⟩,
        Subtype.ext (by
          change (if n = 0 then true else y.1) = y.1
          split_ifs with h
          · exact (y.2 h).symm
          · rfl)⟩⟩

/-- Non-instance: a map of fibrant towers which is pointwise a fibration (a surjection) but not a
fibrant natural transformation: `towerRho`, whose relative matching map at `1` is the diagonal.
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
theorem exists_not_isFibrantNatTrans_of_forall_fibrations :
    ∃ (X Y : ℕᵒᵖ ⥤ Type) (f : X ⟶ Y),
      natOpInverse.IsReedyFibrant X ∧ natOpInverse.IsReedyFibrant Y ∧
        (∀ n, fibrations Type (f.app n)) ∧ ¬ natOpInverse.IsFibrantNatTrans f :=
  ⟨towerBool, towerPtBool, towerRho, isReedyFibrant_towerBool, isReedyFibrant_towerPtBool,
    fun n ↦ (epi_iff_surjective _).2 (surjective_towerRho_app n),
    fun h ↦ not_surjective_relativeMatchingMap_towerRho ((epi_iff_surjective _).1 (h.2.2 _))⟩

end Fibrations

/-- Non-instance: `constTrue` on the point, between nonempty `ℐ`-structures, is not fiberwise
surjective.
Catalogue: ht-def-reedy-epimorphism. -/
theorem not_isFiberwiseSurjective_constTrue : ¬ ptInverse.IsFiberwiseSurjective constTrue :=
  fun h ↦ not_surjective_relativeMatchingMap_constTrue (h ⟨⟨⟩⟩)

/-- Non-instance: fiberwise surjectivity is stronger than pointwise surjectivity; `towerRho` is
surjective at every level, but its relative matching map at `1` is the diagonal.
Catalogue: ht-def-reedy-epimorphism. -/
theorem exists_not_isFiberwiseSurjective_of_surjective :
    ∃ (M N : ℕᵒᵖ ⥤ Type) (ρ : M ⟶ N),
      (∀ n, Function.Surjective (ρ.app n)) ∧ ¬ natOpInverse.IsFiberwiseSurjective ρ :=
  ⟨towerBool, towerPtBool, towerRho, surjective_towerRho_app,
    fun h ↦ not_surjective_relativeMatchingMap_towerRho (h _)⟩

namespace ReedyStructure

variable {C : Type u} [Category.{v} C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α) {D : Type u'} [Category.{v'} D]

/-- The identity of `a` has degree `deg a`, so it lies in `sk_{deg a} 𝒜`.
Catalogue: ht-def-skeletal-filtration-of-a-reedy-category-s-hom-functor. -/
theorem id_mem_skHom (a : C) :
    (𝟙 a : (Functor.hom C).obj (op a, a)) ∈ (r.skHom (r.deg a)).obj (op a, a) :=
  (r.degHom_id a).le

/-- Non-instance: the identity of `a` does not lie in `sk_n 𝒜` for `n < deg a`.
Catalogue: ht-def-skeletal-filtration-of-a-reedy-category-s-hom-functor. -/
theorem id_not_mem_skHom (a : C) {n : α} (hn : n < r.deg a) :
    (𝟙 a : (Functor.hom C).obj (op a, a)) ∉ (r.skHom n).obj (op a, a) := fun h ↦ by
  have h' : r.degHom (𝟙 a) ≤ n := h
  rw [r.degHom_id] at h'
  exact lt_irrefl _ (h'.trans_lt hn)

/-- Characterisation: `Fact_{≤n} f` is nonempty exactly when `f` has degree at most `n`.
Catalogue: ht-not-n-restricted-category-of-factorizations-of-a-morphism. -/
theorem exists_factorisationDegLE_iff {X Y : C} (f : X ⟶ Y) (n : α) :
    (∃ F : Factorisation f, r.factorisationDegLE f n F) ↔ r.degHom f ≤ n := by
  constructor
  · rintro ⟨F, hF⟩
    have := r.degHom_le F.ι F.π
    rw [F.ι_π] at this
    exact this.trans hF
  · intro h
    obtain ⟨Z, a, b, _, _, fac, hZ⟩ := r.exists_fac f
    refine ⟨⟨Z, a, b, fac⟩, ?_⟩
    show r.deg Z ≤ n
    rw [← hZ]
    exact h

/-- The trivial factorisation `f = f ∘ 𝟙` lies in `Fact_{≤ deg X} f`.
Catalogue: ht-not-n-restricted-category-of-factorizations-of-a-morphism. -/
theorem factorisationDegLE_deg_dom {X Y : C} (f : X ⟶ Y) :
    r.factorisationDegLE f (r.deg X) ⟨X, 𝟙 X, f, Category.id_comp f⟩ :=
  le_rfl

/-- The summand of `a` (with `deg a = n`) sends `(g, h)` to the composite `h ∘ g`.
Catalogue: ht-con-composition-map-for-representables-of-fixed-degree. -/
theorem skCompositionMap_ι_app (a x y : C) (g : x ⟶ a) (h : a ⟶ y)
    [HasCoproduct fun b : {b : C // r.deg b = r.deg a} ↦
      yoneda.obj b.1 ⊠ coyoneda.obj (op b.1)] :
    ((Sigma.ι (fun b : {b : C // r.deg b = r.deg a} ↦ yoneda.obj b.1 ⊠ coyoneda.obj (op b.1))
      ⟨a, rfl⟩ ≫ r.skCompositionMap (r.deg a)).app (op x, y) (g, h)).1 = g ≫ h := by
  rw [skCompositionMap, Sigma.ι_desc]
  rfl

/-- Every arrow `f` of degree exactly `n` is in the image of the composition map: its Reedy
factorization `f = h ∘ g` passes through an object `a` of degree `n`.
Catalogue: ht-con-composition-map-for-representables-of-fixed-degree. -/
theorem exists_skCompositionMap_app_eq (n : α)
    [HasCoproduct fun a : {a : C // r.deg a = n} ↦ yoneda.obj a.1 ⊠ coyoneda.obj (op a.1)]
    {x y : C} (f : x ⟶ y) (hf : r.degHom f = n) :
    ∃ (a : {a : C // r.deg a = n}) (g : x ⟶ a.1) (h : a.1 ⟶ y), g ≫ h = f ∧
      ((Sigma.ι (fun b : {b : C // r.deg b = n} ↦ yoneda.obj b.1 ⊠ coyoneda.obj (op b.1)) a ≫
        r.skCompositionMap n).app (op x, y) (g, h)).1 = f := by
  obtain ⟨Z, g, h, _, _, fac, hZ⟩ := r.exists_fac f
  refine ⟨⟨Z, hZ.symm.trans hf⟩, g, h, fac, ?_⟩
  rw [skCompositionMap, Sigma.ι_desc]
  exact fac

/-- The identity is not in the boundary `∂𝒜_a` of the contravariant representable.
Catalogue: ht-def-boundary-of-a-representable-presheaf-latching-matching-bound. -/
theorem id_not_mem_boundaryYoneda (a : C) : 𝟙 a ∉ (r.boundaryYoneda a).obj (op a) := fun h ↦ by
  have h' : r.degHom (𝟙 a) < r.deg a := h
  rw [r.degHom_id] at h'
  exact lt_irrefl _ h'

/-- The identity is not in the boundary `∂𝒜^a` of the covariant representable.
Catalogue: ht-def-boundary-of-a-representable-presheaf-latching-matching-bound. -/
theorem id_not_mem_boundaryCoyoneda (a : C) : 𝟙 a ∉ (r.boundaryCoyoneda a).obj a := fun h ↦ by
  have h' : r.degHom (𝟙 a) < r.deg a := h
  rw [r.degHom_id] at h'
  exact lt_irrefl _ h'

/-- A nonidentity degree-raising map `g : x ⟶ a` (degree `deg x < deg a`) lies in `∂𝒜_a`.
Catalogue: ht-def-boundary-of-a-representable-presheaf-latching-matching-bound. -/
theorem mem_boundaryYoneda_of_prop₂ {x a : C} (g : x ⟶ a) (hg : W₂ g)
    (hg' : ¬ MorphismProperty.identities C g) :
    g ∈ (r.boundaryYoneda a).obj (op x) := by
  change r.degHom g < r.deg a
  rw [r.degHom_eq (.mk x (𝟙 x) g (by simp only [Category.id_comp]) (W₁.id_mem x) hg)]
  exact r.lt₂ g hg hg'

/-- A nonidentity degree-lowering map `h : a ⟶ y` (degree `deg y < deg a`) lies in `∂𝒜^a`.
Catalogue: ht-def-boundary-of-a-representable-presheaf-latching-matching-bound. -/
theorem mem_boundaryCoyoneda_of_prop₁ {a y : C} (h : a ⟶ y) (hh : W₁ h)
    (hh' : ¬ MorphismProperty.identities C h) :
    h ∈ (r.boundaryCoyoneda a).obj y := by
  change r.degHom h < r.deg a
  rw [r.degHom_eq (.mk y h (𝟙 y) (by simp only [Category.comp_id]) hh (W₂.id_mem y))]
  exact r.lt₁ h hh hh'

/-- Degenerate case: if every object has degree `> n`, `sk_n 𝒜` is empty and `sk_n X` is
objectwise initial.
Catalogue: ht-not-n-skeleton-and-n-coskeleton-of-a-diagram. -/
theorem nonempty_isInitial_skeleton_obj [∀ (W : Cᵒᵖ ⥤ Type v) (F : C ⥤ D), HasWeightedColimit W F]
    (n : α) (hn : ∀ a, n < r.deg a) (X : C ⥤ D) (b : C) :
    Nonempty (IsInitial (((r.skeleton n).obj X).obj b)) := by
  let W := (Functor.curry.obj (r.skHom n).toFunctor).flip.obj b
  have hW : ∀ (j : Cᵒᵖ) (x : W.obj j), False := fun _ x ↦ by
    obtain ⟨Z, _, _, _, _, _, hZ⟩ := r.exists_fac x.1
    have h' : r.degHom x.1 ≤ n := x.2
    rw [hZ] at h'
    exact absurd (hn Z) (not_lt.2 h')
  show Nonempty (IsInitial (W.weightedColimObjObj X))
  exact ⟨IsInitial.ofUniqueHom
    (fun Z ↦ ((W.isLimitWeightedLimCone X.op).lift (Z := op Z)
      (fun j x ↦ (hW j x).elim) (fun _ _ x _ ↦ (hW _ x).elim)).unop)
    (fun _ _ ↦ Quiver.Hom.op_inj (Functor.weightedLimObjObj.hom_ext fun x ↦ (hW _ x).elim))⟩

/-- Degenerate case: if every object has degree `> n`, `cosk_n X` is objectwise terminal.
Catalogue: ht-not-n-skeleton-and-n-coskeleton-of-a-diagram. -/
theorem nonempty_isTerminal_coskeleton_obj [∀ (W : C ⥤ Type v) (F : C ⥤ D), HasWeightedLimit W F]
    (n : α) (hn : ∀ a, n < r.deg a) (X : C ⥤ D) (b : C) :
    Nonempty (IsTerminal (((r.coskeleton n).obj X).obj b)) := by
  let W := (Functor.curry.obj (r.skHom n).toFunctor).obj (op b)
  have hW : ∀ (j : C) (x : W.obj j), False := fun _ x ↦ by
    obtain ⟨Z, _, _, _, _, _, hZ⟩ := r.exists_fac x.1
    have h' : r.degHom x.1 ≤ n := x.2
    rw [hZ] at h'
    exact absurd (hn Z) (not_lt.2 h')
  show Nonempty (IsTerminal (W.weightedLimObjObj X))
  exact ⟨IsTerminal.ofUniqueHom
    (fun Z ↦ (W.isLimitWeightedLimCone X).lift (Z := Z)
      (fun j x ↦ (hW j x).elim) (fun _ _ x _ ↦ (hW _ x).elim))
    (fun _ _ ↦ Functor.weightedLimObjObj.hom_ext fun x ↦ (hW _ x).elim)⟩

/-- Positive case: at an object `b` of degree `≤ n`, the identity of `b` lies in the weight
`sk_n 𝒜(-, b)`, so a point of `X_b` gives a point of `(sk_n X)_b`. The constant-initial functor
fails this.
Catalogue: ht-not-n-skeleton-and-n-coskeleton-of-a-diagram. -/
theorem nonempty_skeleton_obj_of_deg_le
    [∀ (W : Cᵒᵖ ⥤ Type v) (F : C ⥤ Type v), HasWeightedColimit W F]
    (n : α) (X : C ⥤ Type v) (b : C) (hb : r.deg b ≤ n) (x : X.obj b) :
    Nonempty (((r.skeleton n).obj X).obj b) :=
  ⟨(((Functor.curry.obj (r.skHom n).toFunctor).flip.obj b).weightedColimObjObjι X
    (j := b) ⟨𝟙 b, (r.degHom_id b).le.trans hb⟩) x⟩

/-- Positive case: at an object `b` of degree `≤ n`, the identity of `b` lies in the weight
`sk_n 𝒜(b, -)`, so `(cosk_n X)_b` projects to `X_b` and is empty when `X_b` is. The
constant-terminal functor fails this.
Catalogue: ht-not-n-skeleton-and-n-coskeleton-of-a-diagram. -/
theorem isEmpty_coskeleton_obj_of_deg_le
    [∀ (W : C ⥤ Type v) (F : C ⥤ Type v), HasWeightedLimit W F]
    (n : α) (X : C ⥤ Type v) (b : C) (hb : r.deg b ≤ n) (hX : IsEmpty (X.obj b)) :
    IsEmpty (((r.coskeleton n).obj X).obj b) :=
  ⟨fun y ↦ hX.false
    ((((Functor.curry.obj (r.skHom n).toFunctor).obj (op b)).weightedLimObjObjπ X
      (j := b) ⟨𝟙 b, (r.degHom_id b).le.trans hb⟩) y)⟩

section Tau

variable (n : α)
  [∀ F : (ObjectProperty.FullSubcategory fun a : C ↦ r.deg a ≤ n) ⥤ D,
    (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).HasPointwiseLeftKanExtension F]
  [∀ F : (ObjectProperty.FullSubcategory fun a : C ↦ r.deg a ≤ n) ⥤ D,
    (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).HasPointwiseRightKanExtension F]

/-- Restricted to `𝒜_{≤n}`, the comparison `τ_n : sk_n X ⟶ cosk_n X` is an isomorphism.
Catalogue: ht-con-canonical-comparison-map-between-skeleton-and-coskeleton. -/
theorem isIso_whiskerLeft_skToCosk (X : C ⥤ D) :
    IsIso (Functor.whiskerLeft (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)
      ((r.skToCosk n).app X)) := by
  have h1 :=
    ((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).lanAdjunction D).right_triangle_components X
  have h2 :=
    ((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).ranAdjunction D).left_triangle_components X
  change IsIso (((Functor.whiskeringLeft _ _ D).obj (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)).map
      (((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).lanAdjunction D).counit.app X) ≫
    ((Functor.whiskeringLeft _ _ D).obj (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)).map
      (((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).ranAdjunction D).unit.app X))
  have hB : ((Functor.whiskeringLeft _ _ D).obj (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)).map
      (((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).ranAdjunction D).unit.app X) =
      inv (((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).ranAdjunction D).counit.app
        (((Functor.whiskeringLeft _ _ D).obj
          (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)).obj X)) := by
    rw [← cancel_mono (((ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).ranAdjunction D).counit.app
      (((Functor.whiskeringLeft _ _ D).obj (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)).obj X)),
      h2, IsIso.inv_hom_id]
    rfl
  rw [IsIso.eq_inv_of_hom_inv_id h1, hB]
  infer_instance

/-- At an object `a` of degree `≤ n`, the component `(τ_n)_a` is an isomorphism.
Catalogue: ht-con-canonical-comparison-map-between-skeleton-and-coskeleton. -/
theorem isIso_skToCosk_app_app (X : C ⥤ D) (a : C) (ha : r.deg a ≤ n) :
    IsIso (((r.skToCosk n).app X).app a) := by
  have := r.isIso_whiskerLeft_skToCosk n X
  exact inferInstanceAs (IsIso ((Functor.whiskerLeft (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n)
    ((r.skToCosk n).app X)).app ⟨a, ha⟩))

end Tau

/-- Identities are Reedy in the isomorphisms: every relative matching map of `𝟙 X` is invertible.
Catalogue: ht-def-reedy-weak-factorization-system. -/
theorem reedyRight_isomorphisms_id [∀ (X : C ⥤ D) i, HasLimit (r.matchingForget i ⋙ X)]
    [∀ {X Y : C ⥤ D} (f : X ⟶ Y) i,
      HasPullback (limMap (Functor.whiskerLeft (r.matchingForget i) f)) (r.matchingMap Y i)]
    (X : C ⥤ D) : r.reedyRight (MorphismProperty.isomorphisms D) (𝟙 X) := fun i ↦ by
  show IsIso _
  have hf : limMap (Functor.whiskerLeft (r.matchingForget i) (𝟙 X)) = 𝟙 _ :=
    limit.hom_ext fun j ↦ by
      rw [limMap_π]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have : IsIso (limMap (Functor.whiskerLeft (r.matchingForget i) (𝟙 X))) := by
    rw [hf]; infer_instance
  have e : r.relativeMatchingMap i (𝟙 X) ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  exact ⟨⟨pullback.snd _ _, e, by
    rw [← cancel_mono (pullback.snd _ _), Category.assoc, e]
    simp only [Category.comp_id, Category.id_comp]⟩⟩

/-- Identities are Reedy in the isomorphisms: every relative latching map of `𝟙 X` is invertible.
Catalogue: ht-def-reedy-weak-factorization-system. -/
theorem reedyLeft_isomorphisms_id [∀ (X : C ⥤ D) i, HasColimit (r.latchingForget i ⋙ X)]
    [∀ {X Y : C ⥤ D} (f : X ⟶ Y) i,
      HasPushout (r.latchingMap X i) (colimMap (Functor.whiskerLeft (r.latchingForget i) f))]
    (X : C ⥤ D) : r.reedyLeft (MorphismProperty.isomorphisms D) (𝟙 X) := fun i ↦ by
  show IsIso _
  have hf : colimMap (Functor.whiskerLeft (r.latchingForget i) (𝟙 X)) = 𝟙 _ :=
    colimit.hom_ext fun j ↦ by
      rw [ι_colimMap]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  have : IsIso (colimMap (Functor.whiskerLeft (r.latchingForget i) (𝟙 X))) := by
    rw [hf]; infer_instance
  have e : pushout.inl _ _ ≫ r.relativeLatchingMap i (𝟙 X) = 𝟙 _ := pushout.inl_desc _ _ _
  exact ⟨⟨pushout.inl _ _, by
    rw [← cancel_epi (pushout.inl _ _), ← Category.assoc, e]
    simp only [Category.comp_id, Category.id_comp], e⟩⟩

end ReedyStructure

/-- Non-instance: a pointwise surjection of towers which is not Reedy in the surjections
(`towerRho`, whose relative matching map at `1` is the diagonal).
Catalogue: ht-def-reedy-weak-factorization-system. -/
theorem exists_not_reedyRight_epimorphisms_of_surjective :
    ∃ (M N : ℕᵒᵖ ⥤ Type) (ρ : M ⟶ N), (∀ n, Function.Surjective (ρ.app n)) ∧
      ¬ natOpInverse.reedyRight (MorphismProperty.epimorphisms Type) ρ :=
  ⟨towerBool, towerPtBool, towerRho, surjective_towerRho_app,
    fun h ↦ not_surjective_relativeMatchingMap_towerRho ((epi_iff_surjective _).1 (h _))⟩

/-- The diagram `∅ → ∗ → ∗ → ⋯` on the direct category `ω = ωᵒᵖᵒᵖ`. -/
def dirEmptyPt : ℕᵒᵖᵒᵖ ⥤ Type where
  obj n := {_u : PUnit.{1} // n.unop.unop ≠ 0}
  map f := TypeCat.ofHom fun x ↦
    ⟨x.1, fun h ↦ x.2 (Nat.le_zero.mp (h ▸ leOfHom f.unop.unop))⟩

/-- The unique map from `dirEmptyPt` to the constant diagram `∗`. -/
def dirToPt : dirEmptyPt ⟶ (Functor.const _).obj PUnit.{1} where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit

/-- Non-instance: on the direct category `ω`, the pointwise injection `dirToPt` (`∅ → ∗` at `0`)
is not Reedy in the monomorphisms: its relative latching map at `1` is `∗ ⊔ ∗ ⟶ ∗`.
Catalogue: ht-def-reedy-weak-factorization-system. -/
theorem exists_not_reedyLeft_monomorphisms_of_injective :
    ∃ (X Y : ℕᵒᵖᵒᵖ ⥤ Type) (f : X ⟶ Y), (∀ n, Function.Injective (f.app n)) ∧
      ¬ natOpInverse.op.reedyLeft (MorphismProperty.monomorphisms Type) f := by
  refine ⟨dirEmptyPt, _, dirToPt, fun _ _ _ _ ↦ Subtype.ext (Subsingleton.elim _ _), fun h ↦ ?_⟩
  have hinj := (mono_iff_injective _).1 (h (op (op 1)))
  let B : natOpInverse.op.LatchingCategory (op (op 1)) :=
    ⟨Over.mk (Y := ⟨op (op 0)⟩) ⟨(homOfLE (Nat.zero_le 1)).op.op, trivial⟩,
      fun h ↦ by obtain ⟨_⟩ := h⟩
  have hdeg : ∀ j : natOpInverse.op.LatchingCategory (op (op 1)),
      j.obj.left.obj.unop.unop = 0 := by
    rintro ⟨⟨⟨⟨⟨j⟩⟩⟩, _, ⟨g, _⟩⟩, hg⟩
    refine Nat.lt_one_iff.mp (lt_of_le_of_ne (leOfHom g.unop.unop) fun h ↦ hg ?_)
    change j = 1 at h
    subst h
    obtain rfl : g = 𝟙 _ := Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    exact ⟨_⟩
  let φ := pushout.desc (TypeCat.ofHom fun _ ↦ false) (TypeCat.ofHom fun _ ↦ true)
    (colimit.hom_ext fun j ↦ by
      ext x
      exact (x.2 (hdeg j)).elim :
      natOpInverse.op.latchingMap dirEmptyPt (op (op 1)) ≫ TypeCat.ofHom (fun _ ↦ false) =
        colimMap (Functor.whiskerLeft (natOpInverse.op.latchingForget (op (op 1))) dirToPt) ≫
          TypeCat.ofHom (fun _ ↦ true))
  let ℓ := natOpInverse.op.latchingMap dirEmptyPt (op (op 1))
  let c := colimMap (Functor.whiskerLeft (natOpInverse.op.latchingForget (op (op 1))) dirToPt)
  let a : pushout ℓ c := ConcreteCategory.hom (pushout.inl ℓ c)
    (⟨PUnit.unit, one_ne_zero⟩ : dirEmptyPt.obj (op (op 1)))
  let b : pushout ℓ c := ConcreteCategory.hom (pushout.inr ℓ c)
    (ConcreteCategory.hom (colimit.ι (natOpInverse.op.latchingForget (op (op 1)) ⋙
      (Functor.const _).obj PUnit.{1}) B) PUnit.unit)
  have hab : a = b := hinj (Subsingleton.elim (α := PUnit) _ _)
  have e1 := ConcreteCategory.congr_hom (pushout.inl_desc _ _ _ : pushout.inl ℓ c ≫ φ = _)
    (⟨PUnit.unit, one_ne_zero⟩ : dirEmptyPt.obj (op (op 1)))
  have e2 := ConcreteCategory.congr_hom (pushout.inr_desc _ _ _ : pushout.inr ℓ c ≫ φ = _)
    (ConcreteCategory.hom (colimit.ι (natOpInverse.op.latchingForget (op (op 1)) ⋙
      (Functor.const _).obj PUnit.{1}) B) PUnit.unit)
  exact Bool.noConfusion (e1.symm.trans ((congrArg (ConcreteCategory.hom φ) hab).trans e2))

end HomotopicalAlgebra

/-- The standard `n`-simplex is `n`-skeletal.
Catalogue: ht-def-n-skeletal-simplicial-set-n-coskeletal-simplicial-set. -/
theorem SSet.hasDimensionLE_stdSimplex (n : ℕ) : (Δ[n] : SSet.{u}).HasDimensionLE n :=
  inferInstance

/-- Degenerate case: the empty simplicial set is `n`-skeletal for every `n`.
Catalogue: ht-def-n-skeletal-simplicial-set-n-coskeletal-simplicial-set. -/
theorem SSet.hasDimensionLE_empty (n : ℕ) :
    SSet.HasDimensionLE ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}) n := by
  have := (SSet.notNonempty_iff_hasDimensionLT_zero
    ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1})).1 fun ⟨x⟩ ↦ x.elim
  exact SSet.hasDimensionLT_of_le _ 0 (n + 1)

/-- Non-instance: the standard `1`-simplex is not `0`-skeletal (its nondegenerate `1`-simplex).
Catalogue: ht-def-n-skeletal-simplicial-set-n-coskeletal-simplicial-set. -/
theorem SSet.not_hasDimensionLE_stdSimplex_one : ¬ (Δ[1] : SSet.{u}).HasDimensionLE 0 :=
  fun h ↦ SSet.stdSimplex.not_hasDimensionLT 1 h
