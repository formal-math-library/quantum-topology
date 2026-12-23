/-
Tests for the simplicial set of families of disc-like open subsets of an interval.
-/
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.IntervalOperad
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for disc-like open subsets of intervals

* The basic intervals of the line are the non-empty open intervals; those of `[-1, 1]` are the
  intervals `[-1, a)`, `(a, b)` and `(b, 1]`, the basic subintervals of ⊗-excision, and the
  disc-like open subsets of `[-1, 1]` are those of ⊗-excision.
* In the category of families, there is a morphism over the identity of `⟨1⟩` exactly for an
  inclusion, the inclusion of two disjoint intervals in a third gives a morphism over the fold
  map, two overlapping intervals give none, and the coCartesian edges are the disjoint unions.
* The inert edges: a family has a coCartesian edge to each of its members, over the map of
  pointed finite sets that sends the other indices to the base point
  (`exists_hom_rho_isCoCartesianEdge`, `exists_hom_pair_fst`); the union of two disjoint
  disc-like open subsets is one (`isDiscLike_union`).
* The disc-like open subsets are the objects of a category that is a partially ordered set:
  there is a morphism exactly for an inclusion, and at most one, and isomorphic objects are
  equal; the half-line at an end point is an object and a compact interval is not; the
  one-member families embed it in the category of families, over the pointed set `⟨1⟩`.
* Every finite subset of `[-1, 1]` lies in a disk (`exists_disc_Icc_finite_subset`), while no
  single basic interval contains both end points (`not_isBasic_Icc_of_mem`): the disks have
  to be finite disjoint unions.
* The disks of the line that contain a given point are directed downwards
  (`exists_isBasic_subset_inter`).
* The operations of the coloured operad: a family has a morphism to a one-member family over
  the constant map exactly when its members are pairwise disjoint subsets of the target
  (`exists_hom_of_single_iff`).  The image of an open embedding in `J` of a non-empty connected
  space that is not compact, such as the line or a half-line, is a basic interval
  (`isBasic_image_range_of_isOpenEmbedding`).
-/

namespace FactorizationHomology

namespace IntervalOperadSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
  InfinityCat IntervalOp

/-! ### Basic intervals and disc-like open subsets -/

/-- The basic intervals of the real line are the non-empty open sets that are intervals. -/
theorem isBasic_univ_iff_isOpen {U : Set ℝ} :
    IsBasic univ U ↔ U.Nonempty ∧ U.OrdConnected ∧ IsOpen U :=
  isBasic_univ_iff

/-- A non-empty bounded open interval is a basic interval of the line. -/
theorem isBasic_univ_Ioo {a b : ℝ} (h : a < b) : IsBasic univ (Ioo a b) :=
  isBasic_univ_iff.2 ⟨nonempty_Ioo.2 h, ordConnected_Ioo, isOpen_Ioo⟩

/-- The line is a basic interval of itself. -/
theorem isBasic_univ_univ : IsBasic univ (univ : Set ℝ) :=
  isBasic_univ_iff.2 ⟨univ_nonempty, ordConnected_univ, isOpen_univ⟩

/-- A closed bounded interval is not a basic interval of the line. -/
theorem not_isBasic_univ_Icc (a b : ℝ) : ¬ IsBasic univ (Icc a b) :=
  fun h => h.2.2.2.2 isCompact_Icc

/-- The empty set is not a basic interval. -/
theorem not_isBasic_empty (J : Set ℝ) : ¬ IsBasic J ∅ :=
  fun h => Set.not_nonempty_empty h.2.1

/-- The basic intervals of `[-1, 1]` are the basic subintervals of ⊗-excision: the intervals
`[-1, a)`, `(a, b)` and `(b, 1]`. -/
theorem isBasic_Icc_iff_isCollarInterval {U : Set ℝ} :
    IsBasic (Icc (-1 : ℝ) 1) U ↔ IsExcisive.IsCollarInterval U :=
  isBasic_Icc_iff

/-- The disc-like open subsets of `[-1, 1]` are those of ⊗-excision. -/
theorem isDiscLike_Icc_iff_isDiscLike {U : Set ℝ} :
    IsDiscLike (Icc (-1 : ℝ) 1) U ↔ IsExcisive.IsDiscLike U :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (forall_congr' fun _ => isBasic_Icc_iff) Iff.rfl

/-- A disc-like open subset of the line is open. -/
theorem isOpen_of_isDiscLike_univ {U : Set ℝ} (h : IsDiscLike univ U) : IsOpen U := by
  obtain ⟨O, hO, rfl⟩ := h.exists_isOpen
  rwa [inter_univ]

/-- A closed bounded interval that is not empty is not a disc-like open subset of the line. -/
theorem not_isDiscLike_univ_Icc {a b : ℝ} (h : a ≤ b) : ¬ IsDiscLike univ (Icc a b) :=
  fun hd => not_isCompact_of_isOpen (nonempty_Icc.2 h) (isOpen_of_isDiscLike_univ hd)
    isCompact_Icc

/-- The interval `[-1, 1]` is not a disc-like open subset of itself. -/
theorem not_isDiscLike_Icc_self : ¬ IsDiscLike (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
  fun h => (h.isBasic_of_isPreconnected (nonempty_Icc.2 (by norm_num)) isPreconnected_Icc).2.2.2.2
    isCompact_Icc

/-- A half-open interval is not a disc-like open subset of the line: it is not open. -/
theorem not_isDiscLike_univ_Ico : ¬ IsDiscLike univ (Ico (0 : ℝ) 1) := fun h =>
  absurd ((isOpen_of_isDiscLike_univ h).mem_nhds (left_mem_Ico.2 zero_lt_one))
    (by simp [Ico_mem_nhds_iff])

/-- The empty set is a disc-like open subset of every `J`: the empty union. -/
theorem isDiscLike_empty_of (J : Set ℝ) : IsDiscLike J ∅ :=
  isDiscLike_empty J

/-- The union of two disjoint open intervals is a disc-like open subset of the line. -/
theorem isDiscLike_univ_union_Ioo : IsDiscLike univ (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) :=
  ⟨2, ![Ioo 0 1, Ioo 2 3], fun i => by
      fin_cases i
      · exact isBasic_univ_Ioo zero_lt_one
      · exact isBasic_univ_Ioo (by norm_num), fun i j hij => by
      have key : Disjoint (Ioo (0 : ℝ) 1) (Ioo 2 3) :=
        Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact key
      · exact key.symm
      · exact absurd rfl hij, by
      ext x
      simp [Fin.exists_fin_two]⟩

/-- The union of two disjoint disc-like open subsets of `J` is a disc-like open subset of `J`:
the disjoint union of two disjoint disks is a disk. -/
theorem isDiscLike_union {J U V : Set ℝ} (hU : IsDiscLike J U) (hV : IsDiscLike J V)
    (h : Disjoint U V) : IsDiscLike J (U ∪ V) := by
  have h2 : IsDiscLike J (⋃ i, ![U, V] i) := IsDiscLike.iUnion
    (fun i => by fin_cases i <;> assumption) fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.symm
      · exact absurd rfl hij
  have h3 : (⋃ i, ![U, V] i) = U ∪ V := by
    ext x
    simp [Fin.exists_fin_two]
  exact h3 ▸ h2

/-! ### The category of families -/

universe u

/-- There is a morphism between two one-member families over the identity of `⟨1⟩` exactly
when the first member is contained in the second. -/
theorem exists_hom_single_iff {J U U' : Set ℝ} (hU : IsDiscLike J U) (hU' : IsDiscLike J U') :
    (∃ f : Fam.single.{u} hU ⟶ Fam.single hU', f.down.1 = some) ↔ U ⊆ U' :=
  ⟨fun ⟨f, hf⟩ => f.down.2.2 0 0 (by rw [hf]), fun h => ⟨Fam.homMk some
    ⟨fun i i' _ _ _ hne => absurd (Subsingleton.elim i i') hne, fun _ _ _ => h⟩, rfl⟩⟩

/-- The multiplication: the two disjoint intervals `(0, 1)` and `(2, 3)` and the interval
`(0, 3)` that contains them give a morphism over the fold map from `⟨2⟩` to `⟨1⟩`. -/
theorem exists_hom_pair_fold :
    ∃ f : Fam.of.{u} ![⟨Ioo (0 : ℝ) 1, (isBasic_univ_Ioo zero_lt_one).isDiscLike⟩,
        ⟨Ioo (2 : ℝ) 3, (isBasic_univ_Ioo (by norm_num)).isDiscLike⟩] ⟶
        Fam.single (isBasic_univ_Ioo (show (0 : ℝ) < 3 by norm_num)).isDiscLike,
      f.down.1 = fun _ => some 0 := by
  refine ⟨Fam.homMk (fun _ => some 0) ⟨fun i i' _ _ _ hne => ?_, fun i _ _ => ?_⟩, rfl⟩
  · have key : Disjoint (Ioo (0 : ℝ) 1) (Ioo 2 3) :=
      Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hne
    · exact key
    · exact key.symm
    · exact absurd rfl hne
  · fin_cases i
    · exact fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    · exact fun x hx => ⟨by linarith [hx.1], hx.2⟩

/-- Two overlapping intervals have no morphism over the fold map to an interval that contains
them: the operations of the operad take pairwise disjoint intervals. -/
theorem not_exists_hom_pair_fold_of_overlap :
    ¬ ∃ f : Fam.of.{u} ![⟨Ioo (0 : ℝ) 2, (isBasic_univ_Ioo (by norm_num)).isDiscLike⟩,
        ⟨Ioo (1 : ℝ) 3, (isBasic_univ_Ioo (by norm_num)).isDiscLike⟩] ⟶
        Fam.single (isBasic_univ_Ioo (show (0 : ℝ) < 3 by norm_num)).isDiscLike,
      f.down.1 = fun _ => some 0 := by
  rintro ⟨f, hf⟩
  have h := f.down.2.1 0 1 0 (by rw [hf]) (by rw [hf]) (by decide)
  exact Set.disjoint_left.1 h (show (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 by norm_num [Ioo])
    (show (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 3 by norm_num [Ioo])

/-- Example of an inert edge: the family of the two intervals `(0, 1)` and `(2, 3)` has a
morphism to the one-member family `(0, 1)` that keeps the first interval and sends the index
of the second, which is not empty, to the base point. -/
theorem exists_hom_pair_fst :
    ∃ f : Fam.of.{u} ![⟨Ioo (0 : ℝ) 1, (isBasic_univ_Ioo zero_lt_one).isDiscLike⟩,
        ⟨Ioo (2 : ℝ) 3, (isBasic_univ_Ioo (by norm_num)).isDiscLike⟩] ⟶
        Fam.single (isBasic_univ_Ioo (show (0 : ℝ) < 1 by norm_num)).isDiscLike,
      f.down.1 = ![some 0, none] := by
  refine ⟨Fam.homMk ![some 0, none] ⟨fun i i' j hi hi' hne => ?_, fun i j hi => ?_⟩, rfl⟩
  · fin_cases i <;> fin_cases i'
    · exact absurd rfl hne
    · simp at hi'
    · simp at hi
    · simp at hi
  · fin_cases i
    · exact subset_rfl
    · simp at hi

/-- The coCartesian edges of the simplicial set of families of disc-like open subsets are the
disjoint unions: an edge is coCartesian exactly when every member of its target is the union
of the members of its source that are sent to it. -/
theorem isCoCartesianEdge_mk₁_iff_iUnion {J : Set ℝ} {X Y : Fam.{0} J} (f : X ⟶ Y) :
    IsCoCartesianEdge (IntervalOp.proj.{0} J) (ComposableArrows.mk₁ f) ↔
      ∀ j, Y.mem j = ⋃ i, ⋃ (_ : f.down.1 i = some j), X.mem i :=
  Fam.isCoCartesianEdge_mk₁_iff f

/-- The inert edges.  For every member `U_i` of a family there is a morphism from the family
to the one-member family `(U_i)` over the map `ρ^i` of pointed finite sets, which sends the
index `i` to the one index of the target and every other index to the base point, and its
edge is coCartesian.  So a morphism is not defined on all indices: it may forget members. -/
theorem exists_hom_rho_isCoCartesianEdge {J : Set ℝ} (X : Fam.{0} J) (i : Fin X.card) :
    ∃ f : X ⟶ Fam.of (fun _ : Fin 1 => X.down.2 i),
      (f.down.1 = fun i' => if i' = i then some 0 else none) ∧
        IsCoCartesianEdge (IntervalOp.proj.{0} J) (ComposableArrows.mk₁ f) := by
  refine ⟨Fam.homMk (fun i' => if i' = i then some 0 else none)
    ⟨fun i₁ i₂ j h₁ h₂ hne => ?_, fun i' j h => ?_⟩, rfl, ?_⟩
  · have e₁ : i₁ = i := by
      by_contra hc
      simp [hc] at h₁
    have e₂ : i₂ = i := by
      by_contra hc
      simp [hc] at h₂
    exact absurd (e₁.trans e₂.symm) hne
  · have e : i' = i := by
      by_contra hc
      simp [hc] at h
    subst e
    exact subset_rfl
  · refine (isCoCartesianEdge_mk₁_iff_iUnion _).2 fun j => ?_
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      exact ⟨i, by simp [Subsingleton.elim j 0], hx⟩
    · rintro ⟨i', hi', hx⟩
      have e : i' = i := by
        by_contra hc
        simp [hc] at hi'
      subst e
      exact hx

/-- The structure map sends the vertex of a one-member family to the pointed set `⟨1⟩`. -/
theorem proj_app_pt {J U : Set ℝ} (hU : IsDiscLike J U) :
    (IntervalOp.proj.{u} J).app _ (pt hU) = NFin.pt 1 :=
  rfl

/-! ### The category of disc-like open subsets, a partially ordered set -/

/-- The objects of the category of disks in `J` are the disc-like open subsets of `J`. -/
theorem exists_disc_iff {J U : Set ℝ} : (∃ X : Disc.{u} J, X.down.1 = U) ↔ IsDiscLike J U :=
  ⟨fun ⟨X, h⟩ => h ▸ X.down.2, fun h => ⟨⟨⟨U, h⟩⟩, rfl⟩⟩

/-- A disk in `J` is recorded by its image: two objects with the same set are equal. -/
theorem disc_ext {J : Set ℝ} {X Y : Disc.{u} J} (h : X.down.1 = Y.down.1) : X = Y :=
  ULift.ext _ _ (Subtype.ext h)

/-- A connected disk in `J` that is not empty is a single basic interval of `J`: these are
the disks of the partially ordered set of single disks. -/
theorem isBasic_of_isPreconnected_disc {J : Set ℝ} (X : Disc.{u} J) (hne : X.down.1.Nonempty)
    (hc : _root_.IsPreconnected X.down.1) : IsBasic J X.down.1 :=
  X.down.2.isBasic_of_isPreconnected hne hc

/-- The half-open interval `[-1, 0)` is a disk in `[-1, 1]`: a half-line at the end point. -/
theorem exists_disc_Icc_Ico : ∃ X : Disc.{u} (Icc (-1 : ℝ) 1), X.down.1 = Ico (-1 : ℝ) 0 :=
  exists_disc_iff.2 (isBasic_Icc_iff.2 (Or.inl ⟨0, by norm_num, by norm_num, rfl⟩)).isDiscLike

/-- The union of the two disjoint intervals `(0, 1)` and `(2, 3)` is a disk in the line: the
objects are finite disjoint unions of intervals, not only single intervals. -/
theorem exists_disc_univ_union_Ioo :
    ∃ X : Disc.{u} univ, X.down.1 = Ioo (0 : ℝ) 1 ∪ Ioo 2 3 :=
  exists_disc_iff.2 isDiscLike_univ_union_Ioo

/-- The closed interval `[-1, 1]` is not a disk in itself: a disk is not compact. -/
theorem not_exists_disc_Icc_self :
    ¬ ∃ X : Disc.{u} (Icc (-1 : ℝ) 1), X.down.1 = Icc (-1 : ℝ) 1 :=
  fun h => not_isDiscLike_Icc_self (exists_disc_iff.1 h)

/-- The half-open interval `[0, 1)` is not a disk in the line, where no point is a boundary
point. -/
theorem not_exists_disc_univ_Ico : ¬ ∃ X : Disc.{u} univ, X.down.1 = Ico (0 : ℝ) 1 :=
  fun h => not_isDiscLike_univ_Ico (exists_disc_iff.1 h)

/-- Every finite subset of `[-1, 1]` lies in a disk of `[-1, 1]`: the interval with a point
of its interior removed that is not in the subset, a union of two half-lines at the end
points. -/
theorem exists_disc_Icc_finite_subset {S : Set ℝ} (hS : S.Finite) (hSJ : S ⊆ Icc (-1 : ℝ) 1) :
    ∃ X : Disc.{u} (Icc (-1 : ℝ) 1), S ⊆ X.down.1 := by
  obtain ⟨c, hc, hcS⟩ := ((Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).sdiff hS).nonempty
  obtain ⟨X, hX⟩ := exists_disc_iff.{u}.2 (isDiscLike_Ico_union_Ioc hc.1 le_rfl hc.2)
  refine ⟨X, fun x hx => ?_⟩
  rw [hX]
  rcases lt_or_gt_of_ne (show x ≠ c from fun h => hcS (h ▸ hx)) with h | h
  · exact Or.inl ⟨(hSJ hx).1, h⟩
  · exact Or.inr ⟨h, (hSJ hx).2⟩

/-- No single basic interval of `[-1, 1]` contains both end points: it would be the whole
interval, which is compact.  So a disk around the two end points has two components, and the
disks have to be the finite disjoint unions of basic intervals. -/
theorem not_isBasic_Icc_of_mem {U : Set ℝ} (h1 : (-1 : ℝ) ∈ U) (h2 : (1 : ℝ) ∈ U) :
    ¬ IsBasic (Icc (-1 : ℝ) 1) U := fun h => by
  have hU : U = Icc (-1 : ℝ) 1 := Subset.antisymm h.1 (h.2.2.1.out h1 h2)
  exact h.2.2.2.2 (hU ▸ isCompact_Icc)

/-- The disks of the line that contain a given point are directed downwards: two of them
contain a common third, a single open interval around the point. -/
theorem exists_isBasic_subset_inter {U V : Set ℝ} (hU : IsDiscLike univ U)
    (hV : IsDiscLike univ V) {x : ℝ} (hxU : x ∈ U) (hxV : x ∈ V) :
    ∃ W, IsBasic univ W ∧ x ∈ W ∧ W ⊆ U ∩ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_of_isDiscLike_univ hU).inter (isOpen_of_isDiscLike_univ hV)) x ⟨hxU, hxV⟩
  refine ⟨Ioo (x - ε) (x + ε), isBasic_univ_Ioo (by linarith), ⟨by linarith, by linarith⟩, ?_⟩
  rw [← Real.ball_eq_Ioo]
  exact hball

/-- There is a morphism between two disc-like open subsets exactly when the first is contained
in the second. -/
theorem nonempty_disc_hom_iff {J : Set ℝ} (X Y : Disc.{u} J) :
    Nonempty (X ⟶ Y) ↔ X.down.1 ⊆ Y.down.1 :=
  ⟨fun ⟨a⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- Two morphisms between the same disc-like open subsets are equal. -/
theorem disc_hom_subsingleton {J : Set ℝ} (X Y : Disc.{u} J) (a b : X ⟶ Y) : a = b :=
  ULift.ext _ _ (Subsingleton.elim _ _)

/-- The empty set is the least disk in `J`: it has a morphism to every other. -/
theorem nonempty_disc_hom_empty {J : Set ℝ} {X : Disc.{u} J} (hX : X.down.1 = ∅)
    (Y : Disc.{u} J) : Nonempty (X ⟶ Y) :=
  ⟨⟨⟨hX ▸ empty_subset _⟩⟩⟩

/-- There is no morphism from the interval `(0, 2)` to the interval `(1, 3)`. -/
theorem isEmpty_disc_hom_Ioo {X Y : Disc.{u} univ} (hX : X.down.1 = Ioo (0 : ℝ) 2)
    (hY : Y.down.1 = Ioo (1 : ℝ) 3) : IsEmpty (X ⟶ Y) :=
  ⟨fun a => absurd (hY ▸ a.down.down (hX ▸ (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 by
    norm_num [Ioo]))).1 (by norm_num)⟩

/-- No isotopy equivalence is inverted: isomorphic disks in `J` are equal. -/
theorem eq_of_disc_iso {J : Set ℝ} {X Y : Disc.{u} J} (e : X ≅ Y) : X = Y :=
  disc_ext (subset_antisymm e.hom.down.down e.inv.down.down)

/-- The inclusion of the interval `(0, 1)` in the interval `(0, 2)`, an isotopy equivalence, is
not an isomorphism of the category of disks in the line. -/
theorem not_isIso_disc_hom_Ioo {X Y : Disc.{u} univ} (hX : X.down.1 = Ioo (0 : ℝ) 1)
    (hY : Y.down.1 = Ioo (0 : ℝ) 2) (a : X ⟶ Y) : ¬ IsIso a := fun h =>
  absurd (hX ▸ (inv a).down.down (hY ▸ (show (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 by
    norm_num [Ioo]))).2 (by norm_num)

/-- The functor of one-member families sends a disc-like open subset to the family with that
one member, and an inclusion to the morphism over the identity of `⟨1⟩`. -/
theorem single_obj_mem {J : Set ℝ} (X : Disc.{u} J) :
    ((Disc.single J).obj X).card = 1 ∧ ∀ i, ((Disc.single J).obj X).mem i = X.down.1 :=
  ⟨rfl, fun _ => rfl⟩

theorem single_map_down {J : Set ℝ} {X Y : Disc.{u} J} (a : X ⟶ Y) :
    ((Disc.single J).map a).down.1 = some :=
  rfl

/-- The morphisms between two one-member families that come from the category of disks in
`J` are those over the identity of `⟨1⟩`, and each comes from one morphism only. -/
theorem exists_single_map_eq_iff {J : Set ℝ} {X Y : Disc.{u} J}
    (f : (Disc.single J).obj X ⟶ (Disc.single J).obj Y) :
    (∃ a : X ⟶ Y, (Disc.single J).map a = f) ↔ f.down.1 = some :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl,
    fun h => ⟨⟨⟨f.down.2.2 (0 : Fin 1) (0 : Fin 1) (congrFun h _)⟩⟩, Fam.hom_ext h.symm⟩⟩

/-- The nerve of the category of disks in `J` lies over the pointed set `⟨1⟩` in the simplicial
set of families. -/
theorem nerveMap_single_comp_proj (J : Set ℝ) :
    nerveMap (Disc.single.{u} J) ≫ (IntervalOp.{u} J).2 = SSet.const (NFin.pt 1) := by
  ext n σ
  exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The simplicial set of families is the nerve of the category of families, so its vertices
are the families, and the vertex of a one-member family is that family. -/
theorem nerveEquiv_pt {J U : Set ℝ} (hU : IsDiscLike J U) :
    nerveEquiv (pt.{u} hU) = Fam.single hU :=
  rfl

/-- The inclusion edge goes from the smaller set to the larger one. -/
theorem inclEdge_edge {J U U' : Set ℝ} (hU : IsDiscLike J U) (hU' : IsDiscLike J U')
    (h : U ⊆ U') :
    (inclEdge.{u} hU hU' h).edge = ComposableArrows.mk₁ (Fam.homMk (X := Fam.single hU)
      (Y := Fam.single hU') some (Fam.isAdmissible_some_single hU hU' h)) :=
  rfl

/-- The operations of the coloured operad of disks: there is a morphism from the family
`(V_i)_{i < k}` to the one-member family `U` over the map that sends every index to the one
index of the target exactly when the `V_i` are pairwise disjoint subsets of `U`. -/
theorem exists_hom_of_single_iff {J : Set ℝ} {k : ℕ}
    (V : Fin k → {U : Set ℝ // IsDiscLike J U}) {U : Set ℝ} (hU : IsDiscLike J U) :
    (∃ f : Fam.of.{u} V ⟶ Fam.single hU, f.down.1 = fun _ => some 0) ↔
      (∀ i, (V i).1 ⊆ U) ∧ Pairwise (Function.onFun Disjoint fun i => (V i).1) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f.down.2.2 i 0 (by rw [hf]),
      fun i i' hne => f.down.2.1 i i' 0 (by rw [hf]) (by rw [hf]) hne⟩
  · rintro ⟨hsub, hdis⟩
    exact ⟨Fam.homMk (fun _ => some 0) ⟨fun i i' _ _ _ hne => hdis hne, fun i _ _ => hsub i⟩,
      rfl⟩

/-- The image of an open embedding in `J` of a non-empty connected space that is not compact
is a basic interval of `J`. -/
theorem isBasic_image_range_of_isOpenEmbedding {X : Type*} [TopologicalSpace X] [Nonempty X]
    [PreconnectedSpace X] [NoncompactSpace X] {J : Set ℝ} {j : X → J}
    (hj : Topology.IsOpenEmbedding j) : IsBasic J (Subtype.val '' Set.range j) := by
  refine ⟨?_, (Set.range_nonempty j).image _, ?_, ?_, fun hc => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact ((isPreconnected_range hj.continuous).image _
      continuous_subtype_val.continuousOn).ordConnected
  · obtain ⟨O, hO, hOj⟩ := isOpen_induced_iff.1 hj.isOpen_range
    exact ⟨O, hO, by rw [← hOj, Subtype.image_preimage_coe, inter_comm]⟩
  · have h1 : IsCompact (Set.range j) := Topology.IsEmbedding.subtypeVal.isCompact_iff.2 hc
    have h2 : IsCompact (Set.univ : Set X) := by
      rw [hj.isEmbedding.isCompact_iff, Set.image_univ]
      exact h1
    exact noncompact_univ X h2

/-- The image of an open embedding of the line in `J` is a basic interval of `J`: a disk of
`J` given as an open embedding is one in the sense of its image. -/
theorem isBasic_image_range_of_isOpenEmbedding_real {J : Set ℝ} {j : ℝ → J}
    (hj : Topology.IsOpenEmbedding j) : IsBasic J (Subtype.val '' Set.range j) :=
  isBasic_image_range_of_isOpenEmbedding hj

/-- The image of an open embedding of the half-line `[0, ∞)` in `J` is a basic interval of
`J`. -/
theorem isBasic_image_range_of_isOpenEmbedding_Ici {J : Set ℝ} {j : Ici (0 : ℝ) → J}
    (hj : Topology.IsOpenEmbedding j) : IsBasic J (Subtype.val '' Set.range j) :=
  haveI : PreconnectedSpace (Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  haveI : NoncompactSpace (Ici (0 : ℝ)) :=
    ⟨fun h => (not_bddAbove_Ici (a := (0 : ℝ))) (isCompact_iff_isCompact_univ.2 h).bddAbove⟩
  isBasic_image_range_of_isOpenEmbedding hj

end IntervalOperadSanity

end FactorizationHomology
