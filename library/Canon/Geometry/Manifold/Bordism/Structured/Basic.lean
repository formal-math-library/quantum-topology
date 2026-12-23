import Canon.Geometry.Manifold.Bordism.Structured.Cut
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The multiple bordism category of structured manifolds

A bordism over a structured cartesian space `U`, with labels in `⟨l⟩` and of multisimplicial
degree `m`, is a `d`-manifold `M` with a cut `m`-grid on the trivial family `ι M × U → U` and a
locally constant labelling `P` of its points by `⟨l⟩`, such that the parts of the regions of the
grid outside the trash bin `P⁻¹{∗}` are proper over `U`. Morphisms of bordisms are germs along
cores of cut-respecting diffeomorphisms: a germ is given by two open embeddings of one object over
`U` which reach the two cores and under which the cuts and the labellings correspond. They form a
groupoid. Its nerves, with the base change in `U`, the composition of `P` with pointed maps and
the reindexing of grids, form the simplicial presheaf `Bord_d^uple`.

## Main definitions

* `Manifold.StructuredSite.Bordism`, a groupoid by germs along cores
* `Manifold.StructuredSite.upleBordism`: the simplicial presheaf `Bord_d^uple`
-/

open CategoryTheory Limits Opposite Set Topology Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StructuredSite

variable {S : StructuredSite} {d : ℕ}

/-- A bordism over `U` with labels in `⟨l⟩` and of degree `m`: a `d`-dimensional manifold `M`, a
cut `m`-grid on the family `ι M × U → U` and a locally constant map `P` to `⟨l⟩`, whose base point
`none` is the trash bin. Every region of the grid with the trash bin removed is proper over `U`.
These are the objects of the groupoids whose nerves make up `Bord_d^uple`, so no globularity is
asked; the germy bordisms ask for it separately.

See more: grady-pavlov-geometric-cobordism-hypothesis p.15

Convention: cuts and labels live on the reduction of `ι M × U`, which is `M × U` for the site of manifolds; constant on each component is read as locally constant, the same condition on a manifold; compactness is that of Definition 3.1.7 of the article cited, read as properness over `U` of every region minus the trash bin, while the compact grids of Definition 4.3.1 of the article on locality (whole regions) are asked by `CompactBordism`. -/
structure Bordism (S : StructuredSite) {d : ℕ} (U : S.StCart) (l : ℕ) (m : Multisimplex d) :
    Type where
  /-- The manifold. -/
  manifold : SmallSmoothManifoldCat
  dim_eq : manifold.dim = d
  /-- The cuts. -/
  grid : (FEmb.trivial S manifold dim_eq U).CutGrid m
  /-- The labelling of the points. -/
  partition : (FEmb.trivial S manifold dim_eq U).Tot → Option (Fin l)
  isLocallyConstant : IsLocallyConstant partition
  isProperMap_core : ∀ j j' : ∀ i, Fin ((m i).len + 1), (∀ i, j i ≤ j' i) →
    IsProperMap fun x : ↥(grid.region j j' \ partition ⁻¹' {none}) =>
      (FEmb.trivial S manifold dim_eq U).redProj x

namespace Bordism

variable {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- The family underlying a bordism. -/
abbrev family (A : Bordism S U l m) : S.FEmb d :=
  FEmb.trivial S A.manifold A.dim_eq U

/-- The total space `ι M × U` of a bordism. -/
abbrev total (A : Bordism S U l m) : S.Obj :=
  S.embedding.obj A.manifold ⨯ U.obj

/-- The core of a bordism: the meshed region with the trash bin removed. -/
def core (A : Bordism S U l m) : Set A.family.Tot :=
  A.grid.hull \ A.partition ⁻¹' {none}

/-- Bordisms on one manifold with the same grid and labelling are equal. -/
theorem mk_congr {M : SmallSmoothManifoldCat} {h : M.dim = d}
    {G G' : (FEmb.trivial S M h U).CutGrid m}
    {P P' : (FEmb.trivial S M h U).Tot → Option (Fin l)}
    {hP : IsLocallyConstant P} {hP' : IsLocallyConstant P'} {hc hc'} (e : G = G') (e' : P = P') :
    (⟨M, h, G, P, hP, hc⟩ : Bordism S U l m) = ⟨M, h, G', P', hP', hc'⟩ := by
  subst e; subst e'; rfl

/-- A span of bordisms: open embeddings of an object over `U` into the two total spaces, reaching
both cores, under which cuts and labels correspond.

See more: grady-pavlov-extended-field-theories-local p.28

Convention: the middle of a span is any open part of the total space over `U` reaching the cores, so that composition by pullback is defined. -/
structure Span (A B : Bordism S U l m) : Type where
  /-- The common open part. -/
  obj : S.Obj
  /-- The map to the source. -/
  left : obj ⟶ A.total
  /-- The map to the target. -/
  right : obj ⟶ B.total
  openEmbedding_left : IsStructuredOpenEmbedding S.reduction left
  openEmbedding_right : IsStructuredOpenEmbedding S.reduction right
  over_base : left ≫ prod.snd = right ≫ prod.snd
  lt_eq : ∀ i j, S.reduction.map left ⁻¹' (A.grid.tuple i j).lt =
    S.reduction.map right ⁻¹' (B.grid.tuple i j).lt
  eq_eq : ∀ i j, S.reduction.map left ⁻¹' (A.grid.tuple i j).eq =
    S.reduction.map right ⁻¹' (B.grid.tuple i j).eq
  gt_eq : ∀ i j, S.reduction.map left ⁻¹' (A.grid.tuple i j).gt =
    S.reduction.map right ⁻¹' (B.grid.tuple i j).gt
  partition_eq : ∀ x, A.partition (S.reduction.map left x) = B.partition (S.reduction.map right x)
  core_left : A.core ⊆ range (S.reduction.map left)
  core_right : B.core ⊆ range (S.reduction.map right)

variable {A A' B B' C D : Bordism S U l m}

/-- The left leg of a span reaches the core of its source. -/
theorem Span.core_subset_left (s : Span A B) : A.core ⊆ range (S.reduction.map s.left) :=
  s.core_left

/-- The right leg of a span reaches the core of its target. -/
theorem Span.core_subset_right (s : Span A B) : B.core ⊆ range (S.reduction.map s.right) :=
  s.core_right

/-- A span carries the core of its source to the core of its target. -/
theorem Span.mem_core_iff (s : Span A B) (x : S.reduction.obj s.obj) :
    S.reduction.map s.left x ∈ A.core ↔ S.reduction.map s.right x ∈ B.core := by
  have key : ∀ i j, (S.reduction.map s.left x ∈ (A.grid.tuple i j).leSet ↔
      S.reduction.map s.right x ∈ (B.grid.tuple i j).leSet) ∧
      (S.reduction.map s.left x ∈ (A.grid.tuple i j).geSet ↔
        S.reduction.map s.right x ∈ (B.grid.tuple i j).geSet) := fun i j => by
    have h1 := Set.ext_iff.1 (s.lt_eq i j) x
    have h2 := Set.ext_iff.1 (s.eq_eq i j) x
    have h3 := Set.ext_iff.1 (s.gt_eq i j) x
    exact ⟨or_congr h1 h2, or_congr h3 h2⟩
  refine and_congr ?_ (not_congr ?_)
  · simp only [FEmb.CutGrid.hull, FEmb.CutGrid.region, mem_iInter, mem_inter_iff]
    exact forall_congr' fun i => and_congr (key i _).2 (key i _).1
  · change A.partition _ = none ↔ B.partition _ = none
    rw [s.partition_eq x]

/-- The identity span. -/
@[reducible]
def Span.refl (A : Bordism S U l m) : Span A A where
  obj := A.total
  left := 𝟙 _
  right := 𝟙 _
  openEmbedding_left := openEmbedding_id _
  openEmbedding_right := openEmbedding_id _
  over_base := rfl
  lt_eq _ _ := rfl
  eq_eq _ _ := rfl
  gt_eq _ _ := rfl
  partition_eq _ := rfl
  core_left x _ := ⟨x, map_id_apply x⟩
  core_right x _ := ⟨x, map_id_apply x⟩

/-- The opposite span. -/
@[reducible]
def Span.symm (s : Span A B) : Span B A where
  obj := s.obj
  left := s.right
  right := s.left
  openEmbedding_left := s.openEmbedding_right
  openEmbedding_right := s.openEmbedding_left
  over_base := s.over_base.symm
  lt_eq i j := (s.lt_eq i j).symm
  eq_eq i j := (s.eq_eq i j).symm
  gt_eq i j := (s.gt_eq i j).symm
  partition_eq x := (s.partition_eq x).symm
  core_left := s.core_right
  core_right := s.core_left

/-- The base change of the left leg of one span along the right leg of another. -/
theorem Span.exists_middle (s : Span A B) (t : Span B C) :
    ∃ (P : S.Obj) (p : P ⟶ s.obj) (q : P ⟶ t.obj), IsStructuredOpenEmbedding S.reduction p ∧
      IsStructuredOpenEmbedding S.reduction q ∧ IsPullback q p t.left s.right := by
  obtain ⟨P, p, q, hp, hpb, -⟩ := exists_isPullback_openEmbedding t.openEmbedding_left s.right
  exact ⟨P, p, q, hp, openEmbedding_of_isPullback hpb.flip s.openEmbedding_right, hpb⟩

/-- The middle object of a composite span. -/
def Span.middle (s : Span A B) (t : Span B C) : S.Obj :=
  (s.exists_middle t).choose

/-- The map of the middle object to the first span. -/
def Span.middleFst (s : Span A B) (t : Span B C) : s.middle t ⟶ s.obj :=
  (s.exists_middle t).choose_spec.choose

/-- The map of the middle object to the second span. -/
def Span.middleSnd (s : Span A B) (t : Span B C) : s.middle t ⟶ t.obj :=
  (s.exists_middle t).choose_spec.choose_spec.choose

/-- The middle square is a pullback. -/
theorem Span.isPullback_middle (s : Span A B) (t : Span B C) :
    IsPullback (s.middleSnd t) (s.middleFst t) t.left s.right :=
  (s.exists_middle t).choose_spec.choose_spec.choose_spec.2.2

/-- Sets that correspond under two spans correspond under their composite. -/
theorem Span.preimage_comp_eq (s : Span A B) (t : Span B C) {a : Set A.family.Tot}
    {b : Set B.family.Tot} {c : Set C.family.Tot}
    (hs : S.reduction.map s.left ⁻¹' a = S.reduction.map s.right ⁻¹' b)
    (ht : S.reduction.map t.left ⁻¹' b = S.reduction.map t.right ⁻¹' c) :
    S.reduction.map (s.middleFst t ≫ s.left) ⁻¹' a =
      S.reduction.map (s.middleSnd t ≫ t.right) ⁻¹' c := by
  ext x
  have h : S.reduction.map s.right (S.reduction.map (s.middleFst t) x) =
      S.reduction.map t.left (S.reduction.map (s.middleSnd t) x) := by
    rw [← map_comp_apply, ← map_comp_apply, (s.isPullback_middle t).w]
  rw [mem_preimage, mem_preimage, map_comp_apply, map_comp_apply]
  refine (Set.ext_iff.1 hs _).trans ?_
  rw [mem_preimage, h]
  exact Set.ext_iff.1 ht _

/-- The composite of two spans reaches the core of its source. -/
theorem Span.comp_core_left (s : Span A B) (t : Span B C) :
    A.core ⊆ range (S.reduction.map (s.middleFst t ≫ s.left)) := fun x hx => by
    obtain ⟨g, rfl⟩ := s.core_subset_left hx
    obtain ⟨p, hp⟩ : g ∈ range (S.reduction.map (s.middleFst t)) := by
      rw [range_of_isPullback (s.isPullback_middle t) t.openEmbedding_left]
      exact t.core_subset_left ((s.mem_core_iff g).1 hx)
    exact ⟨p, by rw [map_comp_apply, hp]⟩

/-- The composite of two spans reaches the core of its target. -/
theorem Span.comp_core_right (s : Span A B) (t : Span B C) :
    C.core ⊆ range (S.reduction.map (s.middleSnd t ≫ t.right)) := fun x hx => by
    obtain ⟨g, rfl⟩ := t.core_subset_right hx
    obtain ⟨p, hp⟩ : g ∈ range (S.reduction.map (s.middleSnd t)) := by
      rw [range_of_isPullback (s.isPullback_middle t).flip s.openEmbedding_right]
      exact s.core_subset_right ((t.mem_core_iff g).2 hx)
    exact ⟨p, by rw [map_comp_apply, hp]⟩

/-- The composite of two spans, by pullback. -/
@[reducible]
def Span.comp (s : Span A B) (t : Span B C) : Span A C where
  obj := s.middle t
  left := s.middleFst t ≫ s.left
  right := s.middleSnd t ≫ t.right
  openEmbedding_left :=
    openEmbedding_comp (s.exists_middle t).choose_spec.choose_spec.choose_spec.1
      s.openEmbedding_left
  openEmbedding_right :=
    openEmbedding_comp (s.exists_middle t).choose_spec.choose_spec.choose_spec.2.1
      t.openEmbedding_right
  over_base := by
    rw [Category.assoc, s.over_base, ← Category.assoc, ← (s.isPullback_middle t).w,
      Category.assoc, t.over_base, Category.assoc]
  lt_eq i j := s.preimage_comp_eq t (s.lt_eq i j) (t.lt_eq i j)
  eq_eq i j := s.preimage_comp_eq t (s.eq_eq i j) (t.eq_eq i j)
  gt_eq i j := s.preimage_comp_eq t (s.gt_eq i j) (t.gt_eq i j)
  partition_eq x := by
    rw [map_comp_apply, s.partition_eq, ← map_comp_apply, ← (s.isPullback_middle t).w,
      map_comp_apply, t.partition_eq, ← map_comp_apply]
  core_left := s.comp_core_left t
  core_right := s.comp_core_right t

/-- Two spans have the same germ along the core: they agree on a smaller open part which still
reaches the core of the source. -/
def Span.Rel (s t : Span A B) : Prop :=
  ∃ (K : S.Obj) (h : K ⟶ s.obj) (h' : K ⟶ t.obj), IsStructuredOpenEmbedding S.reduction h ∧
    h ≫ s.left = h' ≫ t.left ∧ h ≫ s.right = h' ≫ t.right ∧
    A.core ⊆ range (S.reduction.map (h ≫ s.left))

/-- Having the same germ is an equivalence relation. -/
theorem Span.rel_equivalence (A B : Bordism S U l m) :
    Equivalence (Span.Rel (A := A) (B := B)) where
  refl s := ⟨s.obj, 𝟙 _, 𝟙 _, openEmbedding_id _, rfl, rfl, by
    rw [Category.id_comp]; exact s.core_subset_left⟩
  symm {s t} := by
    rintro ⟨K, h, h', ho, hl, hr, hc⟩
    exact ⟨K, h', h, openEmbedding_of_comp (hl ▸ openEmbedding_comp ho s.openEmbedding_left)
      t.openEmbedding_left, hl.symm, hr.symm, hl ▸ hc⟩
  trans {s t u} := by
    rintro ⟨K₁, h₁, h₁', ho₁, hl₁, hr₁, hc₁⟩ ⟨K₂, h₂, h₂', ho₂, hl₂, hr₂, hc₂⟩
    obtain ⟨P, p, q, hp, hpb, hrange⟩ := exists_isPullback_openEmbedding ho₂ h₁'
    refine ⟨P, p ≫ h₁, q ≫ h₂', openEmbedding_comp hp ho₁, ?_, ?_, fun x hx => ?_⟩
    · rw [Category.assoc, hl₁, ← Category.assoc, ← hpb.w, Category.assoc, hl₂, Category.assoc]
    · rw [Category.assoc, hr₁, ← Category.assoc, ← hpb.w, Category.assoc, hr₂, Category.assoc]
    · obtain ⟨k₁, hk₁⟩ := hc₁ hx
      obtain ⟨k₂, hk₂⟩ := hc₂ hx
      have hk : S.reduction.map h₁' k₁ = S.reduction.map h₂ k₂ := by
        refine t.openEmbedding_left.2.1.injective ?_
        rw [← map_comp_apply, ← map_comp_apply, ← hl₁, hk₁, hk₂]
      obtain ⟨π, hπ⟩ : k₁ ∈ range (S.reduction.map p) := hrange.symm ▸ ⟨k₂, hk.symm⟩
      exact ⟨π, by rw [Category.assoc, map_comp_apply, hπ, hk₁]⟩

/-- The spans between two bordisms, up to having the same germ. -/
def spanSetoid (A B : Bordism S U l m) : Setoid (Span A B) :=
  ⟨Span.Rel, Span.rel_equivalence A B⟩

/-- A germ along the core of a cut-respecting embedding of `A` into `B`: a class of spans of
bordisms, two spans being identified when they agree on a smaller open part which still reaches
the core of `A`. These are the morphisms of the groupoid of bordisms.

See more: grady-pavlov-extended-field-theories-local p.28

Convention: the middle of a span is any open part of the total space over `U` reaching the cores, so that composition by pullback is defined. -/
def Germ (A B : Bordism S U l m) : Type :=
  Quotient (spanSetoid A B)

/-- The germ of a span. -/
def Germ.mk (s : Span A B) : Germ A B :=
  Quotient.mk (spanSetoid A B) s

/-- Spans that agree near the core have the same germ. -/
theorem Germ.sound {s t : Span A B} (K : S.Obj) (h : K ⟶ s.obj) (h' : K ⟶ t.obj)
    (ho : IsStructuredOpenEmbedding S.reduction h) (hl : h ≫ s.left = h' ≫ t.left)
    (hr : h ≫ s.right = h' ≫ t.right) (hc : A.core ⊆ range (S.reduction.map (h ≫ s.left))) :
    Germ.mk s = Germ.mk t :=
  Quotient.sound (s := spanSetoid A B) ⟨K, h, h', ho, hl, hr, hc⟩

/-- Composition by pullback respects germs in the first variable. -/
theorem Germ.comp_left {s s' : Span A B} (hs : s.Rel s') (t : Span B C) :
    Germ.mk (s.comp t) = Germ.mk (s'.comp t) := by
  obtain ⟨K, h, h', ho, hl, hr, hc⟩ := hs
  obtain ⟨Q, g, k, hg, hpb, hrange⟩ := exists_isPullback_openEmbedding ho (s.middleFst t)
  let m : Q ⟶ s'.middle t := (s'.isPullback_middle t).lift (g ≫ s.middleSnd t) (k ≫ h')
    (by rw [Category.assoc, Category.assoc, (s.isPullback_middle t).w, ← hr, ← Category.assoc,
      ← Category.assoc, hpb.w])
  refine Germ.sound Q g m hg ?_ ?_ fun x hx => ?_
  · change g ≫ s.middleFst t ≫ s.left = m ≫ s'.middleFst t ≫ s'.left
    rw [← Category.assoc m, IsPullback.lift_snd, Category.assoc k, ← hl, ← Category.assoc,
      ← Category.assoc, hpb.w]
  · change g ≫ s.middleSnd t ≫ t.right = m ≫ s'.middleSnd t ≫ t.right
    rw [← Category.assoc m, IsPullback.lift_fst, Category.assoc]
  · obtain ⟨π, hπ⟩ := (s.comp t).core_subset_left hx
    obtain ⟨c, hc⟩ := hc hx
    obtain ⟨q, hq⟩ : π ∈ range (S.reduction.map g) := by
      rw [hrange]
      refine ⟨c, s.openEmbedding_left.2.1.injective ?_⟩
      rw [← map_comp_apply, hc, ← map_comp_apply]
      exact hπ.symm
    exact ⟨q, by rw [map_comp_apply, hq, hπ]⟩

/-- Composition by pullback respects germs in the second variable. -/
theorem Germ.comp_right (s : Span A B) {t t' : Span B C} (ht : t.Rel t') :
    Germ.mk (s.comp t) = Germ.mk (s.comp t') := by
  obtain ⟨K, h, h', ho, hl, hr, hc⟩ := ht
  obtain ⟨Q, g, k, hg, hpb, hrange⟩ := exists_isPullback_openEmbedding ho (s.middleSnd t)
  let m : Q ⟶ s.middle t' := (s.isPullback_middle t').lift (k ≫ h') (g ≫ s.middleFst t)
    (by rw [Category.assoc, Category.assoc, ← (s.isPullback_middle t).w, ← hl, ← Category.assoc,
      ← Category.assoc, hpb.w])
  refine Germ.sound Q g m hg ?_ ?_ fun x hx => ?_
  · change g ≫ s.middleFst t ≫ s.left = m ≫ s.middleFst t' ≫ s.left
    rw [← Category.assoc m, IsPullback.lift_snd, Category.assoc]
  · change g ≫ s.middleSnd t ≫ t.right = m ≫ s.middleSnd t' ≫ t'.right
    rw [← Category.assoc m, IsPullback.lift_fst, Category.assoc k, ← hr, ← Category.assoc,
      ← Category.assoc, hpb.w]
  · obtain ⟨π, hπ⟩ := (s.comp t).core_subset_left hx
    have hcore : S.reduction.map t.left (S.reduction.map (s.middleSnd t) π) ∈ B.core := by
      rw [← map_comp_apply, (s.isPullback_middle t).w, map_comp_apply, ← s.mem_core_iff,
        ← map_comp_apply]
      exact hπ.symm ▸ hx
    obtain ⟨c, hc⟩ := hc hcore
    obtain ⟨q, hq⟩ : π ∈ range (S.reduction.map g) := by
      rw [hrange]
      exact ⟨c, t.openEmbedding_left.2.1.injective (by rw [← map_comp_apply, hc])⟩
    exact ⟨q, by rw [map_comp_apply, hq, hπ]⟩

/-- The composition of germs. -/
def Germ.comp : Germ A B → Germ B C → Germ A C :=
  Quotient.lift₂ (s₁ := spanSetoid A B) (s₂ := spanSetoid B C) (fun s t => Germ.mk (s.comp t))
    fun _ t s' _ hs ht => (Germ.comp_left hs t).trans (Germ.comp_right s' ht)

/-- The inverse of a germ: the opposite span. -/
def Germ.inv : Germ A B → Germ B A :=
  Quotient.lift (s := spanSetoid A B) (fun s => Germ.mk s.symm) fun s t hst => by
    obtain ⟨K, h, h', ho, hl, hr, hc⟩ := hst
    refine Germ.sound K h h' ho hr hl fun y hy => ?_
    obtain ⟨g, rfl⟩ := s.core_subset_right hy
    obtain ⟨k, hk⟩ := hc ((s.mem_core_iff g).2 hy)
    refine ⟨k, ?_⟩
    rw [map_comp_apply] at hk
    change S.reduction.map (h ≫ s.right) k = S.reduction.map s.right g
    rw [map_comp_apply, s.openEmbedding_left.2.1.injective hk]

/-- Bordisms and germs along cores of cut-respecting embeddings form a groupoid: composition is
by pullback, the inverse is the opposite span. -/
instance : Groupoid (Bordism S U l m) where
  Hom := Germ
  id A := Germ.mk (Span.refl A)
  comp := Germ.comp
  id_comp {A B} f := by
    induction f using Quotient.ind with | _ s => ?_
    let t := (Span.refl A).comp s
    refine Germ.sound (s := t) (t := s) t.obj (𝟙 _) ((Span.refl A).middleSnd s) (openEmbedding_id _)
      ?_ ?_ ?_
    · change 𝟙 _ ≫ (Span.refl A).middleFst s ≫ 𝟙 _ = _
      rw [Category.id_comp, ((Span.refl A).isPullback_middle s).w]
    · exact Category.id_comp _
    · rw [Category.id_comp]; exact t.core_subset_left
  comp_id {A B} f := by
    induction f using Quotient.ind with | _ s => ?_
    let t := s.comp (Span.refl B)
    refine Germ.sound (s := t) (t := s) t.obj (𝟙 _) (s.middleFst (Span.refl B)) (openEmbedding_id _)
      (Category.id_comp _) ?_ ?_
    · change 𝟙 _ ≫ s.middleSnd (Span.refl B) ≫ 𝟙 _ = _
      rw [Category.id_comp, ← (s.isPullback_middle (Span.refl B)).w]
    · rw [Category.id_comp]; exact t.core_subset_left
  assoc {A B C D} f g h := by
    induction f using Quotient.ind with | _ s => ?_
    induction g using Quotient.ind with | _ t => ?_
    induction h using Quotient.ind with | _ u => ?_
    let v := (s.comp t).comp u
    let k : v.obj ⟶ t.middle u := (t.isPullback_middle u).lift ((s.comp t).middleSnd u)
      ((s.comp t).middleFst u ≫ s.middleSnd t)
      (by rw [((s.comp t).isPullback_middle u).w]; exact (Category.assoc _ _ _).symm)
    let n : v.obj ⟶ s.middle (t.comp u) := (s.isPullback_middle (t.comp u)).lift k
      ((s.comp t).middleFst u ≫ s.middleFst t)
      (by
        change k ≫ t.middleFst u ≫ t.left = _
        rw [← Category.assoc k, IsPullback.lift_snd, Category.assoc, Category.assoc,
          (s.isPullback_middle t).w])
    refine Germ.sound (s := v) (t := s.comp (t.comp u)) v.obj (𝟙 _) n (openEmbedding_id _) ?_ ?_ ?_
    · change 𝟙 _ ≫ (s.comp t).middleFst u ≫ s.middleFst t ≫ s.left =
        n ≫ s.middleFst (t.comp u) ≫ s.left
      rw [Category.id_comp, ← Category.assoc n, IsPullback.lift_snd, Category.assoc]
    · change 𝟙 _ ≫ (s.comp t).middleSnd u ≫ u.right =
        n ≫ s.middleSnd (t.comp u) ≫ t.middleSnd u ≫ u.right
      rw [Category.id_comp, ← Category.assoc n, IsPullback.lift_fst, ← Category.assoc k,
        IsPullback.lift_fst]
    · rw [Category.id_comp]; exact v.core_subset_left
  inv := Germ.inv
  inv_comp {A B} f := by
    induction f using Quotient.ind with | _ s => ?_
    let t := s.symm.comp s
    have e : s.symm.middleFst s = s.symm.middleSnd s := by
      have := openEmbedding_mono s.openEmbedding_left
      rw [← cancel_mono s.left]
      exact (s.symm.isPullback_middle s).w.symm
    refine Germ.sound (s := t) (t := Span.refl B) t.obj (𝟙 _) t.left (openEmbedding_id _)
      ((Category.id_comp _).trans (Category.comp_id _).symm) ?_ ?_
    · change 𝟙 _ ≫ s.symm.middleSnd s ≫ s.right = (s.symm.middleFst s ≫ s.right) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, e]
    · rw [Category.id_comp]; exact t.core_subset_left
  comp_inv {A B} f := by
    induction f using Quotient.ind with | _ s => ?_
    let t := s.comp s.symm
    have e : s.middleFst s.symm = s.middleSnd s.symm := by
      have := openEmbedding_mono s.openEmbedding_right
      rw [← cancel_mono s.right]
      exact (s.isPullback_middle s.symm).w.symm
    refine Germ.sound (s := t) (t := Span.refl A) t.obj (𝟙 _) t.left (openEmbedding_id _)
      ((Category.id_comp _).trans (Category.comp_id _).symm) ?_ ?_
    · change 𝟙 _ ≫ s.middleSnd s.symm ≫ s.left = (s.middleFst s.symm ≫ s.left) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, e]
    · rw [Category.id_comp]; exact t.core_subset_left

/-- Germs between equal bordisms are equal when spans for them agree near the core. -/
theorem Germ.heq (hA : A = A') (hB : B = B') {s : Span A B} {t : Span A' B'} (K : S.Obj)
    (h : K ⟶ s.obj) (h' : K ⟶ t.obj) (ho : IsStructuredOpenEmbedding S.reduction h)
    (hl : HEq (h ≫ s.left) (h' ≫ t.left)) (hr : HEq (h ≫ s.right) (h' ≫ t.right))
    (hc : A.core ⊆ range (S.reduction.map (h ≫ s.left))) : HEq (Germ.mk s) (Germ.mk t) := by
  subst hA; subst hB
  exact heq_of_eq (Germ.sound K h h' ho (eq_of_heq hl) (eq_of_heq hr) hc)

/-- The map of total spaces `ι M × U' → ι M × U` of a base change. -/
abbrev totalMap (A : Bordism S U l m) (g : U' ⟶ U) :
    S.embedding.obj A.manifold ⨯ U'.obj ⟶ A.total :=
  prod.map (𝟙 _) g.hom

/-- Properness over the base of a set is inherited by the preimage under a base change. -/
theorem isProperMap_preimage (M : SmallSmoothManifoldCat) (g : U' ⟶ U)
    {s : Set (S.reduction.obj (S.embedding.obj M ⨯ U.obj))}
    (hs : IsProperMap fun x : s => S.reduction.map prod.snd x.1) :
    IsProperMap fun x : ↥(S.reduction.map (prod.map (𝟙 (S.embedding.obj M)) g.hom) ⁻¹' s) =>
      S.reduction.map prod.snd x.1 := by
  rw [isProperMap_iff_ultrafilter]
  let G := S.reduction.map (prod.map (𝟙 (S.embedding.obj M)) g.hom)
  let toS : ↥(G ⁻¹' s) → s := fun x => ⟨G x, x.2⟩
  have hsnd : ∀ x, S.reduction.map prod.snd (G x) = S.reduction.map g.hom
      (S.reduction.map prod.snd x) := fun x => by
    rw [← map_comp_apply, prod.map_snd, map_comp_apply]
  have hfst : ∀ x, (prodHomeomorph S M U.obj (G x)).1 = (prodHomeomorph S M U'.obj x).1 := fun x => by
    rw [prodHomeomorph_fst, prodHomeomorph_fst, ← map_comp_apply, prod.map_fst, Category.comp_id]
  refine ⟨(S.reduction.map prod.snd).contMDiff.continuous.comp continuous_subtype_val,
    fun {𝒰} u hu => ?_⟩
  have hlim : Filter.Tendsto (fun x : s => S.reduction.map prod.snd x.1)
      (𝒰.map toS : Filter s) (𝓝 (S.reduction.map g.hom u)) := by
    rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
    exact (((S.reduction.map g.hom).contMDiff.continuous.tendsto u).comp hu).congr
      fun x => (hsnd x).symm
  obtain ⟨c, hc, hcU⟩ := (isProperMap_iff_ultrafilter.1 hs).2 hlim
  let z := (prodHomeomorph S M U'.obj).symm ((prodHomeomorph S M U.obj c.1).1, u)
  have hz : prodHomeomorph S M U'.obj z = ((prodHomeomorph S M U.obj c.1).1, u) :=
    Homeomorph.apply_symm_apply _ _
  have hzu : S.reduction.map prod.snd z = u := by rw [← prodHomeomorph_snd, hz]
  have hGz : G z = c.1 := by
    refine (prodHomeomorph S M U.obj).injective (Prod.ext ?_ ?_)
    · rw [hfst, hz]
    · rw [prodHomeomorph_snd, prodHomeomorph_snd, hsnd, hzu]
      exact hc.symm
  refine ⟨⟨z, show G z ∈ s from hGz ▸ c.2⟩, hzu, ?_⟩
  rw [nhds_subtype, ← Filter.map_le_iff_le_comap]
  have h1 : Filter.Tendsto (fun x : ↥(G ⁻¹' s) => prodHomeomorph S M U'.obj x.1) 𝒰
      (𝓝 (prodHomeomorph S M U'.obj z)) := by
    rw [hz]
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · have hcont := (continuous_fst.comp ((prodHomeomorph S M U.obj).continuous.comp
        continuous_subtype_val)).tendsto c
      refine ((hcont.mono_left hcU).comp (Filter.tendsto_map (f := toS))).congr fun x => ?_
      exact hfst x.1
    · exact hu.congr fun x => (prodHomeomorph_snd M U'.obj x.1).symm
  have h2 := ((prodHomeomorph S M U'.obj).symm.continuous.tendsto _).comp h1
  rw [Homeomorph.symm_apply_apply] at h2
  exact h2.congr fun x => (prodHomeomorph S M U'.obj).symm_apply_apply x.1

/-- A part of the trash-free region cut out by fewer labels is still proper over the base. -/
theorem isProperMap_diff (A : Bordism S U l m) (F : Option (Fin l) → Option (Fin l'))
    (hF : F none = none) (j j' : ∀ i, Fin ((m i).len + 1)) (hj : ∀ i, j i ≤ j' i) :
    IsProperMap fun x : ↥(A.grid.region j j' \ (F ∘ A.partition) ⁻¹' {none}) =>
      A.family.redProj x := by
  have hsub : A.grid.region j j' \ (F ∘ A.partition) ⁻¹' {none} ⊆
      A.grid.region j j' \ A.partition ⁻¹' {none} := fun x hx =>
    ⟨hx.1, fun h => hx.2 (show F (A.partition x) = none by rw [show A.partition x = none from h, hF])⟩
  have hcl : IsClosedEmbedding (Set.inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    rw [range_inclusion]
    convert ((A.isLocallyConstant.comp F) {none}).isClosed_compl.preimage continuous_subtype_val
      using 1
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2.1, hx⟩⟩
  exact (A.isProperMap_core j j' hj).comp hcl.isProperMap

/-- The cores of a bordism carried along changes are proper over the new base. -/
theorem isProperMap_transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : Bordism S U l m) (j j' : ∀ i, Fin ((m' i).len + 1)) (hj : ∀ i, j i ≤ j' i) :
    IsProperMap fun x : ↥(((A.grid.comap
        (FEmb.trivialBaseChange A.manifold A.dim_eq g)).reindex f).region j j' \
        (fun x => F.hom.toFun (A.partition (S.reduction.map (A.totalMap g) x))) ⁻¹' {none}) =>
      (FEmb.trivial S A.manifold A.dim_eq U').redProj x := by
  have h := isProperMap_preimage A.manifold g (A.isProperMap_diff F.hom.toFun F.hom.map_point
    (fun i => (f i).toOrderHom (j i)) (fun i => (f i).toOrderHom (j' i))
    fun i => (f i).toOrderHom.monotone (hj i))
  refine h.comp (g := fun x => S.reduction.map prod.snd x.1)
    (f := ⇑(Homeomorph.setCongr ?_)) (Homeomorph.isProperMap _)
  ext x
  simp only [FEmb.CutGrid.region, mem_sdiff, mem_preimage, mem_iInter]
  rfl

/-- The bordism carried along a map `g` of bases, a pointed map `F` of labels and a map `f` of
multisimplices: cuts and labels pull back along `ι M × g`, labels are composed with `F` and the
grid is reindexed by `f`. -/
@[reducible]
def transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : Bordism S U l m) : Bordism S U' l' m' where
  manifold := A.manifold
  dim_eq := A.dim_eq
  grid := (A.grid.comap (FEmb.trivialBaseChange A.manifold A.dim_eq g)).reindex f
  partition x := F.hom.toFun (A.partition (S.reduction.map (A.totalMap g) x))
  isLocallyConstant :=
    (A.isLocallyConstant.comp_continuous
      (S.reduction.map (A.totalMap g)).contMDiff.continuous).comp F.hom.toFun
  isProperMap_core := A.isProperMap_transform g F f

/-- The core of a transformed bordism lies over the core. -/
theorem core_transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : Bordism S U l m) :
    (A.transform g F f).core ⊆ S.reduction.map (A.totalMap g) ⁻¹' A.core := by
  intro x hx
  refine ⟨?_, fun h => hx.2 ?_⟩
  · refine A.grid.region_mono (fun i => Fin.zero_le ((f i).toOrderHom 0))
      (fun i => Fin.le_last ((f i).toOrderHom (Fin.last _))) ?_
    have h := hx.1
    simp only [FEmb.CutGrid.hull, FEmb.CutGrid.region, mem_iInter] at h ⊢
    exact h
  · change F.hom.toFun (A.partition (S.reduction.map (A.totalMap g) x)) = none
    rw [show A.partition (S.reduction.map (A.totalMap g) x) = none from h]
    exact F.hom.map_point

/-- The base change of the left leg of a span. -/
theorem Span.exists_baseChange (s : Span A B) (g : U' ⟶ U) :
    ∃ (P : S.Obj) (p : P ⟶ S.embedding.obj A.manifold ⨯ U'.obj) (q : P ⟶ s.obj),
      IsStructuredOpenEmbedding S.reduction p ∧ IsPullback q p s.left (A.totalMap g) := by
  obtain ⟨P, p, q, hp, hpb, -⟩ :=
    exists_isPullback_openEmbedding s.openEmbedding_left (A.totalMap g)
  exact ⟨P, p, q, hp, hpb⟩

/-- The object of a span carried along a change of base. -/
def Span.baseObj (s : Span A B) (g : U' ⟶ U) : S.Obj :=
  (s.exists_baseChange g).choose

/-- The left leg of a span carried along a change of base. -/
def Span.baseLeft (s : Span A B) (g : U' ⟶ U) :
    s.baseObj g ⟶ S.embedding.obj A.manifold ⨯ U'.obj :=
  (s.exists_baseChange g).choose_spec.choose

/-- The map from the base change of a span to the span. -/
def Span.baseMap (s : Span A B) (g : U' ⟶ U) : s.baseObj g ⟶ s.obj :=
  (s.exists_baseChange g).choose_spec.choose_spec.choose

/-- The left base change square is a pullback. -/
theorem Span.isPullback_base (s : Span A B) (g : U' ⟶ U) :
    IsPullback (s.baseMap g) (s.baseLeft g) s.left (A.totalMap g) :=
  (s.exists_baseChange g).choose_spec.choose_spec.choose_spec.2

/-- The right leg of a span carried along a change of base. -/
def Span.baseRight (s : Span A B) (g : U' ⟶ U) :
    s.baseObj g ⟶ S.embedding.obj B.manifold ⨯ U'.obj :=
  prod.lift (s.baseMap g ≫ s.right ≫ prod.fst) (s.baseLeft g ≫ prod.snd)

/-- The first component of the right leg. -/
theorem Span.baseRight_fst (s : Span A B) (g : U' ⟶ U) :
    s.baseRight g ≫ prod.fst = s.baseMap g ≫ s.right ≫ prod.fst :=
  prod.lift_fst _ _

/-- The right leg lies over the left one. -/
theorem Span.baseRight_snd (s : Span A B) (g : U' ⟶ U) :
    s.baseRight g ≫ prod.snd = s.baseLeft g ≫ prod.snd :=
  prod.lift_snd _ _

/-- The right leg covers the right leg of the span. -/
theorem Span.baseRight_totalMap (s : Span A B) (g : U' ⟶ U) :
    s.baseRight g ≫ B.totalMap g = s.baseMap g ≫ s.right := by
  apply prod.hom_ext
  · rw [Category.assoc, prod.map_fst, Category.comp_id, s.baseRight_fst, Category.assoc]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, s.baseRight_snd, Category.assoc,
      Category.assoc, ← s.over_base, ← Category.assoc, ← Category.assoc (s.baseMap g),
      (s.isPullback_base g).w, Category.assoc, Category.assoc, prod.map_snd]

/-- The right base change square is a pullback as well. -/
theorem Span.isPullback_baseRight (s : Span A B) (g : U' ⟶ U) :
    IsPullback (s.baseMap g) (s.baseRight g) s.right (B.totalMap g) := by
  refine IsPullback.of_isLimit' ⟨(s.baseRight_totalMap g).symm⟩
    (PullbackCone.IsLimit.mk _ (fun c => (s.isPullback_base g).lift c.fst
      (prod.lift (c.fst ≫ s.left ≫ prod.fst) (c.snd ≫ prod.snd)) ?_)
      (fun c => IsPullback.lift_fst _ _ _ _) (fun c => ?_) fun c u h₁ h₂ => ?_)
  · apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd_assoc, Category.assoc,
        s.over_base, ← Category.assoc, c.condition, Category.assoc, prod.map_snd]
  · apply prod.hom_ext
    · rw [Category.assoc, s.baseRight_fst, IsPullback.lift_fst_assoc, ← Category.assoc,
        c.condition, Category.assoc, prod.map_fst, Category.comp_id]
    · rw [Category.assoc, s.baseRight_snd, IsPullback.lift_snd_assoc, prod.lift_snd]
  · apply (s.isPullback_base g).hom_ext
    · rw [IsPullback.lift_fst]; exact h₁
    · rw [IsPullback.lift_snd]
      apply prod.hom_ext
      · rw [prod.lift_fst, ← h₁]
        have w := congrArg (fun k => u ≫ k ≫ prod.fst) (s.isPullback_base g).w
        simp only [Category.assoc, prod.map_fst, Category.comp_id] at w ⊢
        exact w.symm
      · rw [prod.lift_snd, ← h₂, Category.assoc, Category.assoc, s.baseRight_snd]

/-- Sets that correspond under a span correspond under its base change. -/
theorem Span.preimage_base_eq (s : Span A B) (g : U' ⟶ U) {a : Set A.family.Tot}
    {b : Set B.family.Tot} (h : S.reduction.map s.left ⁻¹' a = S.reduction.map s.right ⁻¹' b) :
    S.reduction.map (s.baseLeft g) ⁻¹' (S.reduction.map (A.totalMap g) ⁻¹' a) =
      S.reduction.map (s.baseRight g) ⁻¹' (S.reduction.map (B.totalMap g) ⁻¹' b) := by
  ext x
  change S.reduction.map (A.totalMap g) (S.reduction.map (s.baseLeft g) x) ∈ a ↔
    S.reduction.map (B.totalMap g) (S.reduction.map (s.baseRight g) x) ∈ b
  rw [← map_comp_apply, ← map_comp_apply, s.baseRight_totalMap, ← (s.isPullback_base g).w,
    map_comp_apply, map_comp_apply]
  exact Set.ext_iff.1 h _

/-- A span carried along a change reaches the core of its source. -/
theorem Span.transform_core_left (s : Span A B) (g : U' ⟶ U)
    (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    (A.transform g F f).core ⊆ range (S.reduction.map (s.baseLeft g)) := fun x hx => by
  rw [range_of_isPullback (s.isPullback_base g) s.openEmbedding_left]
  exact s.core_subset_left (core_transform g F f A hx)

/-- A span carried along a change reaches the core of its target. -/
theorem Span.transform_core_right (s : Span A B) (g : U' ⟶ U)
    (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    (B.transform g F f).core ⊆ range (S.reduction.map (s.baseRight g)) := fun x hx => by
  rw [range_of_isPullback (s.isPullback_baseRight g) s.openEmbedding_right]
  exact s.core_subset_right (core_transform g F f B hx)

/-- A span carried along a change of bases, labels and multisimplices. -/
@[reducible]
def Span.transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (s : Span A B) : Span (A.transform g F f) (B.transform g F f) where
  obj := s.baseObj g
  left := s.baseLeft g
  right := s.baseRight g
  openEmbedding_left := (s.exists_baseChange g).choose_spec.choose_spec.choose_spec.1
  openEmbedding_right :=
    openEmbedding_of_isPullback (s.isPullback_baseRight g) s.openEmbedding_right
  over_base := (s.baseRight_snd g).symm
  lt_eq i _ := s.preimage_base_eq g (s.lt_eq i _)
  eq_eq i _ := s.preimage_base_eq g (s.eq_eq i _)
  gt_eq i _ := s.preimage_base_eq g (s.gt_eq i _)
  partition_eq x := by
    change F.hom.toFun (A.partition (S.reduction.map (A.totalMap g) _)) =
      F.hom.toFun (B.partition (S.reduction.map (B.totalMap g) _))
    rw [← map_comp_apply, ← map_comp_apply, s.baseRight_totalMap, ← (s.isPullback_base g).w,
      map_comp_apply, map_comp_apply, s.partition_eq]
  core_left := s.transform_core_left g F f
  core_right := s.transform_core_right g F f

/-- Carrying spans along changes respects germs. -/
theorem Germ.transform_sound (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    {s t : Span A B} (hst : s.Rel t) :
    Germ.mk (s.transform g F f) = Germ.mk (t.transform g F f) := by
  obtain ⟨K, h, h', ho, hl, hr, hc⟩ := hst
  obtain ⟨Q, a, b, ha, hpb, hrange⟩ := exists_isPullback_openEmbedding ho (s.baseMap g)
  let n : Q ⟶ t.baseObj g := (t.isPullback_base g).lift (b ≫ h') (a ≫ s.baseLeft g)
    (by rw [Category.assoc, Category.assoc, ← hl, ← (s.isPullback_base g).w, ← Category.assoc,
      ← Category.assoc, hpb.w])
  refine Germ.sound (s := s.transform g F f) (t := t.transform g F f) Q a n ha ?_ ?_
    fun x hx => ?_
  · exact (IsPullback.lift_snd _ _ _ _).symm
  · apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, s.baseRight_fst, t.baseRight_fst,
        IsPullback.lift_fst_assoc, Category.assoc, ← reassoc_of% hr, ← Category.assoc,
        ← hpb.w, Category.assoc]
    · rw [Category.assoc, Category.assoc, s.baseRight_snd, t.baseRight_snd,
        IsPullback.lift_snd_assoc, Category.assoc]
  · obtain ⟨π, hπ⟩ := (s.transform g F f).core_subset_left hx
    obtain ⟨c, hc⟩ := hc (core_transform g F f A hx)
    obtain ⟨q, hq⟩ : π ∈ range (S.reduction.map a) := by
      rw [hrange]
      refine ⟨c, s.openEmbedding_left.2.1.injective ?_⟩
      rw [← map_comp_apply, hc, ← map_comp_apply, (s.isPullback_base g).w, map_comp_apply]
      exact congrArg _ hπ.symm
    exact ⟨q, by rw [map_comp_apply, hq, hπ]⟩

/-- An identity germ is carried to an identity germ. -/
theorem Germ.transform_refl (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : Bordism S U l m) : Germ.mk ((Span.refl A).transform g F f) = 𝟙 (A.transform g F f) := by
  let s := Span.refl A
  refine Germ.sound (s := s.transform g F f) (t := Span.refl (A.transform g F f))
    (s.baseObj g) (𝟙 _) (s.baseLeft g) (openEmbedding_id _)
    ((Category.id_comp _).trans (Category.comp_id _).symm) ?_ ?_
  · change 𝟙 _ ≫ s.baseRight g = s.baseLeft g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply prod.hom_ext
    · rw [s.baseRight_fst]
      have w := congrArg (fun k => CategoryStruct.comp k prod.fst) (s.isPullback_base g).w
      simp only [Category.assoc, prod.map_fst, Category.comp_id] at w ⊢
      exact w
    · exact s.baseRight_snd g
  · rw [Category.id_comp]; exact (s.transform g F f).core_subset_left

/-- A composite germ is carried to the composite of the germs carried along. -/
theorem Germ.transform_comp (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (φ : A ⟶ B) (ψ : B ⟶ C) :
    Quotient.lift (s := spanSetoid A C) (fun s => Germ.mk (s.transform g F f))
        (fun _ _ hst => Germ.transform_sound g F f hst) (φ ≫ ψ) =
      (Quotient.lift (s := spanSetoid A B) (fun s => Germ.mk (s.transform g F f))
          (fun _ _ hst => Germ.transform_sound g F f hst) φ : A.transform g F f ⟶ B.transform g F f) ≫
        Quotient.lift (s := spanSetoid B C) (fun s => Germ.mk (s.transform g F f))
          (fun _ _ hst => Germ.transform_sound g F f hst) ψ := by
  induction φ using Quotient.ind with | _ s => ?_
  induction ψ using Quotient.ind with | _ t => ?_
  let c := s.comp t
  let a : c.baseObj g ⟶ s.baseObj g := (s.isPullback_base g).lift
    (c.baseMap g ≫ s.middleFst t) (c.baseLeft g)
    (by rw [Category.assoc]; exact (c.isPullback_base g).w)
  let b : c.baseObj g ⟶ t.baseObj g := (t.isPullback_base g).lift
    (c.baseMap g ≫ s.middleSnd t) (a ≫ s.baseRight g)
    (by rw [Category.assoc, Category.assoc, (s.isPullback_middle t).w, s.baseRight_totalMap,
      IsPullback.lift_fst_assoc, Category.assoc])
  let n : c.baseObj g ⟶ (s.transform g F f).middle (t.transform g F f) :=
    ((s.transform g F f).isPullback_middle (t.transform g F f)).lift b a
      (IsPullback.lift_snd _ _ _ _)
  refine Germ.sound (s := c.transform g F f)
    (t := (s.transform g F f).comp (t.transform g F f)) _ (𝟙 _) n (openEmbedding_id _) ?_ ?_ ?_
  · change 𝟙 _ ≫ c.baseLeft g = n ≫ (s.transform g F f).middleFst _ ≫ s.baseLeft g
    rw [Category.id_comp, IsPullback.lift_snd_assoc, IsPullback.lift_snd]
  · change 𝟙 _ ≫ c.baseRight g = n ≫ (s.transform g F f).middleSnd _ ≫ t.baseRight g
    rw [Category.id_comp, IsPullback.lift_fst_assoc]
    apply prod.hom_ext
    · simp only [Category.assoc]
      rw [c.baseRight_fst, t.baseRight_fst, IsPullback.lift_fst_assoc]
      simp only [c, Category.assoc]
    · simp only [Category.assoc]
      rw [c.baseRight_snd, t.baseRight_snd, IsPullback.lift_snd_assoc]
      simp only [Category.assoc]
      rw [s.baseRight_snd, IsPullback.lift_snd_assoc]
  · rw [Category.id_comp]; exact (c.transform g F f).core_subset_left

/-- The functor of bordisms given by a change of base, labels and multisimplices. -/
def transformFunctor (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    Bordism S U l m ⥤ Bordism S U' l' m' where
  obj A := A.transform g F f
  map {A B} := Quotient.lift (s := spanSetoid A B) (fun s => Germ.mk (s.transform g F f))
    fun _ _ hst => Germ.transform_sound g F f hst
  map_id A := Germ.transform_refl g F f A
  map_comp φ ψ := Germ.transform_comp g F f φ ψ

/-- The changes by identities do nothing to bordisms. -/
theorem transform_id (A : Bordism S U l m) : A.transform (𝟙 U) (𝟙 _) (𝟙 m) = A := by
  obtain ⟨M, h, G, P, hP, hc⟩ := A
  refine mk_congr ?_ (funext fun y => ?_)
  · change (FEmb.CutGrid.comap (FEmb.trivialBaseChange M h (𝟙 U)) G).reindex (𝟙 m) = G
    rw [show FEmb.trivialBaseChange M h (𝟙 U) = 𝟙 _ from FEmb.hom_ext prod.map_id_id rfl,
      FEmb.CutGrid.comap_id]
    rfl
  · change P (S.reduction.map (prod.map (𝟙 _) (𝟙 U.obj)) y) = P y
    rw [prod.map_id_id]
    exact congrArg P (map_id_apply y)

/-- Successive changes of bordisms compose. -/
theorem transform_comp {U'' : S.StCart} {l'' : ℕ} {m'' : Multisimplex d} (g : U' ⟶ U)
    (g' : U'' ⟶ U') (F : FinPointed.of l ⟶ FinPointed.of l')
    (F' : FinPointed.of l' ⟶ FinPointed.of l'') (f : m' ⟶ m) (f' : m'' ⟶ m')
    (A : Bordism S U l m) :
    A.transform (g' ≫ g) (F ≫ F') (f' ≫ f) =
      (A.transform g F f).transform g' F' f' := by
  obtain ⟨M, h, G, P, hP, hc⟩ := A
  refine mk_congr ?_ (funext fun y => ?_)
  · change (FEmb.CutGrid.comap (FEmb.trivialBaseChange M h (g' ≫ g)) G).reindex (f' ≫ f) =
      (FEmb.CutGrid.comap (FEmb.trivialBaseChange M h g')
        ((FEmb.CutGrid.comap (FEmb.trivialBaseChange M h g) G).reindex f)).reindex f'
    rw [show FEmb.trivialBaseChange M h (g' ≫ g) =
      FEmb.trivialBaseChange M h g' ≫ FEmb.trivialBaseChange M h g from
      FEmb.hom_ext (prod.map_id_comp _ _) rfl, FEmb.CutGrid.comap_comp]
    rfl
  · change F'.hom.toFun (F.hom.toFun (P (S.reduction.map (prod.map (𝟙 _) (g' ≫ g).hom) y))) =
      F'.hom.toFun (F.hom.toFun (P (S.reduction.map (prod.map (𝟙 _) g.hom)
        (S.reduction.map (prod.map (𝟙 _) g'.hom) y))))
    rw [← map_comp_apply, ← prod.map_id_comp]
    rfl

/-- The changes by identities give the identity functor. -/
theorem transformFunctor_id (U : S.StCart) (l : ℕ) (m : Multisimplex d) :
    transformFunctor (𝟙 U) (𝟙 (FinPointed.of l)) (𝟙 m) = 𝟭 (Bordism S U l m) := by
  refine Functor.hext transform_id fun A B φ => ?_
  induction φ using Quotient.ind with | _ s => ?_
  have hG : ∀ C : Bordism S U l m, C.totalMap (𝟙 U) = 𝟙 _ := fun _ => prod.map_id_id
  refine Germ.heq (transform_id A) (transform_id B) (s := s.transform (𝟙 U) (𝟙 _) (𝟙 m))
    (t := s) (s.baseObj (𝟙 U)) (𝟙 _) (s.baseMap (𝟙 U)) (openEmbedding_id _) (heq_of_eq ?_)
    (heq_of_eq ?_) ?_
  · change 𝟙 _ ≫ s.baseLeft (𝟙 U) = s.baseMap (𝟙 U) ≫ s.left
    rw [Category.id_comp, (s.isPullback_base (𝟙 U)).w, hG, Category.comp_id]
  · change 𝟙 _ ≫ s.baseRight (𝟙 U) = s.baseMap (𝟙 U) ≫ s.right
    rw [Category.id_comp, ← s.baseRight_totalMap, hG, Category.comp_id]
  · rw [Category.id_comp]; exact (s.transform (𝟙 U) (𝟙 _) (𝟙 m)).core_subset_left

/-- Successive changes compose to the composite functor. -/
theorem transformFunctor_comp {U'' : S.StCart} {l'' : ℕ} {m'' : Multisimplex d} (g : U' ⟶ U)
    (g' : U'' ⟶ U') (F : FinPointed.of l ⟶ FinPointed.of l')
    (F' : FinPointed.of l' ⟶ FinPointed.of l'') (f : m' ⟶ m) (f' : m'' ⟶ m') :
    transformFunctor (g' ≫ g) (F ≫ F') (f' ≫ f) =
      transformFunctor g F f ⋙ transformFunctor g' F' f' := by
  refine Functor.hext (transform_comp g g' F F' f f') fun A B φ => ?_
  induction φ using Quotient.ind with | _ s => ?_
  let u := s.transform g F f
  have hG : ∀ C : Bordism S U l m,
      prod.map (𝟙 _) g'.hom ≫ C.totalMap g = C.totalMap (g' ≫ g) :=
    fun _ => (prod.map_id_comp _ _).symm
  let a : s.baseObj (g' ≫ g) ⟶ s.baseObj g := (s.isPullback_base g).lift (s.baseMap (g' ≫ g))
    (s.baseLeft (g' ≫ g) ≫ prod.map (𝟙 _) g'.hom)
    (by rw [Category.assoc, hG]; exact (s.isPullback_base _).w)
  let b : s.baseObj (g' ≫ g) ⟶ u.baseObj g' :=
    (u.isPullback_base g').lift a (s.baseLeft (g' ≫ g)) (IsPullback.lift_snd _ _ _ _)
  refine Germ.heq (transform_comp g g' F F' f f' A) (transform_comp g g' F F' f f' B)
    (s := s.transform (g' ≫ g) (F ≫ F') (f' ≫ f)) (t := u.transform g' F' f')
    (s.baseObj (g' ≫ g)) (𝟙 _) b (openEmbedding_id _) (heq_of_eq ?_) (heq_of_eq ?_) ?_
  · change 𝟙 _ ≫ s.baseLeft (g' ≫ g) = b ≫ u.baseLeft g'
    rw [Category.id_comp, IsPullback.lift_snd]
  · change 𝟙 _ ≫ s.baseRight (g' ≫ g) = b ≫ u.baseRight g'
    rw [Category.id_comp]
    apply prod.hom_ext
    · simp only [Category.assoc]
      rw [s.baseRight_fst, u.baseRight_fst, IsPullback.lift_fst_assoc]
      change _ = a ≫ s.baseRight g ≫ prod.fst
      rw [s.baseRight_fst, IsPullback.lift_fst_assoc]
    · simp only [Category.assoc]
      rw [s.baseRight_snd, u.baseRight_snd, IsPullback.lift_snd_assoc]
  · rw [Category.id_comp]
    exact (s.transform (g' ≫ g) (F ≫ F') (f' ≫ f)).core_subset_left

end Bordism

/-- The index category `StCartᵒᵖ × Γᵒᵖ × (Δ^{×d})ᵒᵖ` of the bordism presheaves, `Γᵒᵖ` being the
finite pointed sets. -/
abbrev BordismIndex (S : StructuredSite) (d : ℕ) : Type :=
  (S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ

variable (S d) in
/-- The groupoids of bordisms with their base change, relabelling and reindexing, as a functor to
categories. -/
def bordismFunctor : BordismIndex S d ⥤ Cat.{0, 0} where
  obj x := Cat.of (Bordism S x.1.1.unop x.1.2 x.2.unop)
  map φ := (Bordism.transformFunctor φ.1.1.unop φ.1.2 φ.2.unop).toCatHom
  map_id _ := Cat.Hom.ext (Bordism.transformFunctor_id _ _ _)
  map_comp φ ψ := Cat.Hom.ext
    (Bordism.transformFunctor_comp φ.1.1.unop ψ.1.1.unop φ.1.2 ψ.1.2 φ.2.unop ψ.2.unop)

variable (S d) in
/-- The `d`-uple bordism category `Bord_d^uple`: the simplicial presheaf whose value at
`(U, ⟨l⟩, m)` is the nerve of the groupoid of bordisms and germs along cores of cut-respecting
diffeomorphisms. A map of bases pulls cuts and labels back, a pointed map is composed with the
labelling and a map of multisimplices deletes or repeats cuts.

See more: grady-pavlov-extended-field-theories-local p.28
See more: grady-pavlov-geometric-cobordism-hypothesis p.15
See more: grady-pavlov-geometric-cobordism-hypothesis p.16

Convention: this is the uple (not globular) germy bordism category: morphisms are germs along cores, given by spans (Definition 4.3.3); `StCart` of any site of structured manifolds stands for `Cart`, the case `ι = ℜ = id`; presheaves on `Γ` are functors on finite pointed sets; compactness is properness over `U` of every region minus the trash bin. -/
def upleBordism : BordismIndex S d ⥤ SSet.{0} :=
  bordismFunctor S d ⋙ nerveFunctor

end StructuredSite

end Manifold

end
