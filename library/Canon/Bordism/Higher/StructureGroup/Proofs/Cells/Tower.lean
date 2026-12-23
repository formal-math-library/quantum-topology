/-
Towers of closed embeddings of spaces and their colimits.
-/
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# The colimit of a tower of spaces

A tower is a sequence of spaces with continuous maps `S k → S (k + 1)`. Its colimit is the set
of points of the stages, two points being identified when they agree at some later stage, with the
finest topology for which all inclusions of stages are continuous.

* `Tower.Space`, `Tower.incl`: the colimit and the inclusions of the stages.
* `Tower.isClosedEmbedding_incl`: the stages are closed subspaces when the maps of the tower are
  closed embeddings.
* `Tower.nonempty_isColimit_cocone`: the colimit is the sequential colimit in the category of
  topological spaces.
* `Tower.t2Space`: the colimit is Hausdorff when disjoint open sets of each stage extend to
  disjoint open sets of the next one.
-/

open Set Function Topology CategoryTheory Limits

namespace CobordismGeneral.StructureGroup

/-- A sequence of topological spaces with continuous maps from each one to the next. -/
structure Tower where
  /-- The stages. -/
  stage : ℕ → Type
  /-- The topology of a stage. -/
  [topology : ∀ k, TopologicalSpace (stage k)]
  /-- The map from a stage to the next one. -/
  step : ∀ k, C(stage k, stage (k + 1))

/-- The stages of a tower have their topologies. -/
instance (T : Tower) (k : ℕ) : TopologicalSpace (T.stage k) :=
  T.topology k

namespace Tower

variable (T : Tower)

/-- The composite of the maps of the tower from stage `k` to a later stage `l`. -/
def push {k l : ℕ} (h : k ≤ l) : C(T.stage k, T.stage l) :=
  Nat.leRecOn (C := fun l => C(T.stage k, T.stage l)) h (fun {m} f => (T.step m).comp f)
    (ContinuousMap.id _)

/-- The map from a stage to itself is the identity. -/
theorem push_self {k : ℕ} (h : k ≤ k) (x : T.stage k) : T.push h x = x := by
  rw [push, Nat.leRecOn_self]
  rfl

/-- A map to the stage after `l` is the map to `l` followed by one step. -/
theorem push_succ {k l : ℕ} (h : k ≤ l) (h' : k ≤ l + 1) (x : T.stage k) :
    T.push h' x = T.step l (T.push h x) := by
  rw [push, Nat.leRecOn_succ h]
  rfl

/-- The maps between stages compose. -/
theorem push_push {k l m : ℕ} (h : k ≤ l) (h' : l ≤ m) (x : T.stage k) :
    T.push h' (T.push h x) = T.push (h.trans h') x := by
  induction m, h' using Nat.le_induction with
  | base => exact T.push_self _ _
  | succ m hm ih =>
    rw [T.push_succ hm, T.push_succ (h.trans hm) (h.trans (hm.trans m.le_succ)), ih]

/-- Two points of stages are identified when they agree at some later stage. -/
def setoid : Setoid (Σ k, T.stage k) where
  r p q := ∃ (N : ℕ) (hp : p.1 ≤ N) (hq : q.1 ≤ N), T.push hp p.2 = T.push hq q.2
  iseqv :=
    { refl := fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨N, hp, hq, h⟩ => ⟨N, hq, hp, h.symm⟩
      trans := fun {p q r} ⟨N, hp, hq, h⟩ ⟨M, hq', hr, h'⟩ =>
        ⟨max N M, hp.trans (le_max_left _ _), hr.trans (le_max_right _ _), by
          rw [← T.push_push hp (le_max_left N M), h, T.push_push,
            ← T.push_push hr (le_max_right N M), ← h', T.push_push]⟩ }

/-- The colimit of the tower, with the quotient topology of the disjoint union of the stages. -/
def Space : Type := Quotient T.setoid

instance : TopologicalSpace T.Space :=
  inferInstanceAs (TopologicalSpace (Quotient T.setoid))

/-- The inclusion of a stage into the colimit. -/
def incl (k : ℕ) : C(T.stage k, T.Space) :=
  ⟨fun x => Quotient.mk T.setoid ⟨k, x⟩, continuous_quotient_mk'.comp continuous_sigmaMk⟩

/-- A point and its image at a later stage are one point of the colimit. -/
theorem incl_push {k l : ℕ} (h : k ≤ l) (x : T.stage k) : T.incl l (T.push h x) = T.incl k x :=
  Quotient.sound ⟨l, le_rfl, h, T.push_self _ _⟩

/-- A point and its image at the next stage are one point of the colimit. -/
theorem incl_step (k : ℕ) (x : T.stage k) : T.incl (k + 1) (T.step k x) = T.incl k x := by
  rw [← T.incl_push k.le_succ x, T.push_succ le_rfl, T.push_self]

/-- Every point of the colimit comes from a stage. -/
theorem exists_incl (p : T.Space) : ∃ k x, T.incl k x = p := by
  induction p using Quotient.ind with
  | _ a => exact ⟨a.1, a.2, rfl⟩

/-- Two points of the colimit come from a common stage. -/
theorem exists_incl_pair (p q : T.Space) : ∃ k x y, T.incl k x = p ∧ T.incl k y = q := by
  obtain ⟨k, x, rfl⟩ := T.exists_incl p
  obtain ⟨l, y, rfl⟩ := T.exists_incl q
  exact ⟨max k l, T.push (le_max_left k l) x, T.push (le_max_right k l) y,
    T.incl_push _ _, T.incl_push _ _⟩

/-- A set in the colimit is open exactly when its trace on every stage is open. -/
theorem isOpen_iff {U : Set T.Space} : IsOpen U ↔ ∀ k, IsOpen (T.incl k ⁻¹' U) := by
  refine ⟨fun h k => h.preimage (T.incl k).continuous, fun h => ?_⟩
  change IsOpen (Quotient.mk T.setoid ⁻¹' U)
  rw [isOpen_sigma_iff]
  exact h

/-- A set in the colimit is closed exactly when its trace on every stage is closed. -/
theorem isClosed_iff {A : Set T.Space} : IsClosed A ↔ ∀ k, IsClosed (T.incl k ⁻¹' A) := by
  simp [← isOpen_compl_iff, T.isOpen_iff]

/-- Compatible continuous maps on the stages give a continuous map on the colimit. -/
theorem exists_desc {B : Type*} [TopologicalSpace B] (f : ∀ k, C(T.stage k, B))
    (hf : ∀ k x, f (k + 1) (T.step k x) = f k x) :
    ∃ F : C(T.Space, B), ∀ k x, F (T.incl k x) = f k x := by
  have hpush : ∀ {k l : ℕ} (h : k ≤ l) (x : T.stage k), f l (T.push h x) = f k x := by
    intro k l h x
    induction l, h using Nat.le_induction with
    | base => rw [T.push_self]
    | succ l hl ih => rw [T.push_succ hl, hf, ih]
  let F : T.Space → B := Quotient.lift (fun p => f p.1 p.2) fun p q ⟨N, hp, hq, h⟩ => by
    rw [← hpush hp, h, hpush hq]
  refine ⟨⟨F, ?_⟩, fun k x => rfl⟩
  exact Continuous.quotient_lift (continuous_sigma fun k => (f k).continuous) _

/-- The colimit with the inclusions of the stages, as a cocone over the sequence of spaces. -/
def cocone :
    Cocone (Functor.ofSequence (X := fun k => TopCat.of (T.stage k))
      fun k => TopCat.ofHom (T.step k)) where
  pt := TopCat.of T.Space
  ι := NatTrans.ofSequence (fun k => TopCat.ofHom (T.incl k)) fun k => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact TopCat.ext fun x => T.incl_step k x

/-- The colimit of a tower is its sequential colimit in the category of topological spaces. -/
theorem nonempty_isColimit_cocone : Nonempty (IsColimit T.cocone) := by
  have hw : ∀ (s : Cocone (Functor.ofSequence (X := fun k => TopCat.of (T.stage k))
      fun k => TopCat.ofHom (T.step k))) k x,
      (s.ι.app (k + 1)) (T.step k x) = (s.ι.app k) x := fun s k x => by
    have h := ConcreteCategory.congr_hom (s.w (homOfLE k.le_succ)) x
    rw [Functor.ofSequence_map_homOfLE_succ] at h
    exact h
  have hd : ∀ s : Cocone (Functor.ofSequence (X := fun k => TopCat.of (T.stage k))
      fun k => TopCat.ofHom (T.step k)),
      ∃ F : C(T.Space, s.pt), ∀ k x, F (T.incl k x) = (s.ι.app k) x := fun s =>
    T.exists_desc (B := s.pt) (fun k => by exact (s.ι.app k).hom) (hw s)
  choose F hF using hd
  exact ⟨{ desc := fun s => TopCat.ofHom (F s)
           fac := fun s k => TopCat.ext fun x => hF s k x
           uniq := fun s g hg => TopCat.ext fun p => by
             obtain ⟨k, x, rfl⟩ := T.exists_incl p
             exact (ConcreteCategory.congr_hom (hg k) x).trans (hF s k x).symm }⟩

variable {T} (hT : ∀ k, IsClosedEmbedding (T.step k))

include hT

/-- The maps between stages are closed embeddings. -/
theorem isClosedEmbedding_push {k l : ℕ} (h : k ≤ l) : IsClosedEmbedding (T.push h) := by
  induction l, h using Nat.le_induction with
  | base =>
    convert IsClosedEmbedding.id (X := T.stage k) using 1
    exact funext fun x => T.push_self _ x
  | succ l hl ih =>
    convert (hT l).comp ih using 1
    exact funext fun x => T.push_succ hl _ x

/-- Points of stages that are identified agree at every common later stage. -/
theorem push_eq_of_incl_eq {k l m : ℕ} {x : T.stage k} {y : T.stage l}
    (h : T.incl k x = T.incl l y) (hk : k ≤ m) (hl : l ≤ m) : T.push hk x = T.push hl y := by
  obtain ⟨N, hp, hq, he⟩ := Quotient.exact h
  refine (isClosedEmbedding_push hT (le_max_left m N)).injective ?_
  rw [T.push_push, T.push_push, ← T.push_push hp (le_max_right m N), he, T.push_push]

/-- A stage is embedded in the colimit. -/
theorem injective_incl (k : ℕ) : Injective (T.incl k) := fun x y h => by
  simpa [T.push_self] using push_eq_of_incl_eq hT h le_rfl le_rfl

/-- Every stage is a closed subspace of the colimit. -/
theorem isClosedEmbedding_incl (k : ℕ) : IsClosedEmbedding (T.incl k) := by
  refine .of_continuous_injective_isClosedMap (T.incl k).continuous (injective_incl hT k)
    fun A hA => T.isClosed_iff.2 fun l => ?_
  have e : T.incl l ⁻¹' (T.incl k '' A) =
      T.push (le_max_left l k) ⁻¹' (T.push (le_max_right l k) '' A) := by
    ext y
    refine ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, push_eq_of_incl_eq hT h _ _⟩,
      fun ⟨x, hx, h⟩ => ⟨x, hx, ?_⟩⟩
    rw [← T.incl_push (le_max_right l k) x, h, T.incl_push]
  rw [e]
  exact ((isClosedEmbedding_push hT _).isClosedMap A hA).preimage (map_continuous _)

/-- The colimit is Hausdorff when the stages are and disjoint open sets of each stage extend to
disjoint open sets of the next one. -/
theorem t2Space [∀ k, T2Space (T.stage k)]
    (hext : ∀ k (U V : Set (T.stage k)), IsOpen U → IsOpen V → Disjoint U V →
      ∃ U' V' : Set (T.stage (k + 1)), IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧
        T.step k ⁻¹' U' = U ∧ T.step k ⁻¹' V' = V) :
    T2Space T.Space := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨k, x, y, rfl, rfl⟩ := T.exists_incl_pair p q
  obtain ⟨U₀, V₀, hU₀, hV₀, hx, hy, hd⟩ :=
    t2_separation fun h : x = y => hpq (h ▸ rfl)
  -- extend the separation to all stages after `k`
  let P : ℕ → Type := fun i =>
    {W : Set (T.stage (k + i)) × Set (T.stage (k + i)) //
      IsOpen W.1 ∧ IsOpen W.2 ∧ Disjoint W.1 W.2}
  have hstep : ∀ i (W : P i), ∃ W' : P (i + 1),
      T.step (k + i) ⁻¹' W'.1.1 = W.1.1 ∧ T.step (k + i) ⁻¹' W'.1.2 = W.1.2 := by
    intro i W
    obtain ⟨U', V', h1, h2, h3, h4, h5⟩ := hext _ _ _ W.2.1 W.2.2.1 W.2.2.2
    exact ⟨⟨(U', V'), h1, h2, h3⟩, h4, h5⟩
  choose next hnext using hstep
  let W : ∀ i, P i := fun i => Nat.rec ⟨(U₀, V₀), hU₀, hV₀, hd⟩ next i
  have hWs : ∀ i, T.step (k + i) ⁻¹' (W (i + 1)).1.1 = (W i).1.1 ∧
      T.step (k + i) ⁻¹' (W (i + 1)).1.2 = (W i).1.2 := fun i => hnext i (W i)
  have key : ∀ {i l : ℕ}, i ≤ l → ∀ (z : T.stage (k + i)) (h : k + i ≤ k + l),
      (T.push h z ∈ (W l).1.1 ↔ z ∈ (W i).1.1) ∧
        (T.push h z ∈ (W l).1.2 ↔ z ∈ (W i).1.2) := by
    intro i l hil z
    induction l, hil using Nat.le_induction with
    | base => intro h; simp [T.push_self]
    | succ l hl ih =>
      intro h
      have h' : k + i ≤ k + l := Nat.add_le_add_left hl k
      rw [show T.push h z = T.step (k + l) (T.push h' z) from T.push_succ h' h z]
      exact ⟨(Set.ext_iff.1 (hWs l).1 _).trans (ih h').1,
        (Set.ext_iff.1 (hWs l).2 _).trans (ih h').2⟩
  -- the union of the extensions is open, and its trace on each stage is known
  have hopen : ∀ (w : ∀ i, Set (T.stage (k + i))), (∀ i, IsOpen (w i)) →
      (∀ {i l : ℕ}, i ≤ l → ∀ (z : T.stage (k + i)) (h : k + i ≤ k + l),
        T.push h z ∈ w l ↔ z ∈ w i) →
      IsOpen (⋃ i, T.incl (k + i) '' w i) := by
    intro w hw hk
    refine T.isOpen_iff.2 fun l => ?_
    have e : T.incl l ⁻¹' (⋃ i, T.incl (k + i) '' w i) =
        T.push (Nat.le_add_left l k) ⁻¹' w l := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_image]
      refine ⟨?_, fun h => ⟨l, _, h, T.incl_push _ _⟩⟩
      rintro ⟨i, u, hu, he⟩
      have h1 : k + i ≤ k + max i l := Nat.add_le_add_left (le_max_left i l) k
      have h2 : k + l ≤ k + max i l := Nat.add_le_add_left (le_max_right i l) k
      have := (hk (le_max_left i l) u h1).2 hu
      rw [push_eq_of_incl_eq hT he h1 ((Nat.le_add_left l k).trans h2),
        ← T.push_push (Nat.le_add_left l k) h2] at this
      exact (hk (le_max_right i l) _ h2).1 this
    rw [e]
    exact (hw l).preimage (map_continuous _)
  refine ⟨⋃ i, T.incl (k + i) '' (W i).1.1, ⋃ i, T.incl (k + i) '' (W i).1.2,
    hopen _ (fun i => (W i).2.1) fun h z h' => (key h z h').1,
    hopen _ (fun i => (W i).2.2.1) fun h z h' => (key h z h').2,
    mem_iUnion.2 ⟨0, x, hx, rfl⟩, mem_iUnion.2 ⟨0, y, hy, rfl⟩, ?_⟩
  simp only [Set.disjoint_left, mem_iUnion, mem_image]
  rintro _ ⟨i, a, ha, rfl⟩ ⟨l, b, hb, hab⟩
  have h1 : k + i ≤ k + max i l := Nat.add_le_add_left (le_max_left i l) k
  have h2 : k + l ≤ k + max i l := Nat.add_le_add_left (le_max_right i l) k
  have h3 := (key (le_max_left i l) a h1).1.2 ha
  rw [push_eq_of_incl_eq hT hab.symm h1 h2] at h3
  exact Set.disjoint_left.1 (W (max i l)).2.2.2 h3 ((key (le_max_right i l) b h2).2.2 hb)

end Tower

end CobordismGeneral.StructureGroup
