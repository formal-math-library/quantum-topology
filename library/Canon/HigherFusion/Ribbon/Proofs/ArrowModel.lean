import Canon.HigherFusion.Ribbon.Proofs.ArrowPaths
import Canon.HigherFusion.Ribbon.Proofs.EdgeIsoInduction
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Arrows in models of the levels of a Segal space

Let the first two levels of a Segal space with Kan levels be modelled by weak homotopy
equivalences into them, one for sources, one for targets and one for arrows. Then every morphism
of the homotopy category between modelled objects is an arrow of the model up to paths, and if
edges of sources and of targets lift to edges of arrows it is an arrow with exactly those ends.

## Main definitions

* `HigherFusion.Ribbon.ArrowModel Y`: the models.
* `HigherFusion.Ribbon.FibreJoined s t`: arrows joined by edges with degenerate ends.
* `HigherFusion.Ribbon.LiftsEdges s t`: edges at the first end lift.

## Main results

* `HigherFusion.Ribbon.ArrowModel.exists_factor`: morphisms are arrows up to paths.
* `HigherFusion.Ribbon.ArrowModel.exists_arrow_eq`: with lifts, morphisms are arrows.
-/

open CategoryTheory Simplicial Opposite HigherCat SSet

noncomputable section

namespace HigherFusion.Ribbon

/-- Simplicial sets of sources, targets and arrows mapping by weak equivalences to the levels
`0`, `0` and `1` of a simplicial space, compatibly with the ends. -/
structure ArrowModel (Y : NUpleSimplicialSpace.{0} (0 + 1)) where
  /-- The sources. -/
  A₀ : SSet.{0}
  /-- The targets. -/
  B₀ : SSet.{0}
  /-- The arrows. -/
  A₁ : SSet.{0}
  /-- The map of sources. -/
  src : A₀ ⟶ Y.zeroSlice _⦋0⦌
  /-- The map of targets. -/
  tgt : B₀ ⟶ Y.zeroSlice _⦋0⦌
  /-- The map of arrows. -/
  arr : A₁ ⟶ Y.zeroSlice _⦋1⦌
  /-- The source of an arrow. -/
  s : A₁ ⟶ A₀
  /-- The target of an arrow. -/
  t : A₁ ⟶ B₀
  /-- The sources agree. -/
  arr_s : arr ≫ Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = s ≫ src
  /-- The targets agree. -/
  arr_t : arr ≫ Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = t ≫ tgt
  /-- The map of sources is a weak equivalence. -/
  isWeakEquivalence_src : HigherCat.IsWeakEquivalence src
  /-- The map of targets is a weak equivalence. -/
  isWeakEquivalence_tgt : HigherCat.IsWeakEquivalence tgt
  /-- The map of arrows is a weak equivalence. -/
  isWeakEquivalence_arr : HigherCat.IsWeakEquivalence arr

section Fibre

variable {A₀ B₀ A₁ : SSet.{0}} (s : A₁ ⟶ A₀) (t : A₁ ⟶ B₀)

/-- An edge both of whose ends are degenerate. -/
def FibreStep (a a' : A₁ _⦋0⦌) : Prop :=
  ∃ ε : Edge a a', s.app _ ε.edge = (Edge.id (s.app _ a)).edge ∧
    t.app _ ε.edge = (Edge.id (t.app _ a)).edge

/-- Arrows joined by a zigzag of edges with degenerate ends. -/
def FibreJoined : A₁ _⦋0⦌ → A₁ _⦋0⦌ → Prop :=
  Relation.EqvGen (FibreStep s t)

/-- Edges at the first end of an arrow lift to edges of joined arrows with degenerate second
ends. -/
def LiftsEdges : Prop :=
  ∀ (a : A₁ _⦋0⦌) (x : A₀ _⦋0⦌),
    (∀ g : Edge (s.app _ a) x, ∃ a₁ a₂, FibreJoined s t a a₁ ∧ ∃ ε : Edge a₁ a₂,
      s.app _ ε.edge = g.edge ∧ t.app _ ε.edge = (Edge.id (t.app _ a)).edge) ∧
    ∀ g : Edge x (s.app _ a), ∃ a₁ a₂, FibreJoined s t a a₁ ∧ ∃ ε : Edge a₂ a₁,
      s.app _ ε.edge = g.edge ∧ t.app _ ε.edge = (Edge.id (t.app _ a)).edge

variable {s t}

/-- Being joined does not depend on the order of the ends. -/
theorem FibreJoined.swap {a a' : A₁ _⦋0⦌} (h : FibreJoined t s a a') : FibreJoined s t a a' :=
  Relation.EqvGen.mono (fun _ _ ⟨ε, h₁, h₂⟩ => ⟨ε, h₂, h₁⟩) a a' h

end Fibre

namespace ArrowModel

variable {Y : NUpleSimplicialSpace.{0} (0 + 1)} (M : ArrowModel Y)

/-- The object of a modelled source. -/
abbrev srcObj (x : M.A₀ _⦋0⦌) : hoCat Y := hoCat.mk (objAt (M.src.app _ x))

/-- The object of a modelled target. -/
abbrev tgtObj (y : M.B₀ _⦋0⦌) : hoCat Y := hoCat.mk (objAt (M.tgt.app _ y))

/-- The source of the image of an arrow. -/
theorem edgeSource_arr {a : M.A₁ _⦋0⦌} {x : M.A₀ _⦋0⦌} (h : M.s.app _ a = x) :
    edgeSource Y.zeroSlice (M.arr.app _ a) = M.src.app _ x :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) a) M.arr_s).trans (congrArg (M.src.app _) h)

/-- The target of the image of an arrow. -/
theorem edgeTarget_arr {a : M.A₁ _⦋0⦌} {y : M.B₀ _⦋0⦌} (h : M.t.app _ a = y) :
    edgeTarget Y.zeroSlice (M.arr.app _ a) = M.tgt.app _ y :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) a) M.arr_t).trans (congrArg (M.tgt.app _) h)

/-- The morphism of a modelled arrow. -/
def arrow (a : M.A₁ _⦋0⦌) {x : M.A₀ _⦋0⦌} {y : M.B₀ _⦋0⦌} (hx : M.s.app _ a = x)
    (hy : M.t.app _ a = y) : M.srcObj x ⟶ M.tgtObj y :=
  arrowAt (M.arr.app _ a) (M.edgeSource_arr hx) (M.edgeTarget_arr hy)

/-- The morphisms of arrows are natural along edges over given edges of their ends. -/
theorem arrow_natural {a a' : M.A₁ _⦋0⦌} (ε : Edge a a') {x x' : M.A₀ _⦋0⦌}
    {y y' : M.B₀ _⦋0⦌} (hx : M.s.app _ a = x) (hy : M.t.app _ a = y) (hx' : M.s.app _ a' = x')
    (hy' : M.t.app _ a' = y') (g : Edge x x') (h : Edge y y') (hg : M.s.app _ ε.edge = g.edge)
    (hh : M.t.app _ ε.edge = h.edge) :
    M.arrow a hx hy ≫ pathAt (h.map M.tgt) = pathAt (g.map M.src) ≫ M.arrow a' hx' hy' := by
  refine arrowAt_natural (ε.map M.arr) _ _ _ _ _ _ ?_ ?_
  · exact ((congrArg (fun φ => φ.app (op ⦋1⦌) ε.edge) M.arr_s).trans
      (congrArg (M.src.app _) hg)).symm
  · exact ((congrArg (fun φ => φ.app (op ⦋1⦌) ε.edge) M.arr_t).trans
      (congrArg (M.tgt.app _) hh)).symm

/-- The morphism at the image of a degenerate edge is an identity. -/
theorem pathAt_map_id {K : SSet.{0}} (f : K ⟶ Y.zeroSlice _⦋0⦌) (x : K _⦋0⦌) :
    pathAt ((Edge.id x).map f) = 𝟙 _ := by
  rw [Edge.map_id, pathAt_id]

variable {M}

/-- Joined arrows have the same ends and the same morphism. -/
theorem arrow_eq_of_joined {a a' : M.A₁ _⦋0⦌} (h : FibreJoined M.s M.t a a') :
    ∃ (hs : M.s.app _ a' = M.s.app _ a) (ht : M.t.app _ a' = M.t.app _ a),
      M.arrow a rfl rfl = M.arrow a' hs ht := by
  have key : ∀ {b b'} (hb : M.s.app _ b' = M.s.app _ b) (hb' : M.t.app _ b' = M.t.app _ b),
      M.arrow b rfl rfl = M.arrow b' hb hb' → ∀ {x y} (hx : M.s.app _ b = x)
        (hy : M.t.app _ b = y), M.arrow b hx hy = M.arrow b' (hb.trans hx) (hb'.trans hy) := by
    intro b b' hb hb' h x y hx hy
    subst hx hy
    exact h
  induction h with
  | rel a a' hab =>
    obtain ⟨ε, hs, ht⟩ := hab
    have hs' : M.s.app _ a' = M.s.app _ a :=
      ((ε.map M.s).tgt_eq.symm.trans (congrArg _ hs)).trans (Edge.id _).tgt_eq
    have ht' : M.t.app _ a' = M.t.app _ a :=
      ((ε.map M.t).tgt_eq.symm.trans (congrArg _ ht)).trans (Edge.id _).tgt_eq
    refine ⟨hs', ht', ?_⟩
    have k := M.arrow_natural ε rfl rfl hs' ht' (Edge.id _) (Edge.id _) hs ht
    rwa [pathAt_map_id, pathAt_map_id, Category.comp_id, Category.id_comp] at k
  | refl a => exact ⟨rfl, rfl, rfl⟩
  | symm a a' _ ih =>
    obtain ⟨hs, ht, h⟩ := ih
    exact ⟨hs.symm, ht.symm, (key hs ht h hs.symm ht.symm).symm⟩
  | trans a a' a'' _ _ ih ih' =>
    obtain ⟨hs, ht, h⟩ := ih
    obtain ⟨hs', ht', h'⟩ := ih'
    exact ⟨hs'.trans hs, ht'.trans ht, h.trans (key hs' ht' h' hs ht)⟩

variable (M)

variable [∀ K, SSet.KanComplex (Y.obj K)]

local instance kanComplex_objects : SSet.KanComplex (Y.zeroSlice _⦋0⦌) :=
  inferInstanceAs (SSet.KanComplex (Y.obj _))

/-- Every morphism between modelled objects is, up to paths at its ends, a modelled arrow. -/
theorem exists_factor (hY : IsSegalSpace Y.zeroSlice) {x : M.A₀ _⦋0⦌} {y : M.B₀ _⦋0⦌}
    (u : M.srcObj x ⟶ M.tgtObj y) :
    ∃ (a : M.A₁ _⦋0⦌) (p : Edge (M.src.app _ (M.s.app _ a)) (M.src.app _ x))
      (q : Edge (M.tgt.app _ (M.t.app _ a)) (M.tgt.app _ y)),
      pathAt p ≫ u = M.arrow a rfl rfl ≫ pathAt q := by
  obtain ⟨b, p, q, h⟩ := exists_pathAt_comp_eq hY u
  have : SSet.KanComplex (Y.zeroSlice _⦋1⦌) := inferInstanceAs (SSet.KanComplex (Y.obj _))
  obtain ⟨c, hc⟩ := M.isWeakEquivalence_arr.bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq (Y.zeroSlice _⦋1⦌)
    (x := M.arr.app _ a) (y := b) ((SSet.mapπ₀_mk M.arr a).symm.trans hc)
  let ev : Edge (M.src.app _ (M.s.app _ a)) (edgeSource Y.zeroSlice b) :=
    Edge.mk ((Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app _ ε.edge)
      ((ε.map _).src_eq.trans (M.edgeSource_arr rfl)) (ε.map _).tgt_eq
  let ew : Edge (M.tgt.app _ (M.t.app _ a)) (edgeTarget Y.zeroSlice b) :=
    Edge.mk ((Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app _ ε.edge)
      ((ε.map _).src_eq.trans (M.edgeTarget_arr rfl)) (ε.map _).tgt_eq
  obtain ⟨p', hp⟩ := exists_pathAt_eq_comp ev p
  obtain ⟨q', hq⟩ := exists_pathAt_eq_comp ew q
  refine ⟨a, p', q', ?_⟩
  have k : M.arrow a rfl rfl ≫ pathAt ew = pathAt ev ≫ arrowAt b rfl rfl :=
    arrowAt_natural ε _ _ _ _ ev ew rfl rfl
  rw [← hp, ← hq, Category.assoc, h, ← Category.assoc, ← k, Category.assoc]

/-- Composition with the morphism at an edge of sources preserves modelled arrows both ways. -/
theorem srcLift_preserves (hs : LiftsEdges M.s M.t) {x x' : M.A₀ _⦋0⦌} (g : Edge x x')
    (y : M.B₀ _⦋0⦌) :
    (∀ a hx hy, ∃ a' hx' hy', M.arrow (x := x) (y := y) a' hx' hy' =
        pathAt (g.map M.src) ≫ M.arrow (x := x') (y := y) a hx hy) ∧
    ∀ (n : M.srcObj x' ⟶ M.tgtObj y) a hx hy,
      M.arrow (x := x) (y := y) a hx hy = pathAt (g.map M.src) ≫ n →
        ∃ a' hx' hy', M.arrow (x := x') (y := y) a' hx' hy' = n := by
  constructor
  · intro a hx hy
    subst hx hy
    obtain ⟨a₁, a₂, hj, ε, hεs, hεt⟩ := (hs a x).2 g
    obtain ⟨hx₁, hy₁, e⟩ := arrow_eq_of_joined hj
    have hx₂ : M.s.app _ a₂ = x :=
      ((ε.map M.s).src_eq.symm.trans (congrArg _ hεs)).trans g.src_eq
    have hy₂ : M.t.app _ a₂ = M.t.app _ a :=
      ((ε.map M.t).src_eq.symm.trans (congrArg _ hεt)).trans (Edge.id _).src_eq
    have k := M.arrow_natural ε hx₂ hy₂ hx₁ hy₁ g (Edge.id _) hεs hεt
    rw [pathAt_map_id, Category.comp_id] at k
    exact ⟨a₂, hx₂, hy₂, k.trans (congrArg (_ ≫ ·) e.symm)⟩
  · intro n a hx hy h
    subst hx hy
    obtain ⟨a₁, a₂, hj, ε, hεs, hεt⟩ := (hs a x').1 g
    obtain ⟨hx₁, hy₁, e⟩ := arrow_eq_of_joined hj
    have hx₂ : M.s.app _ a₂ = x' :=
      ((ε.map M.s).tgt_eq.symm.trans (congrArg _ hεs)).trans g.tgt_eq
    have hy₂ : M.t.app _ a₂ = M.t.app _ a :=
      ((ε.map M.t).tgt_eq.symm.trans (congrArg _ hεt)).trans (Edge.id _).tgt_eq
    have k := M.arrow_natural ε hx₁ hy₁ hx₂ hy₂ g (Edge.id _) hεs hεt
    rw [pathAt_map_id, Category.comp_id, ← e, h] at k
    refine ⟨a₂, hx₂, hy₂, ?_⟩
    exact ((cancel_epi (pathAtIso (g.map M.src)).hom).1 k).symm

/-- Composition with the morphism at an edge of targets preserves modelled arrows both ways. -/
theorem tgtLift_preserves (ht : LiftsEdges M.t M.s) {y y' : M.B₀ _⦋0⦌} (g : Edge y y')
    (x : M.A₀ _⦋0⦌) :
    (∀ a hx hy, ∃ a' hx' hy', M.arrow (x := x) (y := y') a' hx' hy' =
        M.arrow (x := x) (y := y) a hx hy ≫ pathAt (g.map M.tgt)) ∧
    ∀ (n : M.srcObj x ⟶ M.tgtObj y) a hx hy,
      M.arrow (x := x) (y := y') a hx hy = n ≫ pathAt (g.map M.tgt) →
        ∃ a' hx' hy', M.arrow (x := x) (y := y) a' hx' hy' = n := by
  constructor
  · intro a hx hy
    subst hx hy
    obtain ⟨a₁, a₂, hj, ε, hεt, hεs⟩ := (ht a y').1 g
    obtain ⟨hx₁, hy₁, e⟩ := arrow_eq_of_joined hj.swap
    have hy₂ : M.t.app _ a₂ = y' :=
      ((ε.map M.t).tgt_eq.symm.trans (congrArg _ hεt)).trans g.tgt_eq
    have hx₂ : M.s.app _ a₂ = M.s.app _ a :=
      ((ε.map M.s).tgt_eq.symm.trans (congrArg _ hεs)).trans (Edge.id _).tgt_eq
    have k := M.arrow_natural ε hx₁ hy₁ hx₂ hy₂ (Edge.id _) g hεs hεt
    rw [pathAt_map_id, Category.id_comp, ← e] at k
    exact ⟨a₂, hx₂, hy₂, k.symm⟩
  · intro n a hx hy h
    subst hx hy
    obtain ⟨a₁, a₂, hj, ε, hεt, hεs⟩ := (ht a y).2 g
    obtain ⟨hx₁, hy₁, e⟩ := arrow_eq_of_joined hj.swap
    have hy₂ : M.t.app _ a₂ = y :=
      ((ε.map M.t).src_eq.symm.trans (congrArg _ hεt)).trans g.src_eq
    have hx₂ : M.s.app _ a₂ = M.s.app _ a :=
      ((ε.map M.s).src_eq.symm.trans (congrArg _ hεs)).trans (Edge.id _).src_eq
    have k := M.arrow_natural ε hx₂ hy₂ hx₁ hy₁ (Edge.id _) g hεs hεt
    rw [pathAt_map_id, Category.id_comp, ← e, h] at k
    refine ⟨a₂, hx₂, hy₂, ?_⟩
    exact (cancel_mono (pathAtIso (g.map M.tgt)).hom).1 k

/-- **With lifts every morphism between modelled objects is an arrow with those ends.** -/
theorem exists_arrow_eq (hY : IsSegalSpace Y.zeroSlice) (hs : LiftsEdges M.s M.t)
    (ht : LiftsEdges M.t M.s)
    {x : M.A₀ _⦋0⦌} {y : M.B₀ _⦋0⦌} (u : M.srcObj x ⟶ M.tgtObj y) :
    ∃ a hx hy, M.arrow a hx hy = u := by
  let Rep : ∀ x y, (M.srcObj x ⟶ M.tgtObj y) → Prop := fun x y n =>
    ∃ a hx hy, M.arrow (x := x) (y := y) a hx hy = n
  have left : ∀ {x x'} (p : Edge (M.src.app _ x) (M.src.app _ x')),
      ∀ z, (∀ n, Rep x' z n → Rep x z (pathAt p ≫ n)) ∧
        ∀ n, Rep x z (pathAt p ≫ n) → Rep x' z n := fun {x x'} p =>
    edge_iso_induction M.isWeakEquivalence_src
      (fun v => hoCat.mk (objAt v)) (fun e => pathAtIso e) pathAt_id pathAt_comp
      (fun x x' m => ∀ z, (∀ n, Rep x' z n → Rep x z (m ≫ n)) ∧
        ∀ n, Rep x z (m ≫ n) → Rep x' z n)
      (fun x z => ⟨fun n h => by rwa [Category.id_comp], fun n h => by rwa [Category.id_comp] at h⟩)
      (fun h h' z => ⟨fun n hn => by rw [Category.assoc]; exact (h z).1 _ ((h' z).1 n hn),
        fun n hn => (h' z).2 n ((h z).2 _ (by rwa [← Category.assoc]))⟩)
      (fun m h z => ⟨fun n hn => (h z).2 _ (by rwa [m.hom_inv_id_assoc]),
        fun n hn => by
          have := (h z).1 _ hn
          rwa [m.hom_inv_id_assoc] at this⟩)
      (fun {x x'} e z => ⟨fun n ⟨a, hx, hy, h⟩ => by
        obtain ⟨a', hx', hy', h'⟩ := (M.srcLift_preserves hs e z).1 a hx hy
        exact ⟨a', hx', hy', h'.trans (congrArg (_ ≫ ·) h)⟩,
        fun n ⟨a, hx, hy, h⟩ => (M.srcLift_preserves hs e z).2 n a hx hy h⟩) p
  have right : ∀ {y y'} (q : Edge (M.tgt.app _ y) (M.tgt.app _ y')),
      ∀ z, (∀ n, Rep z y n → Rep z y' (n ≫ pathAt q)) ∧
        ∀ n, Rep z y' (n ≫ pathAt q) → Rep z y n := fun {y y'} q =>
    edge_iso_induction M.isWeakEquivalence_tgt
      (fun v => hoCat.mk (objAt v)) (fun e => pathAtIso e) pathAt_id pathAt_comp
      (fun y y' m => ∀ z, (∀ n, Rep z y n → Rep z y' (n ≫ m)) ∧
        ∀ n, Rep z y' (n ≫ m) → Rep z y n)
      (fun x z => ⟨fun n h => by rwa [Category.comp_id], fun n h => by rwa [Category.comp_id] at h⟩)
      (fun h h' z => ⟨fun n hn => by rw [← Category.assoc]; exact (h' z).1 _ ((h z).1 n hn),
        fun n hn => (h z).2 n ((h' z).2 _ (by rwa [Category.assoc]))⟩)
      (fun m h z => ⟨fun n hn =>
        (h z).2 _ (by rwa [Category.assoc, m.inv_hom_id, Category.comp_id]),
        fun n hn => by
          have := (h z).1 _ hn
          rwa [Category.assoc, m.inv_hom_id, Category.comp_id] at this⟩)
      (fun {y y'} e z => ⟨fun n ⟨a, hx, hy, h⟩ => by
        obtain ⟨a', hx', hy', h'⟩ := (M.tgtLift_preserves ht e z).1 a hx hy
        exact ⟨a', hx', hy', h'.trans (congrArg (· ≫ _) h)⟩,
        fun n ⟨a, hx, hy, h⟩ => (M.tgtLift_preserves ht e z).2 n a hx hy h⟩) q
  obtain ⟨a, p, q, h⟩ := M.exists_factor hY u
  refine (left p y).2 u ?_
  rw [h]
  exact (right q _).1 _ ⟨a, rfl, rfl, rfl⟩

end ArrowModel

/-- Along a weak equivalence to the level `0` every object is isomorphic to an object at an
image. -/
theorem exists_iso_objAt {Y : NUpleSimplicialSpace.{0} (0 + 1)}
    [SSet.KanComplex (Y.zeroSlice _⦋0⦌)] {K : SSet.{0}} {f : K ⟶ Y.zeroSlice _⦋0⦌}
    (hf : HigherCat.IsWeakEquivalence f) (c : hoCat Y) :
    ∃ x, Nonempty (c ≅ hoCat.mk (objAt (f.app _ x))) := by
  obtain ⟨d, hd⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk (Y.objZero c.as))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective d
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (Y.zeroSlice _⦋0⦌)
    (x := Y.objZero c.as) (y := f.app _ x) (((SSet.mapπ₀_mk f x).symm.trans hd).symm)
  exact ⟨x, ⟨eqToIso (congrArg hoCat.mk (objAt_objZero c.as).symm) ≪≫ pathAtIso e⟩⟩


end HigherFusion.Ribbon
