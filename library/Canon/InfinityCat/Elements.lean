import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.NerveHomotopy
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# The coCartesian fibration of elements of a coherent diagram

Let `F` be a simplicial functor from a simplicial category `C` to simplicial sets, and `σ` an
`n`-simplex of the coherent nerve of `C`.  Write `ιₙ` for the functor that sends a vertex `j` of
the simplex to the ordered set `{i ≤ j}`.  An element of `F` over `σ` is a coherent natural
transformation from `ιₙ` to the values of `F` along `σ`.  For coherence a vertex `i ≤ j` comes
with a path from `i` to `j`, along which the object over `i` is transported; these pairs are the
stages at `j`, a resolution of `ιₙ`.  So an element consists, for every `j`, of a diagram in
`F (σ j)` on the stages at `j`, compatible with the action of the mapping objects.  For an edge
`f : a ⟶ b` this is an object `x` of `F a`, an object `y` of `F b` and an arrow of `F b` from `f x`
to `y`.

For a small simplicial set `K` and a map `p` from `K` to the coherent nerve, the elements over
the simplices of `K` form a simplicial set over `K`, the unstraightening of the diagram.  This is
the covariant form of Lurie's unstraightening functor, with the fibre over a vertex equivalent to
the value there and not to its opposite: the stages grow with their starting vertex, where the cone
cubes of the Cartesian form are ordered by inclusion.

## Main definitions

* `InfinityCat.Stage`: the ordered set of a starting vertex and a path to a given vertex.
* `InfinityCat.IsResolution`: resolutions of the functor `j ↦ {i ≤ j}`, such as the stages.
* `InfinityCat.ElementCone`: the elements of `F` over a simplicial functor out of a thickening.
* `InfinityCat.elements F p`, `InfinityCat.elements.proj F p`: the simplicial set of elements
  over `p` and its projection.
* `InfinityCat.elements.fibreInclusion F p k`: the comparison map from the value at a vertex
  `k` to the fibre over `k`.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
  CartesianMonoidalCategory SSet

namespace InfinityCat

variable {J K L : Type v} [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- A way of reaching the vertex `j` of the simplicial thickening of a linear order: a starting
vertex together with a path from it to `j`. -/
def Stage (j : SimplicialThickening J) : Type v :=
  Σ r : SimplicialThickening J, r ⟶ j

namespace Stage

variable {i j : SimplicialThickening J}

/-- The starting vertex of a stage. -/
abbrev start (a : Stage j) : SimplicialThickening J :=
  a.1

/-- The path of a stage from its starting vertex. -/
abbrev path (a : Stage j) : a.start ⟶ j :=
  a.2

/-- One stage precedes another when it starts no later and the later part of its path, from
the second starting vertex on, is contained in the second path. -/
instance instPreorder : Preorder (Stage j) where
  le a b := a.start.as ≤ b.start.as ∧ ∀ t ∈ a.path.I, b.start.as ≤ t → t ∈ b.path.I
  le_refl a := ⟨le_rfl, fun _ h _ => h⟩
  le_trans a b c hab hbc :=
    ⟨hab.1.trans hbc.1, fun t ht h => hbc.2 t (hab.2 t ht (hbc.1.trans h)) h⟩

theorem start_le_start {a b : Stage j} (h : a ≤ b) : a.start.as ≤ b.start.as :=
  h.1

/-- The order of the starting vertices, as a map from stages to the linear order. -/
def startMap : Stage j ⥤ J :=
  Monotone.functor (f := fun a => a.start.as) fun _ _ => start_le_start

/-- Extending stages by paths is monotone. -/
theorem extend_le {i j : SimplicialThickening J} {x y : Stage i × (i ⟶ j)} (f : x ⟶ y) :
    @LE.le (Stage j) _ ⟨x.1.start, x.1.path ≫ x.2⟩ ⟨y.1.start, y.1.path ≫ y.2⟩ :=
  ⟨(leOfHom f.1).1, fun t ht h => by
    rcases ht with ht | ht
    · exact Or.inl ((leOfHom f.1).2 t ht h)
    · exact Or.inr (f.2.1.1.1 ht)⟩

/-- A path from `i` to `j` carries stages at `i` to stages at `j`, monotonically in both. -/
def extend (i j : SimplicialThickening J) : Stage i × (i ⟶ j) ⥤ Stage j where
  obj x := ⟨x.1.start, x.1.path ≫ x.2⟩
  map f := homOfLE (extend_le f)

/-- The image of stages under a monotone map is monotone. -/
theorem functor_le (f : J →o K) {j : SimplicialThickening J} {a b : Stage j} (h : a ≤ b) :
    @LE.le (Stage (SimplicialThickening.mk (f j.as))) _
      ⟨⟨f a.start.as⟩, (SimplicialThickening.functorMap f a.start j).obj a.path⟩
      ⟨⟨f b.start.as⟩, (SimplicialThickening.functorMap f b.start j).obj b.path⟩ :=
  ⟨f.monotone h.1, by
    rintro _ ⟨s, hs, rfl⟩ hle
    rcases le_total b.start.as s with hb | hb
    · exact ⟨s, h.2 s hs hb, rfl⟩
    · exact ⟨b.start.as, b.path.left, le_antisymm hle (f.monotone hb)⟩⟩

/-- A map of linear orders carries stages to stages. -/
def functor (f : J →o K) (j : SimplicialThickening J) :
    Stage j ⥤ Stage (SimplicialThickening.mk (f j.as)) where
  obj a := ⟨⟨f a.start.as⟩, (SimplicialThickening.functorMap f a.start j).obj a.path⟩
  map h := homOfLE (functor_le f (leOfHom h))

theorem functor_id (j : SimplicialThickening J) : functor OrderHom.id j = 𝟭 (Stage j) := by
  refine CategoryTheory.Functor.ext (fun a => ?_) fun _ _ _ => Subsingleton.elim _ _
  show (Sigma.mk a.start _ : Σ r : SimplicialThickening J, r ⟶ j) = a
  congr 1
  exact SimplicialThickening.hom_ext _ _ _ _ fun t => by simp

theorem functor_comp (f : J →o K) (g : K →o L) (j : SimplicialThickening J) :
    functor (g.comp f) j = functor f j ⋙ functor g ⟨f j.as⟩ := by
  refine CategoryTheory.Functor.ext (fun a => ?_) fun _ _ _ => Subsingleton.elim _ _
  show Sigma.mk _ _ = Sigma.mk _ _
  congr 1
  exact SimplicialThickening.hom_ext _ _ _ _ fun t => by simp [functor]

theorem functor_extend (f : J →o K) (i j : SimplicialThickening J) :
    extend i j ⋙ functor f j =
      (functor f i).prod (SimplicialThickening.functorMap f i j) ⋙
        extend ⟨f i.as⟩ ⟨f j.as⟩ := by
  refine CategoryTheory.Functor.ext (fun a => ?_) fun _ _ _ => Subsingleton.elim _ _
  show Sigma.mk _ _ = Sigma.mk _ _
  congr 1
  exact SimplicialThickening.hom_ext _ _ _ _ fun t => by
    simp [SimplicialThickening.functorMap, SimplicialThickening.comp_I, path, start, or_and_right,
      exists_or, extend, functor]

/-- The action of a mapping object of the thickening on the nerves of stages. -/
def act (i j : SimplicialThickening J) : nerve (Stage i) ⊗ (i ⟶[SSet] j) ⟶ nerve (Stage j) where
  app _ := ↾fun x => x.1.prod' x.2 ⋙ extend i j
  naturality _ _ _ := rfl

theorem act_map (f : J →o K) (i j : SimplicialThickening J) :
    act i j ≫ nerveMap (functor f j) =
      (nerveMap (functor f i) ⊗ₘ (SimplicialThickening.functor f).map i j) ≫
        act ⟨f i.as⟩ ⟨f j.as⟩ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change (x.1.prod' x.2 ⋙ extend i j) ⋙ functor f j = _
  rw [Functor.assoc, functor_extend]
  rfl

/-- The starting vertex of a stage at `j`, among the vertices up to `j`. -/
def startBelow (j : SimplicialThickening J) : Stage j ⥤ Set.Iic j.as :=
  Monotone.functor (f := fun a => ⟨a.start.as, a.path.left_le _ a.path.right⟩)
    fun _ _ h => start_le_start h

/-- The stages with direct paths are ordered by their starting vertices. -/
theorem edgePath_mono {i i' : Set.Iic j.as} (h : i ≤ i') :
    @LE.le (Stage j) _ ⟨_, CoherentNerve.edgePath i.1 j.as i.2⟩
      ⟨_, CoherentNerve.edgePath i'.1 j.as i'.2⟩ :=
  ⟨h, by
    rintro _ (rfl | rfl) h'
    exacts [Or.inl (le_antisymm h h'), Or.inr rfl]⟩

/-- The stage at `j` with the direct path from a vertex. -/
def direct (j : SimplicialThickening J) : Set.Iic j.as ⥤ Stage j :=
  Monotone.functor (f := fun i => ⟨_, CoherentNerve.edgePath i.1 j.as i.2⟩)
    fun _ _ h => edgePath_mono h

/-- The direct path is contained in every path with the same start. -/
theorem direct_subset (a : Stage j) :
    ((direct j).obj ((startBelow j).obj a)).path.I ⊆ a.path.I := by
  rintro _ (rfl | rfl)
  exacts [a.path.left, a.path.right]

/-- The stage with the direct path precedes every stage with the same start. -/
theorem direct_le (a : Stage j) : (direct j).obj ((startBelow j).obj a) ≤ a :=
  ⟨le_rfl, fun _ h _ => direct_subset a h⟩

/-- The arrows from the stages with direct paths to all stages with the same starts. -/
def ofDirect (j : SimplicialThickening J) : startBelow j ⋙ direct j ⟶ 𝟭 (Stage j) where
  app a := homOfLE (direct_le a)

/-- Stages are equal if they start at the same vertex and their paths have the same vertices. -/
theorem ext_of_mem_iff {a b : Stage j} (h : a.start.as = b.start.as)
    (h' : ∀ t, t ∈ a.path.I ↔ t ∈ b.path.I) : a = b := by
  obtain ⟨⟨r⟩, P⟩ := a
  obtain ⟨⟨r'⟩, P'⟩ := b
  obtain rfl : r = r' := h
  exact congrArg (Sigma.mk _) (SimplicialThickening.hom_ext _ _ _ _ h')

end Stage

/-! ### Resolutions of the functor `j ↦ {i ≤ j}` -/

/-- A path from `i` to `j` includes the vertices up to `i` in those up to `j`. -/
def belowExtend (i j : SimplicialThickening J) : Set.Iic i.as × (i ⟶ j) ⥤ Set.Iic j.as where
  obj x := ⟨x.1, x.1.2.trans (x.2.left_le _ x.2.right)⟩
  map f := homOfLE (leOfHom f.1)

/-- The functor `ι : j ↦ {i ≤ j}`, on mapping objects of the thickening. -/
def belowAct (i j : SimplicialThickening J) :
    nerve (Set.Iic i.as) ⊗ (i ⟶[SSet] j) ⟶ nerve (Set.Iic j.as) where
  app _ := ↾fun x => x.1.prod' x.2 ⋙ belowExtend i j
  naturality _ _ _ := rfl

/-- Simplicial sets `Q j`, on which the mapping objects of the thickening act, form a resolution of
the functor `ι : j ↦ {i ≤ j}` if they are a simplicial functor and two things hold.

* There is a natural map from `Q` to `ι`.  For every `j` it has a section, and the composite with
  the section is joined to the identity of `Q j` along edges that an edge of a mapping object makes
  out of a vertex.  In a diagram of infinity-categories such edges become equivalences.
* The action is free: simplices become equal only if one of them is carried to the other. -/
def IsResolution (Q : SimplicialThickening J → SSet.{v})
    (act : ∀ i j : SimplicialThickening J, Q i ⊗ (i ⟶[SSet] j) ⟶ Q j) : Prop :=
  (∀ j, Q j ◁ eId SSet j ≫ act j j = (ρ_ (Q j)).hom) ∧
  (∀ i j k, act i j ▷ _ ≫ act j k = (α_ _ _ _).hom ≫ Q i ◁ eComp SSet i j k ≫ act i k) ∧
  (∃ π : ∀ j : SimplicialThickening J, Q j ⟶ nerve (Set.Iic j.as),
    (∀ i j, act i j ≫ π j = π i ▷ _ ≫ belowAct i j) ∧
    ∀ j, ∃ (s : nerve (Set.Iic j.as) ⟶ Q j) (h : Q j ⊗ Δ[1] ⟶ Q j),
      s ≫ π j = 𝟙 _ ∧ ι₀ ≫ h = π j ≫ s ∧ ι₁ ≫ h = 𝟙 _ ∧
      ∀ x : (Q j) _⦋0⦌, ∃ (i : SimplicialThickening J) (y : (Q i) _⦋0⦌) (f : (i ⟶[SSet] j) _⦋1⦌),
        SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h) = (act i j).app _ ((Q i).σ 0 y, f)) ∧
  ∀ (i i' j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) (x : (Q i).obj d)
    (f : (i ⟶[SSet] j).obj d) (x' : (Q i').obj d) (f' : (i' ⟶[SSet] j).obj d), i.as ≤ i'.as →
      (act i j).app d (x, f) = (act i' j).app d (x', f') →
        ∃ g : (i ⟶[SSet] i').obj d,
          (act i i').app d (x, g) = x' ∧ (eComp SSet i i' j).app d (g, f') = f

/-- The action of the paths on the stages is free. -/
theorem Stage.act_free {i i' j : SimplicialThickening J} {d : SimplexCategoryᵒᵖ}
    {x : (nerve (Stage i)).obj d} {f : (i ⟶[SSet] j).obj d} {x' : (nerve (Stage i')).obj d}
    {f' : (i' ⟶[SSet] j).obj d} (hi : i.as ≤ i'.as)
    (h : (act i j).app d (x, f) = (act i' j).app d (x', f')) :
    ∃ g : (i ⟶[SSet] i').obj d,
      (act i i').app d (x, g) = x' ∧ (eComp SSet i i' j).app d (g, f') = f := by
  change ComposableArrows (Stage i) _ at x
  change ComposableArrows (i ⟶ j) _ at f
  change ComposableArrows (Stage i') _ at x'
  change ComposableArrows (i' ⟶ j) _ at f'
  have hk (k) : (⟨(x.obj k).start, (x.obj k).path ≫ f.obj k⟩ : Stage j) =
      ⟨(x'.obj k).start, (x'.obj k).path ≫ f'.obj k⟩ :=
    congrArg (fun c : ComposableArrows (Stage j) d.unop.len => c.obj k) h
  have hm (k t) : t ∈ (x.obj k).path.I ∨ t ∈ (f.obj k).I ↔
      t ∈ (x'.obj k).path.I ∨ t ∈ (f'.obj k).I :=
    iff_of_eq (congrArg (fun a : Stage j => t ∈ a.path.I) (hk k))
  have hx (k) {t} (ht : t ∈ (x.obj k).path.I) (h' : i'.as ≤ t) : t ∈ (f.obj k).I := by
    rw [le_antisymm ((x.obj k).path.le_right t ht) (hi.trans h')]
    exact (f.obj k).left
  have hf (k) {t} (ht : t ∈ (f'.obj k).I) (h' : t ≤ i'.as) : t ∈ (x'.obj k).path.I := by
    rw [le_antisymm h' ((f'.obj k).left_le t ht)]
    exact (x'.obj k).path.right
  refine ⟨{
    obj k :=
      { I := (f.obj k).I ∩ Set.Iic i'.as
        left := ⟨(f.obj k).left, hi⟩
        right := ⟨((hm k _).2 (Or.inl (x'.obj k).path.right)).elim (hx k · le_rfl) id, le_rfl⟩
        left_le _ ht := (f.obj k).left_le _ ht.1
        le_right _ ht := ht.2 }
    map e := ⟨⟨⟨Set.inter_subset_inter_left _ (f.map e).1.1.1⟩⟩⟩ },
    CategoryTheory.Functor.ext (fun k => Stage.ext_of_mem_iff
      (congrArg (fun a : Stage j => a.start.as) (hk k)) fun t => ?_)
        fun _ _ _ => Subsingleton.elim _ _,
    CategoryTheory.Functor.ext (fun k => SimplicialThickening.hom_ext _ _ _ _ fun t => ?_)
      fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  · change t ∈ (x.obj k).path.I ∨ t ∈ (f.obj k).I ∧ t ≤ i'.as ↔ t ∈ (x'.obj k).path.I
    refine ⟨?_, fun ht => ((hm k t).2 (Or.inl ht)).imp id (⟨·, (x'.obj k).path.le_right t ht⟩)⟩
    rintro (ht | ht)
    · exact ((hm k t).1 (Or.inl ht)).elim id (hf k · (((x.obj k).path.le_right t ht).trans hi))
    · exact ((hm k t).1 (Or.inr ht.1)).elim id (hf k · ht.2)
  · change t ∈ (f.obj k).I ∧ t ≤ i'.as ∨ t ∈ (f'.obj k).I ↔ t ∈ (f.obj k).I
    refine ⟨?_, fun ht => (le_or_gt t i'.as).imp (⟨ht, ·⟩) fun h' =>
      ((hm k t).1 (Or.inr ht)).resolve_left fun h'' => h'.not_ge ((x'.obj k).path.le_right t h'')⟩
    rintro (ht | ht)
    · exact ht.1
    · exact ((hm k t).2 (Or.inr ht)).elim (hx k · ((f'.obj k).left_le t ht)) id

/-- The nerves of the ordered sets of stages are a resolution of `j ↦ {i ≤ j}`. -/
theorem Stage.isResolution :
    IsResolution (J := J) (fun j => nerve (Stage j)) Stage.act := by
  refine ⟨fun j => ?_, fun i j k => ?_, ⟨fun j => nerveMap (startBelow j), fun _ _ => rfl,
    fun j => ⟨nerveMap (direct j), nerveHomotopy (ofDirect j), rfl, ι₀_nerveHomotopy _,
      ι₁_nerveHomotopy _, fun x => ?_⟩⟩, fun _ _ _ _ _ _ _ _ => act_free⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
    exact congrArg (Sigma.mk _) (Category.comp_id _)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
    exact congrArg (Sigma.mk _) (Category.assoc _ _ _)
  · let a : Stage j := (x : ComposableArrows (Stage j) 0).obj 0
    let b : Stage j := (direct j).obj ((startBelow j).obj a)
    refine ⟨a.start, ComposableArrows.mk₀ ⟨a.start, 𝟙 _⟩,
      ComposableArrows.mk₁ (X₀ := b.path) (X₁ := a.path) ⟨⟨⟨direct_subset a⟩⟩⟩, ?_⟩
    refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
    fin_cases k
    · exact (congrArg (Sigma.mk a.start) (Category.id_comp b.path)).symm
    · exact (congrArg (Sigma.mk a.start) (Category.id_comp a.path)).symm

/-- The action of the mapping objects on the stages, which makes the nerves of the stages a
resolution of the functor `j ↦ {i ≤ j}`. -/
def Stage.resolution :
    {act : ∀ i j : SimplicialThickening J, nerve (Stage i) ⊗ (i ⟶[SSet] j) ⟶ nerve (Stage j) //
      IsResolution (J := J) (fun j => nerve (Stage j)) act} :=
  ⟨Stage.act, Stage.isResolution⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v})

/-- The evaluation of a mapping object of simplicial sets. -/
noncomputable def evalMap (X Y : SSet.{v}) : X ⊗ sHom X Y ⟶ Y :=
  (ihom.ev X).app Y

/-- An element of the simplicial functor `F` over a simplicial functor `σ` out of the thickening
of a linear order `J`: a coherent natural transformation from the functor `ι : j ↦ {i ≤ j}` to the
values of `F` along `σ`.  It consists of a diagram in `F (σ j)` on the stages at `j`, for every `j`,
compatible with the action of the paths: each object over `i ≤ j` is transported along every path
from `i` to `j`.  For a functor to infinity-categories and `J = [n]` the elements are, up to
equivalence, all natural transformations from `ιₙ` in the infinity-category of functors from `[n]`:
`InfinityCat.ElementCone.exists_naturalTransformations`, and as spaces
`FurtherNotions.exists_elementSpace`.

See more: gaitsgory-rozenblyum-vol1 p.472
Convention: points of the source's space; for Kan mapping objects arrows of stages with one start become invertible: coherent transformations are the strict ones from the resolution of `ι` by stages, the pairs of a vertex `i ≤ j` and a path from `i` to `j`; a functor to infinity-categories is a simplicial functor `F`; any linear order `J` in place of `[n]`, any simplicial sets as values and mapping objects. -/
def ElementCone (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) : Type v :=
  {diagram : ∀ j : SimplicialThickening J, nerve (Stage j) ⟶ F.obj (σ.obj j) //
    ∀ i j : SimplicialThickening J,
      Stage.resolution.1 i j ≫ diagram j =
        (diagram i ⊗ₘ (σ.map i j ≫ F.map (σ.obj i) (σ.obj j))) ≫
          evalMap (F.obj (σ.obj i)) (F.obj (σ.obj j))}

namespace ElementCone

variable {F}

/-- The diagram of an element in the value at a vertex. -/
abbrev diagram {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (c : ElementCone F σ)
    (j : SimplicialThickening J) : nerve (Stage j) ⟶ F.obj (σ.obj j) :=
  c.1 j

/-- Extending a path is the same as applying the transport maps. -/
theorem diagram_act {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (c : ElementCone F σ) (i j : SimplicialThickening J) :
    Stage.act i j ≫ c.diagram j =
      (c.diagram i ⊗ₘ (σ.map i j ≫ F.map (σ.obj i) (σ.obj j))) ≫
        evalMap (F.obj (σ.obj i)) (F.obj (σ.obj j)) :=
  c.2 i j

/-- The diagrams of an element, restricted along a map of linear orders, are compatible with
the action of the paths. -/
theorem map_act (f : J →o K)
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening K) C} (c : ElementCone F σ)
    (i j : SimplicialThickening J) :
    Stage.act i j ≫ nerveMap (Stage.functor f j) ≫ c.diagram ⟨f j.as⟩ =
      (nerveMap (Stage.functor f i) ≫ c.diagram ⟨f i.as⟩ ⊗ₘ
        (((SimplicialThickening.functor f).comp SSet σ).map i j ≫ F.map _ _)) ≫
          evalMap _ _ :=
    calc Stage.act i j ≫ nerveMap (Stage.functor f j) ≫ c.diagram ⟨f j.as⟩
        = ((nerveMap (Stage.functor f i) ⊗ₘ (SimplicialThickening.functor f).map i j) ≫
            Stage.act ⟨f i.as⟩ ⟨f j.as⟩) ≫ c.diagram ⟨f j.as⟩ :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Stage.act_map f i j))
      _ = (nerveMap (Stage.functor f i) ⊗ₘ (SimplicialThickening.functor f).map i j) ≫
            (c.diagram ⟨f i.as⟩ ⊗ₘ (σ.map ⟨f i.as⟩ ⟨f j.as⟩ ≫ F.map _ _)) ≫ evalMap _ _ :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (c.diagram_act ⟨f i.as⟩ ⟨f j.as⟩))
      _ = (nerveMap (Stage.functor f i) ≫ c.diagram ⟨f i.as⟩ ⊗ₘ
            ((SimplicialThickening.functor f).map i j ≫ σ.map ⟨f i.as⟩ ⟨f j.as⟩) ≫ F.map _ _) ≫
              evalMap _ _ :=
          ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans
            (congrArg (fun m => (nerveMap (Stage.functor f i) ≫ c.diagram ⟨f i.as⟩ ⊗ₘ m) ≫
              evalMap _ _) (Category.assoc _ _ _).symm))

/-- The element over the restriction of `σ` along a map of linear orders. -/
noncomputable def map (f : J →o K)
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening K) C} (c : ElementCone F σ) :
    ElementCone F ((SimplicialThickening.functor f).comp SSet σ) :=
  ⟨fun j => nerveMap (Stage.functor f j) ≫ c.diagram ⟨f j.as⟩, map_act f c⟩

theorem hext {σ σ' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (h : σ = σ')
    {c : ElementCone F σ} {c' : ElementCone F σ'} (hd : ∀ j, HEq (c.diagram j) (c'.diagram j)) :
    HEq c c' := by
  subst h
  exact heq_of_eq (Subtype.ext (funext fun j => eq_of_heq (hd j)))

theorem map_heq (f : J →o K)
    {σ σ' : EnrichedFunctor SSet.{v} (SimplicialThickening K) C} (h : σ = σ')
    {c : ElementCone F σ} {c' : ElementCone F σ'} (hc : HEq c c') :
    HEq (c.map f) (c'.map f) := by
  subst h
  rw [eq_of_heq hc]

theorem map_id_heq {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (c : ElementCone F σ) : HEq (c.map OrderHom.id) c := by
  refine hext (by rw [SimplicialThickening.functor_id]; rfl) fun j => heq_of_eq ?_
  change nerveMap (Stage.functor OrderHom.id j) ≫ c.diagram j = c.diagram j
  rw [Stage.functor_id]
  rfl

theorem map_comp_heq (f : J →o K) (g : K →o L)
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening L) C} (c : ElementCone F σ) :
    HEq (c.map (g.comp f)) ((c.map g).map f) := by
  refine hext (by rw [SimplicialThickening.functor_comp]; rfl) fun j => heq_of_eq ?_
  change nerveMap (Stage.functor (g.comp f) j) ≫ c.diagram _ =
    nerveMap (Stage.functor f j) ≫ nerveMap (Stage.functor g _) ≫ c.diagram _
  rw [Stage.functor_comp]
  rfl

/-- The map of finite ordinals that a chain in `Fin (n + 1)` is. -/
def indexMap {n : SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (ULift.{v} (Fin (n.len + 1))) m.unop.len) : m.unop ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨fun i => (c.obj i).down, fun a b h => (leOfHom (c.map (homOfLE h)) : c.obj a ≤ c.obj b)⟩

/-- The diagram on the nerve of a linear order `Fin (n + 1)` that a simplex `x` of `X` is. -/
noncomputable def simplexDiagram {X : SSet.{v}} {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    nerve (ULift.{v} (Fin (d.unop.len + 1))) ⟶ X where
  app m := ↾fun c => X.map (indexMap c).op x
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    exact Functor.map_comp_apply X (indexMap c).op g x

/-- In the thickening of an order with one element the mapping object is a point. -/
theorem point_hom_eq {A : SSet.{v}} (g : A ⟶
    ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 1))) ⟶[SSet] ⟨⟨0⟩⟩)) :
    g = toUnit A ≫ eId SSet (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 1))) := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i i' _ => ?_
  swap
  · have : Subsingleton (((g.app m a : ComposableArrows _ _)).obj i ⟶
        ((g.app m a : ComposableArrows _ _)).obj i') :=
      ⟨fun f f' => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    exact Subsingleton.elim _ _
  exact SimplicialThickening.hom_ext _ _ _ _ fun t => by
    have ht : t = ⟨0⟩ := Subsingleton.elim _ _
    subst ht
    exact iff_of_true (SimplicialThickening.Path.left _) (SimplicialThickening.Path.left _)

/-- The constant diagrams of a simplex of the value at a vertex are compatible with the action
of the paths. -/
theorem ofValue_act
    (s : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C)
    {d : SimplexCategoryᵒᵖ} (x : (F.obj (s.obj ⟨⟨0⟩⟩)).obj d)
    (i j : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) :
    Stage.act i j ≫ nerveMap Stage.startMap ≫ simplexDiagram x =
      (nerveMap Stage.startMap ≫ simplexDiagram x ⊗ₘ
        (((SimplicialThickening.functor
          (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _ : d.unop ⟶ ⦋0⦌).toOrderHom.uliftMap).comp SSet s).map i j ≫
            F.map (s.obj ⟨⟨0⟩⟩) (s.obj ⟨⟨0⟩⟩))) ≫
          evalMap (F.obj (s.obj ⟨⟨0⟩⟩)) (F.obj (s.obj ⟨⟨0⟩⟩)) := by
    let f := (SimplicialThickening.functor
      (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _ : d.unop ⟶ ⦋0⦌).toOrderHom.uliftMap)
    have hg : f.map i j = toUnit _ ≫ eId SSet (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 1))) :=
      point_hom_eq (f.map i j)
    have h : f.map i j ≫ s.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫ F.map (s.obj ⟨⟨0⟩⟩) (s.obj ⟨⟨0⟩⟩) =
        toUnit _ ≫ eId SSet (F.obj (s.obj ⟨⟨0⟩⟩)) :=
      (congrArg (· ≫ _) hg).trans ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·)
        ((reassoc_of% (s.map_id ⟨⟨0⟩⟩)) _ |>.trans (F.map_id _))))
    calc Stage.act i j ≫ nerveMap Stage.startMap ≫ simplexDiagram x
        = fst _ _ ≫ nerveMap Stage.startMap ≫ simplexDiagram x := rfl
      _ = (nerveMap Stage.startMap ≫ simplexDiagram x ⊗ₘ toUnit _ ≫ eId SSet _) ≫
            evalMap (F.obj (s.obj ⟨⟨0⟩⟩)) (F.obj (s.obj ⟨⟨0⟩⟩)) := rfl
      _ = _ := by rw [← h]; rfl

/-- A simplex of the value at a vertex as an element over the degenerate simplex at that
vertex. -/
noncomputable def ofValue
    (s : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C)
    {d : SimplexCategoryᵒᵖ} (x : (F.obj (s.obj ⟨⟨0⟩⟩)).obj d) :
    ElementCone F ((SimplicialThickening.functor
      (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _ : d.unop ⟶ ⦋0⦌).toOrderHom.uliftMap).comp SSet s) :=
  ⟨fun _ => nerveMap Stage.startMap ≫ simplexDiagram x, ofValue_act s x⟩

end ElementCone

variable {K : SSet.{v}} (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- An `n`-simplex of elements over `p`: a simplex of `K` and an element over its image. -/
def elements.Simplex (d : SimplexCategoryᵒᵖ) : Type v :=
  Σ base : K.obj d, ElementCone F
    (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C
      from p.app d ⟨base⟩)

/-- Simplices of elements with the same base and the same element are equal. -/
theorem elements.Simplex.ext {d : SimplexCategoryᵒᵖ} {x y : elements.Simplex F p d}
    (h : x.1 = y.1) (h' : HEq x.2 y.2) : x = y :=
  Sigma.ext h h'

/-- The simplicial set of elements of the diagram `p : K ⟶ SimplicialNerve C` of values of the
simplicial functor `F`: the covariant unstraightening of the coherent diagram `p ≫ F`.  For
infinity-categories as values this is an equivalence from functors to coCartesian fibrations:
`FurtherNotions.exists_straightening_elements`.  An `n`-simplex is a pair of an `n`-simplex `σ` of `K`
and a coherent natural transformation from the functor `ιₙ : j ↦ {i ≤ j}` to the values of `F` along
`σ`, as Gaitsgory and Rozenblyum (p.472) describe it.  An object is a pair of a vertex `k` and an
object of the value at `k`; an arrow over an edge from `a` to `b` is an arrow in the value at `b`
from the transport of an object over `a` to an object over `b`.  The fibre over a vertex `k`
receives the value at `k` by `elements.fibreInclusion`, an equivalence for infinity-categories as
values (`InfinityCat.isEquivalence_fibreInclusion`).  For the diagram of a functor from a category
to infinity-categories it is equivalent over the nerve to the relative nerve of the functor
(`FurtherTheory.InfinityCat.exists_isClassifyingEquivalence_relativeNerve`).

Convention: the simplices are the points of the source's spaces `Seqₙ`; covariant, fibres equivalent to the values as the source uses; passing to opposites from the Cartesian case, as it does, makes them opposite. Stages grow forwards in the start, not by inclusion as cone cubes. Meant for infinity-categories as values and Kan mapping objects, but any are allowed.

See more: gaitsgory-rozenblyum-vol1 p.472 ; gaitsgory-rozenblyum-vol1 p.59
See more: lurie-htt p.228 ; lurie-htt p.229 ; lurie-htt p.222 -/
noncomputable def elements : SSet.{v} where
  obj d := elements.Simplex F p d
  map {d d'} g := ↾fun x =>
    (⟨K.map g x.1, by
      have h : p.app d' ⟨K.map g x.1⟩ = (SimplicialNerve C).map g (p.app d ⟨x.1⟩) :=
        NatTrans.naturality_apply p g ⟨x.1⟩
      exact h ▸ x.2.map g.unop.toOrderHom.uliftMap⟩ : elements.Simplex F p d')
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine elements.Simplex.ext F p (Functor.map_id_apply K d x.1) ?_
    exact (eqRec_heq _ _).trans (ElementCone.map_id_heq x.2)
  map_comp {d d' d''} g g' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine elements.Simplex.ext F p (Functor.map_comp_apply K g g' x.1) ?_
    refine (eqRec_heq _ _).trans (HEq.trans (ElementCone.map_comp_heq g'.unop.toOrderHom.uliftMap
      g.unop.toOrderHom.uliftMap x.2) ?_)
    refine HEq.trans ?_ (eqRec_heq _ _).symm
    exact ElementCone.map_heq g'.unop.toOrderHom.uliftMap
      (NatTrans.naturality_apply p g ⟨x.1⟩).symm (eqRec_heq _ _).symm

namespace elements

/-- The projection of the simplicial set of elements to the base. -/
noncomputable def proj : elements F p ⟶ K where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

end elements

namespace elements

variable (k : K _⦋0⦌)

/-- The value of the diagram `p` at a vertex `k`. -/
noncomputable abbrev value : SSet.{v} :=
  F.obj ((show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C from
    p.app _ ⟨k⟩).obj ⟨⟨0⟩⟩)

/-- The simplex of elements over a degeneracy of `k` that a simplex of the value at `k` is. -/
noncomputable def ofValue {d : SimplexCategoryᵒᵖ} (x : (value F p k).obj d) :
    (elements F p).obj d :=
  ⟨K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k,
    have h : p.app d ⟨K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k⟩ =
        (SimplicialNerve C).map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op (p.app _ ⟨k⟩) :=
      NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩
    h ▸ ElementCone.ofValue _ x⟩

/-- The comparison map from the value of the diagram `p` at a vertex `k` to the fibre over `k`
of the simplicial set of elements: an object `x` goes to the element that is `x` on every
stage.  A simplex of the value becomes a transformation from `j ↦ {i ≤ j}` to the constant functor.
For a diagram of infinity-categories the map is an equivalence
(`InfinityCat.isEquivalence_fibreInclusion`), so that the value at `k` is the fibre.

See more: lurie-htt p.228
See more: gaitsgory-rozenblyum-vol1 p.59
See more: gaitsgory-rozenblyum-vol1 p.472
Convention: sources differ: for Gaitsgory and Rozenblyum the fibre over `c` of the coCartesian fibration of a functor is its value at `c`, and passing to opposites gives the Cartesian case; the source states this map for the universal Cartesian fibration, over the opposite of the infinity-category of infinity-categories; here it is for the coCartesian fibration of elements of a coherent diagram, over the base of the diagram itself. -/
noncomputable def fibreInclusion : value F p k ⟶ (fibre (proj F p) k : SSet.{v}) where
  app d := ↾fun x => ⟨ofValue F p k x, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨d.unop.const ⦋0⦌ 0 ≫ 𝟙 _, rfl⟩⟩
  naturality {d d'} g := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine elements.Simplex.ext F p ?_ ?_
    · refine Eq.trans ?_ (Functor.map_comp_apply K (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op g k)
      rfl
    · have h₀ := NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩
      have h₁ := NatTrans.naturality_apply p (d'.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩
      refine (eqRec_heq _ _).trans (HEq.trans ?_ (eqRec_heq _ _).symm)
      refine HEq.trans ?_ (ElementCone.map_heq g.unop.toOrderHom.uliftMap h₀.symm
        (eqRec_heq _ _).symm)
      refine ElementCone.hext (Functor.map_comp_apply (SimplicialNerve C)
        (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op g _) fun j => heq_of_eq ?_
      refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_)
      exact (Functor.map_comp_apply (value F p k) g _ x).symm

end elements

end InfinityCat
