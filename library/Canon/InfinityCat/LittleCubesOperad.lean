import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Algebra.Ring.Real
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.FactorizationHomology.Finitary

/-!
# The infinity-operad of little cubes

The topological category of operators of the little `k`-cubes operad and its homotopy coherent
nerve, the infinity-operad `E_k`.

## Main definitions

* `InfinityCat.RectEmb k`: the space of rectilinear embeddings of the open cube `(-1, 1)^k` in
  itself, the maps `x ↦ (a_i x_i + b_i)_i` with positive `a_i`, with the topology of their
  coefficients.
* `InfinityCat.CubeFam k`: the topological category whose objects are the pointed sets `⟨n⟩`
  and whose morphisms from `⟨m⟩` to `⟨n⟩` are the maps of pointed sets `α` together with, for
  every `j`, a rectilinear embedding in one cube of the disjoint union of the cubes indexed by
  the `i` with `α i = j`.
* `InfinityCat.LittleCubesOperad k`: the homotopy coherent nerve of `CubeFam k`, with the map
  `LittleCubesOperad.ofNerve k` from the nerve of `CubeFam k`, the vertex
  `LittleCubesOperad.vertex k n` of the object `⟨n⟩` and the edge `LittleCubesOperad.edge f` of
  a morphism `f`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The open cube `(-1, 1)^k`: the points of `ℝ^k` all of whose coordinates lie strictly
between `-1` and `1`. -/
def openCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo (-1) 1

/-- The rectilinear embeddings of the open cube `(-1, 1)^k` in itself, given by their
coefficients: a pair `(a, b)` of points of `ℝ^k` with all `a_i` positive such that the map
`x ↦ (a_i x_i + b_i)_i` sends the cube into itself. -/
def RectEmb (k : ℕ) : Type :=
  {c : (Fin k → ℝ) × (Fin k → ℝ) //
    (∀ i, 0 < c.1 i) ∧ ∀ x ∈ openCube k, (fun i => c.1 i * x i + c.2 i) ∈ openCube k}

namespace RectEmb

variable {k : ℕ}

/-- The space of rectilinear embeddings is a subspace of `ℝ^k × ℝ^k`, the space of their
coefficients. -/
instance instTopologicalSpace : TopologicalSpace (RectEmb k) :=
  instTopologicalSpaceSubtype

/-- The factors `a_i` by which a rectilinear embedding rescales the coordinates. -/
def scale (c : RectEmb k) : Fin k → ℝ := c.1.1

/-- The numbers `b_i` by which a rectilinear embedding translates the coordinates. -/
def shift (c : RectEmb k) : Fin k → ℝ := c.1.2

/-- The map `x ↦ (a_i x_i + b_i)_i` of a rectilinear embedding. -/
def toFun (c : RectEmb k) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => c.scale i * x i + c.shift i

/-- The image of the open cube under a rectilinear embedding: a little cube. -/
def image (c : RectEmb k) : Set (Fin k → ℝ) :=
  c.toFun '' openCube k

theorem scale_pos (c : RectEmb k) (i : Fin k) : 0 < c.scale i := c.2.1 i

theorem toFun_mem (c : RectEmb k) {x : Fin k → ℝ} (hx : x ∈ openCube k) :
    c.toFun x ∈ openCube k := c.2.2 x hx

theorem ext {c c' : RectEmb k} (h₁ : c.scale = c'.scale) (h₂ : c.shift = c'.shift) : c = c' :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem toFun_injective (c : RectEmb k) : Function.Injective c.toFun := fun x y h =>
  funext fun i => by
    have := congrFun h i
    simp only [toFun] at this
    exact mul_left_cancel₀ (c.scale_pos i).ne' (add_right_cancel this)

/-- The identity of the cube as a rectilinear embedding. -/
def id (k : ℕ) : RectEmb k :=
  ⟨(fun _ => 1, fun _ => 0), fun _ => by norm_num, fun x hx => by simpa using hx⟩

/-- The composite of two rectilinear embeddings, first `c` and then `c'`. -/
def comp (c' c : RectEmb k) : RectEmb k :=
  ⟨(fun i => c'.scale i * c.scale i, fun i => c'.scale i * c.shift i + c'.shift i),
    fun i => mul_pos (c'.scale_pos i) (c.scale_pos i), fun x hx => by
      have h := c'.toFun_mem (c.toFun_mem hx)
      have e : (fun i => c'.scale i * c.scale i * x i + (c'.scale i * c.shift i + c'.shift i)) =
          c'.toFun (c.toFun x) := funext fun i => by simp only [toFun]; ring
      exact e ▸ h⟩

theorem toFun_id (x : Fin k → ℝ) : (id k).toFun x = x :=
  funext fun i => by simp [toFun, id, scale, shift]

theorem toFun_comp (c' c : RectEmb k) (x : Fin k → ℝ) :
    (c'.comp c).toFun x = c'.toFun (c.toFun x) :=
  funext fun i => by simp only [toFun, comp, scale, shift]; ring

theorem id_comp (c : RectEmb k) : (id k).comp c = c :=
  ext (funext fun i => by simp [comp, id, scale]) (funext fun i => by simp [comp, id, scale, shift])

theorem comp_id (c : RectEmb k) : c.comp (id k) = c :=
  ext (funext fun i => by simp [comp, id, scale]) (funext fun i => by simp [comp, id, scale, shift])

theorem comp_assoc (c'' c' c : RectEmb k) : (c''.comp c').comp c = c''.comp (c'.comp c) :=
  ext (funext fun i => by simp only [comp, scale]; ring)
    (funext fun i => by simp only [comp, scale, shift]; ring)

theorem image_comp_subset (c' c : RectEmb k) : (c'.comp c).image ⊆ c'.image := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c.toFun x, c.toFun_mem hx, (toFun_comp c' c x).symm⟩

theorem continuous_comp : Continuous fun p : RectEmb k × RectEmb k => p.1.comp p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun p : RectEmb k × RectEmb k => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : RectEmb k × RectEmb k => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · exact ((continuous_apply i).comp (continuous_fst.comp h1)).mul
      ((continuous_apply i).comp (continuous_fst.comp h2))
  · exact (((continuous_apply i).comp (continuous_fst.comp h1)).mul
      ((continuous_apply i).comp (continuous_snd.comp h2))).add
        ((continuous_apply i).comp (continuous_snd.comp h1))

end RectEmb

/-- The objects of the category of operators of the little `k`-cubes operad: the natural
numbers, `n` standing for the pointed set `⟨n⟩ = {*, 1, …, n}`, or for `n` cubes. -/
def CubeFam (_k : ℕ) : Type := ℕ

namespace CubeFam

variable {k : ℕ}

/-- What a morphism to `⟨n⟩` does to one cube of its source: it sends it to the base point,
`Sum.inl`, or it embeds it in the cube with the index `j` by a rectilinear embedding. -/
abbrev Slot (k n : ℕ) : Type :=
  PUnit.{1} ⊕ (Σ _ : Fin n, RectEmb k)

/-- The index of the cube in which a cube is embedded, or `none` if it is sent to the base
point. -/
def Slot.index {n : ℕ} (s : Slot k n) : Option (Fin n) :=
  Sum.elim (fun _ => none) (fun s => some s.1) s

/-- Slots for `m` cubes are *disjoint* if two different cubes that are embedded in the same
cube have disjoint images. -/
def Slot.IsDisjoint {m n : ℕ} (f : Fin m → Slot k n) : Prop :=
  ∀ (i i' : Fin m) (j : Fin n) (c c' : RectEmb k), i ≠ i' → f i = Sum.inr ⟨j, c⟩ →
    f i' = Sum.inr ⟨j, c'⟩ → Disjoint c.image c'.image

/-- A morphism from `⟨m⟩` to `⟨n⟩`: for every `i` among the `m` cubes of the source either the
base point or an index `j` and a rectilinear embedding of the cube in itself, such that the
images of two different cubes with the same index `j` are disjoint.  So it is a map `α` of
pointed sets together with, for every `j`, a rectilinear embedding in one cube of the disjoint
union of the cubes indexed by the `i` with `α i = j`. -/
def Hom (k m n : ℕ) : Type :=
  {f : Fin m → Slot k n // Slot.IsDisjoint f}

/-- The map of pointed sets under a morphism: `i` goes to the index of the cube in which the
cube `i` is embedded, or to the base point. -/
def Hom.index {m n : ℕ} (f : Hom k m n) : Fin m → Option (Fin n) :=
  fun i => (f.1 i).index

/-- A slot for a cube of `⟨m⟩` followed by a morphism from `⟨m⟩` to `⟨n⟩`. -/
def Slot.comp {m n : ℕ} (g : Fin m → Slot k n) : Slot k m → Slot k n :=
  Sum.elim (fun _ => Sum.inl PUnit.unit) fun s =>
    Sum.map _root_.id (fun s' : Σ _ : Fin n, RectEmb k =>
      (⟨s'.1, s'.2.comp s.2⟩ : Σ _ : Fin n, RectEmb k)) (g s.1)

theorem Slot.comp_inr_inl {m n : ℕ} (g : Fin m → Slot k n) (j : Fin m) (c : RectEmb k)
    {u : PUnit} (h : g j = Sum.inl u) :
    Slot.comp g (Sum.inr ⟨j, c⟩) = Sum.inl PUnit.unit := by
  change Sum.map _ _ (g j) = _
  rw [h]
  rfl

theorem Slot.comp_inr_inr {m n : ℕ} (g : Fin m → Slot k n) (j : Fin m) (c : RectEmb k)
    {j' : Fin n} {c' : RectEmb k} (h : g j = Sum.inr ⟨j', c'⟩) :
    Slot.comp g (Sum.inr ⟨j, c⟩) = Sum.inr ⟨j', c'.comp c⟩ := by
  change Sum.map _ _ (g j) = _
  rw [h]
  rfl

theorem Slot.comp_eq_inr {m n : ℕ} {g : Fin m → Slot k n} {s : Slot k m} {j' : Fin n}
    {c'' : RectEmb k} (h : Slot.comp g s = Sum.inr ⟨j', c''⟩) :
    ∃ (j : Fin m) (c c' : RectEmb k),
      s = Sum.inr ⟨j, c⟩ ∧ g j = Sum.inr ⟨j', c'⟩ ∧ c'' = c'.comp c := by
  rcases s with u | ⟨j, c⟩
  · exact (Sum.inl_ne_inr h).elim
  · rcases hg : g j with u | ⟨j₁, c'⟩
    · rw [Slot.comp_inr_inl g j c hg] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [Slot.comp_inr_inr g j c hg] at h
      have h' := Sum.inr.inj h
      obtain rfl : j₁ = j' := congrArg Sigma.fst h'
      exact ⟨j, c, c', rfl, hg, (eq_of_heq (Sigma.mk.inj h').2).symm⟩

theorem Slot.index_comp {m n : ℕ} (g : Fin m → Slot k n) (s : Slot k m) :
    (Slot.comp g s).index = s.index.bind fun j => (g j).index := by
  rcases s with u | ⟨j, c⟩
  · rfl
  · rcases hg : g j with u | ⟨j', c'⟩
    · rw [Slot.comp_inr_inl g j c hg]
      change none = (g j).index
      rw [hg]
      rfl
    · rw [Slot.comp_inr_inr g j c hg]
      change some j' = (g j).index
      rw [hg]
      rfl

theorem Slot.isDisjoint_id (n : ℕ) :
    Slot.IsDisjoint (k := k) fun i : Fin n => Sum.inr ⟨i, RectEmb.id k⟩ :=
  fun _ _ _ _ _ hii' h h' => (hii' ((congrArg Sigma.fst (Sum.inr.inj h)).trans
    (congrArg Sigma.fst (Sum.inr.inj h')).symm)).elim

theorem Slot.isDisjoint_comp {l m n : ℕ} (f : Hom k l m) (g : Hom k m n) :
    Slot.IsDisjoint fun i => Slot.comp g.1 (f.1 i) := by
  intro i i' j' c c' hii' h h'
  obtain ⟨j, c₁, c₂, h1, h2, rfl⟩ := Slot.comp_eq_inr h
  obtain ⟨j₁, c₁', c₂', h1', h2', rfl⟩ := Slot.comp_eq_inr h'
  by_cases hj : j = j₁
  · subst hj
    have h3 : c₂ = c₂' := by
      have := Sum.inr.inj (h2.symm.trans h2')
      exact eq_of_heq (Sigma.mk.inj this).2
    subst h3
    have hd := f.2 i i' j c₁ c₁' hii' h1 h1'
    rw [Set.disjoint_left] at hd ⊢
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [RectEmb.toFun_comp, RectEmb.toFun_comp] at hxy
    exact hd ⟨x, hx, rfl⟩ ⟨y, hy, c₂.toFun_injective hxy⟩
  · exact (g.2 j j₁ j' c₂ c₂' hj h2 h2').mono (RectEmb.image_comp_subset _ _)
      (RectEmb.image_comp_subset _ _)

/-- The identity of `⟨n⟩` embeds every cube in the cube with the same index by the
identity. -/
def Hom.id (k n : ℕ) : Hom k n n :=
  ⟨fun i => Sum.inr ⟨i, RectEmb.id k⟩, Slot.isDisjoint_id n⟩

/-- The composite of two morphisms sends a cube to the base point if one of the two does, and
composes the two rectilinear embeddings otherwise. -/
def Hom.comp {l m n : ℕ} (f : Hom k l m) (g : Hom k m n) : Hom k l n :=
  ⟨fun i => Slot.comp g.1 (f.1 i), Slot.isDisjoint_comp f g⟩

theorem Hom.id_comp {m n : ℕ} (f : Hom k m n) : (Hom.id k m).comp f = f :=
  Subtype.ext (funext fun i => by
    change Sum.map _ _ (f.1 i) = f.1 i
    rcases f.1 i with u | ⟨j, c⟩
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk j) (RectEmb.comp_id c)))

theorem Hom.comp_id {m n : ℕ} (f : Hom k m n) : f.comp (Hom.id k n) = f :=
  Subtype.ext (funext fun i => by
    change Slot.comp _ (f.1 i) = f.1 i
    rcases f.1 i with u | ⟨j, c⟩
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk j) (RectEmb.id_comp c)))

theorem Hom.comp_assoc {l m n p : ℕ} (f : Hom k l m) (g : Hom k m n) (h : Hom k n p) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Subtype.ext (funext fun i => by
    change Slot.comp h.1 (Slot.comp g.1 (f.1 i)) =
      Slot.comp (fun j => Slot.comp h.1 (g.1 j)) (f.1 i)
    rcases f.1 i with u | ⟨j, c⟩
    · rfl
    · change Slot.comp h.1 (Slot.comp g.1 (Sum.inr ⟨j, c⟩)) =
        Sum.map _ _ (Slot.comp h.1 (g.1 j))
      rcases hg : g.1 j with u | ⟨j', c'⟩
      · rw [Slot.comp_inr_inl g.1 j c hg]
        rfl
      · rw [Slot.comp_inr_inr g.1 j c hg]
        rcases hh : h.1 j' with u | ⟨j'', c''⟩
        · rw [Slot.comp_inr_inl h.1 j' _ hh, Slot.comp_inr_inl h.1 j' _ hh]
          rfl
        · rw [Slot.comp_inr_inr h.1 j' _ hh, Slot.comp_inr_inr h.1 j' _ hh]
          exact congrArg Sum.inr (congrArg (Sigma.mk j'') (RectEmb.comp_assoc c'' c' c).symm))

/-- The category of operators of the little `k`-cubes operad. -/
instance instCategory : Category.{0} (CubeFam k) where
  Hom m n := Hom k m n
  id n := Hom.id k n
  comp f g := Hom.comp f g
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

/-- The topology on the set of morphisms from `⟨m⟩` to `⟨n⟩`: that of a subspace of the product
over the `m` cubes of the source of the disjoint unions of a point and `n` copies of the space
of rectilinear embeddings.  It is the topology of the disjoint union over the maps of pointed
sets `α` of the products over `j` of the spaces of rectilinear embeddings in one cube of the
cubes indexed by the `i` with `α i = j`, each with the topology of its coefficients. -/
instance Hom.instTopologicalSpace (m n : ℕ) : TopologicalSpace (Hom k m n) :=
  instTopologicalSpaceSubtype

/-- The space of morphisms between two objects of the category of operators. -/
instance instTopologicalSpaceHom (m n : CubeFam k) : TopologicalSpace (m ⟶ n) :=
  Hom.instTopologicalSpace m n

theorem Slot.continuous_comp {m n : ℕ} :
    Continuous fun q : (Fin m → Slot k n) × Slot k m => Slot.comp q.1 q.2 := by
  refine ProdSumDom.continuous_prod_sum continuous_const ?_
  refine ProdSumDom.continuous_prod_sigma fun j => ?_
  have h : Continuous fun q : RectEmb k × Slot k n =>
      Sum.map _root_.id (fun s' : Σ _ : Fin n, RectEmb k =>
        (⟨s'.1, s'.2.comp q.1⟩ : Σ _ : Fin n, RectEmb k)) q.2 := by
    refine ProdSumDom.continuous_prod_sum
      (show Continuous fun p : RectEmb k × PUnit.{1} => (Sum.inl p.2 : Slot k n) from
        continuous_inl.comp continuous_snd) ?_
    refine ProdSumDom.continuous_prod_sigma fun j' => ?_
    exact continuous_inr.comp (continuous_sigmaMk.comp
      (RectEmb.continuous_comp.comp continuous_swap))
  exact h.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))

theorem continuous_comp (l m n : CubeFam k) :
    Continuous fun p : (l ⟶ m) × (m ⟶ n) => p.1 ≫ p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact Slot.continuous_comp.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

/-- The category of operators of the little `k`-cubes operad is enriched in topological
spaces: the morphisms between two objects form a space and composition is continuous. -/
instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{0} (CubeFam k) where
  Hom m n := TopCat.of (m ⟶ n)
  id n := TopCat.ofHom ⟨fun _ => 𝟙 n, continuous_const⟩
  comp l m n := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp l m n⟩
  id_comp m n := by ext f; exact Category.id_comp (f : m ⟶ n)
  comp_id m n := by ext f; exact Category.comp_id (f : m ⟶ n)
  assoc l m n p := by ext f; exact Category.assoc (f.1 : l ⟶ m) f.2.1 f.2.2
  homEquiv {m n} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id n := rfl
  homEquiv_comp f g := rfl

/-- The simplicial category of operators of the little `k`-cubes operad: the simplicial set of
morphisms between two objects is the singular simplicial set of their space of morphisms. -/
instance instSimplicialCategory : SimplicialCategory (CubeFam k) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := CubeFam k) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

end CubeFam

/-- The infinity-operad `E_k` of little `k`-cubes: the homotopy coherent nerve of the
topological category of operators of the little `k`-cubes operad.

The objects of the topological category are the pointed sets `⟨n⟩ = {*, 1, …, n}`, for the
natural numbers `n`.  A morphism from `⟨m⟩` to `⟨n⟩` is a map of pointed sets `α` together
with, for every `j` other than the base point, a rectilinear embedding in the open cube
`(-1, 1)^k` of the disjoint union of the copies of this cube indexed by the `i` with
`α i = j`: each copy is embedded by a map `x ↦ (a_1 x_1 + b_1, …, a_k x_k + b_k)` with positive
`a_1, …, a_k`, and the images of different copies are disjoint.  The morphisms from `⟨m⟩` to
`⟨n⟩` form a space, the disjoint union over `α` of the products over `j` of the spaces of
these rectilinear embeddings, each a subspace of the space of the coefficients `a` and `b` of
its components.  The composite of two morphisms has the composite map of pointed sets, and
embeds a cube by the composite of the two rectilinear embeddings that are applied to it.

The simplicial sets of morphisms are the singular simplicial sets of these spaces, and
`E_k` is the homotopy coherent nerve of the simplicial category: a vertex is a natural number,
an edge is a morphism, and the simplices of higher dimension carry the paths and homotopies in
the spaces of morphisms that make composition coherent.

See more: lurie-ha p.758
See more: lurie-ha p.759
Convention: a morphism is given cube by cube, the base point or an index j and a rectilinear embedding of the one cube, with disjoint images for equal j; this is the source's pair of a map of pointed sets and rectilinear embeddings of the fibres, and its topology is that of the coefficients. -/
def LittleCubesOperad (k : ℕ) : SSet.{0} :=
  SimplicialNerve (CubeFam k)

namespace LittleCubesOperad

variable {k : ℕ}

/-- The map from the nerve of the category of operators to the infinity-operad of little
`k`-cubes: a chain of composable morphisms is a simplex all of whose paths and homotopies are
constant. -/
def ofNerve (k : ℕ) : nerve (CubeFam k) ⟶ LittleCubesOperad k :=
  CoherentNerve.ofNerve (CubeFam k)

/-- The vertex of the infinity-operad of little `k`-cubes given by the object `⟨n⟩`. -/
def vertex (k n : ℕ) : (LittleCubesOperad k) _⦋0⦌ :=
  (ofNerve k).app (op ⦋0⦌) (ComposableArrows.mk₀ (n : CubeFam k))

/-- The edge of the infinity-operad of little `k`-cubes given by a morphism from `⟨m⟩` to
`⟨n⟩`. -/
def edge {m n : ℕ} (f : CubeFam.Hom k m n) : (LittleCubesOperad k) _⦋1⦌ :=
  (ofNerve k).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (X₀ := (m : CubeFam k)) (X₁ := (n : CubeFam k)) f)

end LittleCubesOperad

end InfinityCat
