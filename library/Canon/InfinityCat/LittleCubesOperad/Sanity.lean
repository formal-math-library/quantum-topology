import Canon.InfinityCat.LittleCubesOperad
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# Tests of the infinity-operad of little cubes

The infinity-operad `E_k` of little `k`-cubes is the homotopy coherent nerve of the topological
category whose objects are the pointed sets `⟨n⟩` and whose morphisms are the maps of pointed
sets together with rectilinear embeddings of cubes.

* Rectilinear embeddings: a pair of coefficients `(a, b)` gives one exactly when `0 < a_i`,
  `-1 ≤ b_i - a_i` and `b_i + a_i ≤ 1`; the map is an open embedding of the cube in itself
  with image an open box; the reflection `x ↦ -x` of the interval is not one; the cube of
  dimension `0` has exactly one.
* Morphisms: the two halves of the interval form a morphism from `⟨2⟩` to `⟨1⟩`; two copies of
  the identity do not, their images overlap; for `k = 0` no morphism embeds two cubes in
  one; a composite embeds a cube by the composite of the two maps and has the composite map
  of pointed sets.
* The simplicial set: its vertices are the objects `⟨n⟩`, its edges are the morphisms, and the
  structure map to the nerve of pointed finite sets sends an edge to its map of pointed sets.
  No edge of `E_0` from `⟨2⟩` to `⟨1⟩` keeps both points, so `E_0` has no operations with two
  inputs, and the edges of `E_1` from `⟨1⟩` to `⟨1⟩` embed the interval by increasing maps.
  The edges of `E_k` from `⟨1⟩` to `⟨1⟩` carry the cube into itself: the factors of their
  rectilinear embeddings are at most `1`, so the doubling of the cube gives no edge.
  Two morphisms are the faces of a 2-simplex whose third face is an identity exactly when a
  path joins them in the space of morphisms.
* The topology: for `k = 1` a morphism that embeds two intervals in one is never homotopic to
  the morphism with the two intervals exchanged, the order of the intervals cannot change
  along a path; for `k ≥ 2` there are two cubes that can be exchanged along a path, so `E_1`
  is not commutative up to homotopy and `E_k` for `k ≥ 2` is.  In particular `E_k` for `k ≥ 2`
  has a 2-simplex that the nerve of the underlying category does not have.
* The category `Operad.LittleCubesTensor k`, in which a cube is given by its corners in the unit
  cube `[0, 1]^k`, is the same category: rewriting the cubes is a functor that is the identity
  on objects and bijective on morphisms.
-/

namespace InfinityCat

namespace LittleCubesOperadSanity

open CategoryTheory Simplicial Opposite unitInterval LittleCubesOperad

noncomputable section

variable {k : ℕ}

/-! ### Rectilinear embeddings -/

/-- A pair `(a, b)` is the pair of coefficients of a rectilinear embedding of the cube
`(-1, 1)^k` in itself exactly when every `a_i` is positive and the interval
`(b_i - a_i, b_i + a_i)` lies in `(-1, 1)`. -/
theorem exists_rectEmb_iff (a b : Fin k → ℝ) :
    (∃ c : RectEmb k, c.scale = a ∧ c.shift = b) ↔
      ∀ i, 0 < a i ∧ -1 ≤ b i - a i ∧ b i + a i ≤ 1 := by
  constructor
  · rintro ⟨c, rfl, rfl⟩ i
    exact ⟨c.scale_pos i, c.shift_bounds i⟩
  · intro h
    exact ⟨RectEmb.ofCoeff a b (fun i => (h i).1) fun i => (h i).2, rfl, rfl⟩

/-- A rectilinear embedding is determined by its map. -/
theorem rectEmb_toFun_injective : Function.Injective (RectEmb.toFun : RectEmb k → _) := by
  intro c c' h
  have h0 : c.shift = c'.shift := funext fun i => by
    have := congrFun (congrFun h 0) i
    simpa [RectEmb.toFun] using this
  refine RectEmb.ext (funext fun i => ?_) h0
  have := congrFun (congrFun h fun _ => 1) i
  simp only [RectEmb.toFun, mul_one, h0] at this
  exact add_right_cancel this

/-- The map of a rectilinear embedding is an open embedding that sends the cube into the cube,
onto the open box with the sides `(b_i - a_i, b_i + a_i)`. -/
theorem isOpenEmbedding_rectEmb (c : RectEmb k) :
    Topology.IsOpenEmbedding c.toFun ∧ Set.MapsTo c.toFun (openCube k) (openCube k) ∧
      c.toFun '' openCube k =
        Set.univ.pi fun i => Set.Ioo (c.shift i - c.scale i) (c.shift i + c.scale i) :=
  ⟨c.isOpenEmbedding_toFun, fun _ hx => c.toFun_mem hx, c.image_eq⟩

/-- The identity is a rectilinear embedding, and the composite of two rectilinear embeddings
has the composite map. -/
theorem rectEmb_id_comp (c' c : RectEmb k) (x : Fin k → ℝ) :
    (RectEmb.id k).toFun x = x ∧ (c'.comp c).toFun x = c'.toFun (c.toFun x) :=
  ⟨RectEmb.toFun_id x, RectEmb.toFun_comp c' c x⟩

/-- The reflection `x ↦ -x` of the interval `(-1, 1)` is an open embedding of the interval in
itself that is not rectilinear: the factors of a rectilinear embedding are positive. -/
theorem not_exists_rectEmb_neg : ¬ ∃ c : RectEmb 1, ∀ x, c.toFun x = -x := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (hc 0) 0
  have h1 := congrFun (hc fun _ => 1) 0
  simp only [RectEmb.toFun, Pi.zero_apply, mul_zero, zero_add, neg_zero, mul_one,
    Pi.neg_apply] at h0 h1
  have := c.scale_pos 0
  linarith

/-- The map `x ↦ x / 2 + 1 / 2` of the interval, onto its right half, is rectilinear, and the
map `x ↦ x + 1 / 2` is not: it does not send the interval into itself. -/
theorem exists_rectEmb_half_and_not_translate :
    (∃ c : RectEmb 1, ∀ x, c.toFun x = fun _ => x 0 / 2 + 1 / 2) ∧
      ¬ ∃ c : RectEmb 1, ∀ x, c.toFun x = fun _ => x 0 + 1 / 2 := by
  constructor
  · refine ⟨RectEmb.ofCoeff (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num), fun x => funext fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change 1 / 2 * x 0 + 1 / 2 = _
    ring
  · rintro ⟨c, hc⟩
    have h := mem_openCube_iff.1 (c.toFun_mem (x := fun _ => 3 / 4)
      (mem_openCube_iff.2 fun _ => by norm_num)) 0
    rw [hc] at h
    norm_num at h

/-- The space of rectilinear embeddings is a subspace of the space `ℝ^k × ℝ^k` of their
coefficients, and the map of a rectilinear embedding depends continuously on it. -/
theorem isEmbedding_rectEmb_coeff :
    Topology.IsEmbedding (fun c : RectEmb k => (c.scale, c.shift)) ∧
      Continuous fun p : RectEmb k × (Fin k → ℝ) => p.1.toFun p.2 :=
  ⟨Topology.IsEmbedding.subtypeVal, continuous_pi fun i =>
    (((continuous_apply i).comp (RectEmb.continuous_scale.comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).add
      ((continuous_apply i).comp (RectEmb.continuous_shift.comp continuous_fst))⟩

/-- The cube of dimension `0` is a point, and it has exactly one rectilinear embedding. -/
theorem existsUnique_rectEmb_zero : ∃! _c : RectEmb 0, True :=
  ⟨RectEmb.id 0, trivial, fun _ _ => RectEmb.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-! ### Morphisms of the category of operators -/

/-- The morphism from `⟨2⟩` to `⟨1⟩` given by two rectilinear embeddings with disjoint
images. -/
def pair (c₀ c₁ : RectEmb k) (h : Disjoint c₀.image c₁.image) : CubeFam.Hom k 2 1 :=
  ⟨![Sum.inr ⟨0, c₀⟩, Sum.inr ⟨0, c₁⟩], by
    intro i i' j c c' hii' hi hi'
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hii'
    · obtain rfl : c₀ = c := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi)).2
      obtain rfl : c₁ = c' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi')).2
      exact h
    · obtain rfl : c₁ = c := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi)).2
      obtain rfl : c₀ = c' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi')).2
      exact h.symm
    · exact absurd rfl hii'⟩

/-- Two rectilinear embeddings with disjoint images form a morphism from `⟨2⟩` to `⟨1⟩`, and
every morphism that embeds both cubes arises in this way. -/
theorem exists_hom_two_one_iff (c₀ c₁ : RectEmb k) :
    (∃ f : CubeFam.Hom k 2 1, f.1 0 = Sum.inr ⟨0, c₀⟩ ∧ f.1 1 = Sum.inr ⟨0, c₁⟩) ↔
      Disjoint (c₀.toFun '' openCube k) (c₁.toFun '' openCube k) :=
  ⟨fun ⟨f, h0, h1⟩ => f.2 0 1 0 c₀ c₁ (by decide) h0 h1, fun h => ⟨pair c₀ c₁ h, rfl, rfl⟩⟩

/-- The two halves of the interval: there is a morphism from `⟨2⟩` to `⟨1⟩` of the little
intervals operad that embeds the first interval onto `(-1, 0)` and the second onto
`(0, 1)`. -/
theorem exists_hom_halves :
    ∃ (f : CubeFam.Hom 1 2 1) (c₀ c₁ : RectEmb 1),
      f.1 0 = Sum.inr ⟨0, c₀⟩ ∧ f.1 1 = Sum.inr ⟨0, c₁⟩ ∧
        c₀.toFun '' openCube 1 = {x | x 0 ∈ Set.Ioo (-1 : ℝ) 0} ∧
        c₁.toFun '' openCube 1 = {x | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by
  let c₀ : RectEmb 1 := RectEmb.ofCoeff (fun _ => 1 / 2) (fun _ => -1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num)
  let c₁ : RectEmb 1 := RectEmb.ofCoeff (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num)
  have h₀ : c₀.toFun '' openCube 1 = {x | x 0 ∈ Set.Ioo (-1 : ℝ) 0} := by
    refine c₀.image_eq.trans (Set.ext fun x => ?_)
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_one, Set.mem_ofPred_eq]
    change x 0 ∈ Set.Ioo (-1 / 2 - 1 / 2 : ℝ) (-1 / 2 + 1 / 2) ↔ _
    norm_num
  have h₁ : c₁.toFun '' openCube 1 = {x | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by
    refine c₁.image_eq.trans (Set.ext fun x => ?_)
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_one, Set.mem_ofPred_eq]
    change x 0 ∈ Set.Ioo (1 / 2 - 1 / 2 : ℝ) (1 / 2 + 1 / 2) ↔ _
    norm_num
  have hd : Disjoint c₀.image c₁.image := by
    change Disjoint (c₀.toFun '' openCube 1) (c₁.toFun '' openCube 1)
    rw [h₀, h₁, Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_lt.2 hx'.1.le)
  exact ⟨pair c₀ c₁ hd, c₀, c₁, rfl, rfl, h₀, h₁⟩

/-- Two copies of the identity of the cube do not form a morphism from `⟨2⟩` to `⟨1⟩`: their
images are not disjoint. -/
theorem not_exists_hom_id_id :
    ¬ ∃ f : CubeFam.Hom k 2 1,
      f.1 0 = Sum.inr ⟨0, RectEmb.id k⟩ ∧ f.1 1 = Sum.inr ⟨0, RectEmb.id k⟩ := by
  rintro ⟨f, h0, h1⟩
  exact Set.disjoint_left.1 (f.2 0 1 0 _ _ (by decide) h0 h1) (RectEmb.id k).shift_mem_image
    (RectEmb.id k).shift_mem_image

/-- For `k = 0` the cube is a point, and no morphism embeds two cubes in one: every morphism
from `⟨2⟩` to `⟨1⟩` sends one of the two to the base point.  The operad `E_0` has no
operations with two inputs. -/
theorem hom_zero_two_one (f : CubeFam.Hom 0 2 1) :
    f.1 0 = Sum.inl PUnit.unit ∨ f.1 1 = Sum.inl PUnit.unit := by
  rcases h0 : f.1 0 with u | ⟨j, c⟩
  · exact Or.inl rfl
  · rcases h1 : f.1 1 with u | ⟨j', c'⟩
    · exact Or.inr rfl
    · obtain rfl : j = j' := Subsingleton.elim _ _
      have hd := f.2 0 1 j c c' (by decide) h0 h1
      obtain rfl : c = c' := existsUnique_rectEmb_zero.unique trivial trivial
      exact absurd c.shift_mem_image fun h => Set.disjoint_left.1 hd h h

/-- There is exactly one morphism from `⟨0⟩` to `⟨n⟩`. -/
theorem existsUnique_hom_zero (n : ℕ) : ∃! _f : CubeFam.Hom k 0 n, True :=
  ⟨⟨Fin.elim0, fun i => i.elim0⟩, trivial, fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩

/-- The composite of two morphisms embeds a cube by the composite of the maps of the two
rectilinear embeddings that are applied to it, in the cube in which the second embeds. -/
theorem comp_apply_inr {l m n : ℕ} (f : CubeFam.Hom k l m) (g : CubeFam.Hom k m n) {i : Fin l}
    {j : Fin m} {j' : Fin n} {c c' : RectEmb k} (hf : f.1 i = Sum.inr ⟨j, c⟩)
    (hg : g.1 j = Sum.inr ⟨j', c'⟩) :
    ∃ c'' : RectEmb k, (f.comp g).1 i = Sum.inr ⟨j', c''⟩ ∧
      ∀ x, c''.toFun x = c'.toFun (c.toFun x) := by
  refine ⟨c'.comp c, ?_, RectEmb.toFun_comp c' c⟩
  change CubeFam.Slot.comp g.1 (f.1 i) = _
  rw [hf]
  exact CubeFam.Slot.comp_inr_inr g.1 j c hg

/-- The composite of two morphisms sends a cube to the base point if the first does, or if the
second sends the cube in which the first embeds it to the base point. -/
theorem comp_apply_inl {l m n : ℕ} (f : CubeFam.Hom k l m) (g : CubeFam.Hom k m n) (i : Fin l) :
    (f.1 i = Sum.inl PUnit.unit → (f.comp g).1 i = Sum.inl PUnit.unit) ∧
      ∀ (j : Fin m) (c : RectEmb k), f.1 i = Sum.inr ⟨j, c⟩ → g.1 j = Sum.inl PUnit.unit →
        (f.comp g).1 i = Sum.inl PUnit.unit := by
  refine ⟨fun hf => ?_, fun j c hf hg => ?_⟩
  · change CubeFam.Slot.comp g.1 (f.1 i) = _
    rw [hf]
    rfl
  · change CubeFam.Slot.comp g.1 (f.1 i) = _
    rw [hf]
    exact CubeFam.Slot.comp_inr_inl g.1 j c hg

/-- The map of pointed sets of a composite is the composite of the maps of pointed sets, and
that of an identity is the identity. -/
theorem index_comp {l m n : ℕ} (f : CubeFam.Hom k l m) (g : CubeFam.Hom k m n) (i : Fin l) :
    (f.comp g).index i = (f.index i).bind g.index ∧ (CubeFam.Hom.id k l).index i = some i :=
  ⟨CubeFam.Slot.index_comp g.1 (f.1 i), rfl⟩

/-- The map of pointed sets of a morphism does not change along a path in the space of
morphisms: the space of morphisms from `⟨m⟩` to `⟨n⟩` is the disjoint union of its subspaces
of morphisms with a given map of pointed sets. -/
theorem index_eq_of_joined {m n : ℕ} {f g : CubeFam.Hom k m n} (h : Joined f g) :
    f.index = g.index := by
  obtain ⟨γ⟩ := h
  have := ((CubeFam.isLocallyConstant_hom_index (k := k) m n).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace 0 1
  simpa using this

/-- The space of morphisms from `⟨m⟩` to `⟨n⟩` is the disjoint union of its subspaces of
morphisms with a given map of pointed sets: the map of pointed sets of a morphism is locally
constant. -/
theorem isLocallyConstant_index (m n : ℕ) :
    IsLocallyConstant fun f : CubeFam.Hom k m n => f.index :=
  CubeFam.isLocallyConstant_hom_index m n

/-- The morphism from `⟨m⟩` to `⟨1⟩` that embeds `m` cubes in one cube by rectilinear
embeddings with pairwise disjoint images. -/
def ofCubes {m : ℕ} (c : Fin m → RectEmb k)
    (h : Pairwise fun i i' => Disjoint (c i).image (c i').image) : CubeFam.Hom k m 1 :=
  ⟨fun i => Sum.inr ⟨0, c i⟩, fun i i' _ c₁ c₂ hii' hi hi' => by
    obtain rfl : c i = c₁ := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi)).2
    obtain rfl : c i' = c₂ := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi')).2
    exact h hii'⟩

/-- The morphisms from `⟨m⟩` to `⟨1⟩` that send no cube to the base point form the space of
rectilinear embeddings of `m` cubes in one cube: the space of the `m`-tuples of rectilinear
embeddings with pairwise disjoint images, a subspace of `(ℝ^k × ℝ^k)^m`. -/
theorem isEmbedding_ofCubes (m : ℕ) :
    Topology.IsEmbedding
        (fun c : {c : Fin m → RectEmb k //
          Pairwise fun i i' => Disjoint (c i).image (c i').image} => ofCubes c.1 c.2) ∧
      Set.range (fun c : {c : Fin m → RectEmb k //
          Pairwise fun i i' => Disjoint (c i).image (c i').image} => ofCubes c.1 c.2) =
        {f | ∀ i, f.index i = some 0} := by
  constructor
  · have h1 : Topology.IsEmbedding
        (Pi.map fun (_ : Fin m) (c : RectEmb k) => (Sum.inr ⟨0, c⟩ : CubeFam.Slot k 1)) :=
      Topology.IsEmbedding.piMap fun _ =>
        Topology.IsEmbedding.inr.comp Topology.IsOpenEmbedding.sigmaMk.isEmbedding
    have h2 : Continuous fun c : {c : Fin m → RectEmb k //
        Pairwise fun i i' => Disjoint (c i).image (c i').image} => ofCubes c.1 c.2 :=
      continuous_induced_rng.2 (h1.continuous.comp continuous_subtype_val)
    exact Topology.IsEmbedding.of_comp h2 continuous_subtype_val
      (h1.comp Topology.IsEmbedding.subtypeVal)
  · ext f
    constructor
    · rintro ⟨c, rfl⟩ i
      rfl
    · intro hf
      have key : ∀ i, ∃ c : RectEmb k, f.1 i = Sum.inr ⟨0, c⟩ := fun i => by
        have hi := hf i
        rcases h : f.1 i with u | ⟨j, c⟩
        · rw [CubeFam.Hom.index, h] at hi
          exact absurd hi (Option.some_ne_none _).symm
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          exact ⟨c, rfl⟩
      choose c hc using key
      exact ⟨⟨c, fun i i' hii' => f.2 i i' 0 _ _ hii' (hc i) (hc i')⟩,
        Subtype.ext (funext fun i => (hc i).symm)⟩

/-! ### Vertices, edges and the structure map -/

/-- The vertices of the infinity-operad of little `k`-cubes are the pointed sets `⟨n⟩`: every
vertex is the vertex of exactly one natural number. -/
theorem bijective_vertex : Function.Bijective (vertex k) :=
  LittleCubesOperad.bijective_vertex

/-- The edge of a morphism from `⟨m⟩` to `⟨n⟩` goes from the vertex `⟨m⟩` to the vertex
`⟨n⟩`, and the degenerate edge at `⟨n⟩` is the edge of the identity. -/
theorem δ_edge {m n : ℕ} (f : CubeFam.Hom k m n) :
    (LittleCubesOperad k).δ 1 (edge f) = vertex k m ∧
      (LittleCubesOperad k).δ 0 (edge f) = vertex k n ∧
      (LittleCubesOperad k).σ 0 (vertex k n) = edge (CubeFam.Hom.id k n) :=
  ⟨δ_one_edge f, δ_zero_edge f, σ_zero_vertex n⟩

/-- The edges of the infinity-operad of little `k`-cubes are the morphisms: every edge is the
edge of exactly one morphism between the objects of its ends. -/
theorem existsUnique_hom_of_edge (e : (LittleCubesOperad k) _⦋1⦌) :
    ∃ m n : ℕ, (LittleCubesOperad k).δ 1 e = vertex k m ∧
      (LittleCubesOperad k).δ 0 e = vertex k n ∧ ∃! f : CubeFam.Hom k m n, edge f = e := by
  obtain ⟨m, n, f, rfl⟩ := exists_eq_edge e
  exact ⟨m, n, δ_one_edge f, δ_zero_edge f, f, rfl, fun g hg => edge_injective hg⟩

/-- The operad `E_0` has no operations with two inputs: every edge of `E_0` from `⟨2⟩` to
`⟨1⟩` is the edge of a morphism that sends one of the two points to the base point, since two
copies of the cube of dimension `0`, a point, do not have disjoint images in one copy. -/
theorem exists_hom_of_edge_zero (e : (LittleCubesOperad 0) _⦋1⦌)
    (h₁ : (LittleCubesOperad 0).δ 1 e = vertex 0 2)
    (h₀ : (LittleCubesOperad 0).δ 0 e = vertex 0 1) :
    ∃ f : CubeFam.Hom 0 2 1, edge f = e ∧
      (f.1 0 = Sum.inl PUnit.unit ∨ f.1 1 = Sum.inl PUnit.unit) := by
  obtain ⟨m, n, f, rfl⟩ := exists_eq_edge e
  obtain rfl : m = 2 := LittleCubesOperad.bijective_vertex.1 ((δ_one_edge f).symm.trans h₁)
  obtain rfl : n = 1 := LittleCubesOperad.bijective_vertex.1 ((δ_zero_edge f).symm.trans h₀)
  exact ⟨f, rfl, hom_zero_two_one f⟩

/-- The operations with one input of the little intervals operad keep the order of the
interval: every edge of `E_1` from `⟨1⟩` to `⟨1⟩` is the edge of a morphism whose rectilinear
embedding of the interval, if it has one, is strictly increasing.  So the reflection of the
interval gives no edge. -/
theorem exists_hom_of_edge_one (e : (LittleCubesOperad 1) _⦋1⦌)
    (h₁ : (LittleCubesOperad 1).δ 1 e = vertex 1 1)
    (h₀ : (LittleCubesOperad 1).δ 0 e = vertex 1 1) :
    ∃ f : CubeFam.Hom 1 1 1, edge f = e ∧
      ∀ c : RectEmb 1, f.1 0 = Sum.inr ⟨0, c⟩ →
        ∀ x y : Fin 1 → ℝ, x 0 < y 0 → c.toFun x 0 < c.toFun y 0 := by
  obtain ⟨m, n, f, rfl⟩ := exists_eq_edge e
  obtain rfl : m = 1 := LittleCubesOperad.bijective_vertex.1 ((δ_one_edge f).symm.trans h₁)
  obtain rfl : n = 1 := LittleCubesOperad.bijective_vertex.1 ((δ_zero_edge f).symm.trans h₀)
  refine ⟨f, rfl, fun c _ x y hxy => ?_⟩
  change c.scale 0 * x 0 + c.shift 0 < c.scale 0 * y 0 + c.shift 0
  exact add_lt_add_left (mul_lt_mul_of_pos_left hxy (c.scale_pos 0)) _

/-- The operations with one input of the little cubes operad carry the cube into itself: every
edge of `E_k` from `⟨1⟩` to `⟨1⟩` is the edge of a morphism whose rectilinear embedding, if it
has one, has all its factors at most `1` and moves the centre of the cube by at most what the
shrunken cube leaves free.  So the doubling `x ↦ 2 x` and the translation `x ↦ x + 1 / 2` give
no edge. -/
theorem exists_hom_of_edge_scale_le_one (e : (LittleCubesOperad k) _⦋1⦌)
    (h₁ : (LittleCubesOperad k).δ 1 e = vertex k 1)
    (h₀ : (LittleCubesOperad k).δ 0 e = vertex k 1) :
    ∃ f : CubeFam.Hom k 1 1, edge f = e ∧
      ∀ c : RectEmb k, f.1 0 = Sum.inr ⟨0, c⟩ →
        ∀ i, c.scale i ≤ 1 ∧ |c.shift i| ≤ 1 - c.scale i := by
  obtain ⟨m, n, f, rfl⟩ := exists_eq_edge e
  obtain rfl : m = 1 := LittleCubesOperad.bijective_vertex.1 ((δ_one_edge f).symm.trans h₁)
  obtain rfl : n = 1 := LittleCubesOperad.bijective_vertex.1 ((δ_zero_edge f).symm.trans h₀)
  refine ⟨f, rfl, fun c _ i => ?_⟩
  have h := c.shift_bounds i
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The structure map to the nerve of the category of pointed finite sets sends the vertex
`⟨n⟩` to the pointed set `⟨n⟩` and the edge of a morphism to its map of pointed sets. -/
theorem proj_app {m n : ℕ} (f : CubeFam.Hom k m n) :
    (proj k).app _ (vertex k n) = NFin.pt n ∧
      (proj k).app _ (edge f) =
        ComposableArrows.mk₁ (X₀ := FinPtd.of m) (X₁ := FinPtd.of n) f.index :=
  ⟨(CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor k) 0
      (ComposableArrows.mk₀ (n : CubeFam k))).trans (ComposableArrows.ext₀ rfl),
    (CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor k) 1
      (ComposableArrows.mk₁ (X₀ := (m : CubeFam k)) (X₁ := (n : CubeFam k)) f)).trans
      (CoherentNerve.mk₁_comp (C := CubeFam k) (X := m) (Y := n) f (CubeFam.indexFunctor k))⟩

/-! ### Homotopies -/

/-- Two morphisms from `⟨m⟩` to `⟨n⟩` are the faces of a 2-simplex whose third face is the
identity of `⟨n⟩` exactly when a path joins them in the space of morphisms: the simplices of
dimension 2 carry the paths of the spaces of morphisms. -/
theorem exists_two_simplex_iff {m n : ℕ} (f g : CubeFam.Hom k m n) :
    (∃ S : (LittleCubesOperad k) _⦋2⦌,
        (LittleCubesOperad k).δ 0 S = edge (CubeFam.Hom.id k n) ∧
        (LittleCubesOperad k).δ 1 S = edge f ∧ (LittleCubesOperad k).δ 2 S = edge g) ↔
      Joined f g :=
  exists_two_simplex_iff_joined f g

/-! ### The little intervals operad is not commutative up to homotopy -/

/-- The position of an interval in the interval, or the number `a` for the base point. -/
def position (a : ℝ) : CubeFam.Slot 1 1 → ℝ :=
  Sum.elim (fun _ => a) fun s => s.2.shift 0

theorem continuous_position (a : ℝ) : Continuous (position a) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ =>
    (continuous_apply 0).comp RectEmb.continuous_shift⟩

theorem position_le (a : ℝ) (ha : 1 ≤ a) (s : CubeFam.Slot 1 1) : position a s ≤ a := by
  rcases s with u | ⟨j, c⟩
  · exact le_rfl
  · have := c.shift_bounds 0
    have := c.scale_pos 0
    change c.shift 0 ≤ a
    linarith

/-- The difference of the positions of the two intervals of a morphism from `⟨2⟩` to `⟨1⟩` of
the little intervals operad, with the base point counted at two different places. -/
def gap (f : CubeFam.Hom 1 2 1) : ℝ :=
  position 10 (f.1 1) - position 5 (f.1 0)

theorem continuous_gap : Continuous gap := by
  have h : ∀ i : Fin 2, Continuous fun f : CubeFam.Hom 1 2 1 => f.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact ((continuous_position 10).comp (h 1)).sub ((continuous_position 5).comp (h 0))

theorem gap_ne_zero (f : CubeFam.Hom 1 2 1) : gap f ≠ 0 := by
  unfold gap
  rcases h0 : f.1 0 with u | ⟨j, c⟩
  · have := position_le 10 (by norm_num) (f.1 1)
    rcases h1 : f.1 1 with u' | ⟨j', c'⟩
    · change (10 : ℝ) - 5 ≠ 0
      norm_num
    · have := c'.shift_bounds 0
      have := c'.scale_pos 0
      change c'.shift 0 - 5 ≠ 0
      intro h
      linarith
  · rcases h1 : f.1 1 with u' | ⟨j', c'⟩
    · have := c.shift_bounds 0
      have := c.scale_pos 0
      change (10 : ℝ) - c.shift 0 ≠ 0
      intro h
      linarith
    · obtain rfl : j = j' := Subsingleton.elim _ _
      have hd := RectEmb.shift_ne_of_disjoint (f.2 0 1 j c c' (by decide) h0 h1)
      change c'.shift 0 - c.shift 0 ≠ 0
      intro h
      exact hd (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        linarith)

/-- For `k = 1` the order of two intervals in the interval does not change along a path:
a morphism that embeds two intervals in one is not joined by a path to the morphism with the
two intervals exchanged. -/
theorem not_joined_swap {c₀ c₁ : RectEmb 1} {f g : CubeFam.Hom 1 2 1}
    (hf0 : f.1 0 = Sum.inr ⟨0, c₀⟩) (hf1 : f.1 1 = Sum.inr ⟨0, c₁⟩)
    (hg0 : g.1 0 = Sum.inr ⟨0, c₁⟩) (hg1 : g.1 1 = Sum.inr ⟨0, c₀⟩) : ¬ Joined f g := by
  rintro ⟨γ⟩
  have hf : gap f = c₁.shift 0 - c₀.shift 0 := by
    unfold gap
    rw [hf0, hf1]
    rfl
  have hg : gap g = c₀.shift 0 - c₁.shift 0 := by
    unfold gap
    rw [hg0, hg1]
    rfl
  have hc := continuous_gap.comp γ.continuous
  have h0 : (gap ∘ γ) 0 = gap f := congrArg gap γ.source
  have h1 : (gap ∘ γ) 1 = gap g := congrArg gap γ.target
  have hne := gap_ne_zero f
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc
      (show (0 : ℝ) ∈ Set.Icc ((gap ∘ γ) 0) ((gap ∘ γ) 1) by
        rw [h0, h1, hg]
        rw [hf] at hlt
        constructor <;> linarith)
    exact gap_ne_zero _ ht
  · obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hc
      (show (0 : ℝ) ∈ Set.Icc ((gap ∘ γ) 1) ((gap ∘ γ) 0) by
        rw [h0, h1, hg]
        rw [hf] at hgt
        constructor <;> linarith)
    exact gap_ne_zero _ ht

/-- The infinity-operad of little intervals is not commutative up to homotopy: a morphism that
embeds two intervals in one and the morphism with the two intervals exchanged are never the
faces of a 2-simplex whose third face is an identity. -/
theorem not_exists_two_simplex_swap (c₀ c₁ : RectEmb 1) (f g : CubeFam.Hom 1 2 1)
    (hf0 : f.1 0 = Sum.inr ⟨0, c₀⟩) (hf1 : f.1 1 = Sum.inr ⟨0, c₁⟩)
    (hg0 : g.1 0 = Sum.inr ⟨0, c₁⟩) (hg1 : g.1 1 = Sum.inr ⟨0, c₀⟩) :
    ¬ ∃ S : (LittleCubesOperad 1) _⦋2⦌,
      (LittleCubesOperad 1).δ 0 S = edge (CubeFam.Hom.id 1 1) ∧
      (LittleCubesOperad 1).δ 1 S = edge f ∧ (LittleCubesOperad 1).δ 2 S = edge g :=
  fun h => not_joined_swap hf0 hf1 hg0 hg1 ((exists_two_simplex_iff f g).1 h)

/-! ### The little cubes operads of dimension at least two are commutative up to homotopy -/

/-- A family of morphisms is continuous if what it does to each cube is. -/
theorem continuous_hom {T : Type*} [TopologicalSpace T] {m n : ℕ} {γ : T → CubeFam.Hom k m n}
    (h : ∀ i, Continuous fun t => (γ t).1 i) : Continuous γ :=
  continuous_induced_rng.2 (continuous_pi h)

/-- The cube with sides of length `1 / 2` and centre `q`. -/
def smallCube (q : Fin k → ℝ) (hq : ∀ i, |q i| ≤ 1 / 2) : RectEmb k :=
  RectEmb.ofCoeff (fun _ => 1 / 4) q (fun _ => by norm_num) fun i => by
    have := abs_le.1 (hq i)
    constructor <;> linarith

theorem disjoint_smallCube {q : Fin k → ℝ} (hq : ∀ i, |q i| ≤ 1 / 2)
    (hq' : ∀ i, |(-q) i| ≤ 1 / 2) (h : ∃ i, 1 / 4 ≤ |q i|) :
    Disjoint (smallCube q hq).image (smallCube (-q) hq').image := by
  obtain ⟨i, hi⟩ := h
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [RectEmb.image_eq] at hx hx'
  have h1 : x i ∈ Set.Ioo (q i - 1 / 4) (q i + 1 / 4) := hx i (Set.mem_univ i)
  have h2 : x i ∈ Set.Ioo (-q i - 1 / 4) (-q i + 1 / 4) := hx' i (Set.mem_univ i)
  rcases le_abs.1 hi with h | h
  · linarith [h1.1, h2.2]
  · linarith [h1.2, h2.1]

/-- The centre of the first of two cubes at the time `t`: it moves from `(-1/2, 0, 0, …)` to
`(1/2, 0, 0, …)` through `(0, 1/2, 0, …)`, and the second cube is opposite to it. -/
def centre (k : ℕ) (t : ℝ) : Fin (k + 2) → ℝ :=
  fun i => if i = 0 then t - 1 / 2 else if i = 1 then min t (1 - t) else 0

theorem continuous_centre : Continuous (centre k) :=
  continuous_pi fun i => by
    unfold centre
    split_ifs
    · exact continuous_id.sub continuous_const
    · exact continuous_id.min (continuous_const.sub continuous_id)
    · exact continuous_const

theorem abs_centre_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : Fin (k + 2)) :
    |centre k t i| ≤ 1 / 2 := by
  unfold centre
  split_ifs
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [min_eq_right h]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem abs_neg_centre_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : Fin (k + 2)) :
    |(-centre k t) i| ≤ 1 / 2 := by
  rw [Pi.neg_apply, abs_neg]
  exact abs_centre_le h0 h1 i

theorem exists_le_abs_centre (t : ℝ) : ∃ i, 1 / 4 ≤ |centre k t i| := by
  by_cases ha : t ≤ 1 / 4
  · refine ⟨0, ?_⟩
    rw [show centre k t 0 = t - 1 / 2 from if_pos rfl]
    exact le_abs.2 (Or.inr (by linarith))
  · by_cases hb : 3 / 4 ≤ t
    · refine ⟨0, ?_⟩
      rw [show centre k t 0 = t - 1 / 2 from if_pos rfl]
      exact le_abs.2 (Or.inl (by linarith))
    · refine ⟨1, ?_⟩
      have h10 : (1 : Fin (k + 2)) ≠ 0 := by simp
      rw [show centre k t 1 = min t (1 - t) from (if_neg h10).trans (if_pos rfl)]
      refine le_abs.2 (Or.inl (le_min ?_ ?_)) <;> linarith

theorem centre_one : centre k 1 = -centre k 0 := by
  funext i
  unfold centre
  simp only [Pi.neg_apply]
  split_ifs <;> norm_num

/-- Two cubes exchanged along a path: the morphism from `⟨2⟩` to `⟨1⟩` that embeds the first
cube with centre `centre k t` and the second opposite to it. -/
def swapPath (k : ℕ) (t : I) : CubeFam.Hom (k + 2) 2 1 :=
  pair (smallCube (centre k t) (abs_centre_le t.2.1 t.2.2))
    (smallCube (-centre k t) (abs_neg_centre_le t.2.1 t.2.2))
    (disjoint_smallCube _ _ (exists_le_abs_centre t))

theorem continuous_swapPath : Continuous (swapPath k) := by
  have hc : Continuous fun t : I => centre k t := continuous_centre.comp continuous_subtype_val
  have h₀ : Continuous fun t : I => smallCube (centre k t) (abs_centre_le t.2.1 t.2.2) :=
    continuous_induced_rng.2 (continuous_const.prodMk hc)
  have h₁ : Continuous fun t : I => smallCube (-centre k t) (abs_neg_centre_le t.2.1 t.2.2) :=
    continuous_induced_rng.2 (continuous_const.prodMk hc.neg)
  refine continuous_hom fun i => ?_
  fin_cases i
  · exact continuous_inr.comp (continuous_sigmaMk.comp h₀)
  · exact continuous_inr.comp (continuous_sigmaMk.comp h₁)

/-- For `k ≥ 2` the infinity-operad of little `k`-cubes is commutative up to homotopy: there
are two cubes in the cube, embedded by a morphism from `⟨2⟩` to `⟨1⟩`, such that this morphism
and the morphism with the two cubes exchanged are the faces of a 2-simplex whose third face is
an identity. -/
theorem exists_two_simplex_swap (k : ℕ) :
    ∃ (c₀ c₁ : RectEmb (k + 2)) (f g : CubeFam.Hom (k + 2) 2 1),
      f.1 0 = Sum.inr ⟨0, c₀⟩ ∧ f.1 1 = Sum.inr ⟨0, c₁⟩ ∧
      g.1 0 = Sum.inr ⟨0, c₁⟩ ∧ g.1 1 = Sum.inr ⟨0, c₀⟩ ∧
      ∃ S : (LittleCubesOperad (k + 2)) _⦋2⦌,
        (LittleCubesOperad (k + 2)).δ 0 S = edge (CubeFam.Hom.id (k + 2) 1) ∧
        (LittleCubesOperad (k + 2)).δ 1 S = edge f ∧
        (LittleCubesOperad (k + 2)).δ 2 S = edge g := by
  have e₁ : smallCube (centre k (1 : I)) (abs_centre_le (1 : I).2.1 (1 : I).2.2) =
      smallCube (-centre k (0 : I)) (abs_neg_centre_le (0 : I).2.1 (0 : I).2.2) :=
    RectEmb.ext rfl (by
      change centre k 1 = -centre k 0
      exact centre_one)
  have e₂ : smallCube (-centre k (1 : I)) (abs_neg_centre_le (1 : I).2.1 (1 : I).2.2) =
      smallCube (centre k (0 : I)) (abs_centre_le (0 : I).2.1 (0 : I).2.2) :=
    RectEmb.ext rfl (by
      change -centre k 1 = centre k 0
      rw [centre_one, neg_neg])
  refine ⟨_, _, swapPath k 0, swapPath k 1, rfl, rfl, ?_, ?_,
    (exists_two_simplex_iff _ _).2 ⟨⟨⟨swapPath k, continuous_swapPath⟩, rfl, rfl⟩⟩⟩
  · exact congrArg (fun c => (Sum.inr ⟨0, c⟩ : CubeFam.Slot (k + 2) 1)) e₁
  · exact congrArg (fun c => (Sum.inr ⟨0, c⟩ : CubeFam.Slot (k + 2) 1)) e₂

/-- For `k ≥ 2` the infinity-operad of little `k`-cubes has a 2-simplex with a degenerate face
whose two other faces differ.  The nerve of a category has no such 2-simplex, there the face
opposite to the vertex `1` is the composite of the two others: the homotopy coherent nerve
carries the topology of the spaces of morphisms. -/
theorem exists_two_simplex_δ_one_ne_δ_two (k : ℕ) :
    ∃ S : (LittleCubesOperad (k + 2)) _⦋2⦌,
      (∃ v, (LittleCubesOperad (k + 2)).δ 0 S = (LittleCubesOperad (k + 2)).σ 0 v) ∧
      (LittleCubesOperad (k + 2)).δ 1 S ≠ (LittleCubesOperad (k + 2)).δ 2 S := by
  obtain ⟨c₀, c₁, f, g, hf0, hf1, hg0, -, S, h0, h1, h2⟩ := exists_two_simplex_swap k
  refine ⟨S, ⟨vertex (k + 2) 1, h0.trans (σ_zero_vertex 1).symm⟩, ?_⟩
  rw [h1, h2]
  intro h
  have hfg : f = g := edge_injective h
  have hc : c₀ = c₁ := by
    have := hf0.symm.trans ((congrArg (fun f : CubeFam.Hom (k + 2) 2 1 => f.1 0) hfg).trans hg0)
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2
  exact RectEmb.shift_ne_of_disjoint (f.2 0 1 0 c₀ c₁ (by decide) hf0 hf1) (congrArg _ hc)

/-! ### The category of operators with cubes given by their corners -/

/-- The little cube of a rectilinear embedding in the unit cube `[0, 1]^k`, by its corners: the
map `x ↦ (x + 1) / 2` carries the box with the sides `(b_i - a_i, b_i + a_i)` to the box with
the corners `(b - a + 1) / 2` and `(b + a + 1) / 2`. -/
def toLittleCube (c : RectEmb k) : Operad.LittleCube k where
  lo i := (c.shift i - c.scale i + 1) / 2
  hi i := (c.shift i + c.scale i + 1) / 2
  zero_le_lo i := by
    have := c.shift_bounds i
    linarith
  lo_lt_hi i := by
    have := c.scale_pos i
    linarith
  hi_le_one i := by
    have := c.shift_bounds i
    linarith

theorem toLittleCube_injective : Function.Injective (toLittleCube : RectEmb k → _) := by
  intro c c' h
  have hlo := congrArg Operad.LittleCube.lo h
  have hhi := congrArg Operad.LittleCube.hi h
  refine RectEmb.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 : (c.shift i - c.scale i + 1) / 2 = (c'.shift i - c'.scale i + 1) / 2 :=
      congrFun hlo i
    have h2 : (c.shift i + c.scale i + 1) / 2 = (c'.shift i + c'.scale i + 1) / 2 :=
      congrFun hhi i
    linarith
  · have h1 : (c.shift i - c.scale i + 1) / 2 = (c'.shift i - c'.scale i + 1) / 2 :=
      congrFun hlo i
    have h2 : (c.shift i + c.scale i + 1) / 2 = (c'.shift i + c'.scale i + 1) / 2 :=
      congrFun hhi i
    linarith

theorem toLittleCube_surjective : Function.Surjective (toLittleCube : RectEmb k → _) := by
  intro d
  refine ⟨RectEmb.ofCoeff (fun i => d.hi i - d.lo i) (fun i => d.hi i + d.lo i - 1)
    (fun i => sub_pos.2 (d.lo_lt_hi i)) (fun i => ?_), ?_⟩
  · have := d.zero_le_lo i
    have := d.hi_le_one i
    constructor <;> linarith
  · refine Operad.LittleCube.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (d.hi i + d.lo i - 1 - (d.hi i - d.lo i) + 1) / 2 = d.lo i
      ring
    · change (d.hi i + d.lo i - 1 + (d.hi i - d.lo i) + 1) / 2 = d.hi i
      ring

/-- The rectilinear embeddings of the cube `(-1, 1)^k` in itself are the little cubes in
`[0, 1]^k` with given corners; the identity is the unit cube, and the composite of two
rectilinear embeddings is the composite of the little cubes. -/
theorem toLittleCube_bijective :
    Function.Bijective (toLittleCube : RectEmb k → _) ∧
      toLittleCube (RectEmb.id k) = Operad.LittleCube.unit ∧
      ∀ c' c : RectEmb k, toLittleCube (c'.comp c) = (toLittleCube c').comp (toLittleCube c) := by
  refine ⟨⟨toLittleCube_injective, toLittleCube_surjective⟩, ?_, fun c' c => ?_⟩
  · refine Operad.LittleCube.ext (funext fun i => ?_) (funext fun i => ?_)
    · change ((0 : ℝ) - 1 + 1) / 2 = 0
      norm_num
    · change ((0 : ℝ) + 1 + 1) / 2 = 1
      norm_num
  · refine Operad.LittleCube.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (c'.scale i * c.shift i + c'.shift i - c'.scale i * c.scale i + 1) / 2 =
        ((c'.shift i + c'.scale i + 1) / 2 - (c'.shift i - c'.scale i + 1) / 2) *
          ((c.shift i - c.scale i + 1) / 2) + (c'.shift i - c'.scale i + 1) / 2
      ring
    · change (c'.scale i * c.shift i + c'.shift i + c'.scale i * c.scale i + 1) / 2 =
        ((c'.shift i + c'.scale i + 1) / 2 - (c'.shift i - c'.scale i + 1) / 2) *
          ((c.shift i + c.scale i + 1) / 2) + (c'.shift i - c'.scale i + 1) / 2
      ring

/-- The images of two rectilinear embeddings are disjoint exactly when the open boxes of their
little cubes are. -/
theorem disjoint_openBox_iff (c c' : RectEmb k) :
    Disjoint (toLittleCube c).openBox (toLittleCube c').openBox ↔
      Disjoint (c.toFun '' openCube k) (c'.toFun '' openCube k) := by
  have key : ∀ (c : RectEmb k) (y : Fin k → ℝ),
      y ∈ c.image ↔ (fun i => (y i + 1) / 2) ∈ (toLittleCube c).openBox := by
    intro c y
    rw [RectEmb.image_eq]
    simp only [Operad.LittleCube.openBox, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
    refine forall_congr' fun i => ?_
    change _ ↔ (c.shift i - c.scale i + 1) / 2 < (y i + 1) / 2 ∧
      (y i + 1) / 2 < (c.shift i + c.scale i + 1) / 2
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  change _ ↔ Disjoint c.image c'.image
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h y hy hy'
    exact h ((key c y).1 hy) ((key c' y).1 hy')
  · intro h x hx hx'
    have e : x = fun i => ((2 * x i - 1) + 1) / 2 := funext fun i => by ring
    rw [e] at hx hx'
    exact h ((key c _).2 hx) ((key c' _).2 hx')

/-- What a morphism does to one cube, with the cube given by its corners. -/
def toCornerSlot {n : ℕ} : CubeFam.Slot k n → Option (Fin n × Operad.LittleCube k) :=
  Sum.elim (fun _ => none) fun s => some (s.1, toLittleCube s.2)

theorem toCornerSlot_injective {n : ℕ} :
    Function.Injective (toCornerSlot : CubeFam.Slot k n → _) := by
  rintro (u | ⟨j, c⟩) (u' | ⟨j', c'⟩) h
  · rfl
  · exact absurd h (Option.some_ne_none _).symm
  · exact absurd h (Option.some_ne_none _)
  · have h' := Prod.mk.inj (Option.some.inj h)
    obtain rfl : j = j' := h'.1
    obtain rfl : c = c' := toLittleCube_injective h'.2
    rfl

theorem toCornerSlot_surjective {n : ℕ} :
    Function.Surjective (toCornerSlot : CubeFam.Slot k n → _) := by
  rintro (_ | ⟨j, d⟩)
  · exact ⟨Sum.inl PUnit.unit, rfl⟩
  · obtain ⟨c, rfl⟩ := toLittleCube_surjective d
    exact ⟨Sum.inr ⟨j, c⟩, rfl⟩

theorem toCornerSlot_eq_some {n : ℕ} {s : CubeFam.Slot k n} {j : Fin n}
    {d : Operad.LittleCube k} (h : toCornerSlot s = some (j, d)) :
    ∃ c : RectEmb k, s = Sum.inr ⟨j, c⟩ ∧ toLittleCube c = d := by
  rcases s with u | ⟨j', c⟩
  · exact absurd h (Option.some_ne_none _).symm
  · have h' := Prod.mk.inj (Option.some.inj h)
    obtain rfl : j' = j := h'.1
    exact ⟨c, rfl, h'.2⟩

/-- The morphism of the category with cubes given by their corners that a morphism of the
category of operators stands for. -/
def toCornerHom {m n : ℕ} (f : CubeFam.Hom k m n) : Operad.LittleCubesTensor.Hom k m n :=
  ⟨fun i => toCornerSlot (f.1 i), by
    intro a b j c d hab ha hb
    obtain ⟨c', hc, rfl⟩ := toCornerSlot_eq_some ha
    obtain ⟨d', hd, rfl⟩ := toCornerSlot_eq_some hb
    exact (disjoint_openBox_iff c' d').2 (f.2 a b j c' d' hab hc hd)⟩

theorem toCornerHom_bijective {m n : ℕ} :
    Function.Bijective (toCornerHom : CubeFam.Hom k m n → _) := by
  constructor
  · intro f g h
    refine Subtype.ext (funext fun i => toCornerSlot_injective ?_)
    exact congrFun (congrArg Subtype.val h) i
  · intro g
    choose s hs using fun i => toCornerSlot_surjective (k := k) (g.1 i)
    refine ⟨⟨s, ?_⟩, Subtype.ext (funext hs)⟩
    intro i i' j c c' hii' hi hi'
    refine (disjoint_openBox_iff c c').1 (g.2 i i' j _ _ hii' ?_ ?_)
    · rw [← hs i, hi]
      rfl
    · rw [← hs i', hi']
      rfl

/-- The functor from the category of operators of the little `k`-cubes operad to the category
`Operad.LittleCubesTensor k` of the same name whose cubes are given by their corners in
`[0, 1]^k`. -/
def toCorners (k : ℕ) : CubeFam k ⥤ Operad.LittleCubesTensor k where
  obj n := n
  map f := toCornerHom f
  map_id n := Subtype.ext (funext fun i => by
    change some ((i : Fin n), toLittleCube (RectEmb.id k)) = some (i, Operad.LittleCube.unit)
    rw [toLittleCube_bijective.2.1])
  map_comp {l m n} f g := Subtype.ext (funext fun i => by
    change toCornerSlot (CubeFam.Slot.comp g.1 (f.1 i)) =
      (toCornerSlot (f.1 i)).bind fun p =>
        (toCornerSlot (g.1 p.1)).map fun q => (q.1, q.2.comp p.2)
    rcases hf : f.1 i with u | ⟨j, c⟩
    · rfl
    · rcases hg : g.1 j with u | ⟨j', c'⟩
      · rw [CubeFam.Slot.comp_inr_inl g.1 j c hg]
        change none = (toCornerSlot (g.1 j)).map _
        rw [hg]
        rfl
      · rw [CubeFam.Slot.comp_inr_inr g.1 j c hg]
        change _ = (toCornerSlot (g.1 j)).map _
        rw [hg]
        change some (j', toLittleCube (c'.comp c)) =
          some (j', (toLittleCube c').comp (toLittleCube c))
        rw [toLittleCube_bijective.2.2])

/-- The category of operators of the little `k`-cubes operad is the category
`Operad.LittleCubesTensor k`, in which a cube is given by its corners in the unit cube
`[0, 1]^k`: the functor that rewrites the cubes is the identity on objects and bijective on
morphisms. -/
theorem toCorners_bijective (m n : CubeFam k) :
    Function.Bijective (toCorners k).obj ∧
      Function.Bijective ((toCorners k).map : (m ⟶ n) → _) :=
  ⟨Function.bijective_id, toCornerHom_bijective⟩

end

end LittleCubesOperadSanity

end InfinityCat
