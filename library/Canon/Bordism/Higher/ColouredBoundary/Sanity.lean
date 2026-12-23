import Canon.Bordism.Higher.ColouredBoundary
import Canon.Bordism.Higher.Structured.Sanity
import Canon.Lemmas.Bordism.Higher.ColouredStructureExtension
import Canon.Lemmas.Bordism.Higher.FramedIntervalProduct
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.HalfCircle
import Canon.Lemmas.Bordism.Higher.TiltedLine
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Tests for bordisms with coloured boundary

The simplices of the value of `HigherBord.PBordStrBdryGamma F E n d` at `⟨m⟩` are the parts
over the closed half-space of `ℝ^∞` of the tuples of structured bordisms that cross the
hyperplane transversally.  Every graph lies over the half-space; over a point of the coloured
boundary it has a tangent vector that leaves the hyperplane, and inside a cut a tangent vector
of the cut that does; the entries of a tuple lie over pairwise disjoint manifolds.  The value
at `⟨0⟩` has one simplex for each choice of intervals, the fold map takes unions, the Segal
morphisms pick an entry and determine a tuple, and the swap exchanges the entries.

For the tautological bundles over the Grassmannians these are the bordisms of ordinary manifolds
with boundary: the halves of the embedded bordisms, without any structure, that cross the hyperplane
transversally, also inside the cuts.
The structure is a contractible choice: structures given over the boundary of a simplex extend to
the simplex, once the Euclidean space of the Grassmannian is enlarged.

The product of a framed bordism with coloured boundary with an open interval, in a new last box
direction, is a framed bordism with coloured boundary: its cuts in the new direction may meet the
coloured boundary.

Example: the right half of the oriented circle, an oriented arc with its two end points on the
hyperplane, a `1`-morphism from the empty set to the empty set whose coloured boundary consists
of two points.  Its structure is over a point with the line `ℝ`, the classifying space of
`SO(1)` with its tautological bundle: an orientation, induced on the two end points with the
normal direction free.  Non-examples: the half of a line that crosses the hyperplane over one
of its intervals, where its cut, a point, would lie on the hyperplane; the point of the framed
bordisms, which lies in the hyperplane, as it has no tangent vector that leaves the hyperplane.

The inclusion `HigherBord.PBordStrBdryGamma.inclusion F E n d` keeps the intervals of a tuple of
structured bordisms and moves every graph by the shift of `ℝ^∞` that puts `1` in front.  It is
injective, its image consists of tuples with empty coloured boundary, so that the half of the
circle is not in its image, it is a bijection at `⟨0⟩`, and it commutes with the fold map: the
inclusion of a disjoint union is the disjoint union of the inclusions.  The point, moved by it,
is a bordism with empty coloured boundary.
-/

namespace HigherBord.ColouredBoundarySanity

open CategoryTheory Opposite Bundle Simplicial HigherCat

section General

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]
variable {n d l m : ℕ}
variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### The simplices -/

/-- A tuple of bordisms with coloured boundary is the part, over the sequences of `ℝ^∞` with
first coordinate `≥ 0`, of a tuple of structured bordisms with the same intervals. -/
theorem exists_eq_inter (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L) :
    ∃ q : (((PBordStrGamma F E n d).obj m).obj K).obj L, q.1.1 = p.1.1 ∧
      ∀ β, p.1.2 β = q.1.2 β ∩ {z | 0 ≤ z.1.1.1 0} := by
  obtain ⟨q, hI, -, hG⟩ := p.2
  exact ⟨q, hI, hG⟩

/-- Every graph of a tuple of bordisms with coloured boundary lies over the closed half-space:
the first coordinate in `ℝ^∞` of its points is not negative. -/
theorem zero_le_of_mem (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf F E d L.unop.len} (hz : z ∈ p.1.2 β) : 0 ≤ z.1.1.1 0 := by
  obtain ⟨q, -, -, hG⟩ := p.2
  rw [hG β] at hz
  exact hz.2

/-- Over a point of the coloured boundary, a bordism with coloured boundary has a tangent
vector that leaves the hyperplane: its first coordinate in `ℝ^∞` is not `0`. -/
theorem exists_ne_of_mem (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf F E d L.unop.len} (hz : z ∈ p.1.2 β) (h0 : z.1.1.1 0 = 0) :
    ∃ z' ∈ p.1.2 β, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 := by
  obtain ⟨q, -, htr, hG⟩ := p.2
  rw [hG β] at hz ⊢
  obtain ⟨z', hz', hpt, hne⟩ := (htr β).1 z hz.1 h0
  refine ⟨z', ⟨hz', ?_⟩, hpt, hne⟩
  show 0 ≤ z'.1.1.1 0
  rw [hpt]
  exact hz.2

/-- Over a point of the coloured boundary that lies, in the box direction `i`, over one of the
intervals, a bordism with coloured boundary has a tangent vector that leaves the hyperplane
and has no component in the box directions from `i` on: the cut there is a manifold with
boundary as well. -/
theorem exists_cut_ne_of_mem (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L)
    (β : Fin m) (i : Fin d) (j : Fin ((K.unop i).len + 1)) {z : GraphInf F E d L.unop.len}
    (hz : z ∈ p.1.2 β) (h0 : z.1.1.1 0 = 0) (h1 : (p.1.1 i).a j z.1.1.2.2 ≤ z.1.1.2.1 i)
    (h2 : z.1.1.2.1 i ≤ (p.1.1 i).b j z.1.1.2.2) :
    ∃ z' ∈ p.1.2 β, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ ∀ i' : Fin d, i ≤ i' → z'.1.2.2 i' = 0 := by
  obtain ⟨q, -, htr, hG⟩ := p.2
  rw [hG β] at hz ⊢
  obtain ⟨z', hz', hpt, hne, hbox⟩ := (htr β).2 i j z hz.1 h0 h1 h2
  refine ⟨z', ⟨hz', ?_⟩, hpt, hne, hbox⟩
  show 0 ≤ z'.1.1.1 0
  rw [hpt]
  exact hz.2

/-- The manifolds under the entries of a tuple of bordisms with coloured boundary are pairwise
disjoint. -/
theorem disjoint_support (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L) {β β' : Fin m}
    (h : β ≠ β') :
    Disjoint (GraphInf.support F E (p.1.2 β)) (GraphInf.support F E (p.1.2 β')) := by
  obtain ⟨q, -, -, hG⟩ := p.2
  rw [hG β, hG β']
  exact (q.2.2 h).mono (Set.image_mono Set.inter_subset_left)
    (Set.image_mono Set.inter_subset_left)

/-- The value at `⟨0⟩` consists of the empty tuples: it has exactly one simplex for each choice
of intervals. -/
theorem existsUnique_zero (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃! p : (((PBordStrBdryGamma F E n d).obj (0 : ℕ)).obj K).obj L, p.1.1 = I :=
  ⟨⟨(I, fun β => β.elim0), ⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩,
    rfl, fun β => β.elim0, fun β => β.elim0⟩, rfl,
    fun _ hq => Subtype.ext (Prod.ext hq (funext fun β => β.elim0))⟩

/-! ### The `Γ`-object: maps -/

/-- The fold map takes the union of the two entries of a pair of bordisms with coloured
boundary and keeps the intervals: it is their disjoint union. -/
theorem map_fold (p : (((PBordStrBdryGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordStrBdryGamma F E n d).map StructuredSanity.fold).app K).app L p).1.1 = p.1.1 ∧
      ((((PBordStrBdryGamma F E n d).map StructuredSanity.fold).app K).app L p).1.2 0 =
        p.1.2 0 ∪ p.1.2 1 := by
  refine ⟨rfl, ?_⟩
  ext x
  change x ∈ ⋃ β : Fin 2, ⋃ (_ : StructuredSanity.fold.hom.toFun β.succ = (0 : Fin 1).succ),
    p.1.2 β ↔ _
  simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two, Set.mem_union]
  exact or_congr (and_iff_right rfl) (and_iff_right rfl)

/-- The Segal morphism `γ_β` picks the entry `β` of a tuple of bordisms with coloured boundary
and keeps the intervals. -/
theorem map_segalMorphism (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ((((PBordStrBdryGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.1 =
        p.1.1 ∧
      ((((PBordStrBdryGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.2 0 =
        p.1.2 β := by
  refine ⟨rfl, ?_⟩
  ext x
  change x ∈ ⋃ β' : Fin m, ⋃ (_ : (if β'.succ.val = β.succ.val then (1 : Fin 2) else 0) =
    (0 : Fin 1).succ), p.1.2 β' ↔ _
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β', h, hx⟩
    by_cases hβ : β'.succ.val = β.succ.val
    · exact Fin.succ_injective _ (Fin.ext hβ) ▸ hx
    · rw [if_neg hβ] at h
      exact absurd h (by decide)
  · intro hx
    exact ⟨β, by rw [if_pos rfl]; rfl, hx⟩

/-- A tuple of bordisms with coloured boundary with at least one entry is determined by its
images under the Segal morphisms: the Segal map to the power of the value at `⟨1⟩` is injective
on every level. -/
theorem segalMorphism_injective (hm : 0 < m)
    (p q : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L)
    (h : ∀ β : Fin m,
      (((PBordStrBdryGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p =
        (((PBordStrBdryGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L q) :
    p = q := by
  have hI : p.1.1 = q.1.1 := by
    rw [← (map_segalMorphism p ⟨0, hm⟩).1, ← (map_segalMorphism q ⟨0, hm⟩).1, h ⟨0, hm⟩]
  have hG : p.1.2 = q.1.2 := funext fun β => by
    rw [← (map_segalMorphism p β).2, ← (map_segalMorphism q β).2, h β]
  exact Subtype.ext (Prod.ext hI hG)

/-- The swap exchanges the two entries of a pair of bordisms with coloured boundary. -/
theorem map_swap (p : (((PBordStrBdryGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordStrBdryGamma F E n d).map StructuredSanity.swap).app K).app L p).1.2 0 = p.1.2 1 ∧
      ((((PBordStrBdryGamma F E n d).map StructuredSanity.swap).app K).app L p).1.2 1 =
        p.1.2 0 := by
  constructor
  · ext x
    change x ∈ ⋃ β : Fin 2, ⋃ (_ : StructuredSanity.swap.hom.toFun β.succ = (0 : Fin 2).succ),
      p.1.2 β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
    exact ⟨fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h.2,
      fun h => Or.inr ⟨rfl, h⟩⟩
  · ext x
    change x ∈ ⋃ β : Fin 2, ⋃ (_ : StructuredSanity.swap.hom.toFun β.succ = (1 : Fin 2).succ),
      p.1.2 β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
    exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (by decide),
      fun h => Or.inl ⟨rfl, h⟩⟩

/-- The source of a `1`-morphism of tuples of bordisms with coloured boundary in one box
direction, its face named by `δ 1`, keeps the first interval and, in every entry, the part of
the graph over the points before its right end: a bordism with coloured boundary again, whose
coloured boundary is the part of the coloured boundary there. -/
theorem entry_source (p : (((PBordStrBdryGamma F E n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L)
    (β : Fin m) :
    (∀ s, (((((PBordStrBdryGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).b 0 s =
        (p.1.1 0).b 0 s) ∧
      ((((PBordStrBdryGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 β =
        {z | z ∈ p.1.2 β ∧ z.1.1.2.1 0 < (p.1.1 0).b 0 z.1.1.2.2} := by
  refine ⟨fun _ => rfl, ?_⟩
  have hbox := StableBdryTuple.subset_box p β
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    exact ⟨hz, (hb 0).2⟩
  · rintro ⟨hz, hb⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨(hbox hz 0).1, hb⟩

/-! ### The inclusion of the structured bordisms -/

/-- The inclusion keeps the intervals of a tuple of structured bordisms and moves the graph of
every entry: the point `(v, t)` of `ℝ^∞ × ℝ^d` goes to `((1, v), t)`, a tangent vector `(u, w)`
to `((0, u), w)`, and the structure is kept. -/
theorem inclusion_app (q : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ((((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q).1.1 = q.1.1 ∧
      ((((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q).1.2 β =
        (fun z : GraphInf F E d L.unop.len =>
          (((shiftInf 1 z.1.1.1, z.1.1.2), (shiftInf 0 z.1.2.1, z.1.2.2)), z.2)) '' q.1.2 β :=
  ⟨rfl, rfl⟩

/-- The inclusion of the structured bordisms among the bordisms with coloured boundary is
injective on every level. -/
theorem inclusion_injective :
    Function.Injective fun q : (((PBordStrGamma F E n d).obj m).obj K).obj L =>
      (((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q := by
  intro q q' h
  have hI : q.1.1 = q'.1.1 := congrArg (fun y : StableBdryTuple F E n d m _ _ => y.1.1) h
  have hG : ∀ β, GraphInf.shift 1 '' q.1.2 β = GraphInf.shift 1 '' q'.1.2 β := fun β =>
    congrArg (fun y : StableBdryTuple F E n d m _ _ => y.1.2 β) h
  exact Subtype.ext (Prod.ext hI (funext fun β =>
    (Set.image_injective.2 (GraphInf.shift_injective 1)) (hG β)))

/-- The points of an included structured bordism have first coordinate `1` in `ℝ^∞`: it lies
in the open half-space, away from the hyperplane. -/
theorem eq_one_of_mem_inclusion (q : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf F E d L.unop.len}
    (hz : z ∈ ((((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q).1.2 β) :
    z.1.1.1 0 = 1 := by
  obtain ⟨w, -, rfl⟩ := hz
  rfl

/-- An included structured bordism has empty coloured boundary. -/
theorem colouredBoundary_inclusion (q : (((PBordStrGamma F E n d).obj m).obj K).obj L)
    (β : Fin m) :
    StableBdryTuple.colouredBoundary
      ((((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q) β = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h1 := eq_one_of_mem_inclusion q β hz.1
  have h0 : z.1.1.1 0 = 0 := hz.2
  rw [h0] at h1
  exact zero_ne_one h1

/-- A bordism with a point on the hyperplane is not in the image of the inclusion of the
structured bordisms. -/
theorem ne_inclusion_of_mem (p : (((PBordStrBdryGamma F E n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf F E d L.unop.len} (hz : z ∈ p.1.2 β) (h0 : z.1.1.1 0 = 0)
    (q : (((PBordStrGamma F E n d).obj m).obj K).obj L) :
    (((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q ≠ p := by
  rintro rfl
  have h1 := eq_one_of_mem_inclusion q β hz
  rw [h0] at h1
  exact zero_ne_one h1

/-- The manifold under an entry of an included tuple is the manifold under the entry of the
given tuple, moved by the shift of `ℝ^∞` that puts `1` in front. -/
theorem support_inclusion (q : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    GraphInf.support F E
        (((((PBordStrBdryGamma.inclusion F E n d).app m).app K).app L q).1.2 β) =
      (fun y : TotalInf d L.unop.len => (shiftInf 1 y.1, y.2)) ''
        GraphInf.support F E (q.1.2 β) := by
  change (fun z : GraphInf F E d L.unop.len => z.1.1) '' (GraphInf.shift 1 '' q.1.2 β) =
    (fun y : TotalInf d L.unop.len => (shiftInf 1 y.1, y.2)) ''
      ((fun z : GraphInf F E d L.unop.len => z.1.1) '' q.1.2 β)
  rw [Set.image_image, Set.image_image]
  rfl

/-- At `⟨0⟩` the inclusion is a bijection: the empty tuple has no coloured boundary. -/
theorem bijective_inclusion_zero :
    Function.Bijective fun q : (((PBordStrGamma F E n d).obj (0 : ℕ)).obj K).obj L =>
      (((PBordStrBdryGamma.inclusion F E n d).app (0 : ℕ)).app K).app L q := by
  refine ⟨inclusion_injective, fun p => ?_⟩
  exact ⟨⟨(p.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩,
    Subtype.ext (Prod.ext rfl (funext fun β => β.elim0))⟩

/-- The inclusion commutes with the fold map: the inclusion of the disjoint union of two
structured bordisms is the disjoint union of their inclusions. -/
theorem inclusion_map_fold (q : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    (((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)).app K).app L
        ((((PBordStrGamma F E n d).map StructuredSanity.fold).app K).app L q) =
      (((PBordStrBdryGamma F E n d).map StructuredSanity.fold).app K).app L
        ((((PBordStrBdryGamma.inclusion F E n d).app (2 : ℕ)).app K).app L q) :=
  StableStrTuple.toBdry_gamma StructuredSanity.fold.hom.toFun q

end General

/-! ### Ordinary manifolds with boundary -/

section Tautological

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]
variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The graph of a structured bordism crosses the hyperplane of `ℝ^∞` transversally if and only if
its manifold does, whatever the structure is: at each of its points on the hyperplane the manifold
has a vertical tangent vector that leaves the hyperplane, and over one of the intervals such a
vector along the cut there. -/
theorem isTransverse_graphInf_iff (I : ∀ i : Fin d, IntSimplex (k i) l)
    (σ : StrSimplex F E r n d k l) :
    GraphInf.IsTransverse I σ.graphInf ↔
      (∀ x ∈ σ.M, extendZero r x.1 0 = 0 →
        ∃ v ∈ verticalSpace σ.M x, extendZero r v.1 0 ≠ 0) ∧
      ∀ (i : Fin d) (j : Fin (k i + 1)), ∀ x ∈ σ.M, extendZero r x.1 0 = 0 →
        (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
          ∃ v ∈ verticalSpace σ.M x, extendZero r v.1 0 ≠ 0 ∧
            ∀ i' : Fin d, i ≤ i' → v.2 i' = 0 := by
  have hmem : ∀ {x : Total r d l} {v : (Fin r → ℝ) × (Fin d → ℝ)} (hx : x ∈ σ.M)
      (hv : v ∈ verticalSpace σ.M x), ((x.toInf, (extendZero r v.1, v.2)),
        σ.total ⟨(x, v), hx, hv⟩) ∈ σ.graphInf := fun hx hv => ⟨⟨(_, _), hx, hv⟩, rfl⟩
  constructor
  · refine fun h => ⟨fun x hx h0 => ?_, fun i j x hx h0 h1 h2 => ?_⟩
    · obtain ⟨_, ⟨⟨⟨x', v⟩, hx', hv⟩, rfl⟩, hpt, hne⟩ :=
        h.1 _ (hmem hx (Submodule.zero_mem _)) h0
      obtain rfl : x' = x := Total.toInf_injective hpt
      exact ⟨v, hv, hne⟩
    · obtain ⟨_, ⟨⟨⟨x', v⟩, hx', hv⟩, rfl⟩, hpt, hne, hbox⟩ :=
        h.2 i j _ (hmem hx (Submodule.zero_mem _)) h0 h1 h2
      obtain rfl : x' = x := Total.toInf_injective hpt
      exact ⟨v, hv, hne, hbox⟩
  · refine fun h => ⟨?_, ?_⟩
    · rintro _ ⟨⟨⟨x, w⟩, hx, hw⟩, rfl⟩ h0
      obtain ⟨v, hv, hne⟩ := h.1 x hx h0
      exact ⟨_, hmem hx hv, rfl, hne⟩
    · rintro i j _ ⟨⟨⟨x, w⟩, hx, hw⟩, rfl⟩ h0 h1 h2
      obtain ⟨v, hv, hne, hbox⟩ := h.2 i j x hx h0 h1 h2
      exact ⟨_, hmem hx hv, rfl, hne, hbox⟩

/-- The manifold under the part of the graph of a structured bordism over the closed half-space of
`ℝ^∞` is the part of its manifold there. -/
theorem support_graphInf_inter_halfSpace (σ : StrSimplex F E r n d k l) :
    GraphInf.support F E (σ.graphInf ∩ GraphInf.halfSpace F E d l) =
      Total.toInf '' {x | x ∈ σ.M ∧ 0 ≤ extendZero r x.1 0} := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩, h0⟩, rfl⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨_, ⟨⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, h0⟩, rfl⟩

/-- For the tautological bundles over the Grassmannians, the finite stages of the classifying space
of the orthogonal group, a structure asks nothing, and the bordisms with coloured boundary are the
bordisms of ordinary manifolds with boundary: a family `N` of subsets of `ℝ^∞ × ℝ^d` is the manifold
under one of them with the intervals `I` if and only if it is the part, over the closed half-space
of `ℝ^∞`, of an embedded bordism without structure that crosses the hyperplane transversally, also
inside the cuts. -/
theorem exists_tautological_iff (I : ∀ i : Fin d, IntSimplex (k i) l) (N : Set (TotalInf d l)) :
    (∃ (r : ℕ) (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) n d).obj (1 : ℕ)).obj
          (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)),
        p.1.1 = I ∧ GraphInf.support _ _ (p.1.2 0) = N) ↔
      ∃ (r : ℕ) (σ : PBordSimplex r n d k l), σ.I = I ∧
        ((∀ x ∈ σ.M, extendZero r x.1 0 = 0 →
          ∃ v ∈ verticalSpace σ.M x, extendZero r v.1 0 ≠ 0) ∧
        ∀ (i : Fin d) (j : Fin (k i + 1)), ∀ x ∈ σ.M, extendZero r x.1 0 = 0 →
          (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
            ∃ v ∈ verticalSpace σ.M x, extendZero r v.1 0 ≠ 0 ∧
              ∀ i' : Fin d, i ≤ i' → v.2 i' = 0) ∧
        N = Total.toInf '' {x | x ∈ σ.M ∧ 0 ≤ extendZero r x.1 0} := by
  constructor
  · rintro ⟨r, p, rfl, rfl⟩
    obtain ⟨q, hI, htr, hG⟩ := p.2
    obtain ⟨⟨r', h⟩, -⟩ := q.2
    obtain ⟨σ, hσI, hσG⟩ := h 0
    refine ⟨r', σ.toPBordSimplex, hσI.trans hI, ?_, ?_⟩
    · exact (isTransverse_graphInf_iff p.1.1 σ).1 (hσG ▸ htr 0)
    · rw [hG 0, ← support_graphInf_inter_halfSpace σ, hσG]
  · rintro ⟨r, σ, rfl, htr, rfl⟩
    exact ⟨r, ⟨(σ.I, fun _ => σ.gaussStr.graphInf ∩ GraphInf.halfSpace _ _ d l),
      ⟨(σ.I, fun _ => σ.gaussStr.graphInf), ⟨r, fun _ => ⟨σ.gaussStr, rfl, rfl⟩⟩,
        Subsingleton.pairwise⟩, rfl,
      fun _ => (isTransverse_graphInf_iff σ.I σ.gaussStr).2 htr, fun _ => rfl⟩, rfl,
      support_graphInf_inter_halfSpace σ.gaussStr⟩

/-- Transversality to the hyperplane only depends on the points and the tangent vectors under a
graph, and not on the structure. -/
theorem isTransverse_congr {X F X' F' : Type} {E : X → Type} {E' : X' → Type} {d l : ℕ}
    {k : Fin d → ℕ} {I : ∀ i : Fin d, IntSimplex (k i) l} {G : Set (GraphInf F E d l)}
    {G' : Set (GraphInf F' E' d l)} (h : Prod.fst '' G = Prod.fst '' G')
    (hG : GraphInf.IsTransverse I G) : GraphInf.IsTransverse I G' := by
  have h1 : ∀ z ∈ G', ∃ w ∈ G, w.1 = z.1 := fun z hz => by
    have hz' : z.1 ∈ Prod.fst '' G := h ▸ ⟨z, hz, rfl⟩
    exact hz'
  have h2 : ∀ w ∈ G, ∃ z ∈ G', z.1 = w.1 := fun w hw => by
    have hw' : w.1 ∈ Prod.fst '' G' := h ▸ ⟨w, hw, rfl⟩
    exact hw'
  constructor
  · intro z hz hz0
    obtain ⟨w, hw, hwz⟩ := h1 z hz
    obtain ⟨w', hw', hpt, hne⟩ := hG.1 w hw (hwz ▸ hz0)
    obtain ⟨z', hz', hzw⟩ := h2 w' hw'
    exact ⟨z', hz', by rw [hzw, hpt, hwz], by rwa [hzw]⟩
  · intro i j z hz hz0 ha hb
    obtain ⟨w, hw, hwz⟩ := h1 z hz
    obtain ⟨w', hw', hpt, hne, hbox⟩ := hG.2 i j w hw (hwz ▸ hz0) (hwz ▸ ha) (hwz ▸ hb)
    obtain ⟨z', hz', hzw⟩ := h2 w' hw'
    exact ⟨z', hz', by rw [hzw, hpt, hwz], by rwa [hzw], by rwa [hzw]⟩

/-- Over the Grassmannians the structure is no further datum: it is a contractible choice.  Let `b`
be a simplex of bordisms with coloured boundary, and let `u` be structures, for the tautological
bundle over the Grassmannian of `n`-planes of `V`, on the manifolds over the boundary of the
simplex.  Then the manifolds of the whole simplex have a structure that extends `u`, once `V` is
enlarged to `V ⊕ V₀`.  So in the limit over the Euclidean spaces, where the Grassmannian becomes the
classifying space of the orthogonal group, forgetting the structure is a trivial fibration onto the
ordinary manifolds with boundary of `exists_tautological_iff`. -/
theorem exists_extension_boundary {V V₀ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] {n d m l : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (b : (Δ[l] : SSet.{0}) ⟶ ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n V₀) n d).obj m).obj K)
    (u : (∂Δ[l] : SSet.{0}) ⟶ ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n V) n d).obj m).obj K)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (s : (∂Δ[l] : SSet.{0}).obj L),
      (u.app L s).1.1 = (b.app L s.1).1.1 ∧
        ∀ β, Prod.fst '' (u.app L s).1.2 β = Prod.fst '' (b.app L s.1).1.2 β) :
    ∃ q : (Δ[l] : SSet.{0}) ⟶ ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (WithLp 2 (V × V₀))) n d).obj m).obj K,
      (∀ (L : SimplexCategoryᵒᵖ) (s : (Δ[l] : SSet.{0}).obj L),
        (q.app L s).1.1 = (b.app L s).1.1 ∧
          ∀ β, Prod.fst '' (q.app L s).1.2 β = Prod.fst '' (b.app L s).1.2 β) ∧
      ∀ (L : SimplexCategoryᵒᵖ) (s : (∂Δ[l] : SSet.{0}).obj L), ∀ β, ∀ z ∈ (q.app L s.1).1.2 β,
        ∃ e, (z.1, e) ∈ (u.app L s).1.2 β ∧ z.2.snd.val = WithLp.toLp 2 (e.snd.val, 0) := by
  have hb : b = SSet.yonedaEquiv.symm (SSet.yonedaEquiv b) := (Equiv.symm_apply_apply _ _).symm
  obtain ⟨p, hI, htr, hG⟩ := (SSet.yonedaEquiv b).2
  obtain ⟨q, hqI, hq, hqu⟩ := StructureExtension.exists_extend_boundary p
    (fun a f hf => (u.app (op ⦋a⦌) ⟨SSet.stdSimplex.objMk f, hf⟩).1.2)
    (fun f hf => (u.app (op ⦋l⦌) ⟨SSet.stdSimplex.objMk f, hf⟩).2.imp fun q hq => hq.2.2)
    (fun a f g hf hfg β => (congrArg (fun φ => (φ ⟨SSet.stdSimplex.objMk f, hf⟩).1.2 β)
      (u.naturality (SimplexCategory.mkHom g).op)).symm)
    (fun f hf β => by
      refine ((h (op ⦋l⦌) ⟨SSet.stdSimplex.objMk f, hf⟩).2 β).trans ?_
      rw [hb]
      change Prod.fst '' (GraphInf.map f ⁻¹' (SSet.yonedaEquiv b).1.2 β) = _
      rw [hG β]
      rfl)
  have hfst : ∀ β, Prod.fst '' (q.1.2 β ∩ GraphInf.halfSpace _ _ d l) =
      Prod.fst '' (SSet.yonedaEquiv b).1.2 β := fun β => by
    rw [hG β]
    exact (StructureExtension.image_fst_inter_halfSpace _).trans
      ((congrArg (· ∩ _) (hq β)).trans (StructureExtension.image_fst_inter_halfSpace _).symm)
  let q' : StableBdryTuple (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n (WithLp 2 (V × V₀))) n d m (fun i => (K.unop i).len) l :=
    ⟨((SSet.yonedaEquiv b).1.1, fun β => q.1.2 β ∩ GraphInf.halfSpace _ _ d l), q, hqI.trans hI,
      fun β => isTransverse_congr (hq β).symm (htr β), fun β => rfl⟩
  refine ⟨SSet.yonedaEquiv.symm q', fun L s => ?_, fun L s β z hz =>
    hqu _ (SSet.stdSimplex.asOrderHom s.1) s.2 β z hz.1 hz.2⟩
  rw [hb]
  exact ⟨rfl, fun β => (StructureExtension.image_fst_preimage_map _ _).trans
    ((congrArg _ (hfst β)).trans (StructureExtension.image_fst_preimage_map _ _).symm)⟩

/-- For the tautological bundles the inclusion is that of the ordinary manifolds as the manifolds
with empty boundary: every tuple of bordisms embedded in `ℝ^∞ × ℝ^d`, without structure, underlies a
tuple of structured ones, and the inclusion moves its manifolds off the hyperplane. -/
theorem exists_inclusion_tautological {m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (N : (((PBordGamma n d).obj m).obj K).obj L) :
    ∃ (r : ℕ) (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) n d).obj m).obj K).obj
          L),
      (((PBordStrGamma.forget _ _ n d).app m).app K).app L q = N ∧
        ∀ β, GraphInf.support _ _
            (((((PBordStrBdryGamma.inclusion _ _ n d).app m).app K).app L q).1.2 β) =
          (fun y : TotalInf d L.unop.len => (shiftInf 1 y.1, y.2)) '' N.1.2 β := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := N.2
  choose σ hI hM using h
  have hG : ∀ β, GraphInf.support _ _ (σ β).gaussStr.graphInf = N.1.2 β := fun β =>
    (σ β).gaussStr.image_graphInf.trans (hM β)
  refine ⟨r, ⟨(N.1.1, fun β => (σ β).gaussStr.graphInf),
    ⟨r, fun β => ⟨(σ β).gaussStr, hI β, rfl⟩⟩, fun β β' hβ => ?_⟩, ?_, fun β => ?_⟩
  · have h := hdisj hβ
    simp only [Function.onFun, hG] at h ⊢
    exact h
  · exact Subtype.ext (Prod.ext rfl (funext hG))
  · exact (support_inclusion _ β).trans
      (congrArg (fun M => (fun y : TotalInf d L.unop.len => (shiftInf 1 y.1, y.2)) '' M) (hG β))

end Tautological

/-! ### Products with an interval -/

/-- The product of a framed bordism with coloured boundary with an open interval, in a new last
box direction, is a framed bordism with coloured boundary of one dimension more.  Every cut in
the new direction is a copy of the given bordism: it may meet the coloured boundary, as it is only
asked to cross the hyperplane transversally inside the cut. -/
theorem exists_timesInterval {n d m : ℕ} {K : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d).obj m).obj
        (op fun i => K.unop i.castSucc)).obj L) :
    ∃ p' : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (d + 1)).obj m).obj
          K).obj L,
      p'.1.1 = IntSimplex.snocFamily (K := fun i => (K.unop i).len) p.1.1
          (IntSimplex.constFamily _ _ a b hab) ∧
        ∀ β, p'.1.2 β = GraphInf.timesInterval g a b (p.1.2 β) := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  refine ⟨⟨(_, fun β => GraphInf.timesInterval g a b (p.1.2 β)),
    StableStrTuple.timesInterval (K := fun i => (K.unop i).len) a b hab g q, ?_, fun β => ?_,
      fun β => ?_⟩, rfl, fun _ => rfl⟩
  · rw [← hI]
    rfl
  · have hpt : ∀ {z z' : GraphInf (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d L.unop.len} (t τ : ℝ),
        z'.1.1 = z.1.1 → (GraphInf.timesPoint g z' t 0).1.1 = (GraphInf.timesPoint g z t τ).1.1 :=
      fun t τ h => by simp only [GraphInf.timesPoint, h]
    refine ⟨?_, fun i => ?_⟩
    · rintro _ ⟨z, hz, t, ht, τ, rfl⟩ h0
      obtain ⟨z', hz', h, hne⟩ := (htr β).1 z hz h0
      exact ⟨GraphInf.timesPoint g z' t 0, ⟨z', hz', t, ht, 0, rfl⟩, hpt t τ h, hne⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rintro j _ ⟨z, hz, t, ht, τ, rfl⟩ h0 - -
        obtain ⟨z', hz', h, hne⟩ := (htr β).1 z hz h0
        refine ⟨GraphInf.timesPoint g z' t 0, ⟨z', hz', t, ht, 0, rfl⟩, hpt t τ h, hne, ?_⟩
        intro i' hi'
        rw [Fin.last_le_iff.1 hi']
        simp [GraphInf.timesPoint]
      · rintro j _ ⟨z, hz, t, ht, τ, rfl⟩ h0 h1 h2
        have hint := IntSimplex.snocFamily_castSucc (K := fun i => (K.unop i).len) p.1.1
          (IntSimplex.constFamily _ _ a b hab) i
        change (IntSimplex.snocFamily (K := fun i => (K.unop i).len) p.1.1 _ i.castSucc).a j _ ≤
          Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t i.castSucc at h1
        change Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t i.castSucc ≤
          (IntSimplex.snocFamily (K := fun i => (K.unop i).len) p.1.1 _ i.castSucc).b j _ at h2
        rw [hint, Fin.snoc_castSucc] at h1 h2
        obtain ⟨z', hz', h, hne, hbox⟩ := (htr β).2 i j z hz h0 h1 h2
        refine ⟨GraphInf.timesPoint g z' t 0, ⟨z', hz', t, ht, 0, rfl⟩, hpt t τ h, hne, ?_⟩
        intro i'
        refine Fin.lastCases (fun _ => by simp [GraphInf.timesPoint]) (fun i' hi' => ?_) i'
        simpa [GraphInf.timesPoint] using hbox i' (Fin.castSucc_le_castSucc_iff.1 hi')
  · ext z
    constructor
    · rintro ⟨z₀, hz₀, t, ht, τ, rfl⟩
      rw [hG β] at hz₀
      exact ⟨⟨z₀, hz₀.1, t, ht, τ, rfl⟩, hz₀.2⟩
    · rintro ⟨⟨z₀, hz₀, t, ht, τ, rfl⟩, h0⟩
      exact ⟨z₀, by rw [hG β]; exact ⟨hz₀, h0⟩, t, ht, τ, rfl⟩

/-! ### Example: the half of the oriented circle -/

/-- The circle with its structure over a point with the line `ℝ`, an orientation, crosses the
hyperplane of `ℝ^∞` transversally: at its two points on the hyperplane its tangent line is the
line of the first coordinate, and it does not meet its intervals. -/
theorem isTransverse_circle :
    GraphInf.IsTransverse (fun _ : Fin 1 => cupIntervals) StrSimplex.circle.graphInf := by
  refine ⟨fun z hz h0 => ?_, fun i j z hz h0 h1 h2 => ?_⟩
  · obtain ⟨z', hz', hpt, h1, -⟩ := StrSimplex.exists_mem_graphInf_circle_ne hz h0
    exact ⟨z', hz', hpt, by rw [h1]; exact one_ne_zero⟩
  · rw [Fin.fin_one_eq_zero i] at h1 h2
    exact (StrSimplex.not_mem_interval_circle hz j h1 h2).elim

/-- The right half of the oriented circle is an oriented `1`-manifold with boundary, a bordism
with coloured boundary for the classifying space of `SO(1)`, a point, with its tautological
bundle, the line `ℝ`: there is a `1`-morphism of the bordisms with coloured boundary, with the
intervals of the circle, whose structure is that of the circle, whose manifold is the part of
the circle of radius `1/8` about `(0, 1/2)` with `v ≥ 0`, an arc, and whose coloured boundary
consists of the two end points of the arc, at the heights `3/8` and `5/8`.  Both end points
are coloured, the structure of the arc pointing into it at one of them and out of it at the
other: the coloured boundary has the structure induced from the bulk, the normal direction
being free. -/
theorem exists_half_circle :
    ∃ p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      p.1.1 = (fun _ => cupIntervals) ∧ p.1.2 0 ⊆ PBordStrGamma.circle.1.2 0 ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (p.1.2 0) =
          Total.toInf '' {x | x ∈ circleSet ∧ 0 ≤ x.1 0} ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
            (StableBdryTuple.colouredBoundary p 0) =
          {(planePoint 0 (3 / 8)).toInf, (planePoint 0 (5 / 8)).toInf} := by
  refine ⟨⟨(fun _ => cupIntervals, fun _ => StrSimplex.circle.graphInf ∩
    GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0),
    PBordStrGamma.circle, rfl, fun _ => isTransverse_circle, fun _ => rfl⟩, rfl,
    Set.inter_subset_left, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_circle z).1 hz
      exact ⟨x, ⟨hx, (extendZero_one_zero x.1).symm.le.trans' hz0⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      rw [eq_planePoint x] at hx ⊢
      exact ⟨_, ⟨StrSimplex.zero_mem_graphInf_circle hx,
        hx0.trans (extendZero_one_zero _).symm.le⟩, rfl⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨⟨hz, -⟩, hz0⟩, rfl⟩
      have hheight := StrSimplex.height_of_mem_graphInf_circle_wall hz hz0
      obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_circle z).1 hz
      have hx0 : x.1 0 = 0 := (extendZero_one_zero x.1).symm.trans hz0
      show x.toInf ∈ _
      rw [eq_planePoint x, hx0]
      rcases hheight with h | h
      · exact Or.inl (by rw [show x.2.1 0 = 3 / 8 from h])
      · exact Or.inr (by rw [show x.2.1 0 = 5 / 8 from h]; rfl)
    · have h0 : ∀ t : ℝ, ((planePoint 0 t).toInf).1 0 = 0 := fun t =>
        extendZero_one_zero (planePoint 0 t).1
      have key : ∀ t : ℝ, (0 : ℝ) ^ 2 + (t - 1 / 2) ^ 2 = 1 / 64 →
          (planePoint 0 t).toInf ∈ GraphInf.support (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
            ((StrSimplex.circle.graphInf ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) ∩
                GraphInf.wall (EuclideanSpace ℝ (Fin 1))
                  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) := fun t ht =>
        ⟨_, ⟨⟨StrSimplex.zero_mem_graphInf_circle ht,
          show (0 : ℝ) ≤ ((planePoint 0 t).toInf).1 0 from (h0 t).ge⟩, h0 t⟩, rfl⟩
      rintro (rfl | rfl)
      · exact key _ (by norm_num)
      · exact key _ (by norm_num)

/-! ### Non-example: a line that crosses the hyperplane over an interval -/

/-- The oriented line `v = t - 7/8` crosses the hyperplane transversally, at the height `7/8`
over its second interval, but its cut there is a point on the hyperplane: no bordism with
coloured boundary, with the intervals of the line, has for its graph the part of the graph of
the line over the half-space.  An object of the bordisms with coloured boundary in as many box
directions as dimensions has no coloured boundary. -/
theorem not_exists_half_tilted :
    ¬ ∃ p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      p.1.1 = (fun _ => cupIntervals) ∧
        p.1.2 0 = (PBordStrGamma.tilted (7 / 8)).1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} := by
  rintro ⟨p, hI, hG⟩
  have h0 : ((planePoint 0 (7 / 8)).toInf).1 0 = 0 := extendZero_one_zero (planePoint 0 (7 / 8)).1
  have hmem : (((planePoint 0 (7 / 8)).toInf, (extendZero 1 (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ))),
      (⟨PUnit.unit, tiltedFraming (0, 0)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ p.1.2 0 := by
    rw [hG]
    exact ⟨StrSimplex.zero_mem_graphInf_tilted (by norm_num) (by norm_num), h0.ge⟩
  obtain ⟨z', hz', -, hne, hbox⟩ := exists_cut_ne_of_mem p 0 0 1 hmem h0
    (by rw [hI]; show (3 / 4 : ℝ) ≤ 7 / 8; norm_num)
    (by rw [hI]; show (7 / 8 : ℝ) ≤ 1; norm_num)
  rw [hG] at hz'
  exact hne ((StrSimplex.vector_of_mem_graphInf_tilted hz'.1).trans (hbox 0 le_rfl))

/-! ### Non-example: the point in the hyperplane -/

/-- The point of the framed bordisms, the open unit cube at the origin of `ℝ^∞`, lies in the
hyperplane and has no tangent vector that leaves it: no bordism with coloured boundary has its
intervals and its graph.  A closed bordism becomes a bordism with coloured boundary only after
it is moved off the hyperplane. -/
theorem not_exists_eq_point (n : ℕ) :
    ¬ ∃ p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n).obj (1 : ℕ)).obj
        (op (zeroIndex n))) _⦋0⦌, p.1 = (PBordFrGamma.point n).1 := by
  rintro ⟨p, hp⟩
  have hmem : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        n 0) ∈ p.1.2 0 := by
    rw [hp]
    exact (PBordFrGamma.mem_point_graph n _).2 ⟨rfl, fun _ => by norm_num, rfl, by simp⟩
  obtain ⟨z', hz', -, hne⟩ := exists_ne_of_mem p 0 hmem rfl
  rw [hp] at hz'
  have h0 := ((PBordFrGamma.mem_point_graph n z').1 hz').2.2.1
  exact hne (by rw [h0]; rfl)

/-- The point of the framed bordisms moved off the hyperplane by the inclusion is a bordism
with empty coloured boundary that is not empty. -/
theorem inclusion_point (n : ℕ) :
    StableBdryTuple.colouredBoundary
        ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n).app (1 : ℕ)).app
            (op (zeroIndex n))).app (op ⦋0⦌) (PBordFrGamma.point n)) 0 = ∅ ∧
      (((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n).app (1 : ℕ)).app
            (op (zeroIndex n))).app (op ⦋0⦌) (PBordFrGamma.point n)).1.2 0).Nonempty :=
  ⟨colouredBoundary_inclusion _ 0,
    (FramedPointSanity.point_nonempty n).image _⟩

end HigherBord.ColouredBoundarySanity
