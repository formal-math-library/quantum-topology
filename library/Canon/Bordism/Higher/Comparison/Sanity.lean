import Canon.Bordism.Circle
import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Witnesses.Elbow
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.FurtherTheory.HomotopyFunctor.Sanity
import Canon.FurtherTheory.LoopingMorphism.Sanity
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.Bordism.Higher.ClosedManifoldLoop
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.DegenerateArrow
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.EmbeddedRealisation
import Canon.Lemmas.Bordism.Higher.EmptyArrow
import Canon.Lemmas.Bordism.Higher.Looped.Height
import Canon.Lemmas.Bordism.Higher.Looped.MidpointFibre
import Canon.Lemmas.Bordism.Higher.LoopedEmptyBoundary
import Canon.Lemmas.Bordism.Higher.MidpointUnique
import Canon.Lemmas.Bordism.Higher.SlabCuts
import Canon.Lemmas.FurtherTheory.EmbeddedBordismBox
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.FurtherNotions.BordismComparison.Ends
import Canon.Lemmas.FurtherNotions.BordismComparison.ForgottenCopies
import Canon.Lemmas.FurtherNotions.BordismComparison.SourceFibre
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Tests for embedded closed manifolds, embedded bordisms and the comparison functor

The point is embedded as the fibre of an open segment over the midpoint of its interval, and the
interval as the part of every segment between any two cutting points, at midpoints, at thirds or, in
the identity cell of a segment, anywhere; heights between the intervals cut nothing out. The empty
vertex embeds nothing but the empty manifold; the embedded manifold is determined up to a
diffeomorphism that commutes with the embeddings, being embedded is invariant under diffeomorphisms,
and the class of an embedded bordism is determined by the vertex, the cuts and the embeddings of its
ends; other cuts inside the same intervals give a diffeomorphic bordism, and a box of cuts in every
direction gives the same one. In dimension two, cut along one direction, the circle is embedded as
the fibre of a tube over the unit circle, and the cylinder over the circle as the part of a longer
tube between the midpoints of its two intervals; a vertex in which a bordism is embedded along the
last direction has no ends in the others, and an open square, which has ends in both directions,
embeds none; the circle re-parametrised by a smooth bijection with a critical point is not embedded,
though it is smooth, injective and has the same image. A functor that reads off fibres and slabs
sends the open segment to a point, the empty bordism to the empty manifold, the tube to a circle,
the cup to the coevaluation and the long segment and the long tube to isomorphisms, and no constant
functor is one; every arrow runs between two objects, so every arrow is constrained. Such a functor
exists in every dimension, and up to isomorphism there is only one. By Whitney's
theorem every closed manifold is embedded as an object of the bordisms cut along one direction, and
every bordism is an arrow between straight copies of its ends: so every morphism of the bordism
category is a value of such a functor up to isomorphisms, at most one functor out of the bordism
category sends manifolds and bordisms to their embedded copies, and the equivalence with the
homotopy category of a bordism `(∞, 1)`-category is unique up to isomorphism and sends manifolds to
their embedded copies; held at height zero they are looped bordisms, so both factors of the
comparison map are unique too, and it reaches every looped bordism; for `n = 1`, where nothing is
looped, its second factor is the identity. Neither it nor the equivalence depends on the symmetric
monoidal structures chosen on the homotopy categories.

The tests are stated with the abbreviations `Cell`, `face`, `Diffeo`, `bordismClass`, `IsMidSlab`,
`IsImmersedOnto`, `Loop`, `LoopArrow`, `Triangle`, `objCell`, `arrowCell`, `triangleEdge`,
`IsSource`, `IsTarget`, `IsVertex`, `HasHeight`, `emptyImage`, `loopedFunctor`, `HoLoop`,
`LevelOne`, `sourceVertex` and `targetVertex` declared in this file.
-/

namespace HigherBord

namespace ComparisonSanity

open CategoryTheory Opposite Simplicial HigherCat
open FurtherNotions.BordismComparison
open scoped Manifold ContDiff

/-- The vertices of a level of the space of bordisms of dimension `1 + k` cut along `1 + l`
directions. -/
abbrev Cell (k l : ℕ) (K : (Fin (1 + l) → SimplexCategory)ᵒᵖ) : Type :=
  (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌

/-- The image of a vertex of a level of the space of bordisms under a simplicial structure map. -/
abbrev face {k l : ℕ} {K K' : (Fin (1 + l) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') (q : Cell k l K) :
    Cell k l K' :=
  (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map g).app (op ⦋0⦌) q

/-- The diffeomorphisms between two closed manifolds. -/
abbrev Diffeo {k : ℕ} (M N : Unoriented.BordismB.ClosedManifold k) : Type :=
  M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier

/-- The class of a bordism, as a morphism. -/
abbrev bordismClass {k : ℕ} {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Unoriented.BordismB M N) : M ⟶ N :=
  Unoriented.BordismB.Hom.mk W

/-- The bordism `W` is embedded by `J` as the part of the vertex `q` between the midpoints of its
first and of its last intervals. -/
abbrev IsMidSlab {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} (q : Cell k l K)
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N)
    (J : W.carrier → TotalInf (1 + l) 0) : Prop :=
  PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) (PBordGamma.midpoint q (Fin.addNat 0 l) 0)
    (PBordGamma.midpoint q (Fin.addNat 0 l) (Fin.last _)) W J

/-- The map `J` is an injective immersion of the bordism `W` into some `ℝ^r × ℝ^(1+l)`, followed by
the inclusion into `ℝ^∞ × ℝ^(1+l)`, with image `S`, and it carries the two ends onto `A` and `B`. -/
abbrev IsImmersedOnto {k l : ℕ} {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf (1 + l) 0)
    (S A B : Set (TotalInf (1 + l) 0)) : Prop :=
  ∃ (r : ℕ) (J' : W.carrier → (Fin r → ℝ) × (Fin (1 + l) → ℝ)),
    ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∞ J' ∧ Function.Injective J' ∧
    (∀ x, Function.Injective
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) J' x)) ∧
    (∀ x, J x = Total.toInf ((J' x).1, (J' x).2, ExtSimplex.vertex 0)) ∧
    Set.range J = S ∧ Set.range (J ∘ W.inEnd) = A ∧ Set.range (J ∘ W.outEnd) = B

/-! ### Closed manifolds embedded as fibres -/

section ClosedManifold

variable {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} {p : Cell k l K}
  {M M' : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + l) 0}
  {j' : M'.carrier → TotalInf (1 + l) 0}

/-- Extension by zero is continuous. -/
theorem continuous_extendZero (r : ℕ) : Continuous (extendZero r) := by
  refine continuous_pi fun i => ?_
  unfold extendZero
  by_cases h : i < r
  · simp only [dif_pos h]
    exact continuous_apply _
  · simp only [dif_neg h]
    exact continuous_const

/-- The embeddings are those of Mathlib: a closed manifold is embedded by a smooth embedding in some
`ℝ^r × ℝ^(1+l)` whose image is the fibre. -/
theorem isEmbeddedClosedManifold_iff_isSmoothEmbedding :
    PBordGamma.IsEmbeddedClosedManifold p M j ↔
      ∃ (r : ℕ) (j₀ : M.carrier → (Fin r → ℝ) × (Fin (1 + l) → ℝ)),
        Manifold.IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∞ j₀ ∧
        (∀ x, j x = Total.toInf ((j₀ x).1, (j₀ x).2, ExtSimplex.vertex 0)) ∧
        Set.range j = PBordGamma.total p 0 ∩
          {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint p (Fin.addNat 0 l) 0} := by
  refine exists_congr fun r => exists_congr fun j₀ => ?_
  rw [Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp), and_assoc, and_assoc]

/-- An embedding of a closed manifold as a fibre is injective. -/
theorem injective (h : PBordGamma.IsEmbeddedClosedManifold p M j) : Function.Injective j := by
  obtain ⟨r, j₀, -, hinj, -, hj, -⟩ := h
  intro x y hxy
  rw [hj x, hj y] at hxy
  have h2 := Total.toInf_injective hxy
  exact hinj (Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun t => t.2.1) h2 :))

/-- An embedding of a closed manifold as a fibre is continuous. -/
theorem continuous (h : PBordGamma.IsEmbeddedClosedManifold p M j) : Continuous j := by
  obtain ⟨r, j₀, hsm, -, -, hj, -⟩ := h
  have hc : Continuous j₀ := hsm.continuous
  have : j = fun x => Total.toInf ((j₀ x).1, (j₀ x).2, ExtSimplex.vertex 0) := funext hj
  rw [this]
  exact (((continuous_extendZero r).comp (continuous_fst.comp hc)).prodMk
    ((continuous_snd.comp hc).prodMk continuous_const))

/-- The embedded manifold lies over the midpoint of the first interval in the last direction. -/
theorem apply_last (h : PBordGamma.IsEmbeddedClosedManifold p M j) (x : M.carrier) :
    (j x).2.1 (Fin.addNat 0 l) = PBordGamma.midpoint p (Fin.addNat 0 l) 0 := by
  obtain ⟨r, j₀, -, -, -, -, hr⟩ := h
  have hx : j x ∈ Set.range j := ⟨x, rfl⟩
  rw [hr] at hx
  exact hx.2

/-- The embedded manifold lies in the manifold of the vertex. -/
theorem mem_total (h : PBordGamma.IsEmbeddedClosedManifold p M j) (x : M.carrier) :
    j x ∈ PBordGamma.total p 0 := by
  obtain ⟨r, j₀, -, -, -, -, hr⟩ := h
  have hx : j x ∈ Set.range j := ⟨x, rfl⟩
  rw [hr] at hx
  exact hx.1

/-- Every point of the manifold of the vertex over the midpoint is a point of the embedded
manifold. -/
theorem exists_eq (h : PBordGamma.IsEmbeddedClosedManifold p M j) {y : TotalInf (1 + l) 0}
    (hy : y ∈ PBordGamma.total p 0)
    (hy' : y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint p (Fin.addNat 0 l) 0) :
    ∃ x, j x = y := by
  obtain ⟨r, j₀, -, -, -, -, hr⟩ := h
  have : y ∈ Set.range j := hr ▸ ⟨hy, hy'⟩
  exact this

/-- A vertex whose manifold is empty embeds only the empty manifold. -/
theorem isEmpty_of_total_eq_empty (h : PBordGamma.IsEmbeddedClosedManifold p M j)
    (h0 : PBordGamma.total p 0 = ∅) : IsEmpty M.carrier :=
  ⟨fun x => by
    have := mem_total h x
    rw [h0] at this
    exact this⟩

/-- The closed manifold embedded as the fibre of a vertex is determined up to homeomorphism:
two closed manifolds embedded at the same vertex are homeomorphic. -/
theorem nonempty_homeomorph (h : PBordGamma.IsEmbeddedClosedManifold p M j)
    (h' : PBordGamma.IsEmbeddedClosedManifold p M' j') : Nonempty (M.carrier ≃ₜ M'.carrier) := by
  have e := ((continuous h).isClosedEmbedding (injective h)).isEmbedding.toHomeomorph
  have e' := ((continuous h').isClosedEmbedding (injective h')).isEmbedding.toHomeomorph
  have hr : Set.range j = Set.range j' := by
    obtain ⟨r, j₀, -, -, -, -, hr⟩ := h
    obtain ⟨r', j₀', -, -, -, -, hr'⟩ := h'
    rw [hr, hr']
  exact ⟨e.trans ((Homeomorph.setCongr hr).trans e'.symm)⟩

/-- The closed manifold embedded as the fibre of a vertex is determined up to diffeomorphism:
two closed manifolds embedded at the same vertex are diffeomorphic, by a diffeomorphism that
commutes with the embeddings. -/
theorem exists_diffeomorph (h : PBordGamma.IsEmbeddedClosedManifold p M j)
    (h' : PBordGamma.IsEmbeddedClosedManifold p M' j') :
    ∃ e : Diffeo M M', ∀ x, j' (e x) = j x :=
  h.exists_diffeomorph h'

/-- Being embedded is invariant under diffeomorphisms of the closed manifold. -/
theorem comp_diffeomorph (h : PBordGamma.IsEmbeddedClosedManifold p M j) (φ : Diffeo M' M) :
    PBordGamma.IsEmbeddedClosedManifold p M' (j ∘ φ) := by
  obtain ⟨r, j₀, hsm, hinj, himm, hj, hr⟩ := h
  refine ⟨r, j₀ ∘ φ, hsm.comp φ.contMDiff, hinj.comp φ.injective, fun x => ?_,
    fun x => hj (φ x), ?_⟩
  · have hd : mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) (j₀ ∘ φ) x =
        (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) j₀ (φ x)).comp
          (mfderiv (𝓡 k) (𝓡 k) φ x) :=
      mfderiv_comp x ((hsm.mdifferentiable (by simp)) (φ x))
        ((φ.contMDiff.mdifferentiable (by simp)) x)
    rw [hd]
    have hφ : Function.Injective (mfderiv (𝓡 k) (𝓡 k) φ x) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe φ (by simp)]
      exact ContinuousLinearEquiv.injective _
    exact (himm (φ x)).comp hφ
  · have hφ : Set.range (φ : M'.carrier → M.carrier) = Set.univ :=
      Set.range_eq_univ.2 φ.surjective
    rw [Set.range_comp, hφ, Set.image_univ]
    exact hr

end ClosedManifold

/-! ### The faces of a vertex -/

section Ends

variable {k l : ℕ} {K K' : (Fin (1 + l) → SimplexCategory)ᵒᵖ}

/-- The intervals of the image of a vertex under a simplicial structure map are the intervals
selected by the map. -/
theorem intervals_map (g : K ⟶ K') (q : Cell k l K) (i : Fin (1 + l)) :
    PBordGamma.intervals (face g q) i = (PBordGamma.intervals q i).reindex (g.unop i).toOrderHom :=
  rfl

/-- The midpoints of the image of a vertex under a simplicial structure map are the midpoints
of the selected intervals. -/
theorem midpoint_map (g : K ⟶ K') (q : Cell k l K)
    (i : Fin (1 + l)) (j : Fin ((K'.unop i).len + 1)) :
    PBordGamma.midpoint (face g q) i j = PBordGamma.midpoint q i ((g.unop i).toOrderHom j) :=
  rfl

/-- The manifold of the image of a vertex under a simplicial structure map is the part of the
manifold of the vertex over the box spanned by the selected intervals. -/
theorem mem_total_map (g : K ⟶ K') (q : Cell k l K) (y : TotalInf (1 + l) 0) :
    y ∈ PBordGamma.total (face g q) 0 ↔
      y ∈ PBordGamma.total q 0 ∧
        y.2 ∈ boxFamily fun i => (PBordGamma.intervals q i).reindex (g.unop i).toOrderHom :=
  Iff.rfl

end Ends

/-! ### Segments, and the point in them -/

/-- A point of `ℝ^∞ × ℝ^1` is the point at height `t` over the origin exactly when its first
component vanishes and its height is `t`. -/
theorem toInf_eq_iff (t : ℝ) (y : TotalInf (1 + 0) 0) :
    Total.toInf (r := 0) (0, fun _ => t, ExtSimplex.vertex 0) = y ↔
      y.1 = 0 ∧ y.2.1 (Fin.addNat 0 0) = t := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => by simp [Total.toInf, extendZero], rfl⟩
  · rintro ⟨h0, ht⟩
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    · rw [h0]
      funext i
      simp [Total.toInf, extendZero]
    · rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
      exact ht.symm

/-- The open segment spanned by the intervals `I`, as a vertex of a level of the space of
`1`-dimensional bordisms. -/
def segmentOf {m : ℕ} (I : IntSimplex m 0) : Cell 0 0 (op fun _ => ⦋m⦌) :=
  PBordGamma.boxVertex fun _ => I

/-- The points of a segment lie over the origin, at the heights between its two ends. -/
theorem mem_total_segmentOf {m : ℕ} (I : IntSimplex m 0) (y : TotalInf (1 + 0) 0) :
    y ∈ PBordGamma.total (segmentOf I) 0 ↔
      y.1 = 0 ∧ I.a 0 (ExtSimplex.vertex 0) < y.2.1 (Fin.addNat 0 0) ∧
        y.2.1 (Fin.addNat 0 0) < I.b (Fin.last m) (ExtSimplex.vertex 0) := by
  rw [segmentOf, PBordGamma.mem_total_boxVertex, ← ExtSimplex.eq_vertex_zero y.2.2]
  exact and_congr Iff.rfl (mem_boxFamily_one I y.2)

/-- The faces of a segment are the segments spanned by the selected intervals. -/
theorem face_segmentOf {m m' : ℕ} (I : IntSimplex m 0) (g : ⦋m'⦌ ⟶ ⦋m⦌) :
    face (op fun _ => g : op (fun _ : Fin (1 + 0) => ⦋m⦌) ⟶ op fun _ => ⦋m'⦌) (segmentOf I) =
      segmentOf (I.reindex g.toOrderHom) := by
  refine PBordGamma.ext rfl (funext fun β => ?_)
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  ext y
  rw [mem_total_map, mem_total_segmentOf, mem_total_segmentOf, ← ExtSimplex.eq_vertex_zero y.2.2]
  refine ⟨fun h => ⟨h.1.1, h.2 (Fin.addNat 0 0)⟩, fun h => ⟨⟨h.1, ?_, ?_⟩, fun i => ?_⟩⟩
  · exact (I.a_mono _ _ (Fin.zero_le _) _).trans_lt h.2.1
  · exact h.2.2.trans_le (I.b_mono _ _ (Fin.le_last _) _)
  · rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
    exact h.2

/-- A closed manifold of dimension zero with exactly one point is embedded as the fibre of every
segment over the midpoint `c` of its first interval. -/
theorem isEmbeddedClosedManifold_of_unique {m : ℕ} (I : IntSimplex m 0) {c : ℝ}
    (hc : PBordGamma.midpoint (segmentOf I) (Fin.addNat 0 0) 0 = c)
    (M : Unoriented.BordismB.ClosedManifold 0) [Unique M.carrier] :
    PBordGamma.IsEmbeddedClosedManifold (k := 0) (segmentOf I) M
      (fun _ => Total.toInf (r := 0) (0, fun _ => c, ExtSimplex.vertex 0)) := by
  refine ⟨0, fun _ => (0, fun _ => c), contMDiff_const, Function.injective_of_subsingleton _,
    fun x => ?_, fun x => rfl, ?_⟩
  · intro v w _
    exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w
  · rw [Set.range_const]
    ext y
    rw [Set.mem_inter_iff, mem_total_segmentOf, Set.mem_ofPred_eq, hc, Set.mem_singleton_iff,
      eq_comm, toInf_eq_iff]
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have h0 := I.lt 0 (ExtSimplex.vertex 0)
    have h1 := I.b_mono 0 (Fin.last m) (Fin.zero_le _) (ExtSimplex.vertex 0)
    have h2 : (I.a 0 (ExtSimplex.vertex 0) + I.b 0 (ExtSimplex.vertex 0)) / 2 = c := hc
    constructor <;> linarith [h.2]

/-- The open unit segment, as an object of the space of `1`-dimensional bordisms. -/
def segment : Cell 0 0 (op fun _ => ⦋0⦌) :=
  segmentOf (IntSimplex.unitFamily 0 0)

/-- The midpoint of the interval of the open unit segment. -/
theorem midpoint_segment : PBordGamma.midpoint segment (Fin.addNat 0 0) 0 = 1 / 2 := by
  change ((0 : ℝ) + 1) / 2 = 1 / 2
  norm_num

/-- The point is embedded as the fibre of the open unit segment over the midpoint `1 / 2`. -/
theorem isEmbeddedClosedManifold_point :
    PBordGamma.IsEmbeddedClosedManifold (k := 0) segment Unoriented.BordismB.point
      (fun _ => Total.toInf (r := 0) (0, fun _ => 1 / 2, ExtSimplex.vertex 0)) :=
  isEmbeddedClosedManifold_of_unique _ midpoint_segment Unoriented.BordismB.point

/-! ### What is not embedded -/

/-- The empty bordism embeds only the empty manifold. -/
theorem isEmpty_of_isEmbeddedClosedManifold_empty {k l : ℕ}
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + l) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold (PBordGamma.empty (1 + k) (1 + l) 1) M j) :
    IsEmpty M.carrier :=
  isEmpty_of_total_eq_empty h rfl

/-- The empty manifold is embedded as the fibre of the empty bordism, in every dimension and
for every number of directions. -/
theorem isEmbeddedClosedManifold_empty (k l : ℕ) :
    PBordGamma.IsEmbeddedClosedManifold (PBordGamma.empty (1 + k) (1 + l) 1)
      (Unoriented.BordismB.ClosedManifold.empty k) (fun x => isEmptyElim x) :=
  ⟨0, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, by
      rw [Set.range_eq_empty]
      exact (Set.empty_inter _).symm⟩

/-- The fibre of the open unit segment over its midpoint is a single point. -/
theorem eq_of_mem_total_segment {y : TotalInf (1 + 0) 0} (hy : y ∈ PBordGamma.total segment 0)
    (hy' : y.2.1 (Fin.addNat 0 0) = PBordGamma.midpoint segment (Fin.addNat 0 0) 0) :
    y = Total.toInf (r := 0) (0, fun _ => 1 / 2, ExtSimplex.vertex 0) :=
  ((toInf_eq_iff (1 / 2) y).2
    ⟨((mem_total_segmentOf _ y).1 hy).1, hy'.trans midpoint_segment⟩).symm

/-- Two points are not embedded as the fibre of the open unit segment, whatever the map. -/
theorem not_isEmbeddedClosedManifold_two_points
    (j : (Unoriented.BordismB.point.sum Unoriented.BordismB.point).carrier → TotalInf (1 + 0) 0) :
    ¬ PBordGamma.IsEmbeddedClosedManifold (k := 0) segment
      (Unoriented.BordismB.point.sum Unoriented.BordismB.point) j := by
  intro h
  have h1 := eq_of_mem_total_segment (mem_total h (Sum.inl default)) (apply_last h _)
  have h2 := eq_of_mem_total_segment (mem_total h (Sum.inr default)) (apply_last h _)
  exact Sum.inl_ne_inr (injective h (h1.trans h2.symm))

/-- The point at the height `1 / 4` of the open unit segment is not its fibre over the
midpoint. -/
theorem not_isEmbeddedClosedManifold_point_quarter :
    ¬ PBordGamma.IsEmbeddedClosedManifold (k := 0) segment Unoriented.BordismB.point
      (fun _ => Total.toInf (r := 0) (0, fun _ => 1 / 4, ExtSimplex.vertex 0)) := by
  intro h
  have h1 := apply_last h default
  rw [midpoint_segment] at h1
  have h2 : (1 / 4 : ℝ) = 1 / 2 := h1
  norm_num at h2

/-! ### The interval in a segment -/

/-- The real coordinate of a point of the interval. -/
def coord (s : Unoriented.BordismB.interval.carrier) : ℝ :=
  @Subtype.val ℝ (fun x => x ∈ Set.Icc (0 : ℝ) 1) s

/-- The coordinate of a point of the interval lies between `0` and `1`. -/
theorem coord_mem (s : Unoriented.BordismB.interval.carrier) : coord s ∈ Set.Icc (0 : ℝ) 1 :=
  @Subtype.property ℝ (fun x => x ∈ Set.Icc (0 : ℝ) 1) s

/-- A point of the interval is determined by its coordinate. -/
theorem coord_injective : Function.Injective coord := fun _ _ h => Subtype.ext h

/-- Every number between `0` and `1` is the coordinate of a point of the interval. -/
theorem exists_coord_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ s, coord s = t :=
  ⟨(⟨t, ht⟩ : Set.Icc (0 : ℝ) 1), rfl⟩

/-- The coordinate of the interval is smooth. -/
theorem contMDiff_coord : ContMDiff (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) ∞ coord :=
  contMDiff_subtypeVal_Icc

/-- The incoming end of the interval is the point with coordinate `0`. -/
theorem coord_inEnd (x : Unoriented.BordismB.point.carrier) :
    coord (Unoriented.BordismB.interval.inEnd x) = 0 := by
  have h := Unoriented.BordismB.coe_interval_inCollar (Manifold.halfLineMk 0, x)
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rw [h0] at h
  exact h.trans (by norm_num)

/-- The outgoing end of the interval is the point with coordinate `1`. -/
theorem coord_outEnd (x : Unoriented.BordismB.point.carrier) :
    coord (Unoriented.BordismB.interval.outEnd x) = 1 := by
  have h := Unoriented.BordismB.coe_interval_outCollar (Manifold.halfLineMk 0, x)
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rw [h0] at h
  exact h.trans (by norm_num)

/-- The affine map of the line to the plane `ℝ^0 × ℝ^1` that sends `t` to the height
`c + m t`. -/
noncomputable def lift (c m t : ℝ) : (Fin 0 → ℝ) × (Fin (1 + 0) → ℝ) := (0, fun _ => c + m * t)

/-- The affine map to the plane is smooth. -/
theorem contDiff_lift (c m : ℝ) : ContDiff ℝ ∞ (lift c m) :=
  contDiff_const.prodMk (contDiff_pi.2 fun _ => by fun_prop)

/-- The affine map to the plane has the velocity `m`. -/
theorem hasDerivAt_lift (c m t : ℝ) : HasDerivAt (lift c m) (0, fun _ => m) t :=
  (hasDerivAt_const t _).prodMk
    (hasDerivAt_pi.2 fun _ => by simpa using ((hasDerivAt_id t).const_mul m).const_add c)

/-- The interval, carried by an affine map to the plane that is not constant, is injective. -/
theorem injective_lift_coord (c : ℝ) {m : ℝ} (hm : m ≠ 0) :
    Function.Injective (lift c m ∘ coord) := by
  intro s s' h
  have h2 := congrArg (fun y : (Fin 0 → ℝ) × (Fin (1 + 0) → ℝ) => y.2 (Fin.addNat 0 0)) h
  have h3 : c + m * coord s = c + m * coord s' := h2
  exact coord_injective (mul_left_cancel₀ hm (by linarith))

/-- The interval, carried by an affine map to the plane that is not constant, has injective
differentials. -/
theorem injective_mfderiv_lift_coord (c : ℝ) {m : ℝ} (hm : m ≠ 0)
    (s : Unoriented.BordismB.interval.carrier) :
    Function.Injective
      (mfderiv (𝓡∂ (0 + 1)) 𝓘(ℝ, (Fin 0 → ℝ) × (Fin (1 + 0) → ℝ)) (lift c m ∘ coord) s) :=
  Manifold.injective_mfderiv_comp_subtypeVal_Icc (γ := lift c m) s
    (hasDerivAt_lift c m _).differentiableAt fun h =>
      hm (congrFun (congrArg Prod.snd ((hasDerivAt_lift c m _).deriv.symm.trans h)) 0)

/-- The interval in `ℝ^∞ × ℝ^1` from the height `u` to the height `v` over the origin: the point
with coordinate `s` goes to the height `u + (v - u) s`. -/
noncomputable def embed (u v : ℝ) (s : Unoriented.BordismB.interval.carrier) : TotalInf (1 + 0) 0 :=
  Total.toInf ((lift u (v - u) (coord s)).1, (lift u (v - u) (coord s)).2, ExtSimplex.vertex 0)

/-- A point of `ℝ^∞ × ℝ^1` is the image of the point with coordinate `s` exactly when it lies
over the origin at height `u + (v - u) s`. -/
theorem embed_eq_iff (u v : ℝ) (s : Unoriented.BordismB.interval.carrier)
    (y : TotalInf (1 + 0) 0) :
    embed u v s = y ↔ y.1 = 0 ∧ y.2.1 (Fin.addNat 0 0) = u + (v - u) * coord s :=
  toInf_eq_iff (u + (v - u) * coord s) y

/-- The incoming end of the interval goes to the height `u`. -/
theorem embed_comp_inEnd (u v : ℝ) :
    embed u v ∘ Unoriented.BordismB.interval.inEnd =
      fun _ => Total.toInf (r := 0) (0, fun _ => u, ExtSimplex.vertex 0) := by
  funext x
  exact (embed_eq_iff _ _ _ _).2 ⟨((toInf_eq_iff _ _).1 rfl).1,
    ((toInf_eq_iff u _).1 rfl).2.trans (by rw [coord_inEnd, mul_zero, add_zero])⟩

/-- The outgoing end of the interval goes to the height `v`. -/
theorem embed_comp_outEnd (u v : ℝ) :
    embed u v ∘ Unoriented.BordismB.interval.outEnd =
      fun _ => Total.toInf (r := 0) (0, fun _ => v, ExtSimplex.vertex 0) := by
  funext x
  exact (embed_eq_iff _ _ _ _).2 ⟨((toInf_eq_iff _ _).1 rfl).1,
    ((toInf_eq_iff v _).1 rfl).2.trans (by rw [coord_outEnd, mul_one, add_sub_cancel])⟩

/-- A point of the `j`-th interval of a segment is a cutting point of it. -/
theorem mem_cutInterval_segmentOf {m : ℕ} (I : IntSimplex m 0) (i : Fin (1 + 0)) (j : Fin (m + 1))
    {t : ℝ} : t ∈ PBordGamma.cutInterval (segmentOf I) i j ↔
      (I.a j (ExtSimplex.vertex 0) ≤ t ∧ t ≤ I.b j (ExtSimplex.vertex 0)) ∧
        I.a 0 (ExtSimplex.vertex 0) < t ∧ t < I.b (Fin.last m) (ExtSimplex.vertex 0) :=
  Iff.rfl

/-- The interval is embedded as the part of a segment between any two of its cutting points
`u < v`, in any two of its intervals. -/
theorem isEmbeddedBordism_segmentOf {m : ℕ} (I : IntSimplex m 0) {j j' : Fin (m + 1)} (hj : j ≤ j')
    {u v : ℝ} (hu : u ∈ PBordGamma.cutInterval (segmentOf I) (Fin.addNat 0 0) j)
    (hv : v ∈ PBordGamma.cutInterval (segmentOf I) (Fin.addNat 0 0) j') (huv : u < v) :
    PBordGamma.IsEmbeddedBordism (k := 0) (segmentOf I) (Fin.addNat 0 0) u v
      Unoriented.BordismB.interval (embed u v) := by
  have hpos := sub_pos.2 huv
  have hu' := ((mem_cutInterval_segmentOf I _ j).1 hu).2
  have hv' := ((mem_cutInterval_segmentOf I _ j').1 hv).2
  refine ⟨⟨huv, j, j', hj, hu, hv⟩, 0, lift u (v - u) ∘ coord,
    (contDiff_lift _ _).contMDiff.comp contMDiff_coord, injective_lift_coord _ hpos.ne',
    injective_mfderiv_lift_coord _ hpos.ne', fun _ => rfl, ?_, ?_, ?_⟩ <;> ext y <;>
    rw [Set.mem_inter_iff, mem_total_segmentOf, Set.mem_ofPred_eq]
  · constructor
    · rintro ⟨s, hs⟩
      obtain ⟨h0, h1⟩ := (embed_eq_iff u v s y).1 hs
      have hc := coord_mem s
      have h2 : u ≤ y.2.1 (Fin.addNat 0 0) := by nlinarith [hc.1]
      have h3 : y.2.1 (Fin.addNat 0 0) ≤ v := by nlinarith [hc.2]
      exact ⟨⟨h0, hu'.1.trans_le h2, h3.trans_lt hv'.2⟩, h2, h3⟩
    · rintro ⟨⟨h0, -⟩, h1, h2⟩
      obtain ⟨s, hs⟩ := exists_coord_eq (t := (y.2.1 (Fin.addNat 0 0) - u) / (v - u))
        ⟨div_nonneg (sub_nonneg.2 h1) hpos.le, (div_le_one hpos).2 (by linarith)⟩
      exact ⟨s, (embed_eq_iff u v s y).2
        ⟨h0, by rw [hs, mul_div_cancel₀ _ hpos.ne', add_sub_cancel]⟩⟩
  · rw [embed_comp_inEnd, Set.range_const, Set.mem_singleton_iff, eq_comm, toInf_eq_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hu'⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rw [embed_comp_outEnd, Set.range_const, Set.mem_singleton_iff, eq_comm, toInf_eq_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hv'⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The cuts of p.67, a third of the way up the first interval and two thirds of the way up the
last, `(2a₀ + b₀)/3` and `(a₁ + 2b₁)/3`, cut the interval out of every segment, also where the two
intervals are one. -/
theorem isEmbeddedBordism_segmentOf_thirds {m : ℕ} (I : IntSimplex m 0) :
    ∃ J, PBordGamma.IsEmbeddedBordism (k := 0) (segmentOf I) (Fin.addNat 0 0)
      ((2 * I.a 0 (ExtSimplex.vertex 0) + I.b 0 (ExtSimplex.vertex 0)) / 3)
      ((I.a (Fin.last m) (ExtSimplex.vertex 0) + 2 * I.b (Fin.last m) (ExtSimplex.vertex 0)) / 3)
      Unoriented.BordismB.interval J := by
  have h0 := I.lt 0 (ExtSimplex.vertex 0)
  have h1 := I.lt (Fin.last m) (ExtSimplex.vertex 0)
  have ha := I.a_mono 0 (Fin.last m) (Fin.zero_le _) (ExtSimplex.vertex 0)
  have hb := I.b_mono 0 (Fin.last m) (Fin.zero_le _) (ExtSimplex.vertex 0)
  refine ⟨_, isEmbeddedBordism_segmentOf I (Fin.zero_le (Fin.last m))
    ((mem_cutInterval_segmentOf I _ _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩)
    ((mem_cutInterval_segmentOf I _ _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩) ?_⟩ <;> linarith

/-- The four intervals of the composition of three bordisms: the first two overlap, the others
are apart. -/
noncomputable def fourIntervals : IntSimplex 3 0 where
  a j _ := ![0, 1, 4, 6] j
  b j _ := ![2, 3, 5, 7] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by fin_cases j <;> norm_num
  a_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | norm_num
  b_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | norm_num

/-- In Example 5.2, a segment with four intervals, of which the first two overlap, every one of the
three composed bordisms, the overlapping one too, and every composite of neighbours among them is
the interval, between any two cutting points in their order, and so the identity of the point. -/
theorem isEmbeddedBordism_fourIntervals :
    fourIntervals.a 1 (ExtSimplex.vertex 0) < fourIntervals.b 0 (ExtSimplex.vertex 0) ∧
    fourIntervals.b 1 (ExtSimplex.vertex 0) < fourIntervals.a 2 (ExtSimplex.vertex 0) ∧
    (Unoriented.BordismB.Hom.mk Unoriented.BordismB.interval :
      Unoriented.BordismB.point ⟶ Unoriented.BordismB.point) = 𝟙 Unoriented.BordismB.point ∧
    ∀ {j j' : Fin 4} (_ : j ≤ j') {u v : ℝ},
      u ∈ PBordGamma.cutInterval (segmentOf fourIntervals) (Fin.addNat 0 0) j →
      v ∈ PBordGamma.cutInterval (segmentOf fourIntervals) (Fin.addNat 0 0) j' → u < v →
      PBordGamma.IsEmbeddedBordism (k := 0) (segmentOf fourIntervals) (Fin.addNat 0 0) u v
        Unoriented.BordismB.interval (embed u v) :=
  ⟨show (1 : ℝ) < 2 by norm_num, show (3 : ℝ) < 4 by norm_num,
    Unoriented.BordismB.Hom.mk_eq_mk Unoriented.BordismB.interval_equiv_cylinder,
    fun hj _ _ hu hv huv => isEmbeddedBordism_segmentOf _ hj hu hv huv⟩

/-- The second of the three composed bordisms of Example 5.2, between its second and its third
interval, is cut out at the heights `2` and `9 / 2`, and its collars are the parts over these
intervals; the first interval and the last play no role. -/
theorem isEmbeddedBordism_fourIntervals_middle :
    ∃ J, PBordGamma.IsEmbeddedBordism (k := 0) (segmentOf fourIntervals) (Fin.addNat 0 0) 2 (9 / 2)
      Unoriented.BordismB.interval J :=
  ⟨_, isEmbeddedBordism_segmentOf _ (show (1 : Fin 4) ≤ 2 by decide)
    (show ((1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3) ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) < 7 by norm_num)
    (show ((4 : ℝ) ≤ 9 / 2 ∧ (9 / 2 : ℝ) ≤ 5) ∧ (0 : ℝ) < 9 / 2 ∧ (9 / 2 : ℝ) < 7 by norm_num)
    (by norm_num)⟩

/-- The cuts at the midpoints of the first and last intervals are two heights. -/
theorem isMidSlab_iff {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} {q : Cell k l K} {u v : ℝ}
    (hu : PBordGamma.midpoint q (Fin.addNat 0 l) 0 = u)
    (hv : PBordGamma.midpoint q (Fin.addNat 0 l) (Fin.last _) = v)
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + l) 0} :
    IsMidSlab q W J ↔ PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) u v W J := by
  rw [IsMidSlab, hu, hv]

/-- A bordism is embedded between the midpoints of the first and the last interval as soon as these
differ and it is the part of the vertex between them. -/
theorem isMidSlab_iff_exists {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} {q : Cell k l K}
    {u v : ℝ} (hu : PBordGamma.midpoint q (Fin.addNat 0 l) 0 = u)
    (hv : PBordGamma.midpoint q (Fin.addNat 0 l) (Fin.last _) = v)
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + l) 0} :
    IsMidSlab q W J ↔ u < v ∧ IsImmersedOnto W J
      (PBordGamma.total q 0 ∩ {y | u ≤ y.2.1 (Fin.addNat 0 l) ∧ y.2.1 (Fin.addNat 0 l) ≤ v})
      (PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 l) = u})
      (PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 l) = v}) := by
  subst hu hv
  exact and_congr_left' ⟨fun h => h.1, fun h => ⟨h, 0, Fin.last _, Fin.zero_le _,
    PBordGamma.midpoint_mem_cutInterval 0, PBordGamma.midpoint_mem_cutInterval (Fin.last _)⟩⟩

/-- The open segment from `0` to `3` with the two intervals `[0, 1]` and `[2, 3]`, as an arrow
of the space of `1`-dimensional bordisms. -/
def longSegment : Cell 0 0 (op fun _ => ⦋1⦌) :=
  segmentOf (IntSimplex.pair 0 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- The midpoint of the first interval of the long segment. -/
theorem midpoint_longSegment_zero :
    PBordGamma.midpoint longSegment (Fin.addNat 0 0) 0 = 1 / 2 := by
  change ((0 : ℝ) + 1) / 2 = 1 / 2
  norm_num

/-- The midpoint of the last interval of the long segment. -/
theorem midpoint_longSegment_last :
    PBordGamma.midpoint longSegment (Fin.addNat 0 0) (Fin.last _) = 5 / 2 := by
  change ((2 : ℝ) + 3) / 2 = 5 / 2
  norm_num

/-- The two midpoints of the long segment differ. -/
theorem midpoint_longSegment_ne :
    PBordGamma.midpoint longSegment (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint longSegment (Fin.addNat 0 0) (Fin.last _) := by
  rw [midpoint_longSegment_zero, midpoint_longSegment_last]
  norm_num

/-- The interval is embedded as the part of the long segment between the midpoints `1 / 2` and
`5 / 2` of its two intervals. -/
theorem isMidSlab_longSegment :
    IsMidSlab longSegment Unoriented.BordismB.interval (embed (1 / 2) (5 / 2)) :=
  (isMidSlab_iff midpoint_longSegment_zero midpoint_longSegment_last).2
    (isEmbeddedBordism_segmentOf _ (Fin.zero_le 1)
      (show ((0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 by norm_num)
      (show ((2 : ℝ) ≤ 5 / 2 ∧ (5 / 2 : ℝ) ≤ 3) ∧ (0 : ℝ) < 5 / 2 ∧ (5 / 2 : ℝ) < 3 by norm_num)
      (by norm_num))

/-- No bordism is embedded between heights that are no cutting points: `3 / 2` lies between the two
intervals of the long segment. -/
theorem not_isEmbeddedBordism_between_intervals
    {M N : Unoriented.BordismB.ClosedManifold 0} (W : Unoriented.BordismB M N)
    (J : W.carrier → TotalInf (1 + 0) 0) :
    ¬ PBordGamma.IsEmbeddedBordism (k := 0) longSegment (Fin.addNat 0 0) (3 / 2) (5 / 2) W J := by
  rintro ⟨⟨-, j, -, -, ⟨⟨h1, h2⟩, -⟩, -⟩, -⟩
  revert j
  refine Fin.forall_fin_two.2 ⟨fun _ h => ?_, fun h _ => ?_⟩
  · have h' : (3 / 2 : ℝ) ≤ 1 := h
    norm_num at h'
  · have h' : (2 : ℝ) ≤ 3 / 2 := h
    norm_num at h'

/-- The segment `(1, 4)` with its one interval taken twice: the identity cell of that open
segment. -/
def doubleSegment : Cell 0 0 (op fun _ => ⦋1⦌) :=
  segmentOf (IntSimplex.pair 0 1 4 1 4 (by norm_num) (by norm_num) le_rfl le_rfl)

/-- In the identity cell of an open segment the interval, the identity of the point, is embedded
between any two heights of the segment. -/
theorem isEmbeddedBordism_doubleSegment {u v : ℝ} (hu : 1 < u) (hv : v < 4) (huv : u < v) :
    PBordGamma.IsEmbeddedBordism (k := 0) doubleSegment (Fin.addNat 0 0) u v
      Unoriented.BordismB.interval (embed u v) :=
  isEmbeddedBordism_segmentOf _ le_rfl (j := 0) ⟨⟨hu.le, (huv.trans hv).le⟩, hu, huv.trans hv⟩
    ⟨⟨(hu.trans huv).le, hv.le⟩, hu.trans huv, hv⟩ huv

/-- A closed manifold that is embedded as the fibre of the segment from `2` to `3` has a point at
the height `5 / 2`. -/
theorem exists_height_eq_of_isEmbeddedClosedManifold (M : Unoriented.BordismB.ClosedManifold 0)
    (j : M.carrier → TotalInf (1 + 0) 0)
    (h : PBordGamma.IsEmbeddedClosedManifold (k := 0) (segmentOf (IntSimplex.pair 0 2 3 2 3
      (by norm_num) (by norm_num) le_rfl le_rfl)) M j) :
    ∃ x, (j x).2.1 (Fin.addNat 0 0) = 5 / 2 := by
  have hc : PBordGamma.midpoint (segmentOf (IntSimplex.pair 0 2 3 2 3 (by norm_num) (by norm_num)
      le_rfl le_rfl)) (Fin.addNat 0 0) 0 = 5 / 2 := by
    change ((2 : ℝ) + 3) / 2 = 5 / 2
    norm_num
  obtain ⟨e, -⟩ := exists_diffeomorph
    (isEmbeddedClosedManifold_of_unique _ hc Unoriented.BordismB.point) h
  exact ⟨e default, (apply_last h _).trans hc⟩

/-- The interval re-parametrised by `s ↦ s ^ 2` in `ℝ^∞ × ℝ^1`: the point with coordinate `s`
goes to the height `1 / 2 + 2 s ^ 2`. -/
noncomputable def squared (s : Unoriented.BordismB.interval.carrier) : TotalInf (1 + 0) 0 :=
  Total.toInf (r := 0) (0, fun _ => 1 / 2 + 2 * coord s ^ 2, ExtSimplex.vertex 0)

/-- The re-parametrised interval is a smooth bijection onto the part of the long segment between
the two midpoints, with the ends where they should be, yet is not embedded there: its
differential vanishes at the incoming end. -/
theorem not_isMidSlab_squared :
    ¬ IsMidSlab longSegment Unoriented.BordismB.interval squared := by
  rintro ⟨-, r, J, -, -, himm, hJ, -⟩
  let P : ℝ → (Fin r → ℝ) × (Fin (1 + 0) → ℝ) := fun t => (0, fun _ => 1 / 2 + 2 * t ^ 2)
  have hP : J = P ∘ coord := by
    funext s
    have h := hJ s
    refine Prod.ext (funext fun i => ?_) ((congrArg (fun y => y.2.1) h).symm :)
    have h1 := congrFun (congrArg Prod.fst h) i
    simpa [P, squared, Total.toInf, extendZero] using h1.symm
  have hd : HasFDerivAt P (0 : ℝ →L[ℝ] (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) 0 := by
    have h2 : HasFDerivAt (fun t : ℝ => 1 / 2 + 2 * t ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (((hasFDerivAt_id (0 : ℝ)).pow 2).const_mul 2).const_add (1 / 2 : ℝ)
    exact ((hasFDerivAt_const (0 : Fin r → ℝ) (0 : ℝ)).prodMk
      (hasFDerivAt_pi.2 fun _ : Fin (1 + 0) => h2)).congr_fderiv (by ext x <;> simp)
  let s := Unoriented.BordismB.interval.inEnd default
  have hs : coord s = 0 := coord_inEnd default
  have h3 := himm s
  rw [hP, mfderiv_comp (I' := 𝓘(ℝ, ℝ)) s (hs ▸ hd.differentiableAt.mdifferentiableAt)
    ((contMDiff_coord.mdifferentiable (by simp)) s), mfderiv_eq_fderiv, hs, hd.fderiv] at h3
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (0 + 1)))
  exact hv (h3 rfl)

/-! ### Embedded bordisms: what follows, and what determines them -/

section EmbeddedBordism

variable {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} {q : Cell k l K} {i : Fin (1 + l)}
  {u v : ℝ} {M N M' N' : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
  {W' : Unoriented.BordismB M' N'} {J : W.carrier → TotalInf (1 + l) 0}
  {J' : W'.carrier → TotalInf (1 + l) 0}

/-- An embedding of a bordism is injective. -/
theorem bordism_injective (h : PBordGamma.IsEmbeddedBordism q i u v W J) :
    Function.Injective J := by
  obtain ⟨-, r, J₀, -, hinj, -, hJ, -⟩ := h
  intro x y hxy
  rw [hJ x, hJ y] at hxy
  have h2 := Total.toInf_injective hxy
  exact hinj (Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun t => t.2.1) h2 :))

/-- An embedding of a bordism is continuous. -/
theorem bordism_continuous (h : PBordGamma.IsEmbeddedBordism q i u v W J) : Continuous J := by
  obtain ⟨-, r, J₀, hsm, -, -, hJ, -⟩ := h
  have hc : Continuous J₀ := hsm.continuous
  have : J = fun x => Total.toInf ((J₀ x).1, (J₀ x).2, ExtSimplex.vertex 0) := funext hJ
  rw [this]
  exact (((continuous_extendZero r).comp (continuous_fst.comp hc)).prodMk
    ((continuous_snd.comp hc).prodMk continuous_const))

/-- The embedded bordism lies in the manifold of the vertex. -/
theorem bordism_mem_total (h : PBordGamma.IsEmbeddedBordism q i u v W J) (x : W.carrier) :
    J x ∈ PBordGamma.total q 0 := by
  obtain ⟨-, r, J₀, -, -, -, -, hr, -⟩ := h
  exact (hr.le ⟨x, rfl⟩).1

/-- The embedded bordism lies between the two cuts. -/
theorem bordism_between (h : PBordGamma.IsEmbeddedBordism q i u v W J) (x : W.carrier) :
    u ≤ (J x).2.1 i ∧ (J x).2.1 i ≤ v := by
  obtain ⟨-, r, J₀, -, -, -, -, hr, -⟩ := h
  exact (hr.le ⟨x, rfl⟩).2

/-- The incoming end of the embedded bordism lies over the lower cut. -/
theorem bordism_apply_inEnd (h : PBordGamma.IsEmbeddedBordism q i u v W J) (x : M.carrier) :
    (J (W.inEnd x)).2.1 i = u := by
  obtain ⟨-, r, J₀, -, -, -, -, -, hr, -⟩ := h
  exact (hr.le ⟨x, rfl⟩).2

/-- The outgoing end of the embedded bordism lies over the upper cut. -/
theorem bordism_apply_outEnd (h : PBordGamma.IsEmbeddedBordism q i u v W J) (x : N.carrier) :
    (J (W.outEnd x)).2.1 i = v := by
  obtain ⟨-, r, J₀, -, -, -, -, -, -, hr⟩ := h
  exact (hr.le ⟨x, rfl⟩).2

/-- Every point of the manifold of the vertex between the cuts is a point of the embedded bordism,
and every one over the lower or the upper cut a point of its incoming or outgoing end. -/
theorem bordism_exists_eq (h : PBordGamma.IsEmbeddedBordism q i u v W J) {y : TotalInf (1 + l) 0}
    (hy : y ∈ PBordGamma.total q 0) :
    (u ≤ y.2.1 i → y.2.1 i ≤ v → ∃ x, J x = y) ∧ (y.2.1 i = u → ∃ x, J (W.inEnd x) = y) ∧
      (y.2.1 i = v → ∃ x, J (W.outEnd x) = y) := by
  obtain ⟨-, r, J₀, -, -, -, -, hr, hin, hout⟩ := h
  exact ⟨fun h0 h1 => hr.ge ⟨hy, h0, h1⟩, fun h0 => hin.ge ⟨hy, h0⟩, fun h1 => hout.ge ⟨hy, h1⟩⟩

/-- A vertex whose manifold is empty embeds only the empty bordism. -/
theorem bordism_isEmpty_of_total_eq_empty (h : PBordGamma.IsEmbeddedBordism q i u v W J)
    (h0 : PBordGamma.total q 0 = ∅) : IsEmpty W.carrier :=
  ⟨fun x => (h0.le (bordism_mem_total h x) :)⟩

/-- The two ends of an embedded bordism lie at different heights, the incoming one below. -/
theorem bordism_apply_inEnd_lt_outEnd (h : PBordGamma.IsEmbeddedBordism q i u v W J)
    (x : M.carrier) (y : N.carrier) : (J (W.inEnd x)).2.1 i < (J (W.outEnd y)).2.1 i := by
  rw [bordism_apply_inEnd h, bordism_apply_outEnd h]
  exact h.1.1

/-- No bordism is embedded between a cut and itself, or downwards, not even the empty one. -/
theorem not_isEmbeddedBordism_of_le (huv : v ≤ u) : ¬ PBordGamma.IsEmbeddedBordism q i u v W J :=
  fun h => h.1.1.not_ge huv

/-- The part of a vertex that an embedded bordism is, is compact. -/
theorem bordism_isCompact (h : PBordGamma.IsEmbeddedBordism q i u v W J) :
    IsCompact (PBordGamma.total q 0 ∩ {y | u ≤ y.2.1 i ∧ y.2.1 i ≤ v}) := by
  have hc := isCompact_range (bordism_continuous h)
  obtain ⟨-, r, J₀, -, -, -, -, hr, -⟩ := h
  rwa [hr] at hc

/-- The embeddings are those of Mathlib: between two cutting points a bordism is embedded by a
smooth embedding in some `ℝ^r × ℝ^(1+l)` onto the part of the vertex between them. -/
theorem isEmbeddedBordism_iff_isSmoothEmbedding :
    PBordGamma.IsEmbeddedBordism q i u v W J ↔
      (u < v ∧ ∃ j, u ∈ PBordGamma.cutInterval q i j ∧
        ∃ j' ≥ j, v ∈ PBordGamma.cutInterval q i j') ∧
      ∃ (r : ℕ) (J₀ : W.carrier → (Fin r → ℝ) × (Fin (1 + l) → ℝ)),
        Manifold.IsSmoothEmbedding (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∞ J₀ ∧
        (∀ x, J x = Total.toInf ((J₀ x).1, (J₀ x).2, ExtSimplex.vertex 0)) ∧
        Set.range J = PBordGamma.total q 0 ∩ {y | u ≤ y.2.1 i ∧ y.2.1 i ≤ v} ∧
        Set.range (J ∘ W.inEnd) = PBordGamma.total q 0 ∩ {y | y.2.1 i = u} ∧
        Set.range (J ∘ W.outEnd) = PBordGamma.total q 0 ∩ {y | y.2.1 i = v} := by
  refine and_congr (and_congr_right fun _ => ⟨fun ⟨j, j', h, hu, hv⟩ => ⟨j, hu, j', h, hv⟩,
    fun ⟨j, hu, j', h, hv⟩ => ⟨j, j', h, hu, hv⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨r, J₀, hsm, hinj, himm, hJ, h⟩
    cases isEmpty_or_nonempty W.carrier with
    | inl hW =>
      exact ⟨k + 1, isEmptyElim, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv
        (by simp) (fun x => isEmptyElim x) (fun x => isEmptyElim x) fun x => isEmptyElim x,
        fun x => isEmptyElim x, h⟩
    | inr hW =>
      refine ⟨r, J₀, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv ?_ hsm hinj himm,
        hJ, h⟩
      let A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] (Fin r → ℝ) × (Fin (1 + l) → ℝ) :=
        mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) J₀ hW.some
      simpa using LinearMap.finrank_le_finrank_of_injective (f := A.toLinearMap) (himm hW.some)
  · rintro ⟨r, J₀, he, h⟩
    exact ⟨r, J₀, he.contMDiff, he.isEmbedding.injective,
      fun x => (he.isImmersion.isImmersionAt x).mfderiv_injective (by simp), h⟩

/-- The bordism embedded between two cuts of a vertex is determined, with its two ends, up to
diffeomorphism: two bordisms embedded there, between any closed manifolds, are diffeomorphic, by a
diffeomorphism that commutes with the embeddings and carries the incoming end onto the incoming end
and the outgoing end onto the outgoing end. The boundary is no obstacle: a map into a manifold with
boundary is smooth as soon as its composite with an injective immersion is. -/
theorem bordism_exists_diffeomorph (h : PBordGamma.IsEmbeddedBordism q i u v W J)
    (h' : PBordGamma.IsEmbeddedBordism q i u v W' J') :
    ∃ e : W.carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ W'.carrier, (∀ x, J' (e x) = J x) ∧
      e '' Set.range W.inEnd = Set.range W'.inEnd ∧
      e '' Set.range W.outEnd = Set.range W'.outEnd := by
  obtain ⟨e, he⟩ := h.exists_diffeomorph h'
  have hinj := bordism_injective h'
  obtain ⟨-, r, J₀, -, -, -, -, -, hin, hout⟩ := h
  obtain ⟨-, r', J₀', -, -, -, -, -, hin', hout'⟩ := h'
  refine ⟨e, he, hinj.image_injective ?_, hinj.image_injective ?_⟩ <;>
    rw [← Set.image_comp, ← Set.range_comp, ← Set.range_comp]
  · rw [hin', ← hin]
    exact congrArg Set.range (funext fun x => he (W.inEnd x))
  · rw [hout', ← hout]
    exact congrArg Set.range (funext fun x => he (W.outEnd x))

/-- The morphism of the bordism category that an embedded bordism represents is determined by the
vertex, the cuts and the embeddings of the two ends: two embedded copies of one arrow cannot make
the naturality clause of the comparison functor speak about two different classes. -/
theorem bordism_mk_eq {W W' : Unoriented.BordismB M N} {J : W.carrier → TotalInf (1 + l) 0}
    {J' : W'.carrier → TotalInf (1 + l) 0} (h : PBordGamma.IsEmbeddedBordism q i u v W J)
    (h' : PBordGamma.IsEmbeddedBordism q i u v W' J') (hin : J ∘ W.inEnd = J' ∘ W'.inEnd)
    (hout : J ∘ W.outEnd = J' ∘ W'.outEnd) :
    Unoriented.BordismB.Hom.mk W = Unoriented.BordismB.Hom.mk W' :=
  h.mk_eq h' hin hout

/-- Being embedded is invariant under diffeomorphisms of the bordism that carry the incoming end
onto the incoming end and the outgoing end onto the outgoing end. -/
theorem bordism_comp_diffeomorph (h : PBordGamma.IsEmbeddedBordism q i u v W J)
    (φ : W'.carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ W.carrier)
    (hin : Set.range (φ ∘ W'.inEnd) = Set.range W.inEnd)
    (hout : Set.range (φ ∘ W'.outEnd) = Set.range W.outEnd) :
    PBordGamma.IsEmbeddedBordism q i u v W' (J ∘ φ) := by
  obtain ⟨hc, r, J₀, hsm, hinj, himm, hJ, hr, hri, hro⟩ := h
  refine ⟨hc, r, J₀ ∘ φ, hsm.comp φ.contMDiff, hinj.comp φ.injective, fun x => ?_,
    fun x => hJ (φ x), (φ.surjective.range_comp J).trans hr, ?_, ?_⟩
  · have hd : mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) (J₀ ∘ φ) x =
        (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) J₀ (φ x)).comp
          (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) φ x) :=
      mfderiv_comp x ((hsm.mdifferentiable (by simp)) (φ x))
        ((φ.contMDiff.mdifferentiable (by simp)) x)
    rw [hd]
    have hφ : Function.Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) φ x) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe φ (by simp)]
      exact ContinuousLinearEquiv.injective _
    exact (himm (φ x)).comp hφ
  · rw [← hri, Function.comp_assoc, Set.range_comp J, hin, ← Set.range_comp]
  · rw [← hro, Function.comp_assoc, Set.range_comp J, hout, ← Set.range_comp]

end EmbeddedBordism

/-- An open square with its intervals in both directions embeds no bordism of closed manifolds, in
neither direction: its part between two cuts is a strip, not compact, because the square has a
source and a target in the other direction. -/
theorem not_isEmbeddedBordism_boxVertex {K : (Fin 2 → SimplexCategory)ᵒᵖ}
    (I : ∀ i : Fin 2, IntSimplex (K.unop i).len 0) (i : Fin 2) (u v : ℝ)
    {M N : Unoriented.BordismB.ClosedManifold 1} (W : Unoriented.BordismB M N)
    (J : W.carrier → TotalInf 2 0) :
    ¬ PBordGamma.IsEmbeddedBordism (k := 1) (d := 2) (PBordGamma.boxVertex I) i u v W J := by
  intro h
  obtain ⟨⟨huv, j, j', -, hu, -⟩, -⟩ := id h
  have hc := (bordism_isCompact (l := 1) h).image
    (show Continuous fun y : TotalInf 2 0 => y.2.1 (i + 1) from
      (continuous_apply _).comp (continuous_fst.comp continuous_snd))
  have hI : (fun y : TotalInf 2 0 => y.2.1 (i + 1)) ''
      (PBordGamma.total (PBordGamma.boxVertex I) 0 ∩ {y | u ≤ y.2.1 i ∧ y.2.1 i ≤ v}) =
        Set.Ioo ((I (i + 1)).a 0 (ExtSimplex.vertex 0))
          ((I (i + 1)).b (Fin.last _) (ExtSimplex.vertex 0)) := by
    refine Set.Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
      have := ((PBordGamma.mem_total_boxVertex I y).1 hy).2 (i + 1)
      rwa [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0)] at this
    · have hne : i + 1 ≠ i := by fin_cases i <;> decide
      refine ⟨(0, Function.update (fun _ => t) i u, ExtSimplex.vertex 0),
        ⟨(PBordGamma.mem_total_boxVertex I _).2 ⟨rfl, fun i' => ?_⟩, ?_⟩, ?_⟩
      · by_cases hi : i' = i
        · subst hi
          simp only [Function.update_self]
          exact hu.2
        · obtain rfl : i' = i + 1 := by fin_cases i <;> fin_cases i' <;> simp_all
          simpa [hne] using ht
      · simpa using huv.le
      · simp [hne]
  rw [hI] at hc
  have hlt : (I (i + 1)).a 0 (ExtSimplex.vertex 0) <
      (I (i + 1)).b (Fin.last _) (ExtSimplex.vertex 0) :=
    ((I (i + 1)).lt 0 _).trans_le ((I (i + 1)).b_mono 0 (Fin.last _) (Fin.zero_le _) _)
  have hcl := hc.isClosed.closure_eq
  rw [closure_Ioo hlt.ne] at hcl
  exact (hcl.le (Set.left_mem_Icc.2 hlt.le)).1.false

section Boxes

variable {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} {q : Cell k l K}
  {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
  {J : W.carrier → TotalInf (1 + l) 0}

/-- A vertex in which a bordism of closed manifolds is embedded along the last direction has no
source and no target in the other directions: its points lie between the intervals there. -/
theorem bordism_between_intervals {u v : ℝ}
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) u v W J) {i : Fin (1 + l)}
    (hi : i < Fin.addNat 0 l) {y : TotalInf (1 + l) 0} (hy : y ∈ PBordGamma.total q 0) :
    (PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0) < y.2.1 i ∧
      y.2.1 i < (PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0) :=
  FurtherTheory.forall_strictlyBetween_of_isEmbeddedBordism h i hi y hy

/-- The preimages of boxes: with a cut inside the first interval and a later one inside the last in
every direction, the bordisms embedded between the two cuts of the last direction are the preimages
of the box between the cuts, with what lies over the two cuts of the last direction as ends. -/
theorem isEmbeddedBordism_iff_box {u v : Fin (1 + l) → ℝ}
    (hu : ∀ i, u i ∈ interior (PBordGamma.cutInterval q i 0))
    (hv : ∀ i, v i ∈ interior (PBordGamma.cutInterval q i (Fin.last _))) (huv : ∀ i, u i < v i) :
    PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) (u (Fin.addNat 0 l)) (v (Fin.addNat 0 l)) W J ↔
      IsImmersedOnto W J (PBordGamma.total q 0 ∩ {y | ∀ i, u i ≤ y.2.1 i ∧ y.2.1 i ≤ v i})
        (Set.range J ∩ {y | y.2.1 (Fin.addNat 0 l) = u (Fin.addNat 0 l)})
        (Set.range J ∩ {y | y.2.1 (Fin.addNat 0 l) = v (Fin.addNat 0 l)}) := by
  simp only [PBordGamma.cutInterval, interior_inter, interior_Icc] at hu hv
  exact FurtherTheory.isEmbeddedBordism_iff (fun i => (hu i).1) (fun i => (hv i).1) huv

end Boxes

/-- The direction matters. A segment that runs in the last of two directions and is held at height
`0` in the first has no point between the heights `-7/4` and `-5/4` in the first direction, so that
the empty bordism is embedded there; in the last direction only bordisms with points are. -/
theorem exists_isEmbeddedBordism_directions :
    ∃ (K : (Fin (1 + 1) → SimplexCategory)ᵒᵖ) (q : Cell 0 1 K),
      PBordGamma.IsEmbeddedBordism (k := 0) q 0 (-7 / 4) (-5 / 4)
        (Unoriented.BordismB.cylinder (Unoriented.BordismB.ClosedManifold.empty 0))
        (fun x => (Unoriented.BordismB.isEmpty_cylinder_empty 0).elim x) ∧
      ∀ {M N : Unoriented.BordismB.ClosedManifold 0} (W : Unoriented.BordismB M N)
        (J : W.carrier → TotalInf (1 + 1) 0),
        PBordGamma.IsEmbeddedBordism (k := 0) q 1 (-7 / 4) (-5 / 4) W J → Nonempty W.carrier := by
  have hS : IsSubmanifold 0 (Set.univ : Set (Fin 0 → ℝ)) := fun x _ =>
    ⟨0, 0, by simp, contDiff_const, fun w => ⟨0, Subsingleton.elim _ _⟩, Set.univ, isOpen_univ,
      trivial, by ext; simp⟩
  obtain ⟨q, ha, hb, hM⟩ : ∃ q : Cell 0 1 (op (NUpleSimplicialSpace.loopIndex 1 (zeroIndex 1))),
      (∀ i, (PBordGamma.intervals q i).a 0 (ExtSimplex.vertex 0) = -2) ∧
      (∀ i, (PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0) = -1) ∧
      PBordGamma.total q 0 = Total.toInf '' {x | x.1 ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧
        (∀ i : Fin (1 + 1), (i : ℕ) < 1 → x.2.1 i = 0) ∧
          -2 < x.2.1 (Fin.addNat 0 1) ∧ x.2.1 (Fin.addNat 0 1) < -1} := by
    obtain ⟨y, ha, hb, hM⟩ := PBordGamma.exists_toCell_eq_of_isSubmanifold (n := 1 + 0) 1 rfl hS
      isClosed_univ (Set.toFinite _).isBounded
    exact ⟨_, fun i => (ha i 0).trans (if_pos rfl), fun i => (hb i 0).trans (if_pos rfl), hM⟩
  have hcut : ∀ {t : ℝ} (i), -2 < t → t < -1 → t ∈ PBordGamma.cutInterval q i 0 := fun i h h' => by
    have h1 := (PBordGamma.intervals q i).b_mono 0 (Fin.last _) (Fin.zero_le _)
      (ExtSimplex.vertex 0)
    rw [hb] at h1
    exact ⟨⟨(ha i).trans_le h.le, h'.le.trans (hb i).ge⟩, (ha i).trans_lt h, h'.trans_le h1⟩
  have := Unoriented.BordismB.isEmpty_cylinder_empty 0
  have h0 : ∀ y ∈ PBordGamma.total q 0, y.2.1 0 = 0 := by
    rw [hM]
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.1 0 zero_lt_one
  refine ⟨_, q, ⟨⟨by norm_num, 0, 0, le_rfl, hcut 0 (by norm_num) (by norm_num),
    hcut 0 (by norm_num) (by norm_num)⟩, 0, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, ?_, ?_, ?_⟩, fun W J hW => ?_⟩
  · rw [Set.range_eq_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro y ⟨hy, -, h1⟩
    rw [h0 y hy] at h1
    norm_num at h1
  · rw [Set.range_eq_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro y ⟨hy, h1⟩
    rw [Set.mem_ofPred_eq, h0 y hy] at h1
    norm_num at h1
  · rw [Set.range_eq_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro y ⟨hy, h1⟩
    rw [Set.mem_ofPred_eq, h0 y hy] at h1
    norm_num at h1
  · have hy : Total.toInf (r := 0) (0, ![0, -3 / 2], ExtSimplex.vertex 0) ∈
        PBordGamma.total q 0 := by
      refine hM.ge ⟨_, ⟨trivial, fun i hi => ?_, ?_, ?_⟩, rfl⟩
      · obtain rfl : i = 0 := Fin.ext (by simpa using hi)
        rfl
      · exact (show (-2 : ℝ) < -3 / 2 by norm_num)
      · exact (show (-3 / 2 : ℝ) < -1 by norm_num)
    obtain ⟨x, -⟩ := (bordism_exists_eq hW hy).1 (show (-7 / 4 : ℝ) ≤ -3 / 2 by norm_num)
      (show (-3 / 2 : ℝ) ≤ -5 / 4 by norm_num)
    exact ⟨x⟩

/-- Proposition 5.4, for the cuts inside two intervals of a vertex in one direction: a bordism
embedded between two of them is embedded, as the same abstract bordism, between any two others, and
every bordism embedded there is diffeomorphic to it, by a diffeomorphism that carries the incoming
end onto the incoming end and the outgoing onto the outgoing. So it does not matter whether one cuts
at midpoints or, as on p.67, at thirds. -/
theorem bordism_diffeomorph_of_cuts {k : ℕ} {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {q : Cell k 0 K} {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + 0) 0} {i : Fin (1 + 0)} {c c' u v : ℝ}
    (h : PBordGamma.IsEmbeddedBordism q i c c' W J) {j j' : Fin ((K.unop i).len + 1)} (hj : j ≤ j')
    (hc : c ∈ interior (PBordGamma.cutInterval q i j))
    (hc' : c' ∈ interior (PBordGamma.cutInterval q i j'))
    (hu : u ∈ interior (PBordGamma.cutInterval q i j))
    (hv : v ∈ interior (PBordGamma.cutInterval q i j')) (huv : u < v) :
    (∃ J₁, PBordGamma.IsEmbeddedBordism q i u v W J₁) ∧
      ∀ {M' N' : Unoriented.BordismB.ClosedManifold k} (W' : Unoriented.BordismB M' N')
        (J' : W'.carrier → TotalInf (1 + 0) 0), PBordGamma.IsEmbeddedBordism q i u v W' J' →
          ∃ e : W.carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ W'.carrier,
            e '' Set.range W.inEnd = Set.range W'.inEnd ∧
              e '' Set.range W.outEnd = Set.range W'.outEnd := by
  obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
  simp only [PBordGamma.cutInterval, interior_inter, interior_Icc] at hc hc' hu hv
  obtain ⟨J₁, hJ₁⟩ := h.exists_slab_embedding hj hc.1 hc'.1 hu.1 hv.1 huv
  refine ⟨⟨J₁, hJ₁⟩, fun W' J' h' => ?_⟩
  obtain ⟨e, -, he⟩ := bordism_exists_diffeomorph hJ₁ h'
  exact ⟨e, he⟩

/-! #### The interval run backwards -/

/-- The segment from the height `5 / 2` down to `1 / 2` is the flip `s ↦ 1 - s` followed by the
embedding of the interval. -/
theorem embed_comp_intervalFlip :
    (embed (1 / 2) (5 / 2) ∘ _root_.BordismB.intervalFlip :
      Set.Icc (0 : ℝ) 1 → TotalInf (1 + 0) 0) = embed (5 / 2) (1 / 2) := by
  funext s
  refine (embed_eq_iff _ _ _ _).2 ⟨((toInf_eq_iff _ _).1 rfl).1, ?_⟩
  have hc : coord (_root_.BordismB.intervalFlip s) = 1 - coord s := rfl
  rw [hc, ((embed_eq_iff (5 / 2) (1 / 2) s _).1 rfl).2]
  ring

/-- The interval run backwards, whose incoming end is the end point `1` and whose outgoing end is
the end point `0`, is embedded in the long segment from the height `5 / 2` down to `1 / 2`; the
interval itself is not, as its incoming end would lie over the upper cut, and the interval run
backwards is not embedded upwards. -/
theorem isMidSlab_flippedInterval :
    IsMidSlab longSegment Unoriented.BordismB.flippedInterval (embed (5 / 2) (1 / 2)) ∧
    ¬ IsMidSlab longSegment Unoriented.BordismB.interval (embed (5 / 2) (1 / 2)) ∧
    ¬ IsMidSlab longSegment Unoriented.BordismB.flippedInterval (embed (1 / 2) (5 / 2)) := by
  refine ⟨embed_comp_intervalFlip ▸ bordism_comp_diffeomorph
    (W' := Unoriented.BordismB.flippedInterval) isMidSlab_longSegment _root_.BordismB.intervalFlip
    (congrArg Set.range (funext fun x =>
      _root_.BordismB.intervalFlip_outCollar (Manifold.halfLineMk 0, x)))
    (congrArg Set.range (funext fun x =>
      _root_.BordismB.intervalFlip_inCollar (Manifold.halfLineMk 0, x))), fun h => ?_, fun h => ?_⟩
  · have h1 := bordism_apply_inEnd h default
    rw [midpoint_longSegment_zero] at h1
    have h2 := ((toInf_eq_iff _ _).1 (congrFun (embed_comp_inEnd (5 / 2) (1 / 2)) default).symm).2
    have h3 : (5 / 2 : ℝ) = 1 / 2 := h2.symm.trans h1
    norm_num at h3
  · have h1 := bordism_apply_outEnd h default
    rw [midpoint_longSegment_last] at h1
    have h2 := ((toInf_eq_iff _ _).1 (congrFun (embed_comp_inEnd (1 / 2) (5 / 2)) default).symm).2
    have h3 : (1 / 2 : ℝ) = 5 / 2 := h2.symm.trans h1
    norm_num at h3

/-! #### The source and the target of the long segment -/

/-- The source of the long segment is the open unit segment. -/
theorem source_longSegment :
    face (op fun _ => SimplexCategory.δ 1 : op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)
      longSegment = segment := by
  rw [longSegment, face_segmentOf]
  exact congrArg segmentOf (IntSimplex.ext (funext fun j => funext fun s => by fin_cases j; rfl)
    (funext fun j => funext fun s => by fin_cases j; rfl))

/-- The target of the long segment is not the open unit segment: its interval is `[2, 3]`. -/
theorem target_longSegment_ne :
    face (op fun _ => SimplexCategory.δ 0 : op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)
      longSegment ≠ segment := by
  intro h
  have h2 := congrArg (fun p => PBordGamma.midpoint p (Fin.addNat 0 0) 0) h
  have h3 : ((2 : ℝ) + 3) / 2 = (0 + 1) / 2 := h2
  norm_num at h3

/-- In one direction, the source and the target of a vertex with two intervals embed the incoming
and the outgoing end of every bordism that is its part between the midpoints of its intervals. -/
theorem isEmbeddedClosedManifold_source_target {k : ℕ} {q : Cell k 0 (op fun _ => ⦋1⦌)}
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + 0) 0} (h : IsMidSlab q W J) :
    PBordGamma.IsEmbeddedClosedManifold (k := k)
        (face (op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌) q) M (J ∘ W.inEnd) ∧
      PBordGamma.IsEmbeddedClosedManifold (k := k)
        (face (op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌) q) N (J ∘ W.outEnd) :=
  ⟨isEmbeddedClosedManifold_map_inEnd h rfl _
      (fun _ hi => absurd (Subsingleton.elim (α := Fin 1) _ _) hi)
      (fun _ hi => absurd (Subsingleton.elim (α := Fin 1) _ _) hi) rfl,
    isEmbeddedClosedManifold_map_outEnd h rfl _
      (fun _ hi => absurd (Subsingleton.elim (α := Fin 1) _ _) hi)
      (fun _ hi => absurd (Subsingleton.elim (α := Fin 1) _ _) hi) rfl⟩

/-! #### The cup: the interval from the empty manifold to two points -/

/-- The cup, as an arrow of the space of `1`-dimensional bordisms: the arc of the parabola
`t = 1 / 2 + 2 v ^ 2` below the height `1` in the plane `ℝ^1 × ℝ^1`, with the two intervals
`[0, 1 / 4]` and `[3 / 4, 1]`. -/
noncomputable def cup : Cell 0 0 (op fun _ => ⦋1⦌) :=
  ⟨(fun _ => cupIntervals, fun _ => Total.toInf '' cupSet),
    ⟨1, fun _ => ⟨PBordSimplex.cup, rfl, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim β β') h⟩

/-- The midpoint of the first interval of the cup. -/
theorem midpoint_cup_zero : PBordGamma.midpoint cup (Fin.addNat 0 0) 0 = 1 / 8 := by
  change ((0 : ℝ) + 1 / 4) / 2 = 1 / 8
  norm_num

/-- The midpoint of the last interval of the cup. -/
theorem midpoint_cup_last : PBordGamma.midpoint cup (Fin.addNat 0 0) (Fin.last _) = 7 / 8 := by
  change ((3 / 4 : ℝ) + 1) / 2 = 7 / 8
  norm_num

/-- The two midpoints of the cup differ. -/
theorem midpoint_cup_ne :
    PBordGamma.midpoint cup (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint cup (Fin.addNat 0 0) (Fin.last _) := by
  rw [midpoint_cup_zero, midpoint_cup_last]
  norm_num

/-- The points of the cup: the points of the plane of the first coordinate of `ℝ^∞` and the
height that lie on the parabola below the height `1`. -/
theorem mem_total_cup (y : TotalInf (1 + 0) 0) :
    y ∈ PBordGamma.total cup 0 ↔
      y.2.1 (Fin.addNat 0 0) = 1 / 2 + 2 * y.1 0 ^ 2 ∧ y.2.1 (Fin.addNat 0 0) < 1 ∧
        ∀ i ≥ 1, y.1 i = 0 := by
  change y ∈ Total.toInf '' cupSet ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2, fun i hi => dif_neg (not_lt.2 hi)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(fun _ => y.1 0, y.2), ⟨h1, h2⟩, Prod.ext (funext fun i => ?_) rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    · exact (dif_neg (not_lt.2 hi)).trans (h3 i hi).symm

/-- Half the width of the cup at the height `7 / 8`. -/
noncomputable def halfWidth : ℝ := Real.sqrt 3 / 4

/-- The half width is positive. -/
theorem halfWidth_pos : 0 < halfWidth :=
  div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)

/-- The square of the half width. -/
theorem halfWidth_sq : halfWidth ^ 2 = 3 / 16 := by
  rw [halfWidth, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The arc of the parabola in the plane `ℝ^1 × ℝ^1`, run from its left end to its right end as
`t` runs from `0` to `1`. -/
noncomputable def arc (t : ℝ) : (Fin 1 → ℝ) × (Fin (1 + 0) → ℝ) :=
  (fun _ => halfWidth * (2 * t - 1), fun _ => 1 / 2 + 2 * (halfWidth * (2 * t - 1)) ^ 2)

/-- The arc is smooth. -/
theorem contDiff_arc : ContDiff ℝ ∞ arc :=
  (contDiff_pi.2 fun _ => by fun_prop).prodMk (contDiff_pi.2 fun _ => by fun_prop)

/-- The arc has no stationary point. -/
theorem deriv_arc_ne_zero (t : ℝ) : deriv arc t ≠ 0 := by
  have h : HasDerivAt arc (fun _ => halfWidth * 2,
      fun _ => 2 * (2 * (halfWidth * (2 * t - 1)) * (halfWidth * 2))) t := by
    have h1 : HasDerivAt (fun u : ℝ => halfWidth * (2 * u - 1)) (halfWidth * 2) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul halfWidth
    exact (hasDerivAt_pi.2 fun _ => h1).prodMk
      (hasDerivAt_pi.2 fun _ => by simpa using ((h1.pow 2).const_mul 2).const_add (1 / 2))
  rw [h.deriv]
  exact fun h => (mul_pos halfWidth_pos two_pos).ne' (congrFun (congrArg Prod.fst h) 0)

/-- The real coordinate of a point of the interval read as a bordism from the empty manifold to
two points. -/
def bentCoord (s : Unoriented.BordismB.interval.bendIn.carrier) : ℝ :=
  coord s

/-- The coordinate lies between `0` and `1`. -/
theorem bentCoord_mem (s : Unoriented.BordismB.interval.bendIn.carrier) :
    bentCoord s ∈ Set.Icc (0 : ℝ) 1 :=
  coord_mem s

/-- A point is determined by its coordinate. -/
theorem bentCoord_injective : Function.Injective bentCoord :=
  coord_injective

/-- Every number between `0` and `1` is the coordinate of a point. -/
theorem exists_bentCoord_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ s, bentCoord s = t :=
  exists_coord_eq ht

/-- The coordinate is smooth. -/
theorem contMDiff_bentCoord : ContMDiff (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) ∞ bentCoord :=
  contMDiff_coord

/-- The first of the two outgoing points is the end point `1`. -/
theorem bentCoord_outEnd_inl (x : Unoriented.BordismB.point.carrier) :
    bentCoord (Unoriented.BordismB.interval.bendIn.outEnd (Sum.inl x)) = 1 :=
  coord_outEnd x

/-- The second of the two outgoing points is the end point `0`. -/
theorem bentCoord_outEnd_inr (x : Unoriented.BordismB.point.carrier) :
    bentCoord (Unoriented.BordismB.interval.bendIn.outEnd (Sum.inr x)) = 0 :=
  coord_inEnd x

/-- The interval along the arc of the parabola in the plane `ℝ^1 × ℝ^1`. -/
noncomputable def bow (s : Unoriented.BordismB.interval.bendIn.carrier) :
    (Fin 1 → ℝ) × (Fin (1 + 0) → ℝ) :=
  arc (bentCoord s)

/-- The interval along the arc is smooth. -/
theorem contMDiff_bow :
    ContMDiff (𝓡∂ (0 + 1)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin (1 + 0) → ℝ)) ∞ bow :=
  contDiff_arc.contMDiff.comp contMDiff_bentCoord

/-- The interval along the arc is injective. -/
theorem injective_bow : Function.Injective bow := by
  intro s s' h
  have h2 := congrArg (fun y : (Fin 1 → ℝ) × (Fin (1 + 0) → ℝ) => y.1 0) h
  have h3 : halfWidth * (2 * bentCoord s - 1) = halfWidth * (2 * bentCoord s' - 1) := h2
  have h4 := mul_left_cancel₀ halfWidth_pos.ne' h3
  exact bentCoord_injective (by linarith)

/-- The interval along the arc has injective differentials. -/
theorem injective_mfderiv_bow (s : Unoriented.BordismB.interval.bendIn.carrier) :
    Function.Injective
      (mfderiv (𝓡∂ (0 + 1)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin (1 + 0) → ℝ)) bow s) :=
  Manifold.injective_mfderiv_comp_subtypeVal_Icc (γ := arc) s
    ((contDiff_arc.differentiable (by simp)) _) (deriv_arc_ne_zero _)

/-- The interval along the arc of the parabola in `ℝ^∞ × ℝ^1`. -/
noncomputable def bowInf (s : Unoriented.BordismB.interval.bendIn.carrier) : TotalInf (1 + 0) 0 :=
  Total.toInf ((bow s).1, (bow s).2, ExtSimplex.vertex 0)

/-- A point of `ℝ^∞ × ℝ^1` is the image of the point with coordinate `s` exactly when its first
coordinate in `ℝ^∞` is `halfWidth * (2 s - 1)`, its other coordinates in `ℝ^∞` vanish, and its
height is that of the parabola. -/
theorem bowInf_eq_iff (s : Unoriented.BordismB.interval.bendIn.carrier) (y : TotalInf (1 + 0) 0) :
    bowInf s = y ↔ y.1 0 = halfWidth * (2 * bentCoord s - 1) ∧ (∀ i ≥ 1, y.1 i = 0) ∧
      y.2.1 (Fin.addNat 0 0) = 1 / 2 + 2 * (halfWidth * (2 * bentCoord s - 1)) ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun i hi => dif_neg (not_lt.2 hi), rfl⟩
  · rintro ⟨h0, h1, h2⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h0.symm
      · exact (dif_neg (not_lt.2 hi)).trans (h1 i hi).symm
    · rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
      exact h2.symm

/-- The height of a point of the interval along the arc lies between `1 / 2` and `7 / 8`. -/
theorem bowInf_apply_last_mem (s : Unoriented.BordismB.interval.bendIn.carrier) :
    (bowInf s).2.1 (Fin.addNat 0 0) ∈ Set.Icc (1 / 2 : ℝ) (7 / 8) := by
  have h : (bowInf s).2.1 (Fin.addNat 0 0) =
      1 / 2 + 2 * (halfWidth * (2 * bentCoord s - 1)) ^ 2 := rfl
  have hc := bentCoord_mem s
  have h1 : (2 * bentCoord s - 1) ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have h2 : (halfWidth * (2 * bentCoord s - 1)) ^ 2 ≤ 3 / 16 := by
    rw [mul_pow, halfWidth_sq]
    nlinarith
  rw [h]
  constructor
  · nlinarith [sq_nonneg (halfWidth * (2 * bentCoord s - 1))]
  · linarith

/-- The interval, read as a bordism from the empty manifold to two points, is embedded along the
arc of the parabola as the part of the cup between the midpoints `1 / 8` and `7 / 8` of its two
intervals: nothing lies over the first midpoint, and the two end points lie over the last. -/
theorem isMidSlab_cup : IsMidSlab cup Unoriented.BordismB.interval.bendIn bowInf := by
  refine (isMidSlab_iff_exists midpoint_cup_zero midpoint_cup_last).2 ⟨by norm_num, 1, bow,
    contMDiff_bow, injective_bow, injective_mfderiv_bow, fun s => rfl, ?_, ?_, ?_⟩
  · ext y
    rw [Set.mem_inter_iff, mem_total_cup, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, rfl⟩
      have hm := bowInf_apply_last_mem s
      exact ⟨⟨rfl, by linarith [hm.2], fun i hi => dif_neg (not_lt.2 hi)⟩, by linarith [hm.1],
        hm.2⟩
    · rintro ⟨⟨h1, -, h3⟩, -, h5⟩
      have hsq : y.1 0 ^ 2 ≤ halfWidth ^ 2 := by
        rw [halfWidth_sq]
        linarith
      have habs := abs_le_of_sq_le_sq' hsq halfWidth_pos.le
      obtain ⟨s, hs⟩ := exists_bentCoord_eq (t := (y.1 0 / halfWidth + 1) / 2)
        ⟨by
          have := (le_div_iff₀ halfWidth_pos).2 (by linarith [habs.1] : -1 * halfWidth ≤ y.1 0)
          linarith, by
          have := (div_le_iff₀ halfWidth_pos).2 (by linarith [habs.2] : y.1 0 ≤ 1 * halfWidth)
          linarith⟩
      have hv : halfWidth * (2 * bentCoord s - 1) = y.1 0 := by
        rw [hs]
        field_simp [halfWidth_pos.ne']
        ring
      exact ⟨s, (bowInf_eq_iff s y).2 ⟨hv.symm, h3, by rw [hv]; exact h1⟩⟩
  · rw [Set.range_eq_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro y ⟨hy, hy'⟩
    rw [mem_total_cup] at hy
    rw [Set.mem_ofPred_eq] at hy'
    nlinarith [hy.1, sq_nonneg (y.1 0)]
  · ext y
    rw [Set.mem_inter_iff, mem_total_cup, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Function.comp_apply]
      obtain ⟨h0, h1, h2⟩ := (bowInf_eq_iff _ _).1
        (rfl : bowInf (Unoriented.BordismB.interval.bendIn.outEnd x) = _)
      have hsq : (2 * bentCoord (Unoriented.BordismB.interval.bendIn.outEnd x) - 1) ^ 2 = 1 := by
        obtain x | x := x
        · rw [bentCoord_outEnd_inl]
          norm_num
        · rw [bentCoord_outEnd_inr]
          norm_num
      have h3 : (bowInf (Unoriented.BordismB.interval.bendIn.outEnd x)).2.1 (Fin.addNat 0 0) =
          7 / 8 := by
        rw [h2, mul_pow, halfWidth_sq, hsq]
        norm_num
      exact ⟨⟨by rw [h2, h0], by rw [h3]; norm_num, h1⟩, h3⟩
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      have hsq : y.1 0 ^ 2 = halfWidth ^ 2 := by
        rw [halfWidth_sq]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hv | hv
      · refine ⟨Sum.inl default, (bowInf_eq_iff _ y).2 ⟨?_, h3, ?_⟩⟩
        · rw [bentCoord_outEnd_inl, hv]
          ring
        · rw [bentCoord_outEnd_inl, h1, hv]
          ring
      · refine ⟨Sum.inr default, (bowInf_eq_iff _ y).2 ⟨?_, h3, ?_⟩⟩
        · rw [bentCoord_outEnd_inr, hv]
          ring
        · rw [bentCoord_outEnd_inr, h1, hv]
          ring

/-- The interval, read as a bordism from the point to the point, is not embedded as the part of
the cup between its midpoints, whatever the map: nothing of the cup lies over the first
midpoint `1 / 8`, where the incoming end would have to lie. -/
theorem not_isMidSlab_cup_interval
    (J : Unoriented.BordismB.interval.carrier → TotalInf (1 + 0) 0) :
    ¬ IsMidSlab cup Unoriented.BordismB.interval J := by
  intro h
  have h1 := bordism_apply_inEnd h default
  rw [midpoint_cup_zero] at h1
  have h2 := (mem_total_cup _).1 (bordism_mem_total h (Unoriented.BordismB.interval.inEnd default))
  nlinarith [h2.1, sq_nonneg ((J (Unoriented.BordismB.interval.inEnd default)).1 0)]

/-- The source of the cup embeds the empty manifold, and its target two points: the two end points
of the interval along the arc are the fibre of the target over the midpoint `7 / 8` of its
interval. -/
theorem isEmbeddedClosedManifold_source_target_cup :
    PBordGamma.IsEmbeddedClosedManifold (k := 0)
        (face (op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌) cup)
        (Unoriented.BordismB.ClosedManifold.empty 0)
        (bowInf ∘ Unoriented.BordismB.interval.bendIn.inEnd) ∧
      PBordGamma.IsEmbeddedClosedManifold (k := 0)
        (face (op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌) cup)
        (Unoriented.BordismB.point.sum Unoriented.BordismB.point)
        (bowInf ∘ Unoriented.BordismB.interval.bendIn.outEnd) :=
  isEmbeddedClosedManifold_source_target isMidSlab_cup

/-! #### Structure maps that keep the first and the last interval -/

section KeepEnds

variable {k l : ℕ} {K K' : (Fin (1 + l) → SimplexCategory)ᵒᵖ} {u v : ℝ}
  {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
  {J : W.carrier → TotalInf (1 + l) 0}

/-- A simplicial structure map that keeps the first and the last interval in every direction
does not change the manifold of a vertex. -/
theorem total_map_of_keep (g : K ⟶ K') (q : Cell k l K)
    (h0 : ∀ i, (g.unop i).toOrderHom 0 = 0)
    (h1 : ∀ i, (g.unop i).toOrderHom (Fin.last _) = Fin.last _) :
    PBordGamma.total (face g q) 0 = PBordGamma.total q 0 := by
  ext y
  rw [mem_total_map]
  refine ⟨fun h => h.1, fun hy => ⟨hy, fun i => ?_⟩⟩
  have hbox := PBordGamma.total_subset_box q 0 y hy i
  constructor
  · change (PBordGamma.intervals q i).a ((g.unop i).toOrderHom 0) y.2.2 < y.2.1 i
    rw [h0 i]
    exact hbox.1
  · change y.2.1 i < (PBordGamma.intervals q i).b ((g.unop i).toOrderHom (Fin.last _)) y.2.2
    rw [h1 i]
    exact hbox.2

/-- The cutting points of a face are cutting points of the vertex. -/
theorem cutInterval_map_subset (g : K ⟶ K') (q : Cell k l K) (i : Fin (1 + l))
    (j : Fin ((K'.unop i).len + 1)) :
    PBordGamma.cutInterval (face g q) i j ⊆
      PBordGamma.cutInterval q i ((g.unop i).toOrderHom j) := fun _ ht =>
  ⟨ht.1, ((PBordGamma.intervals q i).a_mono _ _ (Fin.zero_le _) _).trans_lt ht.2.1,
    ht.2.2.trans_le ((PBordGamma.intervals q i).b_mono _ _ (Fin.le_last _) _)⟩

/-- The bordisms embedded in a face between two of its cutting points in the direction `i` are those
embedded there in the vertex, if the face keeps the first and the last interval in the other
directions: the intervals that are dropped in the direction `i` play no role. In particular the
composite arrow of a pair of composable arrows is embedded as the same bordism as the pair. -/
theorem isEmbeddedBordism_map_iff (g : K ⟶ K') (q : Cell k l K) {i : Fin (1 + l)}
    (h0 : ∀ i', i' ≠ i → (g.unop i').toOrderHom 0 = 0)
    (h1 : ∀ i', i' ≠ i → (g.unop i').toOrderHom (Fin.last _) = Fin.last _)
    {j j' : Fin ((K'.unop i).len + 1)} (hj : j ≤ j')
    (hu : u ∈ PBordGamma.cutInterval (face g q) i j)
    (hv : v ∈ PBordGamma.cutInterval (face g q) i j') :
    PBordGamma.IsEmbeddedBordism (face g q) i u v W J ↔
      PBordGamma.IsEmbeddedBordism q i u v W J := by
  have hS : ∀ S : Set (TotalInf (1 + l) 0), (∀ y ∈ S, u ≤ y.2.1 i ∧ y.2.1 i ≤ v) →
      PBordGamma.total (face g q) 0 ∩ S = PBordGamma.total q 0 ∩ S := fun S h => by
    refine Set.ext fun y => and_congr_left fun hy => (mem_total_map g q y).trans
      ⟨fun h => h.1, fun hq => ⟨hq, fun i' => ?_⟩⟩
    by_cases hi : i' = i
    · subst hi
      rw [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0)]
      exact ⟨hu.2.1.trans_le (h y hy).1, (h y hy).2.trans_lt hv.2.2⟩
    · have hbox := PBordGamma.total_subset_box q 0 y hq i'
      simp only [IntSimplex.reindex, h0 i' hi, h1 i' hi]
      exact hbox
  have hE : u < v → PBordGamma.total (face g q) 0 ∩ {y | u ≤ y.2.1 i ∧ y.2.1 i ≤ v} =
        PBordGamma.total q 0 ∩ {y | u ≤ y.2.1 i ∧ y.2.1 i ≤ v} ∧
      PBordGamma.total (face g q) 0 ∩ {y | y.2.1 i = u} =
        PBordGamma.total q 0 ∩ {y | y.2.1 i = u} ∧
      PBordGamma.total (face g q) 0 ∩ {y | y.2.1 i = v} =
        PBordGamma.total q 0 ∩ {y | y.2.1 i = v} := fun huv =>
    ⟨hS _ fun y hy => hy, hS _ fun y hy => ⟨hy.ge, hy.le.trans huv.le⟩,
      hS _ fun y hy => ⟨huv.le.trans hy.ge, hy.le⟩⟩
  unfold PBordGamma.IsEmbeddedBordism
  refine ⟨fun ⟨⟨huv, _⟩, h⟩ => ?_, fun ⟨⟨huv, _⟩, h⟩ => ?_⟩
  · rw [(hE huv).1, (hE huv).2.1, (hE huv).2.2] at h
    exact ⟨⟨huv, _, _, (g.unop i).toOrderHom.monotone hj, cutInterval_map_subset g q i j hu,
      cutInterval_map_subset g q i j' hv⟩, h⟩
  · rw [(hE huv).1, (hE huv).2.1, (hE huv).2.2]
    exact ⟨⟨huv, j, j', hj, hu, hv⟩, h⟩

/-- A simplicial structure map that keeps the first and the last interval in every direction does
not change the bordisms embedded between the midpoints of these intervals. -/
theorem isMidSlab_map_iff (g : K ⟶ K') (q : Cell k l K) (h0 : ∀ i, (g.unop i).toOrderHom 0 = 0)
    (h1 : ∀ i, (g.unop i).toOrderHom (Fin.last _) = Fin.last _) :
    IsMidSlab (face g q) W J ↔ IsMidSlab q W J := by
  refine (isEmbeddedBordism_map_iff g q (fun i _ => h0 i) (fun i _ => h1 i)
    (Fin.zero_le (Fin.last _)) (PBordGamma.midpoint_mem_cutInterval _)
    (PBordGamma.midpoint_mem_cutInterval _)).trans ?_
  rw [midpoint_map, midpoint_map, h0, h1]

/-- A simplicial structure map that keeps the first and the last interval in every direction
does not change the closed manifold that a vertex is. -/
theorem isEmbeddedClosedManifold_map_iff (g : K ⟶ K') (p : Cell k l K)
    (h0 : ∀ i, (g.unop i).toOrderHom 0 = 0)
    (h1 : ∀ i, (g.unop i).toOrderHom (Fin.last _) = Fin.last _)
    {j : M.carrier → TotalInf (1 + l) 0} :
    PBordGamma.IsEmbeddedClosedManifold (face g p) M j ↔
      PBordGamma.IsEmbeddedClosedManifold p M j := by
  have hm0 : PBordGamma.midpoint (face g p) (Fin.addNat 0 l) 0 =
        PBordGamma.midpoint p (Fin.addNat 0 l) 0 := by
    rw [midpoint_map, h0]
  unfold PBordGamma.IsEmbeddedClosedManifold
  rw [total_map_of_keep g p h0 h1, hm0]

end KeepEnds

/-! #### Abbreviations

The arrows and the triangles of the bordisms cut along one direction; the looped bordisms, their
arrows and the cells under their objects and arrows; the image of the empty bordism under a map of
`Γ`-objects and the functor that its looping induces on homotopy categories. The tests below are
stated with these names. -/

section Abbreviations

variable {k l : ℕ}

/-- The arrows of the bordisms cut along one direction: the vertices of their level `1`. -/
noncomputable abbrev Arrow (k : ℕ) : Type :=
  ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌

/-- The triangles of the bordisms cut along one direction: the vertices of their level `2`. -/
noncomputable abbrev Triangle (k : ℕ) : Type :=
  ((OneBord k).zeroSlice _⦋2⦌) _⦋0⦌

/-- The edge of a triangle that leaves out its vertex `i`. -/
noncomputable abbrev triangleEdge (t : Triangle k) (i : Fin 3) : Arrow k :=
  ((OneBord k).zeroSlice.δ i).app (op ⦋0⦌) t

/-- The object `x` is the vertex `i` of the triangle `t`. -/
abbrev IsVertex (t : Triangle k) (i : Fin 3) (x : (OneBord k).Obj) : Prop :=
  triangleVertex (OneBord k).zeroSlice t i = (OneBord k).objZero x

/-- The looped bordisms: the value at `⟨1⟩` of the `l`-fold looping of the `Γ`-object of
`(1 + k)`-dimensional bordisms cut along `1 + l` directions, at the empty bordism. -/
noncomputable abbrev Loop (k l : ℕ) : NUpleSimplicialSpace.{0} 1 :=
  LoopedBord k l

/-- The arrows of the looped bordisms: the vertices of its level `1`. -/
noncomputable abbrev LoopArrow (k l : ℕ) : Type :=
  ((Loop k l).zeroSlice _⦋1⦌) _⦋0⦌

/-- The cell under an object of the looped bordisms: a vertex of the level `(1, …, 1, 0)` of
the space of bordisms. -/
noncomputable abbrev objCell (x : (Loop k l).Obj) :
    (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj
      (op (NUpleSimplicialSpace.loopIndex l (zeroIndex 1)))) _⦋0⦌ :=
  LoopedBord.objCell x

/-- The cell under an arrow of the looped bordisms: a vertex of the level `(1, …, 1, 1)` of the
space of bordisms. -/
noncomputable abbrev arrowCell (e : LoopArrow k l) :
    (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj
      (op (NUpleSimplicialSpace.loopIndex l ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌ :=
  LoopedBord.arrowCell e

/-- The image of the empty bordism under a map `i` of `Γ`-objects from the bordisms. -/
noncomputable abbrev emptyImage {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + l)}
    (i : PBordGamma (1 + k) (1 + l) ⟶ B) : (B.obj (0 : ℕ)).Obj :=
  ((i.app (0 : ℕ)).app (op fun _ : Fin (1 + l) => ⦋0⦌)).app (op ⦋0⦌)
    (PBordGamma.empty (1 + k) (1 + l) 0)

/-- The functor that the `l`-fold looping of a map `i` of `Γ`-objects induces from the homotopy
category of the looped bordisms. -/
noncomputable abbrev loopedFunctor {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + l)}
    (i : PBordGamma (1 + k) (1 + l) ⟶ B) {b : (B.obj (0 : ℕ)).Obj} (hb : emptyImage i = b) :
    hoCat (Loop k l) ⥤ hoCat ((loopGamma l B b).obj (1 : ℕ)) :=
  hoCat.map ((loopGammaMap l i hb).app (1 : ℕ))

/-- The object `x` is the source of the arrow `e`. -/
abbrev IsSource {X : NUpleSimplicialSpace.{0} (0 + 1)} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (x : X.Obj) :
    Prop :=
  edgeSource _ e = NUpleSimplicialSpace.objZero _ x

/-- The object `x` is the target of the arrow `e`. -/
abbrev IsTarget {X : NUpleSimplicialSpace.{0} (0 + 1)} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (x : X.Obj) :
    Prop :=
  edgeTarget _ e = NUpleSimplicialSpace.objZero _ x

/-- The first and the last midpoint, in the last direction, of a vertex of a level of the space of
bordisms differ. -/
abbrev HasHeight {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ} (q : Cell k l K) : Prop :=
  PBordGamma.midpoint q (Fin.addNat 0 l) 0 ≠ PBordGamma.midpoint q (Fin.addNat 0 l) (Fin.last _)

/-- The vertices of the level `(1)` of the space of bordisms cut along one direction. -/
noncomputable abbrev LevelOne (k : ℕ) : Type :=
  Cell k 0 (op fun _ => ⦋1⦌)

/-- The source of a vertex of the level `(1)` of the space of bordisms cut along one direction:
its face over the first of its two intervals, an object. -/
noncomputable abbrev sourceVertex (q : LevelOne k) : (OneBord k).Obj :=
  (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).map
    (op fun _ => SimplexCategory.δ 1 :
      op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) q

/-- The target of a vertex of the level `(1)` of the space of bordisms cut along one direction:
its face over the second of its two intervals, an object. -/
noncomputable abbrev targetVertex (q : LevelOne k) : (OneBord k).Obj :=
  (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).map
    (op fun _ => SimplexCategory.δ 0 :
      op (fun _ : Fin (1 + 0) => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) q

end Abbreviations

/-! #### The source and the target of an arrow of the looped bordisms -/

/-- The source of an arrow of the looped bordisms embeds the incoming end of the bordism that is the
part of the arrow between its midpoints. -/
theorem isEmbeddedClosedManifold_of_edgeSource {k l : ℕ} {x : (Loop k l).Obj} {e : LoopArrow k l}
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + l) 0} (hs : IsSource e x) (h : IsMidSlab (arrowCell e) W J) :
    PBordGamma.IsEmbeddedClosedManifold (objCell x) M (J ∘ W.inEnd) :=
  isEmbeddedClosedManifold_inEnd h (total_source_inter_midpoint hs)

/-- The target of an arrow of the looped bordisms embeds the outgoing end of the bordism that is the
part of the arrow between its midpoints. -/
theorem isEmbeddedClosedManifold_of_edgeTarget {k l : ℕ} {x : (Loop k l).Obj} {e : LoopArrow k l}
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + l) 0} (ht : IsTarget e x) (h : IsMidSlab (arrowCell e) W J) :
    PBordGamma.IsEmbeddedClosedManifold (objCell x) N (J ∘ W.outEnd) :=
  isEmbeddedClosedManifold_outEnd h (total_target_inter_midpoint ht)

/-! #### Arrows of the space of bordisms cut along one direction -/

/-- The identification of the multi-index `(1)`, written as the simplex `⦋1⦌` put in front of
the empty multi-index, with the constant multi-index. -/
def consIndexMap : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ (fun _ : Fin (1 + 0) => ⦋1⦌) :=
  Fin.cases (𝟙 ⦋1⦌) fun j => j.elim0

/-- A vertex of the level `(1)` of the space of bordisms cut along one direction as an arrow
of that space. -/
noncomputable def toArrow {k : ℕ} (q : LevelOne k) : Arrow k :=
  (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).map consIndexMap.op).app (op ⦋0⦌) q

/-- A bordism is embedded between the midpoints of the arrow of a vertex of the level `(1)` exactly
when it is so embedded in that vertex. -/
theorem isMidSlab_toArrow_iff {k : ℕ} (q : LevelOne k)
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + 0) 0} :
    IsMidSlab (k := k) (l := 0) (toArrow q) W J ↔ IsMidSlab (k := k) (l := 0) q W J :=
  isMidSlab_map_iff (k := k) (l := 0) consIndexMap.op q
    (fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)
    (fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)

/-- The arrow of a vertex of the level `(1)` has the midpoints of the vertex. -/
theorem hasHeight_toArrow {k : ℕ} (q : LevelOne k)
    (hne : PBordGamma.midpoint q (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _)) : HasHeight (l := 0) (toArrow q) :=
  fun h => hne h

/-- Picking the vertex `0` of the rewritten multi-index `(1)` is picking the vertex `0` of the
constant multi-index. -/
theorem const_zero_comp_consIndexMap :
    (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0)) ≫ consIndexMap =
      toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫
        (fun _ => SimplexCategory.δ 1 : (fun _ : Fin (1 + 0) => ⦋0⦌) ⟶ fun _ => ⦋1⦌) := by
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  rfl

/-- Picking the vertex `1` of the rewritten multi-index `(1)` is picking the vertex `1` of the
constant multi-index. -/
theorem const_one_comp_consIndexMap :
    (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0)) ≫ consIndexMap =
      toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫
        (fun _ => SimplexCategory.δ 0 : (fun _ : Fin (1 + 0) => ⦋0⦌) ⟶ fun _ => ⦋1⦌) := by
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  rfl

/-- The source of the arrow of a vertex of the level `(1)` is the face of the vertex at its
first interval. -/
theorem edgeSource_toArrow {k : ℕ} (q : LevelOne k) : IsSource (toArrow q) (sourceVertex q) := by
  have h1 : edgeSource (OneBord k).zeroSlice (toArrow q) =
      ((OneBord k).map
        ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 (zeroIndex 0)) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 0)) ≫ consIndexMap).op).app (op ⦋0⦌) q := by
    rw [op_comp, Functor.map_comp]
    rfl
  have h2 : (OneBord k).objZero (sourceVertex q) =
      ((OneBord k).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫
          (fun _ => SimplexCategory.δ 1 : (fun _ : Fin (1 + 0) => ⦋0⦌) ⟶ fun _ => ⦋1⦌)).op).app
            (op ⦋0⦌) q := by
    rw [op_comp, Functor.map_comp]
    rfl
  exact h1.trans ((congrArg (fun f => ((OneBord k).map (Quiver.Hom.op f)).app (op ⦋0⦌) q)
    const_zero_comp_consIndexMap).trans h2.symm)

/-- The target of the arrow of a vertex of the level `(1)` is the face of the vertex at its
last interval. -/
theorem edgeTarget_toArrow {k : ℕ} (q : LevelOne k) : IsTarget (toArrow q) (targetVertex q) := by
  have h1 : edgeTarget (OneBord k).zeroSlice (toArrow q) =
      ((OneBord k).map
        ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 (zeroIndex 0)) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 0)) ≫ consIndexMap).op).app (op ⦋0⦌) q := by
    rw [op_comp, Functor.map_comp]
    rfl
  have h2 : (OneBord k).objZero (targetVertex q) =
      ((OneBord k).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫
          (fun _ => SimplexCategory.δ 0 : (fun _ : Fin (1 + 0) => ⦋0⦌) ⟶ fun _ => ⦋1⦌)).op).app
            (op ⦋0⦌) q := by
    rw [op_comp, Functor.map_comp]
    rfl
  exact h1.trans ((congrArg (fun f => ((OneBord k).map (Quiver.Hom.op f)).app (op ⦋0⦌) q)
    const_one_comp_consIndexMap).trans h2.symm)

/-- The naturality clause of the comparison functor applies to the interval: its embedding in
the long segment, regarded as an arrow, restricts on the incoming end to an embedding of the
point as the cell under the source of the arrow, the open unit segment. -/
theorem isEmbeddedClosedManifold_edgeSource_longSegment :
    IsSource (X := OneBord 0) (toArrow longSegment) segment ∧
      PBordGamma.IsEmbeddedClosedManifold (k := 0) (l := 0) segment
        Unoriented.BordismB.point (embed (1 / 2) (5 / 2) ∘ Unoriented.BordismB.interval.inEnd) := by
  have h : IsSource (X := OneBord 0) (toArrow longSegment) segment :=
    (edgeSource_toArrow longSegment).trans (congrArg _ source_longSegment)
  exact ⟨h, isEmbeddedClosedManifold_of_edgeSource (l := 0) h
    ((isMidSlab_toArrow_iff longSegment).2 isMidSlab_longSegment)⟩

/-! ### Functors that read off fibres and slabs -/

/-- The isomorphism of the bordism category given by a diffeomorphism: the class of its
cylinder. -/
noncomputable def diffeoIso {k : ℕ} {M N : Unoriented.BordismB.ClosedManifold k}
    (f : Diffeo M N) : M ≅ N where
  hom := Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo f)
  inv := Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo f.symm)
  hom_inv_id := Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f
  inv_hom_id := Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f.symm

/-- For every number `l` of looped directions a looped cell has empty boundary in those
directions, as a cell with empty faces and not only up to paths: no point of its manifold lies
over one of the outer intervals there. -/
theorem hasEmptyBoundary_toCell (k l : ℕ) (K : Fin 1 → SimplexCategory)
    (x : ((Loop k l).obj (op K)) _⦋0⦌) :
    HasEmptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)) (1 : ℕ) _ _
      ((NUpleSimplicialSpace.iteratedLooping.toCell l ((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ))
        (gammaBase (PBordGamma (1 + k) (1 + l)) (PBordGamma.empty (1 + k) (1 + l) 0) (1 : ℕ))
        K).app (op ⦋0⦌) x) := by
  let incl := (emptyBoundaryIncl (n := 1) l (PBordGamma (1 + k) (1 + l))).app (1 : ℕ)
  let x₀ := gammaBase (emptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)))
    (emptyBoundaryObj l _ (PBordGamma.empty (1 + k) (1 + l) 0)) (1 : ℕ)
  obtain ⟨z, rfl⟩ := (NUpleSimplicialSpace.bijective_iteratedLoopingMap_app (n := 1) l incl
    (fun M => PBordGamma.isComponentwiseMono_emptyBoundaryIncl (n := 1) (1 + k) (1 : ℕ) M)
    (isFull_emptyBoundaryIncl (n := 1) _ (1 : ℕ)) (x' := x₀) rfl K ⦋0⦌).2 x
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (NUpleSimplicialSpace.iteratedLoopingMap_app_comp_toCell (n := 1) l incl (x := x₀) rfl K)
    (op ⦋0⦌)) z
  refine Eq.subst (motive := HasEmptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)) (1 : ℕ) _ _)
    h.symm ?_
  exact ((((NUpleSimplicialSpace.iteratedLooping.toCell l
    ((emptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l))).obj (1 : ℕ)) x₀ K).app (op ⦋0⦌)) z).2)

/-- In every number of loopings the fibre under an object over the midpoint of its first
interval in the last direction is compact, so the slab classes are classes of compact bordisms
of closed manifolds for every `l`. -/
theorem isCompact_midpointFibre (k l : ℕ) (x : (LoopedBord k l).Obj) :
    IsCompact (PBordGamma.total (LoopedBord.objCell x) 0 ∩
      {y | y.2.1 (Fin.addNat 0 l) =
        PBordGamma.midpoint (LoopedBord.objCell x) (Fin.addNat 0 l) 0}) :=
  LoopedBord.isCompact_midpointFibre x

/-- In every number of loopings the part of a cell under an arrow between two cutting points is
compact, so a slab class is the class of a compact bordism for every `l`. -/
theorem isCompact_slab (k l : ℕ) (a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌) {u v : ℝ}
    {j j' : Fin _} (hu : u ∈ PBordGamma.cutInterval (LoopedBord.arrowCell a) (Fin.addNat 0 l) j)
    (hv : v ∈ PBordGamma.cutInterval (LoopedBord.arrowCell a) (Fin.addNat 0 l) j') :
    IsCompact (PBordGamma.total (LoopedBord.arrowCell a) 0 ∩
      {y | u ≤ y.2.1 (Fin.addNat 0 l) ∧ y.2.1 (Fin.addNat 0 l) ≤ v}) :=
  LoopedBord.isCompact_slab a hu hv

section Midpoint

variable {k : ℕ} {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}

/-- A functor that reads off fibres and slabs sends an object to the manifold in it: every
closed manifold embedded as the fibre of `x` has a chosen diffeomorphism with the value at `x`,
and these carry every bordism embedded in an arrow between two different midpoints to the value at
that arrow. -/
theorem exists_diffeomorph_family (h : IsMidpointFibreFunctor k F) :
    ∃ Φ : ∀ (M : Unoriented.BordismB.ClosedManifold k) (x : (OneBord k).Obj)
        (i : M.carrier → TotalInf 1 0),
        PBordGamma.IsEmbeddedClosedManifold (l := 0) x M i → Diffeo M (F.obj (hoCat.mk x)),
      ∀ (M N : Unoriented.BordismB.ClosedManifold k) (W : Unoriented.BordismB M N)
        (x x' : (OneBord k).Obj) (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x')
        (J : W.carrier → TotalInf 1 0)
        (hM : PBordGamma.IsEmbeddedClosedManifold (l := 0) x M (J ∘ W.inEnd))
        (hN : PBordGamma.IsEmbeddedClosedManifold (l := 0) x' N (J ∘ W.outEnd)),
        HasHeight (l := 0) e → IsMidSlab (l := 0) e W J →
          bordismClass W ≫
              (diffeoIso (Φ N x' (J ∘ W.outEnd) hN)).hom =
            (diffeoIso (Φ M x (J ∘ W.inEnd) hM)).hom ≫
              F.map (hoCat.homOfEdge e hs ht) := by
  obtain ⟨j, hj, hslab⟩ := h.exists_slab
  choose Φ hΦ using fun (M : Unoriented.BordismB.ClosedManifold k) (x : (OneBord k).Obj)
    (i : M.carrier → TotalInf 1 0)
    (hi : PBordGamma.IsEmbeddedClosedManifold (l := 0) x M i) => exists_diffeomorph hi (hj x)
  refine ⟨Φ, fun M N W x x' e hs ht J hM hN he hJ => ?_⟩
  obtain ⟨V, K, hK, hin, hout, hFV⟩ := (hslab x x' e hs ht).1 he
  rw [hFV]
  refine (Unoriented.BordismB.Hom.mk_comp_ofDiffeo W (Φ N x' _ hN)).trans
    (((hJ.relabelOut (Φ N x' _ hN)).mk_eq (hK.relabelIn (Φ M x _ hM)) ?_ ?_).trans
    (Unoriented.BordismB.Hom.ofDiffeo_comp_mk V (Φ M x _ hM)).symm)
  · funext a
    exact ((hΦ M x _ hM a).symm.trans (congrFun hin _).symm :)
  · funext b
    change J (W.outEnd ((Φ N x' _ hN).symm b)) = K (V.outEnd b)
    refine ((hΦ N x' _ hN _).symm.trans ?_ :)
    rw [Diffeomorph.apply_symm_apply]
    exact (congrFun hout b).symm

/-- A closed manifold embedded as the fibre of an object is isomorphic to the value there. -/
theorem nonempty_iso_of_isEmbeddedClosedManifold (h : IsMidpointFibreFunctor k F)
    {M : Unoriented.BordismB.ClosedManifold k} {x : (OneBord k).Obj}
    {i : M.carrier → TotalInf 1 0}
    (hx : PBordGamma.IsEmbeddedClosedManifold (l := 0) x M i) :
    Nonempty (M ≅ F.obj (hoCat.mk x)) := by
  obtain ⟨Φ, -⟩ := exists_diffeomorph_family h
  exact ⟨diffeoIso (Φ M x i hx)⟩

/-- The value at an object is diffeomorphic to every closed manifold embedded as its fibre, so it
has points exactly when that manifold has. -/
theorem nonempty_iff_of_isEmbeddedClosedManifold (h : IsMidpointFibreFunctor k F)
    {M : Unoriented.BordismB.ClosedManifold k} {x : (OneBord k).Obj}
    {i : M.carrier → TotalInf 1 0}
    (hx : PBordGamma.IsEmbeddedClosedManifold (l := 0) x M i) :
    Nonempty (F.obj (hoCat.mk x)).carrier ↔ Nonempty M.carrier := by
  obtain ⟨Φ, -⟩ := exists_diffeomorph_family h
  exact ⟨fun ⟨a⟩ => ⟨(Φ M x i hx).symm a⟩, fun ⟨a⟩ => ⟨Φ M x i hx a⟩⟩

/-- The value at an arrow is, up to diffeomorphisms of the ends, the class of any bordism embedded
between its midpoints. -/
theorem exists_mk_comp_eq (h : IsMidpointFibreFunctor k F)
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N)
    {x x' : (OneBord k).Obj} (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x')
    {J : W.carrier → TotalInf 1 0}
    (hJ : IsMidSlab (l := 0) e W J) (hne : HasHeight (l := 0) e) :
    ∃ (f : Diffeo M (F.obj (hoCat.mk x))) (g : Diffeo N (F.obj (hoCat.mk x'))),
      bordismClass W ≫ (diffeoIso g).hom =
        (diffeoIso f).hom ≫ F.map (hoCat.homOfEdge e hs ht) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_family h
  exact ⟨_, _, hΦ M N W x x' e hs ht J (isEmbeddedClosedManifold_of_edgeSource (l := 0) hs hJ)
    (isEmbeddedClosedManifold_of_edgeTarget (l := 0) ht hJ) hne hJ⟩

end Midpoint

/-- The object at the start of a vertex of the space of arrows is its source, that at its end its
target, and every other way of naming them gives the same objects. -/
theorem isSource_source_isTarget_target {k : ℕ} (e : Arrow k) :
    IsSource e (OneBord.source e) ∧ IsTarget e (OneBord.target e) ∧
      ∀ x, IsSource e x → OneBord.source e = x :=
  ⟨(OneBord.objZero_endObj _).symm, (OneBord.objZero_endObj _).symm,
    fun x hs => (congrArg OneBord.endObj hs).trans (OneBord.endObj_objZero x)⟩

/-- Constraining every vertex is constraining every vertex between two named objects. -/
theorem isMidpointFibreFunctor_iff {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k} :
    IsMidpointFibreFunctor k F ↔
      ∃ j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0,
        (∀ x, PBordGamma.IsEmbeddedClosedManifold (l := 0) x (F.obj (hoCat.mk x)) (j x)) ∧
        ∀ (x x' : (OneBord k).Obj) (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x'),
          OneBord.IsSlabClass e (j x) (j x') (F.map (hoCat.homOfEdge e hs ht)) :=
  ⟨IsMidpointFibreFunctor.exists_slab, fun ⟨j, hj, h⟩ => ⟨j, hj, fun a => h _ _ a _ _⟩⟩

/-- Being constrained at every vertex constrains the other representatives of morphisms: an element
of a space of arrows, with any paths at its ends, that is equivalent to a vertex goes to the class
of the slab of that vertex. -/
theorem exists_isSlabClass_homMk {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (h : IsMidpointFibreFunctor k F) :
    ∃ j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0,
      ∀ (x x' : (OneBord k).Obj) (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x')
        (b : ((OneBord k).homSpace x x').Obj),
        IsEquivalentObj ((OneBord k).homSpace x x') b (hoCat.edgeArrow _ e hs ht) →
          OneBord.IsSlabClass e (j x) (j x') (F.map (hoCat.homMk b)) := by
  obtain ⟨j, -, hslab⟩ := h.exists_slab
  refine ⟨j, fun x x' e hs ht b hb => ?_⟩
  rw [hoCat.homMk_eq_of_isEquivalentObj hb, ← hoCat.homOfEdge_eq_homMk]
  exact hslab x x' e hs ht

/-- It constrains composites too: the long edge of a triangle goes to the composite of the slabs of
the short ones. -/
theorem exists_isSlabClass_comp {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (h : IsMidpointFibreFunctor k F) :
    ∃ j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0,
      ∀ {x y z : (OneBord k).Obj} (t : Triangle k), IsVertex t 0 x → IsVertex t 1 y →
        IsVertex t 2 z → ∃ (f : F.obj (hoCat.mk x) ⟶ F.obj (hoCat.mk y))
          (g : F.obj (hoCat.mk y) ⟶ F.obj (hoCat.mk z)),
          OneBord.IsSlabClass (triangleEdge t 2) (j x) (j y) f ∧
          OneBord.IsSlabClass (triangleEdge t 0) (j y) (j z) g ∧
          OneBord.IsSlabClass (triangleEdge t 1) (j x) (j z) (f ≫ g) := by
  obtain ⟨j, -, hslab⟩ := h.exists_slab
  refine ⟨j, fun {x y z} t hx hy hz => ⟨_, _,
    hslab x y _ ((edgeSource_δ _ t 2).trans hx) ((edgeTarget_δ _ t 2).trans hy),
    hslab y z _ ((edgeSource_δ _ t 0).trans hy) ((edgeTarget_δ _ t 0).trans hz), ?_⟩⟩
  rw [← F.map_comp, hoCat.homOfEdge_comp_of_triangle (OneBord k) t hx hy hz]
  exact hslab x z _ _ _

/-- What is asked of an arrow whose two midpoints coincide follows from functoriality: the arrow is
degenerate, so every functor sends it to the identity of the manifold at its one end. -/
theorem exists_eq_eqToHom_of_midpoint_eq {k : ℕ}
    (F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k)
    (j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0)
    {x x' : (OneBord k).Obj} (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x')
    (he : PBordGamma.midpoint e 0 0 = PBordGamma.midpoint e 0 (Fin.last _)) :
    ∃ h : F.obj (hoCat.mk x) = F.obj (hoCat.mk x'),
      j x ≍ j x' ∧ F.map (hoCat.homOfEdge e hs ht) = eqToHom h := by
  obtain ⟨rfl, hf⟩ := LoopedBord.exists_eq_eqToHom_of_midpoint_eq hs ht he
  exact ⟨rfl, HEq.rfl, (congrArg F.map hf).trans (eqToHom_map F _)⟩

/-- The value at the arrow of a vertex of the level `(1)` is, up to diffeomorphisms of the ends, the
class of any bordism embedded as that vertex. -/
theorem exists_mk_comp_toArrow_eq {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (h : IsMidpointFibreFunctor k F) {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Unoriented.BordismB M N) (q : LevelOne k) {J : W.carrier → TotalInf (1 + 0) 0}
    (hJ : IsMidSlab (k := k) q W J)
    (hne : PBordGamma.midpoint q (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _)) :
    ∃ (f : Diffeo M (F.obj (hoCat.mk (sourceVertex q))))
      (g : Diffeo N (F.obj (hoCat.mk (targetVertex q)))),
      bordismClass W ≫ (diffeoIso g).hom =
        (diffeoIso f).hom ≫
          F.map (hoCat.homOfEdge (toArrow q) (edgeSource_toArrow q) (edgeTarget_toArrow q)) :=
  exists_mk_comp_eq h W (toArrow q) (edgeSource_toArrow q) (edgeTarget_toArrow q)
    ((isMidSlab_toArrow_iff q).2 hJ) (hasHeight_toArrow q hne)

section MidpointDimensionOne

open MonoidalCategory

variable {F : hoCat (OneBord 0) ⥤ Unoriented.BordismB.ClosedManifold 0}

/-- The open unit segment goes to a point: its value has exactly one point. -/
theorem nonempty_unique_obj_segment (h : IsMidpointFibreFunctor 0 F) :
    Nonempty (Unique (F.obj (hoCat.mk (segment : (OneBord 0).Obj))).carrier) := by
  obtain ⟨Φ, -⟩ := exists_diffeomorph_family h
  exact ⟨(Φ Unoriented.BordismB.point segment _ isEmbeddedClosedManifold_point).toEquiv.symm.unique⟩

/-- The empty bordism goes to the empty manifold. -/
theorem isEmpty_obj_empty (h : IsMidpointFibreFunctor 0 F) :
    IsEmpty (F.obj (hoCat.mk (PBordGamma.empty (1 + 0) 1 1 : (OneBord 0).Obj))).carrier := by
  obtain ⟨Φ, -⟩ := exists_diffeomorph_family h
  exact ⟨fun a => isEmptyElim
    ((Φ _ (PBordGamma.empty (1 + 0) 1 1) _ (isEmbeddedClosedManifold_empty 0 0)).symm a)⟩

/-- No constant functor reads off fibres and slabs: the open unit segment must go to a point and
the empty bordism to the empty manifold. -/
theorem not_isMidpointFibreFunctor_const (X : Unoriented.BordismB.ClosedManifold 0) :
    ¬ IsMidpointFibreFunctor 0 ((Functor.const (hoCat (OneBord 0))).obj X) := by
  intro h
  obtain ⟨u⟩ := nonempty_unique_obj_segment h
  exact (isEmpty_obj_empty h).false u.default

/-- The long segment goes to an isomorphism: it is the interval, the identity of the point. -/
theorem isIso_map_longSegment (h : IsMidpointFibreFunctor 0 F) :
    IsIso (F.map (hoCat.homOfEdge (toArrow longSegment) (edgeSource_toArrow longSegment)
      (edgeTarget_toArrow longSegment))) := by
  obtain ⟨f, g, hfg⟩ := exists_mk_comp_toArrow_eq h Unoriented.BordismB.interval longSegment
    isMidSlab_longSegment midpoint_longSegment_ne
  rw [show bordismClass Unoriented.BordismB.interval = 𝟙 Unoriented.BordismB.point from
    Unoriented.BordismB.Hom.mk_eq_mk Unoriented.BordismB.interval_equiv_cylinder,
    Category.id_comp] at hfg
  exact (Iso.eq_inv_comp _).2 hfg.symm ▸ inferInstance

/-- The cup goes to the coevaluation of the point, from the empty manifold to two points, up to
the identifications of the ends. -/
theorem exists_coevaluation_comp_eq (h : IsMidpointFibreFunctor 0 F) :
    ∃ (α : 𝟙_ (Unoriented.BordismB.ClosedManifold 0) ≅ F.obj (hoCat.mk (sourceVertex cup)))
      (β : Unoriented.BordismB.point ⊗ Unoriented.BordismB.point ≅
        F.obj (hoCat.mk (targetVertex cup))),
      η_ Unoriented.BordismB.point Unoriented.BordismB.point ≫ β.hom =
        α.hom ≫ F.map
          (hoCat.homOfEdge (toArrow cup) (edgeSource_toArrow cup) (edgeTarget_toArrow cup)) := by
  obtain ⟨f, g, hfg⟩ :=
    exists_mk_comp_toArrow_eq h Unoriented.BordismB.coelbow cup isMidSlab_cup
      midpoint_cup_ne
  rw [← Unoriented.BordismB.mk_coelbow_eq_coevaluation]
  exact ⟨diffeoIso f, diffeoIso g, hfg⟩

end MidpointDimensionOne

open MonoidalCategory in
/-- Disjoint unions go to disjoint unions: if the fibre of `z` is the disjoint union of manifolds
that are the fibres of `x` and `x'`, the value at `z` is the product of the values at `x` and
`x'`. -/
theorem nonempty_iso_tensor_of_fibre_sum {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (h : IsMidpointFibreFunctor k F) {M N : Unoriented.BordismB.ClosedManifold k}
    {x x' z : (OneBord k).Obj} {i : M.carrier → TotalInf 1 0}
    {i' : N.carrier → TotalInf 1 0} {J : (M ⊗ N).carrier → TotalInf 1 0}
    (hM : PBordGamma.IsEmbeddedClosedManifold (l := 0) x M i)
    (hN : PBordGamma.IsEmbeddedClosedManifold (l := 0) x' N i')
    (hz : PBordGamma.IsEmbeddedClosedManifold (l := 0) z (M ⊗ N) J) :
    Nonempty (F.obj (hoCat.mk z) ≅ F.obj (hoCat.mk x) ⊗ F.obj (hoCat.mk x')) := by
  obtain ⟨α⟩ := nonempty_iso_of_isEmbeddedClosedManifold h hM
  obtain ⟨β⟩ := nonempty_iso_of_isEmbeddedClosedManifold h hN
  obtain ⟨γ⟩ := nonempty_iso_of_isEmbeddedClosedManifold h hz
  exact ⟨γ.symm ≪≫ (α ⊗ᵢ β)⟩

/-! ### The functor induced on a target -/

section Induced

variable {k l : ℕ} {C : Type*} [Category C] {H : hoCat (Loop k l) ⥤ C}
  {E E' : Unoriented.BordismB.ClosedManifold k ⥤ C}

/-- If reading off fibres and slabs, followed by `E`, is a functor `H` out of the bordisms cut along
one direction, then `E` sends closed manifolds and bordisms to their embedded copies, as seen by
`H`: it undoes reading off fibres and slabs. -/
theorem sendsToEmbeddedCopies_of_fibres {H : hoCat (OneBord k) ⥤ C}
    (h : FactorsThroughFibres k E H) : SendsToEmbeddedCopies k 0 E H := by
  obtain ⟨F, hF, ⟨α⟩⟩ := h
  exact hF.sendsToEmbeddedCopies α

/-- Sending to embedded copies passes along natural isomorphisms. -/
theorem sendsToEmbeddedCopies_of_iso (h : SendsToEmbeddedCopies k l E H) (φ : E ≅ E') :
    SendsToEmbeddedCopies k l E' H := by
  obtain ⟨η, hη⟩ := h
  refine ⟨fun M x j hx => (φ.app M).symm ≪≫ η M x j hx,
    fun M N f x x' e hs ht j j' hM hN hf => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← hη M N f x x' e hs ht j j' hM hN hf]
  exact φ.inv.naturality_assoc _ _

/-- A closed manifold goes to an object isomorphic to the image of any object of the looped
bordisms whose cell it is embedded as. -/
theorem nonempty_iso_obj (h : SendsToEmbeddedCopies k l E H)
    {M : Unoriented.BordismB.ClosedManifold k} {x : (Loop k l).Obj}
    {j : M.carrier → TotalInf (1 + l) 0}
    (hx : PBordGamma.IsEmbeddedClosedManifold (objCell x) M j) :
    Nonempty (E.obj M ≅ H.obj (hoCat.mk x)) := by
  obtain ⟨η, -⟩ := h
  exact ⟨η M x j hx⟩

/-- The class of a bordism goes to the image of the class of any arrow between different midpoints
whose cell the bordism is embedded as, up to isomorphisms of the ends. -/
theorem exists_map_eq (h : SendsToEmbeddedCopies k l E H)
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N)
    {x x' : (Loop k l).Obj} (e : LoopArrow k l) (hs : IsSource e x) (ht : IsTarget e x')
    {J : W.carrier → TotalInf (1 + l) 0}
    (hJ : IsMidSlab (arrowCell e) W J) (hne : HasHeight (arrowCell e)) :
    ∃ (γ : E.obj M ≅ H.obj (hoCat.mk x))
      (δ : E.obj N ≅ H.obj (hoCat.mk x')),
      E.map (Unoriented.BordismB.Hom.mk W) = γ.hom ≫
        H.map (hoCat.homOfEdge e hs ht) ≫ δ.inv := by
  obtain ⟨η, h2⟩ := h
  have hM := isEmbeddedClosedManifold_of_edgeSource hs hJ
  have hN := isEmbeddedClosedManifold_of_edgeTarget ht hJ
  refine ⟨η M x _ hM, η N x' _ hN, ?_⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h2 M N _ x x' e hs ht _ _ hM hN (LoopedBord.hasSlabClass_of_isEmbeddedBordism hne hJ)

/-- An arrow as whose cell a bordism in the class of the identity is embedded goes to an
isomorphism. -/
theorem isIso_map_of_mk_eq_id (h : SendsToEmbeddedCopies k l E H)
    {M : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M M)
    (hW : (Unoriented.BordismB.Hom.mk W : M ⟶ M) = 𝟙 M)
    {x x' : (Loop k l).Obj} (e : LoopArrow k l) (hs : IsSource e x) (ht : IsTarget e x')
    {J : W.carrier → TotalInf (1 + l) 0}
    (hJ : IsMidSlab (arrowCell e) W J) (hne : HasHeight (arrowCell e)) :
    IsIso (H.map (hoCat.homOfEdge e hs ht)) := by
  obtain ⟨γ, δ, heq⟩ := exists_map_eq h W e hs ht hJ hne
  rw [hW, E.map_id] at heq
  have : H.map (hoCat.homOfEdge e hs ht) = γ.inv ≫ δ.hom := by
    rw [← cancel_mono δ.inv, ← cancel_epi γ.hom, ← heq]
    simp
  rw [this]
  infer_instance

/-- The morphism `f` is the class of a bordism that is embedded as the cell under an arrow of
the looped bordisms from `x` to `x'`, by an embedding that restricts to `j` and to `j'` on its
two ends. -/
def IsClassOfEmbedded {k l : ℕ} {M N : Unoriented.BordismB.ClosedManifold k} (f : M ⟶ N)
    (x x' : (Loop k l).Obj) (j : M.carrier → TotalInf (1 + l) 0)
    (j' : N.carrier → TotalInf (1 + l) 0) : Prop :=
  ∃ (W : Unoriented.BordismB M N) (e : LoopArrow k l) (_ : IsSource e x) (_ : IsTarget e x')
    (J : W.carrier → TotalInf (1 + l) 0),
    Unoriented.BordismB.Hom.mk W = f ∧ IsMidSlab (arrowCell e) W J ∧
      J ∘ W.inEnd = j ∧ J ∘ W.outEnd = j' ∧ HasHeight (arrowCell e)

/-- A class `G` of embedded copies of closed manifolds represents the bordism category: every
member `G M x j` embeds `M` as the cell under `x`; every closed manifold has a copy in the
class; any two copies of one manifold in the class are followed by a common third copy, each
through an embedded bordism in the class of the identity; and every morphism is the class of a
bordism embedded between two copies in the class. An arrow runs from an earlier copy to a later
one, so a single copy of each manifold does not suffice. -/
def IsRepresentingClass {k l : ℕ} (G : ∀ M : Unoriented.BordismB.ClosedManifold k,
    (Loop k l).Obj → (M.carrier → TotalInf (1 + l) 0) → Prop) : Prop :=
  (∀ M x j, G M x j → PBordGamma.IsEmbeddedClosedManifold (objCell x) M j) ∧
  (∀ M, ∃ x j, G M x j) ∧
  (∀ M x j x' j', G M x j → G M x' j' →
    ∃ y i, IsClassOfEmbedded (𝟙 M) x y j i ∧ IsClassOfEmbedded (𝟙 M) x' y j' i) ∧
  ∀ (M N : Unoriented.BordismB.ClosedManifold k) (f : M ⟶ N),
    ∃ x j x' j', G M x j ∧ G N x' j' ∧ IsClassOfEmbedded f x x' j j'

/-- A functor that sends to embedded copies is unique up to natural isomorphism, as soon as some
class of embedded copies of closed manifolds represents the bordism category. -/
theorem nonempty_iso (h : SendsToEmbeddedCopies k l E H) (h' : SendsToEmbeddedCopies k l E' H)
    {G : ∀ M : Unoriented.BordismB.ClosedManifold k, (Loop k l).Obj →
      (M.carrier → TotalInf (1 + l) 0) → Prop} (hG : IsRepresentingClass G) :
    Nonempty (E ≅ E') := by
  obtain ⟨η, h2⟩ := h
  obtain ⟨η', h2'⟩ := h'
  obtain ⟨hemb, hex, hcospan, hmor⟩ := hG
  -- the two families of isomorphisms are carried along every embedded bordism
  have key : ∀ (M N : Unoriented.BordismB.ClosedManifold k) (f : M ⟶ N) (x x' : (Loop k l).Obj)
      (j : M.carrier → TotalInf (1 + l) 0) (j' : N.carrier → TotalInf (1 + l) 0)
      (hj : PBordGamma.IsEmbeddedClosedManifold (objCell x) M j)
      (hj' : PBordGamma.IsEmbeddedClosedManifold (objCell x') N j'),
      IsClassOfEmbedded f x x' j j' →
      E.map f ≫ (η N x' j' hj').hom ≫ (η' N x' j' hj').inv =
        (η M x j hj).hom ≫ (η' M x j hj).inv ≫ E'.map f := by
    intro M N f x x' j j' hj hj' hf
    obtain ⟨W, e, hs, ht, J, rfl, hJ, rfl, rfl, hne⟩ := hf
    have hf := LoopedBord.hasSlabClass_of_isEmbeddedBordism hne hJ
    have e1 := h2 M N _ x x' e hs ht _ _ hj hj' hf
    have e2 := h2' M N _ x x' e hs ht _ _ hj hj' hf
    rw [← Category.assoc, e1, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, e2, Iso.inv_hom_id_assoc]
  -- so their comparison does not depend on the copy
  have indep : ∀ (M : Unoriented.BordismB.ClosedManifold k) (x x' : (Loop k l).Obj)
      (j j' : M.carrier → TotalInf (1 + l) 0) (hx : G M x j) (hx' : G M x' j'),
      (η M x j (hemb M x j hx)).hom ≫ (η' M x j (hemb M x j hx)).inv =
        (η M x' j' (hemb M x' j' hx')).hom ≫ (η' M x' j' (hemb M x' j' hx')).inv := by
    intro M x x' j j' hx hx'
    obtain ⟨y, i₀, hy, hy'⟩ := hcospan M x j x' j' hx hx'
    have hyemb : PBordGamma.IsEmbeddedClosedManifold (objCell y) M i₀ := by
      obtain ⟨W, e, hs, ht, J, -, hJ, -, hi, -⟩ := hy
      rw [← hi]
      exact isEmbeddedClosedManifold_of_edgeTarget ht hJ
    have k1 := key M M (𝟙 M) x y j i₀ (hemb M x j hx) hyemb hy
    have k2 := key M M (𝟙 M) x' y j' i₀ (hemb M x' j' hx') hyemb hy'
    rw [E.map_id, E'.map_id, Category.id_comp, Category.comp_id] at k1 k2
    exact k1.symm.trans k2
  choose x j hx using hex
  refine ⟨NatIso.ofComponents (fun M => η M (x M) (j M) (hemb M _ _ (hx M)) ≪≫
    (η' M (x M) (j M) (hemb M _ _ (hx M))).symm) ?_⟩
  intro M N f
  obtain ⟨x₁, j₁, x₂, j₂, hG₁, hG₂, hf⟩ := hmor M N f
  have k := key M N f x₁ x₂ j₁ j₂ (hemb M _ _ hG₁) (hemb N _ _ hG₂) hf
  change E.map f ≫ (η N _ _ _).hom ≫ (η' N _ _ _).inv =
    ((η M _ _ _).hom ≫ (η' M _ _ _).inv) ≫ E'.map f
  rw [indep M (x M) x₁ (j M) j₁ (hx M) hG₁, indep N (x N) x₂ (j N) j₂ (hx N) hG₂, k,
    Category.assoc]

end Induced

/-- The equivalence with the bordism category sends closed manifolds and bordisms to the images of
their embedded copies. -/
theorem sendsToEmbeddedCopies_of_isBordismEquivalence {k : ℕ} {A : BordGamma (1 + k) (1 + 0)}
    {a : (A.obj.obj (0 : ℕ)).Obj} {ha : emptyImage A.incl = a}
    {E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}
    (h : IsBordismEquivalence A ha E) : SendsToEmbeddedCopies k 0 E (loopedFunctor A.incl ha) :=
  sendsToEmbeddedCopies_of_fibres h.2

section EquivalenceDimensionOne

open MonoidalCategory

variable {A : BordGamma (1 + 0) (1 + 0)} {a : (A.obj.obj (0 : ℕ)).Obj}
  {ha : emptyImage A.incl = a}
  {E : Unoriented.BordismB.ClosedManifold 0 ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}

/-- The point goes to the image of the open unit segment and the empty manifold to that of the
empty bordism. -/
theorem nonempty_iso_point (h : IsBordismEquivalence A ha E) :
    Nonempty (E.obj Unoriented.BordismB.point ≅
        (loopedFunctor A.incl ha).obj (hoCat.mk (segment : (Loop 0 0).Obj))) ∧
      Nonempty (E.obj (Unoriented.BordismB.ClosedManifold.empty 0) ≅
        (loopedFunctor A.incl ha).obj
          (hoCat.mk (PBordGamma.empty (1 + 0) (1 + 0) 1 : (Loop 0 0).Obj))) := by
  have h2 := sendsToEmbeddedCopies_of_isBordismEquivalence h
  exact ⟨nonempty_iso_obj h2 (x := segment) isEmbeddedClosedManifold_point,
    nonempty_iso_obj h2 (x := PBordGamma.empty (1 + 0) (1 + 0) 1)
      (isEmbeddedClosedManifold_empty 0 0)⟩

/-- The image of the long segment in the bordism category is an isomorphism. -/
theorem isIso_map_homOfEdge_longSegment (h : IsBordismEquivalence A ha E) :
    IsIso ((loopedFunctor A.incl ha).map
      (hoCat.homOfEdge (toArrow longSegment) (edgeSource_toArrow longSegment)
        (edgeTarget_toArrow longSegment))) := by
  exact isIso_map_of_mk_eq_id (sendsToEmbeddedCopies_of_isBordismEquivalence h)
    Unoriented.BordismB.interval
    (Unoriented.BordismB.Hom.mk_eq_mk Unoriented.BordismB.interval_equiv_cylinder)
    (toArrow longSegment) (edgeSource_toArrow longSegment) (edgeTarget_toArrow longSegment)
    ((isMidSlab_toArrow_iff longSegment).2 isMidSlab_longSegment)
    (hasHeight_toArrow longSegment midpoint_longSegment_ne)

/-- The coevaluation of the point goes to the image of the cup, up to isomorphisms of the two
ends. -/
theorem exists_map_coevaluation_eq (h : IsBordismEquivalence A ha E) :
    ∃ (α : E.obj (𝟙_ (Unoriented.BordismB.ClosedManifold 0)) ≅
        (loopedFunctor A.incl ha).obj (hoCat.mk (sourceVertex cup)))
      (β : E.obj (Unoriented.BordismB.point ⊗ Unoriented.BordismB.point) ≅
        (loopedFunctor A.incl ha).obj (hoCat.mk (targetVertex cup))),
      E.map (η_ Unoriented.BordismB.point Unoriented.BordismB.point) = α.hom ≫
        (loopedFunctor A.incl ha).map
          (hoCat.homOfEdge (toArrow cup) (edgeSource_toArrow cup) (edgeTarget_toArrow cup)) ≫
            β.inv := by
  rw [← Unoriented.BordismB.mk_coelbow_eq_coevaluation]
  exact exists_map_eq (sendsToEmbeddedCopies_of_isBordismEquivalence h)
    Unoriented.BordismB.coelbow (toArrow cup) (edgeSource_toArrow cup) (edgeTarget_toArrow cup)
    ((isMidSlab_toArrow_iff cup).2 isMidSlab_cup)
    (hasHeight_toArrow cup midpoint_cup_ne)

end EquivalenceDimensionOne

/-! ### Curves in surfaces cut along one direction: the circle in a tube -/

/-- The product of a closed bounded submanifold `S` of `ℝ^r` with the open box spanned by
intervals `I` is a `0`-simplex of the space of bordisms embedded in `ℝ^r × ℝ^d`, with the
intervals `I`: the constant bordism on `S`, of the dimension of `S` plus the number of box
directions, cut transversally at every height. -/
theorem exists_prod_box {r m d : ℕ} {k : Fin d → ℕ} (I : ∀ i : Fin d, IntSimplex (k i) 0)
    {S : Set (Fin r → ℝ)} (hS : IsSubmanifold m S) (hc : IsClosed S)
    (hb : Bornology.IsBounded S) :
    ∃ σ : PBordSimplex r (m + d) d k 0, σ.I = I ∧ σ.M = {x | x.1 ∈ S ∧ x.2 ∈ boxFamily I} := by
  let W : Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
    {y | ∀ i, (I i).a 0 (ExtSimplex.vertex 0) < y.2 i ∧
      y.2 i < (I i).b (Fin.last (k i)) (ExtSimplex.vertex 0)}
  have hW : IsOpen W := by
    have : W = ⋂ i : Fin d, ({y | (I i).a 0 (ExtSimplex.vertex 0) < y.2 i ∧
          y.2 i < (I i).b (Fin.last (k i)) (ExtSimplex.vertex 0)} :
        Set ((Fin r → ℝ) × (Fin d → ℝ))) := by
      ext y
      simp [W]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    have hi : Continuous fun y : (Fin r → ℝ) × (Fin d → ℝ) => y.2 i :=
      (continuous_apply i).comp continuous_snd
    exact (isOpen_lt continuous_const hi).inter (isOpen_lt hi continuous_const)
  let L : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.fst ℝ _ _
  have hloc : ∀ y ∈ L ⁻¹' S ∩ W, ∃ (c : ℕ) (F : (Fin r → ℝ) → Fin c → ℝ),
      c + (m + d) = Module.finrank ℝ ((Fin r → ℝ) × (Fin d → ℝ)) ∧ ContDiff ℝ ∞ F ∧
      IsLocalEquation (L ⁻¹' S ∩ W) y (F ∘ L) := by
    intro y hy
    obtain ⟨c, F, hcm, hF⟩ := hS y.1 hy.1
    refine ⟨c, F, ?_, hF.1, (hF.comp_linear L fun z => ?_).inter_open hW hy.2⟩
    · rw [Module.finrank_fin_fun] at hcm
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    · obtain ⟨e, he⟩ := hF.2.1 z
      exact ⟨(e, 0), he⟩
  have hclosed : ∀ y ∈ closure (L ⁻¹' S ∩ W), y ∈ W → y ∈ L ⁻¹' S ∩ W := by
    intro y hy hyW
    refine ⟨?_, hyW⟩
    have h1 : y ∈ closure (L ⁻¹' S) := closure_mono Set.inter_subset_left hy
    exact (hc.preimage L.continuous).closure_subset h1
  have hsub : IsSubmanifold (m + d) (L ⁻¹' S ∩ W) := by
    intro y hy
    obtain ⟨c, F, hcm, -, hF⟩ := hloc y hy
    exact ⟨c, F ∘ L, hcm, hF⟩
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_of_isSubmanifold (n := m + d) I (L ⁻¹' S ∩ W)
    (fun y hy => hy.2) (hb.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.1)) hclosed hsub
    (by
      intro i j y hy _ _
      obtain ⟨c, F, hcm, hFs, hF⟩ := hloc y hy
      refine ⟨hy, c, F ∘ L, hcm, hF, fun _ _ => trivial, fun w _ =>
        ⟨(0, fun j => if h : i ≤ j then w ⟨j, h⟩ else 0), ?_, ?_⟩⟩
      · rw [fderiv_comp_linear hFs L y]
        exact (fderiv ℝ F (L y)).map_zero
      · funext j
        show (if h : i ≤ j.1 then w ⟨j.1, h⟩ else 0) = w j
        rw [dif_pos j.2])
  refine ⟨σ, hI, hM.trans ?_⟩
  ext x
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [ExtSimplex.eq_vertex_zero x.2.2]

/-- The unit circle of the plane. -/
def unitCircle : Set (Fin 2 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 = 1}

/-- The unit circle of the plane is a submanifold of dimension one. -/
theorem isSubmanifold_unitCircle : IsSubmanifold 1 unitCircle := by
  intro v hv
  refine ⟨1, circleEquation, by simp, contDiff_circleEquation,
    surjective_fderiv_circleEquation hv, Set.univ, isOpen_univ, trivial, ?_⟩
  ext w
  simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff,
    circleEquation_eq_zero_iff]
  rfl

/-- The unit circle of the plane is closed. -/
theorem isClosed_unitCircle : IsClosed unitCircle :=
  isClosed_eq (by fun_prop) continuous_const

/-- The unit circle of the plane is bounded. -/
theorem isBounded_unitCircle : Bornology.IsBounded unitCircle := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun v hv => ?_
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · show -1 ≤ v 0 ∧ v 0 ≤ 1
    constructor <;> nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 0 + 1), sq_nonneg (v 1)]
  · show -1 ≤ v 1 ∧ v 1 ≤ 1
    constructor <;> nlinarith [sq_nonneg (v 1 - 1), sq_nonneg (v 1 + 1), sq_nonneg (v 0)]

/-- The tube over the unit circle with the intervals `I`, as a vertex of a level of the space of
`2`-dimensional bordisms cut along one direction: the product, in `ℝ^2 × ℝ^1`, of the unit
circle with the open segment spanned by the intervals. -/
noncomputable def tubeVertex {k₀ : ℕ} (I : IntSimplex k₀ 0) : Cell 1 0 (op fun _ => ⦋k₀⦌) :=
  ⟨(fun _ => I, fun _ => Total.toInf '' ({x |
      x.1 ∈ unitCircle ∧ x.2 ∈ boxFamily (k := fun _ => k₀) fun _ => I} :
      Set (Total 2 (1 + 0) 0))),
    ⟨2, fun _ => by
      obtain ⟨σ, hI, hM⟩ := exists_prod_box (k := fun _ : Fin (1 + 0) => k₀)
        (fun _ => I) isSubmanifold_unitCircle isClosed_unitCircle isBounded_unitCircle
      exact ⟨σ, hI, by rw [hM]⟩⟩,
    fun β β' h => absurd (Subsingleton.elim β β') h⟩

/-- The midpoints of the intervals of the tube. -/
theorem midpoint_tubeVertex {k₀ : ℕ} (I : IntSimplex k₀ 0) (j : Fin (k₀ + 1)) :
    PBordGamma.midpoint (tubeVertex I) (Fin.addNat 0 0) j =
      (I.a j (ExtSimplex.vertex 0) + I.b j (ExtSimplex.vertex 0)) / 2 :=
  rfl

/-- The points of the tube: the points of `ℝ^∞ × ℝ^1` whose first two coordinates lie on the
unit circle, whose other coordinates in `ℝ^∞` vanish, and whose height lies in the open segment
spanned by the intervals. -/
theorem mem_total_tubeVertex {k₀ : ℕ} (I : IntSimplex k₀ 0) (y : TotalInf (1 + 0) 0) :
    y ∈ PBordGamma.total (tubeVertex I) 0 ↔
      y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧
        I.a 0 y.2.2 < y.2.1 (Fin.addNat 0 0) ∧
          y.2.1 (Fin.addNat 0 0) < I.b (Fin.last k₀) y.2.2 := by
  change y ∈ Total.toInf '' ({x |
      x.1 ∈ unitCircle ∧ x.2 ∈ boxFamily (k := fun _ => k₀) fun _ => I} :
      Set (Total 2 (1 + 0) 0)) ↔ _
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨hx1, fun i hi => dif_neg (not_lt.2 hi), (mem_boxFamily_one I x.2).1 hx2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(![y.1 0, y.1 1], y.2), ⟨h1, (mem_boxFamily_one I y.2).2 h3⟩,
      Prod.ext (funext fun i => ?_) rfl⟩
    rcases i with _ | _ | i
    · rfl
    · rfl
    · have hi : ¬ i + 1 + 1 < 2 := by omega
      have hge : i + 1 + 1 ≥ 2 := by omega
      rw [h2 (i + 1 + 1) hge]
      show extendZero 2 ![y.1 0, y.1 1] (i + 1 + 1) = 0
      unfold extendZero
      exact dif_neg hi

/-- The linear map `z ↦ ((re z, im z), 0)` from the complex plane to `ℝ^2 × ℝ^1`. -/
noncomputable def planeMap : ℂ →L[ℝ] (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ) :=
  (ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]).prod 0

/-- The value of the map of the complex plane. -/
theorem planeMap_apply (z : ℂ) : planeMap z = (![z.re, z.im], 0) := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

/-- The map of the complex plane is injective. -/
theorem injective_planeMap : Function.Injective planeMap := by
  intro z w h
  rw [planeMap_apply, planeMap_apply] at h
  exact Complex.ext (congrFun (congrArg Prod.fst h) 0) (congrFun (congrArg Prod.fst h) 1)

/-- The linear map `t ↦ (0, t)` from the line to `ℝ^2 × ℝ^1`. -/
noncomputable def heightMap : ℝ →L[ℝ] (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ) :=
  (0 : ℝ →L[ℝ] Fin 2 → ℝ).prod (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)

/-- The value of the map of the line. -/
theorem heightMap_apply (t : ℝ) : heightMap t = (0, fun _ => t) :=
  rfl

/-- A point of `ℝ^∞ × ℝ^1` is the image of a point `u` of `ℝ^2 × ℝ^1` exactly when its first two
coordinates in `ℝ^∞` are those of `u`, the others vanish, and its height is that of `u`. -/
theorem toInf_plane_eq_iff (u : (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) (y : TotalInf (1 + 0) 0) :
    Total.toInf (u.1, u.2, ExtSimplex.vertex 0) = y ↔
      y.1 0 = u.1 0 ∧ y.1 1 = u.1 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧
        y.2.1 (Fin.addNat 0 0) = u.2 (Fin.addNat 0 0) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, fun i hi => dif_neg (not_lt.2 hi), rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    · rcases i with _ | _ | i
      · exact h0.symm
      · exact h1.symm
      · have hi : ¬ i + 1 + 1 < 2 := by omega
        have hge : i + 1 + 1 ≥ 2 := by omega
        rw [h2 (i + 1 + 1) hge]
        show extendZero 2 u.1 (i + 1 + 1) = 0
        unfold extendZero
        exact dif_neg hi
    · rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
      exact h3.symm

/-- The embedding of the circle in `ℝ^2 × ℝ^1` as the unit circle at the height `0`. -/
noncomputable def hoop (z : Circle) : (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ) :=
  planeMap (z : ℂ)

/-- The embedding of the circle at the height `0` is smooth. -/
theorem contMDiff_hoop :
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) ∞ hoop :=
  planeMap.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The embedding of the circle at the height `0` is injective. -/
theorem injective_hoop : Function.Injective hoop := fun _ _ h =>
  Subtype.ext (injective_planeMap h)

/-- The embedding of the circle at the height `0` has injective differentials. -/
theorem injective_mfderiv_hoop (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) hoop z) := by
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z :=
    (Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) hoop z =
      planeMap.comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    (planeMap.hasMFDerivAt.comp z hc.hasMFDerivAt).mfderiv
  rw [hd]
  exact injective_planeMap.comp (injective_mfderiv_circle_coe z)

/-- The circle in `ℝ^∞ × ℝ^1`: the unit circle of the plane of the first two coordinates of
`ℝ^∞`, at the height `0`. -/
noncomputable def hoopInf (z : Circle) : TotalInf (1 + 0) 0 :=
  Total.toInf ((hoop z).1, (hoop z).2, ExtSimplex.vertex 0)

/-- A complex number of norm one, as a point of the circle. -/
theorem exists_circle_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ z : Circle, (z : ℂ).re = a ∧ (z : ℂ).im = b := by
  have hz : (⟨a, b⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  exact ⟨(Subtype.mk (⟨a, b⟩ : ℂ) hz : Circle), rfl, rfl⟩

/-- The real and the imaginary part of a point of the circle lie on the unit circle. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

/-- The tube over the unit circle with the interval `[-1, 1]`, an object of the space of
surfaces cut along one direction. -/
noncomputable def tube : Cell 1 0 (op fun _ => ⦋0⦌) :=
  tubeVertex (IntSimplex.const 0 0 (-1) 1 (by norm_num))

/-- The points of the tube. -/
theorem mem_total_tube (y : TotalInf (1 + 0) 0) :
    y ∈ PBordGamma.total tube 0 ↔
      y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧
        -1 < y.2.1 (Fin.addNat 0 0) ∧ y.2.1 (Fin.addNat 0 0) < 1 :=
  mem_total_tubeVertex _ y

/-- The midpoint of the interval of the tube. -/
theorem midpoint_tube : PBordGamma.midpoint tube (Fin.addNat 0 0) 0 = 0 := by
  change ((-1 : ℝ) + 1) / 2 = 0
  norm_num

/-- The circle is embedded as the fibre of the tube over the height `0`, the midpoint of its
interval: a closed curve is an object of the space of surfaces cut along one direction. -/
theorem isEmbeddedClosedManifold_circle :
    PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) tube BordismB.circle.forget hoopInf := by
  refine ⟨2, hoop, contMDiff_hoop, injective_hoop, injective_mfderiv_hoop, fun z => rfl, ?_⟩
  ext y
  rw [Set.mem_inter_iff, mem_total_tube, Set.mem_ofPred_eq, midpoint_tube]
  constructor
  · rintro ⟨(z : Circle), rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := (toInf_plane_eq_iff (hoop z) (hoopInf z)).1 rfl
    have h3' : (hoopInf z).2.1 (Fin.addNat 0 0) = 0 := h3
    have h0' : (hoopInf z).1 0 = (z : ℂ).re := h0
    have h1' : (hoopInf z).1 1 = (z : ℂ).im := h1
    refine ⟨⟨?_, h2, ?_, ?_⟩, h3'⟩
    · rw [h0', h1']
      exact circle_re_sq_add_im_sq z
    · rw [h3']
      norm_num
    · rw [h3']
      norm_num
  · rintro ⟨⟨h1, h2, -, -⟩, h3⟩
    obtain ⟨z, hre, him⟩ := exists_circle_eq h1
    exact ⟨z, (toInf_plane_eq_iff (hoop z) y).2 ⟨hre.symm, him.symm, h2, h3⟩⟩

/-- A closed curve that is embedded as the fibre of the tube is connected: it is homeomorphic
to the circle. -/
theorem connectedSpace_of_isEmbeddedClosedManifold_tube
    {M : Unoriented.BordismB.ClosedManifold 1} {j : M.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) tube M j) :
    ConnectedSpace M.carrier := by
  obtain ⟨e⟩ := nonempty_homeomorph isEmbeddedClosedManifold_circle h
  have : ConnectedSpace BordismB.circle.forget.carrier := inferInstanceAs (ConnectedSpace Circle)
  exact e.surjective.connectedSpace e.continuous

/-- Two circles are not embedded as the fibre of the tube, whatever the map. -/
theorem not_isEmbeddedClosedManifold_two_circles
    (j : (BordismB.circle.forget.sum BordismB.circle.forget).carrier → TotalInf (1 + 0) 0) :
    ¬ PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) tube
      (BordismB.circle.forget.sum BordismB.circle.forget) j := by
  intro h
  have : PreconnectedSpace (Circle ⊕ Circle) :=
    (connectedSpace_of_isEmbeddedClosedManifold_tube h).toPreconnectedSpace
  have hcl : IsClopen (Set.range (Sum.inl : Circle → Circle ⊕ Circle)) := isClopen_range_inl
  rcases isClopen_iff.1 hcl with h0 | h1
  · exact Set.notMem_empty _ (h0 ▸ Set.mem_range_self (1 : Circle))
  · obtain ⟨z, hz⟩ := (h1 ▸ Set.mem_univ (Sum.inr (1 : Circle)) :
      (Sum.inr (1 : Circle) : Circle ⊕ Circle) ∈ Set.range (Sum.inl : Circle → Circle ⊕ Circle))
    exact Sum.inl_ne_inr hz

/-- The unit circle at the height `1 / 2` is not the fibre of the tube over the midpoint of its
interval. -/
theorem not_isEmbeddedClosedManifold_circle_half :
    ¬ PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) tube BordismB.circle.forget
      (fun z : Circle => Total.toInf ((hoop z).1, fun _ => 1 / 2, ExtSimplex.vertex 0)) := by
  intro h
  have h1 := apply_last h (1 : Circle)
  rw [midpoint_tube] at h1
  have h2 : (1 / 2 : ℝ) = 0 := h1
  norm_num at h2

/-! #### A smooth bijection of the circle with a critical point is no embedding -/

/-- The curve `t ↦ exp (i (t - sin t))` on the circle: it runs once around the circle in time
`2 π`, and stops for an instant at time `0`. -/
noncomputable def slowCurve (t : ℝ) : Circle :=
  Circle.exp (t - Real.sin t)

/-- The slowed curve is periodic. -/
theorem periodic_slowCurve : Function.Periodic slowCurve (2 * Real.pi) := by
  intro t
  unfold slowCurve
  rw [Real.sin_add_two_pi, show t + 2 * Real.pi - Real.sin t = t - Real.sin t + 2 * Real.pi by ring]
  exact Circle.periodic_exp _

/-- The slowed curve is smooth. -/
theorem contMDiff_slowCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ slowCurve :=
  contMDiff_circleExp.comp (contDiff_id.sub Real.contDiff_sin).contMDiff

/-- The velocity of the slowed curve vanishes at time `0`. -/
theorem mfderiv_slowCurve_zero : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) slowCurve 0 = 0 := by
  have hg : HasDerivAt (fun t : ℝ => t - Real.sin t) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_sin 0)
    rwa [Real.cos_zero, sub_self] at h
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - Real.sin t) 0 :=
    hg.differentiableAt.mdifferentiableAt
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ((fun t : ℝ => t - Real.sin t) 0) :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) slowCurve 0 =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ((fun t : ℝ => t - Real.sin t) 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - Real.sin t) 0) :=
    mfderiv_comp 0 he hg'
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - Real.sin t) 0 = 0 := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
    rfl
  rw [h1, h2]
  exact ContinuousLinearMap.comp_zero _

/-- The angle `t - sin t` is strictly increasing. -/
theorem strictMono_sub_sin : StrictMono fun t : ℝ => t - Real.sin t := by
  intro a b hab
  have h1 : Real.sin b - Real.sin a = 2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) :=
    Real.sin_sub_sin b a
  have h2 : abs (Real.sin ((b - a) / 2)) < abs ((b - a) / 2) :=
    Real.abs_sin_lt_abs (by linarith)
  have h3 : abs ((b - a) / 2) = (b - a) / 2 := abs_of_pos (by linarith)
  have h4 : abs (Real.cos ((b + a) / 2)) ≤ 1 := Real.abs_cos_le_one _
  have h5 : Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) ≤
      abs (Real.sin ((b - a) / 2)) * abs (Real.cos ((b + a) / 2)) := by
    rw [← abs_mul]
    exact le_abs_self _
  have h6 : abs (Real.sin ((b - a) / 2)) * abs (Real.cos ((b + a) / 2)) ≤
      abs (Real.sin ((b - a) / 2)) :=
    mul_le_of_le_one_right (abs_nonneg _) h4
  show a - Real.sin a < b - Real.sin b
  nlinarith

/-- The slowed curve takes equal values only at times that differ by a multiple of `2 π`. -/
theorem slowCurve_eq_imp (s t : ℝ) (h : slowCurve s = slowCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  refine ⟨m, ?_⟩
  have h1 : (fun t : ℝ => t - Real.sin t) s =
      (fun t : ℝ => t - Real.sin t) (t + m * (2 * Real.pi)) := by
    show s - Real.sin s = t + m * (2 * Real.pi) - Real.sin (t + m * (2 * Real.pi))
    rw [Real.sin_add_int_mul_two_pi]
    linarith
  have h2 := strictMono_sub_sin.injective h1
  linarith

/-- The slowed curve passes through every point of the circle. -/
theorem surjective_slowCurve : Function.Surjective slowCurve := by
  intro w
  have hc : Continuous fun t : ℝ => t - Real.sin t := by fun_prop
  have htop : Filter.Tendsto (fun t : ℝ => t - Real.sin t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => by simp only [id]; linarith [Real.sin_le_one t])
      (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id)
  have hbot : Filter.Tendsto (fun t : ℝ => t - Real.sin t) Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_mono (fun t => by simp only [id]; linarith [Real.neg_one_le_sin t])
      (Filter.tendsto_atBot_add_const_right _ 1 Filter.tendsto_id)
  obtain ⟨t, ht⟩ := hc.surjective htop hbot (Complex.arg w)
  refine ⟨t, ?_⟩
  show Circle.exp (t - Real.sin t) = w
  have ht' : t - Real.sin t = Complex.arg w := ht
  rw [ht', Circle.exp_arg]

/-- The map `exp (i t) ↦ exp (i (t - sin t))` of the circle to itself. -/
noncomputable def slowCircle : Circle → Circle :=
  Manifold.circleDescent slowCurve

/-- The slowed map of the circle, along `t ↦ exp (i t)`, is the slowed curve. -/
theorem slowCircle_exp (t : ℝ) : slowCircle (Circle.exp t) = slowCurve t :=
  Manifold.circleDescent_exp periodic_slowCurve t

/-- The slowed map of the circle is smooth. -/
theorem contMDiff_slowCircle : ContMDiff (𝓡 1) (𝓡 1) ∞ slowCircle :=
  Manifold.contMDiff_circleDescent contMDiff_slowCurve periodic_slowCurve

/-- The slowed map of the circle is a bijection. -/
theorem bijective_slowCircle : Function.Bijective slowCircle := by
  refine ⟨Manifold.injective_circleDescent slowCurve_eq_imp, fun w => ?_⟩
  obtain ⟨t, ht⟩ := surjective_slowCurve w
  exact ⟨Circle.exp t, (slowCircle_exp t).trans ht⟩

/-- The circle, re-parametrised by the smooth bijection `exp (i t) ↦ exp (i (t - sin t))`, is a
smooth injective map into `ℝ^2 × ℝ^1` whose image in `ℝ^∞ × ℝ^1` is the fibre of the tube over
the midpoint of its interval. -/
theorem slowCircle_smooth_injective_range :
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) ∞ (hoop ∘ slowCircle) ∧
      Function.Injective (hoop ∘ slowCircle) ∧
      Set.range (hoopInf ∘ slowCircle) = PBordGamma.total tube 0 ∩
        {y | y.2.1 (Fin.addNat 0 0) = PBordGamma.midpoint tube (Fin.addNat 0 0) 0} := by
  refine ⟨contMDiff_hoop.comp contMDiff_slowCircle,
    injective_hoop.comp bijective_slowCircle.1, ?_⟩
  obtain ⟨r, j₀, -, -, -, -, hr⟩ := isEmbeddedClosedManifold_circle
  rw [Set.range_comp, Set.range_eq_univ.2 bijective_slowCircle.2, Set.image_univ]
  exact hr

/-- Yet the re-parametrised circle is not embedded as the fibre of the tube: the differential of
the re-parametrisation vanishes at the point `1`, and an embedded closed manifold is
determined up to a diffeomorphism that commutes with the embeddings. -/
theorem not_isEmbeddedClosedManifold_slowCircle :
    ¬ PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) tube BordismB.circle.forget
      (hoopInf ∘ slowCircle) := by
  intro h
  obtain ⟨(e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle), he⟩ :=
    exists_diffeomorph h isEmbeddedClosedManifold_circle
  have hinj : Function.Injective hoopInf := injective isEmbeddedClosedManifold_circle
  have hes : ∀ x : Circle, e x = slowCircle x := fun x => hinj (he x)
  have h1 : Function.Injective (mfderiv (𝓡 1) (𝓡 1) e (Circle.exp 0)) := by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe e (by simp)]
    exact ContinuousLinearEquiv.injective _
  have h2 := Manifold.mfderiv_comp_circleExp_ne_zero (e := e) (t := 0)
    (e.contMDiff.mdifferentiableAt (by simp)) h1
  apply h2
  have h3 : (e : Circle → Circle) ∘ Circle.exp = slowCurve :=
    funext fun t => (hes (Circle.exp t)).trans (slowCircle_exp t)
  rw [h3]
  exact mfderiv_slowCurve_zero

/-! #### The cylinder over the circle in a longer tube -/

/-- The embedding of the product `[0, 1] × S¹` in `ℝ^2 × ℝ^1` as the standard cylinder: the
point `(s, z)` goes to the point `(re z, im z)` of the unit circle at the height `s`. -/
noncomputable def wall (p : Set.Icc (0 : ℝ) 1 × Circle) : (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ) :=
  planeMap (p.2 : ℂ) + heightMap (p.1 : ℝ)

/-- The value of the embedding of the product. -/
theorem wall_apply (p : Set.Icc (0 : ℝ) 1 × Circle) :
    wall p = (![(p.2 : ℂ).re, (p.2 : ℂ).im], fun _ => (p.1 : ℝ)) := by
  rw [wall, planeMap_apply, heightMap_apply]
  exact Prod.ext (add_zero _) (zero_add _)

/-- The embedding of the product is smooth. -/
theorem contMDiff_wall :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) ∞ wall :=
  ((planeMap.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe).comp contMDiff_snd).add
    ((heightMap.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc).comp contMDiff_fst)

/-- The embedding of the product is injective. -/
theorem injective_wall : Function.Injective wall := by
  intro p q h
  rw [wall_apply, wall_apply] at h
  have h0 := congrFun (congrArg Prod.fst h) 0
  have h1 := congrFun (congrArg Prod.fst h) 1
  have h2 := congrFun (congrArg Prod.snd h) (Fin.addNat 0 0)
  exact Prod.ext (Subtype.ext h2) (Subtype.ext (Complex.ext h0 h1))

/-- The embedding of the product has injective differentials. -/
theorem injective_mfderiv_wall (p : Set.Icc (0 : ℝ) 1 × Circle) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) wall p) := by
  have hc : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2) :=
    ((Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) p.1
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) p.1) :=
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hsnd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1)
      (Prod.snd : Set.Icc (0 : ℝ) 1 × Circle → Circle) p
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡 1) p.2)) :=
    hasMFDerivAt_snd p
  have hfst : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 1)
      (Prod.fst : Set.Icc (0 : ℝ) 1 × Circle → Set.Icc (0 : ℝ) 1) p
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡 1) p.2)) :=
    hasMFDerivAt_fst p
  have h1 := (planeMap.hasMFDerivAt.comp p.2 hc).comp p hsnd
  have h2 := (heightMap.hasMFDerivAt.comp p.1 hv).comp p hfst
  have hd := (h1.add h2).mfderiv
  have hw : wall = ((planeMap ∘ fun z : Circle => (z : ℂ)) ∘ Prod.snd) +
      ((heightMap ∘ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ∘ Prod.fst) := rfl
  rw [hw, hd]
  refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
  obtain ⟨c, hcv⟩ : ∃ c : ℂ, c = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 v.2 :=
    ⟨_, rfl⟩
  obtain ⟨a, hav⟩ : ∃ a : ℝ,
      a = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) p.1 v.1 := ⟨_, rfl⟩
  have hv1 : planeMap c + heightMap a = 0 := by
    rw [hcv, hav]
    exact hv0
  rw [planeMap_apply, heightMap_apply] at hv1
  have e0 : c.re + 0 = 0 := congrFun (congrArg Prod.fst hv1) 0
  have e1 : c.im + 0 = 0 := congrFun (congrArg Prod.fst hv1) 1
  have e2 : 0 + a = 0 := congrFun (congrArg Prod.snd hv1) (Fin.addNat 0 0)
  have hz : c = 0 := Complex.ext (by simpa using e0) (by simpa using e1)
  have hs : a = 0 := by simpa using e2
  rw [hcv] at hz
  rw [hav] at hs
  exact Prod.ext (Manifold.injective_mfderiv_subtypeVal_Icc p.1 (hs.trans (map_zero _).symm))
    (injective_mfderiv_circle_coe p.2 (hz.trans (map_zero _).symm))

/-- The coordinates `(s, z)` of a point of the cylinder over the circle: the identity map to
the product `[0, 1] × S¹`, a diffeomorphism. -/
noncomputable def wallCoord : (Unoriented.BordismB.cylinder BordismB.circle.forget).carrier
    ≃ₘ^∞⟮𝓡∂ (1 + 1), (𝓡∂ 1).prod (𝓡 1)⟯ (Set.Icc (0 : ℝ) 1 × Circle) :=
  Unoriented.BordismB.cylinderDiffeomorph BordismB.circle.forget

/-- The incoming end of the cylinder over the circle is the circle at the coordinate `0`. -/
theorem wallCoord_inEnd (z : Circle) :
    wallCoord ((Unoriented.BordismB.cylinder BordismB.circle.forget).inEnd z) =
      (⟨0, by simp⟩, z) :=
  Unoriented.BordismB.cylinderDiffeomorph_inCollar_zero (M := BordismB.circle.forget) z

/-- The outgoing end of the cylinder over the circle is the circle at the coordinate `1`. -/
theorem wallCoord_outEnd (z : Circle) :
    wallCoord ((Unoriented.BordismB.cylinder BordismB.circle.forget).outEnd z) =
      (⟨1, by simp⟩, z) :=
  Unoriented.BordismB.cylinderDiffeomorph_outCollar_zero (M := BordismB.circle.forget) z

/-- The embedding of the cylinder over the circle in `ℝ^2 × ℝ^1` as the standard cylinder. -/
noncomputable def wallOn (x : (Unoriented.BordismB.cylinder BordismB.circle.forget).carrier) :
    (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ) :=
  wall (wallCoord x)

/-- The embedding of the cylinder is smooth. -/
theorem contMDiff_wallOn :
    ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) ∞ wallOn :=
  contMDiff_wall.comp wallCoord.contMDiff

/-- The embedding of the cylinder is injective. -/
theorem injective_wallOn : Function.Injective wallOn :=
  injective_wall.comp wallCoord.injective

/-- The embedding of the cylinder has injective differentials. -/
theorem injective_mfderiv_wallOn
    (x : (Unoriented.BordismB.cylinder BordismB.circle.forget).carrier) :
    Function.Injective
      (mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) wallOn x) := by
  have hd : mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) wallOn x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) wall
        (wallCoord x)).comp (mfderiv (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡 1)) wallCoord x) :=
    mfderiv_comp x ((contMDiff_wall.mdifferentiable (by simp)) _)
      ((wallCoord.contMDiff.mdifferentiable (by simp)) x)
  rw [hd]
  have hφ : Function.Injective
      (mfderiv (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡 1)) wallCoord x) := by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe wallCoord (by simp)]
    exact ContinuousLinearEquiv.injective _
  exact (injective_mfderiv_wall (wallCoord x)).comp hφ

/-- The cylinder over the circle in `ℝ^∞ × ℝ^1`: the standard cylinder over the unit circle of
the plane of the first two coordinates of `ℝ^∞`, between the heights `0` and `1`. -/
noncomputable def wallInf (x : (Unoriented.BordismB.cylinder BordismB.circle.forget).carrier) :
    TotalInf (1 + 0) 0 :=
  Total.toInf ((wallOn x).1, (wallOn x).2, ExtSimplex.vertex 0)

/-- A point of `ℝ^∞ × ℝ^1` is the image of the point of the cylinder with coordinates `(s, z)`
exactly when its first two coordinates are the real and the imaginary part of `z`, the others
vanish, and its height is `s`. -/
theorem wallInf_eq_iff {x : (Unoriented.BordismB.cylinder BordismB.circle.forget).carrier}
    {s : Set.Icc (0 : ℝ) 1} {z : Circle} (hx : wallCoord x = (s, z)) (y : TotalInf (1 + 0) 0) :
    wallInf x = y ↔
      y.1 0 = (z : ℂ).re ∧ y.1 1 = (z : ℂ).im ∧ (∀ i ≥ 2, y.1 i = 0) ∧
        y.2.1 (Fin.addNat 0 0) = s := by
  have h : wallOn x = (![(z : ℂ).re, (z : ℂ).im], fun _ => (s : ℝ)) := by
    unfold wallOn
    rw [hx]
    exact wall_apply (s, z)
  unfold wallInf
  rw [toInf_plane_eq_iff, h]
  rfl

/-- The points of the embedded cylinder. -/
theorem mem_range_wallInf (y : TotalInf (1 + 0) 0) :
    y ∈ Set.range wallInf ↔
      y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧
        0 ≤ y.2.1 (Fin.addNat 0 0) ∧ y.2.1 (Fin.addNat 0 0) ≤ 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := (wallInf_eq_iff (x := x) rfl _).1 rfl
    refine ⟨?_, h2, ?_, ?_⟩
    · rw [h0, h1]
      exact circle_re_sq_add_im_sq _
    · rw [h3]
      exact (wallCoord x).1.2.1
    · rw [h3]
      exact (wallCoord x).1.2.2
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨z, hre, him⟩ := exists_circle_eq h1
    exact ⟨wallCoord.symm (⟨y.2.1 (Fin.addNat 0 0), h3, h4⟩, z),
      (wallInf_eq_iff (wallCoord.apply_symm_apply _) y).2 ⟨hre.symm, him.symm, h2, rfl⟩⟩

/-- The image of the incoming end of the embedded cylinder is the unit circle at the height
`0`. -/
theorem mem_range_wallInf_inEnd (y : TotalInf (1 + 0) 0) :
    y ∈ Set.range (wallInf ∘ (Unoriented.BordismB.cylinder BordismB.circle.forget).inEnd) ↔
      y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧ y.2.1 (Fin.addNat 0 0) = 0 := by
  constructor
  · rintro ⟨(z : Circle), rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := (wallInf_eq_iff (wallCoord_inEnd z) _).1 rfl
    exact ⟨(congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) h0 h1).trans (circle_re_sq_add_im_sq z),
      h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨z, hre, him⟩ := exists_circle_eq h1
    exact ⟨z, (wallInf_eq_iff (wallCoord_inEnd z) y).2 ⟨hre.symm, him.symm, h2, h3⟩⟩

/-- The image of the outgoing end of the embedded cylinder is the unit circle at the height
`1`. -/
theorem mem_range_wallInf_outEnd (y : TotalInf (1 + 0) 0) :
    y ∈ Set.range (wallInf ∘ (Unoriented.BordismB.cylinder BordismB.circle.forget).outEnd) ↔
      y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧ y.2.1 (Fin.addNat 0 0) = 1 := by
  constructor
  · rintro ⟨(z : Circle), rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := (wallInf_eq_iff (wallCoord_outEnd z) _).1 rfl
    exact ⟨(congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) h0 h1).trans (circle_re_sq_add_im_sq z),
      h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨z, hre, him⟩ := exists_circle_eq h1
    exact ⟨z, (wallInf_eq_iff (wallCoord_outEnd z) y).2 ⟨hre.symm, him.symm, h2, h3⟩⟩

/-- The tube over the unit circle with the two intervals `[-1, 1]` and `[0, 2]`, an arrow of
the space of surfaces cut along one direction. -/
noncomputable def longTube : Cell 1 0 (op fun _ => ⦋1⦌) :=
  tubeVertex (IntSimplex.constPair 0 (-1) 1 0 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num))

/-- The points of the long tube. -/
theorem mem_total_longTube (y : TotalInf (1 + 0) 0) :
    y ∈ PBordGamma.total longTube 0 ↔
      y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ (∀ i ≥ 2, y.1 i = 0) ∧
        -1 < y.2.1 (Fin.addNat 0 0) ∧ y.2.1 (Fin.addNat 0 0) < 2 :=
  mem_total_tubeVertex _ y

/-- The midpoint of the first interval of the long tube. -/
theorem midpoint_longTube_zero : PBordGamma.midpoint longTube (Fin.addNat 0 0) 0 = 0 := by
  change ((-1 : ℝ) + 1) / 2 = 0
  norm_num

/-- The midpoint of the last interval of the long tube. -/
theorem midpoint_longTube_last :
    PBordGamma.midpoint longTube (Fin.addNat 0 0) (Fin.last _) = 1 := by
  change ((0 : ℝ) + 2) / 2 = 1
  norm_num

/-- The two midpoints of the long tube differ. -/
theorem midpoint_longTube_ne :
    PBordGamma.midpoint longTube (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint longTube (Fin.addNat 0 0) (Fin.last _) := by
  rw [midpoint_longTube_zero, midpoint_longTube_last]
  norm_num

/-- The cylinder over the circle is embedded as the part of the long tube between the heights
`0` and `1`, the midpoints of its two intervals: a surface with boundary is an arrow of the
space of surfaces cut along one direction. -/
theorem isMidSlab_longTube :
    IsMidSlab (k := 1) (l := 0) longTube
      (Unoriented.BordismB.cylinder BordismB.circle.forget) wallInf := by
  refine (isMidSlab_iff_exists midpoint_longTube_zero midpoint_longTube_last).2 ⟨zero_lt_one, 2,
    wallOn, contMDiff_wallOn, injective_wallOn, injective_mfderiv_wallOn, fun x => rfl, ?_, ?_,
    ?_⟩ <;> ext y
  · rw [mem_range_wallInf, Set.mem_inter_iff, mem_total_longTube, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, by linarith, by linarith⟩, h3, h4⟩,
      fun ⟨⟨h1, h2, _, _⟩, h⟩ => ⟨h1, h2, h⟩⟩
  · rw [mem_range_wallInf_inEnd, Set.mem_inter_iff, mem_total_longTube, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h⟩ => ⟨⟨h1, h2, by linarith, by linarith⟩, h⟩,
      fun ⟨⟨h1, h2, _, _⟩, h⟩ => ⟨h1, h2, h⟩⟩
  · rw [mem_range_wallInf_outEnd, Set.mem_inter_iff, mem_total_longTube, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h⟩ => ⟨⟨h1, h2, by linarith, by linarith⟩, h⟩,
      fun ⟨⟨h1, h2, _, _⟩, h⟩ => ⟨h1, h2, h⟩⟩

section DimensionTwo

variable {F : hoCat (OneBord 1) ⥤ Unoriented.BordismB.ClosedManifold 1}

/-- A functor that reads off fibres and slabs sends the tube over the unit circle to a circle, up
to diffeomorphism. -/
theorem nonempty_iso_obj_tube (h : IsMidpointFibreFunctor 1 F) :
    Nonempty (BordismB.circle.forget ≅ F.obj (hoCat.mk (tube : (OneBord 1).Obj))) :=
  nonempty_iso_of_isEmbeddedClosedManifold h (x := tube) isEmbeddedClosedManifold_circle

/-- The long tube goes to an isomorphism: the cylinder over the circle is embedded as the long
tube, and it is the identity of the circle. -/
theorem isIso_map_longTube (h : IsMidpointFibreFunctor 1 F) :
    IsIso (F.map (hoCat.homOfEdge (toArrow longTube) (edgeSource_toArrow longTube)
      (edgeTarget_toArrow longTube))) := by
  obtain ⟨f, g, hfg⟩ := exists_mk_comp_toArrow_eq h
    (Unoriented.BordismB.cylinder BordismB.circle.forget) longTube
    isMidSlab_longTube midpoint_longTube_ne
  rw [show bordismClass (Unoriented.BordismB.cylinder BordismB.circle.forget) =
    𝟙 BordismB.circle.forget from rfl, Category.id_comp] at hfg
  exact (Iso.eq_inv_comp _).2 hfg.symm ▸ inferInstance

/-- So its image in a bordism category is an isomorphism. -/
theorem isIso_map_homOfEdge_longTube {A : BordGamma (1 + 1) (1 + 0)}
    {a : (A.obj.obj (0 : ℕ)).Obj} {ha : emptyImage A.incl = a}
    {E : Unoriented.BordismB.ClosedManifold 1 ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}
    (h : IsBordismEquivalence A ha E) :
    IsIso ((loopedFunctor A.incl ha).map
      (hoCat.homOfEdge (toArrow longTube) (edgeSource_toArrow longTube)
        (edgeTarget_toArrow longTube))) := by
  exact isIso_map_of_mk_eq_id (sendsToEmbeddedCopies_of_isBordismEquivalence h)
    (Unoriented.BordismB.cylinder BordismB.circle.forget) rfl
    (toArrow longTube) (edgeSource_toArrow longTube) (edgeTarget_toArrow longTube)
    ((isMidSlab_toArrow_iff longTube).2 isMidSlab_longTube)
    (hasHeight_toArrow longTube midpoint_longTube_ne)

end DimensionTwo

/-! ### Every closed manifold is an object of the bordisms cut along one direction -/

/-- The product of a closed bounded submanifold of `ℝ^r` with the open box spanned by intervals,
as a `0`-simplex of the space of bordisms of a dimension `n` that is the dimension of the
submanifold plus the number of box directions. -/
theorem exists_prod_box_of_eq {r m n d : ℕ} (hn : n = m + d) {k : Fin d → ℕ}
    (I : ∀ i : Fin d, IntSimplex (k i) 0) {S : Set (Fin r → ℝ)} (hS : IsSubmanifold m S)
    (hc : IsClosed S) (hb : Bornology.IsBounded S) :
    ∃ σ : PBordSimplex r n d k 0, σ.I = I ∧ σ.M = {x | x.1 ∈ S ∧ x.2 ∈ boxFamily I} := by
  subst hn
  exact exists_prod_box I hS hc hb

/-- Every closed manifold is an object of the space of bordisms cut along one direction: by
Whitney's embedding theorem it is embedded as the fibre of a vertex of the level `0` over the
midpoint of its interval. -/
theorem exists_isEmbeddedClosedManifold {k : ℕ} (M : Unoriented.BordismB.ClosedManifold k) :
    ∃ (p : Cell k 0 (op fun _ => ⦋0⦌))
      (j : M.carrier → TotalInf (1 + 0) 0), PBordGamma.IsEmbeddedClosedManifold p M j := by
  obtain ⟨n, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k)
    (M := M.carrier)
  -- the embedding, with values in `ℝ^n`
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let e : M.carrier → (Fin n → ℝ) := fun x => L (e₀ x)
  have he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin n → ℝ) ∞ e :=
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).contMDiff.comp he₀
  have hemb : Topology.IsClosedEmbedding e := L.toHomeomorph.isClosedEmbedding.comp hemb₀
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x) := by
    intro x
    have h1 : mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x =
        (L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).comp
          (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e₀ x) :=
      ((L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasMFDerivAt.comp x
        ((he₀ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h1]
    exact L.injective.comp (hd₀ x)
  have hS : IsSubmanifold k (Set.range e) := by
    have h := isSubmanifold_range_of_isClosedEmbedding he hemb hd
    rwa [finrank_euclideanSpace_fin] at h
  have hc : IsClosed (Set.range e) := hemb.isClosed_range
  have hb : Bornology.IsBounded (Set.range e) := (isCompact_range hemb.continuous).isBounded
  -- the vertex: the product of the image with the open segment from `-1` to `1`
  let I : IntSimplex 0 0 := IntSimplex.const 0 0 (-1) 1 (by norm_num)
  let p : Cell k 0 (op fun _ => ⦋0⦌) :=
    ⟨(fun _ => I, fun _ => Total.toInf '' ({x |
        x.1 ∈ Set.range e ∧ x.2 ∈ boxFamily (k := fun _ => 0) fun _ => I} :
        Set (Total n (1 + 0) 0))),
      ⟨n, fun _ => by
        obtain ⟨σ, hI, hM⟩ := exists_prod_box_of_eq (n := 1 + k) (Nat.add_comm 1 k)
          (k := fun _ : Fin (1 + 0) => 0) (fun _ => I) hS hc hb
        exact ⟨σ, hI, by rw [hM]⟩⟩,
      fun β β' h => absurd (Subsingleton.elim β β') h⟩
  have hmid : PBordGamma.midpoint p (Fin.addNat 0 0) 0 = 0 := by
    change ((-1 : ℝ) + 1) / 2 = 0
    norm_num
  have hmem : ∀ y : TotalInf (1 + 0) 0, y ∈ PBordGamma.total p 0 ↔
      y ∈ Total.toInf '' ({x |
        x.1 ∈ Set.range e ∧ x.2 ∈ boxFamily (k := fun _ => 0) fun _ => I} :
        Set (Total n (1 + 0) 0)) := fun y => Iff.rfl
  let inl : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (1 + 0) → ℝ) :=
    ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (1 + 0) → ℝ)
  have hinl : Function.Injective inl := fun v w h => congrArg Prod.fst h
  refine ⟨p, fun x => Total.toInf (e x, fun _ => 0, ExtSimplex.vertex 0), n, fun x => inl (e x),
    inl.contMDiff.comp he, hinl.comp hemb.injective, fun x => ?_, fun x => rfl, ?_⟩
  · have h1 : mfderiv (𝓡 k) 𝓘(ℝ, (Fin n → ℝ) × (Fin (1 + 0) → ℝ)) (fun x => inl (e x)) x =
        inl.comp (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x) :=
      (inl.hasMFDerivAt.comp x ((he x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h1]
    exact hinl.comp (hd x)
  · ext y
    rw [Set.mem_inter_iff, hmem, Set.mem_ofPred_eq, hmid]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨(e x, fun _ => 0, ExtSimplex.vertex 0), ⟨⟨x, rfl⟩, ?_⟩, rfl⟩, rfl⟩
      refine (mem_boxFamily_one I _).2 ⟨?_, ?_⟩
      · change (-1 : ℝ) < 0
        norm_num
      · change (0 : ℝ) < 1
        norm_num
    · rintro ⟨⟨z, ⟨⟨x, hx⟩, -⟩, rfl⟩, h0⟩
      refine ⟨x, ?_⟩
      have h1 : z.2.1 = fun _ => 0 := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
        exact h0
      have h2 : z.2.2 = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero _
      change Total.toInf (e x, fun _ => 0, ExtSimplex.vertex 0) = Total.toInf z
      rw [hx, ← h1, ← h2]

/-- So every closed manifold is embedded as the fibre of some object of the bordisms cut along one
direction. -/
theorem exists_obj_isEmbeddedClosedManifold {k : ℕ}
    (M : Unoriented.BordismB.ClosedManifold k) :
    ∃ (x : (OneBord k).Obj) (j : M.carrier → TotalInf 1 0),
      PBordGamma.IsEmbeddedClosedManifold (l := 0) x M j :=
  exists_isEmbeddedClosedManifold M

/-- In every number of loopings, the maximal one included, every closed manifold is embedded as
the cell under an object of the looped bordisms, as an iterated morphism from the empty bordism
to itself: it is held between two intervals in each looped direction and times an open segment
in the last. -/
theorem exists_looped_copy {k : ℕ} (l : ℕ) (M : Unoriented.BordismB.ClosedManifold k) :
    ∃ (y : (Loop k l).Obj) (j : M.carrier → TotalInf (1 + l) 0),
      PBordGamma.IsEmbeddedClosedManifold (objCell y) M j := by
  obtain ⟨n, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k)
    (M := M.carrier)
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let e : M.carrier → (Fin n → ℝ) := fun x => L (e₀ x)
  have he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin n → ℝ) ∞ e :=
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).contMDiff.comp he₀
  have hemb : Topology.IsClosedEmbedding e := L.toHomeomorph.isClosedEmbedding.comp hemb₀
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x) := by
    intro x
    have h1 : mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x =
        (L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).comp
          (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e₀ x) :=
      ((L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasMFDerivAt.comp x
        ((he₀ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h1]
    exact L.injective.comp (hd₀ x)
  have hS : IsSubmanifold k (Set.range e) := by
    have h := isSubmanifold_range_of_isClosedEmbedding he hemb hd
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨y, ha, hb, hM⟩ := PBordGamma.exists_toCell_eq_of_isSubmanifold (n := 1 + k) l rfl hS
    hemb.isClosed_range (isCompact_range hemb.continuous).isBounded
  -- the middle of the segment from `-2` to `-1`, over the origin in the looped directions
  let t : Fin (1 + l) → ℝ := Pi.single (Fin.addNat 0 l) (-3 / 2)
  have ht : t (Fin.addNat 0 l) = -3 / 2 := Pi.single_eq_same _ _
  have ht0 : ∀ i : Fin (1 + l), (i : ℕ) < l → t i = 0 := fun i hi =>
    Pi.single_eq_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_addNat, Fin.val_zero] at this
      omega) _
  have hmid : PBordGamma.midpoint (objCell y) (Fin.addNat 0 l) 0 = -3 / 2 := by
    refine (congrArg₂ (fun a b : ℝ => (a + b) / 2) (ha _ 0) (hb _ 0)).trans ?_
    rw [if_pos rfl, if_pos rfl]
    norm_num
  refine ⟨y, fun x => Total.toInf (e x, t, ExtSimplex.vertex 0), n, fun x => (e x, t),
    he.prodMk_space contMDiff_const, fun x x' h => hemb.injective (congrArg Prod.fst h),
    fun x => ?_, fun x => rfl, ?_⟩
  · have h1 : HasMFDerivAt (𝓡 k) 𝓘(ℝ, (Fin n → ℝ) × (Fin (1 + l) → ℝ)) (fun x => (e x, t)) x
        ((ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (1 + l) → ℝ)).comp
          (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x)) := by
      have := ((ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (1 + l) → ℝ)).hasFDerivAt.add_const
        ((0 : Fin n → ℝ), t)).hasMFDerivAt.comp x ((he x).mdifferentiableAt (by simp)).hasMFDerivAt
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp
    rw [h1.mfderiv]
    have hinl : Function.Injective (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (1 + l) → ℝ)) :=
      fun v w h => congrArg Prod.fst h
    exact hinl.comp (hd x)
  · ext z
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, hmid]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨hM ▸ ⟨(e x, t, ExtSimplex.vertex 0), ⟨⟨x, rfl⟩, ht0, ?_, ?_⟩, rfl⟩, ht⟩ <;>
        simp only [ht] <;> norm_num
    · rintro ⟨hz, h0⟩
      obtain ⟨w, ⟨⟨x, hx⟩, hw, -⟩, rfl⟩ := hM ▸ hz
      refine ⟨x, ?_⟩
      have h1 : w.2.1 = t := by
        funext i
        by_cases hi : (i : ℕ) < l
        · rw [hw i hi, ht0 i hi]
        · have : i = Fin.addNat 0 l := Fin.ext (by
            have := i.isLt
            simp only [Fin.val_addNat, Fin.val_zero]
            omega)
          rw [this, ht]
          exact h0
      have h2 : w.2.2 = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero _
      change Total.toInf (e x, t, ExtSimplex.vertex 0) = Total.toInf w
      rw [hx, ← h1, ← h2]

/-! ### Straight copies: every bordism is an arrow between them -/

/-- The inclusion of `ℝ^r` into a larger `ℝ^R` by zeros. -/
noncomputable def widen (r R : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => extendZero r v i
      map_add' := fun v w => funext fun i => by
        simp only [extendZero, Pi.add_apply]
        split <;> simp
      map_smul' := fun a v => funext fun i => by
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]
        split <;> simp }

/-- Widening does not change the point of `ℝ^∞`. -/
theorem extendZero_widen {r R : ℕ} (hR : r ≤ R) (v : Fin r → ℝ) :
    extendZero R (widen r R v) = extendZero r v := by
  funext i
  by_cases h : i < R
  · simp only [extendZero, dif_pos h]
    rfl
  · simp only [extendZero, dif_neg h, dif_neg (fun h' : i < r => h (h'.trans_le hR))]

/-- Widening is injective. -/
theorem injective_widen {r R : ℕ} (hR : r ≤ R) : Function.Injective (widen r R) := fun v w h => by
  funext i
  have := congrArg (extendZero R) h
  rw [extendZero_widen hR, extendZero_widen hR] at this
  simpa [extendZero] using congrFun this i

/-- The object `x`, with the embedding `j`, is a straight copy of `M` at the height `c`: a smooth
embedding `e` of `M` in `ℝ^r` times the open interval of radius `1 / 4` about `c`. -/
def IsStraightCopyAt {k r : ℕ} (M : Unoriented.BordismB.ClosedManifold k) (x : (Loop k 0).Obj)
    (e : M.carrier → Fin r → ℝ) (c : ℝ) : Prop :=
  PBordGamma.intervals (objCell x) (Fin.addNat 0 0) =
      IntSimplex.const _ 0 (c - 1 / 4) (c + 1 / 4) (by linarith) ∧
    ∀ z : TotalInf (1 + 0) 0, z ∈ PBordGamma.total (objCell x) 0 ↔
      (∃ v, z.1 = extendZero r (e v)) ∧
        c - 1 / 4 < z.2.1 (Fin.addNat 0 0) ∧ z.2.1 (Fin.addNat 0 0) < c + 1 / 4

/-- The map `e` from the closed manifold `M` to `ℝ^r` is an injective immersion. -/
def IsInjectiveImmersion {k r : ℕ} (M : Unoriented.BordismB.ClosedManifold k)
    (e : M.carrier → Fin r → ℝ) : Prop :=
  ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e ∧ Function.Injective e ∧
    ∀ v, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e v)

/-- The straight copies of a closed manifold. -/
def IsStraightCopy {k : ℕ} (M : Unoriented.BordismB.ClosedManifold k) (x : (Loop k 0).Obj)
    (j : M.carrier → TotalInf (1 + 0) 0) : Prop :=
  PBordGamma.IsEmbeddedClosedManifold (objCell x) M j ∧
  ∃ (r : ℕ) (e : M.carrier → Fin r → ℝ) (c : ℝ), IsInjectiveImmersion M e ∧
    (∀ v, j v = Total.toInf (e v, fun _ => c, ExtSimplex.vertex 0)) ∧ IsStraightCopyAt M x e c

/-- A straight copy is determined by its place and its height. -/
theorem eq_of_isStraightCopyAt {k r r' : ℕ} {M : Unoriented.BordismB.ClosedManifold k}
    {x x' : (Loop k 0).Obj} {e : M.carrier → Fin r → ℝ} {e' : M.carrier → Fin r' → ℝ} {c : ℝ}
    (h : IsStraightCopyAt M x e c) (h' : IsStraightCopyAt M x' e' c)
    (he : ∀ v, extendZero r (e v) = extendZero r' (e' v)) : x = x' := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h.1.trans h'.1.symm
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine Set.ext fun z => (h.2 z).trans (Iff.trans ?_ (h'.2 z).symm)
    exact and_congr (exists_congr fun v => by rw [he v]) Iff.rfl

/-- A bordism embeds as the slab of an arrow between straight copies of its ends, in any two
places of one `ℝ^r` and at any two heights four apart. -/
theorem exists_isClassOfEmbedded {k r : ℕ} {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Unoriented.BordismB M N) {e : M.carrier → Fin r → ℝ} (he : IsInjectiveImmersion M e)
    {e' : N.carrier → Fin r → ℝ} (he' : IsInjectiveImmersion N e') {c c' : ℝ} (hc : c + 4 ≤ c') :
    ∃ (x x' : (Loop k 0).Obj) (j : M.carrier → TotalInf (1 + 0) 0)
      (j' : N.carrier → TotalInf (1 + 0) 0),
      (IsStraightCopy M x j ∧ IsStraightCopyAt M x e c ∧
        ∀ v, j v = Total.toInf (e v, fun _ => c, ExtSimplex.vertex 0)) ∧
      (IsStraightCopy N x' j' ∧ IsStraightCopyAt N x' e' c' ∧
        ∀ v, j' v = Total.toInf (e' v, fun _ => c', ExtSimplex.vertex 0)) ∧
      IsClassOfEmbedded (bordismClass W) x x' j j' := by
  obtain ⟨q, ⟨J, hJ, hin, hout⟩, hI, hlow, hhigh⟩ :=
    exists_isEmbeddedBordism_of_embeddings W he.1 he.2.1 he.2.2 he'.1 he'.2.1 he'.2.2 hc
  have hJ' := (isMidSlab_toArrow_iff q).2 hJ
  have hne : HasHeight (l := 0) (toArrow q) := hasHeight_toArrow q (by
    unfold PBordGamma.midpoint
    rw [hI]
    intro h
    have h' : ((c - 1 / 4) + (c + 1 / 4)) / 2 = ((c' - 1 / 4) + (c' + 1 / 4)) / 2 := h
    linarith)
  have hsrc : IsStraightCopyAt M (sourceVertex q) e c := by
    refine ⟨?_, fun z => ?_⟩
    · show (PBordGamma.intervals q (Fin.addNat 0 0)).reindex _ = _
      rw [hI]
      exact IntSimplex.ext (funext fun j => funext fun s => by fin_cases j; rfl)
        (funext fun j => funext fun s => by fin_cases j; rfl)
    · show (z ∈ PBordGamma.total q 0 ∧ _) ↔ _
      rw [← hlow z]
      constructor
      · rintro ⟨hz, hzb⟩
        refine ⟨hz, ?_⟩
        have : z.2.1 (Fin.addNat 0 0) < (PBordGamma.intervals q (Fin.addNat 0 0)).b 0 z.2.2 :=
          (hzb (Fin.addNat 0 0)).2
        rw [hI, ExtSimplex.eq_vertex_zero z.2.2] at this
        exact this
      · rintro ⟨hz, hlt⟩
        refine ⟨hz, fun i => ?_⟩
        obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
        show (PBordGamma.intervals q (Fin.addNat 0 0)).a 0 z.2.2 < _ ∧
          _ < (PBordGamma.intervals q (Fin.addNat 0 0)).b 0 z.2.2
        rw [hI, ExtSimplex.eq_vertex_zero z.2.2]
        exact ⟨((hlow z).1 ⟨hz, hlt⟩).2.1, hlt⟩
  have htgt : IsStraightCopyAt N (targetVertex q) e' c' := by
    refine ⟨?_, fun z => ?_⟩
    · show (PBordGamma.intervals q (Fin.addNat 0 0)).reindex _ = _
      rw [hI]
      exact IntSimplex.ext (funext fun j => funext fun s => by fin_cases j; rfl)
        (funext fun j => funext fun s => by fin_cases j; rfl)
    · show (z ∈ PBordGamma.total q 0 ∧ _) ↔ _
      rw [← hhigh z]
      constructor
      · rintro ⟨hz, hzb⟩
        refine ⟨hz, ?_⟩
        have : (PBordGamma.intervals q (Fin.addNat 0 0)).a 1 z.2.2 < z.2.1 (Fin.addNat 0 0) :=
          (hzb (Fin.addNat 0 0)).1
        rw [hI, ExtSimplex.eq_vertex_zero z.2.2] at this
        exact this
      · rintro ⟨hz, hlt⟩
        refine ⟨hz, fun i => ?_⟩
        obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
        show (PBordGamma.intervals q (Fin.addNat 0 0)).a 1 z.2.2 < _ ∧
          _ < (PBordGamma.intervals q (Fin.addNat 0 0)).b 1 z.2.2
        rw [hI, ExtSimplex.eq_vertex_zero z.2.2]
        exact ⟨hlt, ((hhigh z).1 ⟨hz, hlt⟩).2.2⟩
  exact ⟨sourceVertex q, targetVertex q, J ∘ W.inEnd, J ∘ W.outEnd,
    ⟨⟨isEmbeddedClosedManifold_of_edgeSource (edgeSource_toArrow q) hJ',
      r, e, c, he, hin, hsrc⟩, hsrc, hin⟩,
    ⟨⟨isEmbeddedClosedManifold_of_edgeTarget (edgeTarget_toArrow q) hJ',
      r, e', c', he', hout, htgt⟩, htgt, hout⟩,
    W, toArrow q, edgeSource_toArrow q, edgeTarget_toArrow q, J, rfl, hJ', rfl, rfl, hne⟩

/-- A closed manifold embeds in some `ℝ^r`, here in one of any large dimension. -/
theorem exists_embedding {k : ℕ} (M : Unoriented.BordismB.ClosedManifold k) :
    ∃ r : ℕ, ∀ R, r ≤ R → ∃ e : M.carrier → Fin R → ℝ, IsInjectiveImmersion M e := by
  obtain ⟨n, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k)
    (M := M.carrier)
  refine ⟨n, fun R hR => ?_⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin R → ℝ) :=
    (widen n R).comp (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ)
  have hL : Function.Injective L :=
    (injective_widen hR).comp (EuclideanSpace.equiv (Fin n) ℝ).injective
  refine ⟨L ∘ e₀, L.contMDiff.comp he₀, hL.comp hemb₀.injective, fun v => ?_⟩
  have h1 : mfderiv (𝓡 k) 𝓘(ℝ, Fin R → ℝ) (L ∘ e₀) v =
      L.comp (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e₀ v) :=
    (L.hasMFDerivAt.comp v ((he₀ v).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [h1]
  exact hL.comp (hd₀ v)

/-- The straight copies represent the bordism category: any two of one manifold are followed by
a third above both, and every bordism is an arrow between two. -/
theorem isRepresentingClass_isStraightCopy (k : ℕ) :
    IsRepresentingClass (k := k) (l := 0) IsStraightCopy := by
  refine ⟨fun M x j h => h.1, fun M => ?_, fun M x j x' j' h h' => ?_, fun M N f => ?_⟩
  · obtain ⟨r, hr⟩ := exists_embedding M
    obtain ⟨e, he⟩ := hr r le_rfl
    obtain ⟨x, -, j, -, ⟨hx, -⟩, -⟩ := exists_isClassOfEmbedded
      (Unoriented.BordismB.cylinder M) he he (show (0 : ℝ) + 4 ≤ 4 by norm_num)
    exact ⟨x, j, hx⟩
  · obtain ⟨-, r, e, c, he, hj, hx⟩ := h
    obtain ⟨-, r', e', c', he', hj', hx'⟩ := h'
    let R := max r r'
    have pad : ∀ {s : ℕ} {u : M.carrier → Fin s → ℝ}, s ≤ R →
        IsInjectiveImmersion M u → IsInjectiveImmersion M (widen s R ∘ u) := by
      intro s u hs ⟨hu, hui, hud⟩
      refine ⟨(widen s R).contMDiff.comp hu, (injective_widen hs).comp hui, fun v => ?_⟩
      rw [((widen s R).hasMFDerivAt.comp v
        ((hu v).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
      exact (injective_widen hs).comp (hud v)
    have p := pad (le_max_left r r') he
    have q := pad (le_max_right r r') he'
    obtain ⟨x₁, y₁, j₁, i₁, ⟨-, hx₁, hj₁⟩, ⟨-, hy₁, hi₁⟩, hA⟩ := exists_isClassOfEmbedded
      (Unoriented.BordismB.cylinder M) p p
      (c' := max c c' + 4) (show c + 4 ≤ _ by linarith [le_max_left c c'])
    obtain ⟨x₂, y₂, j₂, i₂, ⟨-, hx₂, hj₂⟩, ⟨-, hy₂, hi₂⟩, hB⟩ := exists_isClassOfEmbedded
      (Unoriented.BordismB.cylinder M) q p
      (c' := max c c' + 4) (show c' + 4 ≤ _ by linarith [le_max_right c c'])
    obtain rfl := eq_of_isStraightCopyAt hx hx₁
      fun v => (extendZero_widen (le_max_left r r') (e v)).symm
    obtain rfl := eq_of_isStraightCopyAt hx' hx₂
      fun v => (extendZero_widen (le_max_right r r') (e' v)).symm
    obtain rfl := eq_of_isStraightCopyAt hy₁ hy₂ fun _ => rfl
    obtain rfl : j₁ = j := funext fun v => (hj₁ v).trans (Eq.symm ((hj v).trans
      (Prod.ext (extendZero_widen (le_max_left r r') (e v)).symm rfl)))
    obtain rfl : j₂ = j' := funext fun v => (hj₂ v).trans (Eq.symm ((hj' v).trans
      (Prod.ext (extendZero_widen (le_max_right r r') (e' v)).symm rfl)))
    obtain rfl : i₁ = i₂ := funext fun v => (hi₁ v).trans (hi₂ v).symm
    exact ⟨y₁, i₁, hA, hB⟩
  · obtain ⟨W, rfl⟩ := Unoriented.BordismB.Hom.exists_rep f
    obtain ⟨r, hr⟩ := exists_embedding M
    obtain ⟨r', hr'⟩ := exists_embedding N
    obtain ⟨e, he⟩ := hr _ (le_max_left r r')
    obtain ⟨e', he'⟩ := hr' _ (le_max_right r r')
    obtain ⟨x, x', j, j', ⟨hx, -⟩, ⟨hx', -⟩, hW⟩ := exists_isClassOfEmbedded W he he'
      (show (0 : ℝ) + 4 ≤ 4 by norm_num)
    exact ⟨x, j, x', j', hx, hx', hW⟩

/-- Every morphism of the bordism category is, up to isomorphisms of its ends, the value at an
arrow of a functor that reads off fibres and slabs. -/
theorem exists_map_homOfEdge_eq {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (h : IsMidpointFibreFunctor k F) {M N : Unoriented.BordismB.ClosedManifold k} (f : M ⟶ N) :
    ∃ (x x' : (OneBord k).Obj) (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x')
      (α : M ≅ F.obj (hoCat.mk x)) (β : N ≅ F.obj (hoCat.mk x')),
      f ≫ β.hom = α.hom ≫ F.map (hoCat.homOfEdge e hs ht) := by
  obtain ⟨x, j, x', j', -, -, W, e, hs, ht, J, rfl, hJ, -, -, hne⟩ :=
    (isRepresentingClass_isStraightCopy k).2.2.2 M N f
  obtain ⟨u, v, huv⟩ := exists_mk_comp_eq h W e hs ht hJ hne
  exact ⟨x, x', e, hs, ht, diffeoIso u, diffeoIso v, huv⟩

/-! ### Classes of slabs -/

/-- A bordism embedded in an arrow between two different midpoints gives the class of its slab. -/
theorem isSlabClass_of_isMidSlab {k : ℕ} {a : Arrow k} (hne : HasHeight (l := 0) a)
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf 1 0} (hJ : IsMidSlab (l := 0) a W J) :
    OneBord.IsSlabClass a (J ∘ W.inEnd) (J ∘ W.outEnd) (bordismClass W) :=
  ⟨fun _ => ⟨W, J, hJ, rfl, rfl, rfl⟩, fun he => absurd he hne⟩

section SlabClass

variable {k : ℕ} {a : Arrow k} {M N : Unoriented.BordismB.ClosedManifold k}
  {i : M.carrier → TotalInf 1 0} {i' : N.carrier → TotalInf 1 0}

/-- An arrow and the embeddings of its ends determine the class of its slab. -/
theorem eq_of_isSlabClass (hi' : Function.Injective i') {f f' : M ⟶ N}
    (h : OneBord.IsSlabClass a i i' f) (h' : OneBord.IsSlabClass a i i' f') : f = f' := by
  by_cases he : PBordGamma.midpoint a 0 0 = PBordGamma.midpoint a 0 (Fin.last _)
  · obtain ⟨-, φ, hφ, rfl⟩ := h.2 he
    obtain ⟨-, φ', hφ', rfl⟩ := h'.2 he
    rw [Diffeomorph.ext fun z => hi' ((congrFun hφ z).trans (congrFun hφ' z).symm)]
  · obtain ⟨W, J, hJ, hin, hout, rfl⟩ := h.1 he
    obtain ⟨W', J', hJ', hin', hout', rfl⟩ := h'.1 he
    exact bordism_mk_eq (l := 0) hJ hJ' (hin.trans hin'.symm) (hout.trans hout'.symm)

/-- A class is read off an arrow only between the fibres of its source and of its target, also where
its two intervals are one. -/
theorem isEmbeddedClosedManifold_of_isSlabClass {f : M ⟶ N} (h : OneBord.IsSlabClass a i i' f) :
    PBordGamma.IsEmbeddedClosedManifold (l := 0) (OneBord.source a) M i ∧
      PBordGamma.IsEmbeddedClosedManifold (l := 0) (OneBord.target a) N i' := by
  obtain ⟨hs, ht, -⟩ := isSource_source_isTarget_target a
  by_cases he : PBordGamma.midpoint a 0 0 = PBordGamma.midpoint a 0 (Fin.last _)
  · obtain ⟨hM, φ, rfl, -⟩ := h.2 he
    refine ⟨(isEmbeddedClosedManifold_arrowCell_iff (l := 0) hs).1 hM, ?_⟩
    have hN := comp_diffeomorph hM φ.symm
    rw [Function.comp_assoc, show (φ ∘ φ.symm : N.carrier → N.carrier) = id from
      funext φ.apply_symm_apply, Function.comp_id] at hN
    obtain ⟨r, j, hj⟩ := hN
    refine ⟨r, j, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.trans ?_⟩
    exact (congrArg (fun c => PBordGamma.total a 0 ∩ {y | y.2.1 0 = c}) he).trans
      (total_target_inter_midpoint (l := 0) ht).symm
  · obtain ⟨W, J, hJ, rfl, rfl, -⟩ := h.1 he
    exact ⟨isEmbeddedClosedManifold_of_edgeSource (l := 0) hs hJ,
      isEmbeddedClosedManifold_of_edgeTarget (l := 0) ht hJ⟩

end SlabClass

/-- The slab of the long segment, with the point embedded at each of its midpoints, has the
class of the interval. -/
theorem isSlabClass_longSegment :
    OneBord.IsSlabClass (k := 0) (toArrow longSegment)
      (embed (1 / 2) (5 / 2) ∘ Unoriented.BordismB.interval.inEnd)
      (embed (1 / 2) (5 / 2) ∘ Unoriented.BordismB.interval.outEnd)
      (Unoriented.BordismB.Hom.mk Unoriented.BordismB.interval) :=
  isSlabClass_of_isMidSlab (hasHeight_toArrow _ midpoint_longSegment_ne)
    ((isMidSlab_toArrow_iff longSegment).2 isMidSlab_longSegment)

/-- The manifold of the empty arrow is empty. -/
theorem total_emptyArrow (k : ℕ) (I : IntSimplex 1 0) :
    PBordGamma.total (show Arrow k from LoopedBord.emptyArrow k I) 0 = ∅ :=
  Set.empty_inter _

/-- A bordism without points is embedded as the slab of the empty arrow, if the midpoints of its two
intervals differ. -/
theorem isMidSlab_emptyArrow (k : ℕ) (I : IntSimplex 1 0)
    (hI : HasHeight (l := 0) (show Arrow k from LoopedBord.emptyArrow k I))
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N)
    [IsEmpty W.carrier] :
    IsMidSlab (l := 0) (show Arrow k from LoopedBord.emptyArrow k I) W
      (fun x => isEmptyElim x) := by
  refine (isMidSlab_iff_exists rfl rfl).2 ⟨PBordGamma.midpoint_zero_le_last.lt_of_ne hI, 0,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, ?_⟩
  rw [total_emptyArrow, Set.empty_inter, Set.empty_inter, Set.empty_inter]
  exact ⟨Set.range_eq_empty_iff.2 ‹_›, Set.range_eq_empty_iff.2 ⟨fun x => isEmptyElim (W.inEnd x)⟩,
    Set.range_eq_empty_iff.2 ⟨fun x => isEmptyElim (W.outEnd x)⟩⟩

/-- Any two ordered intervals cut the empty manifold into the slab of the identity of the empty
manifold, and into no other, such as the sphere: when they are apart and when they are one. -/
theorem isSlabClass_emptyArrow_iff (k : ℕ) (I : IntSimplex 1 0)
    (f : Unoriented.BordismB.ClosedManifold.empty k ⟶ Unoriented.BordismB.ClosedManifold.empty k) :
    OneBord.IsSlabClass (LoopedBord.emptyArrow k I)
        (M := Unoriented.BordismB.ClosedManifold.empty k)
        (N := Unoriented.BordismB.ClosedManifold.empty k) (fun x => isEmptyElim x)
        (fun x => isEmptyElim x) f ↔
      f = 𝟙 (Unoriented.BordismB.ClosedManifold.empty k) := by
  have := Unoriented.BordismB.isEmpty_cylinder_empty k
  have h1 : OneBord.IsSlabClass (LoopedBord.emptyArrow k I)
      (M := Unoriented.BordismB.ClosedManifold.empty k)
      (N := Unoriented.BordismB.ClosedManifold.empty k) (fun x => isEmptyElim x)
      (fun x => isEmptyElim x) (𝟙 (Unoriented.BordismB.ClosedManifold.empty k)) :=
    ⟨fun h => ⟨Unoriented.BordismB.cylinder _, _, isMidSlab_emptyArrow k I h _,
      funext fun x => isEmptyElim x, funext fun x => isEmptyElim x, rfl⟩,
      fun _ => ⟨⟨0, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
        fun x => isEmptyElim x, fun x => isEmptyElim x, by
          rw [total_emptyArrow, Set.empty_inter, Set.range_eq_empty]⟩,
        Diffeomorph.refl _ _ _, rfl, rfl⟩⟩
  exact ⟨fun h => eq_of_isSlabClass (fun x => isEmptyElim x) h h1, fun h => h ▸ h1⟩

/-! #### Arrows with one interval -/

/-- Where the two intervals of an arrow are one, a class read off between two manifolds that are
embedded onto its one fibre is that of the diffeomorphism over the two embeddings, the identity of
the fibre under two names, and no other. -/
theorem isSlabClass_iff_of_diffeomorph {k : ℕ} {e : Arrow k} (he : ¬ HasHeight (l := 0) e)
    {M N : Unoriented.BordismB.ClosedManifold k} {i' : N.carrier → TotalInf 1 0}
    (φ : Diffeo M N) (hM : PBordGamma.IsEmbeddedClosedManifold (l := 0) e M (i' ∘ φ))
    (f : M ⟶ N) : OneBord.IsSlabClass e (i' ∘ φ) i' f ↔ f = (diffeoIso φ).hom := by
  have hi' : Function.Injective i' := (injective hM).of_comp_right φ.surjective
  have h1 : OneBord.IsSlabClass e (i' ∘ φ) i' (diffeoIso φ).hom :=
    ⟨fun hne => absurd hne he, fun _ => ⟨hM, φ, rfl, rfl⟩⟩
  exact ⟨fun hf => eq_of_isSlabClass hi' hf h1, fun hf => hf ▸ h1⟩

/-- The identity arrow of an object of the bordisms cut along one direction: its degeneracy, with
the one interval taken twice. -/
noncomputable def identityArrow {k : ℕ} (p : Cell k 0 (op fun _ => ⦋0⦌)) : Arrow k :=
  toArrow (face (op fun _ => SimplexCategory.σ 0 :
    op (fun _ : Fin (1 + 0) => ⦋0⦌) ⟶ op fun _ => ⦋1⦌) p)

/-- The identity arrow of an object has one interval. -/
theorem not_hasHeight_identityArrow {k : ℕ} (p : Cell k 0 (op fun _ => ⦋0⦌)) :
    ¬ HasHeight (l := 0) (identityArrow p) :=
  fun h => h rfl

/-- The identity arrow of an object has the fibre of the object. -/
theorem isEmbeddedClosedManifold_identityArrow_iff {k : ℕ} {p : Cell k 0 (op fun _ => ⦋0⦌)}
    {M : Unoriented.BordismB.ClosedManifold k} {i : M.carrier → TotalInf (1 + 0) 0} :
    PBordGamma.IsEmbeddedClosedManifold (l := 0) (identityArrow p) M i ↔
      PBordGamma.IsEmbeddedClosedManifold p M i :=
  (isEmbeddedClosedManifold_map_iff (k := k) (l := 0) consIndexMap.op _
    (fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)
    (fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)).trans
    (isEmbeddedClosedManifold_map_iff (k := k) (l := 0) _ p (fun _ => rfl) fun _ => rfl)

/-- The degeneracy on an object goes to the identity of its fibre: the class of the identity is read
off it between the fibre, embedded in one way, and itself, and no other class. -/
theorem isSlabClass_identityArrow_iff {k : ℕ} {p : Cell k 0 (op fun _ => ⦋0⦌)}
    {M : Unoriented.BordismB.ClosedManifold k} {i : M.carrier → TotalInf (1 + 0) 0}
    (hM : PBordGamma.IsEmbeddedClosedManifold p M i) (f : M ⟶ M) :
    OneBord.IsSlabClass (identityArrow p) i i f ↔ f = 𝟙 M :=
  isSlabClass_iff_of_diffeomorph (not_hasHeight_identityArrow _)
    (Diffeomorph.refl (𝓡 k) M.carrier ∞) (isEmbeddedClosedManifold_identityArrow_iff.2 hM) f

/-- Nothing else is read off a degeneracy: no class between empty manifolds where the fibre is a
point. -/
theorem not_isSlabClass_identityArrow_segment
    (f : Unoriented.BordismB.ClosedManifold.empty 0 ⟶ Unoriented.BordismB.ClosedManifold.empty 0) :
    ¬ OneBord.IsSlabClass (identityArrow segment)
      (M := Unoriented.BordismB.ClosedManifold.empty 0)
      (N := Unoriented.BordismB.ClosedManifold.empty 0) (fun x => isEmptyElim x)
      (fun x => isEmptyElim x) f := fun h => by
  obtain ⟨e, -⟩ := exists_diffeomorph isEmbeddedClosedManifold_point
    (isEmbeddedClosedManifold_identityArrow_iff.1 (h.2 rfl).1)
  exact isEmptyElim (e default)

/-- The two names of the fibre need not be one manifold embedded in one way: two points and the same
two points exchanged have the class of the exchange. -/
theorem exists_isSlabClass_of_exchange :
    ∃ (p : Cell 0 0 (op fun _ => ⦋0⦌)) (M : Unoriented.BordismB.ClosedManifold 0)
      (i i' : M.carrier → TotalInf (1 + 0) 0) (f : M ⟶ M),
      i ≠ i' ∧ OneBord.IsSlabClass (identityArrow p) i i' f := by
  let P := Unoriented.BordismB.point
  obtain ⟨p, i, hi⟩ := exists_isEmbeddedClosedManifold (P.sum P)
  let φ := Unoriented.BordismB.ClosedManifold.sumComm P P
  refine ⟨p, P.sum P, i ∘ φ, i, _, fun h => ?_, (isSlabClass_iff_of_diffeomorph
    (not_hasHeight_identityArrow _) φ
    (isEmbeddedClosedManifold_identityArrow_iff.2 (comp_diffeomorph hi φ)) _).2 rfl⟩
  exact Sum.inr_ne_inl (injective hi (congrFun h (Sum.inl default)))

/-- An arrow with one interval is a degeneracy: its two ends are one object, so the values of every
functor at them are one manifold, and the classes that may be read off it between an embedding of
that manifold and itself are the identity alone, which is what every functor gives it. So the clause
for such arrows asks nothing of such a functor. -/
theorem isSlabClass_map_iff_of_not_hasHeight {k : ℕ}
    (F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k)
    (j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0)
    {x x' : (OneBord k).Obj} (e : Arrow k) (hs : IsSource e x) (ht : IsTarget e x')
    (he : ¬ HasHeight (l := 0) e)
    (hj : PBordGamma.IsEmbeddedClosedManifold (l := 0) x (F.obj (hoCat.mk x)) (j x))
    (f : F.obj (hoCat.mk x) ⟶ F.obj (hoCat.mk x')) :
    x = x' ∧ (OneBord.IsSlabClass e (j x) (j x') f ↔
      f = F.map (hoCat.homOfEdge e hs ht)) := by
  obtain ⟨rfl, hf⟩ := LoopedBord.exists_eq_eqToHom_of_midpoint_eq hs ht (not_not.1 he)
  refine ⟨rfl, (isSlabClass_iff_of_diffeomorph he (Diffeomorph.refl (𝓡 k) _ ∞)
    ((isEmbeddedClosedManifold_arrowCell_iff (l := 0) hs).2 hj) f).trans ?_⟩
  rw [show F.map (hoCat.homOfEdge e hs ht) = _ from
    (congrArg F.map hf).trans (eqToHom_map F _), eqToHom_refl]
  exact Iff.rfl

/-- A functor that reads off fibres and slabs has the identity of the bordism category as the
functor that sends to embedded copies. -/
theorem sendsToEmbeddedCopies_id {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (hF : IsMidpointFibreFunctor k F) : SendsToEmbeddedCopies k 0 (𝟭 _) F :=
  hF.sendsToEmbeddedCopies F.rightUnitor

/-- With nothing looped, at most one functor sends to embedded copies, up to isomorphism: every
bordism is a slab between straight copies of its ends. -/
theorem nonempty_iso_of_sendsToEmbeddedCopies {k : ℕ} {C : Type 1} [Category.{1} C]
    {E E' : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (Loop k 0) ⥤ C}
    (h : SendsToEmbeddedCopies k 0 E H) (h' : SendsToEmbeddedCopies k 0 E' H) :
    Nonempty (E ≅ E') :=
  nonempty_iso h h' (isRepresentingClass_isStraightCopy k)

/-- Symmetric monoidal structures pass along natural isomorphisms. -/
theorem nonempty_braided_of_iso {C D : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Category D] [MonoidalCategory D] [BraidedCategory D] {P Q : C ⥤ D} (φ : P ≅ Q)
    (h : Nonempty P.Braided) : Nonempty Q.Braided := by
  obtain ⟨hP⟩ := h
  let _ : Q.Monoidal := Functor.Monoidal.transport φ
  have : NatTrans.IsMonoidal φ.hom := Functor.Monoidal.natTransIsMonoidal_of_transport φ
  exact ⟨{ braided := (Functor.LaxBraided.ofNatIso φ).braided }⟩

/-- A symmetric monoidal equivalence carries the unit to the unit and reaches every object up to
isomorphism. -/
theorem unit_and_essSurj_of_isSymmetricMonoidalEquivalence {C D : Type} [Category.{0} C]
    [MonoidalCategory C] [BraidedCategory C] [Category.{0} D] [MonoidalCategory D]
    [BraidedCategory D] {F : C ⥤ D} (h : IsSymmetricMonoidalEquivalence F) :
    Nonempty (F.obj (MonoidalCategoryStruct.tensorUnit C) ≅ MonoidalCategoryStruct.tensorUnit D) ∧
      F.EssSurj := by
  obtain ⟨hF, ⟨hb⟩⟩ := h
  exact ⟨⟨(Functor.Monoidal.εIso F).symm⟩, inferInstance⟩

/-- The identity of a symmetric monoidal category is a symmetric monoidal equivalence. -/
theorem isSymmetricMonoidalEquivalence_id {C : Type} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] : IsSymmetricMonoidalEquivalence (𝟭 C) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- The translation of a group of two elements is an equivalence of discrete categories but no
symmetric monoidal one: it moves the unit. -/
theorem not_isSymmetricMonoidalEquivalence_translation :
    ¬ IsSymmetricMonoidalEquivalence
      (Discrete.equivalence (Equiv.mulLeft (Multiplicative.ofAdd (1 : ZMod 2)))).functor := by
  intro h
  obtain ⟨e⟩ := (unit_and_essSurj_of_isSymmetricMonoidalEquivalence h).1
  have h1 := Discrete.eq_of_hom e.hom
  simp [Discrete.equivalence] at h1

/-! ### The equivalence with the bordism category -/

section Equivalence

variable {k : ℕ} {A : BordGamma (1 + k) (1 + 0)} {a : (A.obj.obj (0 : ℕ)).Obj}
  {ha : emptyImage A.incl = a}
  {E E' : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}

/-- The notion is invariant under natural isomorphism. -/
theorem isBordismEquivalence_of_iso (h : IsBordismEquivalence A ha E) (φ : E ≅ E') :
    IsBordismEquivalence A ha E' := by
  obtain ⟨⟨hA, hE⟩, F, hF, ⟨α⟩⟩ := h
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have : E.IsEquivalence := hE.1
  exact ⟨⟨hA, Functor.isEquivalence_of_iso φ, nonempty_braided_of_iso φ hE.2⟩,
    F, hF, ⟨(Functor.isoWhiskerLeft F φ).symm ≪≫ α⟩⟩

/-- The functor is determined up to natural isomorphism: every bordism is a slab between straight
copies of its ends. -/
theorem nonempty_iso_of_isBordismEquivalence (h : IsBordismEquivalence A ha E)
    (h' : IsBordismEquivalence A ha E') : Nonempty (E ≅ E') :=
  nonempty_iso (sendsToEmbeddedCopies_of_isBordismEquivalence h)
    (sendsToEmbeddedCopies_of_isBordismEquivalence h') (isRepresentingClass_isStraightCopy k)

/-- A functor with the source's property, that reading off fibres and slabs followed by it is the
completion, is the equivalence as soon as it is a symmetric monoidal equivalence. -/
theorem isBordismEquivalence_of_fibres {hA : IsSymmetricMonoidal (loopGamma 0 A.obj a)}
    (hE : let _ := (hoSymmMonoidal hA).1
      let _ := (hoSymmMonoidal hA).2
      IsSymmetricMonoidalEquivalence E)
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (hF : IsMidpointFibreFunctor k F) (α : F ⋙ E ≅ loopedFunctor A.incl ha) :
    IsBordismEquivalence A ha E :=
  ⟨⟨hA, hE⟩, F, hF, ⟨α⟩⟩

/-- It is full, faithful and reaches every object up to isomorphism. -/
theorem isEquivalence_of_isBordismEquivalence (h : IsBordismEquivalence A ha E) :
    E.Full ∧ E.Faithful ∧ E.EssSurj := by
  obtain ⟨⟨hA, hE⟩, -⟩ := h
  have : E.IsEquivalence := hE.1
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- It carries the empty manifold to the unit. -/
theorem exists_iso_unit_of_isBordismEquivalence (h : IsBordismEquivalence A ha E) :
    ∃ hA : IsSymmetricMonoidal (loopGamma 0 A.obj a),
      let _ := (hoSymmMonoidal hA).1
      Nonempty (E.obj (Unoriented.BordismB.ClosedManifold.empty k) ≅
        MonoidalCategoryStruct.tensorUnit _) := by
  obtain ⟨⟨hA, hE⟩, -⟩ := h
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  obtain ⟨hb⟩ := hE.2
  exact ⟨hA, ⟨(Functor.Monoidal.εIso E).symm⟩⟩

/-- Up to isomorphism, every closed manifold goes to the image of an object of the bordisms of
which it is the fibre over the midpoint. -/
theorem exists_iso_obj_of_isBordismEquivalence (h : IsBordismEquivalence A ha E)
    (M : Unoriented.BordismB.ClosedManifold k) :
    ∃ (x : (OneBord k).Obj) (j : M.carrier → TotalInf 1 0),
      PBordGamma.IsEmbeddedClosedManifold (l := 0) x M j ∧
        Nonempty (E.obj M ≅ (loopedFunctor A.incl ha).obj (hoCat.mk x)) := by
  obtain ⟨x, j, hx⟩ := exists_obj_isEmbeddedClosedManifold M
  exact ⟨x, j, hx, nonempty_iso_obj (sendsToEmbeddedCopies_of_isBordismEquivalence h) hx⟩

/-- The images of any two objects in which one closed manifold is embedded are isomorphic. -/
theorem nonempty_iso_image_of_same_manifold (h : IsBordismEquivalence A ha E)
    {M : Unoriented.BordismB.ClosedManifold k} {x x' : (OneBord k).Obj}
    {j j' : M.carrier → TotalInf 1 0}
    (hx : PBordGamma.IsEmbeddedClosedManifold (l := 0) x M j)
    (hx' : PBordGamma.IsEmbeddedClosedManifold (l := 0) x' M j') :
    Nonempty ((loopedFunctor A.incl ha).obj (hoCat.mk x) ≅
      (loopedFunctor A.incl ha).obj (hoCat.mk x')) := by
  have h2 := sendsToEmbeddedCopies_of_isBordismEquivalence h
  obtain ⟨γ⟩ := nonempty_iso_obj h2 hx
  obtain ⟨δ⟩ := nonempty_iso_obj h2 hx'
  exact ⟨γ.symm ≪≫ δ⟩

/-- A constant functor is no equivalence with the bordisms: the sphere, as a bordism from the
empty manifold to itself, is not the identity. -/
theorem not_isBordismEquivalence_const (X : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))) :
    ¬ IsBordismEquivalence A ha
      ((Functor.const (Unoriented.BordismB.ClosedManifold k)).obj X) := by
  intro hc
  obtain ⟨-, hf, -⟩ := isEquivalence_of_isBordismEquivalence hc
  exact mk_sphere_forget_ne_id k (hf.map_injective rfl)

end Equivalence

/-! ### The choice of the monoidal structures does not matter -/

/-- A functor that is symmetric monoidal for one pair of structures read off symmetric monoidal
Segal spaces is symmetric monoidal for every such pair. -/
theorem nonempty_braided_of_inducedComparisons
    {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hX : IsSymmetricMonoidal X)
    {F : C ⥤ hoCat (X.obj (1 : ℕ))}
    {m m' : MonoidalCategory (hoCat (X.obj (1 : ℕ)))}
    {s : @SymmetricCategory (hoCat (X.obj (1 : ℕ))) _ m}
    {s' : @SymmetricCategory (hoCat (X.obj (1 : ℕ))) _ m'}
    (h : Nonempty (@InducedComparisons 0 X m s)) (h' : Nonempty (@InducedComparisons 0 X m' s'))
    (hF : Nonempty (@Functor.Braided C _ _ _ (hoCat (X.obj (1 : ℕ))) _ m s.toBraidedCategory F)) :
    Nonempty (@Functor.Braided C _ _ _ (hoCat (X.obj (1 : ℕ))) _ m' s'.toBraidedCategory F) := by
  obtain ⟨bF⟩ := hF
  have h₁ := @InducedComparisons.nonempty_braided_map X X m s h hX m' s' h' (𝟙 X)
  rw [NatTrans.id_app, hoCat.map_id] at h₁
  obtain ⟨b₁⟩ := h₁
  let c := @Functor.Braided.instComp C _ _ _ (hoCat (X.obj (1 : ℕ))) _ m s.toBraidedCategory
    (hoCat (X.obj (1 : ℕ))) _ m' s'.toBraidedCategory F (𝟭 _) bF b₁
  exact @nonempty_braided_of_iso C (hoCat (X.obj (1 : ℕ))) _ _ _ _ m' s'.toBraidedCategory
    (F ⋙ 𝟭 _) F (Functor.rightUnitor F) ⟨c⟩

/-- A functor out of such a space, likewise. -/
theorem nonempty_braided_of_inducedComparisons_source
    {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    {X : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hX : IsSymmetricMonoidal X)
    {G : hoCat (X.obj (1 : ℕ)) ⥤ D}
    {m m' : MonoidalCategory (hoCat (X.obj (1 : ℕ)))}
    {s : @SymmetricCategory (hoCat (X.obj (1 : ℕ))) _ m}
    {s' : @SymmetricCategory (hoCat (X.obj (1 : ℕ))) _ m'}
    (h : Nonempty (@InducedComparisons 0 X m s)) (h' : Nonempty (@InducedComparisons 0 X m' s'))
    (hG : Nonempty (@Functor.Braided (hoCat (X.obj (1 : ℕ))) _ m s.toBraidedCategory D _ _ _ G)) :
    Nonempty (@Functor.Braided (hoCat (X.obj (1 : ℕ))) _ m' s'.toBraidedCategory D _ _ _ G) := by
  obtain ⟨bG⟩ := hG
  have h₁ := @InducedComparisons.nonempty_braided_map X X m' s' h' hX m s h (𝟙 X)
  rw [NatTrans.id_app, hoCat.map_id] at h₁
  obtain ⟨b₁⟩ := h₁
  let c := @Functor.Braided.instComp (hoCat (X.obj (1 : ℕ))) _ m' s'.toBraidedCategory
    (hoCat (X.obj (1 : ℕ))) _ m s.toBraidedCategory D _ _ _ (𝟭 _) G b₁ bG
  exact @nonempty_braided_of_iso (hoCat (X.obj (1 : ℕ))) D _ m' s'.toBraidedCategory _ _ _
    (𝟭 _ ⋙ G) G (Functor.leftUnitor G) ⟨c⟩

/-- The equivalence does not depend on the choice of the monoidal structure: for every structure
that `A` gives its homotopy category it is an equivalence of categories that is symmetric
monoidal and inverse to reading off fibres and slabs. -/
theorem isBordismEquivalence_iff_of_inducedComparisons {k : ℕ} {A : BordGamma (1 + k) (1 + 0)}
    {a : (A.obj.obj (0 : ℕ)).Obj} {ha : emptyImage A.incl = a}
    {E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}
    [m : MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (loopGamma 0 A.obj a))) :
    IsBordismEquivalence A ha E ↔ (E.IsEquivalence ∧ Nonempty E.Braided) ∧
      FactorsThroughFibres k E (loopedFunctor A.incl ha) := by
  refine ⟨fun ⟨⟨hA, hE⟩, hF⟩ => ⟨⟨hE.1, ?_⟩, hF⟩, fun ⟨⟨hE, hb⟩, hF⟩ => ?_⟩
  · exact nonempty_braided_of_inducedComparisons hA (hoSymmMonoidal_nonempty_comparisons hA) h
      hE.2
  · obtain ⟨hX⟩ := h
    exact ⟨⟨hX.isSymmetricMonoidal, hE, nonempty_braided_of_inducedComparisons
      hX.isSymmetricMonoidal ⟨hX⟩ (hoSymmMonoidal_nonempty_comparisons _) hb⟩, hF⟩

/-- Two functors that read off fibres and slabs agree up to diffeomorphisms: their values at an
object are isomorphic, by isomorphisms that carry the one value at every arrow to the other. -/
theorem exists_iso_natural_on_arrows {k : ℕ}
    {F F' : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (hF : IsMidpointFibreFunctor k F) (hF' : IsMidpointFibreFunctor k F') :
    ∃ η : ∀ x, F.obj (hoCat.mk x) ≅ F'.obj (hoCat.mk x),
      ∀ (x x' : (OneBord k).Obj) (a : Arrow k) (hs : IsSource a x) (ht : IsTarget a x'),
        F.map (hoCat.homOfEdge a hs ht) ≫ (η x').hom =
          (η x).hom ≫ F'.map (hoCat.homOfEdge a hs ht) := by
  obtain ⟨j, hj, hslab⟩ := hF.exists_slab
  obtain ⟨η, hη⟩ := sendsToEmbeddedCopies_id hF'
  exact ⟨fun x => η _ x (j x) (hj x), fun x x' a hs ht =>
    hη _ _ _ x x' a hs ht _ _ (hj x) (hj x') (hslab x x' a hs ht)⟩

/-- **Reading off fibres and slabs is a functor**, and up to isomorphism there is only one: such a
functor exists in every dimension, and any two are isomorphic, also on the paths of objects. -/
theorem exists_unique_isMidpointFibreFunctor (k : ℕ) :
    (∃ F, IsMidpointFibreFunctor k F) ∧ ∀ F F', IsMidpointFibreFunctor k F →
      IsMidpointFibreFunctor k F' → Nonempty (F ≅ F') :=
  ⟨⟨_, isMidpointFibreFunctor_edgeValues k⟩, fun _ _ h h' => h.nonempty_iso h'⟩

open MonoidalCategory in
/-- In dimension one there is a functor that reads off fibres and slabs, with these values: the open
segment goes to a point, the empty bordism to the empty manifold, the long segment to an isomorphism
and the cup to the coevaluation of the point. -/
theorem exists_functor_dimension_one :
    ∃ F : hoCat (OneBord 0) ⥤ Unoriented.BordismB.ClosedManifold 0, IsMidpointFibreFunctor 0 F ∧
      Nonempty (Unique (F.obj (hoCat.mk (segment : (OneBord 0).Obj))).carrier) ∧
      IsEmpty (F.obj (hoCat.mk (PBordGamma.empty (1 + 0) 1 1 : (OneBord 0).Obj))).carrier ∧
      IsIso (F.map (hoCat.homOfEdge (toArrow longSegment) (edgeSource_toArrow longSegment)
        (edgeTarget_toArrow longSegment))) ∧
      ∃ (α : 𝟙_ (Unoriented.BordismB.ClosedManifold 0) ≅ F.obj (hoCat.mk (sourceVertex cup)))
        (β : Unoriented.BordismB.point ⊗ Unoriented.BordismB.point ≅
          F.obj (hoCat.mk (targetVertex cup))),
        η_ Unoriented.BordismB.point Unoriented.BordismB.point ≫ β.hom =
          α.hom ≫ F.map
            (hoCat.homOfEdge (toArrow cup) (edgeSource_toArrow cup) (edgeTarget_toArrow cup)) := by
  have h := isMidpointFibreFunctor_edgeValues 0
  exact ⟨_, h, nonempty_unique_obj_segment h, isEmpty_obj_empty h, isIso_map_longSegment h,
    exists_coevaluation_comp_eq h⟩

/-- It does not matter which functor reads off the fibres and slabs. -/
theorem factorsThroughFibres_iff {k : ℕ} {C : Type*} [Category C]
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k} (hF : IsMidpointFibreFunctor k F)
    {E : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (OneBord k) ⥤ C} :
    FactorsThroughFibres k E H ↔ Nonempty (F ⋙ E ≅ H) :=
  ⟨fun ⟨_, hF', ⟨α⟩⟩ => (hF.nonempty_iso hF').map fun φ => Functor.isoWhiskerRight φ E ≪≫ α,
    fun h => ⟨F, hF, h⟩⟩

/-! ### The clauses of the notions, on examples -/

/-- A functor that reads off fibres and slabs sends the empty bordism to the empty manifold, and
the slab that it reads off an empty arrow is the identity and no other, such as the sphere. -/
theorem isMidpointFibreFunctor_empty :
    (∀ (k : ℕ) (I : IntSimplex 1 0)
      (f : Unoriented.BordismB.ClosedManifold.empty k ⟶ Unoriented.BordismB.ClosedManifold.empty k),
      OneBord.IsSlabClass (LoopedBord.emptyArrow k I)
          (M := Unoriented.BordismB.ClosedManifold.empty k)
          (N := Unoriented.BordismB.ClosedManifold.empty k) (fun x => isEmptyElim x)
          (fun x => isEmptyElim x) f ↔
        f = 𝟙 (Unoriented.BordismB.ClosedManifold.empty k)) ∧
    ∀ F : hoCat (OneBord 0) ⥤ Unoriented.BordismB.ClosedManifold 0,
      IsMidpointFibreFunctor 0 F → IsEmpty (F.obj (hoCat.mk
        (PBordGamma.empty (1 + 0) 1 1 : (OneBord 0).Obj))).carrier :=
  ⟨isSlabClass_emptyArrow_iff, fun _ h => isEmpty_obj_empty h⟩

/-- At most one functor out of the bordism category gives, after reading off fibres and slabs, a
given functor out of the bordisms cut along one direction, so the equivalence with the bordism
category is unique. -/
theorem isBordismEquivalence_unique :
    (∀ {k : ℕ} {C : Type 1} [Category.{1} C]
      {E E' : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (OneBord k) ⥤ C},
      FactorsThroughFibres k E H → FactorsThroughFibres k E' H → Nonempty (E ≅ E')) ∧
    ∀ {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
      (ha : ((A.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
      (E E' : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))),
      IsBordismEquivalence A ha E → IsBordismEquivalence A ha E' → Nonempty (E ≅ E') :=
  ⟨fun h h' => nonempty_iso_of_sendsToEmbeddedCopies (sendsToEmbeddedCopies_of_fibres h)
    (sendsToEmbeddedCopies_of_fibres h'),
    fun _ _ _ _ _ h h' => nonempty_iso_of_isBordismEquivalence h h'⟩

/-- A symmetric monoidal equivalence reaches every object up to isomorphism and carries unit to
unit; so the equivalence with the bordism category reaches every object and carries the empty
manifold to the unit. -/
theorem isBordismEquivalence_essSurj_unit :
    (∀ {C D : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
      [Category.{0} D] [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D},
      IsSymmetricMonoidalEquivalence F →
        Nonempty (F.obj (MonoidalCategoryStruct.tensorUnit C) ≅
          MonoidalCategoryStruct.tensorUnit D) ∧ F.EssSurj) ∧
    ∀ {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
      (ha : FurtherTheory.emptyObj A = a)
      (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))),
      IsBordismEquivalence A ha E → E.EssSurj ∧
        ∃ h : IsSymmetricMonoidal (loopGamma 0 A.obj a),
          letI := (hoSymmMonoidal h).1
          Nonempty (E.obj (Unoriented.BordismB.ClosedManifold.empty k) ≅
            MonoidalCategoryStruct.tensorUnit _) :=
  ⟨fun h => unit_and_essSurj_of_isSymmetricMonoidalEquivalence h,
    fun _ _ _ _ h => ⟨(isEquivalence_of_isBordismEquivalence h).2.2,
      exists_iso_unit_of_isBordismEquivalence h⟩⟩

/-! ### The comparison map -/

/-- The homotopy category of the `l`-fold looping of a bordism category, at the image of the empty
bordism. -/
abbrev HoLoop {k : ℕ} (l : ℕ) (B : BordGamma (1 + k) (1 + l)) : Type :=
  hoCat ((loopGamma l B.obj (FurtherTheory.emptyObj B)).obj (1 : ℕ))

section ComparisonMap

variable {k : ℕ} {A : BordGamma (1 + k) (1 + 0)} {B : BordGamma (1 + k) (1 + k)}
  {E E' : Unoriented.BordismB.ClosedManifold k ⥤ HoLoop 0 A} {G G' : HoLoop 0 A ⥤ HoLoop k B}

/-- On bordisms the second factor is the looping of the completion, after an inverse of the
equivalence `u` of Theorem 7.4: it gives a looped bordism back when its intervals in the new
directions have been forgotten, and sends a bordism to its copy held at height `0`. -/
theorem nonempty_forgetIntervals_heightLooping_iso (h : IsBordismComparison A rfl B rfl E G) :
    Nonempty (hoCat.map ((FurtherTheory.forgetIntervals (1 + k) 1 k).app (1 : ℕ)) ⋙
      loopedFunctor A.incl rfl ⋙ G ≅ loopedFunctor B.incl rfl) ∧
    Nonempty (loopedFunctor A.incl rfl ⋙ G ≅
      hoCat.map ((FurtherTheory.heightLooping k).app (1 : ℕ)) ⋙ loopedFunctor B.incl rfl) := by
  obtain ⟨-, Φ, hΦ, hG⟩ := h
  have hT := FurtherTheory.HomotopyFunctorSanity.isSymmetricMonoidal_of_isHomotopyFunctor
    (FurtherTheory.kanComplex_loopGamma_obj (d := 1) B _) hG
  have key : ∀ {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (f : P ⟶ A.obj)
      (c : P ⟶ loopGamma k B.obj (FurtherTheory.emptyObj B)), FurtherTheory.IsExtensionAlong f c Φ →
        Nonempty (hoCat.map (f.app (1 : ℕ)) ⋙ G ≅ hoCat.map (c.app (1 : ℕ))) := fun f c hf =>
    ((FurtherTheory.HomotopyFunctorSanity.exists_isHomotopyFunctor_unique hT).2 _ _ _ _ hf
      ((FurtherTheory.HomotopyFunctorSanity.isHomotopyFunctor_comp (T' := A.obj) hT hG).1 f)).1
        ((FurtherTheory.HomotopyFunctorSanity.isHomotopyFunctor_ofNatTrans_iff hT c _).2
          ⟨Iso.refl _⟩)
  obtain ⟨e⟩ := key _ _ hΦ
  obtain ⟨e'⟩ := key _ _ ((FurtherTheory.isLoopingMorphism_iff (d := 1)
    (FurtherTheory.isHeightEquivalence_heightLooping k)).1 hΦ)
  exact ⟨⟨eqToIso (congrArg (· ⋙ G) (hoCat.map_comp _ _)).symm ≪≫ e⟩,
    ⟨e' ≪≫ eqToIso (hoCat.map_comp ((FurtherTheory.heightLooping k).app (1 : ℕ)) _)⟩⟩

/-- The map sends closed manifolds and classes of bordisms to the images of their copies among the
looped bordisms. -/
theorem sendsToEmbeddedCopies_of_isBordismComparison (h : IsBordismComparison A rfl B rfl E G) :
    SendsToEmbeddedCopies k k (E ⋙ G) (loopedFunctor B.incl rfl) := by
  obtain ⟨⟨e⟩, -⟩ := nonempty_forgetIntervals_heightLooping_iso h
  exact (FurtherNotions.BordismComparison.sendsToEmbeddedCopies_forget (l := k)
    (sendsToEmbeddedCopies_of_isBordismEquivalence h.1)).comp G e

/-- The comparison map is determined up to isomorphism, and any pair of functors isomorphic to it
serves. Its second factor is the one functor for which copies go to copies. -/
theorem isBordismComparison_iff_iso (h : IsBordismComparison A rfl B rfl E G) :
    (IsBordismComparison A rfl B rfl E' G' ↔ Nonempty (E ≅ E') ∧ Nonempty (G ≅ G')) ∧
    (IsBordismComparison A rfl B rfl E G' ↔
      SendsToEmbeddedCopies k k (E ⋙ G') (loopedFunctor B.incl rfl)) := by
  have key : ∀ {E E' : Unoriented.BordismB.ClosedManifold k ⥤ HoLoop 0 A} {G G'},
      IsBordismComparison A rfl B rfl E G → (E ≅ E') → (G ≅ G') →
        IsBordismComparison A rfl B rfl E' G' := by
    rintro E E' G G' ⟨h₁, Φ, hΦ, hG⟩ φ ψ
    exact ⟨isBordismEquivalence_of_iso h₁ φ, Φ, hΦ,
      FurtherTheory.HomotopyFunctorSanity.isHomotopyFunctor_of_iso hG ψ⟩
  have uniq : ∀ {G'}, SendsToEmbeddedCopies k k (E ⋙ G') (loopedFunctor B.incl rfl) →
      Nonempty (G ≅ G') := by
    intro G' h'
    obtain ⟨ψ⟩ := nonempty_iso (sendsToEmbeddedCopies_of_isBordismComparison h).map_heightLoops
      h'.map_heightLoops (isRepresentingClass_isStraightCopy k)
    obtain ⟨hfull, hfaith, hess⟩ := isEquivalence_of_isBordismEquivalence h.1
    have : E.IsEquivalence := { }
    exact ⟨((Functor.whiskeringLeft _ _ _).obj E).preimageIso ψ⟩
  refine ⟨⟨fun h' => ?_, fun ⟨⟨φ⟩, ⟨ψ⟩⟩ => key h φ ψ⟩,
    sendsToEmbeddedCopies_of_isBordismComparison, fun h' => ?_⟩
  · obtain ⟨φ⟩ := nonempty_iso_of_isBordismEquivalence h.1 h'.1
    exact ⟨⟨φ⟩, uniq (sendsToEmbeddedCopies_of_isBordismComparison (key h' φ.symm (Iso.refl G')))⟩
  · obtain ⟨ψ⟩ := uniq h'
    exact key h (Iso.refl E) ψ

/-- It sends every closed manifold to every copy of it as a `k`-morphism from the empty bordism to
itself, and there are such copies. -/
theorem nonempty_iso_copy (h : IsBordismComparison A rfl B rfl E G)
    (M : Unoriented.BordismB.ClosedManifold k) :
    (∃ (y : (Loop k k).Obj) (i : M.carrier → TotalInf (1 + k) 0),
      PBordGamma.IsEmbeddedClosedManifold (objCell y) M i) ∧
    ∀ (y : (Loop k k).Obj) (i : M.carrier → TotalInf (1 + k) 0),
      PBordGamma.IsEmbeddedClosedManifold (objCell y) M i →
        Nonempty (G.obj (E.obj M) ≅ (loopedFunctor B.incl rfl).obj (hoCat.mk y)) :=
  ⟨exists_looped_copy k M, fun _ _ hy => nonempty_iso_obj (E := E ⋙ G)
    (sendsToEmbeddedCopies_of_isBordismComparison h) hy⟩

/-- It sends the class of a bordism to every copy of it as an `n`-morphism, an arrow of the looped
bordisms. -/
theorem exists_map_copy_eq (h : IsBordismComparison A rfl B rfl E G)
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N) (e : LoopArrow k k)
    {J : W.carrier → TotalInf (1 + k) 0}
    {y y' : (Loop k k).Obj} (hs : IsSource e y) (ht : IsTarget e y')
    (hJ : IsMidSlab (arrowCell e) W J) (he : HasHeight (arrowCell e)) :
    ∃ (γ : G.obj (E.obj M) ≅ (loopedFunctor B.incl rfl).obj (hoCat.mk y))
      (δ : G.obj (E.obj N) ≅ (loopedFunctor B.incl rfl).obj (hoCat.mk y')),
      G.map (E.map (Unoriented.BordismB.Hom.mk W)) =
        γ.hom ≫ (loopedFunctor B.incl rfl).map (hoCat.homOfEdge e hs ht) ≫ δ.inv :=
  exists_map_eq (E := E ⋙ G) (sendsToEmbeddedCopies_of_isBordismComparison h) W e hs ht hJ he

/-- It reaches every looped bordism: each is the copy of a closed manifold. -/
theorem exists_iso_of_looped (h : IsBordismComparison A rfl B rfl E G) (y : (Loop k k).Obj) :
    ∃ M, Nonempty (G.obj (E.obj M) ≅ (loopedFunctor B.incl rfl).obj (hoCat.mk y)) := by
  have hs := FurtherTheory.isHeightEquivalence_heightLooping k
  obtain ⟨-, ⟨e⟩⟩ := nonempty_forgetIntervals_heightLooping_iso h
  obtain ⟨u, hu⟩ := ((hs 1 (zeroIndex 1)).1.bijective_mapπ₀).2 (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective u
  have : SSet.KanComplex (((loopGamma k B.obj (FurtherTheory.emptyObj B)).obj (1 : ℕ)).obj
      (op (zeroIndex 1))) := FurtherTheory.kanComplex_loopGamma_obj (d := 1) B _ _ _
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq _
    (congrArg (SSet.mapπ₀ (((loopGammaMap k B.incl rfl).app (1 : ℕ)).app (op (zeroIndex 1)))) hu)
  obtain ⟨δ⟩ := hoCat.nonempty_iso_of_edge
    (X := (loopGamma k B.obj (FurtherTheory.emptyObj B)).obj (1 : ℕ)) ε
  have := (isEquivalence_of_isBordismEquivalence h.1).2.2
  exact ⟨E.objPreimage ((loopedFunctor A.incl rfl).obj (hoCat.mk x)),
    ⟨G.mapIso (E.objObjPreimageIso _) ≪≫ e.app (hoCat.mk x) ≪≫ δ⟩⟩

/-- Both factors are symmetric monoidal, for all structures that `A` and `B` induce. -/
theorem nonempty_braided_of_isBordismComparison (h : IsBordismComparison A rfl B rfl E G)
    [MonoidalCategory (HoLoop 0 A)] [SymmetricCategory (HoLoop 0 A)]
    [MonoidalCategory (HoLoop k B)] [SymmetricCategory (HoLoop k B)]
    (cA : InducedComparisons (loopGamma 0 A.obj (FurtherTheory.emptyObj A)))
    (cB : InducedComparisons (loopGamma k B.obj (FurtherTheory.emptyObj B))) :
    Nonempty E.Braided ∧ Nonempty G.Braided := by
  obtain ⟨h₁, _, -, hG⟩ := h
  exact ⟨((isBordismEquivalence_iff_of_inducedComparisons ⟨cA⟩).1 h₁).1.2,
    hG.nonempty_braided (A := loopGamma 0 A.obj _) cA.isSymmetricMonoidal cB.isSymmetricMonoidal
      ⟨cA⟩ ⟨cB⟩⟩

/-- The first factor is not constant. -/
theorem not_isBordismComparison_const (X : HoLoop 0 A) : ¬ IsBordismComparison A rfl B rfl
    ((Functor.const (Unoriented.BordismB.ClosedManifold k)).obj X) G :=
  fun h => not_isBordismEquivalence_const X h.1

/-- The identity morphism induces the functors isomorphic to the identity. So for `n = 1`, where
nothing is looped, the comparison map is the equivalence of Section 8: its second factor is the
identity. -/
theorem isBordismComparison_zero_iff :
    (∀ {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} {G : hoCat (P.obj (1 : ℕ)) ⥤
      hoCat (P.obj (1 : ℕ))}, IsSymmetricMonoidal P →
        (IsInducedByMorphism (· = symmMonoidalFun.ofNatTrans (𝟙 P)) G ↔ Nonempty (𝟭 _ ≅ G))) ∧
    ∀ {A : BordGamma (1 + 0) (1 + 0)}
      {E : Unoriented.BordismB.ClosedManifold 0 ⥤
        hoCat ((loopGamma 0 A.obj (FurtherTheory.emptyObj A)).obj (1 : ℕ))}
      {G : hoCat ((loopGamma 0 A.obj (FurtherTheory.emptyObj A)).obj (1 : ℕ)) ⥤
        hoCat ((loopGamma 0 A.obj (FurtherTheory.emptyObj A)).obj (1 : ℕ))},
      IsBordismComparison (k := 0) A rfl A rfl E G ↔
        IsBordismEquivalence A rfl E ∧ Nonempty (𝟭 _ ≅ G) := by
  refine ⟨fun {P G} hP => exists_eq_left.trans ?_, fun {A E G} => ?_⟩
  · rw [FurtherTheory.HomotopyFunctorSanity.isHomotopyFunctor_ofNatTrans_iff hP, NatTrans.id_app,
      hoCat.map_id]
  have key : IsBordismEquivalence A rfl E → IsBordismComparison (k := 0) A rfl A rfl E (𝟭 _) :=
    fun h => ⟨h, _, FurtherTheory.LoopingMorphismSanity.isLoopingMorphism_id (d := 1) A,
      (FurtherTheory.HomotopyFunctorSanity.isHomotopyFunctor_id_and_looping h.1.1).1⟩
  exact ⟨fun h => ⟨h.1, ((isBordismComparison_iff_iso (key h.1)).1.1 h).2⟩,
    fun h => (isBordismComparison_iff_iso (key h.1)).1.2 ⟨⟨Iso.refl E⟩, h.2⟩⟩

end ComparisonMap

end ComparisonSanity

end HigherBord
