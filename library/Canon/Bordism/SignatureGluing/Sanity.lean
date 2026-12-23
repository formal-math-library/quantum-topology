/-
Tests for the gluings of bordisms with bounding manifolds and for signature weight zero.
-/
import Canon.Bordism.SignatureGluing
import Canon.Bordism.Signature.Sanity
import Canon.Bordism.TwoGluing.Sanity
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.SignatureCupCap
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.Bordism.SignatureQuadric
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.Bordism.SignatureTorus
import Canon.Lemmas.Bordism.SignatureTwist
import Canon.Lemmas.BordismPresentation.Signature.Additivity
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Cells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Identity
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.Locality.Gluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumSignature
import Canon.Lemmas.BordismPresentation.Signature.OneBound
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HomGluing
import Canon.Lemmas.FurtherTheory.SignatureGluing.Existence
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.SignatureDeform
import Canon.Lemmas.Manifold.SignatureSumReverse
import Canon.Manifold.Signature.Sanity

/-!
# Tests for `Canon.Bordism.SignatureGluing`

Gluings along a piece: a gluing along a face is one, and along a piece without boundary the two
are the same; the cylinder over a surface with boundary is glued from two copies of itself along
the surface; the two pieces cover the gluing and meet exactly along the piece, and the
orientation of a piece cannot be reversed; the piece lies in the boundary of both manifolds, so
manifolds without boundary are not glued along a piece with a point, and no manifold with a point
is glued from two copies of itself by the identity maps.

Signature zero: a manifold with a fundamental cycle which can be deformed into its boundary has
signature zero; the empty 4-manifold has signature zero on every component, and so has the
4-manifold `S¹ × (S¹ × D²)`, which bounds the 3-torus; a bounding manifold of another dimension
has not.  Two disjoint copies of `S¹ × (S¹ × D²)` are not connected and have signature zero on
every component: on the empty set, on each copy, and on the whole.

1-morphisms: the pieces of a gluing cover the surface and the bounding 3-manifold and agree on
the bounding surface of the middle object; a closed surface with a bounding 3-manifold glued to
the empty surface is itself; the torus with the solid torus is neither a gluing of two empty
surfaces nor a product; the empty surface is a product, and the map of bounding surfaces of a
product is injective and determines the map which reads the outgoing end of the surface, so the
surface of an identity is the cylinder with both ends read by the identity.

2-morphisms: a closed 3-manifold with a bounding 4-manifold, glued vertically or horizontally to
the empty 3-manifold, is itself; forgetting the bounding manifolds, composites of 2-morphisms are
composites of classes of bordisms; the class of the 3-torus is not a vertical composite of two
empty classes; the 3-torus with `S¹ × (S¹ × D²)` has signature weight zero, and so have the empty
3-manifold and two disjoint 3-tori with two disjoint copies of `S¹ × (S¹ × D²)`, so the weight
does not decide a vertical composite; a bounding 4-manifold glued from two bounding 4-manifolds
without points has no points, and its class has signature weight zero; a 2-morphism of signature
weight zero has a representative every connected component of whose bounding 4-manifold has
signature zero.  Any two closed 3-manifolds with bounding 4-manifolds between 1-morphisms without
points have a vertical composite, the two of them side by side; two 3-tori so composed,
vertically or horizontally, have weight zero, and the 2-morphisms of signatures `1` and `-1` on
projective space have a composite which has not.  A cup and a cap with their balls glue over a
circle bounded by a disc to the sphere with one ball.

The weight belongs to the class: equivalent representatives have signature zero together, so the
weight may be read off from every representative; the 3-torus with `S¹ × (S¹ × W)`, `W` a torus
with a disc removed, has weight zero, being the class of the 3-torus with `S¹ × (S¹ × D²)`.  Real
projective 3-space has two bounding 4-manifolds of signatures `1` and `-1`; the two 2-morphisms
have the same class of bordisms, are different, and neither has weight zero.  Two copies of
projective space with opposite orientations bound a 4-manifold of total signature `0` whose
first component has signature `1`, and have not weight zero: the weight is asked of
each component.

Segments: the maps of the segment in a vertical gluing put the two segments one above the other,
and a bounding 4-manifold which is a product with the segment has signature zero on every
component.

Signatures: they add in a vertical composite over a 1-morphism without points and in a horizontal
composite over an object without points; over a connected closed-up 3-manifold every integer is a
signature; vertical and horizontal composites exist and are determined in bordism and signatures.
Where signatures determine bounding 4-manifolds up to bordism, which is assumed in these tests,
the signature fixes the class, weight zero names one 2-morphism over a class and composites are
unique.

The instance: Ω₁ and Ω₂ vanish; assuming that Ω₃ vanishes and that the signature detects Ω₄, a
bicategory of manifolds with bounding manifolds exists, and the structure 2-cells and compositions
of every one are forced; the structure 2-cells are the products with the segment.

Gluings: a gluing is determined by its pieces up to one compatible homeomorphism, and so are its
orientation and the pieces of its closed-up surface.  If the bounding surface of the target is put
into the boundary with a twist, the same manifolds are no gluing by the same maps.

Existence: every closed oriented 1-manifold and every oriented surface underlies a cell, every
object has a product and every composable pair of 1-morphisms a gluing, also with points.

The bicategory: it has more than one object; the bounding 3-manifold of a composite is covered
by those of the two 1-cells; the bounding 3-manifold of an identity is a product; closed
3-manifolds with a bounding 4-manifold are 2-cells between identities of the empty object, and
the empty 3-manifold and the 3-torus are two different ones, so a bicategory with at most one
2-cell between two 1-cells is not this bicategory; two 2-cells with the same 3-manifold, real
projective space, and signatures `1` and `-1` differ, so forgetting the bounding manifolds is
not injective on 2-cells; forgetting the bounding manifolds, vertical
and horizontal composites of 2-cells are composites of classes of bordisms, and their bounding
4-manifolds are made of those of the two 2-cells, glued along the bounding 3-manifold of the
middle 1-cell, respectively along the cylinder over the bounding surface of the middle object,
so side by side when the middle 1-cell has no points, whence a 2-cell without weight zero has
no composite of weight zero there and the 2-cells of signature `1` and `-1` on projective space
are not invertible; the identity
2-cells, the associators and the unitors are classes of cylinders and of mapping cylinders and
have representatives whose bounding 4-manifolds have signature zero.
-/

namespace BordismB.SignatureGluingSanity

open scoped Manifold ContDiff Topology
open Set Function Module AlgebraicTopology CategoryTheory

/-! ### Gluings along a piece -/

section Piece

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}

/-- A collar of a face is a collar of it as a piece. -/
theorem isCollarOfPiece_of_isFaceCollar (h : IsFaceCollar I J c₁) : IsCollarOfPiece I J c₁ :=
  ⟨h.1, by
    obtain ⟨U, hUo, hU, hi, hl⟩ := h.2
    exact ⟨U, hUo, fun y _ => hU y, hi, hl⟩⟩

/-- A gluing along a face is a gluing along a piece. -/
theorem isPieceGluing_of_isSeamGluing [IsManifold J ∞ F] [T2Space A] [T2Space B]
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂ := by
  obtain ⟨hc, hi, hu, h₁, h₂, hb, ⟨e₁, U₁, o₁, m₁, d₁⟩, ⟨e₂, U₂, o₂, m₂, d₂⟩⟩ := h
  exact ⟨hc, hi, hu, h₁, h₂, fun y _ => hb y, ⟨e₁, U₁, o₁, fun y _ => m₁ y, d₁⟩,
    ⟨e₂, U₂, o₂, fun y _ => m₂ y, d₂⟩⟩

/-- Along a piece without boundary there is no crease: a gluing along the piece is a gluing along
a face. -/
theorem isPieceGluing_iff_isSeamGluing [IsManifold J ∞ F] [T2Space A] [T2Space B]
    [BoundarylessManifold J F] :
    IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂ ↔ IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂ := by
  have h0 : ∀ y : F, y ∉ J.boundary F := fun y => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact notMem_empty y
  refine ⟨fun ⟨hc, hi, hr, hl₁, hl₂, hb, ⟨hf₁, U, hUo, hU, hU'⟩, hf₂, V, hVo, hV, hV'⟩ => ?_,
    isPieceGluing_of_isSeamGluing⟩
  exact ⟨hc, hi, hr, hl₁, hl₂, fun y => hb y (h0 y), ⟨hf₁, U, hUo, fun y => hU y (h0 y), hU'⟩,
    hf₂, V, hVo, fun y => hV y (h0 y), hV'⟩

/-- The cylinder `[0, 1] × S` over a surface `S`, which may have a boundary, is glued from two
copies of itself along `S`: the top of the first copy is the bottom of the second. -/
theorem exists_isPieceGluing_cylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    (S : BordismB M N) :
    ∃ j₁ j₂ : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier,
      IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) (TwoBordism.cylinder S).targetCollar
        (TwoBordism.cylinder S).sourceCollar (TwoBordism.cylinder S).orientation
        (TwoBordism.cylinder S).orientation (TwoBordism.cylinder S).orientation j₁ j₂ := by
  obtain ⟨j₁, j₂, h⟩ := TwoGluingSanity.exists_isVerticalGluing_cylinder S
  exact ⟨j₁, j₂, isPieceGluing_of_isSeamGluing h.1⟩

/-- The two pieces cover a gluing: two manifolds without points are glued to a manifold without
points. -/
theorem isEmpty_of_isPieceGluing [IsEmpty A] [IsEmpty B]
    (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) : IsEmpty X :=
  ⟨fun x => (h.2.2.1.1 ▸ mem_univ x : x ∈ range j₁ ∪ range j₂).elim
    (fun ⟨a, _⟩ => isEmptyElim a) fun ⟨b, _⟩ => isEmptyElim b⟩

/-- The two pieces of a gluing meet exactly along the piece, where the two inclusions agree. -/
theorem range_inter_range_of_isPieceGluing (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    range j₁ ∩ range j₂ = range fun y : F => j₁ (c₁ (Manifold.halfLineMk 0, y)) := by
  ext x
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨y, rfl, -⟩ := (h.2.2.1.2 a b).1 hb.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, ((h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm⟩⟩

/-- A manifold glued to a manifold without points is the manifold itself. -/
theorem isPieceGluing_of_isEmpty_right [IsEmpty B] [IsManifold J ∞ F] [T2Space X]
    (c₁ : EuclideanHalfSpace 1 × F → X)
    (c₂ : EuclideanHalfSpace 1 × F → B) (oB : Manifold.Orientation I B)
    (oX : Manifold.Orientation I X) :
    IsPieceGluing I J c₁ c₂ oX oB oX id (fun b => isEmptyElim b) :=
  isPieceGluing_of_isSeamGluing (isSeamGluing_of_isEmpty_right I J c₁ c₂ oB oX)

/-- The orientation of the first piece of a gluing cannot be reversed, if that piece has a point
off the common piece. -/
theorem not_isPieceGluing_neg (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) (a : A)
    (ha : a ∉ c₁ '' {p | p.1.1 0 = 0}) : ¬ IsPieceGluing I J c₁ c₂ (-oA) oB oX j₁ j₂ := fun h' =>
  (h.2.2.2.1 a ha).2.not_neg (h'.2.2.2.1 a ha).2.of_neg_left

omit [IsManifold I ∞ X] [IsManifold I ∞ B] in
/-- A piece with a collar lies in the boundary of the manifold. -/
theorem mem_boundary_of_isCollarOfPiece [IsManifold J ∞ F] (h : IsCollarOfPiece I J c₁) (y : F) :
    c₁ (Manifold.halfLineMk 0, y) ∈ I.boundary A := by
  obtain ⟨hf, U, -, hU, -, hl⟩ := h
  refine closure_minimal (fun y hy => ?_)
    ((I.isClosed_boundary (M := A) (n := ∞) (by simp)).preimage hf.continuous)
    (J.dense_interior (M := F) y)
  have hy' : (Manifold.halfLineMk 0, y) ∈ U :=
    hU y ((J.isInteriorPoint_iff_not_isBoundaryPoint y).1 hy)
  exact ((hl ⟨_, hy'⟩).isBoundaryPoint_iff (by simp)).1
    ((Manifold.mem_boundary_halfLine_prod_iff _).2 (Or.inl (by simp [Manifold.halfLineMk])))

/-- Two manifolds are glued along a piece of their boundaries: manifolds without boundary are not
glued along a piece with a point. -/
theorem not_isPieceGluing_of_boundaryless [IsManifold J ∞ F] [Nonempty F]
    [BoundarylessManifold I A] : ¬ IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂ := fun h => by
  obtain ⟨y⟩ := ‹Nonempty F›
  have hy := mem_boundary_of_isCollarOfPiece h.2.2.2.2.2.2.1 y
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
  exact hy

/-- A manifold with a point is not glued from two copies of itself by the identity maps, along
any piece, with any collars and any orientations. -/
theorem not_isPieceGluing_id_id [IsManifold J ∞ F] [Nonempty X]
    (c₁ c₂ : EuclideanHalfSpace 1 × F → X) (o₁ o₂ o : Manifold.Orientation I X) :
    ¬ IsPieceGluing I J c₁ c₂ o₁ o₂ o id id := fun h => by
  obtain ⟨x, hx⟩ := (I.dense_interior (M := X)).nonempty
  obtain ⟨y, rfl, -⟩ := (h.2.2.1.2 x x).1 rfl
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
    (mem_boundary_of_isCollarOfPiece h.2.2.2.2.2.2.1 y)

/-- The orientation of a gluing is determined by those of the pieces: if the first piece has a
point off the common piece, the gluing does not carry the opposite orientation as well. -/
theorem not_isPieceGluing_neg_target (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) (a : A)
    (ha : a ∉ c₁ '' {p | p.1.1 0 = 0}) : ¬ IsPieceGluing I J c₁ c₂ oA oB (-oX) j₁ j₂ := fun h' =>
  (h.2.2.2.1 a ha).2.not_neg (h'.2.2.2.1 a ha).2

/-- **A gluing is determined by its pieces.**  Two gluings of the same compact manifolds along
the same piece are homeomorphic by exactly one map compatible with the inclusions of the pieces:
nothing is identified off the piece, and nothing is added to the two pieces. -/
theorem existsUnique_homeomorph_of_isPieceGluing [CompactSpace A] [CompactSpace B] [T2Space X]
    {X' : Type} [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X'] [T2Space X']
    {oX' : Manifold.Orientation I X'} {j₁' : A → X'} {j₂' : B → X'}
    (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (h' : IsPieceGluing I J c₁ c₂ oA oB oX' j₁' j₂') :
    ∃! e : X ≃ₜ X', (∀ a, e (j₁ a) = j₁' a) ∧ ∀ b, e (j₂ b) = j₂' b := by
  obtain ⟨hc, hi, ⟨hu, hm⟩, -⟩ := h
  obtain ⟨hc', hi', ⟨hu', hm'⟩, -⟩ := h'
  have hs : Surjective (Sum.elim j₁ j₂) := range_eq_univ.1 (by rw [Set.Sum.elim_range, hu])
  have hs' : Surjective (Sum.elim j₁' j₂') := range_eq_univ.1 (by rw [Set.Sum.elim_range, hu'])
  have key : ∀ s t, Sum.elim j₁ j₂ s = Sum.elim j₁ j₂ t ↔
      Sum.elim j₁' j₂' s = Sum.elim j₁' j₂' t := by
    rintro (a | b) (a' | b') <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact hi.1.eq_iff.trans hi'.1.eq_iff.symm
    · exact (hm a b').trans (hm' a b').symm
    · exact eq_comm.trans ((hm a' b).trans ((hm' a' b).symm.trans eq_comm))
    · exact hi.2.eq_iff.trans hi'.2.eq_iff.symm
  choose r hr using hs
  choose r' hr' using hs'
  let e : X ≃ X' :=
    ⟨fun x => Sum.elim j₁' j₂' (r x), fun y => Sum.elim j₁ j₂ (r' y),
      fun x => ((key _ _).2 (hr' _)).trans (hr x), fun y => ((key _ _).1 (hr _)).trans (hr' y)⟩
  have he : e ∘ Sum.elim j₁ j₂ = Sum.elim j₁' j₂' := funext fun u => (key _ _).1 (hr _)
  have hp : Continuous (Sum.elim j₁ j₂) := hc.1.sumElim hc.2
  have : CompactSpace X := ⟨by
    rw [← range_eq_univ.2 fun x => ⟨r x, hr x⟩]
    exact isCompact_range hp⟩
  have hec : Continuous e :=
    (hp.isClosedMap.isQuotientMap hp fun x => ⟨r x, hr x⟩).continuous_iff.2
      (he ▸ hc'.1.sumElim hc'.2)
  refine ⟨hec.homeoOfEquivCompactToT2, ⟨fun a => congrFun he (Sum.inl a),
    fun b => congrFun he (Sum.inr b)⟩, fun g hg => Homeomorph.ext fun x => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, Sum.elim j₁ j₂ u = x := ⟨r x, hr x⟩
  refine Eq.trans ?_ (congrFun he u).symm
  cases u with
  | inl a => exact hg.1 a
  | inr b => exact hg.2 b

end Piece

/-! ### Signature zero -/

section Deform

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Manifold.Orientation J W} {k : ℕ}

/-- A manifold of dimension `4k` with a fundamental cycle which can be deformed into its
boundary has signature zero: a class relative to the boundary is then zero in the cohomology of
the manifold, so that the intersection form vanishes. -/
theorem isSignature_zero_of_homotopy {z : singularChain W (2 * k + 2 * k)}
    (hz : Manifold.IsFundamentalCycle o z) (r : C(W, W)) (hr : ∀ x, r x ∈ J.boundary W)
    (F : (ContinuousMap.id W).Homotopy r) : Manifold.IsSignature k o 0 := by
  obtain ⟨Q, hQ⟩ := Manifold.SignatureTest.exists_quadraticForm_of_boundary_mem hz.2.1
  have hQ0 : Q = 0 := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hcob : φ.1 ∈ singularCoboundariesB ℝ W ℝ (2 * k) := by
      have key := singularCochainMap_sub_mem_singularCoboundaries ℝ ℝ (2 * k) F ⟨φ.1, φ.2.2⟩
      have h0 : singularCochainMap ℝ ℝ (2 * k) r φ.1 = 0 := by
        funext σ
        rw [singularCochainMap_apply]
        exact Manifold.SignatureTest.apply_eq_zero_of_mem_relativeCochains φ.2.1 _ fun s => hr _
      rwa [singularCochainMap_id, LinearMap.id_apply, h0, sub_zero] at key
    rw [hQ, zero_apply]
    exact Manifold.SignatureTest.linearCombination_cochainCup_self_eq_zero hz.2.1 φ hcob
  refine Manifold.SignatureTest.isSignature_iff_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, ?_⟩
  rw [hQ0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
  simp

end Deform

section ZeroSignature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}

/-- A bounding manifold of a 3-manifold has dimension 4. -/
theorem finrank_bounding (hE : finrank ℝ E = 3) :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = 4 * 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace, hE]
  simp

/-- A bounding 4-manifold without points has signature zero on every component. -/
theorem hasZeroSignature_of_isEmpty (W : Bounding I P o) [IsEmpty W.carrier]
    (hE : finrank ℝ E = 3) : W.HasZeroSignature := fun _ _ =>
  (Manifold.SignatureTest.isSignature_of_isEmpty_iff (finrank_bounding hE)).2 rfl

/-- Only 4-manifolds have signature zero on every component: a bounding manifold of a manifold
of dimension other than 3 has not. -/
theorem not_hasZeroSignature_of_finrank_ne (W : Bounding I P o) (hE : finrank ℝ E ≠ 3) :
    ¬ W.HasZeroSignature := fun h => by
  have h1 := Manifold.SignatureTest.IsSignature.finrank_eq (h ⊥ isClosed_empty)
  rw [Module.finrank_prod, finrank_euclideanSpace] at h1
  simp at h1
  omega

/-- The whole of a bounding 4-manifold with signature zero on every component has signature
zero, for the orientation of the bounding manifold. -/
theorem isSignature_top_of_hasZeroSignature (W : Bounding I P o) (h : W.HasZeroSignature) :
    Manifold.IsSignature 1 (W.orientation.restrictOpens ⊤) 0 :=
  h ⊤ isClosed_univ

/-- A 4-manifold which is diffeomorphic, as an oriented manifold, to a bounding manifold that
can be deformed into its boundary has signature zero. -/
theorem isSignature_zero_of_diffeomorph_of_homotopy (W : Bounding I P o)
    (hE : finrank ℝ E = 3) (r : C(W.carrier, W.carrier))
    (hr : ∀ x, r x ∈ ((𝓡∂ 1).prod I).boundary W.carrier)
    (F : (ContinuousMap.id W.carrier).Homotopy r)
    {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) M]
    [IsManifold ((𝓡∂ 1).prod I) ∞ M] {oM : Manifold.Orientation ((𝓡∂ 1).prod I) M}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ M)
    (hψ : W.orientation.Preserves oM ψ) : Manifold.IsSignature 1 oM 0 := by
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  have h4 : finrank ℝ E + 1 = 2 * 1 + 2 * 1 := by omega
  generalize finrank ℝ E + 1 = n at z hz h4
  subst h4
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine isSignature_zero_of_homotopy (hz.push_diffeomorph ψ hψ)
    ⟨fun x => ψ (r (ψ.symm x)), ψ.continuous.comp (r.continuous.comp ψ.symm.continuous)⟩
    (fun x => ((ψ.isLocalDiffeomorph _).isBoundaryPoint_iff h0).1 (hr _))
    { toFun := fun p => ψ (F (p.1, ψ.symm p.2))
      continuous_toFun := ψ.continuous.comp (F.continuous.comp
        (continuous_fst.prodMk (ψ.symm.continuous.comp continuous_snd)))
      map_zero_left := fun x => by
        change ψ (F (0, ψ.symm x)) = x
        rw [F.apply_zero]
        exact ψ.apply_symm_apply x
      map_one_left := fun x => by
        change ψ (F (1, ψ.symm x)) = ψ (r (ψ.symm x))
        rw [F.apply_one] }

/-- A connected bounding 4-manifold which can be deformed into its boundary has signature
zero. -/
theorem hasZeroSignature_of_homotopy (W : Bounding I P o) [PreconnectedSpace W.carrier]
    (hE : finrank ℝ E = 3) (r : C(W.carrier, W.carrier))
    (hr : ∀ x, r x ∈ ((𝓡∂ 1).prod I).boundary W.carrier)
    (F : (ContinuousMap.id W.carrier).Homotopy r) : W.HasZeroSignature := by
  intro U hU
  rcases isClopen_iff.1 ⟨hU, U.isOpen⟩ with h | h
  · have : IsEmpty U := by
      rw [← SetLike.coe_sort_coe, h]
      infer_instance
    exact (Manifold.SignatureTest.isSignature_of_isEmpty_iff (finrank_bounding hE)).2 rfl
  · obtain rfl : U = ⊤ := SetLike.coe_injective h
    exact isSignature_zero_of_diffeomorph_of_homotopy W hE r hr F
      (Manifold.diffeomorphOpensTop ((𝓡∂ 1).prod I) W.carrier ∞)
      W.orientation.preserves_diffeomorphOpensTop

/-- A bounding 4-manifold which can be deformed into its boundary, connected or not, has signature
zero on every component: a deformation keeps each component. -/
theorem hasZeroSignature_of_deformation (W : Bounding I P o) (hE : finrank ℝ E = 3)
    (r : C(W.carrier, W.carrier)) (hr : ∀ x, r x ∈ ((𝓡∂ 1).prod I).boundary W.carrier)
    (F : (ContinuousMap.id W.carrier).Homotopy r) : W.HasZeroSignature := by
  intro U hU
  obtain ⟨z, hz⟩ := (W.restrict U hU).exists_isFundamentalCycle
  have h4 : finrank ℝ E + 1 = 2 * 1 + 2 * 1 := by omega
  generalize finrank ℝ E + 1 = n at z hz h4
  subst h4
  have hF : ∀ (x : U) (t : unitInterval), F (t, x.1) ∈ U := fun x =>
    eq_univ_iff_forall.1 (IsClopen.eq_univ (s := {t : unitInterval | F (t, x.1) ∈ U})
      (IsClopen.preimage ⟨hU, U.isOpen⟩
        (F.continuous.comp (continuous_id.prodMk continuous_const))) ⟨0, by simp⟩)
  refine isSignature_zero_of_homotopy hz
    ⟨fun x => ⟨F (1, x.1), hF x 1⟩, Continuous.subtype_mk (F.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)) _⟩ (fun x => ?_)
    { toFun := fun p => ⟨F (p.1, p.2.1), hF p.2 p.1⟩
      continuous_toFun := Continuous.subtype_mk (F.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun x => Subtype.ext (F.apply_zero x.1)
      map_one_left := fun x => rfl }
  have hx : F (1, x.1) ∈ ((𝓡∂ 1).prod I).boundary W.carrier := by
    rw [F.apply_one]
    exact hr _
  exact (ModelWithCorners.boundary_open (I := (𝓡∂ 1).prod I) (u := U)).symm ▸ hx

/-- The 4-manifold `S¹ × (S¹ × D²)`, a bounding manifold of the 3-torus, has signature zero:
the disc can be contracted to a point of its boundary circle. -/
theorem hasZeroSignature_bounding_threeTorus : SolidTorus.bounding.HasZeroSignature := by
  obtain ⟨r, hr, ⟨F⟩⟩ := SolidTorus.exists_homotopy_boundary
  exact hasZeroSignature_of_homotopy SolidTorus.bounding (by simp) r hr F

/-- The disjoint union of two connected bounding 4-manifolds, each of which can be deformed into
its boundary, has signature zero on every component, although it is not connected: its open and
closed subsets are the empty set, the two summands and the whole, and each of them has signature
zero. -/
theorem hasZeroSignature_sum_of_homotopy (W : Bounding I P o) (W' : Bounding I P' o')
    [PreconnectedSpace W.carrier] [PreconnectedSpace W'.carrier] (hE : finrank ℝ E = 3)
    (r : C(W.carrier, W.carrier)) (hr : ∀ x, r x ∈ ((𝓡∂ 1).prod I).boundary W.carrier)
    (F : (ContinuousMap.id W.carrier).Homotopy r) (r' : C(W'.carrier, W'.carrier))
    (hr' : ∀ x, r' x ∈ ((𝓡∂ 1).prod I).boundary W'.carrier)
    (F' : (ContinuousMap.id W'.carrier).Homotopy r') : (W.sum W').HasZeroSignature := by
  have key : ∀ U : TopologicalSpace.Opens (W.carrier ⊕ W'.carrier),
      IsClosed (U : Set (W.carrier ⊕ W'.carrier)) →
        Manifold.IsSignature 1 ((W.orientation.sum W'.orientation).restrictOpens U) 0 := by
    intro U hU
    have hcl : IsClopen (U : Set (W.carrier ⊕ W'.carrier)) := ⟨hU, U.isOpen⟩
    have hmem : ∀ V : TopologicalSpace.Opens (W.carrier ⊕ W'.carrier),
        (∀ x, x ∈ U ↔ x ∈ V) → U = V := fun V h => TopologicalSpace.Opens.ext (Set.ext h)
    rcases isClopen_iff.1 (hcl.preimage continuous_inl) with h1 | h1 <;>
      rcases isClopen_iff.1 (hcl.preimage continuous_inr) with h2 | h2
    · have : IsEmpty U := ⟨fun x => by
        rcases x with ⟨x | x, hx⟩
        · exact (h1 ▸ (hx : x ∈ Sum.inl ⁻¹' (U : Set (W.carrier ⊕ W'.carrier))) :
            x ∈ (∅ : Set W.carrier))
        · exact (h2 ▸ (hx : x ∈ Sum.inr ⁻¹' (U : Set (W.carrier ⊕ W'.carrier))) :
            x ∈ (∅ : Set W'.carrier))⟩
      exact (Manifold.SignatureTest.isSignature_of_isEmpty_iff (finrank_bounding hE)).2 rfl
    · obtain rfl : U = Manifold.opensRangeInr W.carrier W'.carrier := hmem _ fun x => by
        rcases x with x | x
        · exact ⟨fun hx => absurd (h1 ▸ (hx : x ∈ Sum.inl ⁻¹' (U : Set (W.carrier ⊕ W'.carrier))) :
            x ∈ (∅ : Set W.carrier)) (notMem_empty x), fun ⟨y, hy⟩ => absurd hy Sum.inr_ne_inl⟩
        · exact ⟨fun _ => ⟨x, rfl⟩, fun _ =>
            (h2 ▸ mem_univ x : x ∈ Sum.inr ⁻¹' (U : Set (W.carrier ⊕ W'.carrier)))⟩
      exact isSignature_zero_of_diffeomorph_of_homotopy W' hE r' hr' F'
        (Manifold.diffeomorphOpensRangeInr _ _ _)
        (Manifold.Orientation.preserves_diffeomorphOpensRangeInr _ _)
    · obtain rfl : U = Manifold.opensRangeInl W.carrier W'.carrier := hmem _ fun x => by
        rcases x with x | x
        · exact ⟨fun _ => ⟨x, rfl⟩, fun _ =>
            (h1 ▸ mem_univ x : x ∈ Sum.inl ⁻¹' (U : Set (W.carrier ⊕ W'.carrier)))⟩
        · exact ⟨fun hx => absurd (h2 ▸ (hx : x ∈ Sum.inr ⁻¹' (U : Set (W.carrier ⊕ W'.carrier))) :
            x ∈ (∅ : Set W'.carrier)) (notMem_empty x), fun ⟨y, hy⟩ => absurd hy Sum.inl_ne_inr⟩
      exact isSignature_zero_of_diffeomorph_of_homotopy W hE r hr F
        (Manifold.diffeomorphOpensRangeInl _ _ _)
        (Manifold.Orientation.preserves_diffeomorphOpensRangeInl _ _)
    · obtain rfl : U = ⊤ := hmem _ fun x => by
        rcases x with x | x
        · exact ⟨fun _ => trivial, fun _ =>
            (h1 ▸ mem_univ x : x ∈ Sum.inl ⁻¹' (U : Set (W.carrier ⊕ W'.carrier)))⟩
        · exact ⟨fun _ => trivial, fun _ =>
            (h2 ▸ mem_univ x : x ∈ Sum.inr ⁻¹' (U : Set (W.carrier ⊕ W'.carrier)))⟩
      refine isSignature_zero_of_diffeomorph_of_homotopy (W.sum W') hE
        ⟨Sum.map r r', r.continuous.sumMap r'.continuous⟩ (fun x => ?_)
        { toFun := fun p => Sum.map (fun q : unitInterval × W.carrier => F q)
            (fun q : unitInterval × W'.carrier => F' q) (Homeomorph.prodSumDistrib p)
          continuous_toFun := (F.continuous.sumMap F'.continuous).comp
            (Homeomorph.prodSumDistrib).continuous
          map_zero_left := fun x => by
            rcases x with x | x
            · exact congrArg Sum.inl (F.apply_zero x)
            · exact congrArg Sum.inr (F'.apply_zero x)
          map_one_left := fun x => by
            rcases x with x | x
            · exact congrArg Sum.inl (F.apply_one x)
            · exact congrArg Sum.inr (F'.apply_one x) }
        (Manifold.diffeomorphOpensTop ((𝓡∂ 1).prod I) (W.carrier ⊕ W'.carrier) ∞)
        (W.orientation.sum W'.orientation).preserves_diffeomorphOpensTop
      change Sum.map r r' x ∈ ((𝓡∂ 1).prod I).boundary (W.carrier ⊕ W'.carrier)
      rw [ModelWithCorners.boundary_disjointUnion]
      rcases x with x | x
      · exact Or.inl ⟨r x, hr x, rfl⟩
      · exact Or.inr ⟨r' x, hr' x, rfl⟩
  exact key

/-- Two disjoint copies of the 4-manifold `S¹ × (S¹ × D²)`, a bounding manifold of two disjoint
3-tori, have signature zero on every component. -/
theorem hasZeroSignature_sum_threeTorus :
    (SolidTorus.bounding.sum SolidTorus.bounding).HasZeroSignature := by
  obtain ⟨r, hr, ⟨F⟩⟩ := SolidTorus.exists_homotopy_boundary
  exact hasZeroSignature_sum_of_homotopy SolidTorus.bounding SolidTorus.bounding (by simp)
    r hr F r hr F

/-- The quantifier over open and closed subsets at work: two disjoint copies of
`S¹ × (S¹ × D²)` have an open and closed subset which is neither empty nor the whole, one of the
two copies, and this subset by itself has signature zero. -/
theorem exists_isSignature_proper_sum_threeTorus :
    ∃ U : TopologicalSpace.Opens (SolidTorus.bounding.sum SolidTorus.bounding).carrier,
      IsClosed (U : Set (SolidTorus.bounding.sum SolidTorus.bounding).carrier) ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧
        Manifold.IsSignature 1
          ((SolidTorus.bounding.sum SolidTorus.bounding).orientation.restrictOpens U) 0 := by
  obtain ⟨t⟩ : Nonempty SolidTorus.bounding.carrier := inferInstance
  refine ⟨Manifold.opensRangeInl SolidTorus.bounding.carrier SolidTorus.bounding.carrier,
    isClosed_range_inl, fun h => ?_, fun h => ?_, hasZeroSignature_sum_threeTorus _
      isClosed_range_inl⟩
  · have h1 : (Sum.inl t : SolidTorus.bounding.carrier ⊕ SolidTorus.bounding.carrier) ∈
        Manifold.opensRangeInl SolidTorus.bounding.carrier SolidTorus.bounding.carrier := ⟨t, rfl⟩
    rw [h] at h1
    exact h1
  · have h1 : (Sum.inr t : SolidTorus.bounding.carrier ⊕ SolidTorus.bounding.carrier) ∈
        Manifold.opensRangeInl SolidTorus.bounding.carrier SolidTorus.bounding.carrier := by
      rw [h]
      trivial
    obtain ⟨y, hy⟩ := h1
    exact Sum.inl_ne_inr hy

/-- If a disjoint union of two bounding 4-manifolds has signature zero on every component, so
has the first of them as a whole. -/
theorem isSignature_zero_of_hasZeroSignature_sum (W : Bounding I P o) (W' : Bounding I P' o')
    (h : (W.sum W').HasZeroSignature) : Manifold.IsSignature 1 W.orientation 0 := by
  have h1 : Manifold.IsSignature 1 ((W.orientation.sum W'.orientation).restrictOpens
      (Manifold.opensRangeInl W.carrier W'.carrier)) 0 :=
    h _ isClosed_range_inl
  exact h1.map_diffeomorph (Manifold.diffeomorphOpensRangeInl _ _ _).symm
    ((W.orientation.preserves_diffeomorphOpensRangeInl W'.orientation).of_inverse
      (Manifold.diffeomorphOpensRangeInl _ _ _).apply_symm_apply
      ((Manifold.diffeomorphOpensRangeInl _ _ _).mdifferentiable (by simp))
      ((Manifold.diffeomorphOpensRangeInl _ _ _).symm.mdifferentiable (by simp))) rfl

/-- **Signature zero on every open and closed piece is signature zero on every connected
component.**  A compact 4-manifold has finitely many components, each open and closed, and the
signature is additive over them. -/
theorem hasZeroSignature_iff_forall_connectedComponent [LocallyConnectedSpace H]
    (W : Bounding I P o) (hE : finrank ℝ E = 3) :
    W.HasZeroSignature ↔ ∀ (w : W.carrier) (U : TopologicalSpace.Opens W.carrier),
      (U : Set W.carrier) = connectedComponent w →
        Manifold.IsSignature 1 (W.orientation.restrictOpens U) 0 := by
  refine ⟨fun h w U hU => h U (hU ▸ isClosed_connectedComponent), fun h U hU => ?_⟩
  have : LocallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) H) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanHalfSpace 1 × H))
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) H) _
  let comp : W.carrier → TopologicalSpace.Opens W.carrier := fun w =>
    ⟨connectedComponent w, isOpen_connectedComponent⟩
  obtain ⟨s, hs⟩ := hU.isCompact.elim_finite_subcover (fun w : U => (connectedComponent w.1))
    (fun _ => isOpen_connectedComponent)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_connectedComponent⟩)
  have hclopen : IsClopen (U : Set W.carrier) := ⟨hU, U.isOpen⟩
  suffices key : ∀ t : Finset U, ∀ T : TopologicalSpace.Opens W.carrier,
      (T : Set W.carrier) = ⋃ w ∈ t, connectedComponent w.1 →
        Manifold.IsSignature 1 (W.orientation.restrictOpens T) 0 by
    refine key s U (Subset.antisymm hs (iUnion₂_subset fun w _ => ?_))
    exact hclopen.connectedComponent_subset w.2
  classical
  intro t
  induction t using Finset.induction with
  | empty =>
    intro T hT
    have : IsEmpty T := ⟨fun x => by simpa using hT.le x.2⟩
    exact (Manifold.SignatureTest.isSignature_of_isEmpty_iff (finrank_bounding hE)).2 rfl
  | insert a t ha ih =>
    intro T hT
    let R : TopologicalSpace.Opens W.carrier :=
      ⟨⋃ w ∈ t, connectedComponent w.1, isOpen_biUnion fun _ _ => isOpen_connectedComponent⟩
    rw [Finset.set_biUnion_insert] at hT
    by_cases hmem : a.1 ∈ R
    · refine ih T (hT.trans (union_eq_right.2 ?_))
      obtain ⟨w, hw, haw⟩ := mem_iUnion₂.1 hmem
      rw [← connectedComponent_eq haw]
      exact subset_iUnion₂_of_subset w hw subset_rfl
    · have hd : Disjoint (comp a.1 : Set W.carrier) R := disjoint_left.2 fun x hx hxR => by
        obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hxR
        refine hmem (mem_iUnion₂.2 ⟨w, hw, ?_⟩)
        rw [connectedComponent_eq hxw, ← connectedComponent_eq hx]
        exact mem_connectedComponent
      have := W.isSignature_add (U := comp a.1) (V := R) (T := T) isClosed_connectedComponent
        (isClosed_biUnion_finset fun _ _ => isClosed_connectedComponent) hd hT (h a.1 _ rfl)
        (ih R rfl)
      simpa using this

end ZeroSignature

/-! ### Gluings and products of 1-morphisms -/

section Hom

open ClosedOrientedManifold (empty)

variable {A B C : CSig.Obj}

/-- The surface and the bounding 3-manifold of a gluing of two 1-morphisms are covered by the
two pieces. -/
theorem range_union_of_isGluing {f : CSig.Hom A B} {g : CSig.Hom B C} {h : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) :
    range a₁ ∪ range a₂ = univ ∧ range k₁ ∪ range k₂ = univ :=
  ⟨hh.1.range_union, hh.2.1.2.2.1.1⟩

/-- The bounding surface of the middle object lies in the bounding 3-manifolds of both pieces
of a gluing, and the two inclusions agree on it. -/
theorem apply_boundaryIncl_of_isGluing {f : CSig.Hom A B} {g : CSig.Hom B C} {h : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) (p : B.bounding.carrier) :
    k₁ (f.boundaryIncl (f.inclOut p)) = k₂ (g.boundaryIncl (g.inclIn p)) :=
  (hh.2.1.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩

/-- **The boundary of a composite is determined.**  A map between the bounding 3-manifolds of two
gluings of `f` and `g` which respects the inclusions of the two pieces takes the closed-up surface
of the one to that of the other: the bounding surface of the source, the two surfaces and the
bounding surface of the target, each by its own inclusion. -/
theorem apply_boundaryIncl_of_isGluing_isGluing {f : CSig.Hom A B} {g : CSig.Hom B C}
    {h h' : CSig.Hom A C} {a₁ : f.bordism.carrier → h.bordism.carrier}
    {a₂ : g.bordism.carrier → h.bordism.carrier} {k₁ : f.bounding.carrier → h.bounding.carrier}
    {k₂ : g.bounding.carrier → h.bounding.carrier} {b₁ : f.bordism.carrier → h'.bordism.carrier}
    {b₂ : g.bordism.carrier → h'.bordism.carrier} {l₁ : f.bounding.carrier → h'.bounding.carrier}
    {l₂ : g.bounding.carrier → h'.bounding.carrier} (hh : f.IsGluing g h a₁ a₂ k₁ k₂)
    (hh' : f.IsGluing g h' b₁ b₂ l₁ l₂) {e : h.bounding.carrier → h'.bounding.carrier}
    (he₁ : ∀ p, e (k₁ p) = l₁ p) (he₂ : ∀ q, e (k₂ q) = l₂ q) :
    ((∀ p, e (h.boundaryIncl (h.inclIn p)) = h'.boundaryIncl (h'.inclIn p)) ∧
      ∀ p, e (h.boundaryIncl (h.inclOut p)) = h'.boundaryIncl (h'.inclOut p)) ∧
    (∀ p, e (h.boundaryIncl (h.inclBordism (a₁ p))) = h'.boundaryIncl (h'.inclBordism (b₁ p))) ∧
      ∀ q, e (h.boundaryIncl (h.inclBordism (a₂ q))) = h'.boundaryIncl (h'.inclBordism (b₂ q)) := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hh
  obtain ⟨-, -, h1', h2', h3', h4'⟩ := hh'
  exact ⟨⟨fun p => by rw [h1, he₁, h1'], fun p => by rw [h4, he₂, h4']⟩,
    fun p => by rw [h2, he₁, h2'], fun q => by rw [h3, he₂, h3']⟩

/-- The bounding surface of a non-empty target lies in the closed-up surface of a gluing also by
another inclusion, twisted by a diffeomorphism which is the identity near the boundary.  With it
the same surface and the same bounding 3-manifold are not a gluing by the same maps. -/
theorem exists_not_isGluing_inclOut [Nonempty C.manifold.carrier] {f : CSig.Hom A B}
    {g : CSig.Hom B C} {h : CSig.Hom A C} {a₁ : f.bordism.carrier → h.bordism.carrier}
    {a₂ : g.bordism.carrier → h.bordism.carrier} {k₁ : f.bounding.carrier → h.bounding.carrier}
    {k₂ : g.bounding.carrier → h.bounding.carrier} (hh : f.IsGluing g h a₁ a₂ k₁ k₂) :
    ∃ (i : C.bounding.reverse.carrier → h.closed.carrier)
      (hi : CSig.IsClosedUpSurface A.bounding h.bordism C.bounding h.closed h.inclIn
        h.inclBordism i),
      ¬ f.IsGluing g { h with inclOut := i, isClosedUp := hi } a₁ a₂ k₁ k₂ := by
  obtain ⟨i, hne, hi⟩ := h.isClosedUp.exists_ne
  refine ⟨i, hi, fun hh' => hne (funext fun p => ?_)⟩
  exact (Prod.mk.inj (h.bounding.injective_targetCollar
    ((hh'.2.2.2.2.2 p).trans (hh.2.2.2.2.2 p).symm))).2

variable [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier] [IsEmpty C.manifold.carrier]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (1 + 1)) X] [IsManifold (𝓡∂ (1 + 1)) ∞ X]
  [BoundarylessManifold (𝓡∂ (1 + 1)) X] (o : Manifold.Orientation (𝓡∂ (1 + 1)) X)
  (V : TwoBordism (emptyBordism (empty 1) (empty 1)) (BordismB.ofClosed X o))
  (hV : IsComponentwise fun p : X => V.targetCollar (Manifold.halfLineMk 0, p))

/-- A closed surface with a bounding 3-manifold, glued to a 1-morphism without points, is the
closed surface with the same bounding 3-manifold. -/
theorem isGluing_ofClosed (g : CSig.Hom B C) [IsEmpty g.bounding.carrier]
    (a₂ : g.bordism.carrier → X) (k₂ : g.bounding.carrier → V.carrier) :
    (CSig.Hom.ofClosed A B X o V hV).IsGluing g (CSig.Hom.ofClosed A C X o V hV) id a₂ id k₂ := by
  have hg : IsEmpty g.bordism.carrier :=
    ⟨fun p => isEmptyElim (g.bounding.targetCollar (Manifold.halfLineMk 0, g.inclBordism p))⟩
  have hA := A.isEmpty_bounding
  have hC : IsEmpty C.bounding.reverse.carrier := C.isEmpty_bounding
  obtain rfl : a₂ = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  obtain rfl : k₂ = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  exact ⟨isGluing_ofClosed_left X o g.bordism, isPieceGluing_of_isEmpty_right _ _ _ _,
    fun p => isEmptyElim p, fun _ => rfl, fun p => isEmptyElim p, fun p => isEmptyElim p⟩

omit [IsEmpty B.manifold.carrier] in
/-- The torus with the solid torus is not a gluing of two 1-morphisms without points. -/
theorem not_isGluing_torus (f : CSig.Hom A B) (g : CSig.Hom B C) [IsEmpty f.bounding.carrier]
    [IsEmpty g.bounding.carrier] (a₁ : f.bordism.carrier → (SolidTorus.hom A C).bordism.carrier)
    (a₂ : g.bordism.carrier → (SolidTorus.hom A C).bordism.carrier)
    (k₁ : f.bounding.carrier → (SolidTorus.hom A C).bounding.carrier)
    (k₂ : g.bounding.carrier → (SolidTorus.hom A C).bounding.carrier) :
    ¬ f.IsGluing g (SolidTorus.hom A C) a₁ a₂ k₁ k₂ := fun hh => by
  obtain ⟨x⟩ : Nonempty (SolidTorus.hom A C).bounding.carrier :=
    SolidTorus.connectedSpace_solidTorus.toNonempty
  rcases ((range_union_of_isGluing hh).2 ▸ mem_univ x : x ∈ range k₁ ∪ range k₂) with
    ⟨p, -⟩ | ⟨p, -⟩
  · exact isEmptyElim p
  · exact isEmptyElim p

/-- A product over an object without points has no points: the torus with the solid torus is
not a product. -/
theorem not_isProductOver_torus (Φ : A.bounding.carrier → C.bounding.carrier) :
    ¬ (SolidTorus.hom A C).IsProductOver Φ := by
  rintro ⟨φ, c, e, -⟩
  have hA := A.isEmpty_bounding
  obtain ⟨x⟩ : Nonempty (SolidTorus.hom A C).bounding.carrier :=
    SolidTorus.connectedSpace_solidTorus.toNonempty
  exact isEmptyElim (e.symm x).2

/-- The 1-morphism without points is a product over the object without points. -/
theorem isProductOver_empty (Φ : A.bounding.carrier → C.bounding.carrier) :
    (CSig.Hom.empty A C).IsProductOver Φ := by
  have hA := A.isEmpty_bounding
  have h1 := (CSig.Hom.empty A C).isEmpty_bordism
  have h2 := (CSig.Hom.empty A C).isEmpty_bounding
  exact ⟨fun x => isEmptyElim x,
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }, Homeomorph.empty,
    ⟨fun x => isEmptyElim x, fun _ x => isEmptyElim x, fun _ x => isEmptyElim x⟩,
    fun q => isEmptyElim q, fun p => isEmptyElim p, fun p => isEmptyElim p,
    fun _ y => isEmptyElim y⟩

/-- In a product, the map of bounding surfaces which reads the outgoing end is injective. -/
theorem injective_of_isProductOver {A C : CSig.Obj} {h : CSig.Hom A C}
    {Φ : A.bounding.carrier → C.bounding.carrier} (hh : h.IsProductOver Φ) : Injective Φ := by
  obtain ⟨φ, c, e, -, -, -, h1, -⟩ := hh
  intro p p' hp
  have := e.injective ((h1 p).trans ((congrArg (fun q => h.boundaryIncl (h.inclOut q)) hp).trans
    (h1 p').symm))
  exact (Prod.mk.inj this).2

/-- **The outgoing end of a product is read by one map.**  The map which reads the outgoing end of
the surface of a product is the restriction of the map of bounding surfaces. -/
theorem exists_isProduct_of_isProductOver {A C : CSig.Obj} {h : CSig.Hom A C}
    {Φ : A.bounding.carrier → C.bounding.carrier} (hh : h.IsProductOver Φ) :
    ∃ φ c, IsProduct h.bordism φ c ∧
      ∀ y, C.bounding.outEnd (φ y) = Φ (A.bounding.outEnd y) := by
  obtain ⟨φ, c, e, hc, -, -, h1, hu⟩ := hh
  refine ⟨φ, c, hc, fun y => ?_⟩
  have hend : h.bordism.outEnd (φ y) = c (1, y) :=
    hc.2.2 (Manifold.halfLineMk 0) y 1 (by simp [Manifold.halfLineMk])
  have hinj : Injective h.inclOut := by
    obtain ⟨G, a₁, a₂, d, -, hd, -⟩ := h.isClosedUp
    exact hd.2.1.2
  refine hinj ((h.inclOut_outEnd (φ y)).trans ?_)
  rw [hend]
  exact congrArg Prod.snd (h.bounding.injective_targetCollar ((hu 1 y).symm.trans (h1 _)))

/-- **The surface of an identity is the cylinder, with both ends read by the identity**: in a
product over the identity map of the bounding surface no other map reads the outgoing end. -/
theorem exists_isProduct_id_of_isProductOver_id {A : CSig.Obj} {h : CSig.Hom A A}
    (hh : h.IsProductOver id) : ∃ c, IsProduct h.bordism id c := by
  obtain ⟨φ, c, hc, hφ⟩ := exists_isProduct_of_isProductOver hh
  have hi : Injective A.bounding.outEnd := fun y y' hy =>
    congrArg Prod.snd (A.bounding.injective_outCollar hy)
  obtain rfl : φ = id := funext fun y => hi (hφ y)
  exact ⟨c, hc⟩

end Hom

/-! ### Gluings of representatives of 2-morphisms -/

section TwoHom

variable {A B C : CSig.Obj} (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)
  (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X o)
  (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p))

/-- A closed 3-manifold with a bounding 4-manifold, glued vertically to a representative without
points, is the closed 3-manifold with the same bounding 4-manifold. -/
theorem isVerticalGluing_ofClosed (f g h : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty h.closed.carrier] (y : CSig.TwoHom g h)
    [IsEmpty y.bounding.carrier] :
    (CSig.TwoHom.ofClosed f g X o W hW).IsVerticalGluing y
      (CSig.TwoHom.ofClosed f h X o W hW) := by
  have h1 := f.isEmpty_manifold_source
  have h2 := f.isEmpty_manifold_target
  have h3 := f.isEmpty_bordism
  have h4 := g.isEmpty_bordism
  have h5 := h.isEmpty_bordism
  have h6 := y.isEmpty_bordism
  have h7 := f.isEmpty_bounding
  have h8 := h.isEmpty_bounding
  have h9 := f.isEmpty_bounding_source
  have h10 := f.isEmpty_bounding_target
  exact ⟨id, fun w => isEmptyElim w, id, fun w => isEmptyElim w, id, id,
    TwoBordism.isVerticalGluing_ofClosed_left X o y.bordism,
    isPieceGluing_of_isEmpty_right _ _ _ _, fun p => isEmptyElim p, fun p => isEmptyElim p,
    fun _ => rfl, fun p => isEmptyElim p, fun _ p => isEmptyElim p, fun _ p => isEmptyElim p⟩

/-- A closed 3-manifold with a bounding 4-manifold, glued horizontally to a representative
without points, is the closed 3-manifold with the same bounding 4-manifold. -/
theorem isHorizontalGluing_ofClosed {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    {h h' : CSig.Hom A C} [IsEmpty f.closed.carrier] [IsEmpty f'.closed.carrier]
    [IsEmpty h.closed.carrier] [IsEmpty h'.closed.carrier]
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier} (hh : f.IsGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsGluing g' h' b₁ b₂ l₁ l₂) (y : CSig.TwoHom g g') [IsEmpty y.bounding.carrier] :
    (CSig.TwoHom.ofClosed f f' X o W hW).IsHorizontalGluing y
      (CSig.TwoHom.ofClosed h h' X o W hW) a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ := by
  have h1 := f.isEmpty_manifold_source
  have h2 := f.isEmpty_manifold_target
  have h2' := h.isEmpty_manifold_target
  have h3 := f.isEmpty_bordism
  have h4 := f'.isEmpty_bordism
  have h5 := h.isEmpty_bordism
  have h5' := h'.isEmpty_bordism
  have h6 := y.isEmpty_bordism
  have h7 := f.isEmpty_bounding
  have h8 := f'.isEmpty_bounding
  have h9 := y.isEmpty_bounding_source
  have h10 := y.isEmpty_bounding_target
  have h11 := f.isEmpty_bounding_source
  have h12 : IsEmpty C.bounding.reverse.carrier := h.isEmpty_bounding_target
  exact ⟨id, fun w => isEmptyElim w, id, fun w => isEmptyElim w,
    TwoBordism.isHorizontalGluing_ofClosed_left X o hh.1 hh'.1 y.bordism,
    isPieceGluing_of_isEmpty_right _ _ _ _, fun p => isEmptyElim p, fun p => isEmptyElim p,
    fun p => isEmptyElim p, fun p => isEmptyElim p, fun _ => rfl, fun p => isEmptyElim p,
    fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩

variable {f g h : CSig.Hom A B}

/-- The class of bordisms under the class of a representative is the class of its bordism. -/
theorem bordismClass_mk (x : CSig.TwoHom f g) :
    (CSig.TwoClass.mk x).bordismClass = TwoBordism.Class.mk x.bordism :=
  rfl

/-- Forgetting the bounding manifolds, a vertical composite of 2-morphisms is a vertical
composite of classes of bordisms. -/
theorem bordismClass_isVComp {a : CSig.TwoClass f g} {b : CSig.TwoClass g h}
    {c : CSig.TwoClass f h} (hc : a.IsVComp b c) :
    TwoBordism.Class.IsVComp a.bordismClass b.bordismClass c.bordismClass := by
  obtain ⟨x, y, z, rfl, rfl, rfl, j₁, j₂, -, -, -, -, hg, -⟩ := hc
  exact ⟨x.bordism, y.bordism, z.bordism, j₁, j₂, rfl, rfl, rfl, hg⟩

/-- Forgetting the bounding manifolds, a horizontal composite of 2-morphisms is a horizontal
composite of classes of bordisms. -/
theorem bordismClass_isHComp {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier} {a : CSig.TwoClass f f'}
    {b : CSig.TwoClass g g'} {c : CSig.TwoClass h h'}
    (hc : CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a b c) :
    TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ a.bordismClass b.bordismClass c.bordismClass := by
  obtain ⟨x, y, z, rfl, rfl, rfl, j, j', -, -, hg, -⟩ := hc
  exact ⟨x.bordism, y.bordism, z.bordism, j, j', rfl, rfl, rfl, hg⟩

/-- A 2-morphism of signature weight zero has a representative whose bounding 4-manifold, as a
whole, has signature zero. -/
theorem exists_isSignature_of_hasZeroSignature {c : CSig.TwoClass f g} (hc : c.HasZeroSignature) :
    ∃ x : CSig.TwoHom f g, CSig.TwoClass.mk x = c ∧
      Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0 := by
  obtain ⟨x, hx, h0⟩ := hc
  exact ⟨x, hx, h0 ⊤ isClosed_univ⟩

variable [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier] [IsEmpty h.closed.carrier]

/-- The class of a closed 3-manifold with a bounding 4-manifold is a vertical composite of
itself and the class of a representative without points. -/
theorem isVComp_mk_ofClosed (y : CSig.TwoHom g h) [IsEmpty y.bounding.carrier] :
    (CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X o W hW)).IsVComp (CSig.TwoClass.mk y)
      (CSig.TwoClass.mk (CSig.TwoHom.ofClosed f h X o W hW)) :=
  ⟨_, _, _, rfl, rfl, rfl, isVerticalGluing_ofClosed X o W hW f g h y⟩

omit [IsEmpty g.closed.carrier] in
/-- The class of the 3-torus is not a vertical composite of the classes of two representatives
without points: a gluing of two manifolds without points has no points. -/
theorem not_isVComp_threeTorus (x : CSig.TwoHom f g) (y : CSig.TwoHom g h)
    [IsEmpty x.bounding.carrier] [IsEmpty y.bounding.carrier] :
    ¬ (CSig.TwoClass.mk x).IsVComp (CSig.TwoClass.mk y)
      (CSig.TwoClass.mk (SolidTorus.twoHom f h)) := fun hc => by
  obtain ⟨W₁, W₂, Y, j₁, j₂, h₁, h₂, h₃, hg⟩ := bordismClass_isVComp hc
  obtain ⟨ψ₁, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h₁
  obtain ⟨ψ₂, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h₂
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h₃
  have e₁ := x.isEmpty_bordism
  have e₂ := y.isEmpty_bordism
  obtain ⟨t⟩ : Nonempty (SolidTorus.twoHom f h).bordism.carrier := SolidTorus.nonempty_threeTorus
  rcases (hg.1.2.2.1.1 ▸ mem_univ (ψ.symm t) : ψ.symm t ∈ range j₁ ∪ range j₂) with
    ⟨p, -⟩ | ⟨p, -⟩
  · exact isEmptyElim (ψ₁ p)
  · exact isEmptyElim (ψ₂ p)

/-- **The 3-torus has signature weight zero** for the bounding 4-manifold `S¹ × (S¹ × D²)`. -/
theorem hasZeroSignature_mk_threeTorus :
    (CSig.TwoClass.mk (SolidTorus.twoHom f g)).HasZeroSignature :=
  ⟨_, rfl, hasZeroSignature_bounding_threeTorus⟩

/-- **Gluing bounding manifolds is rigid.**  The 4-manifold `S¹ × (S¹ × D²)` of weight zero is
glued, with its own orientation, from itself and the empty 4-manifold; it is not glued from them
with either orientation reversed, and it is not two overlapping copies of itself. -/
theorem hasZeroSignature_and_rigid_threeTorus :
    (CSig.TwoClass.mk (SolidTorus.twoHom f g)).HasZeroSignature ∧
    (let x := SolidTorus.twoHom f g
     let e := CSig.TwoHom.empty g g
     let IB := (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
     let J := (𝓡∂ 1).prod (𝓡∂ (1 + 1))
     ¬ IsPieceGluing IB J x.collarTarget e.collarSource (-x.bounding.orientation)
         e.bounding.orientation x.bounding.orientation id (fun b => isEmptyElim b) ∧
       ¬ IsPieceGluing IB J x.collarTarget e.collarSource x.bounding.orientation
         e.bounding.orientation (-x.bounding.orientation) id (fun b => isEmptyElim b) ∧
       ¬ IsPieceGluing IB J x.collarTarget x.collarTarget x.bounding.orientation
         x.bounding.orientation x.bounding.orientation id id) := by
  refine ⟨hasZeroSignature_mk_threeTorus, ?_⟩
  intro x e IB J
  have := g.isEmpty_bounding
  obtain ⟨p⟩ : Nonempty SolidTorus.ThreeTorus := SolidTorus.nonempty_threeTorus
  let w : x.bounding.carrier := SolidTorus.bounding.collar (Manifold.halfLineMk 0, p)
  have hw : w ∉ x.collarTarget '' {q | q.1.1 0 = 0} := fun ⟨q, _⟩ => isEmptyElim q.2
  have : Nonempty x.bounding.carrier := ⟨w⟩
  have hg := isPieceGluing_of_isEmpty_right (I := IB) (J := J) x.collarTarget e.collarSource
    e.bounding.orientation x.bounding.orientation
  exact ⟨not_isPieceGluing_neg hg w hw, not_isPieceGluing_neg_target hg w hw,
    not_isPieceGluing_id_id _ _ _ _ _⟩

/-- The class of the representative without points has signature weight zero. -/
theorem hasZeroSignature_mk_empty : (CSig.TwoClass.mk (CSig.TwoHom.empty f g)).HasZeroSignature :=
  ⟨_, rfl, hasZeroSignature_of_isEmpty _ (by simp)⟩

omit [IsEmpty g.closed.carrier] in
/-- The signature weight does not decide a vertical composite: the classes of two
representatives without points and the class of the 3-torus have signature weight zero, all
three, and the third is not a vertical composite of the first two. -/
theorem hasZeroSignature_and_not_isVComp_threeTorus (x : CSig.TwoHom f g) (y : CSig.TwoHom g h)
    [IsEmpty x.bounding.carrier] [IsEmpty y.bounding.carrier] :
    (CSig.TwoClass.mk x).HasZeroSignature ∧ (CSig.TwoClass.mk y).HasZeroSignature ∧
      (CSig.TwoClass.mk (SolidTorus.twoHom f h)).HasZeroSignature ∧
      ¬ (CSig.TwoClass.mk x).IsVComp (CSig.TwoClass.mk y)
        (CSig.TwoClass.mk (SolidTorus.twoHom f h)) :=
  ⟨⟨x, rfl, hasZeroSignature_of_isEmpty _ (by simp)⟩,
    ⟨y, rfl, hasZeroSignature_of_isEmpty _ (by simp)⟩, hasZeroSignature_mk_threeTorus,
    not_isVComp_threeTorus x y⟩

omit [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier] [IsEmpty h.closed.carrier] in
/-- If the bounding 4-manifold of `z` is glued from the bounding 4-manifolds of two
representatives `x` and `y` without points, along the bounding 3-manifold of the middle
1-morphism as in a vertical gluing, then it has no points, and the class of `z` has signature
weight zero. -/
theorem hasZeroSignature_mk_of_isPieceGluing (x : CSig.TwoHom f g) (y : CSig.TwoHom g h)
    (z : CSig.TwoHom f h) [IsEmpty x.bounding.carrier] [IsEmpty y.bounding.carrier]
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hz : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂) :
    IsEmpty z.bounding.carrier ∧ (CSig.TwoClass.mk z).HasZeroSignature := by
  have hW : IsEmpty z.bounding.carrier := isEmpty_of_isPieceGluing hz
  exact ⟨hW, z, rfl, hasZeroSignature_of_isEmpty _ (by simp)⟩

/-- Two disjoint 3-tori have signature weight zero for the bounding 4-manifold made of two
disjoint copies of `S¹ × (S¹ × D²)`.  This 4-manifold is not connected: it has an open and
closed subset which is neither empty nor the whole, and that subset by itself has signature
zero. -/
theorem hasZeroSignature_mk_twoHomSum :
    (CSig.TwoClass.mk (SolidTorus.twoHomSum f g)).HasZeroSignature ∧
      ∃ U : TopologicalSpace.Opens (SolidTorus.twoHomSum f g).bounding.carrier,
        IsClosed (U : Set (SolidTorus.twoHomSum f g).bounding.carrier) ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧
          Manifold.IsSignature 1
            ((SolidTorus.twoHomSum f g).bounding.orientation.restrictOpens U) 0 :=
  ⟨⟨_, rfl, hasZeroSignature_sum_threeTorus⟩, exists_isSignature_proper_sum_threeTorus⟩

omit [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier] in
/-- A 2-morphism of signature weight zero has a representative each connected component of whose
bounding 4-manifold has signature zero: the weight is asked of every component, not of the
4-manifold as a whole only. -/
theorem exists_isSignature_connectedComponent_of_hasZeroSignature {c : CSig.TwoClass f g}
    (hc : c.HasZeroSignature) :
    ∃ x : CSig.TwoHom f g, CSig.TwoClass.mk x = c ∧
      ∀ w : x.bounding.carrier, ∃ U : TopologicalSpace.Opens x.bounding.carrier,
        (U : Set x.bounding.carrier) = connectedComponent w ∧
          Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) 0 := by
  obtain ⟨x, hx, h0⟩ := hc
  have hH : LocallyConnectedSpace (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1)))) :=
    inferInstanceAs (LocallyConnectedSpace
      (EuclideanHalfSpace 1 × EuclideanHalfSpace 1 × EuclideanHalfSpace (1 + 1)))
  have hlc : LocallyConnectedSpace x.bounding.carrier :=
    ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1)))) _
  exact ⟨x, hx, fun w => ⟨⟨connectedComponent w, isOpen_connectedComponent⟩, rfl,
    h0 _ isClosed_connectedComponent⟩⟩

end TwoHom

/-! ### Composites of closed 3-manifolds -/

section Side

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [IsManifold J ∞ F] [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space M] [T2Space N]

/-- Along a piece without points, two manifolds are glued to their disjoint union. -/
theorem isSeamGluing_sum_of_isEmpty [IsEmpty F] (c₁ : EuclideanHalfSpace 1 × F → M)
    (c₂ : EuclideanHalfSpace 1 × F → N) (oM : Manifold.Orientation I M)
    (oN : Manifold.Orientation I N) :
    IsSeamGluing I J c₁ c₂ oM oN (oM.sum oN) Sum.inl Sum.inr :=
  ⟨⟨continuous_inl, continuous_inr⟩, ⟨Sum.inl_injective, Sum.inr_injective⟩,
    ⟨range_inl_union_range_inr, fun _ _ =>
      ⟨fun h => absurd h Sum.inl_ne_inr, fun ⟨y, _⟩ => isEmptyElim y⟩⟩,
    fun a _ => ⟨isLocalDiffeomorphAt_inl a, Manifold.Orientation.preserves_inl oM oN a⟩,
    fun b _ => ⟨isLocalDiffeomorphAt_inr b, Manifold.Orientation.preserves_inr oM oN b⟩,
    fun y => isEmptyElim y, isFaceCollar_of_isEmpty c₁, isFaceCollar_of_isEmpty c₂⟩

end Side

section ClosedComposite

variable {A B : CSig.Obj} (X Y : Type)
  [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Y]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ Y]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Y]
  (oX : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)
  (oY : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Y)
  (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X oX)
  (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p))
  (W' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Y oY)
  (hW' : IsComponentwise fun p : Y => W'.collar (Manifold.halfLineMk 0, p))

/-- **The composite of closed 3-manifolds is their disjoint union.**  Two closed 3-manifolds with
bounding 4-manifolds, as representatives between 1-morphisms without points, have a vertical
gluing: the two 3-manifolds side by side, with the two 4-manifolds side by side. -/
theorem isVComp_mk_ofClosed_sum (f g h : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty h.closed.carrier] :
    (CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X oX W hW)).IsVComp
      (CSig.TwoClass.mk (CSig.TwoHom.ofClosed g h Y oY W' hW'))
      (CSig.TwoClass.mk (CSig.TwoHom.ofClosed f h (X ⊕ Y) (oX.sum oY) (W.sum W')
        (Bounding.isComponentwise_sum W W' hW hW'))) := by
  have h1 := f.isEmpty_manifold_source
  have h2 := f.isEmpty_manifold_target
  have h3 := f.isEmpty_bordism
  have h4 := g.isEmpty_bordism
  have h5 := h.isEmpty_bordism
  have h6 := g.isEmpty_bounding
  have h7 := f.isEmpty_bounding
  have h8 := h.isEmpty_bounding
  have h9 := f.isEmpty_bounding_source
  have h10 := f.isEmpty_bounding_target
  exact ⟨_, _, _, rfl, rfl, rfl, Sum.inl, Sum.inr, Sum.inl, Sum.inr, id, id,
    ⟨isSeamGluing_sum_of_isEmpty _ _ oX oY, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, id, id, 1, one_pos,
      fun _ _ x => isEmptyElim x, fun _ _ y => isEmptyElim y⟩,
    isPieceGluing_of_isSeamGluing (isSeamGluing_sum_of_isEmpty _ _ W.orientation W'.orientation),
    fun p => isEmptyElim p, fun p => isEmptyElim p, fun _ => rfl, fun _ => rfl,
    fun _ p => isEmptyElim p, fun _ p => isEmptyElim p⟩

end ClosedComposite

/-! ### The signature weight belongs to the class -/

section Invariance

variable {A B : CSig.Obj} {f g : CSig.Hom A B}

/-- Cobordant bounding 4-manifolds, one connected piece for each component of the boundary, have
signature zero on every component together. -/
theorem hasZeroSignature_iff_of_equiv {x y : CSig.TwoHom f g} (h : x.Equiv y) :
    x.bounding.HasZeroSignature ↔ y.bounding.HasZeroSignature :=
  h.hasZeroSignature_iff

/-- **The choice of representative is harmless**: a class has signature weight zero exactly when
any given representative of it has signature zero on every component. -/
theorem hasZeroSignature_mk_iff (x : CSig.TwoHom f g) :
    (CSig.TwoClass.mk x).HasZeroSignature ↔ x.bounding.HasZeroSignature :=
  CSig.TwoClass.hasZeroSignature_mk_iff x

/-- All representatives of a class of signature weight zero have signature zero on every
component. -/
theorem hasZeroSignature_of_mk_eq {c : CSig.TwoClass f g} (hc : c.HasZeroSignature)
    {x : CSig.TwoHom f g} (hx : CSig.TwoClass.mk x = c) : x.bounding.HasZeroSignature :=
  (hasZeroSignature_mk_iff x).1 (hx ▸ hc)

/-- The signature of the whole 4-manifold is that of its open subset `⊤`. -/
theorem isSignature_restrictOpens_top_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) (s : ℤ) :
    Manifold.IsSignature 1 (o.restrictOpens ⊤) s ↔ Manifold.IsSignature 1 o s :=
  ⟨fun h => h.map_diffeomorph (Manifold.diffeomorphOpensTop I M ∞).symm
      (o.restrictOpens_preserves ⊤) rfl,
    fun h => h.map_diffeomorph (Manifold.diffeomorphOpensTop I M ∞)
      o.preserves_diffeomorphOpensTop rfl⟩

/-- Two representatives of one class have bounding 4-manifolds of the same signature. -/
theorem isSignature_iff_of_mk_eq_mk {x y : CSig.TwoHom f g}
    (h : CSig.TwoClass.mk x = CSig.TwoClass.mk y) (s : ℤ) :
    Manifold.IsSignature 1 x.bounding.orientation s ↔
      Manifold.IsSignature 1 y.bounding.orientation s := by
  rw [← isSignature_restrictOpens_top_iff, CSig.TwoClass.isSignature_iff_of_mk_eq_mk h,
    isSignature_restrictOpens_top_iff]

/-- A bounding 4-manifold of signature `s ≠ 0` and no other has not signature zero on every
component, and neither has its class. -/
theorem not_hasZeroSignature_mk_of_isSignature (x : CSig.TwoHom f g) {s : ℤ}
    (hs : ∀ t, Manifold.IsSignature 1 x.bounding.orientation t ↔ t = s) (h0 : s ≠ 0) :
    ¬ (CSig.TwoClass.mk x).HasZeroSignature := fun h =>
  h0 ((hs 0).1 ((isSignature_restrictOpens_top_iff _ 0).1
    ((hasZeroSignature_mk_iff x).1 h ⊤ isClosed_univ))).symm

/-- The bounding 4-manifold `S¹ × (S¹ × D²)` of the 3-torus has signature zero and no other: it
is a 4-manifold with points of the weight asked for, and of no other weight. -/
theorem isSignature_bounding_threeTorus_iff (s : ℤ) :
    Manifold.IsSignature 1 (SolidTorus.bounding.orientation.restrictOpens ⊤) s ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ isSignature_top_of_hasZeroSignature _
    hasZeroSignature_bounding_threeTorus⟩
  obtain ⟨r, hr, ⟨F⟩⟩ := SolidTorus.exists_homotopy_boundary
  exact ((isSignature_restrictOpens_top_iff _ s).1 h).eq_zero_of_homotopy r hr F

/-- **The same 3-manifold with two bounding manifolds of signature zero gives one 2-morphism.**
For a surface `W` making the torus with a disc, the 3-torus with `S¹ × (S¹ × W)` and the 3-torus
with `S¹ × (S¹ × D²)` are one 2-morphism, of weight zero, and so both 4-manifolds have signature
zero on every component. -/
theorem exists_hasZeroSignature_circleProd :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle)
      (x : CSig.TwoHom SignatureSanity.emptyHom SignatureSanity.emptyHom),
      Nonempty (x.bounding.carrier ≃ₜ Circle × (Circle × W.carrier)) ∧
        CSig.TwoClass.mk x = CSig.TwoClass.mk SignatureSanity.threeTorusTwoHom ∧
        x.bounding.HasZeroSignature := by
  obtain ⟨W, -, -, x, -, -, hx, -, he⟩ := SignatureSanity.exists_equiv_threeTorusTwoHom
  exact ⟨W, x, hx, he, hasZeroSignature_of_mk_eq
    ⟨SignatureSanity.threeTorusTwoHom, he.symm, hasZeroSignature_bounding_threeTorus⟩ rfl⟩

/-- **The same 3-manifold with two signatures gives two 2-morphisms.**  Real projective 3-space
has connected bounding 4-manifolds of signature `1` and of signature `-1`: the two 2-morphisms
have the same class of bordisms, are different, and neither has signature weight zero. -/
theorem exists_bordismClass_eq_and_ne (f g : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] :
    ∃ x y : CSig.TwoHom f g,
      (CSig.TwoClass.mk x).bordismClass = (CSig.TwoClass.mk y).bordismClass ∧
        (∀ s, Manifold.IsSignature 1 x.bounding.orientation s ↔ s = 1) ∧
        (∀ s, Manifold.IsSignature 1 y.bounding.orientation s ↔ s = -1) ∧
        CSig.TwoClass.mk x ≠ CSig.TwoClass.mk y ∧
        ¬ (CSig.TwoClass.mk x).HasZeroSignature ∧ ¬ (CSig.TwoClass.mk y).HasZeroSignature := by
  obtain ⟨o, W, W', hW, hW', hs, hs'⟩ := SignatureQuadric.exists_bounding
  have : ConnectedSpace SignatureQuadric.Projective := inferInstance
  let x := CSig.TwoHom.ofClosed f g SignatureQuadric.Projective o W
    (SignatureSanity.isComponentwise_of_connectedSpace _)
  let y := CSig.TwoHom.ofClosed f g SignatureQuadric.Projective o W'
    (SignatureSanity.isComponentwise_of_connectedSpace _)
  refine ⟨x, y, rfl, hs, hs', fun h => ?_,
    not_hasZeroSignature_mk_of_isSignature x hs one_ne_zero,
    not_hasZeroSignature_mk_of_isSignature y hs' (by norm_num)⟩
  have h1 := (hs' 1).1 ((isSignature_iff_of_mk_eq_mk h 1).1 ((hs 1).2 rfl))
  norm_num at h1

/-- **The total signature does not decide the weight.**  Two copies of real projective 3-space
with opposite orientations bound two copies of one 4-manifold with opposite orientations: the
signature of the whole is `0`, that of the first component is `1`, and the 2-morphism has not
signature weight zero. -/
theorem exists_isSignature_zero_and_not_hasZeroSignature (f g : CSig.Hom A B)
    [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier] :
    ∃ x : CSig.TwoHom f g, Manifold.IsSignature 1 x.bounding.orientation 0 ∧
      (∃ U : TopologicalSpace.Opens x.bounding.carrier, IsClosed (U : Set x.bounding.carrier) ∧
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) 1) ∧
      ¬ (CSig.TwoClass.mk x).HasZeroSignature := by
  obtain ⟨o, W, -, hW, -, hs, -⟩ := SignatureQuadric.exists_bounding
  let V : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SignatureQuadric.Projective (-o) :=
    { carrier := W.carrier
      orientation := -W.orientation
      collar := W.collar
      isLocalDiffeomorph_collar := W.isLocalDiffeomorph_collar
      injective_collar := W.injective_collar
      reverses_collar := by
        rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_reverses_iff]
        exact W.reverses_collar
      boundary_eq := W.boundary_eq }
  let x := CSig.TwoHom.ofClosed f g (SignatureQuadric.Projective ⊕ SignatureQuadric.Projective)
    (o.sum (-o)) (W.sum V) (Bounding.isComponentwise_sum W V
      (SignatureSanity.isComponentwise_of_connectedSpace _)
      (SignatureSanity.isComponentwise_of_connectedSpace _))
  refine ⟨x, ?_, ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
    have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1))) + 1 =
        2 * 1 + 2 * 1 := by simp
    generalize finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1))) + 1 = n
      at z hz h4
    subst h4
    exact Manifold.isSignature_sum_neg_zero hz
  · have h1 : Manifold.IsSignature 1 ((W.orientation.sum V.orientation).restrictOpens
        (Manifold.opensRangeInl W.carrier V.carrier)) 1 :=
      ((hs 1).2 rfl).map_diffeomorph (Manifold.diffeomorphOpensRangeInl _ _ _)
        (W.orientation.preserves_diffeomorphOpensRangeInl V.orientation) rfl
    exact ⟨_, isClosed_range_inl, h1⟩
  · have h1 : (W.sum V).HasZeroSignature := (hasZeroSignature_mk_iff x).1 h
    have h2 := (hs 0).1 (isSignature_zero_of_hasZeroSignature_sum W V h1)
    norm_num at h2

/-- Forgetting the bounding 4-manifold loses the signature: the class of bordisms does not
determine the 2-morphism. -/
theorem not_injective_bordismClass (f g : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] :
    ¬ Injective (CSig.TwoClass.bordismClass : CSig.TwoClass f g → _) := fun h => by
  obtain ⟨x, y, hxy, -, -, hne, -⟩ := exists_bordismClass_eq_and_ne f g
  exact hne (h hxy)


/-- **Only the bordism class of the bounding 4-manifold counts.**  Two componentwise bounding
4-manifolds of one closed 3-manifold which are cobordant along the identity give one 2-morphism
between any two 1-morphisms without points, and so they have weight zero together. -/
theorem mk_ofClosed_eq_of_isCobordant (f g : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)
    {W W' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X o}
    (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p))
    (hW' : IsComponentwise fun p : X => W'.collar (Manifold.halfLineMk 0, p))
    (h : W.IsCobordant W' id) :
    CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X o W hW) =
        CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X o W' hW') ∧
      ((CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X o W hW)).HasZeroSignature ↔
        W'.HasZeroSignature) := by
  have h1 := f.isEmpty_manifold_source
  have h2 := f.isEmpty_manifold_target
  have h3 := f.isEmpty_bordism
  have h4 := g.isEmpty_bordism
  have h5 := f.isEmpty_bounding
  have h6 := g.isEmpty_bounding
  have h7 := f.isEmpty_bounding_source
  have h8 := f.isEmpty_bounding_target
  have h9 := isEmpty_cylinder_carrier A.manifold
  have h10 := isEmpty_cylinder_carrier B.manifold
  have he : (CSig.TwoHom.ofClosed f g X o W hW).Equiv (CSig.TwoHom.ofClosed f g X o W' hW') :=
    ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _,
      ⟨fun p => o.preservesAt_id p, 1, one_pos, fun p _ => isEmptyElim p.2,
        fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩,
      ⟨fun p => o.preservesAt_id p, fun _ => rfl, fun p => isEmptyElim p,
        fun p => h7.elim p.2, fun p => h8.elim p.2, fun p => isEmptyElim p⟩, h⟩
  have hq : CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X o W hW) =
      CSig.TwoClass.mk (CSig.TwoHom.ofClosed f g X o W' hW') := Quot.sound he
  exact ⟨hq, hq ▸ hasZeroSignature_mk_iff _⟩

end Invariance

/-- The bounding 4-manifold of `z` is made of the bounding 4-manifolds of `x` and `y`, which
meet exactly along the bounding 3-manifold of the middle 1-morphism `g`: there are injective
maps of the two into the bounding 4-manifold of `z` whose images cover it, and a point of the
first and a point of the second have the same image exactly when they are the same point of the
bounding 3-manifold of `g`, which lies in the boundary of both. -/
def IsBoundingUnion {A B : CSig.Obj} {f g h : CSig.Hom A B} (x : CSig.TwoHom f g)
    (y : CSig.TwoHom g h) (z : CSig.TwoHom f h) : Prop :=
  ∃ (i₁ : x.bounding.carrier → z.bounding.carrier) (i₂ : y.bounding.carrier → z.bounding.carrier),
    Injective i₁ ∧ Injective i₂ ∧ range i₁ ∪ range i₂ = univ ∧
      ∀ p q, i₁ p = i₂ q ↔ ∃ w : g.bounding.carrier,
        p = x.bounding.collar (Manifold.halfLineMk 0, x.inclTarget w) ∧
          q = y.bounding.collar (Manifold.halfLineMk 0, y.inclSource w)

/-- The bounding 4-manifold of `z` is made of the bounding 4-manifolds of `x` and `y`, which
meet exactly along the cylinder over the bounding surface of the middle object `B`, and the
bounding 3-manifolds of the source and of the target of `z`, in the boundary of its bounding
4-manifold, are made of those of `x` and of `y` through the maps `k₁`, `k₂` and `l₁`, `l₂`. -/
def IsBoundingUnionOver {A B C : CSig.Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    {h h' : CSig.Hom A C} (x : CSig.TwoHom f f') (y : CSig.TwoHom g g') (z : CSig.TwoHom h h')
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) : Prop :=
  ∃ (i : x.bounding.carrier → z.bounding.carrier) (i' : y.bounding.carrier → z.bounding.carrier),
    Injective i ∧ Injective i' ∧ range i ∪ range i' = univ ∧
    (∀ p q, i p = i' q ↔ ∃ w : (TwoBordism.cylinder B.bounding).carrier,
      p = x.bounding.collar (Manifold.halfLineMk 0, x.inclOut w) ∧
        q = y.bounding.collar (Manifold.halfLineMk 0, y.inclIn w)) ∧
    (∀ p, z.boundaryIncl (z.inclSource (k₁ p)) = i (x.boundaryIncl (x.inclSource p))) ∧
    (∀ p, z.boundaryIncl (z.inclSource (k₂ p)) = i' (y.boundaryIncl (y.inclSource p))) ∧
    (∀ p, z.boundaryIncl (z.inclTarget (l₁ p)) = i (x.boundaryIncl (x.inclTarget p))) ∧
    ∀ p, z.boundaryIncl (z.inclTarget (l₂ p)) = i' (y.boundaryIncl (y.inclTarget p))

/-- If a bounding 4-manifold is glued from two along a piece without points and has signature
zero on every component, so has the first of the two: it is a part of the gluing. -/
theorem hasZeroSignature_of_isPieceGluing_of_isEmpty {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P']
    [ChartedSpace H P'] [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'} {Q : Type}
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] {q : Manifold.Orientation I Q}
    {W : Bounding I P o} {W' : Bounding I P' o'} {Z : Bounding I Q q}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    [IsEmpty F] {c₁ : EuclideanHalfSpace 1 × F → W.carrier}
    {c₂ : EuclideanHalfSpace 1 × F → W'.carrier} {i₁ : W.carrier → Z.carrier}
    {i₂ : W'.carrier → Z.carrier}
    (hz : IsPieceGluing ((𝓡∂ 1).prod I) J c₁ c₂ W.orientation W'.orientation Z.orientation i₁ i₂)
    (h0 : Z.HasZeroSignature) : W.HasZeroSignature := by
  have hx : ∀ a, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i₁ a ∧
      W.orientation.PreservesAt Z.orientation i₁ a := fun a =>
    hz.2.2.2.1 a fun ⟨p, _⟩ => isEmptyElim p.2
  have hd : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i₁ := fun a => (hx a).1
  intro U hU
  let V : TopologicalSpace.Opens Z.carrier := ⟨i₁ '' U, hd.isOpenMap _ U.2⟩
  have hV : IsClosed (V : Set Z.carrier) := (hU.isCompact.image hz.1.1).isClosed
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (U := V) (fun a _ => (hx a).1)
    (hz.2.1.1.injOn (s := U)) rfl
  have hp : (W.orientation.restrictOpens U).Preserves (Z.orientation.restrictOpens V) Φ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hΦ (Φ.mdifferentiable (by simp))
      (fun a _ => (hx a).1.mdifferentiableAt (by simp)) fun a _ => (hx a).2
  exact (h0 V hV).map_diffeomorph Φ.symm
    (hp.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
      (Φ.symm.mdifferentiable (by simp))) rfl

/-- **Signatures add** in a gluing of bounding 4-manifolds along a piece without points: the
gluing is the two 4-manifolds side by side. -/
theorem isSignature_add_of_isPieceGluing {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P']
    [ChartedSpace H P'] [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'} {Q : Type}
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] {q : Manifold.Orientation I Q}
    {W : Bounding I P o} {W' : Bounding I P' o'} {Z : Bounding I Q q}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    [IsEmpty F] {c₁ : EuclideanHalfSpace 1 × F → W.carrier}
    {c₂ : EuclideanHalfSpace 1 × F → W'.carrier} {i₁ : W.carrier → Z.carrier}
    {i₂ : W'.carrier → Z.carrier}
    (hz : IsPieceGluing ((𝓡∂ 1).prod I) J c₁ c₂ W.orientation W'.orientation Z.orientation i₁ i₂)
    {s t : ℤ} (hs : Manifold.IsSignature 1 W.orientation s)
    (ht : Manifold.IsSignature 1 W'.orientation t) :
    Manifold.IsSignature 1 Z.orientation (s + t) := by
  obtain ⟨-, ⟨hi₁, hi₂⟩, ⟨hcov, hmeet⟩, h₁, h₂, -⟩ := hz
  replace h₁ := fun a => h₁ a fun ⟨p, _⟩ => isEmptyElim p.2
  replace h₂ := fun b => h₂ b fun ⟨p, _⟩ => isEmptyElim p.2
  have hd₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i₁ := fun a => (h₁ a).1
  have hd₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i₂ := fun b => (h₂ b).1
  refine (isSignature_restrictOpens_top_iff _ _).1 (Z.isSignature_add
    (U := ⟨range i₁, hd₁.isOpen_range⟩) (V := ⟨range i₂, hd₂.isOpen_range⟩)
    (isCompact_range hd₁.contMDiff.continuous).isClosed
    (isCompact_range hd₂.contMDiff.continuous).isClosed
    (disjoint_left.2 ?_) hcov.symm
    (Bounding.isSignature_image i₁ hi₁ hd₁ (fun a => (h₁ a).2) (U := ⊤) isClosed_univ
      image_univ.symm ((isSignature_restrictOpens_top_iff _ _).2 hs))
    (Bounding.isSignature_image i₂ hi₂ hd₂ (fun b => (h₂ b).2) (U := ⊤) isClosed_univ
      image_univ.symm ((isSignature_restrictOpens_top_iff _ _).2 ht)))
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  obtain ⟨y, -⟩ := (hmeet a b).1 hb.symm
  exact isEmptyElim y

/-! ### Composites with points and their weights -/

section Positive

variable {A B : CSig.Obj}

/-- **Two 3-tori side by side are a composite of weight zero.**  The bounding 4-manifold of two
disjoint 3-tori is glued from the two copies of `S¹ × (S¹ × D²)` with their orientations, the
2-morphism is a vertical composite of those of the two tori, and its weight is zero, as theirs
are. -/
theorem isPieceGluing_and_isVComp_twoHomSum (f g h : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty h.closed.carrier] :
    IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        (SolidTorus.twoHom f g).collarTarget (SolidTorus.twoHom g h).collarSource
        (SolidTorus.twoHom f g).bounding.orientation (SolidTorus.twoHom g h).bounding.orientation
        (SolidTorus.twoHomSum f h).bounding.orientation
        (Sum.inl : (SolidTorus.twoHom f g).bounding.carrier →
          (SolidTorus.twoHomSum f h).bounding.carrier)
        (Sum.inr : (SolidTorus.twoHom g h).bounding.carrier →
          (SolidTorus.twoHomSum f h).bounding.carrier) ∧
      (CSig.TwoClass.mk (SolidTorus.twoHom f g)).IsVComp
        (CSig.TwoClass.mk (SolidTorus.twoHom g h))
        (CSig.TwoClass.mk (SolidTorus.twoHomSum f h)) ∧
      (CSig.TwoClass.mk (SolidTorus.twoHomSum f h)).HasZeroSignature := by
  have hg := g.isEmpty_bounding
  exact ⟨isPieceGluing_of_isSeamGluing (isSeamGluing_sum_of_isEmpty _ _ _ _),
    isVComp_mk_ofClosed_sum _ _ _ _ _ _ _ _ f g h, hasZeroSignature_mk_twoHomSum.1⟩

/-- **Signatures `1` and `-1` compose to a 2-morphism which has not weight zero.**  The two
2-morphisms on real projective 3-space have a vertical composite, two copies of projective space
side by side; none of the three has signature weight zero. -/
theorem exists_isVComp_and_not_hasZeroSignature (f g h : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty h.closed.carrier] :
    ∃ (x : CSig.TwoHom f g) (y : CSig.TwoHom g h) (z : CSig.TwoHom f h),
      (CSig.TwoClass.mk x).IsVComp (CSig.TwoClass.mk y) (CSig.TwoClass.mk z) ∧
        ¬ (CSig.TwoClass.mk x).HasZeroSignature ∧ ¬ (CSig.TwoClass.mk y).HasZeroSignature ∧
        ¬ (CSig.TwoClass.mk z).HasZeroSignature := by
  obtain ⟨o, W, W', hW, hW', hs, hs'⟩ := SignatureQuadric.exists_bounding
  refine ⟨_, _, _, isVComp_mk_ofClosed_sum _ _ o o W
      (SignatureSanity.isComponentwise_of_connectedSpace _) W'
      (SignatureSanity.isComponentwise_of_connectedSpace _) f g h,
    not_hasZeroSignature_mk_of_isSignature _ hs one_ne_zero,
    not_hasZeroSignature_mk_of_isSignature _ hs' (by norm_num), fun h0 => ?_⟩
  have h1 : (W.sum W').HasZeroSignature := (hasZeroSignature_mk_iff _).1 h0
  have h2 := (hs 0).1 (isSignature_zero_of_hasZeroSignature_sum W W' h1)
  norm_num at h2

/-- **Gluings along pieces with points.**  The cylinders over the torus, which has no boundary,
and over the disc, whose boundary circle is a crease of the gluing, are each glued from two
copies of themselves along a piece with points; so the conditions of a gluing can be met
off the case of an empty piece.  The 3-torus with `S¹ × (S¹ × D²)` has weight zero. -/
theorem exists_isPieceGluing_torus_and_disc [IsEmpty A.manifold.carrier]
    [IsEmpty B.manifold.carrier] (f g : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] :
    (Nonempty (SolidTorus.hom A B).bordism.carrier ∧
      ∃ j₁ j₂ : (TwoBordism.cylinder (SolidTorus.hom A B).bordism).carrier →
          (TwoBordism.cylinder (SolidTorus.hom A B).bordism).carrier,
        IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1))
          (TwoBordism.cylinder (SolidTorus.hom A B).bordism).targetCollar
          (TwoBordism.cylinder (SolidTorus.hom A B).bordism).sourceCollar
          (TwoBordism.cylinder (SolidTorus.hom A B).bordism).orientation
          (TwoBordism.cylinder (SolidTorus.hom A B).bordism).orientation
          (TwoBordism.cylinder (SolidTorus.hom A B).bordism).orientation j₁ j₂) ∧
      (∃ j₁ j₂ : (TwoBordism.cylinder disc).carrier → (TwoBordism.cylinder disc).carrier,
        IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1))
          (TwoBordism.cylinder disc).targetCollar (TwoBordism.cylinder disc).sourceCollar
          (TwoBordism.cylinder disc).orientation (TwoBordism.cylinder disc).orientation
          (TwoBordism.cylinder disc).orientation j₁ j₂) ∧
      (CSig.TwoClass.mk (SolidTorus.twoHom f g)).HasZeroSignature :=
  ⟨⟨Manifold.TorusOverHalfSpace.connectedSpace.toNonempty, exists_isPieceGluing_cylinder _⟩,
    exists_isPieceGluing_cylinder disc, hasZeroSignature_mk_threeTorus⟩

variable {C : CSig.Obj}

/-- **Two 3-tori side by side are a horizontal composite of weight zero**, along a middle object
without points, for presentations of the source and of the target without points. -/
theorem isHComp_twoHomSum_and_hasZeroSignature {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    {h h' : CSig.Hom A C} [IsEmpty f.closed.carrier] [IsEmpty f'.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty g'.closed.carrier] [IsEmpty h.closed.carrier]
    [IsEmpty h'.closed.carrier]
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier} (hh : f.IsGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsGluing g' h' b₁ b₂ l₁ l₂) :
    CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂
        (CSig.TwoClass.mk (SolidTorus.twoHom f f')) (CSig.TwoClass.mk (SolidTorus.twoHom g g'))
        (CSig.TwoClass.mk (SolidTorus.twoHomSum h h')) ∧
      (CSig.TwoClass.mk (SolidTorus.twoHomSum h h')).HasZeroSignature := by
  have h1 := f.isEmpty_bordism
  have h2 := f'.isEmpty_bordism
  have h3 := g.isEmpty_bordism
  have h4 := g'.isEmpty_bordism
  have h5 := f.isEmpty_bounding
  have h6 := f'.isEmpty_bounding
  have h7 := g.isEmpty_bounding
  have h8 := g'.isEmpty_bounding
  have h9 := f.isEmpty_manifold_source
  have h10 := g.isEmpty_manifold_source
  have h11 := g.isEmpty_manifold_target
  have h12 := f.isEmpty_bounding_source
  have h13 := g.isEmpty_bounding_source
  have h14 : IsEmpty C.bounding.reverse.carrier := g.isEmpty_bounding_target
  have h15 := isEmpty_cylinder_carrier A.manifold
  have h16 := isEmpty_cylinder_carrier B.manifold
  have h17 := isEmpty_cylinder_carrier C.manifold
  have h18 : IsEmpty (TwoBordism.cylinder B.bounding).carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × B.bounding.carrier))
  exact ⟨⟨_, _, _, rfl, rfl, rfl, Sum.inl, Sum.inr, Sum.inl, Sum.inr,
      ⟨hh.1, hh'.1, isSeamGluing_sum_of_isEmpty _ _ _ _,
        ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
        ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩,
        1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩,
      isPieceGluing_of_isSeamGluing (isSeamGluing_sum_of_isEmpty _ _ _ _),
      fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p,
      fun p => isEmptyElim p, fun _ => rfl, fun _ => rfl, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2⟩, hasZeroSignature_mk_twoHomSum.1⟩

/-- Empty 1-morphisms compose: the composite of two 3-tori between them is the two side by
side. -/
theorem exists_isHComp_twoHomSum [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier]
    [IsEmpty C.manifold.carrier] [IsEmpty (CSig.Hom.empty A B).closed.carrier]
    [IsEmpty (CSig.Hom.empty B C).closed.carrier] [IsEmpty (CSig.Hom.empty A C).closed.carrier] :
    ∃ (a₁ : (CSig.Hom.empty A B).bordism.carrier → (CSig.Hom.empty A C).bordism.carrier)
      (a₂ : (CSig.Hom.empty B C).bordism.carrier → (CSig.Hom.empty A C).bordism.carrier)
      (k₁ : (CSig.Hom.empty A B).bounding.carrier → (CSig.Hom.empty A C).bounding.carrier)
      (k₂ : (CSig.Hom.empty B C).bounding.carrier → (CSig.Hom.empty A C).bounding.carrier),
      CSig.TwoClass.IsHComp a₁ a₂ a₁ a₂ k₁ k₂ k₁ k₂
          (CSig.TwoClass.mk (SolidTorus.twoHom (CSig.Hom.empty A B) (CSig.Hom.empty A B)))
          (CSig.TwoClass.mk (SolidTorus.twoHom (CSig.Hom.empty B C) (CSig.Hom.empty B C)))
          (CSig.TwoClass.mk (SolidTorus.twoHomSum (CSig.Hom.empty A C) (CSig.Hom.empty A C))) ∧
        (CSig.TwoClass.mk (SolidTorus.twoHomSum (CSig.Hom.empty A C)
          (CSig.Hom.empty A C))).HasZeroSignature := by
  have h1 := (CSig.Hom.empty A B).isEmpty_bordism
  have h2 := (CSig.Hom.empty B C).isEmpty_bordism
  have h3 := (CSig.Hom.empty A C).isEmpty_bordism
  have h4 := (CSig.Hom.empty A B).isEmpty_bounding
  have h5 := (CSig.Hom.empty B C).isEmpty_bounding
  have h6 := (CSig.Hom.empty A C).isEmpty_bounding
  have hA := A.isEmpty_bounding
  have hB' := B.isEmpty_bounding
  have hC : IsEmpty C.bounding.reverse.carrier := C.isEmpty_bounding
  have hB := isEmpty_cylinder_carrier B.manifold
  have hh : (CSig.Hom.empty A B).IsGluing (CSig.Hom.empty B C) (CSig.Hom.empty A C)
      (fun p => isEmptyElim p) (fun p => isEmptyElim p) (fun p => isEmptyElim p)
      (fun p => isEmptyElim p) :=
    ⟨IsGluing.mk (continuous_of_const fun w => isEmptyElim w)
      (continuous_of_const fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (eq_univ_of_forall fun x => isEmptyElim x)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      isPieceGluing_of_isSeamGluing
        ⟨⟨continuous_of_const fun w => isEmptyElim w, continuous_of_const fun w => isEmptyElim w⟩,
        ⟨fun w => isEmptyElim w, fun w => isEmptyElim w⟩,
        ⟨eq_univ_of_forall fun x => isEmptyElim x, fun w => isEmptyElim w⟩,
        fun w => isEmptyElim w, fun w => isEmptyElim w,
        fun y => isEmptyElim y, isFaceCollar_of_isEmpty _, isFaceCollar_of_isEmpty _⟩,
      fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p,
      fun p => isEmptyElim p⟩
  exact ⟨_, _, _, _, isHComp_twoHomSum_and_hasZeroSignature hh hh⟩

/-- **Weights do not cancel in horizontal composites over an object without points**: the
bounding 4-manifold of the first 2-morphism is a union of components of that of the
composite. -/
theorem not_hasZeroSignature_of_isHComp [IsEmpty B.manifold.carrier] {f f' : CSig.Hom A B}
    {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier} {a : CSig.TwoClass f f'}
    {b : CSig.TwoClass g g'} {c : CSig.TwoClass h h'}
    (hc : CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a b c) (ha : ¬ a.HasZeroSignature) :
    ¬ c.HasZeroSignature := fun h0 => by
  have := B.isEmpty_bounding
  have : IsEmpty (TwoBordism.cylinder B.bounding).carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × B.bounding.carrier))
  obtain ⟨x, y, z, hx, -, hz, j, j', i, i', -, hP, -⟩ := hc
  exact ha ⟨x, hx,
    hasZeroSignature_of_isPieceGluing_of_isEmpty hP (hasZeroSignature_of_mk_eq h0 hz)⟩

/-- **Signatures add in a vertical composite** over a middle 1-morphism without points. -/
theorem isSignature_add_of_isVComp {f g h : CSig.Hom A B} [IsEmpty g.closed.carrier]
    {x : CSig.TwoHom f g} {y : CSig.TwoHom g h} {z : CSig.TwoHom f h}
    (hc : (CSig.TwoClass.mk x).IsVComp (CSig.TwoClass.mk y) (CSig.TwoClass.mk z)) {s t : ℤ}
    (hs : Manifold.IsSignature 1 x.bounding.orientation s)
    (ht : Manifold.IsSignature 1 y.bounding.orientation t) :
    Manifold.IsSignature 1 z.bounding.orientation (s + t) := by
  obtain ⟨x', y', z', hx, hy, hz, _, _, i₁, i₂, _, _, -, hP, -⟩ := hc
  have := g.isEmpty_bounding
  exact (isSignature_iff_of_mk_eq_mk hz _).1 (isSignature_add_of_isPieceGluing hP
    ((isSignature_iff_of_mk_eq_mk hx _).2 hs) ((isSignature_iff_of_mk_eq_mk hy _).2 ht))

/-- **Signatures add in a horizontal composite** over a middle object without points. -/
theorem isSignature_add_of_isHComp [IsEmpty B.manifold.carrier] {f f' : CSig.Hom A B}
    {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier} {x : CSig.TwoHom f f'}
    {y : CSig.TwoHom g g'} {z : CSig.TwoHom h h'}
    (hc : CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ (CSig.TwoClass.mk x)
      (CSig.TwoClass.mk y) (CSig.TwoClass.mk z)) {s t : ℤ}
    (hs : Manifold.IsSignature 1 x.bounding.orientation s)
    (ht : Manifold.IsSignature 1 y.bounding.orientation t) :
    Manifold.IsSignature 1 z.bounding.orientation (s + t) := by
  obtain ⟨x', y', z', hx, hy, hz, _, _, i, i', -, hP, -⟩ := hc
  have := B.isEmpty_bounding
  have : IsEmpty (TwoBordism.cylinder B.bounding).carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × B.bounding.carrier))
  exact (isSignature_iff_of_mk_eq_mk hz _).1 (isSignature_add_of_isPieceGluing hP
    ((isSignature_iff_of_mk_eq_mk hx _).2 hs) ((isSignature_iff_of_mk_eq_mk hy _).2 ht))

/-- The weight does not decide a horizontal composite either: the classes of the 3-torus and of
two empty representatives have weight zero, all three, and the class of an empty representative
is not a horizontal composite of that of the torus and that of another. -/
theorem hasZeroSignature_and_not_isHComp_threeTorus {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    {h h' : CSig.Hom A C} [IsEmpty f.closed.carrier] [IsEmpty f'.closed.carrier]
    (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
    (b₁ : f'.bordism.carrier → h'.bordism.carrier) (b₂ : g'.bordism.carrier → h'.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) (y : CSig.TwoHom g g')
    (z : CSig.TwoHom h h') [IsEmpty y.bounding.carrier] [IsEmpty z.bounding.carrier] :
    (CSig.TwoClass.mk (SolidTorus.twoHom f f')).HasZeroSignature ∧
      (CSig.TwoClass.mk z).HasZeroSignature ∧
      ¬ CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ (CSig.TwoClass.mk (SolidTorus.twoHom f f'))
        (CSig.TwoClass.mk y) (CSig.TwoClass.mk z) := by
  refine ⟨hasZeroSignature_mk_threeTorus, ⟨z, rfl, hasZeroSignature_of_isEmpty _ (by simp)⟩,
    fun hc => ?_⟩
  obtain ⟨W, W', Y, j, j', h₁, -, h₃, -⟩ := bordismClass_isHComp hc
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h₁
  obtain ⟨ψ', -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h₃
  have hz := z.isEmpty_bordism
  obtain ⟨t⟩ : Nonempty (SolidTorus.twoHom f f').bordism.carrier := SolidTorus.nonempty_threeTorus
  exact isEmptyElim (ψ' (j (ψ.symm t)))

end Positive

/-! ### A cup and a cap -/

/-- A gluing over a middle object with points: a cup and a cap, each with a ball, glue along the
circle and its disc to the sphere with one ball, the two balls meeting in a disc.  A closed
3-manifold with bounding 4-manifold of signature zero over the empty surface is also there, so
the data of the bicategory of signature weights are inhabited at all three levels. -/
theorem exists_isGluing_cup_cap :
    ∃ (U A : CSig.Obj) (f : CSig.Hom U A) (g : CSig.Hom A U) (h : CSig.Hom U U)
      (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
      (k₁ : f.bounding.carrier → h.bounding.carrier)
      (k₂ : g.bounding.carrier → h.bounding.carrier),
      Nonempty A.manifold.carrier ∧ ConnectedSpace h.bounding.carrier ∧
        f.IsGluing g h a₁ a₂ k₁ k₂ ∧
        ∃ x : CSig.TwoHom (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty)
            (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty),
          (CSig.TwoClass.mk x).HasZeroSignature := by
  obtain ⟨U, A, f, g, h, a₁, a₂, k₁, k₂, hA, ⟨-, -, hc⟩, hgl⟩ := CSig.exists_cupCap
  exact ⟨U, A, f, g, h, a₁, a₂, k₁, k₂, hA, hc, hgl, _, hasZeroSignature_mk_empty⟩

/-! ### Signature fixes the class -/

section Weights

open TopologicalSpace

open BordismPresentation.Signature

variable {A B C : CSig.Obj} {f g h : CSig.Hom A B}

/-- **Weight zero names one 2-morphism.**  Where signatures determine bounding 4-manifolds up to
bordism and every class of bordisms bounds with signature zero, there is over every class exactly
one 2-morphism of signature weight zero. -/
theorem existsUnique_hasZeroSignature (hdet : WeightsDetermine A B)
    (hzero : ∀ K : TwoBordism.Class f.bordism g.bordism,
      ∃ c : CSig.TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature)
    (K : TwoBordism.Class f.bordism g.bordism) :
    ∃! c : CSig.TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature :=
  let ⟨c, hc⟩ := hzero K
  ⟨c, hc, fun _ hd => WeightsDetermine.eq_of_hasZeroSignature hdet hd.2 hc.2
    (hd.1.trans hc.1.symm)⟩

/-- **A class carries exactly its bordism and its signatures**: representatives of one class have
diffeomorphic bordisms with equal signatures on corresponding parts, and, where signatures
determine bounding 4-manifolds up to bordism, the converse holds. -/
theorem mk_eq_mk_iff_isRelated (hdet : WeightsDetermine A B) (x y : CSig.TwoHom f g) :
    CSig.TwoClass.mk x = CSig.TwoClass.mk y ↔ IsRelated x y :=
  ⟨isRelated_of_mk_eq_mk, fun h => h.mk_eq_mk hdet⟩

/-- Over a connected closed-up 3-manifold an open and closed part of the bounding 4-manifold is
the whole or is empty, as its trace on the boundary is all or nothing. -/
theorem opens_eq_top_or_bot (x : CSig.TwoHom f g) [PreconnectedSpace x.closed.carrier]
    (U : Opens x.bounding.carrier) (hU : IsClosed (U : Set x.bounding.carrier)) :
    ((∀ p, x.boundaryIncl p ∈ U) ∧ U = ⊤) ∨ ((∀ p, x.boundaryIncl p ∉ U) ∧ U = ⊥) := by
  have hc : IsClopen (x.boundaryIncl ⁻¹' (U : Set x.bounding.carrier)) :=
    IsClopen.preimage ⟨hU, U.2⟩ (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  rcases isClopen_iff.1 hc with h | h
  · refine Or.inr ⟨fun p hp => eq_empty_iff_forall_notMem.1 h p hp,
      x.bounding.eq_of_collar_mem_iff x.componentwise hU (by simp) fun p => ?_⟩
    exact iff_of_false (fun hp => eq_empty_iff_forall_notMem.1 h p hp) id
  · exact Or.inl ⟨eq_univ_iff_forall.1 h,
      x.bounding.eq_of_collar_mem_iff x.componentwise hU (by simp)
        fun p => iff_of_true (eq_univ_iff_forall.1 h p) trivial⟩

/-- The empty part of a bounding 4-manifold has signature zero and no other. -/
theorem isSignature_bot_iff (x : CSig.TwoHom f g) (s : ℤ) :
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊥) s ↔ s = 0 := by
  have hw : x.weight ⊥ = 0 := by
    have h := x.weight_sup (D := ⊥) (D' := ⊥) (by simp)
    rw [bot_sup_eq] at h
    linarith
  have hP : x.bounding.partOver x.componentwise ⊥ = ⊥ :=
    x.bounding.eq_of_collar_mem_iff x.componentwise (x.bounding.isClosed_partOver _ _) (by simp)
      fun p => (x.bounding.collar_mem_partOver_iff x.componentwise ⊥ p).trans
        (iff_of_false id id)
  have h0 := hP ▸ x.isSignature_weight ⊥
  rw [hw] at h0
  exact ⟨fun hs => x.bounding.isSignature_restrictOpens_unique ⊥ (by simp) hs h0,
    fun hs => hs ▸ h0⟩

/-- **The signature fixes the class**, where signatures determine bounding 4-manifolds up to
bordism (the fourth bordism group is detected by the signature).  Two representatives over one
class of bordisms, whose closed-up 3-manifold is connected and whose bounding 4-manifolds have one
signature, are one
2-morphism, whatever the two 4-manifolds are. -/
theorem mk_eq_mk_of_isSignature (hdet : WeightsDetermine A B) {x y : CSig.TwoHom f g}
    [PreconnectedSpace x.closed.carrier]
    (hb : TwoBordism.Class.mk x.bordism = TwoBordism.Class.mk y.bordism) {s : ℤ}
    (hx : Manifold.IsSignature 1 x.bounding.orientation s)
    (hy : Manifold.IsSignature 1 y.bounding.orientation s) :
    CSig.TwoClass.mk x = CSig.TwoClass.mk y := by
  obtain ⟨ψ, hψ, r, hr, hs, ht, hi, ho⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hb
  obtain ⟨φ, hφ, hX, hS, hI, hO, hT⟩ :=
    x.isClosedUp.exists_diffeomorph y.isClosedUp ψ hψ hr hs ht hi ho
  refine hdet x y ψ φ ⟨hψ, r, hr, hs, ht, hi, ho⟩ ⟨hφ, hX, hS, hI, hO, hT⟩
    fun U U' hU hU' hUU' t => ?_
  rcases opens_eq_top_or_bot x U hU with ⟨hall, rfl⟩ | ⟨hnone, rfl⟩
  · obtain rfl : U' = ⊤ := y.bounding.eq_of_collar_mem_iff y.componentwise hU' (by simp) fun q => by
      obtain ⟨p, rfl⟩ := φ.surjective q
      exact iff_of_true ((hUU' p).1 (hall p)) trivial
    constructor <;> intro h'
    · obtain rfl := x.bounding.isSignature_restrictOpens_unique ⊤ hU h'
        ((isSignature_restrictOpens_top_iff _ s).2 hx)
      exact (isSignature_restrictOpens_top_iff _ _).2 hy
    · obtain rfl := y.bounding.isSignature_restrictOpens_unique ⊤ hU' h'
        ((isSignature_restrictOpens_top_iff _ s).2 hy)
      exact (isSignature_restrictOpens_top_iff _ _).2 hx
  · obtain rfl : U' = ⊥ := y.bounding.eq_of_collar_mem_iff y.componentwise hU' (by simp) fun q => by
      obtain ⟨p, rfl⟩ := φ.surjective q
      exact iff_of_false (fun hq => hnone p ((hUU' p).2 hq)) id
    rw [isSignature_bot_iff, isSignature_bot_iff]

/-- **Every signature occurs, and names at most one 2-morphism.**  Over a bordism with connected
closed-up 3-manifold every integer is the signature of a componentwise bounding 4-manifold, and
where signatures determine bounding 4-manifolds up to bordism two with one signature are one
2-morphism. -/
theorem exists_isSignature_and_unique (x : CSig.TwoHom f g)
    [PreconnectedSpace x.closed.carrier] (p : x.closed.carrier) (n : ℤ) :
    ∃ y : CSig.TwoHom f g, TwoBordism.Class.mk y.bordism = TwoBordism.Class.mk x.bordism ∧
      Manifold.IsSignature 1 y.bounding.orientation n ∧
      (WeightsDetermine A B → ∀ z : CSig.TwoHom f g,
        TwoBordism.Class.mk z.bordism = TwoBordism.Class.mk x.bordism →
        Manifold.IsSignature 1 z.bounding.orientation n →
        CSig.TwoClass.mk y = CSig.TwoClass.mk z) := by
  obtain ⟨W, hW, hw⟩ := FurtherTheory.SignatureGluing.exists_isSignature x p n
  let y : CSig.TwoHom f g := { x with bounding := W, componentwise := hW }
  have : PreconnectedSpace y.closed.carrier := ‹PreconnectedSpace x.closed.carrier›
  have htop : y.bounding.partOver y.componentwise ⊤ = ⊤ :=
    y.bounding.eq_of_collar_mem_iff y.componentwise (y.bounding.isClosed_partOver _ _) (by simp)
      fun q => (y.bounding.collar_mem_partOver_iff y.componentwise ⊤ q).trans
        (iff_of_true trivial trivial)
  have hy : Manifold.IsSignature 1 y.bounding.orientation n := by
    have h := htop ▸ y.isSignature_weight ⊤
    rw [show y.weight ⊤ = n from hw] at h
    exact (isSignature_restrictOpens_top_iff _ _).1 h
  exact ⟨y, rfl, hy, fun hdet z hz hzs => mk_eq_mk_of_isSignature hdet hz.symm hy hzs⟩

/-- **A vertical composite is determined in bordism and signatures**, with no hypothesis, whatever
representatives and maps are used; so it is one 2-morphism where signatures determine bounding
4-manifolds up to bordism. -/
theorem isVComp_unique {a : CSig.TwoClass f g} {b : CSig.TwoClass g h} {c c' : CSig.TwoClass f h}
    (hc : a.IsVComp b c) (hc' : a.IsVComp b c') :
    (∃ z z', CSig.TwoClass.mk z = c ∧ CSig.TwoClass.mk z' = c' ∧ IsRelated z z') ∧
      (WeightsDetermine A B → c = c') := by
  obtain ⟨x, y, z, hx, hy, rfl, hg⟩ := hc
  obtain ⟨x', y', z', hx', hy', rfl, hg'⟩ := hc'
  obtain ⟨j₁, j₂, i₁, i₂, hG⟩ := exists_isGluedBy hg
  obtain ⟨j₁', j₂', i₁', i₂', hG'⟩ := exists_isGluedBy hg'
  obtain ⟨φ₁, h₁⟩ := (isRelated_of_mk_eq_mk (hx.trans hx'.symm)).exists_shiftsBy
  obtain ⟨φ₂, h₂⟩ := (isRelated_of_mk_eq_mk (hy.trans hy'.symm)).exists_shiftsBy
  obtain ⟨Ψ, hΨ⟩ := hG.exists_shiftsBy (gluingLocality A B) hG' h₁ h₂
  have hr : IsRelated z z' := hΨ.isRelated fun U hU => by
    rw [componentSum_add, componentSum_pushComponents _ (isClopen_trace z hU),
      componentSum_pushComponents _ (isClopen_trace z hU), componentSum_zero, componentSum_zero,
      add_zero]
  exact ⟨⟨z, z', rfl, rfl, hr⟩, fun hdet => hr.mk_eq_mk hdet⟩

/-- **Composites of 2-morphisms exist**, with no hypothesis: any two composable classes have a
vertical composite. -/
theorem exists_isVComp (a : CSig.TwoClass f g) (b : CSig.TwoClass g h) :
    ∃ c : CSig.TwoClass f h, a.IsVComp b c := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  obtain ⟨y, rfl⟩ := Quot.exists_rep b
  obtain ⟨z, j₁, j₂, i₁, i₂, hz⟩ := FurtherTheory.SignatureGluing.exists_stackedGluing x y
  exact ⟨_, x, y, z, rfl, rfl, rfl, hz.isVerticalGluing⟩

/-- **Horizontal composites exist**, with no hypothesis: for 1-morphisms `f`, `g` and `f'`, `g'`
there are gluings `h`, `h'` over which any two classes have a horizontal composite. -/
theorem exists_isHComp {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} (a : CSig.TwoClass f f')
    (b : CSig.TwoClass g g') :
    ∃ (h h' : CSig.Hom A C) (a₁ : f.bordism.carrier → h.bordism.carrier)
      (a₂ : g.bordism.carrier → h.bordism.carrier) (b₁ : f'.bordism.carrier → h'.bordism.carrier)
      (b₂ : g'.bordism.carrier → h'.bordism.carrier)
      (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
      (l₁ : f'.bounding.carrier → h'.bounding.carrier)
      (l₂ : g'.bounding.carrier → h'.bounding.carrier) (c : CSig.TwoClass h h'),
      f.IsGluing g h a₁ a₂ k₁ k₂ ∧ f'.IsGluing g' h' b₁ b₂ l₁ l₂ ∧
        CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a b c := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  obtain ⟨y, rfl⟩ := Quot.exists_rep b
  obtain ⟨S, a₁, a₂, hS⟩ := exists_isGluing f.bordism g.bordism
  obtain ⟨K, eI, eS, eO, hK, V, hV, k₁, k₂, hh⟩ := CSig.exists_hom_isCollaredGluing f g hS
  obtain ⟨S', b₁, b₂, hS'⟩ := exists_isGluing f'.bordism g'.bordism
  obtain ⟨K', eI', eS', eO', hK', V', hV', l₁, l₂, hh'⟩ :=
    CSig.exists_hom_isCollaredGluing f' g' hS'
  obtain ⟨z, j, j', i, i', hz⟩ :=
    FurtherTheory.SignatureGluing.exists_horizontalGluing hh hh' x y
  exact ⟨_, _, a₁, a₂, b₁, b₂, k₁, k₂, l₁, l₂, _, hh.isGluing, hh'.isGluing, x, y, z, rfl, rfl,
    rfl, hz.isHorizontalGluing⟩

/-- **A horizontal composite is determined in bordism and signatures**, for given gluings of the
source and of the target; so it is one 2-morphism where signatures determine bounding 4-manifolds
up to bordism. -/
theorem isHComp_unique {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {a : CSig.TwoClass f f'} {b : CSig.TwoClass g g'} {c c' : CSig.TwoClass h h'}
    (hc : CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a b c)
    (hc' : CSig.TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a b c') :
    (∃ z z', CSig.TwoClass.mk z = c ∧ CSig.TwoClass.mk z' = c' ∧ IsRelated z z') ∧
      (WeightsDetermine A C → c = c') := by
  obtain ⟨x, y, z, hx, hy, rfl, hg⟩ := hc
  obtain ⟨x', y', z', hx', hy', rfl, hg'⟩ := hc'
  obtain ⟨j, j', i, i', hG⟩ := exists_isHGluedBy hg
  obtain ⟨s, s', t, t', hG'⟩ := exists_isHGluedBy hg'
  obtain ⟨φ₁, h₁⟩ := (isRelated_of_mk_eq_mk (hx.trans hx'.symm)).exists_shiftsBy
  obtain ⟨φ₂, h₂⟩ := (isRelated_of_mk_eq_mk (hy.trans hy'.symm)).exists_shiftsBy
  obtain ⟨Ψ, hΨ, -, -⟩ := hG.exists_shiftsBy (horizontalGluingLocality A B C) hG' h₁ h₂
  have hr : IsRelated z z' := hΨ.isRelated fun U hU => by
    rw [componentSum_add, componentSum_pushComponents _ (isClopen_trace z hU),
      componentSum_pushComponents _ (isClopen_trace z hU), componentSum_zero, componentSum_zero,
      add_zero]
  exact ⟨⟨z, z', rfl, rfl, hr⟩, fun hdet => hr.mk_eq_mk hdet⟩

end Weights

/-! ### Every object and every 1-morphism that the bicategory asks for exists -/

section Existence

/-- **Every closed oriented 1-manifold bounds, component by component**: it is the 1-manifold of
an object, so the objects asked for by the bicategory are there over every 1-manifold. -/
theorem exists_obj_manifold_eq (M : ClosedOrientedManifold 1) :
    ∃ A : CSig.Obj, A.manifold = M :=
  CSig.Obj.exists_manifold_eq M

/-- **Every closed oriented surface bounds, component by component**, so every oriented surface
between the 1-manifolds of two objects is the surface of a 1-morphism. -/
theorem exists_hom_bordism_eq {A B : CSig.Obj} (S : BordismB A.manifold B.manifold) :
    ∃ f : CSig.Hom A B, f.bordism = S :=
  CSig.exists_hom A B S

/-- **Ω₁ and Ω₂ vanish, component by component**: every closed oriented 1-manifold has a
componentwise bounding surface and every surface a componentwise bounding 3-manifold. -/
theorem omega_one_two_vanish :
    (∀ M : ClosedOrientedManifold 1, ∃ A : CSig.Obj, A.manifold = M) ∧
    ∀ {A B : CSig.Obj} (S : BordismB A.manifold B.manifold),
      ∃ f : CSig.Hom A B, f.bordism = S :=
  ⟨exists_obj_manifold_eq, exists_hom_bordism_eq⟩

/-- **Identities exist**: every object `A`, whatever its bounding surface, has a 1-morphism over
the cylinder which is the product `[0, 1] × A` with the product over the bounding surface as its
bounding 3-manifold.  So the condition on the identities is met by every object. -/
theorem exists_isProductOver_id (A : CSig.Obj) :
    ∃ h : CSig.Hom A A, h.bordism = cylinder A.manifold ∧ h.IsProductOver id := by
  obtain ⟨d, hd⟩ := BordismPresentation.Signature.exists_idData A
  exact ⟨d.toHom, rfl, hd⟩

/-- **Composites exist**: every two composable 1-morphisms, whatever their bounding manifolds,
have a gluing, over every gluing of their two surfaces.  So the condition on composite 1-cells
is met by every composable pair. -/
theorem exists_hom_isGluing {A B C : CSig.Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    ∃ (h : CSig.Hom A C) (a₁ : f.bordism.carrier → h.bordism.carrier)
      (a₂ : g.bordism.carrier → h.bordism.carrier)
      (k₁ : f.bounding.carrier → h.bounding.carrier)
      (k₂ : g.bounding.carrier → h.bounding.carrier), f.IsGluing g h a₁ a₂ k₁ k₂ := by
  obtain ⟨S, a₁, a₂, hS⟩ := exists_isGluing f.bordism g.bordism
  obtain ⟨K, iIn, iS, iOut, hK, V, hV, k₁, k₂, h⟩ := CSig.exists_hom_isCollaredGluing f g hS
  exact ⟨⟨S, K, iIn, iS, iOut, hK, V, hV⟩, a₁, a₂, k₁, k₂, h.isGluing⟩

/-- The two conditions are met with points: over the circle bounded by a disc the product and
the composite of the product with itself have bounding 3-manifolds with points, and the two
copies of the product are included in the composite with a common point. -/
theorem exists_isGluing_isProductOver_circle :
    ∃ (A : CSig.Obj) (h h₂ : CSig.Hom A A) (a₁ a₂ : h.bordism.carrier → h₂.bordism.carrier)
      (k₁ k₂ : h.bounding.carrier → h₂.bounding.carrier),
      A.manifold = circle ∧ h.IsProductOver id ∧ h.IsGluing h h₂ a₁ a₂ k₁ k₂ ∧
        (range k₁ ∩ range k₂).Nonempty := by
  obtain ⟨A, hA⟩ := exists_obj_manifold_eq circle
  obtain ⟨h, -, hh⟩ := exists_isProductOver_id A
  obtain ⟨h₂, a₁, a₂, k₁, k₂, hg⟩ := exists_hom_isGluing h h
  have hne : Nonempty A.manifold.carrier := by
    rw [hA]
    exact ⟨(1 : Circle)⟩
  obtain ⟨y⟩ := hne
  exact ⟨A, h, h₂, a₁, a₂, k₁, k₂, hA, hh, hg, _, ⟨_, rfl⟩, _,
    (apply_boundaryIncl_of_isGluing hg (A.bounding.outEnd y)).symm⟩

end Existence

/-! ### Segments in gluings and products with the segment -/

section Segment

variable {A B : CSig.Obj} {f g h : CSig.Hom A B}

/-- **The segments of a vertical gluing are stacked.**  Maps `κ₁`, `κ₂` of the segment which place
the cylinders over a bounding surface with a point in a gluing of bounding 4-manifolds, as in
`BordismB.CSig.TwoHom.IsVerticalGluing`, are increasing and continuous and put the two segments
one above the other: the first begins at `0`, and the second begins where the first ends and ends
at `1`. -/
theorem stacks_of_isVerticalGluing {x : CSig.TwoHom f g} {y : CSig.TwoHom g h}
    {z : CSig.TwoHom f h} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier}
    {κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hp : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂)
    (hS : ∀ p, z.boundaryIncl (z.inclSource p) = i₁ (x.boundaryIncl (x.inclSource p)))
    (hT : ∀ p, z.boundaryIncl (z.inclTarget p) = i₂ (y.boundaryIncl (y.inclTarget p)))
    (hI : ∀ (u : Set.Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      z.boundaryIncl (z.inclIn (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclIn (u, p))) ∧
        z.boundaryIncl (z.inclIn (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclIn (u, p))))
    (p : A.bounding.carrier) :
    (StrictMono κ₁ ∧ Continuous κ₁) ∧ (StrictMono κ₂ ∧ Continuous κ₂) ∧
      κ₁ 0 = 0 ∧ κ₂ 0 = κ₁ 1 ∧ κ₂ 1 = 1 := by
  have hb : ∀ {f g : CSig.Hom A B} (w : CSig.TwoHom f g),
      Continuous (fun u : Set.Icc (0 : ℝ) 1 => w.boundaryIncl (w.inclIn (u, p))) ∧
        Injective fun u : Set.Icc (0 : ℝ) 1 => w.boundaryIncl (w.inclIn (u, p)) := by
    intro f g w
    have hc : Continuous w.boundaryIncl :=
      w.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)
    refine ⟨hc.comp (w.continuous_incl_and_cover.1.2.1.comp
      (continuous_id.prodMk continuous_const)), fun u v huv => ?_⟩
    exact congrArg Prod.fst ((BordismPresentation.Signature.injective_inclIn_inclOut w).1
      (congrArg Prod.snd (w.bounding.injective_collar huv)))
  have h0 : κ₁ 0 = 0 := (hb z).2 (by
    simp only [(hI 0 p).1]
    rw [← x.isClosedUp.faces.1.1 p, ← hS, z.isClosedUp.faces.1.1 p])
  have h1 : κ₂ 1 = 1 := (hb z).2 (by
    simp only [(hI 1 p).2]
    rw [← y.isClosedUp.faces.2.1.1 p, ← hT, z.isClosedUp.faces.2.1.1 p])
  have h2 : κ₂ 0 = κ₁ 1 := (hb z).2 (by
    simp only [(hI 1 p).1, (hI 0 p).2]
    rw [← y.isClosedUp.faces.1.1 p, ← x.isClosedUp.faces.2.1.1 p]
    exact ((hp.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩).symm)
  have hz := (hb z).1.isClosedEmbedding (hb z).2
  have hc₁ : Continuous κ₁ :=
    hz.isEmbedding.continuous_iff.2 ((hp.1.1.comp (hb x).1).congr fun u => (hI u p).1.symm)
  have hc₂ : Continuous κ₂ :=
    hz.isEmbedding.continuous_iff.2 ((hp.1.2.comp (hb y).1).congr fun u => (hI u p).2.symm)
  have hi₁ : Function.Injective κ₁ := fun u v huv => (hb x).2 (hp.2.1.1
    ((hI u p).1.symm.trans ((congrArg (fun w => z.boundaryIncl (z.inclIn (w, p))) huv).trans
      (hI v p).1)))
  have hi₂ : Function.Injective κ₂ := fun u v huv => (hb y).2 (hp.2.1.2
    ((hI u p).2.symm.trans ((congrArg (fun w => z.boundaryIncl (z.inclIn (w, p))) huv).trans
      (hI v p).2)))
  exact ⟨⟨hc₁.strictMono_of_inj_boundedOrder (h0.le.trans bot_le) hi₁, hc₁⟩,
    ⟨hc₂.strictMono_of_inj_boundedOrder (le_top.trans h1.ge) hi₂, hc₂⟩, h0, h2, h1⟩

/-- The bounding 4-manifold of `x` is the product of the segment and the bounding 3-manifold of
the source, which lies at the bottom. -/
def IsSegmentProduct (x : CSig.TwoHom f g) : Prop :=
  ∃ e : Icc (0 : ℝ) 1 × f.bounding.carrier ≃ₜ x.bounding.carrier,
    ∀ w, e (0, w) = x.boundaryIncl (x.inclSource w)

/-- **Products with the segment have signature zero** on every component: they are deformed onto
the bottom, which lies in the boundary. -/
theorem hasZeroSignature_of_isSegmentProduct {x : CSig.TwoHom f g} (hx : IsSegmentProduct x) :
    x.bounding.HasZeroSignature := by
  obtain ⟨e, he⟩ := hx
  refine hasZeroSignature_of_deformation x.bounding (by simp)
    ⟨fun p => e (0, (e.symm p).2), by fun_prop⟩ (fun p => ?_)
    { toFun := fun p => e (unitInterval.symm p.1 * (e.symm p.2).1, (e.symm p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }
  rw [x.bounding.boundary_eq]
  exact ⟨_, by simp [Manifold.halfLineMk], (he _).symm⟩

end Segment

/-! ### The bicategory of manifolds with bounding manifolds -/

section Cells

open Bicategory

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C ≃ CSig.Obj}
  {hom : ∀ {a b : C}, (a ⟶ b) ≃ CSig.Hom (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ CSig.TwoClass (hom f) (hom g)}
  {cells : BordismB.BicategoryCells 1 C (fun a => (obj a).manifold) (fun f => (hom f).bordism)
    (fun η => (hom₂ η).bordismClass)}

omit [Bicategory C] in
/-- A bicategory whose objects are the closed oriented 1-manifolds with a bounding surface has
more than one object: the empty 1-manifold and the circle bounded by the disc are two. -/
theorem nontrivial_of_equiv_obj (obj : C ≃ CSig.Obj) : Nontrivial C := by
  refine ⟨obj.symm CSig.Obj.empty,
    obj.symm ⟨circle, disc, SignatureSanity.isComponentwise_disc_outEnd⟩, fun h => ?_⟩
  have h1 := congrArg (fun A : CSig.Obj => Nonempty A.manifold.carrier) (obj.symm.injective h)
  have h2 : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  exact (not_nonempty_iff.2 CSig.Obj.isEmpty_manifold_empty) (h1.symm ▸ h2)

variable (K : CSig.BicategoryCells C obj hom hom₂ cells)

include K

/-- The bounding 3-manifold of a composite 1-cell is covered by the bounding 3-manifolds of the
two 1-cells, which meet along the bounding surface of the middle object. -/
theorem range_boundInl_union_range_boundInr {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    range (K.boundInl f g) ∪ range (K.boundInr f g) = univ ∧
      ∀ p : (obj b).bounding.carrier,
        K.boundInl f g ((hom f).boundaryIncl ((hom f).inclOut p)) =
          K.boundInr f g ((hom g).boundaryIncl ((hom g).inclIn p)) :=
  ⟨(range_union_of_isGluing (K.isGluing f g)).2,
    fun p => apply_boundaryIncl_of_isGluing (K.isGluing f g) p⟩

/-- **The bounding 3-manifold of a composite is determined by those of the two 1-cells.**  Any
gluing of the 1-morphisms of `f` and `g` has, by exactly one homeomorphism compatible with the
inclusions of the pieces, the bounding 3-manifold of `f ≫ g`. -/
theorem existsUnique_homeomorph_bounding_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    {h : CSig.Hom (obj a) (obj c)} {a₁ : (hom f).bordism.carrier → h.bordism.carrier}
    {a₂ : (hom g).bordism.carrier → h.bordism.carrier}
    {k₁ : (hom f).bounding.carrier → h.bounding.carrier}
    {k₂ : (hom g).bounding.carrier → h.bounding.carrier}
    (hh : (hom f).IsGluing (hom g) h a₁ a₂ k₁ k₂) :
    ∃! e : (hom (f ≫ g)).bounding.carrier ≃ₜ h.bounding.carrier,
      (∀ p, e (K.boundInl f g p) = k₁ p) ∧ ∀ q, e (K.boundInr f g q) = k₂ q :=
  existsUnique_homeomorph_of_isPieceGluing (K.isGluing f g).2.1 hh.2.1

/-- The bounding 3-manifold of an identity 1-cell is the product of the segment and the bounding
surface of the object, up to a homeomorphism. -/
theorem nonempty_homeomorph_bounding_id (a : C) :
    Nonempty (Icc (0 : ℝ) 1 × (obj a).bounding.carrier ≃ₜ (hom (𝟙 a)).bounding.carrier) := by
  obtain ⟨φ, c, e, -⟩ := K.hom_id a
  exact ⟨e⟩

/-- The surface of an identity 1-cell is the cylinder over the 1-manifold of the object, with both
ends read by the identity. -/
theorem exists_isProduct_id_hom_id (a : C) : ∃ c, IsProduct (hom (𝟙 a)).bordism id c :=
  exists_isProduct_id_of_isProductOver_id (K.hom_id a)

/-- The identity 1-cell of an object without points has no points: its closed-up surface and
its bounding 3-manifold are empty. -/
theorem isEmpty_closed_id (a : C) [IsEmpty (obj a).manifold.carrier] :
    IsEmpty (hom (𝟙 a)).closed.carrier := by
  obtain ⟨e⟩ := nonempty_homeomorph_bounding_id K a
  have := (obj a).isEmpty_bounding
  exact ⟨fun p =>
    isEmptyElim (e.symm ((hom (𝟙 a)).bounding.targetCollar (Manifold.halfLineMk 0, p))).2⟩

/-- Closed 3-manifolds with a bounding 4-manifold are 2-cells between identity 1-cells of an
object without points: the 3-torus with `S¹ × (S¹ × D²)` is such a 2-cell, of signature weight
zero. -/
theorem exists_hom₂_eq_mk_threeTorus (a : C) [IsEmpty (obj a).manifold.carrier] :
    ∃ (_ : IsEmpty (hom (𝟙 a)).closed.carrier) (η : 𝟙 a ⟶ 𝟙 a),
      hom₂ η = CSig.TwoClass.mk (SolidTorus.twoHom (hom (𝟙 a)) (hom (𝟙 a))) ∧
        (hom₂ η).HasZeroSignature := by
  have h := isEmpty_closed_id K a
  refine ⟨h, hom₂.symm (CSig.TwoClass.mk (SolidTorus.twoHom (hom (𝟙 a)) (hom (𝟙 a)))),
    hom₂.apply_symm_apply _, ?_⟩
  rw [hom₂.apply_symm_apply]
  exact hasZeroSignature_mk_threeTorus

/-- Forgetting the bounding manifolds, the 2-morphism of a vertical composite of 2-cells is a
vertical composite of the classes of bordisms of the two 2-cells. -/
theorem bordismClass_hom₂_comp {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    TwoBordism.Class.IsVComp (hom₂ η).bordismClass (hom₂ θ).bordismClass
      (hom₂ (η ≫ θ)).bordismClass :=
  bordismClass_isVComp (K.isVComp η θ)

/-- Forgetting the bounding manifolds, the 2-morphism of a horizontal composite of 2-cells is a
horizontal composite of the classes of bordisms of the two 2-cells, for the inclusions of the
surfaces of the 1-cells in the surfaces of their composites. -/
theorem bordismClass_hom₂_hcomp {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') :
    TwoBordism.Class.IsHComp (cells.inl f g) (cells.inr f g) (cells.inl f' g') (cells.inr f' g')
      (hom₂ η).bordismClass (hom₂ θ).bordismClass (hom₂ ((η ▷ g) ≫ (f' ◁ θ))).bordismClass :=
  bordismClass_isHComp (K.isHComp η θ)

/-- The 2-morphism of a vertical composite of 2-cells has a representative whose bounding
4-manifold is made of the bounding 4-manifolds of representatives of the two 2-cells, glued
along the bounding 3-manifold of the middle 1-cell. -/
theorem exists_isBoundingUnion_hom₂_comp {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    ∃ (x : CSig.TwoHom (hom f) (hom g)) (y : CSig.TwoHom (hom g) (hom h))
      (z : CSig.TwoHom (hom f) (hom h)), CSig.TwoClass.mk x = hom₂ η ∧
        CSig.TwoClass.mk y = hom₂ θ ∧ CSig.TwoClass.mk z = hom₂ (η ≫ θ) ∧
        IsBoundingUnion x y z := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hP, -⟩ := K.isVComp η θ
  exact ⟨x, y, z, hx, hy, hz, i₁, i₂, hP.2.1.1, hP.2.1.2, hP.2.2.1.1, hP.2.2.1.2⟩

/-- If the middle 1-cell has no points, the bounding 4-manifold of a vertical composite is the
disjoint union of the bounding 4-manifolds of the two 2-cells: composing closed 3-manifolds
with their bounding 4-manifolds puts both side by side. -/
theorem exists_isCompl_range_hom₂_comp {a b : C} {f g h : a ⟶ b}
    [IsEmpty (hom g).closed.carrier] (η : f ⟶ g) (θ : g ⟶ h) :
    ∃ (x : CSig.TwoHom (hom f) (hom g)) (y : CSig.TwoHom (hom g) (hom h))
      (z : CSig.TwoHom (hom f) (hom h)) (i₁ : x.bounding.carrier → z.bounding.carrier)
      (i₂ : y.bounding.carrier → z.bounding.carrier), CSig.TwoClass.mk x = hom₂ η ∧
        CSig.TwoClass.mk y = hom₂ θ ∧ CSig.TwoClass.mk z = hom₂ (η ≫ θ) ∧ Injective i₁ ∧
        Injective i₂ ∧ IsCompl (range i₁) (range i₂) := by
  obtain ⟨x, y, z, hx, hy, hz, i₁, i₂, h₁, h₂, hcov, hmeet⟩ :=
    exists_isBoundingUnion_hom₂_comp K η θ
  have hg := (hom g).isEmpty_bounding
  refine ⟨x, y, z, i₁, i₂, hx, hy, hz, h₁, h₂, ?_, codisjoint_iff.2 hcov⟩
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨p, rfl⟩, q, hq⟩
  obtain ⟨w, -⟩ := (hmeet p q).1 hq.symm
  exact isEmptyElim w

/-- The 2-morphism of a horizontal composite of 2-cells has a representative whose bounding
4-manifold is made of the bounding 4-manifolds of representatives of the two 2-cells, glued
along the cylinder over the bounding surface of the middle object, and the bounding 3-manifolds
of its source and of its target lie in its boundary through the inclusions of the bounding
3-manifolds of the 1-cells in those of their composites. -/
theorem exists_isBoundingUnionOver_hom₂_hcomp {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ∃ (x : CSig.TwoHom (hom f) (hom f')) (y : CSig.TwoHom (hom g) (hom g'))
      (z : CSig.TwoHom (hom (f ≫ g)) (hom (f' ≫ g'))), CSig.TwoClass.mk x = hom₂ η ∧
        CSig.TwoClass.mk y = hom₂ θ ∧ CSig.TwoClass.mk z = hom₂ ((η ▷ g) ≫ (f' ◁ θ)) ∧
        IsBoundingUnionOver x y z (K.boundInl f g) (K.boundInr f g) (K.boundInl f' g')
          (K.boundInr f' g') := by
  obtain ⟨x, y, z, hx, hy, hz, j, j', i, i', -, hP, h1, h2, h3, h4, -⟩ := K.isHComp η θ
  exact ⟨x, y, z, hx, hy, hz, i, i', hP.2.1.1, hP.2.1.2, hP.2.2.1.1, hP.2.2.1.2, h1, h2, h3, h4⟩

/-- The identity 2-cell of a 1-cell is, under the bounding manifolds, the class of the cylinder
over its surface, and it has a representative whose bounding 4-manifold has signature zero. -/
theorem hom₂_id_spec {a b : C} (f : a ⟶ b) :
    (hom₂ (𝟙 f)).bordismClass = TwoBordism.Class.id (hom f).bordism ∧
      ∃ x : CSig.TwoHom (hom f) (hom f), CSig.TwoClass.mk x = hom₂ (𝟙 f) ∧
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0 :=
  ⟨cells.hom₂_id f, exists_isSignature_of_hasZeroSignature (K.hom₂_id f)⟩

/-- The associator of three 1-cells is, under the bounding manifolds, the class of a mapping
cylinder between the two composites, and it has a representative whose bounding 4-manifold has
signature zero. -/
theorem hom₂_associator_spec {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (∃ Θ, (hom₂ (α_ f g h).hom).bordismClass.IsMappingCylinder Θ) ∧
      ∃ x : CSig.TwoHom (hom ((f ≫ g) ≫ h)) (hom (f ≫ g ≫ h)),
        CSig.TwoClass.mk x = hom₂ (α_ f g h).hom ∧
          Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0 := by
  obtain ⟨Θ, hΘ, -⟩ := cells.associator f g h
  exact ⟨⟨Θ, hΘ⟩, exists_isSignature_of_hasZeroSignature (K.associator f g h)⟩

/-- The left unitor of a 1-cell is, under the bounding manifolds, the class of a mapping
cylinder onto its surface, and it has a representative whose bounding 4-manifold has signature
zero. -/
theorem hom₂_leftUnitor_spec {a b : C} (f : a ⟶ b) :
    (∃ Θ, (hom₂ (λ_ f).hom).bordismClass.IsMappingCylinder Θ) ∧
      ∃ x : CSig.TwoHom (hom (𝟙 a ≫ f)) (hom f), CSig.TwoClass.mk x = hom₂ (λ_ f).hom ∧
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0 := by
  obtain ⟨Θ, hΘ, -⟩ := cells.leftUnitor f
  exact ⟨⟨Θ, hΘ⟩, exists_isSignature_of_hasZeroSignature (K.leftUnitor f)⟩

/-- The right unitor of a 1-cell is, under the bounding manifolds, the class of a mapping
cylinder onto its surface, and it has a representative whose bounding 4-manifold has signature
zero. -/
theorem hom₂_rightUnitor_spec {a b : C} (f : a ⟶ b) :
    (∃ Θ, (hom₂ (ρ_ f).hom).bordismClass.IsMappingCylinder Θ) ∧
      ∃ x : CSig.TwoHom (hom (f ≫ 𝟙 b)) (hom f), CSig.TwoClass.mk x = hom₂ (ρ_ f).hom ∧
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0 := by
  obtain ⟨Θ, hΘ, -⟩ := cells.rightUnitor f
  exact ⟨⟨Θ, hΘ⟩, exists_isSignature_of_hasZeroSignature (K.rightUnitor f)⟩

/-- The identity 1-cell of an object without points has more than one 2-cell to itself: the
empty 3-manifold and the 3-torus with `S¹ × (S¹ × D²)` are different 2-cells.  So a bicategory
with at most one 2-cell between any two 1-cells is not a bicategory of manifolds with bounding
manifolds. -/
theorem not_subsingleton_hom₂_id (a : C) [IsEmpty (obj a).manifold.carrier] :
    ¬ Subsingleton (𝟙 a ⟶ 𝟙 a) := by
  have h := isEmpty_closed_id K a
  intro hs
  have h1 : hom₂ (hom₂.symm (CSig.TwoClass.mk (CSig.TwoHom.empty (hom (𝟙 a)) (hom (𝟙 a))))) =
      hom₂ (hom₂.symm (CSig.TwoClass.mk (SolidTorus.twoHom (hom (𝟙 a)) (hom (𝟙 a))))) :=
    congrArg _ (Subsingleton.elim _ _)
  rw [hom₂.apply_symm_apply, hom₂.apply_symm_apply] at h1
  have hne : Nonempty (SolidTorus.twoHom (hom (𝟙 a)) (hom (𝟙 a))).bordism.carrier :=
    SolidTorus.nonempty_threeTorus
  have hem := (CSig.TwoHom.empty (hom (𝟙 a)) (hom (𝟙 a))).isEmpty_bordism
  exact SignatureSanity.mk_ne_mk_of_isEmpty_of_nonempty _ _ h1

/-- **The 2-cells remember signatures.**  Between identity 1-cells of an object without points
there are two different 2-cells with the same class of bordisms, real projective 3-space with
bounding 4-manifolds of signatures `1` and `-1`; neither is the identity 2-cell. -/
theorem exists_bordismClass_hom₂_eq_and_ne (a : C) [IsEmpty (obj a).manifold.carrier] :
    ∃ η η' : 𝟙 a ⟶ 𝟙 a, (hom₂ η).bordismClass = (hom₂ η').bordismClass ∧ η ≠ η' ∧
      ¬ (hom₂ η).HasZeroSignature ∧ ¬ (hom₂ η').HasZeroSignature ∧
      η ≠ 𝟙 (𝟙 a) ∧ η' ≠ 𝟙 (𝟙 a) := by
  have h := isEmpty_closed_id K a
  obtain ⟨x, y, hxy, -, -, hne, hx, hy⟩ := exists_bordismClass_eq_and_ne (hom (𝟙 a)) (hom (𝟙 a))
  refine ⟨hom₂.symm (CSig.TwoClass.mk x), hom₂.symm (CSig.TwoClass.mk y), ?_,
    fun he => hne (hom₂.symm.injective he), ?_, ?_, fun he => hx ?_, fun he => hy ?_⟩
  · rw [hom₂.apply_symm_apply, hom₂.apply_symm_apply]
    exact hxy
  · rwa [hom₂.apply_symm_apply]
  · rwa [hom₂.apply_symm_apply]
  · rw [← hom₂.apply_symm_apply (CSig.TwoClass.mk x), he]
    exact K.hom₂_id _
  · rw [← hom₂.apply_symm_apply (CSig.TwoClass.mk y), he]
    exact K.hom₂_id _

/-- **Weights do not cancel in composites of closed 3-manifolds.**  If the middle 1-cell has no
points and `η` has not signature weight zero, neither has `η ≫ θ`, whatever `θ` is: the bounding
4-manifold of `η` is a union of components of that of the composite. -/
theorem not_hasZeroSignature_hom₂_comp {a b : C} {f g h : a ⟶ b}
    [IsEmpty (hom g).closed.carrier] (η : f ⟶ g) (θ : g ⟶ h)
    (hη : ¬ (hom₂ η).HasZeroSignature) : ¬ (hom₂ (η ≫ θ)).HasZeroSignature := fun h0 => by
  obtain ⟨x, y, z, hx, -, hz, -, -, i₁, i₂, -, -, -, hP, -⟩ := K.isVComp η θ
  have hg := (hom g).isEmpty_bounding
  exact hη ⟨x, hx,
    hasZeroSignature_of_isPieceGluing_of_isEmpty hP (hasZeroSignature_of_mk_eq h0 hz)⟩

/-- The 2-cells of signature `1` and `-1` on real projective 3-space are not invertible: composed
with any 2-cell they are no identity. -/
theorem exists_forall_comp_ne_id (a : C) [IsEmpty (obj a).manifold.carrier] :
    ∃ η : 𝟙 a ⟶ 𝟙 a, ∀ θ : 𝟙 a ⟶ 𝟙 a, η ≫ θ ≠ 𝟙 (𝟙 a) := by
  obtain ⟨η, -, -, -, hη, -⟩ := exists_bordismClass_hom₂_eq_and_ne K a
  have := isEmpty_closed_id K a
  exact ⟨η, fun θ h => not_hasZeroSignature_hom₂_comp K η θ hη (h ▸ K.hom₂_id _)⟩

/-- Weights do not cancel in horizontal composites over an object without points: if `η` has
not signature weight zero, neither has the horizontal composite of `η` and `θ`. -/
theorem not_hasZeroSignature_hom₂_hcomp {a b c : C} [IsEmpty (obj b).manifold.carrier]
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')
    (hη : ¬ (hom₂ η).HasZeroSignature) :
    ¬ (hom₂ ((η ▷ g) ≫ (f' ◁ θ))).HasZeroSignature :=
  not_hasZeroSignature_of_isHComp (K.isHComp η θ) hη

/-- The identity 2-cell composed with itself is a gluing along a piece with points: the cylinder
over the surface of a 1-cell, which is the bordism class of its identity 2-cell, is glued with
its own orientation from two copies of itself along that surface. -/
theorem exists_isPieceGluing_hom₂_id {a b : C} (f : a ⟶ b) :
    (hom₂ (𝟙 f)).bordismClass = TwoBordism.Class.mk (TwoBordism.cylinder (hom f).bordism) ∧
      ∃ j₁ j₂ : (TwoBordism.cylinder (hom f).bordism).carrier →
          (TwoBordism.cylinder (hom f).bordism).carrier,
        IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1))
          (TwoBordism.cylinder (hom f).bordism).targetCollar
          (TwoBordism.cylinder (hom f).bordism).sourceCollar
          (TwoBordism.cylinder (hom f).bordism).orientation
          (TwoBordism.cylinder (hom f).bordism).orientation
          (TwoBordism.cylinder (hom f).bordism).orientation j₁ j₂ :=
  ⟨(hom₂_id_spec K f).1, exists_isPieceGluing_cylinder (hom f).bordism⟩

/-- Every representative of the class of an identity 2-cell, of an associator or of a unitor has
signature zero on every component. -/
theorem hasZeroSignature_representative {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (∀ x, CSig.TwoClass.mk x = hom₂ (𝟙 f) → x.bounding.HasZeroSignature) ∧
      (∀ x, CSig.TwoClass.mk x = hom₂ (α_ f g h).hom → x.bounding.HasZeroSignature) ∧
      (∀ x, CSig.TwoClass.mk x = hom₂ (λ_ f).hom → x.bounding.HasZeroSignature) ∧
      ∀ x, CSig.TwoClass.mk x = hom₂ (ρ_ f).hom → x.bounding.HasZeroSignature :=
  ⟨fun _ hx => hasZeroSignature_of_mk_eq (K.hom₂_id f) hx,
    fun _ hx => hasZeroSignature_of_mk_eq (K.associator f g h) hx,
    fun _ hx => hasZeroSignature_of_mk_eq (K.leftUnitor f) hx,
    fun _ hx => hasZeroSignature_of_mk_eq (K.rightUnitor f) hx⟩

/-- A cup and a cap are 1-cells composable over an object with points; they glue to the sphere
with one ball, and in their composite too the two bounding balls meet, so its bounding
3-manifold is connected. -/
theorem exists_connectedSpace_bounding_comp :
    ∃ (a b : C) (f : a ⟶ b) (g : b ⟶ a), Nonempty (obj b).manifold.carrier ∧
      (∃ (h : a ⟶ a) (a₁ : (hom f).bordism.carrier → (hom h).bordism.carrier)
        (a₂ : (hom g).bordism.carrier → (hom h).bordism.carrier)
        (k₁ : (hom f).bounding.carrier → (hom h).bounding.carrier)
        (k₂ : (hom g).bounding.carrier → (hom h).bounding.carrier),
        ConnectedSpace (hom h).bounding.carrier ∧
          (hom f).IsGluing (hom g) (hom h) a₁ a₂ k₁ k₂) ∧
      ConnectedSpace (hom (f ≫ g)).bounding.carrier := by
  obtain ⟨U, A, F, G, H, a₁, a₂, k₁, k₂, hA, ⟨hF, hG, hH⟩, hgl⟩ := CSig.exists_cupCap
  have aux : ∀ U' A', U' = U → A' = A → ∃ (f : CSig.Hom U' A') (g : CSig.Hom A' U')
      (h : CSig.Hom U' U') (a₁ : f.bordism.carrier → h.bordism.carrier)
      (a₂ : g.bordism.carrier → h.bordism.carrier) (k₁ : f.bounding.carrier → h.bounding.carrier)
      (k₂ : g.bounding.carrier → h.bounding.carrier), Nonempty A'.manifold.carrier ∧
        (ConnectedSpace f.bounding.carrier ∧ ConnectedSpace g.bounding.carrier ∧
          ConnectedSpace h.bounding.carrier) ∧ f.IsGluing g h a₁ a₂ k₁ k₂ := by
    rintro _ _ rfl rfl
    exact ⟨F, G, H, a₁, a₂, k₁, k₂, hA, ⟨hF, hG, hH⟩, hgl⟩
  obtain ⟨F', G', H', b₁, b₂, l₁, l₂, hN, ⟨hf, hg, hh⟩, hgl'⟩ :=
    aux _ _ (obj.apply_symm_apply U) (obj.apply_symm_apply A)
  refine ⟨obj.symm U, obj.symm A, hom.symm F', hom.symm G', hN, ⟨hom.symm H', ?_⟩, ?_⟩
  · rw [hom.apply_symm_apply, hom.apply_symm_apply, hom.apply_symm_apply]
    exact ⟨b₁, b₂, l₁, l₂, hh, hgl'⟩
  · obtain ⟨p⟩ := hN
    obtain ⟨⟨hc₁, hc₂⟩, -, ⟨hcov, -⟩, -⟩ := (K.isGluing (hom.symm F') (hom.symm G')).2.1
    have hmeet := (range_boundInl_union_range_boundInr K (hom.symm F') (hom.symm G')).2
      ((obj (obj.symm A)).bounding.outEnd p)
    have : ConnectedSpace (hom (hom.symm F')).bounding.carrier := by
      rw [hom.apply_symm_apply]; exact hf
    have : ConnectedSpace (hom (hom.symm G')).bounding.carrier := by
      rw [hom.apply_symm_apply]; exact hg
    have h2 : K.boundInl (hom.symm F') (hom.symm G') ((hom (hom.symm F')).boundaryIncl
        ((hom (hom.symm F')).inclOut ((obj (obj.symm A)).bounding.outEnd p))) ∈
          range (K.boundInr (hom.symm F') (hom.symm G')) := ⟨_, hmeet.symm⟩
    have hpre := IsPreconnected.union _ (mem_range_self _) h2
      (isPreconnected_range hc₁) (isPreconnected_range hc₂)
    rw [hcov] at hpre
    exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := ⟨K.boundInl _ _ (Classical.arbitrary _)⟩ }


include K in
/-- **Two different bounding 4-manifolds of equal signature are one 2-cell.**  For a connected
surface `W` whose boundary is one circle and which makes the torus with a disc, the 3-torus with
`S¹ × (S¹ × W)` and the 3-torus with `S¹ × (S¹ × D²)` are one 2-cell of the bicategory, of
signature weight zero. -/
theorem exists_hom₂_eq_mk_circleProd (a : C) [IsEmpty (obj a).manifold.carrier] :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle)
      (_ : IsEmpty (hom (𝟙 a)).closed.carrier) (η : 𝟙 a ⟶ 𝟙 a)
      (x : CSig.TwoHom (hom (𝟙 a)) (hom (𝟙 a))),
      ConnectedSpace W.carrier ∧
        Nonempty (x.bounding.carrier ≃ₜ Circle × (Circle × W.carrier)) ∧
        CSig.TwoClass.mk x = hom₂ η ∧
        hom₂ η = CSig.TwoClass.mk (SolidTorus.twoHom (hom (𝟙 a)) (hom (𝟙 a))) ∧
        x.bounding.HasZeroSignature := by
  have h := isEmpty_closed_id K a
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, hj⟩ := exists_isGluing_cap SolidTorus.torus
  have hc : IsComponentwise fun p : SolidTorus.ThreeTorus =>
      (SignatureSanity.circleProdBounding W).collar (Manifold.halfLineMk 0, p) :=
    @SignatureSanity.isComponentwise_of_connectedSpace _ _ _ _
      (inferInstanceAs (ConnectedSpace SolidTorus.ThreeTorus))
      (inferInstanceAs (PreconnectedSpace (SolidTorus.Core × (SolidTorus.Core × W.carrier)))) _
  obtain ⟨hq, hz⟩ := mk_ofClosed_eq_of_isCobordant (hom (𝟙 a)) (hom (𝟙 a))
    SolidTorus.threeTorusOrientation (W := SignatureSanity.circleProdBounding W)
    (W' := SolidTorus.bounding) hc SolidTorus.isComponentwise_bounding
    (SignatureSanity.isCobordant_circleProdBounding hj)
  have e : SolidTorus.Core ≃ₜ Circle :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm
  refine ⟨W, h, hom₂.symm (CSig.TwoClass.mk (SolidTorus.twoHom (hom (𝟙 a)) (hom (𝟙 a)))), _, hW,
    ⟨e.prodCongr (e.prodCongr (Homeomorph.refl _))⟩, hq.trans (hom₂.apply_symm_apply _).symm,
    hom₂.apply_symm_apply _,
    (hasZeroSignature_mk_iff _).1 (hz.2 hasZeroSignature_bounding_threeTorus)⟩

include K in
/-- **Vertical composition over a middle 1-cell with points.**  Over the identity 1-cell of the
circle with its disc, whose bounding 3-manifold is a cylinder over the disc, the bounding
4-manifold of a composite of two identity 2-cells is glued from those of the two along that
cylinder: the two parts have a point in common, so they are not put side by side. -/
theorem exists_not_disjoint_range_hom₂_comp :
    ∃ (a : C) (x y z : CSig.TwoHom (hom (𝟙 a)) (hom (𝟙 a)))
      (i₁ : x.bounding.carrier → z.bounding.carrier) (i₂ : y.bounding.carrier → z.bounding.carrier),
      Nonempty (hom (𝟙 a)).bounding.carrier ∧
        CSig.TwoClass.mk x = hom₂ (𝟙 (𝟙 a)) ∧ CSig.TwoClass.mk y = hom₂ (𝟙 (𝟙 a)) ∧
        CSig.TwoClass.mk z = hom₂ (𝟙 (𝟙 a)) ∧ z.bounding.HasZeroSignature ∧
        range i₁ ∪ range i₂ = univ ∧ ¬ Disjoint (range i₁) (range i₂) := by
  let O : CSig.Obj := ⟨circle, disc, SignatureSanity.isComponentwise_disc_outEnd⟩
  obtain ⟨e⟩ := nonempty_homeomorph_bounding_id K (obj.symm O)
  have hne : Nonempty (obj (obj.symm O)).bounding.carrier := by
    rw [obj.apply_symm_apply]
    exact (⟨(1 : Circle)⟩ : Nonempty circle.carrier).map disc.outEnd
  obtain ⟨p⟩ := hne
  have hw : Nonempty (hom (𝟙 (obj.symm O))).bounding.carrier := ⟨e (0, p)⟩
  obtain ⟨x, y, z, hx, hy, hz, i₁, i₂, -, -, hcov, hmeet⟩ :=
    exists_isBoundingUnion_hom₂_comp K (𝟙 (𝟙 (obj.symm O))) (𝟙 (𝟙 (obj.symm O)))
  rw [Category.id_comp] at hz
  obtain ⟨w⟩ := hw
  refine ⟨obj.symm O, x, y, z, i₁, i₂, ⟨w⟩, hx, hy, hz,
    (hasZeroSignature_mk_iff z).1 (hz ▸ K.hom₂_id _), hcov, fun hd => ?_⟩
  have he := (hmeet _ _).2 ⟨w, rfl, rfl⟩
  exact Set.disjoint_iff.1 hd ⟨mem_range_self _, _, he.symm⟩


end Cells

/-! ### An instance, and what every instance determines -/

section Instance

open Bicategory

open BordismPresentation.Signature (WeightsDetermine)

/-- **The conditions hold together.**  With the two classical facts on bordism groups — every
class of 3-dimensional bordisms bounds with signature zero (Ω₃ = 0) and signatures determine
bounding 4-manifolds up to bordism (Ω₄ = ℤ), both theorems, whose proofs rest on handle
decompositions of 4-manifolds — there are a bicategory structure on the objects,
1-morphisms and classes of 2-morphisms themselves, a structure of oriented bordism bicategory on
its cells and inclusions of bounding 3-manifolds meeting all the conditions.  In it the signature
is visible: an endomorphism of an identity 1-cell which is not the identity and has no inverse,
and a composite 1-cell whose bounding 3-manifold is connected. -/
theorem exists_bicategoryCells
    (hzero : ∀ {A B : CSig.Obj} (f g : CSig.Hom A B)
      (K : TwoBordism.Class f.bordism g.bordism),
      ∃ c : CSig.TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ A B : CSig.Obj, WeightsDetermine A B) :
    ∃ (C : Type 1) (_ : Bicategory.{1, 1} C) (obj : C ≃ CSig.Obj)
      (hom : ∀ {a b : C}, (a ⟶ b) ≃ CSig.Hom (obj a) (obj b))
      (hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ CSig.TwoClass (hom f) (hom g))
      (cells : BordismB.BicategoryCells 1 C (fun a => (obj a).manifold)
        (fun f => (hom f).bordism) (fun η => (hom₂ η).bordismClass))
      (_ : CSig.BicategoryCells C obj hom hom₂ cells),
      (∃ (a : C) (η η' : 𝟙 a ⟶ 𝟙 a), (hom₂ η).bordismClass = (hom₂ η').bordismClass ∧ η ≠ η' ∧
        ∀ θ : 𝟙 a ⟶ 𝟙 a, η ≫ θ ≠ 𝟙 (𝟙 a)) ∧
      ∃ (a b : C) (f : a ⟶ b) (g : b ⟶ a), ConnectedSpace (hom (f ≫ g)).bounding.carrier := by
  obtain ⟨O, hO⟩ := FurtherTheory.SignatureGluing.exists_operationLaws hzero hdet
  obtain ⟨C, _, obj, hom, hom₂, cells, ⟨K⟩⟩ : ∃ (C : Type 1) (_ : Bicategory.{1, 1} C)
      (obj : C ≃ CSig.Obj) (hom : ∀ {a b : C}, (a ⟶ b) ≃ CSig.Hom (obj a) (obj b))
      (hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ CSig.TwoClass (hom f) (hom g))
      (cells : BordismB.BicategoryCells 1 C (fun a => (obj a).manifold)
        (fun f => (hom f).bordism) (fun η => (hom₂ η).bordismClass)),
      Nonempty (CSig.BicategoryCells C obj hom hom₂ cells) :=
    ⟨_, BordismPresentation.Signature.bicategory hO, _, _, _, _,
      ⟨BordismPresentation.Signature.bicategoryCells hO⟩⟩
  have : IsEmpty (obj (obj.symm CSig.Obj.empty)).manifold.carrier := by
    rw [obj.apply_symm_apply]
    exact CSig.Obj.isEmpty_manifold_empty
  obtain ⟨η, η', h₁, h₂, h₃, -⟩ :=
    exists_bordismClass_hom₂_eq_and_ne K (obj.symm CSig.Obj.empty)
  have := isEmpty_closed_id K (obj.symm CSig.Obj.empty)
  obtain ⟨a, b, f, g, -, -, h₄⟩ := exists_connectedSpace_bounding_comp K
  exact ⟨C, _, obj, hom, hom₂, cells, K, ⟨_, η, η', h₁, h₂,
    fun θ h => not_hasZeroSignature_hom₂_comp K η θ h₃ (h ▸ K.hom₂_id _)⟩, a, b, f, g, h₄⟩

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C ≃ CSig.Obj}
  {hom : ∀ {a b : C}, (a ⟶ b) ≃ CSig.Hom (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ CSig.TwoClass (hom f) (hom g)}
  {cells : BordismB.BicategoryCells 1 C (fun a => (obj a).manifold) (fun f => (hom f).bordism)
    (fun η => (hom₂ η).bordismClass)}

/-- A bicategory with at most one 2-cell between any two 1-cells carries no such structure. -/
theorem isEmpty_bicategoryCells_of_subsingleton
    (h : ∀ {a b : C} (f g : a ⟶ b), Subsingleton (f ⟶ g)) :
    IsEmpty (CSig.BicategoryCells C obj hom hom₂ cells) := ⟨fun K => by
  have : IsEmpty (obj (obj.symm CSig.Obj.empty)).manifold.carrier := by
    rw [obj.apply_symm_apply]
    exact CSig.Obj.isEmpty_manifold_empty
  exact not_subsingleton_hom₂_id K (obj.symm CSig.Obj.empty) (h _ _)⟩

variable (K : CSig.BicategoryCells C obj hom hom₂ cells)

include K

/-- **Naming the structure 2-cells by class and weight is no choice**: the identity 2-cell, the
associator and the two unitors are the only 2-morphisms of weight zero over their classes of
bordisms, signatures determining bounding 4-manifolds up to bordism. -/
theorem structure_cells_unique (hdet : ∀ A B : CSig.Obj, WeightsDetermine A B) {a b c d : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (∀ η : f ⟶ f, (hom₂ η).HasZeroSignature →
      (hom₂ η).bordismClass = TwoBordism.Class.id (hom f).bordism → η = 𝟙 f) ∧
    (∀ η : (f ≫ g) ≫ h ⟶ f ≫ g ≫ h, (hom₂ η).HasZeroSignature →
      (hom₂ η).bordismClass = (hom₂ (α_ f g h).hom).bordismClass → η = (α_ f g h).hom) ∧
    (∀ η : 𝟙 a ≫ f ⟶ f, (hom₂ η).HasZeroSignature →
      (hom₂ η).bordismClass = (hom₂ (λ_ f).hom).bordismClass → η = (λ_ f).hom) ∧
    ∀ η : f ≫ 𝟙 b ⟶ f, (hom₂ η).HasZeroSignature →
      (hom₂ η).bordismClass = (hom₂ (ρ_ f).hom).bordismClass → η = (ρ_ f).hom :=
  have key {a b : C} {u v : a ⟶ b} {η θ : u ⟶ v} (hη : (hom₂ η).HasZeroSignature)
      (hθ : (hom₂ θ).HasZeroSignature)
      (he : (hom₂ η).bordismClass = (hom₂ θ).bordismClass) : η = θ :=
    hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature (hdet _ _) hη hθ he)
  ⟨fun _ h0 he => key h0 (K.hom₂_id f) (he.trans (cells.hom₂_id f).symm),
    fun _ h0 he => key h0 (K.associator f g h) he, fun _ h0 he => key h0 (K.leftUnitor f) he,
    fun _ h0 he => key h0 (K.rightUnitor f) he⟩

/-- **The structure 2-cells are the products with the segment.**  A bordism whose bounding
4-manifold is the product of the segment and the bounding 3-manifold of its source represents the
identity 2-cell if it is the cylinder over the surface, and the associator or a unitor if it is in
the class of bordisms of that 2-cell, signatures determining bounding 4-manifolds up to
bordism. -/
theorem structure_cells_eq_of_isSegmentProduct (hdet : ∀ A B : CSig.Obj, WeightsDetermine A B)
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (∀ x : CSig.TwoHom (hom f) (hom f), IsSegmentProduct x →
      TwoBordism.Class.mk x.bordism = TwoBordism.Class.id (hom f).bordism →
        CSig.TwoClass.mk x = hom₂ (𝟙 f)) ∧
    (∀ x : CSig.TwoHom (hom ((f ≫ g) ≫ h)) (hom (f ≫ g ≫ h)), IsSegmentProduct x →
      TwoBordism.Class.mk x.bordism = (hom₂ (α_ f g h).hom).bordismClass →
        CSig.TwoClass.mk x = hom₂ (α_ f g h).hom) ∧
    (∀ x : CSig.TwoHom (hom (𝟙 a ≫ f)) (hom f), IsSegmentProduct x →
      TwoBordism.Class.mk x.bordism = (hom₂ (λ_ f).hom).bordismClass →
        CSig.TwoClass.mk x = hom₂ (λ_ f).hom) ∧
    ∀ x : CSig.TwoHom (hom (f ≫ 𝟙 b)) (hom f), IsSegmentProduct x →
      TwoBordism.Class.mk x.bordism = (hom₂ (ρ_ f).hom).bordismClass →
        CSig.TwoClass.mk x = hom₂ (ρ_ f).hom :=
  have key {a b : C} {u v : a ⟶ b} {η : u ⟶ v} (hη : (hom₂ η).HasZeroSignature)
      (x : CSig.TwoHom (hom u) (hom v)) (hx : IsSegmentProduct x)
      (he : TwoBordism.Class.mk x.bordism = (hom₂ η).bordismClass) :
      CSig.TwoClass.mk x = hom₂ η :=
    WeightsDetermine.eq_of_hasZeroSignature (hdet _ _)
      ((hasZeroSignature_mk_iff x).2 (hasZeroSignature_of_isSegmentProduct hx)) hη he
  ⟨fun x hx he => key (K.hom₂_id f) x hx (he.trans (cells.hom₂_id f).symm),
    key (K.associator f g h), key (K.leftUnitor f), key (K.rightUnitor f)⟩

/-- **The bounding 4-manifolds are determined by their signature.**  Over a connected closed-up
3-manifold every integer is the signature of exactly one 2-cell of the given bordism class,
signatures determining bounding 4-manifolds up to bordism; without that assumption there is at
least one. -/
theorem exists_hom₂_isSignature_and_unique {a b : C} {f g : a ⟶ b}
    (x : CSig.TwoHom (hom f) (hom g)) [PreconnectedSpace x.closed.carrier]
    (p : x.closed.carrier) (n : ℤ) :
    ∃ η : f ⟶ g, (hom₂ η).bordismClass = TwoBordism.Class.mk x.bordism ∧
      (∃ y, CSig.TwoClass.mk y = hom₂ η ∧ Manifold.IsSignature 1 y.bounding.orientation n) ∧
      (WeightsDetermine (obj a) (obj b) → ∀ θ : f ⟶ g, ∀ z, CSig.TwoClass.mk z = hom₂ θ →
        (hom₂ θ).bordismClass = TwoBordism.Class.mk x.bordism →
        Manifold.IsSignature 1 z.bounding.orientation n → θ = η) := by
  obtain ⟨y, hy, hys, hu⟩ := exists_isSignature_and_unique x p n
  exact ⟨hom₂.symm (CSig.TwoClass.mk y), (congrArg _ (hom₂.apply_symm_apply _)).trans hy,
    ⟨y, (hom₂.apply_symm_apply _).symm, hys⟩,
    fun hdet θ z hz hb hzs => hom₂.eq_symm_apply.2
      (hz.symm.trans (hu hdet z (((congrArg CSig.TwoClass.bordismClass hz).trans hb)) hzs).symm)⟩

/-- **The compositions are forced**: a 2-morphism glued from those of two 2-cells along a
surface is that of their vertical composite, and one glued along a side is that of their
horizontal composite. -/
theorem comp_unique (hdet : ∀ A B : CSig.Obj, WeightsDetermine A B) {a b c : C}
    {f f' f'' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (η' : f' ⟶ f'') (θ : g ⟶ g') :
    (∀ x, (hom₂ η).IsVComp (hom₂ η') x → hom₂.symm x = η ≫ η') ∧
    ∀ x, CSig.TwoClass.IsHComp (cells.inl f g) (cells.inr f g) (cells.inl f' g')
      (cells.inr f' g') (K.boundInl f g) (K.boundInr f g) (K.boundInl f' g') (K.boundInr f' g')
      (hom₂ η) (hom₂ θ) x → hom₂.symm x = (η ▷ g) ≫ (f' ◁ θ) :=
  ⟨fun _ hx => hom₂.symm_apply_eq.2 ((isVComp_unique hx (K.isVComp η η')).2 (hdet _ _)),
    fun _ hx => hom₂.symm_apply_eq.2 ((isHComp_unique hx (K.isHComp η θ)).2 (hdet _ _))⟩

/-- **Invertible 2-cells between closed 3-manifolds have weight zero**: in the bicategory a
2-cell with a right inverse over a 1-cell without points has signature weight zero. -/
theorem hasZeroSignature_of_comp_eq_id {a b : C} {f g : a ⟶ b}
    [IsEmpty (hom g).closed.carrier] {η : f ⟶ g} {θ : g ⟶ f} (h : η ≫ θ = 𝟙 f) :
    (hom₂ η).HasZeroSignature :=
  by_contra fun hη => not_hasZeroSignature_hom₂_comp K η θ hη (h ▸ K.hom₂_id f)

end Instance

end BordismB.SignatureGluingSanity
