/-
Tests for manifolds bounded by a given closed manifold and for their unions.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Glue
import Canon.Bordism.GlueAlong
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Bordism.SigmaManifold
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.SignatureBallHom
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.UniversalPairing.Union
import Canon.Manifold.ClosedSignature.Sanity
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Tests for `Canon.Bordism.SigmaManifold`

Every `S`-manifold has a collar and every bordism from the empty manifold to `S` gives one, with
the collar forgotten.  For empty `S` the classes are those of closed oriented manifolds and a
union is a disjoint union with the reverse; for bordisms the gluing with the reverse is a union.
The straight and the crossed pair of intervals differ by their identifications alone, the interval
is not bounded by two positive points, and maps which do not reverse orientation, do not cover,
fold, overlap, or bend the two-sided collar at the seam give no union,
and collars of the two ends of an interval which meet are no collar.  The orientation of a union
is that of the first manifold: the complex projective plane and the empty manifold make up the
plane, not the plane with the opposite orientation, and in the other order only that one.
-/

noncomputable section

namespace BordismB.SigmaManifoldSanity

open scoped Manifold ContDiff
open Function Set
open ClosedOrientedManifold (empty)

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-! ### General properties -/

/-- The identification is injective: each boundary point comes from one point of `S`. -/
theorem boundaryMap_injective (A : SigmaManifold S) : Injective A.boundaryMap :=
  A.isBoundary_boundaryMap.2.1.injective

/-- The identification reaches exactly the boundary. -/
theorem range_boundaryMap (A : SigmaManifold S) :
    range A.boundaryMap = (𝓡∂ (m + 1)).boundary A.carrier :=
  A.isBoundary_boundaryMap.2.2.1

/-- A manifold with nonempty `S` as boundary is not closed. -/
theorem boundary_nonempty [Nonempty S.carrier] (A : SigmaManifold S) :
    ((𝓡∂ (m + 1)).boundary A.carrier).Nonempty := by
  rw [← range_boundaryMap]
  exact range_nonempty _

/-- The class of a manifold and that of a second one agree exactly when an orientation-preserving
diffeomorphism carries the one identification to the other. -/
theorem class_mk_eq_mk_iff (A B : SigmaManifold S) :
    SigmaManifold.Class.mk A = SigmaManifold.Class.mk B ↔
      ∃ f : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
        A.orientation.Preserves B.orientation f ∧ f ∘ A.boundaryMap = B.boundaryMap := by
  rw [SigmaManifold.Class.mk_eq_mk]
  exact ⟨fun ⟨f, h, h'⟩ => ⟨f, h, funext h'⟩, fun ⟨f, h, h'⟩ => ⟨f, h, congrFun h'⟩⟩

/-- Every class is the class of a manifold. -/
theorem exists_class_mk_eq (c : SigmaManifold.Class S) : ∃ A, SigmaManifold.Class.mk A = c :=
  Quotient.exists_rep c

/-- The boundary of every such manifold has a collar. -/
theorem exists_isCollar (A : SigmaManifold S) : ∃ a, A.IsCollar a := by
  refine Manifold.exists_collar_of_embedding A.contMDiff_boundaryMap (boundaryMap_injective A)
    (fun x => ?_) A.isBoundary_boundaryMap.2.2.2.1
  exact (range_boundaryMap A).subset ⟨x, rfl⟩

/-- A collar meets the boundary in `S` alone: at time `0` it is injective and gives every
boundary point. -/
theorem image_collar_zero (A : SigmaManifold S) {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    (ha : A.IsCollar a) :
    range (fun p => a (Manifold.halfLineMk 0, p)) = (𝓡∂ (m + 1)).boundary A.carrier := by
  rw [← range_boundaryMap]
  exact congrArg range (funext ha.2.2)

/-- A map which is constant in time is not a collar. -/
theorem not_isCollar_boundaryMap_snd [Nonempty S.carrier] (A : SigmaManifold S) :
    ¬ A.IsCollar (fun q => A.boundaryMap q.2) := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  have h1 := h.2.1 (a₁ := (Manifold.halfLineMk 0, p)) (a₂ := (Manifold.halfLineMk 1, p)) rfl
  have h2 := congrArg (fun t : EuclideanHalfSpace 1 => t.1 0) (Prod.mk.inj h1).1
  simp [Manifold.halfLineMk] at h2

/-- The two halves of the two-sided collar: the first manifold on `s ≤ 0`, read backwards. -/
theorem unionBicollar_of_nonpos {A B : SigmaManifold S} {X : Type}
    (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (b : EuclideanHalfSpace 1 × S.carrier → B.carrier) (i : A.carrier → X) (j : B.carrier → X)
    {s : ℝ} (hs : s ≤ 0) (p : S.carrier) :
    SigmaManifold.unionBicollar a b i j (s, p) = i (a (Manifold.halfLineMk (-s), p)) :=
  if_pos hs

/-- The two halves of the two-sided collar: the second manifold on `0 < s`. -/
theorem unionBicollar_of_pos {A B : SigmaManifold S} {X : Type}
    (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (b : EuclideanHalfSpace 1 × S.carrier → B.carrier) (i : A.carrier → X) (j : B.carrier → X)
    {s : ℝ} (hs : 0 < s) (p : S.carrier) :
    SigmaManifold.unionBicollar a b i j (s, p) = j (b (Manifold.halfLineMk s, p)) :=
  if_neg (not_le.2 hs)

/-! ### Empty `S`: closed manifolds -/

/-- A closed oriented manifold, charted over the half space, as a manifold bounded by the empty
manifold. -/
def ofClosedManifold (M : ClosedOrientedManifold (m + 1)) : SigmaManifold (empty m) :=
  have : T2Space (Manifold.OverHalfSpace (m + 1) M.carrier) := M.t2Space
  have : CompactSpace (Manifold.OverHalfSpace (m + 1) M.carrier) := M.compactSpace
  { carrier := Manifold.OverHalfSpace (m + 1) M.carrier
    orientation := Manifold.OverHalfSpace.orientation (m + 1) M.orientation
    boundaryMap := fun x => isEmptyElim x
    contMDiff_boundaryMap := fun x => isEmptyElim x
    isBoundary_boundaryMap :=
      ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
        by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, range_eq_empty],
        fun x => isEmptyElim x,
        by simp,
        fun x => isEmptyElim x⟩ }

/-- The identity map of a closed manifold onto its copy over the half space, a diffeomorphism. -/
def ofClosedDiffeomorph (M : ClosedOrientedManifold (m + 1)) :
    M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ (ofClosedManifold M).carrier :=
  Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞

/-- The identity map preserves the orientation. -/
theorem preserves_ofClosedDiffeomorph (M : ClosedOrientedManifold (m + 1)) :
    M.orientation.Preserves (ofClosedManifold M).orientation (ofClosedDiffeomorph M) :=
  Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_expChart (m + 1) 1)
    (Manifold.contMDiffOn_expChart_symm (m + 1) 1) M.orientation

/-- For empty `S` equivalence is orientation-preserving diffeomorphism of closed manifolds. -/
theorem class_ofClosed_eq_iff (M N : ClosedOrientedManifold (m + 1)) :
    SigmaManifold.Class.mk (ofClosedManifold M) = SigmaManifold.Class.mk (ofClosedManifold N) ↔
      M.orientation.Diffeomorphic N.orientation := by
  rw [SigmaManifold.Class.mk_eq_mk]
  constructor
  · rintro ⟨f, hf, -⟩
    exact ⟨((ofClosedDiffeomorph M).trans f).trans (ofClosedDiffeomorph N).symm,
      ((preserves_ofClosedDiffeomorph M).diffeomorph_trans hf).diffeomorph_trans
        (preserves_ofClosedDiffeomorph N).diffeomorph_symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨((ofClosedDiffeomorph M).symm.trans g).trans (ofClosedDiffeomorph N),
      ((preserves_ofClosedDiffeomorph M).diffeomorph_symm.diffeomorph_trans hg).diffeomorph_trans
        (preserves_ofClosedDiffeomorph N), fun p => isEmptyElim p⟩

/-- For empty `S` every class is that of a closed manifold. -/
theorem exists_class_ofClosed_eq (A : SigmaManifold (empty m)) :
    ∃ M, SigmaManifold.Class.mk (ofClosedManifold M) = SigmaManifold.Class.mk A := by
  have : BoundarylessManifold (𝓡∂ (m + 1)) A.carrier := ⟨fun x => by
    rcases (𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · obtain ⟨p, -⟩ := (range_boundaryMap A).symm.subset h
      exact isEmptyElim p⟩
  have : T2Space (Manifold.OverEuclidean (m + 1) A.carrier) := A.t2Space
  have : CompactSpace (Manifold.OverEuclidean (m + 1) A.carrier) := A.compactSpace
  let M : ClosedOrientedManifold (m + 1) :=
    { carrier := Manifold.OverEuclidean (m + 1) A.carrier
      orientation := Manifold.OverEuclidean.orientation (m + 1) A.orientation }
  let e : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡 (m + 1)⟯ M.carrier :=
    Manifold.OverEuclidean.diffeomorph (m + 1) A.carrier ∞
  have he : A.orientation.Preserves M.orientation e :=
    Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_halfSpaceInterior (m + 1) 1)
      (Manifold.contMDiffOn_halfSpaceInterior_symm (m + 1) 1) A.orientation
  exact ⟨M, SigmaManifold.Class.mk_eq_mk.2 ((SigmaManifold.equiv_equivalence _).symm
    ⟨e.trans (ofClosedDiffeomorph M), he.diffeomorph_trans (preserves_ofClosedDiffeomorph M),
      fun p => isEmptyElim p⟩)⟩

/-- The map from a manifold bounded by the empty manifold into a disjoint union, by a map of the
underlying closed manifold. -/
def fromClosed (M : ClosedOrientedManifold (m + 1)) {X : Type} (g : M.carrier → X) :
    (ofClosedManifold M).carrier → X :=
  g ∘ (ofClosedDiffeomorph M).symm

/-- For empty `S` every map is a collar: there is nothing to parametrise. -/
theorem isCollar_of_isEmpty (A : SigmaManifold (empty m))
    (a : EuclideanHalfSpace 1 × (empty m).carrier → A.carrier) : A.IsCollar a :=
  ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fun p => isEmptyElim p⟩

/-- For empty `S` the union of `M` and the reverse of `N` is their disjoint union, by the two
inclusions, with the orientation of `N` reversed. -/
theorem isUnionAlong_ofClosed (M N : ClosedOrientedManifold (m + 1))
    (a : EuclideanHalfSpace 1 × (empty m).carrier → (ofClosedManifold M).carrier)
    (b : EuclideanHalfSpace 1 × (empty m).carrier → (ofClosedManifold N).carrier) :
    (ofClosedManifold M).IsUnionAlong (ofClosedManifold N) a b (M.sum N.reverse)
      (fromClosed M Sum.inl) (fromClosed N Sum.inr) := by
  refine ⟨isCollar_of_isEmpty _ _, isCollar_of_isEmpty _ _,
    ContMDiff.inl.comp (ofClosedDiffeomorph M).symm.contMDiff,
    (ContMDiff.inr (M := M.carrier) (M' := N.reverse.carrier)).comp
      (ofClosedDiffeomorph N).symm.contMDiff,
    Sum.inl_injective.comp (ofClosedDiffeomorph M).symm.injective,
    Sum.inr_injective.comp (ofClosedDiffeomorph N).symm.injective, ?_, ?_, ?_, ?_,
    fun p => isEmptyElim p⟩
  · refine eq_univ_of_forall ?_
    rintro (x | x)
    · exact Or.inl ⟨ofClosedDiffeomorph M x,
        congrArg Sum.inl ((ofClosedDiffeomorph M).symm_apply_apply x)⟩
    · exact Or.inr ⟨ofClosedDiffeomorph N x,
        congrArg Sum.inr ((ofClosedDiffeomorph N).symm_apply_apply x)⟩
  · exact fun x y => ⟨fun h => absurd h Sum.inl_ne_inr, fun ⟨p, _⟩ => isEmptyElim p⟩
  · exact (Manifold.Orientation.preserves_inl_comp_iff M.orientation N.reverse.orientation
      (ofClosedManifold M).orientation (ofClosedDiffeomorph M).symm).2
      (preserves_ofClosedDiffeomorph M).diffeomorph_symm
  · have h : (ofClosedManifold N).orientation.Preserves N.orientation
        (ofClosedDiffeomorph N).symm :=
      (preserves_ofClosedDiffeomorph N).diffeomorph_symm
    change (ofClosedManifold N).orientation.Preserves (-(M.orientation.sum (-N.orientation))) _
    rw [Manifold.Orientation.neg_sum, Manifold.Orientation.neg_neg]
    exact (Manifold.Orientation.preserves_inr_comp_iff (-M.orientation) N.orientation
      (ofClosedManifold N).orientation (ofClosedDiffeomorph N).symm).2 h

/-- For empty `S` the disjoint union of `M` and the reverse of `N` is a union of the two. -/
theorem isUnion_ofClosed (M N : ClosedOrientedManifold (m + 1)) :
    (ofClosedManifold M).IsUnion (ofClosedManifold N) (M.sum N.reverse) :=
  ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, _, _, isUnionAlong_ofClosed M N _ _⟩

/-! ### Manifolds which are not unions -/

/-- The second manifold is reversed: by the two inclusions the disjoint union of `M` and `N` is
not a union of `M` and the reverse of `N`, for a nonempty `N`. -/
theorem not_isUnionAlong_sum (M N : ClosedOrientedManifold (m + 1)) [Nonempty N.carrier]
    (a : EuclideanHalfSpace 1 × (empty m).carrier → (ofClosedManifold M).carrier)
    (b : EuclideanHalfSpace 1 × (empty m).carrier → (ofClosedManifold N).carrier) :
    ¬ (ofClosedManifold M).IsUnionAlong (ofClosedManifold N) a b (M.sum N) (fromClosed M Sum.inl)
      (fromClosed N Sum.inr) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, hrev, -⟩
  obtain ⟨x⟩ := ‹Nonempty N.carrier›
  have h : (ofClosedManifold N).orientation.Preserves (M.orientation.sum N.orientation)
      (fromClosed N Sum.inr) :=
    (Manifold.Orientation.preserves_inr_comp_iff M.orientation N.orientation
      (ofClosedManifold N).orientation (ofClosedDiffeomorph N).symm).2
      (preserves_ofClosedDiffeomorph N).diffeomorph_symm
  exact (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h
    (ofClosedDiffeomorph N x)).not_neg
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hrev _)

/-- A union is covered by the two manifolds: two empty manifolds have no nonempty union. -/
theorem not_isUnion_ofClosed_empty (X : ClosedOrientedManifold (m + 1)) [Nonempty X.carrier] :
    ¬ (ofClosedManifold (empty (m + 1))).IsUnion (ofClosedManifold (empty (m + 1))) X := by
  rintro ⟨-, -, i, j, -, -, -, -, -, -, hcover, -⟩
  have : IsEmpty (ofClosedManifold (empty (m + 1))).carrier :=
    (ofClosedDiffeomorph (empty (m + 1))).symm.toEquiv.isEmpty
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  have hx : x ∈ range i ∪ range j := hcover.symm ▸ mem_univ x
  simp at hx

/-- The two manifolds meet along `S` alone: `D`, the sum of a nonempty `N` and its reverse, is not
a union of `D` and the reverse of `D` by the identity and the exchange of the two summands,
although each map is onto and the second reverses orientation (`reverses_swap`). -/
theorem not_isUnionAlong_overlapping (N : ClosedOrientedManifold (m + 1)) [Nonempty N.carrier]
    (a b : EuclideanHalfSpace 1 × (empty m).carrier →
      (ofClosedManifold (N.sum N.reverse)).carrier) :
    ¬ (ofClosedManifold (N.sum N.reverse)).IsUnionAlong (ofClosedManifold (N.sum N.reverse)) a b
      (N.sum N.reverse)
      (fromClosed (N.sum N.reverse) id) (fromClosed (N.sum N.reverse) Sum.swap) := by
  rintro ⟨-, -, -, -, -, -, -, hmeet, -⟩
  obtain ⟨x⟩ := ‹Nonempty N.carrier›
  obtain ⟨p, -⟩ := (hmeet (ofClosedDiffeomorph (N.sum N.reverse) (Sum.inl x))
    (ofClosedDiffeomorph (N.sum N.reverse) (Sum.inr x))).1 (by
      simp only [fromClosed, comp_apply, id_eq]
      rfl)
  exact isEmptyElim p

/-- The two maps are injective: by the folding `N ⊔ N → N` a nonempty `N` is not a union of two
copies of itself and the empty manifold. -/
theorem not_isUnionAlong_fold (N : ClosedOrientedManifold (m + 1)) [Nonempty N.carrier]
    (a : EuclideanHalfSpace 1 × (empty m).carrier → (ofClosedManifold (N.sum N)).carrier)
    (b : EuclideanHalfSpace 1 × (empty m).carrier → (ofClosedManifold (empty (m + 1))).carrier)
    (j : (ofClosedManifold (empty (m + 1))).carrier → N.carrier) :
    ¬ (ofClosedManifold (N.sum N)).IsUnionAlong (ofClosedManifold (empty (m + 1))) a b N
      (fromClosed (N.sum N) (Sum.elim id id)) j := by
  rintro ⟨-, -, -, -, hi, -⟩
  obtain ⟨x⟩ := ‹Nonempty N.carrier›
  let e := ofClosedDiffeomorph (N.sum N)
  refine Sum.inl_ne_inr (e.injective (hi (a₁ := e (Sum.inl x)) (a₂ := e (Sum.inr x)) ?_))
  exact (congrArg (Sum.elim id id) (e.symm_apply_apply (Sum.inl x))).trans
    (congrArg (Sum.elim id id) (e.symm_apply_apply (Sum.inr x))).symm

/-- The exchange of the summands in the previous example reverses orientation. -/
theorem reverses_swap (N : ClosedOrientedManifold (m + 1)) :
    (N.sum N.reverse).orientation.Reverses (N.sum N.reverse).orientation
      (Sum.swap : N.carrier ⊕ N.carrier → N.carrier ⊕ N.carrier) := by
  change (N.orientation.sum (-N.orientation)).Preserves
    (-(N.orientation.sum (-N.orientation))) Sum.swap
  rw [Manifold.Orientation.neg_sum, Manifold.Orientation.neg_neg]
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨Manifold.Orientation.preserves_inr _ _, Manifold.Orientation.preserves_inl _ _⟩

/-! ### The interval, and two intervals straight and crossed -/

/-- The two end points of the interval: the negative point and the positive point. -/
abbrev endPoints : ClosedOrientedManifold 0 := negPoint.sum point

/-- The interval `[0, 1]` with its standard orientation, bounded by a negative point at `0` and a
positive point at `1`. -/
def interval : SigmaManifold endPoints :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1))
  { carrier := Icc (0 : ℝ) 1
    orientation := Manifold.Orientation.icc 0 1
    boundaryMap := Sum.elim (fun _ => (0 : Icc (0 : ℝ) 1)) (fun _ => (1 : Icc (0 : ℝ) 1))
    contMDiff_boundaryMap := ContMDiff.sumElim contMDiff_const contMDiff_const
    isBoundary_boundaryMap := Manifold.Orientation.isBoundary_endpoints_icc 0 1 rfl rfl }

/-- Two negative and two positive points, the ends of two intervals. -/
abbrev fourPoints : ClosedOrientedManifold 0 := endPoints.sum endPoints

/-- Two intervals, the `i`-th joining the `i`-th negative to the `i`-th positive point. -/
def straight : SigmaManifold fourPoints where
  carrier := interval.carrier ⊕ interval.carrier
  orientation := interval.orientation.sum interval.orientation
  boundaryMap := Sum.map interval.boundaryMap interval.boundaryMap
  contMDiff_boundaryMap := ContMDiff.sumMap interval.contMDiff_boundaryMap
    interval.contMDiff_boundaryMap
  isBoundary_boundaryMap := interval.isBoundary_boundaryMap.sumMap interval.isBoundary_boundaryMap

/-- The exchange of the two positive points among the four. -/
def crossing : fourPoints.carrier ≃ₜ fourPoints.carrier where
  toFun := Sum.elim (Sum.elim (fun u => Sum.inl (Sum.inl u)) (fun u => Sum.inr (Sum.inr u)))
    (Sum.elim (fun u => Sum.inr (Sum.inl u)) (fun u => Sum.inl (Sum.inr u)))
  invFun := Sum.elim (Sum.elim (fun u => Sum.inl (Sum.inl u)) (fun u => Sum.inr (Sum.inr u)))
    (Sum.elim (fun u => Sum.inr (Sum.inl u)) (fun u => Sum.inl (Sum.inr u)))
  left_inv := by rintro ((u | u) | (u | u)) <;> rfl
  right_inv := by rintro ((u | u) | (u | u)) <;> rfl
  continuous_toFun :=
    ((continuous_inl.comp continuous_inl).sumElim (continuous_inr.comp continuous_inr)).sumElim
      ((continuous_inr.comp continuous_inl).sumElim (continuous_inl.comp continuous_inr))
  continuous_invFun :=
    ((continuous_inl.comp continuous_inl).sumElim (continuous_inr.comp continuous_inr)).sumElim
      ((continuous_inr.comp continuous_inl).sumElim (continuous_inl.comp continuous_inr))

/-- The same two intervals, each joining the `i`-th negative point to the other positive one. -/
def crossed : SigmaManifold fourPoints where
  carrier := straight.carrier
  orientation := straight.orientation
  boundaryMap := straight.boundaryMap ∘ crossing
  contMDiff_boundaryMap := straight.contMDiff_boundaryMap.comp
    (Manifold.Orientation.contMDiff_of_finrank_eq_zero finrank_euclideanSpace_fin
      crossing.continuous)
  isBoundary_boundaryMap :=
    straight.isBoundary_boundaryMap.comp_homeomorph_of_finrank_eq_zero finrank_euclideanSpace_fin
      crossing (by rintro ((u | u) | (u | u)) <;> rfl)

/-- Two collars of the end points of the interval which overlap: the one of `0` is stretched, by
the inverse squeeze, over the middle of the interval. -/
def overlappingCollar (q : EuclideanHalfSpace 1 × endPoints.carrier) : interval.carrier :=
  Sum.elim (fun u => intervalSqueeze.symm (intervalInCollar (q.1, u)))
    (fun u => intervalOutCollar (q.1, u)) q.2

/-- A collar is injective: collars of the two end points which meet are no collar. -/
theorem not_isCollar_overlapping : ¬ interval.IsCollar overlappingCollar := by
  intro h
  let z : Icc (0 : ℝ) 1 := ⟨3 / 5, by norm_num, by norm_num⟩
  obtain ⟨⟨t, u⟩, hu⟩ : z ∈ range intervalOutCollar := by
    rw [range_intervalOutCollar]; norm_num [z]
  obtain ⟨⟨t', u'⟩, hu'⟩ : intervalSqueeze z ∈ range intervalInCollar := by
    rw [range_intervalInCollar, mem_ofPred_eq,
      coe_intervalSqueeze_of_ge (z := z) (by norm_num [z])]
    norm_num [z]
  have he : overlappingCollar (t', Sum.inl u') = overlappingCollar (t, Sum.inr u) :=
    ((congrArg intervalSqueeze.symm hu').trans (intervalSqueeze.symm_apply_apply z)).trans hu.symm
  exact Sum.inl_ne_inr (congrArg Prod.snd (h.2.1 he))

/-- In the two-sided collar of two intervals the times before `0` belong to the first and the
times after `0` to the second. -/
theorem unionBicollar_interval (a b : EuclideanHalfSpace 1 × endPoints.carrier → interval.carrier)
    (p : endPoints.carrier) :
    SigmaManifold.unionBicollar (A := interval) (B := interval) a b (fun _ => true) (fun _ => false)
        ((-1 : ℝ), p) = true ∧
      SigmaManifold.unionBicollar (A := interval) (B := interval) a b (fun _ => true)
        (fun _ => false) ((1 : ℝ), p) = false := by
  simp [SigmaManifold.unionBicollar]

/-- The straight and the crossed pair of intervals are different classes, although the manifolds
are the same: the identification of the boundary is part of the data. -/
theorem class_straight_ne_class_crossed :
    SigmaManifold.Class.mk straight ≠ SigmaManifold.Class.mk crossed := by
  intro h
  obtain ⟨f, -, hf⟩ := SigmaManifold.Class.mk_eq_mk.1 h
  let u : negPoint.carrier := (0 : EuclideanSpace ℝ (Fin 0))
  let v : point.carrier := (0 : EuclideanSpace ℝ (Fin 0))
  have h0 : f (Sum.inl (0 : Icc (0 : ℝ) 1)) = Sum.inl (0 : Icc (0 : ℝ) 1) :=
    hf (Sum.inl (Sum.inl u))
  have h1 : f (Sum.inl (1 : Icc (0 : ℝ) 1)) = Sum.inr (1 : Icc (0 : ℝ) 1) :=
    hf (Sum.inl (Sum.inr v))
  have : PreconnectedSpace interval.carrier :=
    inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1))
  have h2 := isLeft_eq_of_continuous (f.continuous.comp continuous_inl)
    (0 : Icc (0 : ℝ) 1) (1 : Icc (0 : ℝ) 1)
  change (f (Sum.inl (0 : Icc (0 : ℝ) 1))).isLeft = (f (Sum.inl (1 : Icc (0 : ℝ) 1))).isLeft at h2
  erw [h0, h1] at h2
  exact Bool.noConfusion h2

/-- The straight and the crossed pair of intervals are not equivalent. -/
theorem not_equiv_straight_crossed : ¬ straight.Equiv crossed := fun h =>
  class_straight_ne_class_crossed (SigmaManifold.Class.mk_eq_mk.2 h)

/-- Equivalence is reflexive, symmetric and transitive. -/
theorem equiv_isEquivalence : Equivalence (SigmaManifold.Equiv (S := S)) :=
  SigmaManifold.equiv_equivalence S

/-- The orientation convention: with the interval oriented from `0` to `1`, the point `0` is
negative, so the interval is not bounded by two positive points. -/
theorem not_isBoundary_interval_point_point :
    ¬ (point.sum point).orientation.IsBoundary interval.boundaryMap interval.orientation := by
  intro h
  have h1 := h.toFun_eq interval.isBoundary_boundaryMap (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)))
  exact Module.Ray.ne_neg_self _ h1

/-! ### Collared bordisms from the empty manifold -/

/-- The boundary of a bordism from the empty manifold is the image of its outgoing end. -/
theorem range_outEnd (W : BordismB (empty m) S) :
    range W.outEnd = (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
  · rintro (⟨p, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
    · exact isEmptyElim p.2
    · exact ⟨y, congrArg W.outCollar (Manifold.eq_halfLineMk_zero_prod ht).symm⟩

/-- The outgoing end of a bordism from the empty manifold is its oriented boundary, outward
normal first. -/
theorem isBoundary_outEnd (W : BordismB (empty m) S) :
    S.orientation.IsBoundary W.outEnd W.orientation := by
  have hout : ∀ {T : ClosedOrientedManifold m} (V : BordismB (empty m) T) (y : T.carrier),
      (V.outCollarDeriv y (-(EuclideanSpace.single 0 1), 0)) 0 < 0 := fun V y => by
    rw [show ((-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), (0 : EuclideanSpace ℝ (Fin m))) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
          -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) by
        rw [Prod.neg_mk, neg_zero], map_neg, PiLp.neg_apply, neg_neg_iff_pos]
    exact V.outCollarDeriv_apply_zero_pos y
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  refine Manifold.Orientation.IsBoundary.of_forall_exists_basis (W.contMDiff_outEnd.of_le (by simp))
    W.isClosedEmbedding_outCollar_zero.isEmbedding (range_outEnd W) h (fun y b hb => ?_)
    (fun h0 y c hc hc0 => ?_)
  · obtain ⟨C, hC, hC0, hCi⟩ := W.exists_basis_outCollarDeriv y h b hb
    refine ⟨C, hC, (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨W.isBoundaryPoint_outEnd y, ?_⟩, fun i =>
        (hCi i).trans (W.mfderiv_outEnd_apply y (b i)).symm⟩
    exact hC0 ▸ hout W y
  · -- in dimension zero: if the point is negative, the opposite bordism gives a contradiction
    let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ
        (TangentSpace (𝓡 m) y) := Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))
    refine ⟨b,
      ((b.orientation_eq_or_eq_neg (S.orientation.toFun y)).resolve_right fun hb => ?_).symm⟩
    have hb' : b.orientation = (-S.orientation).toFun y := by
      change b.orientation = -(S.orientation.toFun y)
      rw [hb]
      exact (neg_neg b.orientation).symm
    obtain ⟨C, hC, hC0, -⟩ := W.opposite.exists_basis_outCollarDeriv y h b hb'
    have : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := by
      rw [h0]; exact Fin.isEmpty
    have hcC : c.orientation = C.orientation := by
      refine Module.Basis.orientation_eq_of_forall_ne c C (Fin.cast h 0) (fun i hi => ?_)
        (EuclideanSpace.proj (0 : Fin (m + 1))).toLinearMap (fun i hi => ?_)
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2 ?_
      · exact absurd (Fin.ext (by omega)) hi
      · exact absurd (Fin.ext (by omega)) hi
      · change (@id (EuclideanSpace ℝ (Fin (m + 1))) (C (Fin.cast h 0))) 0 < 0
        exact hC0 ▸ hout W.opposite y
    have hC' : C.orientation = -(W.orientation.toFun (W.outEnd y)) := hC
    exact Module.Ray.ne_neg_self _ (hc.symm.trans (hcC.trans hC'))

/-- A collared bordism from the empty manifold to `S`, with its collar forgotten. -/
def ofBordism (W : BordismB (empty m) S) : SigmaManifold S where
  carrier := W.carrier
  orientation := W.orientation
  boundaryMap := W.outEnd
  contMDiff_boundaryMap := W.contMDiff_outEnd
  isBoundary_boundaryMap := isBoundary_outEnd W

/-- The collar of a bordism is a collar of the manifold which it gives. -/
theorem isCollar_outCollar (W : BordismB (empty m) S) : (ofBordism W).IsCollar W.outCollar :=
  ⟨W.isLocalDiffeomorph_outCollar, W.injective_outCollar, fun _ => rfl⟩

/-! ### Unions along a nonempty `S` -/

/-- An immersion of a manifold with boundary into one of the same dimension which preserves
orientation at interior points preserves it everywhere: the interior is dense. -/
theorem preserves_of_interior {A X : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) A] [IsManifold (𝓡∂ (m + 1)) ∞ A]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [IsManifold (𝓡 (m + 1)) ∞ X] (o : Manifold.Orientation (𝓡∂ (m + 1)) A)
    (o' : Manifold.Orientation (𝓡 (m + 1)) X) {f : A → X}
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x))
    (h : ∀ x ∈ (𝓡∂ (m + 1)).interior A, o.PreservesAt o' f x) : o.Preserves o' f := by
  intro x
  refine Manifold.Orientation.preservesAt_of_mem_closure (hf.contMDiffAt.of_le (by simp))
    ⟨hinj x, ?_⟩ (closure_mono h ((𝓡∂ (m + 1)).dense_interior x))
  let L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x).toLinearMap
  exact LinearMap.surjective_of_injective (f := L) (hinj x)

/-- The gluing of a bordism from the empty manifold to `S` and the reverse of a second one has no
boundary. -/
theorem boundary_glue_reverse (W W' : BordismB (empty m) S) :
    (𝓡∂ (m + 1)).boundary (glue W W'.reverse).carrier = ∅ := by
  rw [(glue W W'.reverse).boundary_eq]
  refine eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

instance boundaryless_glue_reverse (W W' : BordismB (empty m) S) :
    BoundarylessManifold (𝓡∂ (m + 1)) (glue W W'.reverse).carrier := by
  refine ⟨fun x => ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => ?_⟩
  exact (boundary_glue_reverse W W').subset h

/-- The gluing of `W` and the reverse of `W'`, charted over `ℝ^(m + 1)`. -/
def closedGlue (W W' : BordismB (empty m) S) : ClosedOrientedManifold (m + 1) :=
  have : T2Space (Manifold.OverEuclidean (m + 1) (glue W W'.reverse).carrier) :=
    (glue W W'.reverse).t2Space
  have : CompactSpace (Manifold.OverEuclidean (m + 1) (glue W W'.reverse).carrier) :=
    (glue W W'.reverse).compactSpace
  { carrier := Manifold.OverEuclidean (m + 1) (glue W W'.reverse).carrier
    orientation := Manifold.OverEuclidean.orientation (m + 1) (glue W W'.reverse).orientation }

/-- The identity of the gluing, onto the closed manifold. -/
def closedGlueDiffeomorph (W W' : BordismB (empty m) S) :
    (glue W W'.reverse).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡 (m + 1)⟯ (closedGlue W W').carrier :=
  Manifold.OverEuclidean.diffeomorph (m + 1) (glue W W'.reverse).carrier ∞

/-- The identity of the gluing preserves orientation. -/
theorem preserves_closedGlueDiffeomorph (W W' : BordismB (empty m) S) :
    (glue W W'.reverse).orientation.Preserves (closedGlue W W').orientation
      (closedGlueDiffeomorph W W') :=
  Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_halfSpaceInterior (m + 1) 1)
    (Manifold.contMDiffOn_halfSpaceInterior_symm (m + 1) 1) (glue W W'.reverse).orientation

/-- A union along a nonempty `S` too: the gluing of `W` with the reverse of `W'`, smoothed by
their collars, is the union of the manifolds which they give. -/
theorem isUnionAlong_closedGlue (W W' : BordismB (empty m) S) :
    (ofBordism W).IsUnionAlong (ofBordism W') W.outCollar W'.outCollar (closedGlue W W')
      (closedGlueDiffeomorph W W' ∘ glueInl W W'.reverse)
      (closedGlueDiffeomorph W W' ∘ glueInr W W'.reverse) := by
  set e := closedGlueDiffeomorph W W'
  have he := Manifold.Orientation.preserves_iff_forall_preservesAt.1
    (preserves_closedGlueDiffeomorph W W')
  have hG := isGluing_glue W W'.reverse
  have hed : ∀ z, MDifferentiableAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) e z := fun z =>
    e.contMDiff.mdifferentiableAt (by simp)
  refine ⟨isCollar_outCollar W, isCollar_outCollar W', e.contMDiff.comp hG.contMDiff_left,
    e.contMDiff.comp hG.contMDiff_right, e.injective.comp hG.injective_left,
    e.injective.comp hG.injective_right, ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun p => ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    have hz : e.symm z ∈ range (glueInl W W'.reverse) ∪ range (glueInr W W'.reverse) :=
      hG.range_union.symm ▸ mem_univ _
    rcases hz with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨x, (congrArg e hx).trans (e.apply_symm_apply z)⟩
    · exact Or.inr ⟨x, (congrArg e hx).trans (e.apply_symm_apply z)⟩
  · exact (e.injective.eq_iff).trans (hG.eq_iff x y)
  · suffices h : W.orientation.Preserves (closedGlue W W').orientation
        (e ∘ glueInl W W'.reverse) from h x
    refine preserves_of_interior W.orientation (closedGlue W W').orientation
      (e.contMDiff.comp hG.contMDiff_left) (fun x => ?_) (fun w hw => ?_)
    · rw [mfderiv_comp x (hed _) (hG.contMDiff_left.mdifferentiableAt (by simp))]
      exact ((e.mfderivToContinuousLinearEquiv (by simp) _).injective).comp
        (hG.injective_mfderiv_left x)
    · have hw' : w ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun h =>
        (𝓡∂ (m + 1)).disjoint_interior_boundary.notMem_of_mem_left hw
          (W.boundary_eq.symm.subset (Or.inr h))
      exact (he _).comp (hG.preservesAt_left w hw') (hed _)
        (hG.contMDiff_left.mdifferentiableAt (by simp))
  · suffices h : W'.orientation.Preserves (-(closedGlue W W').orientation)
        (e ∘ glueInr W W'.reverse) from h x
    have hinj : ∀ z : W'.reverse.carrier,
        Injective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) (e ∘ glueInr W W'.reverse) z) := fun z => by
      rw [mfderiv_comp z (hed _) (hG.contMDiff_right.mdifferentiableAt (by simp))]
      exact ((e.mfderivToContinuousLinearEquiv (by simp) _).injective).comp
        (hG.injective_mfderiv_right z)
    refine preserves_of_interior W'.orientation (-(closedGlue W W').orientation)
      (e.contMDiff.comp hG.contMDiff_right) (fun x => ?_) (fun w hw => ?_)
    · exact hinj x
    · have hw' : w ∉ W'.reverse.inCollar '' {p | p.1.1 0 = 0} := fun h =>
        (𝓡∂ (m + 1)).disjoint_interior_boundary.notMem_of_mem_left hw
          (W'.boundary_eq.symm.subset (Or.inr h))
      have h1 : (-W'.orientation).PreservesAt (closedGlue W W').orientation
          (e ∘ glueInr W W'.reverse) w :=
        (he _).comp (hG.preservesAt_right w hw') (hed _)
          (hG.contMDiff_right.mdifferentiableAt (by simp))
      rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg]
      exact h1
  · obtain ⟨Φ, hΦ, hEq⟩ := hG.isLocalDiffeomorphAt_bicollar p
    refine ⟨Φ.trans e.toPartialDiffeomorph, ⟨hΦ, mem_univ _⟩, fun q hq => ?_⟩
    refine Eq.trans ?_ (congrArg e (hEq hq.1))
    exact (apply_ite e _ _ _).symm

/-- Some `S`-manifolds with nonempty `S` have a union: two intervals, from the cylinder over a
point with both ends outgoing, make up a closed one-manifold with points. -/
theorem exists_isUnion_nonempty : ∃ (T : ClosedOrientedManifold 0) (A B : SigmaManifold T)
    (X : ClosedOrientedManifold 1), Nonempty T.carrier ∧ A.IsUnion B X :=
  ⟨_, ofBordism (cylinder point).bendIn, ofBordism (cylinder point).bendIn,
    closedGlue (cylinder point).bendIn (cylinder point).bendIn,
    ⟨Sum.inl (0 : EuclideanSpace ℝ (Fin 0))⟩, _, _, _, _, isUnionAlong_closedGlue _ _⟩

/-- The source's kind: the closed unit ball of `ℝ³` is a manifold bounded by the sphere `S²`, the
identification being the inclusion of the sphere, and two balls have a union along it. -/
theorem exists_ball_isUnion :
    ∃ (A : SigmaManifold (ClosedOrientedManifold.sphere 2))
      (ι : A.carrier → EuclideanSpace ℝ (Fin (2 + 1))) (X : ClosedOrientedManifold 3),
      range ι = Metric.closedBall 0 1 ∧
        A.orientation.Preserves (Manifold.Orientation.euclidean (2 + 1)) ι ∧
        (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1, ι (A.boundaryMap z) = z) ∧
        A.IsUnion A X := by
  obtain ⟨W, ι, -, hor, hrange, hι⟩ := exists_spaceBall
  exact ⟨ofBordism W, ι, closedGlue W W, hrange, hor, hι, _, _, _, _, isUnionAlong_closedGlue W W⟩

/-- Stretched by the factor `2` along its collar, by a diffeomorphism of `B` which fixes `S`, the
second map makes a two-sided collar which is bent at every point of `S`. -/
theorem exists_stretched_bend {A B : SigmaManifold S}
    {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}
    (h : A.IsUnionAlong B a b X i j) :
    ∃ T : B.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
      (∀ p, T (B.boundaryMap p) = B.boundaryMap p) ∧
        ∀ p, ¬ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞
          (SigmaManifold.unionBicollar a b i (j ∘ T)) (0, p) := by
  obtain ⟨Φ, hmono, -, hlow, hhigh, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 3) (α₀ := 2) (β₀ := 0) (α₁ := 1) (β₁ := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h0 : Φ 0 = 0 := by simp [hlow 0 zero_le_one]
  have hR : ∀ t, (3 : ℝ) ≤ t → Φ t = t := fun t ht => by simp [hhigh t ht]
  refine ⟨Manifold.collarTwistOfDiffeomorph h.2.1.1 h.2.1.2.1 Φ hmono h0 hR, fun p => ?_,
    fun p h' => ?_⟩
  · rw [← h.2.1.2.2 p, Manifold.collarTwistOfDiffeomorph_apply,
      Manifold.collarTwist_apply h.2.1.2.1, Manifold.halfLineMap_mk _ le_rfl, h0]
  -- the new two-sided collar is the old one after a change of time with two slopes at `0`
  let κ : ℝ → ℝ := fun t => if t ≤ 0 then t else Φ t
  let β := SigmaManifold.unionBicollar a b i j
  let β' := SigmaManifold.unionBicollar a b i
    (j ∘ Manifold.collarTwistOfDiffeomorph h.2.1.1 h.2.1.2.1 Φ hmono h0 hR)
  have hββ : ∀ t, β' (t, p) = β (κ t, p) := fun t => by
    rcases le_or_gt t 0 with ht | ht
    · simp only [β, β', κ, if_pos ht, unionBicollar_of_nonpos (A := A) (B := B) _ _ _ _ ht]
    · have hΦ : 0 < Φ t := h0 ▸ hmono ht
      simp only [β, β', κ, if_neg (not_le.2 ht)]
      rw [unionBicollar_of_pos (A := A) (B := B) _ _ _ _ ht,
        unionBicollar_of_pos (A := A) (B := B) _ _ _ _ hΦ, comp_apply,
        Manifold.collarTwistOfDiffeomorph_apply, Manifold.collarTwist_apply h.2.1.2.1,
        Manifold.halfLineMap_mk _ ht.le]
  have hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β (0, p) :=
    h.2.2.2.2.2.2.2.2.2.2 p
  have hβ' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β' (0, p) :=
    h'
  have hκ0 : κ 0 = 0 := if_pos le_rfl
  have heq : β' (0, p) = β (0, p) := by rw [hββ, hκ0]
  have hκc : ContinuousAt κ 0 :=
    (Continuous.if_le continuous_id Φ.continuous continuous_id continuous_const
      (fun t ht => (by rw [show t = 0 from ht, h0] : t = Φ t))).continuousAt
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (hβ.localInverse (β' (t, p))).1) 0 :=
    ContMDiffAt.comp (0 : ℝ) (contMDiff_fst.contMDiffAt)
      (ContMDiffAt.comp (0 : ℝ) (heq ▸ hβ.localInverse_contMDiffAt)
        (ContMDiffAt.comp (0 : ℝ) hβ'.contMDiffAt
          (contMDiffAt_id.prodMk contMDiffAt_const)))
  have hκd : DifferentiableAt ℝ κ 0 := by
    refine ((contMDiffAt_iff_contDiffAt.1 hsm).differentiableAt (by simp)).congr_of_eventuallyEq ?_
    have htend : Filter.Tendsto (fun t => (κ t, p)) (nhds 0) (nhds ((0 : ℝ), p)) := by
      have h1 : Filter.Tendsto (fun t => (κ t, p)) (nhds 0) (nhds (κ 0, p)) :=
        hκc.prodMk (continuousAt_const (y := p))
      rwa [hκ0] at h1
    filter_upwards [htend.eventually hβ.localInverse_eventuallyEq_left] with t ht
    rw [hββ]
    exact (congrArg Prod.fst ht).symm
  have hd1 : deriv κ 0 = 1 := by
    refine (uniqueDiffOn_Iic 0 0 (mem_Iic.2 le_rfl)).eq_deriv _ hκd.hasDerivAt.hasDerivWithinAt ?_
    exact ((hasDerivAt_id 0).hasDerivWithinAt).congr (fun t ht => if_pos ht) (if_pos le_rfl)
  have hd2 : deriv κ 0 = 2 := by
    refine (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
      hκd.hasDerivAt.hasDerivWithinAt ?_
    have h2 : HasDerivWithinAt (fun t : ℝ => 2 * t) 2 (Icc 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt
    refine h2.congr (fun t ht => ?_) (by simp [hκ0])
    rcases ht.1.eq_or_lt with rfl | ht'
    · simp [hκ0]
    · simp [κ, not_le.2 ht', hlow t ht.2]
  norm_num [hd1] at hd2

/-- The smooth structure along the seam is part of a union: stretched by the factor `2` along its
collar, by a diffeomorphism of `B` which fixes `S`, the second map no longer gives a union
smoothed by the same collars. -/
theorem exists_not_isUnionAlong_stretched [Nonempty S.carrier] {A B : SigmaManifold S}
    {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}
    (h : A.IsUnionAlong B a b X i j) :
    ∃ T : B.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
      (∀ p, T (B.boundaryMap p) = B.boundaryMap p) ∧ ¬ A.IsUnionAlong B a b X i (j ∘ T) := by
  obtain ⟨T, hT, hbend⟩ := exists_stretched_bend h
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  exact ⟨T, hT, fun h' => hbend p (h'.2.2.2.2.2.2.2.2.2.2 p)⟩

/-- A union is smoothed by its own collars: some second collar of `B` does not fit the same two
maps. -/
theorem exists_isCollar_not_isUnionAlong :
    ∃ (T : ClosedOrientedManifold 0) (A B : SigmaManifold T)
      (a : EuclideanHalfSpace 1 × T.carrier → A.carrier)
      (b b' : EuclideanHalfSpace 1 × T.carrier → B.carrier) (X : ClosedOrientedManifold 1)
      (i : A.carrier → X.carrier) (j : B.carrier → X.carrier),
      A.IsUnionAlong B a b X i j ∧ B.IsCollar b' ∧ ¬ A.IsUnionAlong B a b' X i j := by
  obtain ⟨T, A, B, X, ⟨p⟩, a, b, i, j, h⟩ := exists_isUnion_nonempty
  obtain ⟨D, hD, hbend⟩ := exists_stretched_bend h
  refine ⟨T, A, B, a, b, D ∘ b, X, i, j, h,
    ⟨fun q => IsLocalDiffeomorphAt.comp (hf := h.2.1.1 q) (hg := D.isLocalDiffeomorph (b q)),
      D.injective.comp h.2.1.2.1, fun q => ?_⟩,
    fun h' => hbend p (h'.2.2.2.2.2.2.2.2.2.2 p)⟩
  rw [comp_apply, h.2.1.2.2 q, hD q]

/-! ### Unions exist and are unique -/

/-- Along every `S`, also of finitely many signed points, every two `S`-manifolds have a union, by
every pair of collars. -/
theorem exists_isUnion_of_pair (A B : SigmaManifold S) :
    ∃ X : ClosedOrientedManifold (m + 1), A.IsUnion B X := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨b, hb⟩ := B.exists_isCollar
  obtain ⟨X, i, j, h⟩ := SigmaManifold.exists_isUnionAlong ha hb
  exact ⟨X, a, b, i, j, h⟩

/-- The collars are no choice that matters: two unions of the same pair, and of equivalent pairs,
are diffeomorphic by a diffeomorphism which preserves orientation. -/
theorem isUnion_diffeomorphic {A A' B B' : SigmaManifold S}
    {X X' : ClosedOrientedManifold (m + 1)} (hA : A.Equiv A') (hB : B.Equiv B')
    (h : A.IsUnion B X) (h' : A'.IsUnion B' X') :
    X.orientation.Diffeomorphic X'.orientation :=
  h.diffeomorphic_of_equiv hA hB h'

/-- The two manifolds do not overlap in a union: a connected `N` is no union of itself and its
reverse, although both cover it and the orientations fit. -/
theorem not_isUnion_overlapping (N : ClosedOrientedManifold (m + 1)) [ConnectedSpace N.carrier] :
    ¬ (ofClosedManifold N).IsUnion (ofClosedManifold N.reverse) N := by
  rintro ⟨-, -, i, j, -, -, hi, hj, -, -, hcover, hmeet, -⟩
  obtain ⟨x⟩ : Nonempty N.carrier := inferInstance
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ (isCompact_range hi.continuous).isClosed
    (isCompact_range hj.continuous).isClosed (fun y _ => hcover.symm ▸ mem_univ y)
    ⟨_, mem_univ _, ofClosedDiffeomorph N x, rfl⟩
    ⟨_, mem_univ _, ofClosedDiffeomorph N.reverse x, rfl⟩
  obtain ⟨⟨u, hu⟩, v, hv⟩ := hz
  obtain ⟨p, -⟩ := (hmeet u v).1 (hu.trans hv.symm)
  exact isEmptyElim p

/-- The maps of a union are injective: a connected `N` is no union of two copies of itself and of
the empty manifold. -/
theorem not_isUnion_fold (N : ClosedOrientedManifold (m + 1)) [ConnectedSpace N.carrier] :
    ¬ (ofClosedManifold (N.sum N)).IsUnion (ofClosedManifold (empty (m + 1))) N := by
  rintro ⟨-, -, i, j, -, -, hi, -, hinj, -, hcover, -⟩
  have : IsEmpty (ofClosedManifold (empty (m + 1))).carrier :=
    (ofClosedDiffeomorph (empty (m + 1))).symm.toEquiv.isEmpty
  let e := ofClosedDiffeomorph (N.sum N)
  let f : N.carrier → N.carrier := fun x => i (e (Sum.inl x))
  let g : N.carrier → N.carrier := fun x => i (e (Sum.inr x))
  have hf : Continuous f := hi.continuous.comp (e.continuous.comp continuous_inl)
  have hg : Continuous g := hi.continuous.comp (e.continuous.comp continuous_inr)
  obtain ⟨x⟩ : Nonempty N.carrier := inferInstance
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
    (isCompact_range hf).isClosed (isCompact_range hg).isClosed (fun y _ => by
      have hy : y ∈ range i ∪ range j := hcover.symm ▸ mem_univ y
      rcases hy with ⟨w, rfl⟩ | ⟨w, -⟩
      · obtain ⟨q, rfl⟩ : ∃ q, e q = w := ⟨e.symm w, e.apply_symm_apply w⟩
        rcases q with q | q
        · exact Or.inl ⟨q, rfl⟩
        · exact Or.inr ⟨q, rfl⟩
      · exact isEmptyElim w)
    ⟨_, mem_univ _, x, rfl⟩ ⟨_, mem_univ _, x, rfl⟩
  obtain ⟨⟨u, hu⟩, v, hv⟩ := hz
  exact Sum.inl_ne_inr (e.injective (hinj (hu.trans hv.symm)))

/-- Two discs along their common boundary circle make up the round sphere, with its orientation,
whatever collars are taken. -/
theorem isUnion_disc_disc {X : ClosedOrientedManifold 2}
    (h : (ofBordism disc).IsUnion (ofBordism disc) X) :
    X.orientation.Diffeomorphic (ClosedOrientedManifold.sphere 2).orientation := by
  obtain ⟨j₁, j₂, hS⟩ := BordismB.exists_isGluing_sphere (BordismB.Equiv.refl disc)
    (BordismB.Equiv.refl disc)
  obtain ⟨ψ, hψ, -, -⟩ := (BordismB.isGluing_glue disc disc.reverse).equiv_of_equiv hS
    (BordismB.Equiv.refl disc) (BordismB.Equiv.refl disc.reverse)
  obtain ⟨φ, hφ⟩ := isUnion_diffeomorphic (SigmaManifold.equiv_equivalence circle |>.refl _)
    (SigmaManifold.equiv_equivalence circle |>.refl _) h
    ⟨_, _, _, _, isUnionAlong_closedGlue disc disc⟩
  let u := Manifold.OverHalfSpace.diffeomorph 2
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) (∞ : WithTop ℕ∞)
  have hu : (Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2)).Preserves
      (ClosedOrientedManifold.sphere 2).orientation u.symm :=
    (Manifold.ModelChange.preserves_equiv _ _ _).diffeomorph_symm
  refine ⟨φ.trans ((closedGlueDiffeomorph disc disc).symm.trans (ψ.trans u.symm)), ?_⟩
  exact hφ.diffeomorph_trans ((preserves_closedGlueDiffeomorph disc disc).diffeomorph_symm
    |>.diffeomorph_trans (hψ.diffeomorph_trans hu))

/-! ### The orientation of a union -/

/-- Over empty `S` the union of `M` and the empty manifold is `M` itself. -/
theorem isUnion_ofClosed_empty_right (M : ClosedOrientedManifold (m + 1)) :
    (ofClosedManifold M).IsUnion (ofClosedManifold (empty (m + 1))) M := by
  have : IsEmpty (ofClosedManifold (empty (m + 1))).carrier :=
    (ofClosedDiffeomorph (empty (m + 1))).symm.toEquiv.isEmpty
  refine ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fromClosed M id,
    fun y => isEmptyElim y, isCollar_of_isEmpty _ _, isCollar_of_isEmpty _ _,
    (ofClosedDiffeomorph M).symm.contMDiff, fun y => isEmptyElim y,
    (ofClosedDiffeomorph M).symm.injective, fun y => isEmptyElim y, ?_,
    fun _ y => isEmptyElim y, (preserves_ofClosedDiffeomorph M).diffeomorph_symm,
    fun y => isEmptyElim y, fun p => isEmptyElim p⟩
  exact eq_univ_of_forall fun x =>
    Or.inl ⟨ofClosedDiffeomorph M x, (ofClosedDiffeomorph M).symm_apply_apply x⟩

/-- The complex projective plane with its complex orientation, a closed oriented four-manifold. -/
def projectivePlane : ClosedOrientedManifold 4 :=
  ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩

/-- The projective plane is not diffeomorphic to its reverse: the signatures are `1` and `-1`. -/
theorem not_diffeomorphic_projectivePlane_reverse :
    ¬ projectivePlane.orientation.Diffeomorphic projectivePlane.reverse.orientation := by
  rintro ⟨ψ, hψ⟩
  have h := Manifold.ClosedSignatureTest.signature_eq_of_isSignature
    (Kirby.ProjectivePlane.isSignature_orientation.map_diffeomorph
      (o' := -Kirby.ProjectivePlane.orientation) ψ hψ rfl)
  rw [Manifold.ClosedSignatureTest.signature_projectivePlane_reverse] at h
  norm_num at h

/-- The plane and the empty manifold do not make up the plane with the opposite orientation. -/
theorem not_isUnion_projectivePlane_reverse :
    ¬ (ofClosedManifold (m := 3) projectivePlane).IsUnion (ofClosedManifold (empty (3 + 1)))
      projectivePlane.reverse := fun h =>
  not_diffeomorphic_projectivePlane_reverse
    ((isUnion_ofClosed_empty_right projectivePlane).diffeomorphic_of_equiv
      ((SigmaManifold.equiv_equivalence _).refl _) ((SigmaManifold.equiv_equivalence _).refl _) h)

/-- The order matters: the empty manifold and the reverse of the plane do not make up the plane. -/
theorem not_isUnion_empty_projectivePlane :
    ¬ (ofClosedManifold (m := 3) (empty (3 + 1))).IsUnion (ofClosedManifold projectivePlane)
      projectivePlane := fun h =>
  not_diffeomorphic_projectivePlane_reverse
    ((isUnion_ofClosed_empty_right projectivePlane).diffeomorphic_of_equiv
      ((SigmaManifold.equiv_equivalence _).refl _) ((SigmaManifold.equiv_equivalence _).refl _)
      h.symm_reverse)

end BordismB.SigmaManifoldSanity

end
