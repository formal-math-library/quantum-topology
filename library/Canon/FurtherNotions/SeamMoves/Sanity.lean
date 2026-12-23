/-
Tests for the elementary moves between markings of surfaces.
-/
import Canon.Lemmas.BordismPresentation.Markings.TwoPants
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionPath
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.SMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.SeamEnds
import Canon.Lemmas.FurtherNotions.SeamMoves.Stars
import Canon.Lemmas.FurtherNotions.SeamMovesTests.FusionPaths
import Canon.Lemmas.FurtherNotions.SeamMovesTests.SecondMove
import Canon.Lemmas.Surface.PantsType
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.FourHoles
import Canon.FurtherNotions.SeamMoves
import Canon.FurtherNotions.SeamMoves.Witnesses.Braiding
import Canon.FurtherNotions.SeamMoves.Witnesses.Framing
import Canon.FurtherNotions.SeamMoves.Witnesses.FusionPicture
import Canon.FurtherNotions.SeamMoves.Witnesses.Image
import Canon.FurtherNotions.SeamMoves.Witnesses.Links
import Canon.FurtherNotions.SeamMoves.Witnesses.PlanarCut
import Canon.FurtherNotions.SeamMoves.Witnesses.Star
import Canon.FurtherNotions.SeamMoves.Witnesses.StarLinks
import Canon.FurtherNotions.SeamMoves.Witnesses.Torus
import Canon.FurtherNotions.SeamMoves.Witnesses.Twist
import Canon.Surface.HomeoDehnTwist.Sanity
import Canon.Surface.MarkingComplex.Witnesses.FusionType

/-!
# Tests for the elementary moves between markings

The braiding is tested on the pair of pants, the associativity move on the sphere with four holes,
the twist on the pair of pants and the torus with one hole, and the S-move on that torus, both for
the stars of Bakalov and Kirillov and for seams.  Each move is invariant under homeomorphisms and is
linked to the moves between other kinds of markings.
-/

namespace FurtherNotions.SeamMovesSanity

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory FurtherNotions.SeamMoves
open FurtherTheory.Marking (IsOfSeams)
open FurtherTheorems.MaximalMarkings (isCutComponent_empty_iff seamsIn_interior)
open FurtherNotions.LegoGraph (IsSeamTurn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' N N' : FurtherTheory.Marking X IsStraightTriangle}

/-! ### The braiding move -/

section Braiding

open PantsModel

/-- Values. The half twist exchanges the lowest points of the two holes and fixes the outer circle.
It turns the middle by half a turn, and the points at distance `9/5` counterclockwise by a quarter
turn. -/
theorem halfTwist_values : halfTwist leftPoint = rightPoint ∧ halfTwist rightPoint = leftPoint ∧
    halfTwist outerPoint = outerPoint ∧ halfTwist (-Complex.I / 2) = Complex.I / 2 ∧
    halfTwist (9 / 5) = 9 / 5 * Complex.I := by
  obtain ⟨h1, h2, h3, -⟩ := LegoGraphSanity.halfTwist_values
  refine ⟨h1, h2, h3, LegoGraphSanity.halfTwist_middle, ?_⟩
  have h4 : turn 1 (-Real.pi) (1 / 2) (3 / 5) (9 / 5) = 9 / 5 :=
    turn_of_ge (by norm_num) (by norm_num)
  have h5 : turn (-1) (-Real.pi) (1 / 2) (3 / 5) (9 / 5) = 9 / 5 :=
    turn_of_ge (by norm_num) (by norm_num)
  have h6 : profile (8 / 5) 2 ‖(9 / 5 : ℂ) - 0‖ = 1 / 2 := by
    rw [sub_zero, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, profile]
    norm_num
  rw [halfTwist, Function.comp_apply, Function.comp_apply, h4, h5, turn, h6, sub_zero, zero_add,
    show ((Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- Example. On the pair of pants a braiding leads from the images of the straight seams under the
half twist back to the straight seams, and the two markings are not isotopic. -/
theorem exists_isBraidingMove : ∃ M M' : FurtherTheory.Marking eSurface IsStraightTriangle,
    M.edges = (fun s => lift '' (halfTwist '' s)) '' standardSeams ∧
      M'.edges = (fun s => lift '' s) '' standardSeams ∧ IsBraidingMove M M' ∧ ¬ M ≈ M' :=
  ⟨turned, straight, image_congr fun _ _ => image_comp _ _ _, rfl, isBraidingMove_turned,
    not_equiv_turned⟩

/-- Property. The hand of the move: on the pair of pants it takes one turn from the seam between the
holes or none, and adds none.  A turn is one of the angle under which the centres of the holes are
seen along the seam, counterclockwise from the right one to the left one. -/
theorem turn_of_isBraidingMove : ∀ M M' : FurtherTheory.Marking eSurface IsStraightTriangle,
    M.curves = ∅ → IsBraidingMove M M' → ∀ A ∈ M.edges, ∀ A' ∈ M'.edges, ∀ n n' : ℤ,
      IsSeamTurn A n → IsSeamTurn A' n' → n = n' ∨ n = n' + 1 := by
  intro M M' hM h A hA A' hA'
  obtain ⟨B, -, hB⟩ := exists_isOfSeams isOfType_pantsSurface (by norm_num) M
  obtain ⟨B', -, hB'⟩ := exists_isOfSeams isOfType_pantsSurface (by norm_num) M'
  exact LegoGraphSanity.turn_of_isBraidingMove B B' (hB.1.symm.trans hM)
    ((isBraidingMove_iff_seams hB hB').1 h) A (hB.2.2.1 ▸ hA) A' (hB'.2.2.1 ▸ hA')

/-- Example. Some braiding move takes one turn from the seam between the holes. -/
theorem exists_isBraidingMove_turn :
    ∃ M M' : FurtherTheory.Marking eSurface IsStraightTriangle, M.curves = ∅ ∧ IsBraidingMove M M' ∧
      (∃ A ∈ M.edges, IsSeamTurn A 1) ∧ ∃ A ∈ M'.edges, IsSeamTurn A 0 := by
  refine ⟨turned, straight, rfl, isBraidingMove_turned, ?_⟩
  exact ⟨⟨_, mem_image_of_mem _ (.inl rfl), image_comp lift _ _ ▸ LegoGraph.isSeamTurn_halfTwist⟩,
    _, mem_image_of_mem _ (.inl rfl), LegoGraph.isSeamTurn_seam⟩

/-- Example. On the standard pair of pants a braiding leads from a marking by a star with a
distinguished edge, as Bakalov and Kirillov draw them, to its preimage under the half twist.  The
cyclic order of the edges changes, so no homeomorphism which keeps the orientation and fixes the
boundary matches them. -/
theorem exists_isBraidingMove_star : ∃ (M M' : FurtherTheory.Marking eSurface) (G D : Set (Set ℂ)),
    IsStandardGraph 2 pantsHoles G D ∧ M.curves = ∅ ∧ M'.curves = ∅ ∧
      M.edges = (fun s => lift '' s) '' G ∧ M.distinguished = (fun s => lift '' s) '' D ∧
      M'.edges = (fun s => lift '' (halfTwist ⁻¹' s)) '' G ∧
      M'.distinguished = (fun s => lift '' (halfTwist ⁻¹' s)) '' D ∧ IsBraidingMove M M' ∧
      ∀ k : homeoGroup eSurface.orientation (∅ : Set Pants),
        (fun A => (k : Pants ≃ₜ Pants) '' A) '' M.edges ≠ M'.edges :=
  SeamMoves.exists_isBraidingMove_star

/-- Property. On the pair of pants a braiding keeps the boundary circle to which the distinguished
edge leads: before and after, this edge ends at the same marked point. -/
theorem distinguished_of_isBraidingMove : ∀ M M' : FurtherTheory.Marking eSurface, M.curves = ∅ →
    IsBraidingMove M M' → ∀ A ∈ M.distinguished, ∀ A' ∈ M'.distinguished,
      (A ∩ A' ∩ eSurface.markedPoints).Nonempty := by
  rintro M M' hM ⟨_, _, φ, ⟨-, -, v, -, -, -, rfl⟩, hφ, hφ', -⟩ A hA A' hA'
  have hU := (isCutComponent_empty_iff eSurface isOfType_pantsSurface).1 (hM ▸ hφ.1.2.2.1)
  have hA := hφ.2.2.subset (hU ▸ (seamsIn_interior M M.distinguished_subset).superset hA)
  have hA' := hφ'.2.2.subset (hU ▸ (seamsIn_interior M' M'.distinguished_subset).superset hA')
  have hv : outerPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  refine ⟨φ outerPoint, ⟨?_, ?_⟩, (hφ.1.2.2.2.2.2 hv).resolve_left fun h => ?_⟩
  · obtain ⟨_, rfl, rfl⟩ := hA
    exact mem_image_of_mem φ (by simpa [outerPoint] using right_mem_segment ℝ v outerPoint)
  · obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := hA'
    refine mem_image_of_mem φ (mem_preimage.2 ?_)
    rw [halfTwist_values.2.2.1]
    simpa [outerPoint] using right_mem_segment ℝ v outerPoint
  · obtain ⟨d, hd, -⟩ := M.points_subset h
    exact (hM ▸ hd : d ∈ (∅ : Set (Set Pants)))

/-- Link. For the source's markings by stars the braidings are the B-moves of the complex of maximal
markings, up to isotopy. -/
theorem exists_isBraidingMove_iff_isBMove [FiniteDimensional ℝ E] {M M' : FurtherTheory.Marking X} :
    (∃ N N', M ≈ N ∧ M' ≈ N' ∧ IsBraidingMove N N') ↔
      ∃ N N', M ≈ N ∧ M' ≈ N' ∧ FurtherTheorems.MaximalMarkings.IsBMove N N' :=
  SeamMoves.exists_isBraidingMove_iff_isBMove

/-- Example. Every pair of pants of every marking allows a braiding move, which exchanges the seams
there for their preimages under the half twist and changes nothing else. -/
theorem exists_isBraidingMove_of_chart {φ : ℂ → S} (h : HasGraph M φ 2 pantsHoles standardSeams ∅) :
    ∃ M' : FurtherTheory.Marking X IsStraightTriangle, IsBraidingMove M M' ∧
      M'.curves = M.curves ∧ M'.points = M.points ∧
      M'.edges = M.edges \ (fun s => φ '' s) '' standardSeams ∪
        (fun s => φ '' (halfTwist ⁻¹' s)) '' standardSeams :=
  exists_braiding h

/-- Link. The braidings are those of markings by graphs with distinguished edges, when the graphs
are the straight triangles. -/
theorem isBraidingMove_iff_graphs : IsBraidingMove M M' ↔ M.IsBraidingMove M' :=
  isBraidingMove_iff

/-- Link. The braidings are those of pants decompositions with the same cuts and seams. -/
theorem isBraidingMove_iff_decomposition {A A' : Surface.Marking X} (h : IsOfSeams A M)
    (h' : IsOfSeams A' M') : IsBraidingMove M M' ↔ A.IsBraidingMove A' :=
  isBraidingMove_iff_seams h h'

/-- Non-example. No marking is a braiding of itself: the new seam between the two holes passes above
them. -/
theorem not_isBraidingMove_self (M : FurtherTheory.Marking X IsStraightTriangle) :
    ¬ IsBraidingMove M M := by
  rw [isBraidingMove_iff_chart]
  rintro ⟨-, -, _, _, ψ, hG, hψ, hφ, -⟩
  obtain ⟨-, -, -, rfl⟩ := isStraightTriangle_iff.1 hG
  have hold := hφ.2.1.superset (mem_image_of_mem _ (.inl rfl))
  rw [image_comp, halfTwist_image_open, hψ.2.1] at hold
  obtain ⟨s, hs, he⟩ := hold
  exact image_halfTwist_ne hψ.1 hs ((image_comp _ _ _).symm.trans he.symm)

/-- Non-example. The full turn of two holes about each other is no braiding: a braiding exchanges
two boundary circles, so it joins no two images of the straight seams under homeomorphisms which fix
the boundary. -/
theorem not_isBraidingMove_of_isImage :
    ∀ (M M' : FurtherTheory.Marking eSurface IsStraightTriangle) (k k' : Pants ≃ₜ Pants),
      k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) →
      k' ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) →
      Marking.IsImage k straight M → Marking.IsImage k' straight M' → ¬ IsBraidingMove M M' := by
  intro M M' k k' hk hk' h h' hb
  obtain ⟨B, -, hB⟩ := exists_isOfSeams isOfType_pantsSurface (by norm_num) M
  obtain ⟨B', -, hB'⟩ := exists_isOfSeams isOfType_pantsSurface (by norm_num) M'
  exact LegoGraphSanity.not_isBraidingMove_of_isImage MarkingSanity.standardMarking B B' k k' rfl
    rfl hk hk' ((Marking.isImage_iff_of_seams isOfSeams_straight hB).1 h)
    ((Marking.isImage_iff_of_seams isOfSeams_straight hB').1 h')
    ((isBraidingMove_iff_seams hB hB').1 hb)

section AnyGraphs

variable {𝒢 : GraphFamily} {K K' L L' : FurtherTheory.Marking X 𝒢}

/-- Invariance. Homeomorphisms carry braidings to braidings. -/
theorem isBraidingMove_of_isImage [FiniteDimensional ℝ E]
    {g : homeoGroup X.orientation (∅ : Set S)} (hK : Marking.IsImage (g : S ≃ₜ S) K L)
    (hK' : Marking.IsImage (g : S ≃ₜ S) K' L') (h : IsBraidingMove K K') : IsBraidingMove L L' :=
  isBraidingMove_image hK hK' h

/-- Property. A braiding keeps the cuts and their points, and the edges which it exchanges for
others all lie in one pair of pants. -/
theorem exists_piece_of_isBraidingMove (h : IsBraidingMove K K') :
    K.curves = K'.curves ∧ K.points = K'.points ∧
      ∃ U, IsCutComponent I K.curves U ∧ ∀ A ∈ K.edges \ K'.edges, (A ∩ U).Nonempty := by
  obtain ⟨_, _, φ, -, hφ, hφ', ho⟩ := h
  obtain ⟨hc, hp⟩ := curves_points_eq hφ.1.2.2.1 hφ'.1.2.2.1 ho
  refine ⟨hc, hp, _, hφ.1.2.2.1, fun A hA => by_contra fun hU => hA.2 ?_⟩
  exact (ho.2.2.2.2.1.subset ⟨hA.1, fun h => hU h.2⟩).1

/-- Property. On two pairs of pants side by side a braiding exchanges the edges of one only. -/
theorem exists_piece_of_isBraidingMove_pair :
    ∀ M M' : FurtherTheory.Marking BordismPresentation.TwoPants.eSurface IsStraightTriangle,
      IsBraidingMove M M' →
        ∃ U, IsCutComponent (𝓡∂ 2) M.curves U ∧ ∀ A ∈ M.edges \ M'.edges, (A ∩ U).Nonempty :=
  fun _ _ h => (exists_piece_of_isBraidingMove h).2.2

end AnyGraphs

end Braiding

/-! ### The associativity move -/

section Associativity

/-- Example. On the disc of radius `4` with holes about `-2`, `0` and `2` an associativity move
exchanges the cut `|z + 1| = 2` for the cut `|z - 1| = 2`. -/
theorem isAssociativityMove_leftCut : IsAssociativityMove leftCut rightCut ∧
    leftCut.curves = {Subtype.val ⁻¹' sphere (-1 : ℂ) 2} ∧
      rightCut.curves = {Subtype.val ⁻¹' sphere (1 : ℂ) 2} := by
  have h : ∀ {b : ℂ}, b = -1 ∨ b = 1 →
      FusionWitness.lift '' sphere b 2 = Subtype.val ⁻¹' sphere b 2 :=
    fun hb => FusionWitness.lift_image ((sphere_subset_openHoledDisc hb).trans
      (FusionWitness.inner_eq ▸ FusionWitness.sphere4.inner_subset_carrier))
  rw [← h (.inl rfl), ← h (.inr rfl), ← Marking.mirror_spec.2.2]
  exact ⟨isAssociativityMove_iff.2 SeamMoves.isFusionMove_leftCut, rfl, rfl⟩

/-- Property. All associativity moves of one marking in one chart have the same end up to
isotopy. -/
theorem equiv_of_hasCutAt [FiniteDimensional ℝ E] {φ : ℂ → S} (h : HasCutAt M φ (-1))
    (h₁ : HasCutAt M' φ 1) (h₂ : HasCutAt N φ 1)
    (ho₁ : Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M')
    (ho₂ : Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M N) :
    IsAssociativityMove M M' ∧ IsAssociativityMove M N ∧ M' ≈ N := by
  refine ⟨⟨φ, h, h₁, ho₁⟩, ⟨φ, h, h₂, ho₂⟩, ?_⟩
  obtain ⟨hc, hp, hp₁⟩ := h₁.curves_points (.inr rfl)
  obtain ⟨hc', hp', hp₂⟩ := h₂.curves_points (.inr rfl)
  obtain ⟨-, -, hC₁, hP₁, hE₁, -⟩ := ho₁
  obtain ⟨-, -, hC₂, hP₂, hE₂, -⟩ := ho₂
  refine equiv_of_lower (.inr rfl) h₁.1 h₁.2.1 h₁.2.2.1 ?_ ?_ h₁.2.2.2.1 h₂.2.2.2.1
    (hE₁.symm.trans hE₂)
  · rw [← insert_eq_of_mem h₁.2.1, ← insert_eq_of_mem h₂.2.1, ← insert_sdiff_singleton, ← hc,
      ← hC₁, hC₂, hc', insert_sdiff_singleton]
  · rw [hp₁, hp₂, ← hp, ← hp', ← hP₁, hP₂]

/-- Relation. On markings by seams the move is its own inverse up to isotopy: after it some
associativity move leads back. -/
theorem exists_isAssociativityMove_back [FiniteDimensional ℝ E] (h : IsAssociativityMove M M') :
    ∃ N : FurtherTheory.Marking X IsStraightTriangle, IsAssociativityMove M' N ∧ M ≈ N :=
  SeamMoves.exists_isAssociativityMove_back h

/-- Link. For seams the associativity moves are the fusion moves of markings by graphs. -/
theorem isAssociativityMove_iff_graphs : IsAssociativityMove M M' ↔ M.IsFusionMove M' :=
  isAssociativityMove_iff

/-- Link. Up to isotopy the associativity moves are the fusion moves of pants decompositions with
seams, where in the chart the seams at the start are six given arcs and those at the end their
mirror images. -/
theorem exists_isAssociativityMove_iff_decomposition [FiniteDimensional ℝ E] {g n : ℕ}
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    (∃ N N', M ≈ N ∧ M' ≈ N' ∧ IsAssociativityMove N N') ↔ ∃ (A A' : Surface.Marking X) (N N' : _),
      IsOfSeams A N ∧ IsOfSeams A' N' ∧ M ≈ N ∧ M' ≈ N' ∧ A.IsFusionMove A' := by
  constructor
  · rintro ⟨N, N', hN, hN', h⟩
    obtain ⟨A, A', K, K', hA, hA', hK, hK', h⟩ := exists_straight_fusion hS hgn h
    exact ⟨A, A', K, K', hA, hA', Setoid.trans hN hK, Setoid.trans hN' hK', h⟩
  · rintro ⟨A, A', N, N', hA, hA', hN, hN', h⟩
    exact ⟨N, N', hN, hN', isAssociativityMove_iff.2 (Marking.isFusionMove_of_seams hA hA' h)⟩

/-- Link. For the source's markings by stars the associativity moves are the A-moves of the complex
of maximal markings. -/
theorem isAssociativityMove_iff_isAMove {M M' : FurtherTheory.Marking X} :
    IsAssociativityMove M M' ↔ FurtherTheorems.MaximalMarkings.IsAMove M M' :=
  SeamMoves.isAssociativityMove_iff_isAMove

/-- Example. On a disc with three holes an associativity move joins two markings by stars with one
cut each.  The cuts separate the boundary circles in different ways, so no homeomorphism which fixes
the boundary matches them. -/
theorem exists_isAssociativityMove_star :
    ∃ M M' : FurtherTheory.Marking (BordismPresentation.HoledSphere.eSurface 3),
      M.curves.ncard = 1 ∧ M'.curves.ncard = 1 ∧ IsAssociativityMove M M' ∧
        ∀ h : Homeomorph.fixing ((𝓡∂ 2).boundary (BordismPresentation.HoledSphere.Body 3)),
          (fun c => (h : _ ≃ₜ _) '' c) '' M.curves ≠ M'.curves := by
  obtain ⟨M, M', c, c', -, -, hc, hc', h, hne⟩ :=
    FurtherTheorems.MaximalMarkings.Witnesses.exists_isAMove
      (BordismPresentation.HoledSphere.eSurface 3) (BordismPresentation.HoledSphere.isOfType 3)
  exact ⟨M, M', by rw [hc, ncard_singleton], by rw [hc', ncard_singleton],
    isAssociativityMove_iff_isAMove.2 h, fun g => by simpa [hc, hc'] using hne g⟩

/-- Property. On a disc with three holes the distinguished edges before an associativity move lead
to the cut. -/
theorem distinguished_of_isAssociativityMove :
    ∀ M M' : FurtherTheory.Marking (BordismPresentation.HoledSphere.eSurface 3),
      M.curves.ncard = 1 → IsAssociativityMove M M' → ∀ A ∈ M.distinguished,
        (A ∩ M.points).Nonempty := by
  rintro M M' hM ⟨φ, h, -⟩ A hA
  obtain ⟨c, hc⟩ := ncard_eq_one.1 hM
  have he : M.curves \ {φ '' sphere (-1) 2} = ∅ := by
    rw [hc, ← show φ '' sphere (-1) 2 = c from hc.subset h.2.1, Set.sdiff_self]
  have hU := (isCutComponent_empty_iff (BordismPresentation.HoledSphere.eSurface 3)
    (BordismPresentation.HoledSphere.isOfType 3)).1 (he ▸ h.1.2.2.1)
  exact ⟨_, h.2.2.2.2 A (hU ▸ (seamsIn_interior M M.distinguished_subset).superset hA), h.2.2.1⟩

/-- Relation. The source's `A = F⁻¹F`, for its generalised F-moves: between markings by stars an
associativity move removes a cut and then inserts another one, up to isotopy and the choice of the
distinguished edges. -/
theorem exists_isFMove_of_isAssociativityMove [FiniteDimensional ℝ E]
    {M M' : FurtherTheory.Marking X} (h : IsAssociativityMove M M') :
    ∃ L : FurtherTheory.Marking X, L.curves = M.curves ∩ M'.curves ∧
      (∃ N K, FurtherTheorems.MaximalMarkings.IsSame M N ∧ FurtherTheorems.MaximalMarkings.IsFMove N K ∧
        FurtherTheorems.MaximalMarkings.IsSame K L) ∧
      ∃ N K, FurtherTheorems.MaximalMarkings.IsSame M' N ∧ FurtherTheorems.MaximalMarkings.IsFMove N K ∧
        FurtherTheorems.MaximalMarkings.IsSame K L :=
  (isAssociativityMove_iff_isAMove.1 h).exists_isFMove

/-- Relation. The source's `A² = id`: in a sphere with four holes which is marked by stars a second
associativity move leads back to the first marking, with its distinguished edges. -/
theorem exists_isAssociativityMove_back_star [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    {M M' : FurtherTheory.Marking X} (hM : M.curves.ncard = 1) (h : IsAssociativityMove M M') :
    ∃ N : FurtherTheory.Marking X, IsAssociativityMove M' N ∧ M ≈ N :=
  SeamMoves.exists_second_move hS hM h

/-- Relation. In a sphere with four holes a second associativity move has another outer circle than
the first one.  So the edge to the outer circle cannot be the distinguished one before and after
each move, while the edge to the cut can. -/
theorem exists_outer_ne [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    {M M' : FurtherTheory.Marking X} (hM : M.curves.ncard = 1) (h : IsAssociativityMove M M') :
    ∃ φ, HasCutAt M φ (-1) ∧ HasCutAt M' φ 1 ∧
      ∀ φ', HasCutAt M' φ' (-1) → φ' (-4 * Complex.I) ≠ φ (-4 * Complex.I) :=
  SeamMoves.exists_outer_ne hS hM h

/-- Relation. In a sphere with four holes an associativity move is no path `F⁻¹F` of two plain
F-moves, whatever edges are distinguished at its ends.  So the source's `A = F⁻¹F` means its
generalised F-moves. -/
theorem not_isFMove_of_isAssociativityMove [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    {M M' N N' K : FurtherTheory.Marking X} (hM : M.curves.ncard = 1)
    (h : IsAssociativityMove M M') (hN : FurtherTheorems.MaximalMarkings.IsSame M N)
    (hN' : FurtherTheorems.MaximalMarkings.IsSame M' N') :
    ¬ (FurtherTheorems.MaximalMarkings.IsFMove N K ∧ FurtherTheorems.MaximalMarkings.IsFMove N' K) :=
  SeamMoves.not_isFMove hS hM h hN hN'

variable {𝒢 : GraphFamily} {K K' L L' : FurtherTheory.Marking X 𝒢}

/-- Property. An associativity move exchanges exactly one cut, and the new one crosses the old one
in two points. -/
theorem exists_exchanged_cut (h : IsAssociativityMove K K') : ∃ c ∈ K.curves, ∃ c' ∈ K'.curves,
    K.curves \ {c} = K'.curves \ {c'} ∧ (c ∩ c').ncard = 2 := by
  obtain ⟨φ, h, h', ho⟩ := h
  have hl := sphere_subset_openHoledDisc (.inl rfl)
  have hr := sphere_subset_openHoledDisc (.inr rfl)
  refine ⟨_, h.2.1, _, h'.2.1, ?_, ?_⟩
  · rw [← (h.curves_points (.inl rfl)).1, ho.2.2.1, (h'.curves_points (.inr rfl)).1]
  · rw [← h.1.2.1.image_inter hl hr, (h.1.2.1.mono (inter_subset_left.trans hl)).ncard_image,
      SeamMoves.sphere_inter_sphere, ncard_pair]
    exact fun h => by simpa using self_eq_neg.1 h

/-- Non-example. No associativity move leads from a marking to one with the same cuts. -/
theorem curves_ne_of_isAssociativityMove (h : IsAssociativityMove K K') :
    K.curves ≠ K'.curves := fun e => by
  obtain ⟨c, hc, c', hc', -, h2⟩ := exists_exchanged_cut h
  by_cases hcc : c = c'
  · rw [hcc, inter_self, (K'.isSimpleClosedCurve c' hc').infinite.ncard] at h2
    simp at h2
  · rw [(K.pairwise_disjoint hc (e ▸ hc') hcc).inter_eq, ncard_empty] at h2
    simp at h2

/-- Invariance. Homeomorphisms carry associativity moves to associativity moves. -/
theorem isAssociativityMove_of_isImage [FiniteDimensional ℝ E]
    {g : homeoGroup X.orientation (∅ : Set S)} (hK : Marking.IsImage (g : S ≃ₜ S) K L)
    (hK' : Marking.IsImage (g : S ≃ₜ S) K' L') (h : IsAssociativityMove K K') :
    IsAssociativityMove L L' :=
  isAssociativityMove_image hK hK' h

/-- Example and non-example. The seams matter: on a sphere with four holes an associativity move
changes the cut, and some marking with the same cut and marked point as its end is no end of a move
from the same start.  There the seams outside the cut run once around it. -/
theorem exists_isAssociativityMove_of_seams : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (M M' N : FurtherTheory.Marking X IsStraightTriangle),
    IsOfType ((𝓡∂ 2).interior S) 0 0 4 ∧ M.curves.ncard = 1 ∧ IsAssociativityMove M M' ∧
      M.curves ≠ M'.curves ∧ N.curves = M'.curves ∧ N.points = M'.points ∧
        ¬ IsAssociativityMove M N := by
  have hi : (𝓡∂ 2).interior FusionWitness.Sphere4 =
      FusionWitness.lift '' FusionWitness.sphere4.inner := by
    rw [FusionWitness.lift_image FusionWitness.sphere4.inner_subset_carrier,
      ← ModelWithCorners.compl_boundary, FusionWitness.boundary_eq]
    ext p
    simp
  exact ⟨_, _, _, _, FusionWitness.eSurface, leftCut, rightCut, twistedCut,
    hi ▸ FusionWitness.isOfType_sphere4Interior, ncard_singleton _, isAssociativityMove_leftCut.1,
      curves_ne_of_isAssociativityMove isAssociativityMove_leftCut.1, rfl, rfl,
        not_isAssociativityMove_twistedCut⟩

end Associativity

/-! ### The twist move -/

section Twist

open PantsModel

/-- Example. On the pair of pants a twist move turns the inside of a circle parallel to the outer
one clockwise by one turn, smoothly cut off between the radii `9/5` and `19/10`, so that the seams
which cross the circle turn left. -/
theorem exists_isDehnTwistMove_turn :
    ∃ (M : FurtherTheory.Marking eSurface IsStraightTriangle) (g : Pants ≃ₜ Pants),
      IsDehnTwistMove straight M ∧ Marking.IsImage g straight M ∧ ∀ x : Pants, (g x : ℂ) =
        Circle.exp (-(2 * Real.pi * AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖))) * (x : ℂ) := by
  obtain ⟨g, hg, hform⟩ := TwistMoveWitness.exists_twist_turn
  obtain ⟨M, hM⟩ := Marking.exists_isImage (X := eSurface) g straight
  exact ⟨M, g, ⟨_, g, .inr ⟨lift '' sphere 0 2, isBoundaryCircle_lift (mem_insert _ _),
    TwistMoveWitness.coboundAnnulus_core⟩, hg, hM⟩, hM, hform⟩

/-- Non-example. The counterclockwise turn gives no twist move. -/
theorem not_isDehnTwistMove_turn :
    ∀ (M : FurtherTheory.Marking eSurface IsStraightTriangle) (g : Pants ≃ₜ Pants),
      Marking.IsImage g straight M → (∀ x : Pants, (g x : ℂ) =
        Circle.exp (2 * Real.pi * AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖)) * (x : ℂ)) →
      ¬ IsDehnTwistMove straight M := by
  intro M g hg hform h
  obtain ⟨B, -, hB⟩ := exists_isOfSeams isOfType_pantsSurface (by norm_num) M
  exact LegoGraphSanity.not_isTwistMove_turn MarkingSanity.standardMarking B g rfl
    ((Marking.isImage_iff_of_seams isOfSeams_straight hB).1 hg) hform
    ((isDehnTwistMove_iff_seams isOfSeams_straight hB).1 h)

/-- Relation. The hands of the braiding and of the twist fit together: on the pair of pants two
braidings and then two twists lead where one twist leads, as the full turn of two holes about each
other is the twist about the outer circle after the inverse twists about the two holes. -/
theorem exists_braiding_twists :
    ∃ M₀ M₁ M₂ N₁ N : FurtherTheory.Marking eSurface IsStraightTriangle, M₀.curves = ∅ ∧
      IsBraidingMove M₀ M₁ ∧ IsBraidingMove M₁ M₂ ∧ IsDehnTwistMove M₂ N₁ ∧ IsDehnTwistMove N₁ N ∧
        IsDehnTwistMove M₀ N := by
  obtain ⟨M₀, M₁, M₂, N₁, N, h₀, h₁, h₂, t₁, t₂, t⟩ := LegoGraphSanity.exists_braiding_twists
  have std : ∀ {K L : Surface.Marking eSurface}, K.IsStandard → K.IsTwistMove L → L.IsStandard := by
    rintro K L hK ⟨-, g, -, -, hg⟩
    rw [BordismPresentation.eq_imageMarking g hg]
    exact BordismPresentation.isStandard_imageMarking g hK
  obtain ⟨s₀, s₁⟩ := LegoGraphSanity.isStandard_of_isBraidingMove _ _ h₀ h₁
  have s₂ := (LegoGraphSanity.isStandard_of_isBraidingMove _ _ (by
    obtain ⟨-, -, h, -⟩ := h₁
    exact h ▸ h₀) h₂).2
  have br : ∀ {K L : Surface.Marking eSurface} (hK : K.IsStandard) (hL : L.IsStandard),
      K.IsBraidingMove L → IsBraidingMove (ofStandard K hK) (ofStandard L hL) := fun hK hL =>
    (isBraidingMove_iff_seams (isOfSeams_ofStandard _ hK) (isOfSeams_ofStandard _ hL)).2
  have tw : ∀ {K L : Surface.Marking eSurface} (hK : K.IsStandard) (hL : L.IsStandard),
      K.IsTwistMove L → IsDehnTwistMove (ofStandard K hK) (ofStandard L hL) := fun hK hL =>
    (isDehnTwistMove_iff_seams (isOfSeams_ofStandard _ hK) (isOfSeams_ofStandard _ hL)).2
  exact ⟨_, _, _, _, _, h₀, br s₀ s₁ h₁, br s₁ s₂ h₂, tw s₂ (std s₂ t₁) t₁,
    tw (std s₂ t₁) (std s₀ t) t₂, tw s₀ (std s₀ t) t⟩

/-- Example. From a marking of the pair of pants by a star with a distinguished edge, as Bakalov and
Kirillov draw them, a twist move about a curve parallel to the outer circle leads to a marking which
is not isotopic to it. -/
theorem exists_isDehnTwistMove_star : ∃ M M' : FurtherTheory.Marking eSurface,
    M.curves = ∅ ∧ IsDehnTwistMove M M' ∧ ¬ M ≈ M' :=
  SeamMoves.exists_isDehnTwistMove_star

variable [FiniteDimensional ℝ E] [T2Space S]

/-- Link. The twist moves are those of pants decompositions with the same cuts and seams. -/
theorem isDehnTwistMove_iff_decomposition {A A' : Surface.Marking X} (h : IsOfSeams A M)
    (h' : IsOfSeams A' M') : IsDehnTwistMove M M' ↔ A.IsTwistMove A' :=
  isDehnTwistMove_iff_seams h h'

variable {𝒢 : GraphFamily} {M M' N N' : FurtherTheory.Marking X 𝒢}

/-- Link. The twist moves are those of markings by graphs. -/
theorem isDehnTwistMove_iff_graphs : IsDehnTwistMove M M' ↔ M.IsTwistMove M' :=
  Iff.rfl

/-- Invariance. Homeomorphisms carry twist moves to twist moves. -/
theorem isDehnTwistMove_of_isImage {g : homeoGroup X.orientation (∅ : Set S)}
    (hM : Marking.IsImage (g : S ≃ₜ S) M N) (hM' : Marking.IsImage (g : S ≃ₜ S) M' N')
    (h : IsDehnTwistMove M M') : IsDehnTwistMove N N' :=
  isDehnTwistMove_image hM hM' h

/-- Relation. Read backwards a twist move is a right-handed twist about a curve of its end. -/
theorem isDehnTwistMove_iff_inverse : IsDehnTwistMove M M' ↔
    ∃ (c : Set S) (t : homeoGroup X.orientation (∅ : Set S)),
      (c ∈ M'.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) ∧
        IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧
          Marking.IsImage (t : S ≃ₜ S)⁻¹ M' M :=
  SeamMoves.isDehnTwistMove_iff_inverse

end Twist

section TwistAboutCut

open BordismPresentation BordismPresentation.OneHoledTorus

/-- Values. Every homeomorphism which carries the marking of the torus with one hole to the end of a
twist move keeps the class of each loop in the torus, or it takes a loop of class `(a, b)` to one of
class `(a, a + b)`.  The cut has class `(0, 1)`. -/
theorem torusClass_of_isDehnTwistMove
    {g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    {K : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle}
    (h : IsDehnTwistMove torusMarking K) (hg : Marking.IsImage (g : Body ≃ₜ Body) torusMarking K) :
    (∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass γ) ∨
    ∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0, torusClass γ 0 + torusClass γ 1] :=
  SeamMoves.torusClass_of_isDehnTwistMove h hg

/-- Example and non-examples. Among the powers of the left-handed twist about the cut of the torus
with one hole only the twist itself gives a twist move, apart from the identity. -/
theorem isDehnTwistMove_zpow_iff :
    ∀ (t : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) (n : ℤ)
      (M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle),
      IsLeftDehnTwist OneHoledTorus.eSurface.orientation curve (HomeoMod.mk t) → n ≠ 0 →
        Marking.IsImage ((t ^ n : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
          Body ≃ₜ Body) torusMarking M → (IsDehnTwistMove torusMarking M ↔ n = 1) := by
  intro t n M ht hn hM
  refine ⟨fun h => ?_, ?_⟩
  · have key := torusClass_twist_zpow ht n ⟨seamLoop, isEmbedding_seamLoop.continuous⟩
    rcases torusClass_of_isDehnTwistMove h hM with h | h
    · rw [h, torusClass_seamLoop] at key
      simpa [eq_comm, hn] using congrFun key 1
    · rw [h, torusClass_seamLoop] at key
      simpa [eq_comm] using congrFun key 1
  · rintro rfl
    exact ⟨curve, t, .inl rfl, ht, zpow_one t ▸ hM⟩

/-- Non-example. The twist about the closed seam, which crosses the cut, gives no twist move. -/
theorem not_isDehnTwistMove_seam :
    ∀ (t : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body))
      (M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle),
      IsLeftDehnTwist OneHoledTorus.eSurface.orientation seam (HomeoMod.mk t) →
        Marking.IsImage (t : Body ≃ₜ Body) torusMarking M → ¬ IsDehnTwistMove torusMarking M := by
  intro t M ht hM h
  have key := torusClass_twist_seam ht ⟨curveLoop, isEmbedding_curveLoop.continuous⟩
  rcases torusClass_of_isDehnTwistMove h hM with h | h <;>
  · rw [h, torusClass_curveLoop] at key
    simpa using congrFun key 0

end TwistAboutCut

/-! ### The S-move -/

section SMove

open BordismPresentation BordismPresentation.OneHoledTorus
open FurtherTheorems.MaximalMarkings.OneHoledTorus (chart_vertices inter_nonempty_of_mem_star
  isStandardGraph_star starMarking starVertex)

variable {K K' : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle}
  {g t : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}

/-- Example. The marking of the torus with one hole whose cut is the meridian has an S-move. -/
theorem exists_isSMove : ∃ K, IsSMove torusMarking K := by
  obtain ⟨K, -, h, -⟩ := exists_isSMove_torus
  exact ⟨K, isSMove_iff.2 h⟩

/-- Values. Every homeomorphism which carries this marking to the end of an S-move takes a loop of
class `(a, b)` in the torus to one of class `(b, -a)`.  The cut has class `(0, 1)`, the closed seam
`(1, 0)`, so the S-move exchanges meridian and longitude. -/
theorem torusClass_of_isSMove :
    ∀ (K : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle)
      (g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)), IsSMove torusMarking K →
      Marking.IsImage (g : Body ≃ₜ Body) torusMarking K → ∀ γ : C(Circle, Body),
        torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
          ![torusClass γ 1, -torusClass γ 0] :=
  fun _ _ h hg γ => SeamMoves.torusClass_of_isSMove (isSMove_iff.1 h) hg γ

/-- Relation. With the twist `T` of the twist move about the cut, `(ST)³ = S²` on classes. -/
theorem torusClass_sMove_twist_cube (h : IsSMove torusMarking K)
    (hg : Marking.IsImage (g : Body ≃ₜ Body) torusMarking K)
    (ht : IsLeftDehnTwist OneHoledTorus.eSurface.orientation curve (HomeoMod.mk t))
    (γ : C(Circle, Body)) :
    torusClass (((((g * t) ^ 3 : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
        Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass ((((g * g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
        Body ≃ₜ Body) : C(Body, Body)).comp γ) :=
  torusClass_quarterTurn_twist_cube (torusClass_of_isSMove _ _ h hg) ht γ

/-- Relation. Two S-moves in succession act on classes as `-1`. -/
theorem torusClass_sMove_twice (h : IsSMove torusMarking K) (h' : IsSMove K K')
    (ht : Marking.IsImage (t : Body ≃ₜ Body) torusMarking K') (γ : C(Circle, Body)) :
    torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) = -torusClass γ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a, b, -, -, hi⟩ := id h
  set k := a * b * a
  obtain ⟨N, hN⟩ := Marking.exists_isImage (X := OneHoledTorus.eSurface) k K'
  have hk : Marking.IsImage ((k⁻¹ : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
    Body ≃ₜ Body) torusMarking K := hi.symm
  have h₂ := torusClass_of_isSMove N (k * t) (isSMove_image hi hN h') (ht.trans hN) γ
  have h₁ := torusClass_of_isSMove K k⁻¹ h hk
    ((((k * t : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ)
  rw [h₂, show (((k⁻¹ : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
    Body ≃ₜ Body) : C(Body, Body)).comp _ = ((t : Body ≃ₜ Body) : C(Body, Body)).comp γ from
      ContinuousMap.ext fun z => (k : Body ≃ₜ Body).symm_apply_apply _] at h₁
  rw [h₁]
  ext i
  fin_cases i <;> simp

/-- Non-example. The S-move is no symmetry: this marking is not its own S-move. -/
theorem not_isSMove_self : ¬ IsSMove torusMarking torusMarking := fun h => by
  have := torusClass_of_isSMove _ 1 h (Marking.isImage_one torusMarking)
    ⟨curveLoop, isEmbedding_curveLoop.continuous⟩
  rw [torusClass_curveLoop, show (((1 : homeoGroup OneHoledTorus.eSurface.orientation
    (∅ : Set Body)) : Body ≃ₜ Body) : C(Body, Body)).comp _ =
      ⟨curveLoop, isEmbedding_curveLoop.continuous⟩ from rfl, torusClass_curveLoop] at this
  simpa using congrFun this 0

/-- Example. The marking of the torus with one hole by the meridian and a star, whose distinguished
edge leads to the boundary as in the source, has an S-move. -/
theorem exists_isSMove_star : ∃ K, IsSMove starMarking K := by
  obtain ⟨s, t, hs, ht, -⟩ := exists_leftTwists
  obtain ⟨K, hK⟩ := Marking.exists_isImage (X := OneHoledTorus.eSurface) (s * t * s)⁻¹ starMarking
  obtain ⟨hl, hr⟩ := chart_vertices
  have hG := isStandardGraph_star
  have h : ∀ T ⊆ segment ℝ starVertex '' vertices 2 pantsHoles, seamsIn ((fun s => chart '' s) '' T)
      (chart '' openHoledDisc 2 pantsHoles) = (fun s => chart '' s) '' T := fun T hT =>
    sep_eq_self_iff_mem_true.2 (forall_mem_image.2 fun s hs =>
      inter_nonempty_of_mem_star (hT hs))
  exact ⟨K, _, rfl, _, _, chart, hG, ⟨isPieceChart_chart, h _ subset_rfl, h _ hG.ncard_eq.2.2⟩, hl,
    hr, s, t, hs, image_chart_seam ▸ ht, inv_inv (s * t * s) ▸ hK.symm⟩

/-- Non-example. On the sphere with four holes the cut has different pairs of pants on its sides,
and no S-move starts. -/
theorem not_isSMove_leftCut (N : FurtherTheory.Marking FusionWitness.eSurface IsStraightTriangle) :
    ¬ IsSMove leftCut N :=
  SeamMoves.not_isSMove_leftCut N

end SMove

section SMoveProperties

variable [FiniteDimensional ℝ E] [T2Space S]

/-- Property. An S-move needs a cut and a seam which closes up to a simple closed curve and crosses
the cut once, in its marked point. -/
theorem exists_crossing_seam (h : IsSMove M M') : ∃ c ∈ M.curves, ∃ b ∈ M.edges,
    IsSimpleClosedCurve b ∧ ∃ p ∈ M.points, b ∩ c = {p} := by
  obtain ⟨c, hc, _, _, φ, hG, ⟨hφ, hs, -⟩, hl, hr, -, t, -, ht, -⟩ := h
  obtain ⟨-, -, -, rfl⟩ := isStraightTriangle_iff.1 hG
  have hb := HomeoDehnTwistSanity.isSimpleClosedCurve_of_isLeftDehnTwist ht
  have he :=
    FurtherTheorems.MaximalMarkings.OneHoledTorus.map_leftPoint_eq_of_isSimpleClosedCurve hφ hb
  refine ⟨c, hc, _, (hs.superset (mem_image_of_mem _ (.inl rfl))).1, hb, φ leftPoint, ?_,
    subset_antisymm ?_ ?_⟩
  · exact (hφ.2.2.2.2.2 (by simp [PantsModel.vertices_eq])).resolve_right fun hm =>
      disjoint_left.1 (M.disjoint_boundary c hc) hl (X.markedPoints_subset hm)
  · rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
    obtain ⟨γ, -, hγ, h0, h1, hi⟩ := isPantsArc_leftRight
    obtain ⟨u, rfl⟩ : z ∈ range γ := hγ.symm ▸ hz
    by_cases hu0 : u = 0
    · rw [mem_singleton_iff, hu0, h0]
    by_cases hu1 : u = 1
    · rw [mem_singleton_iff, hu1, h1, he]
    · exact absurd hzc ((BordismPresentation.Markings.mem_region.1
        (BordismPresentation.Markings.subset_region hφ.2.2.1
          (mem_image_of_mem φ (hi u hu0 hu1)))).2 c hc)
  · exact singleton_subset_iff.2 ⟨mem_image_of_mem φ (left_mem_segment ℝ _ _), hl⟩

/-- Invariance. Homeomorphisms carry S-moves to S-moves. -/
theorem isSMove_of_isImage {g : homeoGroup X.orientation (∅ : Set S)}
    (hM : Marking.IsImage (g : S ≃ₜ S) M N) (hM' : Marking.IsImage (g : S ≃ₜ S) M' N')
    (h : IsSMove M M') : IsSMove N N' :=
  isSMove_image hM hM' h

/-- Link. For the source's markings by stars the S-moves are those of the complex of maximal
markings, up to isotopy. -/
theorem exists_isSMove_iff_star {M M' : FurtherTheory.Marking X} :
    (∃ N N', M ≈ N ∧ M' ≈ N' ∧ IsSMove N N') ↔
      ∃ N N', M ≈ N ∧ M' ≈ N' ∧ FurtherTheorems.MaximalMarkings.IsSMove N N' :=
  SeamMoves.exists_isSMove_iff_star

/-- Link. For seams the S-moves are those of markings by graphs. -/
theorem isSMove_iff_graphs : IsSMove M M' ↔ M.IsSMove M' :=
  isSMove_iff

/-- Link. The S-moves are those of pants decompositions with the same cuts and seams. -/
theorem isSMove_iff_decomposition {A A' : Surface.Marking X} (h : IsOfSeams A M)
    (h' : IsOfSeams A' M') : IsSMove M M' ↔ A.IsSMove A' :=
  isSMove_iff.trans (Marking.isSMove_iff_of_seams h h')

end SMoveProperties

end FurtherNotions.SeamMovesSanity
