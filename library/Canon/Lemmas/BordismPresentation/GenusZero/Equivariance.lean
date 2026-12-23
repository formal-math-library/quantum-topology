/-
Homeomorphisms of a surface fixing the boundary act on markings and on their elementary moves.
-/
import Canon.BordismPresentation.GenusZero
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Surface.Primitive

/-!
# The mapping class group acts on the graph of moves

An orientation-preserving homeomorphism of an e-surface that fixes the boundary pointwise carries
markings to markings, standard ones to standard ones, and each of the twist, braiding and fusion
moves to a move of the same kind.  Isotopic markings have isotopic images, so the group acts on
the graph of moves.

## Main results

* `BordismPresentation.classImage h`: the map induced on standard classes, and
  `BordismPresentation.reachable_classImage`: it preserves being joined by moves.
* `BordismPresentation.eq_or_adj_of_isLeftDehnTwist`: a twist about a curve of a marking, or about
  a curve parallel to the boundary, moves its class at most one step.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module Surface

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

variable {X : ESurface I S}

/-- A twist move goes to a twist move, about the image curve. -/
theorem isTwistMove_imageMarking [T2Space S] (h : homeoGroup X.orientation (∅ : Set S))
    {M M' : Marking X} (hM : M.IsTwistMove M') :
    (imageMarking h M).IsTwistMove (imageMarking h M') := by
  obtain ⟨c, t, hc, ⟨k, f, f', c₀, he, hf, hc₀, ht⟩, hi⟩ := hM
  refine ⟨(h : S ≃ₜ S) '' c, h * t * h⁻¹, ?_, ⟨h * k, f, f', c₀, he, hf, ?_, ?_⟩, ?_⟩
  · rcases hc with hc | ⟨d, hd, hcd⟩
    · exact Or.inl (mem_image_of_mem _ hc)
    · refine Or.inr ⟨d, hd, ?_⟩
      have h1 := CoboundAnnulus.image hcd (e := (h : S ≃ₜ S)) (h : S ≃ₜ S).isEmbedding
      rwa [image_eq_of_subset_boundary h (subset_boundary_of_isBoundaryCircle hd)] at h1
  · rw [← hc₀, image_image]
    rfl
  · simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, mul_assoc]
    rw [show (QuotientGroup.mk t : HomeoMod X.orientation (∅ : Set S)) = HomeoMod.mk t from rfl,
      ← ht]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc]
  · have h2 := ((isImage_imageMarking h M).symm.trans hi).trans (isImage_imageMarking h M')
    simpa [mul_assoc] using h2

/-- A braiding move goes to a braiding move. -/
theorem isBraidingMove_imageMarking (h : homeoGroup X.orientation (∅ : Set S))
    {M M' : Marking X} (hM : M.IsBraidingMove M') :
    (imageMarking h M).IsBraidingMove (imageMarking h M') := by
  obtain ⟨φ, hφ, hc, hp, hs⟩ := hM
  refine ⟨(h : S ≃ₜ S) ∘ φ, isStandardChart_comp h hφ, ?_, ?_, ?_⟩
  · exact congrArg (fun D => (fun c => (h : S ≃ₜ S) '' c) '' D) hc
  · exact congrArg (fun P => (h : S ≃ₜ S) '' P) hp
  · show (fun A => (h : S ≃ₜ S) '' A) '' M.seams =
      ((fun A => (h : S ≃ₜ S) '' A) '' M'.seams \ seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' M'.seams)
        (((h : S ≃ₜ S) ∘ φ) '' Planar.openHoledDisc 2 Planar.pantsHoles)) ∪ _
    rw [hs, image_union, image_sdiff (image_injective.2 (h : S ≃ₜ S).injective),
      image_comp (h : S ≃ₜ S) φ, seamsIn_image, image_image]
    simp only [image_comp]

/-- A fusion move goes to a fusion move. -/
theorem isFusionMove_imageMarking (h : homeoGroup X.orientation (∅ : Set S))
    {M M' : Marking X} (hM : M.IsFusionMove M') :
    (imageMarking h M).IsFusionMove (imageMarking h M') := by
  obtain ⟨c, hc, φ, hφ, hφc, hpt, hs, hc', hp', hs'⟩ := hM
  have hinj : Function.Injective fun A : Set S => (h : S ≃ₜ S) '' A :=
    image_injective.2 (h : S ≃ₜ S).injective
  refine ⟨(h : S ≃ₜ S) '' c, mem_image_of_mem _ hc, (h : S ≃ₜ S) ∘ φ, ?_, ?_,
    mem_image_of_mem _ hpt, ?_, ?_, ?_, ?_⟩
  · have h1 := isPieceChart_comp h hφ
    rw [image_points_union] at h1
    have e : (fun c => (h : S ≃ₜ S) '' c) '' M.curves \ {(h : S ≃ₜ S) '' c} =
        (fun c => (h : S ≃ₜ S) '' c) '' (M.curves \ {c}) := by
      rw [image_sdiff hinj, image_singleton]
    show IsPieceChart X (_ \ _) _ _ _ _
    rw [show (imageMarking h M).curves = (fun c => (h : S ≃ₜ S) '' c) '' M.curves from rfl, e]
    exact h1
  · rw [image_comp, hφc]
  · show seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' M.seams) _ = _
    rw [image_comp, seamsIn_image, hs, image_image]
    simp only [image_comp]
  · show (fun c => (h : S ≃ₜ S) '' c) '' M'.curves = _
    rw [hc', image_insert_eq, image_sdiff hinj, image_singleton]
    simp only [image_comp]
    rfl
  · show (h : S ≃ₜ S) '' M'.points = _
    rw [hp', image_insert_eq, image_sdiff (h : S ≃ₜ S).injective]
    rfl
  · show (fun A => (h : S ≃ₜ S) '' A) '' M'.seams =
      ((fun A => (h : S ≃ₜ S) '' A) '' M.seams \ seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' M.seams)
        (((h : S ≃ₜ S) ∘ φ) '' Planar.openHoledDisc 4 Planar.fourHoles)) ∪ _
    rw [hs', image_union, image_sdiff hinj, image_comp (h : S ≃ₜ S) φ, seamsIn_image,
      image_image]
    simp only [image_comp]

/-- The homeomorphisms of the group are among those fixing the boundary. -/
theorem homeoGroup_le_fixing :
    homeoGroup X.orientation (∅ : Set S) ≤ Homeomorph.fixing (I.boundary S) :=
  fun _ h => h.2.1

/-- Images of isotopic markings are isotopic. -/
theorem isotopic_imageMarking (h : homeoGroup X.orientation (∅ : Set S)) {M N : Marking X}
    (hMN : M ≈ N) : imageMarking h M ≈ imageMarking h N := by
  obtain ⟨g, hg, hi⟩ := hMN
  let h' : Homeomorph.fixing (I.boundary S) := ⟨h, homeoGroup_le_fixing h.2⟩
  refine ⟨h' * g * h'⁻¹, Subgroup.Normal.conj_mem inferInstance g hg h', ?_⟩
  have h2 := ((isImage_imageMarking h M).symm.trans hi).trans (isImage_imageMarking h N)
  simpa [mul_assoc, h'] using h2

/-- The map induced by a homeomorphism on markings up to isotopy. -/
def markingClassImage (h : homeoGroup X.orientation (∅ : Set S)) :
    MarkingClass X → MarkingClass X :=
  Quotient.map (imageMarking h) fun _ _ hMN => isotopic_imageMarking h hMN

/-- The induced map of the class of a marking is the class of its image. -/
theorem markingClassImage_toClass (h : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) :
    markingClassImage h M.toClass = (imageMarking h M).toClass :=
  rfl

/-- The map induced by a homeomorphism on classes of standard markings. -/
def classImage (h : homeoGroup X.orientation (∅ : Set S)) (a : StandardMarkingClass X) :
    StandardMarkingClass X :=
  ⟨markingClassImage h a.1, by
    obtain ⟨M, hM, hMs⟩ := a.2
    exact ⟨imageMarking h M, by rw [← hM, markingClassImage_toClass],
      isStandard_imageMarking h hMs⟩⟩

/-- The identity acts trivially. -/
theorem classImage_one (a : StandardMarkingClass X) :
    classImage (1 : homeoGroup X.orientation (∅ : Set S)) a = a := by
  refine Subtype.ext ?_
  obtain ⟨M, hM, -⟩ := a.2
  show markingClassImage _ a.1 = a.1
  rw [← hM, markingClassImage_toClass, imageMarking_one]

/-- The action composes. -/
theorem classImage_mul (h k : homeoGroup X.orientation (∅ : Set S))
    (a : StandardMarkingClass X) : classImage (h * k) a = classImage h (classImage k a) := by
  refine Subtype.ext ?_
  obtain ⟨M, hM, -⟩ := a.2
  show markingClassImage _ a.1 = markingClassImage h (markingClassImage k a.1)
  rw [← hM, markingClassImage_toClass, imageMarking_mul]
  rfl

/-- The action of a homeomorphism is injective. -/
theorem classImage_injective (h : homeoGroup X.orientation (∅ : Set S)) :
    Function.Injective (classImage (X := X) h) := fun a b e => by
  have h1 := congrArg (classImage h⁻¹) e
  rwa [← classImage_mul, ← classImage_mul, inv_mul_cancel, classImage_one, classImage_one] at h1

variable [T2Space S]

/-- The action carries edges of the graph of moves to edges. -/
theorem adj_classImage (h : homeoGroup X.orientation (∅ : Set S))
    {a b : StandardMarkingClass X} (hab : (planarMoveGraph X).Adj a b) :
    (planarMoveGraph X).Adj (classImage h a) (classImage h b) := by
  obtain ⟨hne, hab⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨(classImage_injective h).ne hne, ?_⟩
  refine Or.imp ?_ ?_ hab <;>
  · rintro ⟨M, M', hM, hM', hmv⟩
    refine ⟨imageMarking h M, imageMarking h M', ?_, ?_, ?_⟩
    · show _ = markingClassImage h _
      rw [← hM]
      rfl
    · show _ = markingClassImage h _
      rw [← hM']
      rfl
    · rcases hmv with hmv | hmv | hmv
      · exact Or.inl (isTwistMove_imageMarking h hmv)
      · exact Or.inr (Or.inl (isBraidingMove_imageMarking h hmv))
      · exact Or.inr (Or.inr (isFusionMove_imageMarking h hmv))

/-- The automorphism of the graph of moves given by a homeomorphism, as a map of graphs. -/
def graphMap (h : homeoGroup X.orientation (∅ : Set S)) :
    planarMoveGraph X →g planarMoveGraph X :=
  ⟨classImage h, fun hab => adj_classImage h hab⟩

/-- Classes joined by moves have images joined by moves. -/
theorem reachable_classImage (h : homeoGroup X.orientation (∅ : Set S))
    {a b : StandardMarkingClass X} (hab : (planarMoveGraph X).Reachable a b) :
    (planarMoveGraph X).Reachable (classImage h a) (classImage h b) :=
  hab.map (graphMap h)

/-- A twist about a curve of a marking, or about a curve parallel to the boundary, moves the
class of the marking at most one step. -/
theorem eq_or_adj_of_isLeftDehnTwist {a : StandardMarkingClass X} {M : Marking X}
    (hM : M.toClass = a.1) {c : Set S}
    (hc : c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d)
    {t : homeoGroup X.orientation (∅ : Set S)}
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t)) :
    classImage t a = a ∨ (planarMoveGraph X).Adj a (classImage t a) := by
  by_cases e : classImage t a = a
  · exact Or.inl e
  refine Or.inr ((SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm e, Or.inl
    ⟨M, imageMarking t M, hM, ?_, Or.inl ⟨c, t, hc, ht, isImage_imageMarking t M⟩⟩⟩)
  show _ = markingClassImage t a.1
  rw [← hM]
  rfl

/-- If a marking containing the curve of a twist is joined to a class, the twist moves that class
within its component: go to the marking, twist, and come back by the twisted path. -/
theorem reachable_classImage_of_isLeftDehnTwist {a b : StandardMarkingClass X}
    (hab : (planarMoveGraph X).Reachable a b) {M : Marking X} (hM : M.toClass = b.1) {c : Set S}
    (hc : c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d)
    {t : homeoGroup X.orientation (∅ : Set S)}
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t)) :
    (planarMoveGraph X).Reachable a (classImage t a) := by
  have hb : (planarMoveGraph X).Reachable b (classImage t b) := by
    rcases eq_or_adj_of_isLeftDehnTwist hM hc ht with e | hadj
    · rw [e]
    · exact hadj.reachable
  exact (hab.trans hb).trans (reachable_classImage t hab.symm)

end BordismPresentation
