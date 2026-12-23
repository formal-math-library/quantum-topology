import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.Framed.Bordism.Sanity
import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.DisjointUnion.Sanity
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.ElbowEnds
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.FrameDet

/-!
# Tests for the standard framed points and the empty manifold

The two standard points have one point each and opposite orientations, and every framed point
is of the class of exactly one of them. Their union in one order bounds the elbow and in the other
the reversed elbow; each has endomorphisms that differ in the framing alone. A union with the empty
manifold keeps the points and their framings.
-/

namespace CobordismLow.ExamplesSanity

open Set Filter Topology

noncomputable section

/-- The standard positive point is one point with a basis in the standard orientation. -/
theorem positive_orientation :
    FramedPoints.positive.carrier = {0} ∧ 0 < frameDet (FramedPoints.positive.frame 0) := by
  simp [FramedPoints.positive, FramedPoints.singleton, frameDet]

/-- The standard negative point is one point with a basis in the opposite orientation. -/
theorem negative_orientation :
    FramedPoints.negative.carrier = {0} ∧ frameDet (FramedPoints.negative.frame 0) < 0 := by
  simp [FramedPoints.negative, FramedPoints.singleton, frameDet]

/-- On both thickenings the leading vector is the height direction, and the second vectors are
opposite. -/
theorem sheet_frames :
    FramedPoints.positive.sheet.frame (0, (0, 0)) 0 = (1, (0, 0)) ∧
      FramedPoints.negative.sheet.frame (0, (0, 0)) 0 = (1, (0, 0)) ∧
      FramedPoints.positive.sheet.frame (0, (0, 0)) 1 = (0, (1, 0)) ∧
      FramedPoints.negative.sheet.frame (0, (0, 0)) 1 = (0, (-1, 0)) := by
  simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton]

/-- The basis that leads with the time direction, followed by the downward height direction, is
that of the positive point up to a path of bases. -/
theorem exists_path_time_first : ∃ γ : ℝ → Fin 2 → ℝ × ℝ, Continuous γ ∧
    (∀ τ, LinearIndependent ℝ (γ τ)) ∧ γ 0 = FramedPoints.positive.frame 0 ∧
      γ 1 = ![(0, 1), (-1, 0)] := by
  obtain ⟨γ, hc, hd, h0, h1⟩ := BordismSanity.exists_path_standard
    (v := ![((0 : ℝ), (1 : ℝ)), (-1, 0)]) (by norm_num [frameDet])
  exact ⟨γ, hc, fun τ ↦ BordismSanity.linearIndependent_of_det_ne_zero (hd τ).ne',
    h0.trans (by simp [FramedPoints.positive, FramedPoints.singleton]), h1⟩

/-- The standard points differ. -/
theorem positive_ne_negative : FramedPoints.positive ≠ FramedPoints.negative := fun h ↦ by
  have h1 := positive_orientation.2
  rw [h] at h1
  exact lt_asymm h1 negative_orientation.2

/-- A positive point followed by a negative one is the source of the elbow, which joins them to
the empty manifold. -/
theorem disjUnion_eq_elbowSource :
    FramedPoints.positive.disjUnion FramedPoints.negative = Models.elbowSource :=
  positive_disjUnion_negative_eq

/-- The empty manifold adds no point to a union on either side. -/
theorem card_disjUnion_empty (X : FramedPoints) :
    (X.disjUnion FramedPoints.empty).carrier.card = X.carrier.card ∧
      (FramedPoints.empty.disjUnion X).carrier.card = X.carrier.card := by
  simp [FramedPoints.disjUnion, FramedPoints.empty]

/-- Every framed point is of the class of exactly one standard point: its basis is joined by a path
of bases to that of exactly one of the two. -/
theorem existsUnique_class (X : FramedPoints) {x : Ambient} (hx : x ∈ X.carrier) :
    ∃! P : FramedPoints, (P = FramedPoints.positive ∨ P = FramedPoints.negative) ∧
      ∃ γ : ℝ → Fin 2 → ℝ × ℝ, Continuous γ ∧ (∀ τ, LinearIndependent ℝ (γ τ)) ∧
        γ 0 = P.frame 0 ∧ γ 1 = X.frame x := by
  have key : ∀ γ δ : ℝ → Fin 2 → ℝ × ℝ, Continuous γ → Continuous δ →
      (∀ τ, LinearIndependent ℝ (γ τ)) → (∀ τ, LinearIndependent ℝ (δ τ)) → γ 1 = δ 1 →
      γ 0 = FramedPoints.positive.frame 0 → δ 0 = FramedPoints.negative.frame 0 → False := by
    intro γ δ hγ hδ lγ lδ h1 hp hn
    obtain ⟨t, ht⟩ := BordismSanity.no_path_positive_negative
      (fun τ ↦ if τ ≤ 1 / 2 then γ (2 * τ) else δ (2 - 2 * τ))
      (Continuous.if_le (hγ.comp (by fun_prop)) (hδ.comp (by fun_prop)) continuous_id
        continuous_const fun τ hτ ↦ by rw [show τ = 1 / 2 from hτ]; norm_num [h1])
      (by norm_num [hp]) (by norm_num [hn])
    refine ht ?_
    show LinearIndependent ℝ (if t ≤ 1 / 2 then γ (2 * t) else δ (2 - 2 * t))
    split_ifs
    exacts [lγ _, lδ _]
  obtain ⟨γ, hγ, lγ, h1, h0⟩ := BordismSanity.exists_path_positive_or_negative X hx
  rcases h0 with h0 | h0
  · refine ⟨_, ⟨.inl rfl, γ, hγ, lγ, h0, h1⟩, ?_⟩
    rintro P ⟨rfl | rfl, δ, hδ, lδ, d0, d1⟩
    exacts [rfl, (key γ δ hγ hδ lγ lδ (h1.trans d1.symm) h0 d0).elim]
  · refine ⟨_, ⟨.inr rfl, γ, hγ, lγ, h0, h1⟩, ?_⟩
    rintro P ⟨rfl | rfl, δ, hδ, lδ, d0, d1⟩
    exacts [(key δ γ hδ hγ lδ lγ (d1.trans h1.symm) d0 h0).elim, rfl]

/-- A positive and a negative point together bound an elbow: there is a framed bordism from
their union to the empty manifold. -/
theorem exists_evaluation : Nonempty
    (FramedBordism (FramedPoints.positive.disjUnion FramedPoints.negative) FramedPoints.empty) :=
  ⟨disjUnion_eq_elbowSource ▸ Models.elbow⟩

/-- The elbow run backwards starts at the empty manifold and ends at a negative point followed by
a positive one. -/
theorem exists_coevaluation : Nonempty
    (FramedBordism FramedPoints.empty (FramedPoints.negative.disjUnion FramedPoints.positive)) := by
  exact ⟨negative_disjUnion_positive_eq.symm ▸ Models.reflectPoints_empty ▸
    Models.reflect Models.elbow⟩

/-- Each standard point has endomorphisms with the same points and different framings, such as
the strand with a turn and the straight one. -/
theorem exists_twists :
    (∃ M N : FramedBordism FramedPoints.positive FramedPoints.positive,
      M.toSurface.carrier = N.toSurface.carrier ∧ M ≠ N) ∧
    ∃ M N : FramedBordism FramedPoints.negative FramedPoints.negative,
      M.toSurface.carrier = N.toSurface.carrier ∧ M ≠ N :=
  ⟨⟨Models.twist 1, Models.twist 0, BordismSanity.twist_ne.1,
      fun h ↦ BordismSanity.twist_ne.2 (by rw [h])⟩, BordismSanity.exists_negative_twists⟩

/-- The empty manifold is the only one without points. -/
theorem eq_empty_of_no_points (X : FramedPoints) (h : ∀ x, x ∉ X.carrier) :
    X = FramedPoints.empty :=
  FramedPoints.ext (Finset.ext fun x ↦ iff_of_false (h x) (Finset.notMem_empty x))
    (funext fun x ↦ X.frame_eq_zero x (h x))

/-- A union with the empty manifold on either side keeps the points and their framings. -/
theorem disjUnion_empty_keeps (X : FramedPoints) (u : Ambient) :
    ((pointTag 0 u ∈ (X.disjUnion FramedPoints.empty).carrier ↔ u ∈ X.carrier) ∧
      (X.disjUnion FramedPoints.empty).frame (pointTag 0 u) = X.frame u) ∧
    (pointTag 1 u ∈ (FramedPoints.empty.disjUnion X).carrier ↔ u ∈ X.carrier) ∧
      (FramedPoints.empty.disjUnion X).frame (pointTag 1 u) = X.frame u :=
  ⟨⟨DisjointUnionSanity.mem_disjUnion_left u, DisjointUnionSanity.frame_disjUnion_left u⟩,
    DisjointUnionSanity.mem_disjUnion_right u, DisjointUnionSanity.frame_disjUnion_right u⟩

/-- The thickening of the empty manifold is empty, and the elbow ends there. -/
theorem empty_sheet : FramedPoints.empty.sheet.carrier = ∅ ∧
    ∀ q : SurfaceSpace, 5 / 2 < q.2.1 → q ∉ Models.elbow.toSurface.carrier :=
  ⟨by ext q; simp [FramedPoints.sheet, FramedPoints.empty],
    fun _ hq h ↦ (Models.le_of_mem_elbowSurface h).not_gt hq⟩

/-- The empty manifold is not a point. -/
theorem empty_ne_positive : FramedPoints.empty ≠ FramedPoints.positive := fun h ↦ by
  have := congrArg FramedPoints.carrier h
  simp [FramedPoints.empty, positive_orientation.1] at this

end

end CobordismLow.ExamplesSanity
