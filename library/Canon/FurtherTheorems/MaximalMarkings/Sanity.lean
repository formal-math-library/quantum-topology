/-
Tests for the maximal markings and the moves between them.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.FurtherTheory.GraphMarking.BoundaryIsotopy
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherTheory.GraphMarking.OfCharts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AnnulusPair
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.FourHoles
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StraightStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.WithoutCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.ClosedSphere
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CutClass
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CyclicOrder
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.DrawnSides
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.SMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.Subdivision
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.FurtherTheorems.MaximalMarkings
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.BTarget
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.FTarget
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.FourHoles
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.FusionMove
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.Moves
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Tests for the moves between maximal markings

* Which markings are maximal is seen from their pieces.  A disc with `k` holes has a maximal marking
  without cuts exactly when `k ≤ 2`, and pants decompositions carry maximal markings.
* Isotopies that fix the marked points give the same classes as those that fix the boundary.
* Along a move the number of cuts changes by at most one.
* A maximal marking is a subdivision of itself, the distinguished edges of a subdivision are free,
  and the cuts of a marking are among those of its subdivisions.
* On a pair of pants Z-moves change the distinguished edge, an F-move removes the circle around the
  last hole, and a B-move does what the other two cannot.  In a sphere with four holes an A-move
  exchanges two cuts which no homeomorphism fixing the boundary matches.  It is an F-move followed
  by the inverse of another one, up to Z-moves.
* The S-move exchanges meridian and longitude of the torus with one hole, which no Z-, F- or A-move
  does, and in homology it fulfils the source's relation with the twist about the cut.
* Homeomorphisms carry moves to moves.
* An A-move is a path of two generalised F-moves.  The A-, B- and S-moves are those of markings with
  any distinguished edges, so the choice of these edges is harmless.
-/

namespace FurtherTheorems.MaximalMarkings.Sanity

open scoped Manifold ContDiff Topology
open Metric Set Surface Surface.Planar
open BordismPresentation.OneHoledTorus (Body torusClass)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {n : ℕ}

/-! ### Maximal markings -/

/-- Property. To be maximal depends only on the class of a marking. -/
theorem exists_eq_mk_iff (M : FurtherTheory.Marking X) :
    (∃ a : MaximalMarkingClass X, a.toMarkingClass = ⟦M⟧) ↔
      ∀ U : Set S, IsCutComponent I M.curves U → ∃ n ≤ 3, IsOfType U 0 0 n := by
  refine ⟨?_, fun h => ⟨⟨_, M, rfl, h⟩, rfl⟩⟩
  rintro ⟨⟨_, N, rfl, hN⟩, e⟩ U hU
  obtain ⟨h, -, hc, -⟩ := Quotient.exact e
  obtain ⟨V, hV, rfl⟩ := exists_piece_of_fixing h (hc ▸ hU)
  obtain ⟨n, hn, hT⟩ := hN V hV
  exact ⟨n, hn, hT.of_homeomorph ((h : S ≃ₜ S).image V)⟩

/-- Property. Two maximal markings are equal already when an isotopy which fixes only the marked
points of the boundary carries one to the other: it may turn the boundary circles in themselves. -/
theorem eq_iff_exists_isotopicThrough {a b : MaximalMarkingClass X} {M N : FurtherTheory.Marking X}
    (ha : a.toMarkingClass = ⟦M⟧) (hb : b.toMarkingClass = ⟦N⟧) :
    a = b ↔ ∃ h : S ≃ₜ S, Homeomorph.IsotopicThrough (Homeomorph.fixing X.markedPoints) h 1 ∧
      M.IsImage h N := by
  rw [← FurtherTheory.Marking.mk_eq_mk_iff, ← ha, ← hb]
  exact Subtype.ext_iff

/-- Value. On a connected surface of genus zero the marking without cuts is maximal exactly when
there are at most three boundary circles. -/
theorem exists_eq_mk_iff_of_curves_eq_empty (hS : IsOfType S 0 n 0) (M : FurtherTheory.Marking X)
    (hM : M.curves = ∅) : (∃ a : MaximalMarkingClass X, a.toMarkingClass = ⟦M⟧) ↔ n ≤ 3 := by
  simp only [exists_eq_mk_iff, hM, isCutComponent_empty_iff X hS, forall_eq]
  exact ⟨fun ⟨k, hk, hT⟩ => ((isOfType_interior X hS).type_unique hT).2.2 ▸ hk,
    fun hn => ⟨n, hn, isOfType_interior X hS⟩⟩

/-- Example and non-example. A disc with `k` holes has a maximal marking without cuts exactly when
`k ≤ 2`. -/
theorem exists_holedSphere_iff : ∀ (k : ℕ) [NeZero k],
    (∃ (a : MaximalMarkingClass (BordismPresentation.HoledSphere.eSurface k))
      (M : FurtherTheory.Marking (BordismPresentation.HoledSphere.eSurface k)),
      a.toMarkingClass = ⟦M⟧ ∧ M.curves = ∅) ↔ k ≤ 2 := by
  intro k _
  have hS := BordismPresentation.HoledSphere.isOfType k
  constructor
  · rintro ⟨a, M, ha, hM⟩
    have := (exists_eq_mk_iff_of_curves_eq_empty hS M hM).1 ⟨a, ha⟩
    omega
  · intro hk
    obtain ⟨M, hM, -⟩ := exists_holedSphere k
    obtain ⟨a, ha⟩ := (exists_eq_mk_iff_of_curves_eq_empty hS M hM).2 (by omega)
    exact ⟨a, M, ha, hM⟩

/-- Link. The curves of a standard pants decomposition are the cuts of a maximal marking, whose
pieces are trinions. -/
theorem exists_of_isStandard (A : Surface.Marking X) (hA : A.IsStandard) :
    ∃ (a : MaximalMarkingClass X) (M : FurtherTheory.Marking X), a.toMarkingClass = ⟦M⟧ ∧
      M.curves = A.curves ∧ ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3 := by
  obtain ⟨M, hM, -⟩ := FurtherTheory.Marking.exists_of_isStandard A hA
  obtain ⟨G, D, hG⟩ := FurtherTheory.Marking.exists_isStandardGraph_pants
  have h : ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hM] at hx ⊢
    obtain ⟨φ, ⟨hφ, -⟩, hxφ⟩ := hA x hx
    obtain ⟨y, hy, hU⟩ := hφ.2.2.1
    rw [← connectedComponentIn_eq (hU ▸ hxφ), ← hU]
    have hT := FurtherTheory.Marking.isOfType_image two_pos (fun z hz => (hG.1 z hz).2) hG.2.1 hφ
    rwa [pantsHoles, Finset.card_pair (by norm_num)] at hT
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff M).2 fun U hU => ⟨3, le_rfl, h U hU⟩
  exact ⟨a, M, ha, hM, h⟩

/-- Example. The torus with one hole has a maximal marking with one cut. -/
theorem exists_oneHoledTorus :
    ∃ (a : MaximalMarkingClass BordismPresentation.OneHoledTorus.eSurface)
      (M : FurtherTheory.Marking BordismPresentation.OneHoledTorus.eSurface),
      a.toMarkingClass = ⟦M⟧ ∧ M.curves = {BordismPresentation.OneHoledTorus.curve} := by
  obtain ⟨a, M, ha, hM, -⟩ := exists_of_isStandard BordismPresentation.OneHoledTorus.marking
    BordismPresentation.OneHoledTorus.isStandard_marking
  exact ⟨a, M, ha, hM⟩

/-! ### The number of cuts -/

/-- Isotopic markings have equally many cuts. -/
theorem ncard_curves_eq {M N : FurtherTheory.Marking X}
    (h : (⟦M⟧ : FurtherTheory.MarkingClass X) = ⟦N⟧) : M.curves.ncard = N.curves.ncard := by
  obtain ⟨h, -, hc, -⟩ := Quotient.exact h
  rw [hc, ncard_image_of_injective _ (image_injective.2 (h : S ≃ₜ S).injective)]

/-- The cuts of a marking are those outside a set and those inside it. -/
theorem ncard_curves (M : FurtherTheory.Marking X) (U : Set S) : M.curves.ncard =
    {c ∈ M.curves | ¬ c ⊆ U}.ncard + {c ∈ M.curves | c ⊆ U}.ncard := by
  rw [← ncard_union_eq (disjoint_left.2 fun c h h' => h.2 h'.2)
    (M.finite_curves.subset fun c h => h.1) (M.finite_curves.subset fun c h => h.1)]
  congr 1
  ext c
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- An F-move removes exactly one cut. -/
theorem ncard_curves_of_isFMove {M M' : FurtherTheory.Marking X} (h : IsFMove M M') :
    M.curves.ncard = M'.curves.ncard + 1 := by
  obtain ⟨U, c, hU, hc, hc'⟩ : ∃ (U : Set S) (c : Set S),
      FurtherTheory.Marking.AgreeOutside U M M' ∧ {d ∈ M.curves | d ⊆ U} = {c} ∧
        {d ∈ M'.curves | d ⊆ U} = ∅ := by
    rcases h with ⟨R, a, b, r, φ, -, hU, hM, hM'⟩ | ⟨U, c, -, h⟩
    · exact ⟨_, _, hU, hM.2.2.2.1.trans image_singleton, hM'.2.2.2.1.trans (image_empty _)⟩
    · exact ⟨U, c, h⟩
  rw [ncard_curves M U, ncard_curves M' U, hU.2.2.1, hc, hc', ncard_singleton, ncard_empty]

/-- The A-, B- and S-moves keep the number of cuts. -/
theorem ncard_curves_eq_of_move [FiniteDimensional ℝ E] [T2Space S]
    {M M' : FurtherTheory.Marking X} (h : IsAMove M M' ∨ IsBMove M M' ∨ IsSMove M M') :
    M.curves.ncard = M'.curves.ncard := by
  rcases h with ⟨φ, hU, hM, hM'⟩ | ⟨φ, hU, hM, hM'⟩ | ⟨c, -, φ, -, -, -, s, t, -, -, hc, -⟩
  · rw [ncard_curves M _, ncard_curves M' _, hU.2.2.1, hM.2.2.2.1, hM'.2.2.2.1, image_singleton,
      image_singleton, ncard_singleton, ncard_singleton]
  · have h : φ ∘ halfTwist '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles := by
      rw [image_comp, halfTwist_image_open]
    rw [ncard_curves M _, ncard_curves M' _, hU.2.2.1, ← h, hM.2.2.2.1, h, hM'.2.2.2.1, image_empty,
      image_empty]
  · rw [hc, ncard_image_of_injective _ (image_injective.2 (Homeomorph.injective _))]

/-- Property. Along a move the number of cuts changes by at most one. -/
theorem ncard_curves_le_of_mem_moves [FiniteDimensional ℝ E] [T2Space S]
    {a b : MaximalMarkingClass X} (h : s(a, b) ∈ moves X) {M N : FurtherTheory.Marking X}
    (hM : ⟦M⟧ = a.toMarkingClass) (hN : ⟦N⟧ = b.toMarkingClass) :
    M.curves.ncard ≤ N.curves.ncard + 1 := by
  obtain ⟨a', b', e, P, Q, h, hP, hQ⟩ : ∃ a' b' : MaximalMarkingClass X, s(a, b) = s(a', b') ∧
      Relation.Map (fun M M' : FurtherTheory.Marking X => IsZMove M M' ∨ IsFMove M M' ∨
        IsAMove M M' ∨ IsBMove M M' ∨ IsSMove M M') (⟦·⟧) (⟦·⟧) a'.1 b'.1 := by
    rcases h with ⟨a', b', e, P, Q, h, he⟩ | ⟨a', b', e, P, Q, h, he⟩
    · exact ⟨a', b', e, P, Q, by tauto, he⟩
    · exact ⟨a', b', e, P, Q, by tauto, he⟩
  have key : P.curves.ncard ≤ Q.curves.ncard + 1 ∧ Q.curves.ncard ≤ P.curves.ncard + 1 := by
    rcases h with h | h | h
    · rw [h.1]
      omega
    · have := ncard_curves_of_isFMove h
      omega
    · have := ncard_curves_eq_of_move h
      omega
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ncard_curves_eq (hM.trans hP.symm), ncard_curves_eq (hN.trans hQ.symm)]
    exact key.1
  · rw [ncard_curves_eq (hM.trans hQ.symm), ncard_curves_eq (hN.trans hP.symm)]
    exact key.2

/-! ### Subdivisions -/

/-- Property. A maximal marking is a subdivision of itself. -/
theorem mem_subdivisions_self (a : MaximalMarkingClass X) : a ∈ subdivisions a.toMarkingClass :=
  .refl

/-- Example. An annulus has two maximal markings without cuts, with different distinguished edges.
A Z-move joins them, and they are subdivisions of each other. -/
theorem exists_annulus (hS : IsOfType S 0 2 0) :
    ∃ (a b : MaximalMarkingClass X) (M N : FurtherTheory.Marking X), a ≠ b ∧
      a.toMarkingClass = ⟦M⟧ ∧ b.toMarkingClass = ⟦N⟧ ∧ M.curves = ∅ ∧ N.curves = ∅ ∧
        s(a, b) ∈ cutMoves X ∧ a ∈ subdivisions ⟦N⟧ ∧ b ∈ subdivisions ⟦M⟧ := by
  obtain ⟨M, M', A, B, hM, hM', he, he', hd, hd', hAB, hne⟩ := exists_annulus_pair X hS
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff_of_curves_eq_empty hS M hM).2 (by norm_num)
  obtain ⟨b, hb⟩ := (exists_eq_mk_iff_of_curves_eq_empty hS M' hM').2 (by norm_num)
  have hp : ∀ N : FurtherTheory.Marking X, N.curves = ∅ → N.points = ∅ := fun N hN =>
    subset_empty_iff.1 (N.points_subset.trans (by simp [hN]))
  have hz : IsZMove M M' := ⟨hM.trans hM'.symm, (hp M hM).trans (hp M' hM').symm, he.trans he'.symm,
    A, hd ▸ rfl, B, fun h => hAB (hd.subset h).symm, by simp [hd, hd']⟩
  have hz' : IsZMove M' M := ⟨hM'.trans hM.symm, (hp M' hM').trans (hp M hM).symm,
    he'.trans he.symm, B, hd' ▸ rfl, A, fun h => hAB (hd'.subset h), by simp [hd, hd']⟩
  exact ⟨a, b, M, M', fun h => hne (ha.symm.trans (h ▸ hb)), ha, hb, hM, hM',
    ⟨a, b, rfl, M, M', .inl hz, ha.symm, hb.symm⟩, .single ⟨M, M', .inr hz, ha.symm, rfl⟩,
    .single ⟨M', M, .inr hz', hb.symm, rfl⟩⟩

/-- Example. On a pair of pants an F-move leads from a maximal marking with one cut to one without
cuts, so that the first is a subdivision of the second. -/
theorem exists_subdivision (hS : IsOfType S 0 3 0) :
    ∃ (a b : MaximalMarkingClass X) (M M' : FurtherTheory.Marking X), a.toMarkingClass = ⟦M⟧ ∧
      b.toMarkingClass = ⟦M'⟧ ∧ M.curves.ncard = 1 ∧ M'.curves = ∅ ∧ s(a, b) ∈ cutMoves X ∧
        a ∈ subdivisions ⟦M'⟧ := by
  obtain ⟨φ, hφ, -, hint⟩ := exists_pantsChart X hS
  obtain ⟨M, M', ⟨hM, hM'⟩, hc, hc', h⟩ := Witnesses.exists_isFMove hφ hint
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff M).2 fun U => Witnesses.exists_isOfType_of_isMaximal hM
  obtain ⟨b, hb⟩ := (exists_eq_mk_iff M').2 fun U => Witnesses.exists_isOfType_of_isMaximal hM'
  exact ⟨a, b, M, M', ha, hb, by rw [hc, ncard_singleton], hc'.curves,
    ⟨a, b, rfl, M, M', .inr (.inl h), ha.symm, hb.symm⟩, .single ⟨M, M', .inl h, ha.symm, rfl⟩⟩

/-- Example. An F-move removes the cut which divides a closed sphere into two discs. -/
theorem exists_subdivision_sphere (hS : IsOfType S 0 0 0) :
    ∃ (a b : MaximalMarkingClass X) (M M' : FurtherTheory.Marking X), a.toMarkingClass = ⟦M⟧ ∧
      b.toMarkingClass = ⟦M'⟧ ∧ M.curves.ncard = 1 ∧ M'.curves = ∅ ∧ s(a, b) ∈ cutMoves X ∧
        a ∈ subdivisions ⟦M'⟧ := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  obtain ⟨M, hM, hU⟩ := exists_marking_sphere X hS
  obtain ⟨M', hM', -⟩ := FurtherTheory.Marking.exists_curves_eq_empty X hS
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff M).2 fun U h => by
    obtain ⟨φ, hφ, rfl⟩ := hU U h
    exact ⟨1, by norm_num, FurtherTheory.Marking.isOfType_image one_pos (by simp) (by simp) hφ⟩
  obtain ⟨b, hb⟩ := (exists_eq_mk_iff_of_curves_eq_empty hS M' hM').2 (by norm_num)
  have h : IsFMove M M' := by
    obtain ⟨c, hc⟩ := ncard_eq_one.1 hM
    have hI : IsCutComponent I ∅ (univ : Set S) := (isCutComponent_empty_iff X hS).2 <| by
      rw [← ModelWithCorners.compl_boundary, (boundary_eq_empty_iff I X.finrank_eq_two).2
        fun x => hS.isPlanarAt_of_closed x, compl_empty]
    have he : ∀ (N : FurtherTheory.Marking X) G, G ⊆ N.edges → G \ seamsIn G univ = ∅ :=
      fun N G hG => sdiff_eq_empty.2 fun A hA => ⟨hA, (N.edge_meets A (hG hA)).mono
        (inter_subset_inter_right A (subset_univ _))⟩
    exact .inr ⟨univ, c, hS.of_homeomorph (Homeomorph.Set.univ S).symm, ⟨⟨∅, empty_subset _, hI⟩,
      ⟨∅, empty_subset _, hI⟩, by simp, by simp,
      (he M _ Subset.rfl).trans (he M' _ Subset.rfl).symm,
      (he M _ M.distinguished_subset).trans (he M' _ M'.distinguished_subset).symm⟩,
      by simp [hc], by simp [hM']⟩
  exact ⟨a, b, M, M', ha, hb, hM, hM', ⟨a, b, rfl, M, M', .inr (.inl h), ha.symm, hb.symm⟩,
    .single ⟨M, M', .inl h, ha.symm, rfl⟩⟩

/-- F- and Z-moves create no cuts. -/
theorem curves_subset {M M' : FurtherTheory.Marking X} (h : IsFMove M M' ∨ IsZMove M M') :
    M'.curves ⊆ M.curves := by
  rcases h with h | h
  · obtain ⟨U, hU, hc⟩ : ∃ U : Set S, FurtherTheory.Marking.AgreeOutside U M M' ∧
        {d ∈ M'.curves | d ⊆ U} = ∅ := by
      rcases h with ⟨R, a, b, r, φ, -, hU, -, hM'⟩ | ⟨U, c, -, hU, -, hc⟩
      exacts [⟨_, hU, hM'.2.2.2.1.trans (image_empty _)⟩, ⟨U, hU, hc⟩]
    exact fun c hcM => (hU.2.2.1.symm.subset ⟨hcM, fun h => (hc.subset ⟨hcM, h⟩).elim⟩).1
  · exact h.1.symm.subset

/-- Property. The cuts of a marking are, up to isotopy, among those of its subdivisions. -/
theorem exists_image_mem_curves {M N : FurtherTheory.Marking X} {a : MaximalMarkingClass X}
    (ha : a ∈ subdivisions ⟦M⟧) (hN : a.toMarkingClass = ⟦N⟧) :
    ∃ h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)),
      ∀ c ∈ M.curves, (h : S ≃ₜ S) '' c ∈ N.curves := by
  have key : ∀ {x y : FurtherTheory.MarkingClass X}, Relation.ReflTransGen
      (Relation.Map (fun M M' : FurtherTheory.Marking X => IsFMove M M' ∨ IsZMove M M')
        (⟦·⟧) (⟦·⟧)) x y → ∀ {M N : FurtherTheory.Marking X}, ⟦M⟧ = y → ⟦N⟧ = x →
          ∃ h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)),
            ∀ c ∈ M.curves, (h : S ≃ₜ S) '' c ∈ N.curves := by
    intro x y h
    induction h with
    | refl =>
      intro M N hM hN
      obtain ⟨h, hh, hc, -⟩ := Quotient.exact (hM.trans hN.symm)
      exact ⟨h, hh, fun c hcM => hc ▸ mem_image_of_mem _ hcM⟩
    | tail _ h ih =>
      intro M N hM hN
      obtain ⟨P, Q, h, hP, hQ⟩ := h
      obtain ⟨k, hk, hc, -⟩ := Quotient.exact (hM.trans hQ.symm)
      obtain ⟨l, hl, hlc⟩ := ih hP hN
      refine ⟨l * k, mul_mem hl hk, fun c hcM => ?_⟩
      have := hlc _ (curves_subset h (hc ▸ mem_image_of_mem _ hcM))
      rwa [← image_comp] at this
  exact key ha rfl hN.symm

/-- Property. A subdivision of a marking has at least as many cuts. -/
theorem ncard_curves_le_of_mem_subdivisions {M N : FurtherTheory.Marking X}
    {a : MaximalMarkingClass X} (ha : a ∈ subdivisions ⟦M⟧) (hN : a.toMarkingClass = ⟦N⟧) :
    M.curves.ncard ≤ N.curves.ncard := by
  obtain ⟨h, -, hc⟩ := exists_image_mem_curves ha hN
  exact ncard_le_ncard_of_injOn (fun c => (h : S ≃ₜ S) '' c) hc
    (image_injective.2 (h : S ≃ₜ S).injective).injOn N.finite_curves

/-! ### The Z-, F-, A- and B-moves -/

/-- Property. Only Z-moves join maximal markings without cuts, apart from B-moves. -/
theorem exists_isZMove {a b : MaximalMarkingClass X} {M N : FurtherTheory.Marking X}
    (ha : a.toMarkingClass = ⟦M⟧) (hb : b.toMarkingClass = ⟦N⟧) (hM : M.curves = ∅)
    (h : s(a, b) ∈ cutMoves X) (hN : N.curves = ∅) :
    ∃ P Q : FurtherTheory.Marking X, IsZMove P Q ∧ (M ≈ P ∧ N ≈ Q ∨ M ≈ Q ∧ N ≈ P) := by
  obtain ⟨a', b', e, P, Q, h, hP, hQ⟩ := h
  have key : ∀ {K L : FurtherTheory.Marking X}, L.curves = ∅ →
      (⟦L⟧ : FurtherTheory.MarkingClass X) = ⟦K⟧ → K.curves.ncard = 0 := fun hL e => by
    rw [← ncard_curves_eq e, hL, ncard_empty]
  have hPQ : (M ≈ P ∧ N ≈ Q ∨ M ≈ Q ∧ N ≈ P) ∧ P.curves.ncard = 0 := by
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e₁ := ha.symm.trans hP.symm
      exact ⟨Or.inl ⟨Quotient.exact e₁, Quotient.exact (hb.symm.trans hQ.symm)⟩, key hM e₁⟩
    · have e₁ := hb.symm.trans hP.symm
      exact ⟨Or.inr ⟨Quotient.exact (ha.symm.trans hQ.symm), Quotient.exact e₁⟩, key hN e₁⟩
  rcases h with h | h | ⟨φ, -, hφ, -⟩
  · exact ⟨P, Q, h, hPQ.1⟩
  · have := ncard_curves_of_isFMove h
    omega
  · have hc := (ncard_eq_zero P.finite_curves).1 hPQ.2
    exact absurd (hφ.2.2.2.1.symm.subset (mem_image_of_mem _ rfl)).1 (hc ▸ notMem_empty _)

/-- Example and non-example. On a pair of pants three maximal markings without cuts, one for each
choice of the distinguished edge, are joined to each other by Z-moves, but none to itself. -/
theorem exists_zMoves (hS : IsOfType S 0 3 0) : ∃ a : Fin 3 → MaximalMarkingClass X,
    (∀ i, ∃ M : FurtherTheory.Marking X, (a i).toMarkingClass = ⟦M⟧ ∧ M.curves = ∅) ∧
      ∀ i j, s(a i, a j) ∈ cutMoves X ↔ i ≠ j := by
  obtain ⟨φ, hφ, hb, hint⟩ := exists_pantsChart X hS
  let c : Fin 3 → ℂ := ![leftPoint, rightPoint, outerPoint]
  have hc : ∀ i, c i ∈ vertices 2 pantsHoles := fun i => by
    fin_cases i <;> simp [c, PantsModel.vertices_eq]
  have hci : Function.Injective c := fun i j h => by
    have := congrArg Complex.re h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | norm_num [c, leftPoint, rightPoint, outerPoint] at this
  choose M hM hMφ using fun i => exists_isTripod hφ hint (hc i)
  choose a ha using fun i => (exists_eq_mk_iff (M i)).2 fun U =>
    Witnesses.exists_isOfType_of_isMaximal (hM i)
  refine ⟨a, fun i => ⟨M i, ha i, (hMφ i).curves⟩, fun i j => ⟨?_, fun hij => ?_⟩⟩
  · rintro h rfl
    obtain ⟨P, Q, hZ, h⟩ := exists_isZMove (ha i) (ha i) (hMφ i).curves h (hMφ i).curves
    obtain ⟨hP, hQ⟩ : M i ≈ P ∧ M i ≈ Q := h.elim id And.symm
    obtain ⟨-, -, he, A, -, B, hB, hd⟩ := hZ
    have := (hMφ i).distinguished_eq hφ (hb.injOn.mono (FurtherTheory.vertices_subset_holedDisc
      FurtherNotions.LegoGraph.pantsHoles_spec (by norm_num))) (hc i) hP hQ he
    exact hB (this ▸ hd ▸ mem_insert _ _)
  · exact ⟨a i, a j, rfl, M i, M j, Or.inl (Witnesses.isZMove_of_isTripod hφ (hc i) (hc j)
      (hci.ne hij) (hMφ i) (hMφ j)),
      (ha i).symm, (ha j).symm⟩

/-- Example. In a chart which covers a pair of pants, an F-move removes the circle around the last
hole and leads to the standard tripod, whose leg to the outer circle is distinguished. -/
theorem exists_fMove {φ : ℂ → S} (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hint : φ '' openHoledDisc 2 pantsHoles = I.interior S) :
    ∃ (a b : MaximalMarkingClass X) (M M' : FurtherTheory.Marking X), s(a, b) ∈ cutMoves X ∧
      a.toMarkingClass = ⟦M⟧ ∧ b.toMarkingClass = ⟦M'⟧ ∧ M.curves = {φ '' sphere 1 (3 / 4)} ∧
        M'.curves = ∅ ∧
        M'.edges = (fun s => φ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles) ∧
        M'.distinguished = {φ '' segment ℝ (-Complex.I) outerPoint} := by
  obtain ⟨M, M', ⟨hM, hM'⟩, hc, h', h⟩ := Witnesses.exists_isFMove hφ hint
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff M).2 fun U => Witnesses.exists_isOfType_of_isMaximal hM
  obtain ⟨b, hb⟩ := (exists_eq_mk_iff M').2 fun U => Witnesses.exists_isOfType_of_isMaximal hM'
  exact ⟨a, b, M, M', ⟨a, b, rfl, M, M', .inr (.inl h), ha.symm, hb.symm⟩, ha, hb, hc, h'.curves,
    h'.edges, h'.distinguished⟩

/-- Example. On a disc with three holes an A-move joins two maximal markings with one cut each.
The cuts separate the boundary circles in different ways, so no homeomorphism fixing the boundary
matches them. -/
theorem exists_isAMove :
    ∃ (a b : MaximalMarkingClass (BordismPresentation.HoledSphere.eSurface 3))
      (M M' : FurtherTheory.Marking (BordismPresentation.HoledSphere.eSurface 3)),
      a.toMarkingClass = ⟦M⟧ ∧ b.toMarkingClass = ⟦M'⟧ ∧ M.curves.ncard = 1 ∧
        M'.curves.ncard = 1 ∧ IsAMove M M' ∧
          s(a, b) ∈ cutMoves (BordismPresentation.HoledSphere.eSurface 3) ∧
            ∀ h : Homeomorph.fixing ((𝓡∂ 2).boundary (BordismPresentation.HoledSphere.Body 3)),
              (fun c => (h : _ ≃ₜ _) '' c) '' M.curves ≠ M'.curves := by
  obtain ⟨M, M', c, c', hM, hM', hc, hc', h, hne⟩ := Witnesses.exists_isAMove
    (BordismPresentation.HoledSphere.eSurface 3) (BordismPresentation.HoledSphere.isOfType 3)
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff M).2 fun U => Witnesses.exists_isOfType_of_isMaximal hM
  obtain ⟨b, hb⟩ := (exists_eq_mk_iff M').2 fun U => Witnesses.exists_isOfType_of_isMaximal hM'
  exact ⟨a, b, M, M', ha, hb, by rw [hc, ncard_singleton], by rw [hc', ncard_singleton], h,
    ⟨a, b, rfl, M, M', .inr (.inr h), ha.symm, hb.symm⟩, fun g => by simpa [hc, hc'] using hne g⟩

/-- Link. An A-move is an F-move followed by the inverse of another one, with Z-moves before and
after each of them. -/
theorem exists_isFMove_of_isAMove {a b : MaximalMarkingClass X} {M M' : FurtherTheory.Marking X}
    (ha : a.toMarkingClass = ⟦M⟧) (hb : b.toMarkingClass = ⟦M'⟧) (h : IsAMove M M') :
    s(a, b) ∈ cutMoves X ∧ ∃ N L L' N' : FurtherTheory.Marking X,
      Relation.ReflTransGen IsZMove M N ∧ IsFMove N L ∧ Relation.ReflTransGen IsZMove L L' ∧
        IsFMove N' L' ∧ Relation.ReflTransGen IsZMove N' M' :=
  ⟨⟨a, b, rfl, M, M', .inr (.inr h), ha.symm, hb.symm⟩, h.exists_isFMove⟩

/-- Property. Both ends of an A-move are subdivisions of one marking. -/
theorem exists_mem_subdivisions_of_isAMove {a b : MaximalMarkingClass X}
    {M M' : FurtherTheory.Marking X} (ha : a.toMarkingClass = ⟦M⟧) (hb : b.toMarkingClass = ⟦M'⟧)
    (h : IsAMove M M') : ∃ m, a ∈ subdivisions m ∧ b ∈ subdivisions m := by
  obtain ⟨N, L, L', N', h₁, h₂, h₃, h₄, h₅⟩ := h.exists_isFMove
  have key {P Q R : FurtherTheory.Marking X} {c : MaximalMarkingClass X}
      (hc : c.toMarkingClass = ⟦P⟧) (hP : Relation.ReflTransGen IsZMove P Q) (hQ : IsFMove Q R) :
      c ∈ subdivisions ⟦R⟧ := by
    change Relation.ReflTransGen _ c.toMarkingClass _
    rw [hc]
    exact (hP.lift _ fun K K' h => ⟨K, K', .inr h, rfl, rfl⟩).tail ⟨Q, R, .inl hQ, rfl, rfl⟩
  refine ⟨⟦L'⟧, ?_, key hb (symm_of _ h₅) h₄⟩
  exact Relation.ReflTransGen.trans (key ha h₁ h₂)
    (h₃.lift _ fun K K' h => ⟨K, K', .inr h, rfl, rfl⟩)

/-- Property. A B-move of a pair of pants changes the cyclic order in which the edges lead to the
boundary circles.  So no homeomorphism which preserves the orientation and fixes the boundary
matches the edges. -/
theorem image_edges_ne_of_isBMove [FiniteDimensional ℝ E] (hS : IsOfType S 0 3 0)
    {M M' : FurtherTheory.Marking X} (h : IsBMove M M') (hM : M.curves = ∅)
    (k : homeoGroup X.orientation (∅ : Set S)) :
    (fun A => (k : S ≃ₜ S) '' A) '' M.edges ≠ M'.edges := by
  obtain ⟨φ, hU, hφ, hφ'⟩ := h
  have hM' : M'.curves = ∅ := by
    refine eq_empty_of_forall_notMem fun c hc => ?_
    by_cases hcU : c ⊆ φ '' openHoledDisc 2 pantsHoles
    · simpa using hφ'.2.2.2.1.subset ⟨hc, hcU⟩
    · simpa [hM] using hU.2.2.1.superset ⟨hc, hcU⟩
  have hp : M'.points = ∅ := points_eq_empty hM'
  have hχ := hφ'.isPieceChart
  rw [hM', hp, empty_union] at hχ
  have hint := (isCutComponent_empty_iff X hS).1 hχ.2.2.1
  have hall : ∀ N : FurtherTheory.Marking X, N.curves = ∅ →
      ∀ A ∈ N.edges, A ∈ seamsIn N.edges (φ '' openHoledDisc 2 pantsHoles) := fun N hN A hA => by
    refine ⟨hA, ?_⟩
    rw [hint, ← ModelWithCorners.compl_boundary]
    simpa [hN] using N.edge_meets A hA
  refine image_edges_ne hS hM' hχ (fun A hA => ?_) (fun A hA => ?_) k
  · obtain ⟨s, hs, -, rfl, -⟩ := hφ.2.2.2.2 A (by
      rw [image_comp, halfTwist_image_open]
      exact hall M hM A hA)
    exact image_mono hs
  · obtain ⟨s, hs, -, rfl, -⟩ := hφ'.2.2.2.2 A (hall M' hM' A hA)
    exact image_mono hs

/-- Example. On a disc with two holes a B-move joins two maximal markings without cuts, which no Z-,
F- or A-move joins. -/
theorem exists_isBMove :
    ∃ (a b : MaximalMarkingClass (BordismPresentation.HoledSphere.eSurface 2))
      (M M' : FurtherTheory.Marking (BordismPresentation.HoledSphere.eSurface 2)),
      a.toMarkingClass = ⟦M⟧ ∧ b.toMarkingClass = ⟦M'⟧ ∧ M.curves = ∅ ∧ M'.curves = ∅ ∧
        IsBMove M M' ∧ s(a, b) ∈ moves (BordismPresentation.HoledSphere.eSurface 2) ∧
          s(a, b) ∉ cutMoves (BordismPresentation.HoledSphere.eSurface 2) := by
  have hS := BordismPresentation.HoledSphere.isOfType 2
  obtain ⟨φ, hφ, -, hint⟩ := exists_pantsChart (BordismPresentation.HoledSphere.eSurface 2) hS
  have hp : outerPoint ∈ vertices 2 pantsHoles := by simp [PantsModel.vertices_eq]
  obtain ⟨M, hM, hMφ⟩ := exists_isTripod
    (BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist hφ)
    (by rw [image_comp, halfTwist_image_open, hint]) hp
  obtain ⟨M', hM', hMφ'⟩ := exists_isTripod hφ hint hp
  obtain ⟨a, ha⟩ := (exists_eq_mk_iff M).2 fun U => Witnesses.exists_isOfType_of_isMaximal hM
  obtain ⟨b, hb⟩ := (exists_eq_mk_iff M').2 fun U => Witnesses.exists_isOfType_of_isMaximal hM'
  have h := Witnesses.isBMove_of_isTripod hφ hint hMφ hMφ'
  refine ⟨a, b, M, M', ha, hb, hMφ.curves, hMφ'.curves, h,
    .inr ⟨a, b, rfl, M, M', .inl h, ha.symm, hb.symm⟩, fun hab => ?_⟩
  have hne := image_edges_ne_of_isBMove hS h hMφ.curves
  obtain ⟨P, Q, ⟨-, -, he, -⟩, ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩ :=
    exists_isZMove ha hb hMφ.curves hab hMφ'.curves
  exacts [edges_ne_of_equiv hne hP hQ he, edges_ne_of_equiv hne hP hQ he.symm]

/-! ### The S-move -/

/-- Property. Homeomorphisms carry maximal markings to maximal markings. -/
theorem exists_eq_mk_of_isImage [FiniteDimensional ℝ E] {h : homeoGroup X.orientation (∅ : Set S)}
    {M N : FurtherTheory.Marking X} (hMN : FurtherTheory.Marking.IsImage (h : S ≃ₜ S) M N)
    (hM : ∃ a : MaximalMarkingClass X, a.1 = ⟦M⟧) : ∃ a : MaximalMarkingClass X, a.1 = ⟦N⟧ := by
  rw [exists_eq_mk_iff] at hM ⊢
  intro U hU
  have hc : M.curves = (fun c => ((h⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' c) ''
      N.curves := hMN.symm.1
  obtain ⟨n, hn, hT⟩ := hM _ (hc ▸ BordismPresentation.isCutComponent_image h⁻¹ hU)
  exact ⟨n, hn, hT.of_homeomorph (Homeomorph.image _ _).symm⟩

/-- Example. The marking of the one-holed torus by a meridian and a star, whose distinguished edge
leads to the boundary, has an S-move. -/
theorem exists_isSMove : ∃ M, IsSMove OneHoledTorus.starMarking M := by
  obtain ⟨s, t, hs, ht, -⟩ := BordismPresentation.OneHoledTorus.exists_leftTwists
  obtain ⟨M, hM⟩ := FurtherTheory.Marking.exists_isImage
    (X := BordismPresentation.OneHoledTorus.eSurface) (s * t * s)⁻¹ OneHoledTorus.starMarking
  obtain ⟨hl, hr⟩ := OneHoledTorus.chart_vertices
  exact ⟨M, _, rfl, _, OneHoledTorus.starMarking_drawn, hl, hr, s, t, hs,
    BordismPresentation.OneHoledTorus.image_chart_seam ▸ ht, inv_inv (s * t * s) ▸ hM.symm⟩

/-- Value. The S-move exchanges meridian and longitude: the homeomorphism which carries the marking
of the one-holed torus to its image takes the class `(a, b)` of a loop to `(b, -a)`. -/
theorem exists_isImage_of_isSMove
    (M : FurtherTheory.Marking BordismPresentation.OneHoledTorus.eSurface)
    (h : IsSMove OneHoledTorus.starMarking M) :
    ∃ g : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation (∅ : Set Body),
      FurtherTheory.Marking.IsImage (g : Body ≃ₜ Body) OneHoledTorus.starMarking M ∧
        ∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
          ![torusClass γ 1, -torusClass γ 0] := by
  obtain ⟨_, rfl, φ, ⟨-, hφ, -, hc, hE⟩, hl, hr, s, t, hs, ht, hM⟩ := h
  obtain ⟨β, hβ, hβr, hk⟩ := OneHoledTorus.exists_drawn_seam hφ (hc.trans (image_empty _))
    (fun A hA => (hE A hA).imp fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩) hl hr
  exact ⟨(s * t * s)⁻¹, hM.symm, OneHoledTorus.torusClass_inv_triple_drawn hβ hk hs (hβr.symm ▸ ht)⟩

/-- Value. The homeomorphism `s` of the S-move acts on the homology of the closed torus by the
matrix `(0 1; -1 0)`, in the basis of the classes `(0, 1)` of the cut and `(1, 0)`. -/
theorem exists_matrix_of_isSMove
    {a b : MaximalMarkingClass BordismPresentation.OneHoledTorus.eSurface}
    {M : FurtherTheory.Marking BordismPresentation.OneHoledTorus.eSurface}
    (ha : a.toMarkingClass = ⟦OneHoledTorus.starMarking⟧) (hb : b.toMarkingClass = ⟦M⟧)
    (h : IsSMove OneHoledTorus.starMarking M) :
    s(a, b) ∈ moves BordismPresentation.OneHoledTorus.eSurface ∧
      ∃ s : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation (∅ : Set Body),
        FurtherTheory.Marking.IsImage (s : Body ≃ₜ Body) M OneHoledTorus.starMarking ∧
          ∀ γ δ : C(Circle, Body), δ = ((s : Body ≃ₜ Body) : C(Body, Body)).comp γ →
            ![torusClass δ 1, torusClass δ 0] =
              !![0, 1; -1, 0].mulVec ![torusClass γ 1, torusClass γ 0] := by
  obtain ⟨g, hg, hγ⟩ := exists_isImage_of_isSMove M h
  refine ⟨.inr ⟨a, b, rfl, _, M, .inr h, ha.symm, hb.symm⟩, g⁻¹, hg.symm, ?_⟩
  rintro γ δ rfl
  set δ := (((g⁻¹ : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
    (∅ : Set Body)) : Body ≃ₜ Body) : C(Body, Body)).comp γ
  have hδ : ((g : Body ≃ₜ Body) : C(Body, Body)).comp δ = γ :=
    ContinuousMap.ext fun t => (g : Body ≃ₜ Body).apply_symm_apply (γ t)
  rw [← hδ, hγ δ]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Property. Z-, F- and A-moves keep a single cut which does not separate the surface. -/
theorem curves_eq_of_cutMove {P Q : FurtherTheory.Marking X}
    (h : IsZMove P Q ∨ IsFMove P Q ∨ IsAMove P Q) (hn : P.curves.ncard = Q.curves.ncard)
    (hP : IsPreconnected (BordismPresentation.Markings.region I P.curves)) :
    P.curves = Q.curves := by
  rcases h with h | h | ⟨φ, -, ⟨-, hφ, hK, hc, -⟩, -⟩
  · exact h.1
  · have := ncard_curves_of_isFMove h
    omega
  · refine (not_isPreconnected_region (z := -1) (q := 7 / 2) hφ (by simpa using hK)
      (by simpa using hc) ⟨?_, by simp⟩ ⟨?_, ?_⟩ hP).elim
    · refine mem_openHoledDisc_iff.2 ⟨by norm_num, by norm_num⟩
    · refine mem_openHoledDisc_iff.2 ⟨by norm_num, ?_⟩
      simp
      norm_num
    · norm_num [dist_eq_norm]

/-- Example. On the one-holed torus an S-move joins a maximal marking cut along a loop of class
`(0, 1)` with one cut along a loop of class `(1, 0)`.  No Z-, F- or A-move joins them. -/
theorem exists_mem_moves_oneHoledTorus :
    ∃ a b : MaximalMarkingClass BordismPresentation.OneHoledTorus.eSurface,
      s(a, b) ∈ moves BordismPresentation.OneHoledTorus.eSurface \
          cutMoves BordismPresentation.OneHoledTorus.eSurface ∧
        ∃ (M N : FurtherTheory.Marking BordismPresentation.OneHoledTorus.eSurface)
          (γ δ : C(Circle, Body)), a.toMarkingClass = ⟦M⟧ ∧ b.toMarkingClass = ⟦N⟧ ∧
            M.curves = {range γ} ∧ N.curves = {range δ} ∧ torusClass γ = ![0, 1] ∧
              torusClass δ = ![1, 0] := by
  obtain ⟨N, hN⟩ := exists_isSMove
  obtain ⟨g, hg, hγ⟩ := exists_isImage_of_isSMove N hN
  set γ : C(Circle, Body) := ⟨_, BordismPresentation.OneHoledTorus.isEmbedding_curveLoop.continuous⟩
  have hc : torusClass γ = ![0, 1] := BordismPresentation.OneHoledTorus.torusClass_curveLoop
  have hr : range γ = BordismPresentation.OneHoledTorus.curve :=
    BordismPresentation.OneHoledTorus.range_curveLoop
  obtain ⟨a, ha⟩ : ∃ a : MaximalMarkingClass BordismPresentation.OneHoledTorus.eSurface,
      a.toMarkingClass = ⟦OneHoledTorus.starMarking⟧ := by
    refine (exists_eq_mk_iff _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hG := OneHoledTorus.isStandardGraph_star
    have hT := FurtherTheory.Marking.isOfType_image two_pos (fun z hz => (hG.1 z hz).2) hG.2.1
      BordismPresentation.OneHoledTorus.isPieceChart_chart
    have hp := BordismPresentation.OneHoledTorus.isPreconnected_image_chart_open
    rw [BordismPresentation.OneHoledTorus.image_chart_open] at hp hT
    rw [pantsHoles, Finset.card_pair (by norm_num)] at hT
    exact ⟨3, le_rfl, (hp.connectedComponentIn hx).symm ▸ hT⟩
  obtain ⟨b, hb⟩ := exists_eq_mk_of_isImage hg ⟨a, ha⟩
  have hM : OneHoledTorus.starMarking.curves = {range γ} := congrArg singleton hr.symm
  have hN' : N.curves = {range (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ)} := by
    rw [hg.1, ContinuousMap.coe_comp, range_comp, hr]
    exact image_singleton
  have hd := (hγ γ).trans (show _ = ![1, 0] by simp [hc])
  refine ⟨a, b, ⟨.inr ⟨a, b, rfl, _, _, .inr hN, ha.symm, hb.symm⟩, ?_⟩, _, N, γ, _, ha, hb, hM,
    hN', hc, hd⟩
  rintro ⟨a', b', e, P, Q, hPQ, hP, hQ⟩
  have hs := fun {P} => OneHoledTorus.isPreconnected_region (P := P) (g := 1)
    (FurtherTheory.Marking.isImage_one OneHoledTorus.starMarking)
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hMP := Quotient.exact (ha.symm.trans hP.symm)
    have hNQ := Quotient.exact (hb.symm.trans hQ.symm)
    exact OneHoledTorus.curves_ne hMP hNQ hM hN' (by simp [hc, hd]) (curves_eq_of_cutMove hPQ
      ((hs hMP).2.trans (OneHoledTorus.isPreconnected_region hg hNQ).2.symm) (hs hMP).1)
  · have hMQ := Quotient.exact (ha.symm.trans hQ.symm)
    have hNP := Quotient.exact (hb.symm.trans hP.symm)
    have hn := OneHoledTorus.isPreconnected_region hg hNP
    exact OneHoledTorus.curves_ne hMQ hNP hM hN' (by simp [hc, hd])
      (curves_eq_of_cutMove hPQ (hn.2.trans (hs hMQ).2.symm) hn.1).symm

/-- Value. In homology the S-move and the twist about the cut fulfil `(ST)³ = S²`, as on p. 15 of
the source.  This fixes the sign of `s`: for its inverse the left side is the identity. -/
theorem exists_relation_of_isSMove
    (M : FurtherTheory.Marking BordismPresentation.OneHoledTorus.eSurface)
    (h : IsSMove OneHoledTorus.starMarking M)
    {t : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist BordismPresentation.OneHoledTorus.eSurface.orientation
      BordismPresentation.OneHoledTorus.curve (HomeoMod.mk t⁻¹)) :
    ∃ s : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation (∅ : Set Body),
      FurtherTheory.Marking.IsImage (s : Body ≃ₜ Body) M OneHoledTorus.starMarking ∧
        ∀ γ : C(Circle, Body),
          torusClass ((((s * t) ^ 3 : homeoGroup _ _) : C(Body, Body)).comp γ) =
            torusClass (((s ^ 2 : homeoGroup _ _) : C(Body, Body)).comp γ) ∧
          torusClass ((((s⁻¹ * t) ^ 3 : homeoGroup _ _) : C(Body, Body)).comp γ) =
            torusClass γ := by
  obtain ⟨g, hg, hgγ⟩ := exists_isImage_of_isSMove M h
  have hmul : ∀ (u v : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
      (∅ : Set Body)) (γ : C(Circle, Body)), (((u * v : homeoGroup _ _) : Body ≃ₜ Body) :
        C(Body, Body)).comp γ = ((u : Body ≃ₜ Body) : C(Body, Body)).comp
          (((v : Body ≃ₜ Body) : C(Body, Body)).comp γ) := fun _ _ _ => rfl
  have hinv : ∀ (u : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
      (∅ : Set Body)) (γ : C(Circle, Body)), ((u⁻¹ : homeoGroup _ _) : C(Body, Body)).comp
        (((u : Body ≃ₜ Body) : C(Body, Body)).comp γ) = γ := fun u γ => by
    rw [← hmul, inv_mul_cancel]
    rfl
  have hs : ∀ γ, torusClass (((g⁻¹ : homeoGroup _ _) : C(Body, Body)).comp γ) =
      ![-torusClass γ 1, torusClass γ 0] := fun γ => by
    have := hgγ (((g⁻¹ : homeoGroup _ _) : C(Body, Body)).comp γ)
    rw [show ((g : Body ≃ₜ Body) : C(Body, Body)).comp (((g⁻¹ : homeoGroup _ _) :
      C(Body, Body)).comp γ) = γ by simpa using hinv g⁻¹ γ] at this
    ext i
    fin_cases i <;> simp [this]
  have ht' : ∀ γ, torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0, torusClass γ 1 - torusClass γ 0] := fun γ => by
    have hc := BordismPresentation.OneHoledTorus.torusClass_curveLoop
    have := OneHoledTorus.torusClass_leftTwist
      (β := ⟨_, BordismPresentation.OneHoledTorus.isEmbedding_curveLoop.continuous⟩)
      BordismPresentation.OneHoledTorus.isEmbedding_curveLoop.injective (by simp [hc])
      (BordismPresentation.OneHoledTorus.range_curveLoop ▸ ht)
      (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ)
    rw [hinv, hc] at this
    ext i
    fin_cases i <;> simp [this]
  refine ⟨g⁻¹, hg.symm, fun γ => ⟨?_, ?_⟩⟩
  · simp only [pow_succ, pow_zero, one_mul, hmul, hs, ht']
    ext i
    fin_cases i <;> simp
  · simp only [pow_succ, pow_zero, one_mul, inv_inv, hmul, hgγ, ht']
    ext i
    fin_cases i
    · simp
      ring
    · simp

/-! ### Moves and homeomorphisms -/

/-- Homeomorphisms carry elementary moves to elementary moves of the same kind. -/
theorem image_moves [FiniteDimensional ℝ E] [T2Space S] (h : homeoGroup X.orientation (∅ : Set S))
    {P Q : FurtherTheory.Marking X} :
    (IsZMove P Q → IsZMove (image h P) (image h Q)) ∧
      (IsBMove P Q → IsBMove (image h P) (image h Q)) ∧
        (IsSMove P Q → IsSMove (image h P) (image h Q)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hc, hp, he, A, hA, B, hB, hd⟩
    have hi := (h : S ≃ₜ S).injective.image_injective
    refine ⟨by rw [curves_image, curves_image, hc], by rw [points_image, points_image, hp],
      by rw [edges_image, edges_image, he], (h : S ≃ₜ S) '' A,
      distinguished_image h P ▸ mem_image_of_mem _ hA, (h : S ≃ₜ S) '' B, ?_, ?_⟩
    · rw [distinguished_image]
      exact mt hi.mem_set_image.1 hB
    · rw [distinguished_image, distinguished_image, hd, image_insert_eq, image_sdiff hi,
        image_singleton]
  · rintro ⟨φ, hU, hP, hQ⟩
    exact ⟨(h : S ≃ₜ S) ∘ φ, image_comp (h : S ≃ₜ S) φ _ ▸ agreeOutside_image h hU,
      isDrawnBelow_image h hP, isDrawnBelow_image h hQ⟩
  · rintro ⟨c, hc, φ, hφ, hl, hr, s, t, hs, ht, hi⟩
    refine ⟨(h : S ≃ₜ S) '' c, curves_image h P ▸ mem_image_of_mem _ hc, (h : S ≃ₜ S) ∘ φ,
      isDrawnBelow_image h hφ, mem_image_of_mem _ hl, mem_image_of_mem _ hr, h * s * h⁻¹,
      h * t * h⁻¹, BordismPresentation.Markings.isLeftDehnTwist_conj h hs, ?_, ?_⟩
    · rw [image_comp]
      exact BordismPresentation.Markings.isLeftDehnTwist_conj h ht
    · have := ((isImage_image h Q).symm.trans hi).trans (isImage_image h P)
      simpa [mul_assoc] using this

/-- Property. Homeomorphisms which preserve the orientation and fix the boundary carry moves to
moves: the mapping class group acts on the complex. -/
theorem mem_moves_iff_of_isImage [FiniteDimensional ℝ E] [T2Space S]
    (h : homeoGroup X.orientation (∅ : Set S)) {a b a' b' : MaximalMarkingClass X}
    {M N M' N' : FurtherTheory.Marking X} (hM : FurtherTheory.Marking.IsImage (h : S ≃ₜ S) M M')
    (hN : FurtherTheory.Marking.IsImage (h : S ≃ₜ S) N N') (ha : a.toMarkingClass = ⟦M⟧)
    (hb : b.toMarkingClass = ⟦N⟧) (ha' : a'.toMarkingClass = ⟦M'⟧)
    (hb' : b'.toMarkingClass = ⟦N'⟧) :
    (s(a, b) ∈ cutMoves X ↔ s(a', b') ∈ cutMoves X) ∧
      (s(a, b) ∈ moves X ↔ s(a', b') ∈ moves X) := by
  have key : ∀ (h : homeoGroup X.orientation (∅ : Set S)) {a b a' b' : MaximalMarkingClass X}
      {M N M' N' : FurtherTheory.Marking X},
      FurtherTheory.Marking.IsImage (h : S ≃ₜ S) M M' →
      FurtherTheory.Marking.IsImage (h : S ≃ₜ S) N N' → a.toMarkingClass = ⟦M⟧ →
      b.toMarkingClass = ⟦N⟧ → a'.toMarkingClass = ⟦M'⟧ → b'.toMarkingClass = ⟦N'⟧ →
      ∀ r : FurtherTheory.Marking X → FurtherTheory.Marking X → Prop,
        (∀ P Q, r P Q → r (image h P) (image h Q)) → s(a, b) ∈ joinedPairs r →
          s(a', b') ∈ joinedPairs r := by
    rintro h a b a' b' M N M' N' hM hN ha hb ha' hb' r hr ⟨c, d, e, P, Q, hPQ, hP, hQ⟩
    obtain rfl := eq_image h hM
    obtain rfl := eq_image h hN
    have him : ∀ {P M : FurtherTheory.Marking X} {a a' : MaximalMarkingClass X},
        ⟦P⟧ = a.toMarkingClass → a.toMarkingClass = ⟦M⟧ → a'.toMarkingClass = ⟦image h M⟧ →
          ⟦image h P⟧ = a'.toMarkingClass := fun h₁ h₂ h₃ =>
      (Quotient.sound (equiv_image h (Quotient.exact (h₁.trans h₂)))).trans h₃.symm
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a', b', rfl, _, _, hr P Q hPQ, him hP ha ha', him hQ hb hb'⟩
    · exact ⟨b', a', Sym2.eq_swap, _, _, hr P Q hPQ, him hP hb hb', him hQ ha ha'⟩
  have hcut := fun (h : homeoGroup X.orientation (∅ : Set S)) (P Q : FurtherTheory.Marking X)
      (hPQ : IsZMove P Q ∨ IsFMove P Q ∨ IsAMove P Q) =>
    hPQ.imp (image_moves h).1 (Or.imp (isFMove_image h) (isAMove_image h))
  have hmov := fun (h : homeoGroup X.orientation (∅ : Set S)) (P Q : FurtherTheory.Marking X)
      (hPQ : IsBMove P Q ∨ IsSMove P Q) => hPQ.imp (image_moves h).2.1 (image_moves h).2.2
  have h₁ : s(a, b) ∈ cutMoves X ↔ s(a', b') ∈ cutMoves X :=
    ⟨key h hM hN ha hb ha' hb' _ (hcut h), key h⁻¹ hM.symm hN.symm ha' hb' ha hb _ (hcut h⁻¹)⟩
  exact ⟨h₁, or_congr h₁ ⟨key h hM hN ha hb ha' hb' _ (hmov h),
    key h⁻¹ hM.symm hN.symm ha' hb' ha hb _ (hmov h⁻¹)⟩⟩

/-! ### The moves of markings with any distinguished edges -/

/-- Property. An A-move is an F-move followed by the inverse of another one, when the distinguished
edges are free as in the generalised F-moves of the source: both lead to one marking. -/
theorem exists_isSame_isFMove_of_isAMove {M M' : FurtherTheory.Marking X} (h : IsAMove M M') :
    ∃ N : FurtherTheory.Marking X, (∃ P Q, IsSame M P ∧ IsFMove P Q ∧ IsSame Q N) ∧
      ∃ P Q, IsSame M' P ∧ IsFMove P Q ∧ IsSame Q N := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  obtain ⟨N, φ, hM, hM'⟩ := exists_isDrawnCut_of_isFusionMove h.isFusionMove
  exact ⟨N, hM.exists_isFMove, hM'.exists_isFMove⟩

/-- Link. Up to isotopy and the choice of the distinguished edges, the A-moves are those of
`FurtherTheory.Marking.IsFusionMove`, where any edge may be distinguished.  So the choice in the
A-move is harmless: for every other one Z-moves lead to it. -/
theorem exists_isAMove_iff [FiniteDimensional ℝ E] (M M' : FurtherTheory.Marking X) :
    (∃ N N', IsSame M N ∧ IsSame M' N' ∧ IsAMove N N') ↔
      ∃ N N', IsSame M N ∧ IsSame M' N' ∧ N.IsFusionMove N' := by
  constructor <;> rintro ⟨N, N', hN, hN', h⟩
  · exact ⟨N, N', hN, hN', h.isFusionMove⟩
  · obtain ⟨K, φ, hK, hK'⟩ := exists_isDrawnCut_of_isFusionMove h
    obtain ⟨L, L', hL, hL', hLL'⟩ := hK.isLowerChart.exists_isAMove
    exact ⟨L, L', hN.trans (hK.isSame_of_chart hL), hN'.trans (hK'.isSame_of_chart hL'), hLL'⟩

/-- Link. Up to isotopy and the choice of the distinguished edges, the B-moves are the half twists
of `FurtherTheory.Marking.IsBraidingMove`, where any edge may be distinguished. -/
theorem exists_isBMove_iff [FiniteDimensional ℝ E] [T2Space S] (M M' : FurtherTheory.Marking X) :
    (∃ N N', IsSame M N ∧ IsSame M' N' ∧ IsBMove N N') ↔
      ∃ N N', IsSame M N ∧ IsSame M' N' ∧ N.IsBraidingMove N' := by
  constructor <;> rintro ⟨N, N', hN, hN', h⟩
  · obtain ⟨φ, hA, hφ, hφ'⟩ := h
    obtain ⟨G, D, hG⟩ := hφ.1
    have hU : φ ∘ halfTwist '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles := by
      rw [image_comp, halfTwist_image_open]
    obtain ⟨k, hk, -, hkc, hkp, hoff, hke, hkd⟩ :=
      IsDrawnBelow.exists_isotopy (by simpa using hφ) hG
    obtain ⟨l, hl, -, hlc, hlp, hoff', hle, hld⟩ :=
      IsDrawnBelow.exists_isotopy (by simpa using hφ') hG
    have hc : N.curves = N'.curves := by
      rw [← hφ.sep_curves, ← hφ'.sep_curves, hU, hA.2.2.1]
    have hp : N.points = N'.points := by
      rw [← hφ.points_sdiff, ← hφ'.points_sdiff, hU, hA.2.2.2.1]
    rw [hU] at hoff
    exact ⟨image k N, image l N', hN.trans (isSame_of_equiv (equiv_image_of_isIsotopy hk)),
      hN'.trans (isSame_of_equiv (equiv_image_of_isIsotopy hl)), by rw [hkc, hlc, hc],
      by rw [hkp, hlp, hp], G, D, φ, ⟨⟨D, hG⟩, hlc ▸ hlp ▸ hφ'.isPieceChart, hle, hld⟩,
      ⟨⟨D, hG⟩, hkc ▸ hkp ▸ hφ.isPieceChart, hke, hkd⟩,
      (hoff.1.trans hA.2.2.2.2.1).trans hoff'.1.symm,
      (hoff.2.trans hA.2.2.2.2.2).trans hoff'.2.symm⟩
  · obtain ⟨hc, hp, G, D, φ, hφ', hφ, hoff⟩ := h
    obtain ⟨K, hKc, hKp, hKe, hKoff, hK⟩ := exists_isDrawnBelow hφ
    obtain ⟨L, hLc, hLp, hLe, hLoff, hL⟩ := exists_isDrawnBelow hφ'
    rw [image_comp, halfTwist_image_open] at hKoff
    have hU := hφ'.2.1.2.2.1
    exact ⟨K, L, hN.trans ⟨N, Setoid.refl N, hKc.symm, hKp.symm, hKe.symm⟩,
      hN'.trans ⟨N', Setoid.refl N', hLc.symm, hLp.symm, hLe.symm⟩, φ,
      ⟨⟨_, (hKc.trans hc).superset, hU⟩, ⟨_, hLc.superset, hU⟩, by rw [hKc, hLc, hc],
        by rw [hKp, hLp, hp], (hKoff.1.trans hoff.1).trans hLoff.1.symm,
        (hKoff.2.trans hoff.2).trans hLoff.2.symm⟩, hK, hL⟩

/-- Link. Up to isotopy and the choice of the distinguished edges, the S-moves are those of
`FurtherTheory.Marking.IsSMove`, where any edge may be distinguished. -/
theorem exists_isSMove_iff [FiniteDimensional ℝ E] [T2Space S] (M M' : FurtherTheory.Marking X) :
    (∃ N N', IsSame M N ∧ IsSame M' N' ∧ IsSMove N N') ↔
      ∃ N N', IsSame M N ∧ IsSame M' N' ∧ N.IsSMove N' := by
  constructor <;> rintro ⟨N, N', hN, hN', h⟩
  · obtain ⟨c, hc, φ, hφ, hl, hr, s, t, hs, ht, h⟩ := h
    obtain ⟨G, D, hG⟩ := hφ.1
    obtain ⟨k, hk, -, hkc, hkp, -, hke, hkd⟩ :=
      IsDrawnBelow.exists_isotopy (by simpa using hφ) hG
    obtain rfl : N' = image (s * t * s)⁻¹ N := eq_image _ h.symm
    have hcircle : ∀ z ∈ pantsHoles, φ (z - Complex.I / 2) ∈ c → φ '' sphere z (1 / 2) = c :=
      fun z hz h => image_circle_eq (isCutSystem N) hφ.isPieceChart (.inr ⟨z, hz, rfl⟩) (by simp)
        hc h
    exact ⟨image k N, image (s * t * s)⁻¹ (image k N),
      hN.trans (isSame_of_equiv (equiv_image_of_isIsotopy hk)),
      hN'.trans (isSame_of_equiv (equiv_image _ (equiv_image_of_isIsotopy hk))), c, hkc ▸ hc, G, D,
      φ, ⟨⟨D, hG⟩, hkc ▸ hkp ▸ hφ.isPieceChart, hke, hkd⟩, hcircle _ (by simp [pantsHoles]) hl,
      hcircle _ (by simp [pantsHoles]) hr, s, t, hs, ht,
      inv_inv (s * t * s) ▸ (isImage_image (s * t * s)⁻¹ (image k N)).symm⟩
  · obtain ⟨c, hc, G, D, φ, hφ, hl, hr, s, t, hs, ht, h⟩ := h
    obtain ⟨K, hKc, hKp, hKe, -, hK⟩ := exists_isDrawnBelow hφ
    obtain rfl : N' = image (s * t * s)⁻¹ N := eq_image _ h.symm
    refine ⟨K, image (s * t * s)⁻¹ K, hN.trans ⟨N, Setoid.refl N, hKc.symm, hKp.symm, hKe.symm⟩,
      hN'.trans ⟨_, Setoid.refl _, ?_, ?_, ?_⟩, c, hKc.superset hc, φ, hK,
      hl.subset (mem_image_of_mem φ ?_), hr.subset (mem_image_of_mem φ ?_), s, t, hs, ht, ?_⟩
    · rw [curves_image, curves_image, hKc]
    · rw [points_image, points_image, hKp]
    · rw [edges_image, edges_image, hKe]
    · simp [leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)]
    · simp [rightPoint]
    · exact inv_inv (s * t * s) ▸ (isImage_image (s * t * s)⁻¹ K).symm

end

end FurtherTheorems.MaximalMarkings.Sanity
