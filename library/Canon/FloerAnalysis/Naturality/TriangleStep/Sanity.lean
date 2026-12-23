/-
Tests for the moves of one family, the steps of isotopies and handleslides and their triangle maps.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.FloerAnalysis.Naturality.TriangleStep.Admissible.Sanity
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.FloerTheory.CircleMoves.Span
import Canon.Lemmas.FloerTheory.Naturality.TorusSmallCircles
import Canon.Lemmas.FloerTheory.TriangleChainMaps.NoCircles
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FloerTheory.TriangleStepTests.GenusZeroMaps
import Canon.Lemmas.FloerTheory.TriangleStepTests.KeptStructure
import Canon.Lemmas.FloerTheory.TriangleStepTests.StepCircles
import Canon.Lemmas.FloerTheory.TriangleStepTests.StepLaws
import Canon.Lemmas.FloerTheory.TriangleStepTests.TwistedFingers
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.FloerAnalysis.Naturality.StepAdmissible
import Canon.Models.FurtherNotions.GenusOneTriangles.StepValues
import Mathlib.Tactic

/-!
# Tests for `Canon.FloerAnalysis.Naturality.TriangleStep`

* Moves of one family: a standing circle and a slide followed by a shrinking are moves; every
  move starts and ends off the avoided point; with one circle a move is an isotopy.  Equivalence is
  the relation that chains of moves generate; it is reflexive, transitive and symmetric, and no
  equivalence leads from the meridian of the torus to its longitude.  Equivalent families span
  the same windings, so with two circles an exchange of the meridian for a small circle disjoint
  from both is no move and no equivalence, though it is a looser slide.
* Laws of steps: the two diagrams have one surface, in one place, one basepoint, one splitting and
  the same circles of the kind that does not move, and the circles of the other kind are the third
  family, which bound discs in their handlebody and span the windings of the circles replaced; both
  diagrams are admissible for the structure, and so is the pair of equivalent families.  Triples that
  are admissible in the sense of the source give steps, and the triple of every step has the
  finiteness that the counts need.
* Examples: on the three-sphere a finger move of the longitude and one of the meridian are steps,
  for every flavour and structure, and none is when the complex structure of the torus changes too.
* Maps: a step has at most one map, which lowers levels by multiplicities.  No triangle joins
  generators with different structures, so the maps for the single structures are the parts of one
  map of the whole groups.  The triangle maps of the two finger moves carry the one generator of the
  standard diagram to that of the diagram with the finger, at each level; they count one triangle,
  with the top generator of the moved pair in its corner.  In genus zero the maps are the identity,
  and in the minus flavour, whose group is not zero, zero is none.
-/

noncomputable section

namespace FloerAnalysis

namespace TriangleStepSanity

open scoped Manifold ContDiff Real Topology Polynomial
open Set Topology HeegaardFloer

/-! ### Moves of one family and equivalence -/

section Moves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {d : ℕ} {z : S} {γ γ' γ'' : Fin d → Circle → S}

/-- An isotopy avoiding the point is a move. -/
theorem isCircleMove_of_isotopy (h : IsSmoothCircleIsotopy {z} γ γ') : IsCircleMove z γ γ' :=
  Or.inl h

/-- A move ends with circles off the point. -/
theorem disjoint_of_isCircleMove (h : IsCircleMove z γ γ') (q : Fin d) : z ∉ range (γ' q) := by
  rcases h with h | ⟨δ, -, h⟩ <;> exact disjoint_singleton_right.1 (h.disjoint_avoid q)

/-- With at most one circle a move is an isotopy. -/
theorem isCircleMove_iff_of_le_one (hd : d ≤ 1) :
    IsCircleMove z γ γ' ↔ IsSmoothCircleIsotopy {z} γ γ' :=
  ⟨fun h => h.elim id fun ⟨_, hs, _⟩ => absurd hs.two_le (by omega), Or.inl⟩

/-- A slide followed by standing still is a move. -/
theorem isCircleMove_of_slide (h : IsSmoothHandleslide {z} γ γ')
    (h' : IsSmoothCircleIsotopy {z} γ' γ') : IsCircleMove z γ γ' :=
  Or.inr ⟨γ', h, h'⟩

/-- The circles at the end of an isotopy may stand still. -/
theorem isotopy_self_end (h : IsSmoothCircleIsotopy {z} γ γ') :
    IsSmoothCircleIsotopy {z} γ' γ' := by
  obtain ⟨F, hF, -, h1, ht⟩ := h
  exact ⟨fun i p => F i (1, p.2), fun i => (hF i).comp (contMDiff_const.prodMk contMDiff_snd),
    h1, h1, fun _ _ => ht 1 (by norm_num)⟩

/-- An isotopy runs backwards between the given families. -/
theorem isotopy_symm (h : IsSmoothCircleIsotopy {z} γ γ') : IsSmoothCircleIsotopy {z} γ' γ := by
  obtain ⟨δ, hδ, hrev⟩ := h.exists_reverse
  exact isSmoothCircleIsotopy_congr rfl hδ.symm rfl hrev

/-- A move starts with circles off the point as well: a circle that slides lies on the pair of
pants. -/
theorem disjoint_start_of_isCircleMove (h : IsCircleMove z γ γ') (q : Fin d) : z ∉ range (γ q) := by
  rcases h with h | ⟨δ, hs, h⟩
  · exact disjoint_singleton_right.1 ((isotopy_symm h).disjoint_avoid q)
  · exact disjoint_singleton_right.1
      (hs.symm.disjoint_avoid (fun l => (isotopy_symm h).disjoint_avoid l) q)

/-- The circles at the end of a move may stand still. -/
theorem isotopy_self_of_isCircleMove (h : IsCircleMove z γ γ') :
    IsSmoothCircleIsotopy {z} γ' γ' := by
  rcases h with h | ⟨δ, -, h⟩ <;> exact isotopy_self_end h

/-- Every family is equivalent to itself, by the empty sequence. -/
theorem areEquivalentFamilies_refl (z : S) (γ : Fin d → Circle → S) :
    AreEquivalentFamilies z γ γ :=
  Relation.ReflTransGen.refl

/-- A single move is an equivalence. -/
theorem areEquivalentFamilies_of_move (h : IsCircleMove z γ γ') :
    AreEquivalentFamilies z γ γ' :=
  Relation.ReflTransGen.single h

/-- Equivalence is transitive. -/
theorem areEquivalentFamilies_trans (h : AreEquivalentFamilies z γ γ')
    (h' : AreEquivalentFamilies z γ' γ'') : AreEquivalentFamilies z γ γ'' :=
  Relation.ReflTransGen.trans h h'

/-- Equivalence is symmetric on families of circles off the point. -/
theorem areEquivalentFamilies_symm (hγ : IsSmoothCircleIsotopy {z} γ γ)
    (h : AreEquivalentFamilies z γ γ') : AreEquivalentFamilies z γ' γ := by
  suffices IsSmoothCircleIsotopy {z} γ' γ' ∧ AreEquivalentFamilies z γ' γ from this.2
  induction h with
  | refl => exact ⟨hγ, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    refine ⟨isotopy_self_of_isCircleMove hbc, Relation.ReflTransGen.trans ?_ ih.2⟩
    rcases hbc with h | ⟨δ, hs, h⟩
    · exact areEquivalentFamilies_of_move (Or.inl (isotopy_symm h))
    · exact areEquivalentFamilies_trans (areEquivalentFamilies_of_move (Or.inl (isotopy_symm h)))
        (areEquivalentFamilies_of_move (Or.inr ⟨b, hs.symm, ih.1⟩))

/-- Equivalent families are equal or end off the point. -/
theorem eq_or_disjoint_of_areEquivalentFamilies (h : AreEquivalentFamilies z γ γ') (q : Fin d) :
    γ' = γ ∨ z ∉ range (γ' q) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc _ => exact Or.inr (disjoint_of_isCircleMove hbc q)

/-- With one circle, equivalent families are equal or isotopic off the point by a chain of
isotopies: equivalence adds no slide. -/
theorem areEquivalentFamilies_iff_of_le_one (hd : d ≤ 1) :
    AreEquivalentFamilies z γ γ' ↔ Relation.ReflTransGen (IsSmoothCircleIsotopy {z}) γ γ' := by
  have e : (IsCircleMove z : (Fin d → Circle → S) → (Fin d → Circle → S) → Prop) =
      IsSmoothCircleIsotopy {z} :=
    funext fun a => funext fun b => propext (isCircleMove_iff_of_le_one hd)
  rw [AreEquivalentFamilies, e]

end Moves

section SphereExample

open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Example: on the sphere pointed at `∞` a slide of one circle over another, followed by a
shrinking of the new circle from radius `3` to radius `1`, is one move. -/
theorem isCircleMove_slide_shrink :
    IsCircleMove (OnePoint.infty : OnePoint ℂ) slideLower
      ![planeCircle 0 (1 / 4), planeCircle 0 1] := by
  refine Or.inr ⟨slideLower', ?_, ?_⟩
  · obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hothers, hset⟩ :=
      isSmoothHandleslide_sphere
    exact ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd,
      hav.mono_right (by simp), hothers, hset⟩
  · let r : Fin 2 → ℝ → ℝ := ![fun _ => 1 / 4, fun t => 3 - 2 * t]
    refine ⟨fun i p => planeCircle 0 (r i p.1) p.2, fun i => contMDiff_movingCircle contDiff_const
      (by fin_cases i <;> simp [r] <;> fun_prop), ?_, ?_, fun t ht => ?_⟩
    · refine congrArg range (funext fun i => ?_)
      fin_cases i <;> simp [r, slideLower']
    · refine congrArg range (funext fun i => ?_)
      fin_cases i <;> simp [r]
      norm_num
    · have h0 : 0 < r 0 t := by simp [r]
      have h1 : 1 ≤ r 1 t := by simp [r]; linarith [ht.2]
      have hpos : ∀ i, 0 < r i t := Fin.forall_fin_two.2 ⟨h0, lt_of_lt_of_le one_pos h1⟩
      have hne : r 0 t ≠ r 1 t := by
        have : r 0 t = 1 / 4 := by simp [r]
        linarith
      refine ⟨fun i => ⟨isSmoothEmbedding_planeCircle _ (hpos i).ne',
        disjoint_singleton_right.2 (infty_notMem_range_planeCircle 0 (r i t))⟩, fun i j hij => ?_⟩
      refine disjoint_range_planeCircle (hpos i) (hpos j) fun ζ e e' => ?_
      have e'' : r i t = r j t := e.symm.trans e'
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact hne e''
        | exact hne e''.symm

/-- Non-example: the same slide is no move when the point lies on the circle that slides, though the
new circles are off it. -/
theorem not_isCircleMove_slide_through :
    ¬ IsCircleMove ((5 / 4 : ℂ) : OnePoint ℂ) slideLower slideLower' := fun h =>
  disjoint_start_of_isCircleMove h 1
    ((coe_mem_range_planeCircle (by norm_num)).2 (by norm_num))

/-- Non-example: a circle through the point is reached by no move from a circle off it. -/
theorem not_areEquivalentFamilies_through :
    ¬ AreEquivalentFamilies ((1 : ℂ) : OnePoint ℂ) (fun _ : Fin 1 => planeCircle 4 1)
      fun _ : Fin 1 => planeCircle 0 1 := fun h => by
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ range (planeCircle 0 1) :=
    (coe_mem_range_planeCircle one_pos).2 (by norm_num)
  rcases eq_or_disjoint_of_areEquivalentFamilies h 0 with e | e
  · rw [congrFun e (0 : Fin 1)] at h1
    have := (coe_mem_range_planeCircle one_pos).1 h1
    norm_num at this
  · exact e h1

/-- A family through the point is equivalent to itself, though no move ends there. -/
theorem areEquivalentFamilies_self_through :
    AreEquivalentFamilies ((1 : ℂ) : OnePoint ℂ) (fun _ : Fin 1 => planeCircle 0 1)
        (fun _ : Fin 1 => planeCircle 0 1) ∧
      ¬ IsCircleMove ((1 : ℂ) : OnePoint ℂ) (fun _ : Fin 1 => planeCircle 0 1)
        (fun _ : Fin 1 => planeCircle 0 1) :=
  ⟨Relation.ReflTransGen.refl, fun h => disjoint_of_isCircleMove h 0
    ((coe_mem_range_planeCircle one_pos).2 (by norm_num))⟩

/-- Example: shrinking one circle from radius `3` to radius `1` is a move, without any slide. -/
theorem isCircleMove_shrink :
    IsCircleMove (OnePoint.infty : OnePoint ℂ) (fun _ : Fin 1 => planeCircle 0 3)
      fun _ : Fin 1 => planeCircle 0 1 := by
  refine Or.inl ⟨fun _ p => planeCircle 0 (3 - 2 * p.1) p.2,
    fun _ => contMDiff_movingCircle contDiff_const (contDiff_const.sub (contDiff_const.mul
      contDiff_id)), ?_, ?_, fun t ht => ⟨fun _ => ⟨isSmoothEmbedding_planeCircle _
        (show (3 : ℝ) - 2 * t ≠ 0 by intro e; linarith [ht.2]),
        disjoint_singleton_right.2 (infty_notMem_range_planeCircle 0 (3 - 2 * t))⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
  · refine congrArg range (funext fun i => ?_)
    simp
  · refine congrArg range (funext fun i => ?_)
    norm_num

end SphereExample

/-- Non-example: the longitude of the torus is not equivalent to the meridian, whatever the
point. -/
theorem not_areEquivalentFamilies_meridian_longitude (z : AngleTorus) :
    ¬ AreEquivalentFamilies z TorusSphereMaps.upperCircle TorusSphereMaps.lowerCircle := by
  intro h
  rw [areEquivalentFamilies_iff_of_le_one (by norm_num)] at h
  have key : ∀ δ, Relation.ReflTransGen (IsSmoothCircleIsotopy {z})
      TorusSphereMaps.upperCircle δ → ∀ c : C(Circle, AngleTorus), Function.Injective c →
        range c = range (δ 0) →
        Circle.degree ⟨fun u => (c u).1, AngleTorus.continuous_fst.comp c.continuous⟩ = 0 := by
    intro δ hδ
    induction hδ with
    | refl =>
      intro c _ hr
      have : (⟨fun u => (c u).1, AngleTorus.continuous_fst.comp c.continuous⟩ : C(Circle, Circle)) =
          ContinuousMap.const Circle (Circle.exp π) := by
        ext1 u
        obtain ⟨v, hv⟩ := (hr ▸ mem_range_self u : c u ∈ range (TorusSphereMaps.upperCircle 0))
        show (c u).1 = Circle.exp π
        rw [← hv]
        rfl
      rw [this, Circle.degree_const]
    | tail _ hab ih => exact FloerTheory.CliffordMoves.degree_fst_eq_zero_of_isotopy hab ih
  have h1 := key _ h
    ⟨TorusSphereMaps.lowerCircle 0, AngleTorus.continuous_mk continuous_id continuous_const⟩
    (fun u v huv => congrArg (fun q : AngleTorus => q.1) huv) rfl
  exact absurd (h1.symm.trans Circle.degree_id) (by norm_num)

/-! ### Spans of the windings under equivalence -/

section WindingShadow

open Bruschlinsky

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {d : ℕ} {z : S} {γ γ' : Fin d → Circle → S}

/-- Equivalent families have nested spans of windings. -/
theorem windingSpan_le_of_areEquivalentFamilies (h : AreEquivalentFamilies z γ γ') :
    windingSpan (range (range ∘ γ)) ≤ windingSpan (range (range ∘ γ')) :=
  FloerTheory.CircleMoves.windingSpan_le_of_areEquivalentFamilies h

/-- Equivalent families of disjoint circles off the point have one span of windings, as the
circles that bound in one compression body have one span in the homology of the surface. -/
theorem windingSpan_eq_of_areEquivalentFamilies (hγ : IsSmoothCircleIsotopy {z} γ γ)
    (h : AreEquivalentFamilies z γ γ') :
    windingSpan (range (range ∘ γ)) = windingSpan (range (range ∘ γ')) :=
  le_antisymm (windingSpan_le_of_areEquivalentFamilies h)
    (windingSpan_le_of_areEquivalentFamilies (areEquivalentFamilies_symm hγ h))

end WindingShadow

section LooseSlide

open Bruschlinsky FloerTheory.TorusSmallCircles

/-- The families of the loose slide: the meridian with a small circle, and two small circles. -/
theorem isSmoothCircleIsotopy_looseSlide :
    IsSmoothCircleIsotopy {farPoint} ![zeroMeridian, dotCircle 2]
        ![zeroMeridian, dotCircle 2] ∧
      IsSmoothCircleIsotopy {farPoint} ![dotCircle 4, dotCircle 2]
        ![dotCircle 4, dotCircle 2] := by
  refine ⟨isSmoothCircleIsotopy_refl (Fin.forall_fin_two.2
      ⟨isSmoothEmbedding_zeroMeridian, isSmoothEmbedding_dotCircle 2⟩) ?_ (Fin.forall_fin_two.2
      ⟨disjoint_singleton_right.2 farPoint_notMem_meridian,
        disjoint_singleton_right.2 (farPoint_notMem (by norm_num) (by norm_num))⟩),
    isSmoothCircleIsotopy_refl (Fin.forall_fin_two.2
      ⟨isSmoothEmbedding_dotCircle 4, isSmoothEmbedding_dotCircle 2⟩) ?_ (Fin.forall_fin_two.2
      ⟨disjoint_singleton_right.2 (farPoint_notMem (by norm_num) le_rfl),
        disjoint_singleton_right.2 (farPoint_notMem (by norm_num) (by norm_num))⟩)⟩
  · have h := disjoint_dotCircle_meridian (h := 2) (by norm_num) (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact disjoint_dotCircles
        | exact disjoint_dotCircles.symm

/-- Non-example with two circles: exchanging the meridian for a small circle disjoint from both
is no handleslide, and no sequence of moves does it, as the span of the windings drops. -/
theorem not_areEquivalentFamilies_meridian_null :
    ¬ AreEquivalentFamilies farPoint ![zeroMeridian, dotCircle 2]
      ![dotCircle 4, dotCircle 2] := by
  intro h
  have hle := windingSpan_le_of_areEquivalentFamilies h
  let m : C(Circle, AngleTorus) :=
    ⟨zeroMeridian, isSmoothEmbedding_zeroMeridian.isEmbedding.continuous⟩
  have hm : degree m ∈ windingSpan (range (range ∘ ![dotCircle 4, dotCircle 2])) :=
    hle (degree_mem_windingSpan (γ := m) isSmoothEmbedding_zeroMeridian.isEmbedding ⟨0, rfl⟩)
  have hbot : windingSpan (range (range ∘ ![dotCircle 4, dotCircle 2])) ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, ⟨i, hi⟩, rfl⟩
    have key : ∀ t : ℝ, range (dotCircle t) = range c → degree c = 0 := fun t ht => by
      obtain ⟨ε, hε⟩ := exists_degree_eq_smul hc
        (γ' := ⟨dotCircle t, (isSmoothEmbedding_dotCircle t).isEmbedding.continuous⟩)
        (isSmoothEmbedding_dotCircle t).isEmbedding ht.symm
      rw [hε, degree_dotCircle, smul_zero]
    rw [SetLike.mem_coe, Submodule.mem_bot]
    fin_cases i
    · exact key 4 hi
    · exact key 2 hi
  have h0 : degree m = 0 := by simpa using hbot hm
  have h1 := LinearMap.congr_fun h0
    (cls ⟨fun q : AngleTorus => q.1, AngleTorus.continuous_fst⟩)
  rw [degree_cls, LinearMap.zero_apply] at h1
  have he : ((⟨fun q : AngleTorus => q.1, AngleTorus.continuous_fst⟩ :
      C(AngleTorus, Circle)).comp m) = ContinuousMap.id Circle := rfl
  rw [he, Circle.degree_id] at h1
  exact one_ne_zero h1

/-- In particular it is not one move. -/
theorem not_isCircleMove_meridian_null :
    ¬ IsCircleMove farPoint ![zeroMeridian, dotCircle 2] ![dotCircle 4, dotCircle 2] :=
  fun h => not_areEquivalentFamilies_meridian_null (areEquivalentFamilies_of_move h)

end LooseSlide

/-! ### What the two diagrams of a step share -/

section Steps

open FloerTheory.TriangleStepTests

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- A change of the upper circles leaves the lower ones where they are in the manifold, and puts the
third family in the place of the upper ones. -/
theorem circles_of_upperStep (σ : UpperTriangleStep f s D J D' J') :
    ((range fun i => range (D'.inclusion ∘ D'.lower i)) =
        range fun i => range (D.inclusion ∘ D.lower i)) ∧
      (range fun i => range (D'.inclusion ∘ D'.upper i)) =
        range fun i => range (D.inclusion ∘ σ.third i) :=
  ⟨range_inclusion_circles σ.inclusion_eq.1 σ.lower_eq,
    range_inclusion_circles σ.inclusion_eq.1 σ.upper_eq⟩

/-- A change of the lower circles puts the third family in the place of the lower circles, and
leaves the upper ones where they are. -/
theorem circles_of_lowerStep (σ : LowerTriangleStep f s D J D' J') :
    ((range fun i => range (D'.inclusion ∘ D'.lower i)) =
        range fun i => range (D.inclusion ∘ σ.third i)) ∧
      (range fun i => range (D'.inclusion ∘ D'.upper i)) =
        range fun i => range (D.inclusion ∘ D.upper i) :=
  ⟨range_inclusion_circles σ.inclusion_eq.1 σ.lower_eq,
    range_inclusion_circles σ.inclusion_eq.1 σ.upper_eq⟩

/-- The surface and the basepoint of the two diagrams are the same in the manifold. -/
theorem range_inclusion_eq :
    (UpperTriangleStep f s D J D' J' → range D'.inclusion = range D.inclusion ∧
      D'.inclusion D'.basepoint = D.inclusion D.basepoint) ∧
    (LowerTriangleStep f s D J D' J' → range D'.inclusion = range D.inclusion ∧
      D'.inclusion D'.basepoint = D.inclusion D.basepoint) := by
  have key : ∀ e : D.Surface ≃ₜ D'.Surface, D'.inclusion ∘ e = D.inclusion ∧
      e D.basepoint = D'.basepoint → range D'.inclusion = range D.inclusion ∧
        D'.inclusion D'.basepoint = D.inclusion D.basepoint := fun e ⟨h, hz⟩ =>
    ⟨by rw [← h, e.surjective.range_comp], by rw [← hz, ← h, Function.comp_apply]⟩
  exact ⟨fun σ => key _ σ.inclusion_eq, fun σ => key _ σ.inclusion_eq⟩

/-- The circles of a family of a diagram are as many as its genus. -/
theorem ncard_circles (D : AnalyticDiagram X.orientation) :
    (range fun i => range (D.inclusion ∘ D.lower i)).ncard = D.genus ∧
      (range fun i => range (D.inclusion ∘ D.upper i)).ncard = D.genus := by
  have h := D.isDiagram.isPointed
  exact ⟨(ncard_range_range h.lower_disjoint).trans (by omega),
    (ncard_range_range h.upper_disjoint).trans (by omega)⟩

/-- The diagrams of an upper step have one genus. -/
theorem genus_eq_upper (σ : UpperTriangleStep f s D J D' J') : D'.genus = D.genus := by
  rw [← (ncard_circles D').1, (circles_of_upperStep σ).1, (ncard_circles D).1]

/-- The diagrams of a lower step have one genus. -/
theorem genus_eq_lower (σ : LowerTriangleStep f s D J D' J') : D'.genus = D.genus := by
  rw [← (ncard_circles D').2, (circles_of_lowerStep σ).2, (ncard_circles D).2]

/-- Both diagrams of a step are admissible for its structure, in the form that its flavour needs. -/
theorem isAdmissibleFor_of_step :
    (UpperTriangleStep f s D J D' J' → D.IsAdmissibleFor f s ∧ D'.IsAdmissibleFor f s) ∧
      (LowerTriangleStep f s D J D' J' → D.IsAdmissibleFor f s ∧ D'.IsAdmissibleFor f s) :=
  ⟨UpperTriangleStep.isAdmissibleFor, LowerTriangleStep.isAdmissibleFor⟩

/-- The pair of equivalent families of a step is admissible too: a periodic domain of the two with
no negative multiplicity vanishes. -/
theorem isAdmissibleDiagram_of_upperStep (σ : UpperTriangleStep f s D J D' J') :
    Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ D.upper i)
      (fun i => D.inclusion ∘ σ.third i) {D.inclusion D.basepoint} :=
  have ⟨_, _, _, hK, h⟩ := σ.isAdmissible
  h.isAdmissibleDiagram_pair σ.isPointedTriple hK

/-- The same for a change of the lower circles. -/
theorem isAdmissibleDiagram_of_lowerStep (σ : LowerTriangleStep f s D J D' J') :
    Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ σ.third i) {D.inclusion D.basepoint} :=
  have ⟨_, _, _, hK, h⟩ := σ.isAdmissible
  h.isAdmissibleDiagram_pair σ.isPointedTriple.swap hK

/-- **The admissible triples of the source are those of steps**: when the triple of a change of the
upper circles is admissible in the sense of Definition 8.8 of Ozsváth and Szabó, for a structure on
its four-manifold with the right restrictions, there is a step with this triple. -/
theorem exists_upperStep_of_isTriangleAdmissibleFor (σ : UpperTriangleStep f s D J D' J')
    {f' : Flavour} {s' : X.SpinClass} {K : CharacteristicVector D.lower D.upper σ.third D.basepoint}
    (h₁ : HasRestriction K D.lower D.upper s') (h₂ : HasRestriction K D.lower σ.third s')
    (h₃ : IsTorsionOn K D.upper σ.third) (h : IsTriangleAdmissibleFor K f') :
    ∃ σ' : UpperTriangleStep f' s' D J D' J', σ'.toTripleData = σ.toTripleData :=
  ⟨{ σ with isAdmissible := ⟨K, h₁, h₂, h₃, h.relative⟩ }, rfl⟩

/-- The same for a change of the lower circles. -/
theorem exists_lowerStep_of_isTriangleAdmissibleFor (σ : LowerTriangleStep f s D J D' J')
    {f' : Flavour} {s' : X.SpinClass} {K : CharacteristicVector D.upper D.lower σ.third D.basepoint}
    (h₁ : HasRestriction K D.lower D.upper s') (h₂ : HasRestriction K σ.third D.upper s')
    (h₃ : IsTorsionOn K D.lower σ.third) (h : IsTriangleAdmissibleFor K f') :
    ∃ σ' : LowerTriangleStep f' s' D J D' J', σ'.toTripleData = σ.toTripleData :=
  ⟨{ σ with isAdmissible := ⟨K, h₁, h₂, h₃, h.relative⟩ }, rfl⟩

/-- **The admissibility of a step is what its counts need** (Lemmas 8.9 and 8.10 of the source):
the triple of a step has a structure `K` with the right restrictions such that only finitely many
domains without negative multiplicity differ from a given one by doubly periodic domains on which
`K` has a given value.  Where `K` is torsion on the boundary, the triple is weakly admissible in the
sense of the source. -/
theorem finite_nonneg_translates_of_upperStep (σ : UpperTriangleStep f s D J D' J')
    {F : Finset D.Surface} (hF : ∀ q ∈ F, q ∈ offTriple D.lower D.upper σ.third)
    (hmeet : ∀ p ∈ offTriple D.lower D.upper σ.third,
      ∃ q ∈ F, q ∈ connectedComponentIn (offTriple D.lower D.upper σ.third) p) :
    ∃ K : CharacteristicVector D.lower D.upper σ.third D.basepoint,
      HasRestriction K D.lower D.upper s ∧ HasRestriction K D.lower σ.third s ∧
      IsTorsionOn K D.upper σ.third ∧
      (∀ (E : D.Surface → ℤ) (k : ℤ), {m : F → ℕ | ∃ P₁ P₂ P₃,
        IsDoublyPeriodicDomain D.lower D.upper D.basepoint P₁ ∧
        IsDoublyPeriodicDomain D.upper σ.third D.basepoint P₂ ∧
        IsDoublyPeriodicDomain D.lower σ.third D.basepoint P₃ ∧ K P₁ + K P₂ + K P₃ = k ∧
          ∀ q : F, (m q : ℤ) = E q + (P₁ + P₂ + P₃) q}.Finite) ∧
      ((∀ P P₁ P₂ P₃, IsDoublyPeriodicSum D.lower D.upper σ.third D.basepoint P P₁ P₂ P₃ →
        K P₁ + K P₂ + K P₃ = 0) →
          IsWeaklyAdmissibleTriple D.lower D.upper σ.third D.basepoint) := by
  obtain ⟨K, h₁, h₂, h₃, h⟩ := σ.isAdmissible
  have hT := σ.isPointedTriple
  exact ⟨K, h₁, h₂, h₃, fun E k => (TripleAdmissibleSanity.finite_nonneg_translates hT E hF hmeet).2
    (.inl (h.isWeaklyAdmissibleTripleFor hT)) k,
    fun hK => (isTriangleAdmissibleFor_iff_of_torsion hT hK).1 h⟩

/-- The same for a change of the lower circles. -/
theorem finite_nonneg_translates_of_lowerStep (σ : LowerTriangleStep f s D J D' J')
    {F : Finset D.Surface} (hF : ∀ q ∈ F, q ∈ offTriple D.upper D.lower σ.third)
    (hmeet : ∀ p ∈ offTriple D.upper D.lower σ.third,
      ∃ q ∈ F, q ∈ connectedComponentIn (offTriple D.upper D.lower σ.third) p) :
    ∃ K : CharacteristicVector D.upper D.lower σ.third D.basepoint,
      HasRestriction K D.lower D.upper s ∧ HasRestriction K σ.third D.upper s ∧
      IsTorsionOn K D.lower σ.third ∧
      (∀ (E : D.Surface → ℤ) (k : ℤ), {m : F → ℕ | ∃ P₁ P₂ P₃,
        IsDoublyPeriodicDomain D.upper D.lower D.basepoint P₁ ∧
        IsDoublyPeriodicDomain D.lower σ.third D.basepoint P₂ ∧
        IsDoublyPeriodicDomain D.upper σ.third D.basepoint P₃ ∧ K P₁ + K P₂ + K P₃ = k ∧
          ∀ q : F, (m q : ℤ) = E q + (P₁ + P₂ + P₃) q}.Finite) ∧
      ((∀ P P₁ P₂ P₃, IsDoublyPeriodicSum D.upper D.lower σ.third D.basepoint P P₁ P₂ P₃ →
        K P₁ + K P₂ + K P₃ = 0) →
          IsWeaklyAdmissibleTriple D.upper D.lower σ.third D.basepoint) := by
  obtain ⟨K, h₁, h₂, h₃, h⟩ := σ.isAdmissible
  have hT := σ.isPointedTriple.swap
  exact ⟨K, h₁, h₂, h₃, fun E k => (TripleAdmissibleSanity.finite_nonneg_translates hT E hF hmeet).2
    (.inl (h.isWeaklyAdmissibleTripleFor hT)) k,
    fun hK => (isTriangleAdmissibleFor_iff_of_torsion hT hK).1 h⟩

/-- The map of a step sees its triple, the identification of the surfaces and the path on the output
corner alone, not the structure on the four-manifold that shows the triple admissible: for a triple
that is admissible in the sense of the source it is the map of the source. -/
theorem isMap_congr {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)} :
    (∀ σ σ' : UpperTriangleStep f s D J D' J', σ.toTripleData = σ'.toTripleData →
      σ.surfaceEquiv = σ'.surfaceEquiv → σ.output = σ'.output → (σ.IsMap m ↔ σ'.IsMap m)) ∧
    ∀ σ σ' : LowerTriangleStep f s D J D' J', σ.toTripleData = σ'.toTripleData →
      σ.surfaceEquiv = σ'.surfaceEquiv → σ.output = σ'.output → (σ.IsMap m ↔ σ'.IsMap m) := by
  constructor <;>
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ h₁ h₂ h₃
    subst h₁ h₂ h₃
    rfl

/-- The circles of a diagram are isotopic to themselves off the basepoint. -/
theorem isSmoothCircleIsotopy_circles (D : AnalyticDiagram X.orientation) :
    IsSmoothCircleIsotopy {D.basepoint} D.lower D.lower ∧
      IsSmoothCircleIsotopy {D.basepoint} D.upper D.upper := by
  have h := D.isDiagram
  have hz := (h.isPointed.basepoint_mem 0).2
  have key : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c i)) →
      (Pairwise fun i j => Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j))) →
      D.inclusion D.basepoint ∉ Manifold3.circleSet (fun i => D.inclusion ∘ c i) →
        IsSmoothCircleIsotopy {D.basepoint} c c := fun c hc hd hw =>
    isSmoothCircleIsotopy_refl
      (fun i => PointedDiagram.isSmoothEmbedding_lift h.complexStructure (fun _ => rfl) (hc i))
      (fun i j hij => disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1 (hd hij) ⟨u, rfl⟩
        ⟨v, congrArg D.inclusion (hv.trans hu.symm)⟩)
      fun i => disjoint_singleton_right.2 fun ⟨u, hu⟩ => hw
        (mem_iUnion.2 ⟨i, u, congrArg D.inclusion hu⟩)
  exact ⟨key _ h.lower_isSmoothEmbedding h.isPointed.lower_disjoint fun hm => hz (Or.inl hm),
    key _ h.upper_isSmoothEmbedding h.isPointed.upper_disjoint fun hm => hz (Or.inr hm)⟩

open Bruschlinsky in
/-- The third family of a step spans the same windings on the surface as the circles that it
replaces. -/
theorem windingSpan_third :
    (∀ σ : UpperTriangleStep f s D J D' J',
      windingSpan (range (range ∘ σ.third)) = windingSpan (range (range ∘ D.upper))) ∧
    ∀ σ : LowerTriangleStep f s D J D' J',
      windingSpan (range (range ∘ σ.third)) = windingSpan (range (range ∘ D.lower)) :=
  ⟨fun σ => (windingSpan_eq_of_areEquivalentFamilies (isSmoothCircleIsotopy_circles D).2
      σ.isEquivalent).symm, fun σ => (windingSpan_eq_of_areEquivalentFamilies
        (isSmoothCircleIsotopy_circles D).1 σ.isEquivalent).symm⟩

/-- An identification of the surfaces that commutes with the inclusions is unique. -/
theorem surfaceEquiv_eq {e h : D.Surface ≃ₜ D'.Surface}
    (he : D'.inclusion ∘ e = D.inclusion) (hh : D'.inclusion ∘ h = D.inclusion) : e = h :=
  Homeomorph.ext fun q => D'.isDiagram.complexStructure.isEmbedding.injective
    (congrFun (he.trans hh.symm) q)

/-- All steps between two diagrams identify their surfaces in the same way. -/
theorem surfaceEquiv_eq_surfaceEquiv :
    (∀ σ τ : UpperTriangleStep f s D J D' J', σ.surfaceEquiv = τ.surfaceEquiv) ∧
      ∀ σ τ : LowerTriangleStep f s D J D' J', σ.surfaceEquiv = τ.surfaceEquiv :=
  ⟨fun σ τ => surfaceEquiv_eq σ.inclusion_eq.1 τ.inclusion_eq.1,
    fun σ τ => surfaceEquiv_eq σ.inclusion_eq.1 τ.inclusion_eq.1⟩

/-- Non-example: two diagrams of the three-sphere that differ in the basepoint alone are joined
by no step. -/
theorem exists_isEmpty_steps (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ D D' : AnalyticDiagram (BasedThreeManifold.sphere3 w).orientation,
      ∀ (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) (BasedThreeManifold.sphere3 w).carrier)
        (J : D.StructurePath) (J' : D'.StructurePath),
        IsEmpty (UpperTriangleStep (X := BasedThreeManifold.sphere3 w) f s D J D' J') ∧
          IsEmpty (LowerTriangleStep (X := BasedThreeManifold.sphere3 w) f s D J D' J') := by
  obtain ⟨D, D', h, -, -, -, -, hh, -, -, hne⟩ := exists_diagrams_ne_basepoint
  refine ⟨D, D', fun f s J J' => ⟨⟨fun σ => hne ?_⟩, ⟨fun σ => hne ?_⟩⟩⟩
  · rw [← surfaceEquiv_eq (X := BasedThreeManifold.sphere3 w) σ.inclusion_eq.1 hh]
    exact σ.inclusion_eq.2
  · rw [← surfaceEquiv_eq (X := BasedThreeManifold.sphere3 w) σ.inclusion_eq.1 hh]
    exact σ.inclusion_eq.2

/-- Non-example: the zero path, which is not almost complex, starts no step. -/
theorem isEmpty_steps_zero_path (hg : 0 < D.genus) :
    IsEmpty (UpperTriangleStep f s D (fun _ _ => 0) D' J') ∧
      IsEmpty (LowerTriangleStep f s D (fun _ _ => 0) D' J') :=
  ⟨isEmpty_upperStep_zero_path hg, isEmpty_lowerStep_zero_path hg⟩

/-- Non-example: no step ends at the zero path, as its output path is carried to it. -/
theorem isEmpty_steps_zero_target (hg : 0 < D.genus) (hg' : D'.genus = D.genus) :
    IsEmpty (UpperTriangleStep f s D J D' fun _ _ => 0) ∧
      IsEmpty (LowerTriangleStep f s D J D' fun _ _ => 0) :=
  ⟨isEmpty_upperStep_zero_target hg hg', isEmpty_lowerStep_zero_target hg hg'⟩

/-! ### Maps of steps -/

variable {m m' : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
  D'.homology J' f (D'.spinGenerators s)}

/-- A step has at most one map: the generic choices of two of them meet. -/
theorem upper_isMap_unique (σ : UpperTriangleStep f s D J D' J') (h : σ.IsMap m)
    (h' : σ.IsMap m') : m = m' :=
  FloerTheory.TriangleEdges.isMap_unique_upper σ h h'

/-- The same for a change of the lower circles. -/
theorem lower_isMap_unique (σ : LowerTriangleStep f s D J D' J') (h : σ.IsMap m)
    (h' : σ.IsMap m') : m = m' :=
  FloerTheory.TriangleEdges.isMap_unique_lower σ h h'

/-- The map of a step lowers the level by the multiplicity: it is induced by the level map of the
counts with a top generator in the corner, which sends `[x, i]` to the sum of `c x y n [y, i - n]`,
`n` being the multiplicity of the triangles. -/
theorem upper_exists_levelMap (σ : UpperTriangleStep f s D J D' J') (h : σ.IsMap m) :
    ∃ (J₂ : D.StructurePath) (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) ×
        ↥(Iic (0 : ℤ)) →₀ ZMod 2)
      (K : ℂ → ∀ x : D.SymProduct, TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x),
      IsTopGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint J₂ θ ∧
        InducesOnHomology (levelMap (σ.coefficient K θ) f.levels) m := by
  obtain ⟨J₂, ⟨θ, hθ⟩, hm⟩ := h.exists_path
  obtain ⟨K, hK⟩ := FloerTheory.TriangleEdges.exists_family (hm θ hθ)
  exact ⟨J₂, θ, K, hθ, hK⟩

/-- The same for a change of the lower circles. -/
theorem lower_exists_levelMap (σ : LowerTriangleStep f s D J D' J') (h : σ.IsMap m) :
    ∃ (J₂ : D.StructurePath) (θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) ×
        ↥(Iic (0 : ℤ)) →₀ ZMod 2)
      (K : ℂ → ∀ x : D.SymProduct, TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x),
      IsTopGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint J₂ θ ∧
        InducesOnHomology (levelMap (σ.coefficient K θ) f.levels) m := by
  obtain ⟨J₂, ⟨θ, hθ⟩, hm⟩ := h.exists_path
  obtain ⟨K, hK⟩ := FloerTheory.TriangleEdges.exists_family (hm θ hθ)
  exact ⟨J₂, θ, K, hθ, hK⟩

/-- The levels of the two inputs add up: a term at level `k ≤ 0` in the corner counts at the level
difference `n` the triangles that the term at level zero counts at `n + k`. -/
theorem upper_coefficient_single (σ : UpperTriangleStep f s D J D' J')
    (K : ℂ → ∀ x : D.SymProduct, TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (q : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third))) (k : ↥(Iic (0 : ℤ)))
    (x : D.spinGenerators s) (y : D'.spinGenerators s) (n : ℤ) :
    σ.coefficient K (Finsupp.single (q, k) 1) x y n =
      σ.coefficient K (Finsupp.single (q, ⟨0, self_mem_Iic⟩) 1) x y (n + k) := by
  simp [UpperTriangleStep.coefficient]

/-- The levels of the two inputs add up also for a change of the lower circles. -/
theorem lower_coefficient_single (σ : LowerTriangleStep f s D J D' J')
    (K : ℂ → ∀ x : D.SymProduct, TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (q : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower))) (k : ↥(Iic (0 : ℤ)))
    (x : D.spinGenerators s) (y : D'.spinGenerators s) (n : ℤ) :
    σ.coefficient K (Finsupp.single (q, k) 1) x y n =
      σ.coefficient K (Finsupp.single (q, ⟨0, self_mem_Iic⟩) 1) x y (n + k) := by
  simp [LowerTriangleStep.coefficient]

/-- The crossings of two families of circles in the symmetric product, with levels at most zero. -/
abbrev LevelCrossing {S : Type*} [TopologicalSpace S] {d : ℕ} (γ γ' : Fin d → Circle → S) : Type _ :=
  ↥(torus (range ∘ γ) ∩ torus (range ∘ γ')) × ↥(Iic (0 : ℤ))

/-- The classes of vector fields on a manifold, its structures. -/
abbrev FieldClass (X : BasedThreeManifold) : Type _ :=
  Manifold.VectorFieldClass (𝓡 3) X.carrier

/-- The tangent bundle is trivial: smooth vector fields form a basis at every point. -/
abbrev IsParallelisable (X : BasedThreeManifold) : Prop :=
  ∃ e : Fin 3 → (x : X.carrier) → TangentSpace (𝓡 3) x,
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ

/-- Endomorphisms of the tangent spaces of the symmetric product, for every complex parameter. -/
abbrev PlaneFamily (D : AnalyticDiagram X.orientation) : Type _ :=
  ℂ → ∀ x : D.SymProduct, TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x

/-- **The map for one structure is a part of the map of the whole groups**: no triangle with a term
of a top generator in its corner joins generators with different structures.  The manifold is
parallelisable, as every closed oriented three-manifold is. -/
theorem upper_triangleLevelCount_eq_zero (hX : IsParallelisable X)
    (σ : UpperTriangleStep f s D J D' J') {J₂ : D.StructurePath}
    {θ : LevelCrossing D.upper σ.third →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint J₂ θ)
    {t t' : FieldClass X} (ht : t ≠ t') (x : D.spinGenerators t)
    (y : D'.spinGenerators t') {v : D.SymProduct} (hv : Carries σ.surfaceEquiv v y.1.1) :
    ∀ q ∈ θ.support, ∀ (K : PlaneFamily D) (n : ℤ),
      triangleLevelCount (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) D.basepoint K
        x.1.1 q.1.1 v n = 0 := by
  intro q hq K n
  obtain ⟨e, he⟩ := hX
  obtain ⟨-, M, d, -, hM, -⟩ := hθ
  refine (congrArg (fun A : Set _ => (A.ncard : ZMod 2)) (eq_empty_iff_forall_notMem.2 ?_)).trans
    (by simp)
  rintro u ⟨ψ, -⟩
  exact ht (eq_of_triangle_upper he σ (hM q hq).1 hv ψ x.2 y.2)

/-- The same for a change of the lower circles, with the top generator in the first place. -/
theorem lower_triangleLevelCount_eq_zero (hX : IsParallelisable X)
    (σ : LowerTriangleStep f s D J D' J') {J₂ : D.StructurePath}
    {θ : LevelCrossing σ.third D.lower →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint J₂ θ)
    {t t' : FieldClass X} (ht : t ≠ t') (x : D.spinGenerators t)
    (y : D'.spinGenerators t') {v : D.SymProduct} (hv : Carries σ.surfaceEquiv v y.1.1) :
    ∀ q ∈ θ.support, ∀ (K : PlaneFamily D) (n : ℤ),
      triangleLevelCount (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) D.basepoint K
        q.1.1 x.1.1 v n = 0 := by
  intro q hq K n
  obtain ⟨e, he⟩ := hX
  obtain ⟨-, M, d, -, hM, -⟩ := hθ
  refine (congrArg (fun A : Set _ => (A.ncard : ZMod 2)) (eq_empty_iff_forall_notMem.2 ?_)).trans
    (by simp)
  rintro u ⟨ψ, -⟩
  exact ht (eq_of_triangle_lower he σ (hM q hq).1 hv ψ x.2 y.2)

end Steps

/-! ### The finger moves on the three-sphere -/

section Fingers

open FingerSteps CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves FloerTheory.FingerTriangle
open StabilisationExample (baseSphere)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Example: on the three-sphere the finger of the upper circle of the standard diagram is the third
family of a step, for every flavour and structure. -/
theorem exists_finger_upperStep (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ σ : UpperTriangleStep (X := baseSphere) f s upperBase
      (complexStructurePath upperBase.SymProduct) upperImage
      (complexStructurePath upperImage.SymProduct), σ.third = finger :=
  have h := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.1)
  ⟨upperStep f s h h, rfl⟩

/-- Example: the finger of the lower circle likewise. -/
theorem exists_finger_lowerStep (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ σ : LowerTriangleStep (X := baseSphere) f s lowerBase
      (complexStructurePath lowerBase.SymProduct) lowerImage
      (complexStructurePath lowerImage.SymProduct), σ.third = finger' :=
  have h := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.1)
  ⟨lowerStep f s h h, rfl⟩

/-- Non-example: with another complex structure on the embedded torus the diagram with either finger
is joined to the standard diagram by no step: the two surfaces are identified by a twist, which is
not holomorphic. -/
theorem isEmpty_steps_twisted (f : Flavour) (s : baseSphere.SpinClass) :
    (∀ (J : upperBase.StructurePath) (J' : upperTwisted.StructurePath),
        IsEmpty (UpperTriangleStep (X := baseSphere) f s upperBase J upperTwisted J')) ∧
      ∀ (J : lowerBase.StructurePath) (J' : lowerTwisted.StructurePath),
        IsEmpty (LowerTriangleStep (X := baseSphere) f s lowerBase J lowerTwisted J') := by
  have hu := upperBase.isDiagram.complexStructure.isEmbedding.injective
  have hl := lowerBase.isDiagram.complexStructure.isEmbedding.injective
  have key := FloerTheory.TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)
  exact ⟨fun J J' => ⟨fun σ => key (eq_twist_of_inclusion hu σ.inclusion_eq.1 ▸ σ.holomorphic.1)⟩,
    fun J J' => ⟨fun σ => key (eq_twist_of_inclusion hl σ.inclusion_eq.1 ▸ σ.holomorphic.1)⟩⟩

/-- Value, for the complex structure of the torus: with the top generator of the moved pair, a
single crossing, in the corner a step of that finger counts one triangle from the generator of the
first diagram to that of the second, at level difference zero. -/
theorem exists_upper_coefficient_finger {f : Flavour} {s : baseSphere.SpinClass}
    {J : upperBase.StructurePath} {K : upperImage.StructurePath}
    (σ : UpperTriangleStep (X := baseSphere) f s upperBase J upperImage K) (hσ : σ.third = finger) :
    ∃ q, IsTopGenerator (range ∘ upperBase.upper) (range ∘ σ.third) upperBase.basepoint
        (complexStructurePath upperBase.SymProduct) (Finsupp.single q 1) ∧
      ∀ (x : upperBase.spinGenerators s) (y : upperImage.spinGenerators s) (n : ℤ),
        σ.coefficient (fun _ => complexStructure upperBase.SymProduct) (Finsupp.single q 1) x y n =
          if n = 0 then 1 else 0 := by
  have hθ : thetaCorner ∈ torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third) :=
    hσ ▸ upperTheta.2
  refine ⟨(⟨_, hθ⟩, ⟨0, self_mem_Iic⟩), ?_, fun x y n => ?_⟩
  · have key : ∀ γ : Fin (1 + 1 - 1) → Circle → AngleTorus, γ = finger →
        ∀ h : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ γ),
        IsTopGenerator (range ∘ upperCircle) (range ∘ γ) point
          (complexStructurePath (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single (⟨_, h⟩, ⟨0, Set.self_mem_Iic⟩) 1) := by
      rintro _ rfl h
      exact isTopGenerator_finger h
    exact key _ hσ hθ
  · have he : σ.surfaceEquiv = Homeomorph.refl AngleTorus :=
      surfaceEquiv_eq (X := baseSphere) (D' := upperImage) σ.inclusion_eq.1 rfl
    have hv : vCorner ∈ torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third) :=
      ⟨single_mem_torus ⟨Circle.exp (π - 1), rfl⟩, hσ ▸ single_mem_torus ⟨Circle.exp π, by
        show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
        rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi,
          ← sub_eq_add_neg]⟩⟩
    obtain rfl := eq_upperSource x
    obtain rfl := eq_upperTarget y
    unfold UpperTriangleStep.coefficient
    refine (finsum_eq_single _ ⟨_, hv⟩ fun v hne => absurd (Subtype.ext (eq_vCorner ⟨v.2.1,
      (congrArg (fun c => torus (range ∘ c)) hσ).le v.2.2⟩)) hne).trans ?_
    refine (if_pos (he ▸ (DiagramImageSanity.carries_id_iff _ _).2 rfl)).trans ?_
    refine (Finsupp.sum_single_index (zero_mul _)).trans ((one_mul _).trans ?_)
    rw [add_zero]
    exact (congrArg (fun c : Fin (1 + 1 - 1) → Circle → AngleTorus => triangleLevelCount
      (range ∘ lowerCircle) (range ∘ upperCircle) (range ∘ c) point
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) xCorner thetaCorner
      vCorner n) hσ).trans (triangleLevelCount_finger n)

/-- The same value for the finger of the lower circle, with the top generator in the first place. -/
theorem exists_lower_coefficient_finger {f : Flavour} {s : baseSphere.SpinClass}
    {J : lowerBase.StructurePath} {K : lowerImage.StructurePath}
    (σ : LowerTriangleStep (X := baseSphere) f s lowerBase J lowerImage K)
    (hσ : σ.third = finger') :
    ∃ q, IsTopGenerator (range ∘ σ.third) (range ∘ lowerBase.lower) lowerBase.basepoint
        (complexStructurePath lowerBase.SymProduct) (Finsupp.single q 1) ∧
      ∀ (x : lowerBase.spinGenerators s) (y : lowerImage.spinGenerators s) (n : ℤ),
        σ.coefficient (fun _ => complexStructure lowerBase.SymProduct) (Finsupp.single q 1) x y n =
          if n = 0 then 1 else 0 := by
  have hθ : lowerThetaCorner ∈ torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower) :=
    hσ ▸ lowerTheta.2
  refine ⟨(⟨_, hθ⟩, ⟨0, self_mem_Iic⟩), ?_, fun x y n => ?_⟩
  · have key : ∀ γ : Fin (1 + 1 - 1) → Circle → AngleTorus, γ = finger' →
        ∀ h : lowerThetaCorner ∈ torus (range ∘ γ) ∩ torus (range ∘ lowerCircle),
        IsTopGenerator (range ∘ γ) (range ∘ lowerCircle) (swap point)
          (complexStructurePath (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single (⟨_, h⟩, ⟨0, Set.self_mem_Iic⟩) 1) := by
      rintro _ rfl h
      exact isTopGenerator_finger' h
    exact key _ hσ hθ
  · have he : σ.surfaceEquiv = Homeomorph.refl AngleTorus :=
      surfaceEquiv_eq (X := baseSphere) (D' := lowerImage) σ.inclusion_eq.1 rfl
    have hv : lowerVCorner ∈ torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper) :=
      ⟨hσ ▸ single_mem_torus ⟨Circle.exp π, by
        show swap (AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _) = _
        rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi,
          ← sub_eq_add_neg]
        rfl⟩, single_mem_torus ⟨Circle.exp (π - 1), rfl⟩⟩
    obtain rfl := eq_lowerSource x
    obtain rfl := eq_lowerTarget y
    unfold LowerTriangleStep.coefficient
    refine (finsum_eq_single _ ⟨_, hv⟩ fun v hne => absurd (Subtype.ext (eq_lowerVCorner
      ⟨(congrArg (fun c => torus (range ∘ c)) hσ).le v.2.1, v.2.2⟩)) hne).trans ?_
    refine (if_pos (he ▸ (DiagramImageSanity.carries_id_iff _ _).2 rfl)).trans ?_
    refine (Finsupp.sum_single_index (zero_mul _)).trans ((one_mul _).trans ?_)
    rw [add_zero]
    exact (congrArg (fun c : Fin (1 + 1 - 1) → Circle → AngleTorus => triangleLevelCount
      (range ∘ c) (range ∘ lowerCircle) (range ∘ upperCircle) (swap point)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) lowerThetaCorner xCorner
      lowerVCorner n) hσ).trans (triangleLevelCount_lowerFinger n)

/-- The fingers change the diagrams: the moved circles lie elsewhere in the sphere. -/
theorem range_circles_finger_ne :
    (range fun i => range (upperImage.inclusion ∘ upperImage.upper i)) ≠
        (range fun i => range (upperBase.inclusion ∘ upperBase.upper i)) ∧
      (range fun i => range (lowerImage.inclusion ∘ lowerImage.lower i)) ≠
        range fun i => range (lowerBase.inclusion ∘ lowerBase.lower i) :=
  range_finger_ne

/-- Value: for the complex structure, and a crossing of the moved pair in the corner, a step of the
finger of the upper circle counts one triangle at level difference zero. -/
theorem exists_fingerStep (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    0 < upperBase.genus ∧
      ∃ (σ : UpperTriangleStep (X := baseSphere) f s upperBase
          (complexStructurePath upperBase.SymProduct) upperImage
          (complexStructurePath upperImage.SymProduct))
        (q : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)))
        (x : upperBase.spinGenerators s) (y : upperImage.spinGenerators s),
        σ.third = finger ∧
          σ.coefficient (fun _ => complexStructure upperBase.SymProduct) (Finsupp.single q 1) x y 0
            = 1 := by
  obtain ⟨σ, hσ⟩ := exists_finger_upperStep f s
  obtain ⟨q, -, hc⟩ := exists_upper_coefficient_finger σ hσ
  exact ⟨one_pos, σ, q, upperSource s, upperTarget s, hσ, hc _ _ 0⟩

/-- The same for the finger of the lower circle. -/
theorem exists_fingerStep' (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    0 < lowerBase.genus ∧
      ∃ (σ : LowerTriangleStep (X := baseSphere) f s lowerBase
          (complexStructurePath lowerBase.SymProduct) lowerImage
          (complexStructurePath lowerImage.SymProduct))
        (q : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower)) × ↥(Iic (0 : ℤ)))
        (x : lowerBase.spinGenerators s) (y : lowerImage.spinGenerators s),
        σ.third = finger' ∧
          σ.coefficient (fun _ => complexStructure lowerBase.SymProduct) (Finsupp.single q 1) x y 0
            = 1 := by
  obtain ⟨σ, hσ⟩ := exists_finger_lowerStep f s
  obtain ⟨q, -, hc⟩ := exists_lower_coefficient_finger σ hσ
  exact ⟨one_pos, σ, q, lowerSource s, lowerTarget s, hσ, hc _ _ 0⟩

/-- Value: **the triangle map of the finger of the upper circle** carries the one generator of the
first diagram to that of the second, the crossing next to it, at each level. -/
theorem exists_upper_isMap_finger (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ σ : UpperTriangleStep (X := baseSphere) f s upperBase
      (complexStructurePath upperBase.SymProduct) upperImage
      (complexStructurePath upperImage.SymProduct), σ.third = finger ∧ ∀ m, σ.IsMap m ↔
        InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
          fun p : upperBase.spinGenerators s × f.levels => (upperTarget s, p.2)) m :=
  have h := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.1)
  ⟨upperStep f s h h, rfl, FurtherNotions.GenusOneTriangles.isMap_upperStep_iff h h⟩

/-- The same value for the triangle map of the finger of the lower circle. -/
theorem exists_lower_isMap_finger (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ σ : LowerTriangleStep (X := baseSphere) f s lowerBase
      (complexStructurePath lowerBase.SymProduct) lowerImage
      (complexStructurePath lowerImage.SymProduct), σ.third = finger' ∧ ∀ m, σ.IsMap m ↔
        InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
          fun p : lowerBase.spinGenerators s × f.levels => (lowerTarget s, p.2)) m :=
  have h := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.1)
  ⟨lowerStep f s h h, rfl, FurtherNotions.GenusOneTriangles.isMap_lowerStep_iff h h⟩

/-- Value: the finger of the upper circle has a triangle map, and that map is an isomorphism. -/
theorem exists_upper_isMap_bijective (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ σ : UpperTriangleStep (X := baseSphere) f s upperBase
        (complexStructurePath upperBase.SymProduct) upperImage
        (complexStructurePath upperImage.SymProduct),
      σ.third = finger ∧ ∃ m, σ.IsMap m ∧ Function.Bijective m :=
  have ⟨m, hm, h⟩ := FurtherNotions.GenusOneTriangles.exists_bijective_isMap_upperStep_iff f s
  ⟨_, rfl, m, (h m).2 rfl, hm⟩

/-- So has the finger of the lower circle. -/
theorem exists_lower_isMap_bijective (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ σ : LowerTriangleStep (X := baseSphere) f s lowerBase
        (complexStructurePath lowerBase.SymProduct) lowerImage
        (complexStructurePath lowerImage.SymProduct),
      σ.third = finger' ∧ ∃ m, σ.IsMap m ∧ Function.Bijective m :=
  have ⟨m, hm, h⟩ := FurtherNotions.GenusOneTriangles.exists_bijective_isMap_lowerStep_iff f s
  ⟨_, rfl, m, (h m).2 rfl, hm⟩

end Fingers

/-! ### A triangle map in genus zero -/

section GenusZero

open FloerTheory.TriangleChainMaps
open StabilisationExample (baseSphere base)
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- In genus zero the path on the diagram is generic: there is one. -/
theorem mem_genericPaths_genus_zero (J : base.StructurePath) : J ∈ GenericPaths base := by
  obtain ⟨J₀, h⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  exact (funext fun r => funext fun x => ContinuousLinearMap.ext fun v => funext fun k =>
    k.elim0 : J₀ = J) ▸ h

/-- Example: the diagram of genus zero of the three-sphere is joined to itself by a step with no
circles in the third family, and the triangle map of that step is the identity: `Θ` sits at level
zero and the one triangle has multiplicity zero. -/
theorem exists_upper_isMap_id (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (J : base.StructurePath) :
    ∃ σ : UpperTriangleStep (X := baseSphere) f s base J base J, σ.IsMap LinearMap.id := by
  obtain ⟨τ, hV, hg⟩ := exists_triangleData
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere f s := ⟨base, J, rfl,
    SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, mem_genericPaths_genus_zero J⟩
  let σ : UpperTriangleStep f s n.diagram n.path n.diagram n.path :=
    { toTripleData := τ
      surfaceEquiv := Homeomorph.refl _
      holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies_eq := ⟨rfl, rfl⟩
      inclusion_eq := ⟨rfl, rfl⟩
      lower_eq := rfl
      upper_eq := congrArg range (funext fun i => i.elim0)
      isEquivalent := (funext fun i => i.elim0 : base.upper = τ.third) ▸ Relation.ReflTransGen.refl
      isAdmissible := ⟨zeroVector, fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm,
        fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm, fun _ _ => rfl,
        isTriangleAdmissibleFor f _⟩
      output := J
      intertwines := intertwinesPaths_self J
      isNearlySymmetric := by
        rw [hV, hg]
        exact ⟨isNearlySymmetricPathFor_empty _ J, isNearlySymmetricPathFor_empty _ J⟩ }
  have e : levelMap (pointCoefficient fun x y : n.diagram.spinGenerators s =>
      Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels = LinearMap.id :=
    SphereVertices.levelMap_carries_id _ _
  exact ⟨σ, (FloerTheory.TriangleStepTests.isMap_upper_iff σ rfl LinearMap.id).2
    (e ▸ InducesOnHomology.id)⟩

/-- Example: the same step as a change of the lower circles has the identity as its map, with
`Θ` in the first place of the triangle. -/
theorem exists_lower_isMap_id (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (J : base.StructurePath) :
    ∃ σ : LowerTriangleStep (X := baseSphere) f s base J base J, σ.IsMap LinearMap.id := by
  obtain ⟨τ, hV, hg⟩ := exists_triangleData
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere f s := ⟨base, J, rfl,
    SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, mem_genericPaths_genus_zero J⟩
  let σ : LowerTriangleStep f s n.diagram n.path n.diagram n.path :=
    { toTripleData := τ
      surfaceEquiv := Homeomorph.refl _
      holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies_eq := ⟨rfl, rfl⟩
      inclusion_eq := ⟨rfl, rfl⟩
      lower_eq := congrArg range (funext fun i => i.elim0)
      upper_eq := rfl
      isEquivalent := (funext fun i => i.elim0 : base.lower = τ.third) ▸ Relation.ReflTransGen.refl
      isAdmissible := ⟨zeroVector, fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm,
        fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm, fun _ _ => rfl,
        isTriangleAdmissibleFor f _⟩
      output := J
      intertwines := intertwinesPaths_self J
      isNearlySymmetric := by
        rw [hV, hg]
        exact ⟨isNearlySymmetricPathFor_empty _ J, isNearlySymmetricPathFor_empty _ J⟩ }
  have e : levelMap (pointCoefficient fun x y : n.diagram.spinGenerators s =>
      Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels = LinearMap.id :=
    SphereVertices.levelMap_carries_id _ _
  exact ⟨σ, (FloerTheory.TriangleStepTests.isMap_lower_iff σ rfl LinearMap.id).2
    (e ▸ InducesOnHomology.id)⟩

open SphereVertices (frameClass)

/-- Value: in genus zero the map of a change of the upper circles is what the matching of the
generators by the surfaces induces, at level difference zero. -/
theorem upper_isMap_iff_genus_zero {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n n' : FloerVertex X f s}
    (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) (h0 : n.diagram.genus = 0)
    (m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
      n'.diagram.homology n'.path f (n'.diagram.spinGenerators s)) :
    σ.IsMap m ↔ InducesOnHomology (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) m :=
  FloerTheory.TriangleStepTests.isMap_upper_iff σ h0 m

/-- The same value for a change of the lower circles. -/
theorem lower_isMap_iff_genus_zero {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n n' : FloerVertex X f s}
    (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) (h0 : n.diagram.genus = 0)
    (m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
      n'.diagram.homology n'.path f (n'.diagram.spinGenerators s)) :
    σ.IsMap m ↔ InducesOnHomology (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) m :=
  FloerTheory.TriangleStepTests.isMap_lower_iff σ h0 m

/-- Example and non-example: on the three-sphere, in the minus flavour, the identity is the map of
a step and zero is not. -/
theorem exists_upper_isMap_id_not_zero : ∃ (J : base.StructurePath)
    (σ : UpperTriangleStep (X := baseSphere) Flavour.minus frameClass base J base J),
    σ.IsMap LinearMap.id ∧ ¬ σ.IsMap 0 := by
  obtain ⟨J⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  obtain ⟨σ, h⟩ := exists_upper_isMap_id Flavour.minus frameClass J
  have : Nonempty ↥(base.spinGenerators frameClass) :=
    SphereDiagram.spinGenerators_nonempty.to_subtype
  have hL : Flavour.minus.levels.Nonempty := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  refine ⟨J, σ, h, fun h0 => ?_⟩
  have e := InducesOnHomology.id (L := Flavour.minus.levels)
    (cG := fun x y : ↥(base.spinGenerators frameClass) => levelCount SymmetricProductSpace.mk
      (range ∘ base.lower) (range ∘ base.upper) base.basepoint J x.1.1 y.1.1)
  have hu := upper_isMap_unique σ h h0
  refine FloerTheory.TriangleStepTests.not_inducesOnHomology_id_zero
    (G := ↥(base.spinGenerators frameClass)) hL
    (SphereDiagram.levelDifferential_levelCount_eq_zero base rfl J _ _) ?_
  exact hu ▸ e

/-- The same for a change of the lower circles. -/
theorem exists_lower_isMap_id_not_zero : ∃ (J : base.StructurePath)
    (σ : LowerTriangleStep (X := baseSphere) Flavour.minus frameClass base J base J),
    σ.IsMap LinearMap.id ∧ ¬ σ.IsMap 0 := by
  obtain ⟨J⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  obtain ⟨σ, h⟩ := exists_lower_isMap_id Flavour.minus frameClass J
  have : Nonempty ↥(base.spinGenerators frameClass) :=
    SphereDiagram.spinGenerators_nonempty.to_subtype
  have hL : Flavour.minus.levels.Nonempty := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  refine ⟨J, σ, h, fun h0 => ?_⟩
  have e := InducesOnHomology.id (L := Flavour.minus.levels)
    (cG := fun x y : ↥(base.spinGenerators frameClass) => levelCount SymmetricProductSpace.mk
      (range ∘ base.lower) (range ∘ base.upper) base.basepoint J x.1.1 y.1.1)
  have hu := lower_isMap_unique σ h h0
  refine FloerTheory.TriangleStepTests.not_inducesOnHomology_id_zero
    (G := ↥(base.spinGenerators frameClass)) hL
    (SphereDiagram.levelDifferential_levelCount_eq_zero base rfl J _ _) ?_
  exact hu ▸ e

end GenusZero

end TriangleStepSanity

end FloerAnalysis

end
