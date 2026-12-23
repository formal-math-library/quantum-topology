import Canon.BlobComplex.CollaredGluing.Sanity
import Canon.BlobComplex.Fields
import Canon.PL.Groupoid
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.BlobComplex.Interior
import Canon.Lemmas.ChainFactorization.Gluing.GluedManifold
import Canon.Lemmas.QuantisationTheory.BlobBoundary.Gluing
import Canon.Models.ChainFactorization.BlobGluing.Torus
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for compact manifolds, gluings and collar maps

* The interval, the balls and the circle are compact manifolds, the line is none.
* The boundary of the interval is its two ends, that of a ball the sphere, that of the circle is
  empty, and that of a disjoint union the disjoint union of the boundaries.
* A boundary has no boundary.  The boundary of `M ∪_Y M'` is that of the rests: it is glued
  from them along `∂Y`; that of a manifold glued to itself is the boundary outside the two seams.
* Gluing the ends of the interval gives the circle; the circle cannot be glued to itself.
* In dimension `0` a manifold is discrete and a gluing decomposition is a bijection; there is one
  exactly between homeomorphic manifolds.
* A collar can be attached to an end of the interval.
* Simplices, convex bodies and the boundaries of simplices are compact manifolds; a manifold has
  one dimension and the circle is no surface.
* The box is glued in two steps from four balls, two of them meeting along the graph of
  `exp (-1 / z²) sin (1 / z)`, and the torus from the square in two steps, where the four corners
  become one point.
* The compact piecewise linear manifolds in `ℝᴺ` are manifolds, with the boundary given by their
  half-space parametrisations; so a bent segment in the plane is one, with its ends for boundary.
* A compact space with a piecewise linear atlas on the half-space is a manifold, with the same
  boundary; in dimension `0` the manifolds are exactly the compact piecewise linear ones.
* Decompositions compose; from a closed manifold there are only homeomorphisms.
-/

noncomputable section

open Set Topology

namespace BlobComplex.ManifoldSanity

/-- The standard ball. -/
def ball (k : ℕ) : Manifold (k + 1) where
  carrier := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  compactSpace := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  isTopologicalManifold := TopManifold.isTopologicalManifold_closedBall

/-- The line is no compact manifold. -/
theorem not_exists_real : ¬∃ X : Manifold 1, Nonempty (X ≃ₜ ℝ) :=
  fun ⟨_, ⟨e⟩⟩ => not_compactSpace_iff.2 inferInstance e.compactSpace

/-- The boundary of the interval is its two ends. -/
theorem boundary_interval (x : unitInterval) :
    (x : interval) ∈ range interval.boundaryIncl ↔ x = 0 ∨ x = 1 := by
  refine (Set.ext_iff.1 (Subtype.range_coe (s := TopManifold.boundary 1 unitInterval)) x).trans ?_
  rw [TopManifold.boundary_unitInterval]
  simp

/-- The boundary of the standard ball is the sphere. -/
theorem boundary_ball (k : ℕ) (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (x : ball k) ∈ range (ball k).boundaryIncl ↔ ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  refine (Set.ext_iff.1 (Subtype.range_coe
    (s := TopManifold.boundary (k + 1) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)))
      x).trans ?_
  rw [TopManifold.boundary_closedBall]
  rfl

/-- The circle has no boundary. -/
theorem isEmpty_boundary_circle : IsEmpty circle.boundary :=
  ⟨fun x => TopManifold.boundary_unitAddCircle.subset x.2⟩

/-- A boundary has no boundary. -/
theorem isEmpty_boundary_boundary {k : ℕ} (X : Manifold (k + 2)) : IsEmpty X.boundary.boundary :=
  ⟨fun x => (TopManifold.boundary_eq_empty_of_forall_exists_chart (n := k + 1) (X := X.boundary)
    TopManifold.exists_chart_boundary).subset x.2⟩

/-- Glued along `Y`, two manifolds have for boundary exactly what their rests become, and this
boundary is glued from the rests. -/
theorem boundary_glued {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (W : p.GluedAlong p') :
    range W.total.boundaryIncl = range (BoundaryPart.restsMap W) ∧
      Nonempty (GluingSequence (p.rest.sum p'.rest) W.total.boundary) := by
  obtain ⟨W₀, h₀⟩ := BoundaryPart.exists_gluedAlong (p := p) (p' := p')
  obtain ⟨e, he⟩ := CollaredGluingSanity.glued_unique W₀ W
  have h : W.total.boundarySet = range (BoundaryPart.restsMap W) := by
    rw [← Manifold.image_boundarySet e, h₀, ← range_comp]
    exact congrArg range (funext fun r => he _)
  obtain ⟨g, -⟩ := BoundaryPart.exists_restsGluing W h
  exact ⟨Subtype.range_coe.trans h, ⟨g⟩⟩

/-- The boundary of a disjoint union is the disjoint union of the boundaries. -/
theorem boundarySum_apply {k : ℕ} (X Y : Manifold (k + 1)) (x : X.boundary) (y : Y.boundary) :
    (X.boundarySum Y (Sum.inl x)).1 = Sum.inl x.1 ∧
      (X.boundarySum Y (Sum.inr y)).1 = Sum.inr y.1 :=
  ⟨rfl, rfl⟩

/-- The interval is a ball, the circle is none. -/
theorem isBall_ball_and_not_circle (k : ℕ) : (ball k).IsBall ∧ ¬circle.IsBall := by
  refine ⟨⟨Homeomorph.refl _⟩, fun ⟨e⟩ => ?_⟩
  let v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h : v ∈ TopManifold.boundary 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [TopManifold.boundary_closedBall]
    simp [v]
  exact isEmpty_boundary_circle.false
    ⟨e.symm v, (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.symm.isOpenEmbedding v).2 h⟩

/-- The glued ends coincide, other points do not. -/
theorem closeUp_proj (x : unitInterval) :
    closeUp.proj (0 : unitInterval) = closeUp.proj (1 : unitInterval) ∧
      (closeUp.proj x = closeUp.proj (0 : unitInterval) → x = 0 ∨ x = 1) := by
  refine ⟨(closeUp.proj_eq_iff _ _).2 (Or.inr ⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩), fun h => ?_⟩
  rcases (closeUp.proj_eq_iff _ _).1 h with h | ⟨_, ⟨h, -⟩ | ⟨h, -⟩⟩
  exacts [Or.inl h, Or.inl h, Or.inr h]

/-- A gluing along a seam with a point in it really identifies points: the two copies of such a
point are different and become one. -/
theorem not_injective_proj : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W),
    Nonempty g.seam → ¬ Function.Injective g.proj := by
  rintro k X W g ⟨p⟩ hinj
  have h := hinj ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))
  exact Set.disjoint_iff_forall_ne.1 g.disjoint_range (mem_range_self p) (mem_range_self p)
    (Subtype.ext h)

/-- The identification is injective on each copy of the seam: it folds no copy onto itself. -/
theorem proj_fst_injective : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W),
    Function.Injective fun p => g.proj (g.fst p).1 := by
  intro k X W g p q h
  rcases (g.proj_eq_iff _ _).1 h with h | ⟨r, ⟨-, hy⟩ | ⟨hx, -⟩⟩
  exacts [g.fst_injective (Subtype.ext h),
    (Set.disjoint_left.1 g.disjoint_range ⟨q, rfl⟩ ⟨r, (Subtype.ext hy).symm⟩).elim,
    (Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨r, (Subtype.ext hx).symm⟩).elim]

/-- The circle cannot be glued along a non-empty seam. -/
theorem isEmpty_seam {W : Manifold 1} (g : Gluing circle W) : IsEmpty g.seam :=
  ⟨fun p => isEmpty_boundary_circle.false (g.fst p)⟩

/-- The interval glued to the circle, as a decomposition, maps by the covering. -/
theorem proj_closeUp (x : unitInterval) :
    (GluingSequence.glue closeUp (.homeo (Homeomorph.refl circle))).proj x =
      ((x : ℝ) : UnitAddCircle) :=
  rfl

/-- In dimension `0` a decomposition is a bijection. -/
theorem proj_bijective_zero : ∀ {X W : Manifold 0} (h : GluingSequence X W),
    Function.Bijective h.proj
  | _, _, .homeo e => e.bijective

/-- In dimension `0` the decompositions exist exactly between homeomorphic manifolds. -/
theorem nonempty_sequence_zero : ∀ X W : Manifold 0,
    Nonempty (GluingSequence X W) ↔ Nonempty (X ≃ₜ W) := fun _ _ =>
  ⟨fun ⟨h⟩ => ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h.proj (proj_bijective_zero h)) h.proj.continuous⟩,
    fun ⟨e⟩ => ⟨.homeo e⟩⟩

/-- A manifold of dimension `0` is discrete. -/
theorem discreteTopology_zero : ∀ X : Manifold 0, DiscreteTopology X :=
  fun X => X.isTopologicalManifold.discreteTopology

/-- Only boundary points are identified by a gluing. -/
theorem glue_interior_injective :
    ∀ {X W : Manifold 1} (g : Gluing X W) (x y : X), x ∉ range X.boundaryIncl →
      g.proj x = g.proj y → x = y := by
  intro X W g x y hx h
  rcases (g.proj_eq_iff x y).1 h with h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩
  exacts [h, (hx ⟨g.fst p, h.symm⟩).elim, (hx ⟨g.snd p, h.symm⟩).elim]

/-- The interval `[0, 2]`. -/
def doubled : Manifold 1 where
  carrier := Icc (0 : ℝ) 2
  isTopologicalManifold :=
    TopManifold.isTopologicalManifold_unitInterval.of_homeomorph
      (iccHomeoI (0 : ℝ) 2 two_pos).symm

/-- Attaching a collar to the end `1` of the interval. -/
def attachEnd : Gluing (interval.sum point.prodInterval) doubled where
  seam := point
  fst := ⟨fun _ => ⟨Sum.inl (1 : unitInterval),
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl (1 : unitInterval)).2
      (by rw [TopManifold.boundary_unitInterval]; simp)⟩, continuous_const⟩
  snd := ⟨fun _ => ⟨Sum.inr (PUnit.unit, (0 : unitInterval)),
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inr
      ((PUnit.unit, (0 : unitInterval)) : PUnit × unitInterval)).2 ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (Homeomorph.punitProd unitInterval).symm.isOpenEmbedding (0 : unitInterval)).2
          (by rw [TopManifold.boundary_unitInterval]; simp))⟩, continuous_const⟩
  fst_injective := Function.injective_of_subsingleton (α := PUnit) _
  snd_injective := Function.injective_of_subsingleton (α := PUnit) _
  disjoint_range := Set.disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨Sum.elim (fun t : unitInterval => (⟨t, t.2.1, by linarith [t.2.2]⟩ : Icc (0 : ℝ) 2))
      fun q : PUnit × unitInterval => ⟨1 + q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩,
    continuous_sumElim.2 ⟨by fun_prop, by fun_prop⟩⟩
  proj_surjective x := by
    obtain ⟨x, hx⟩ := x
    rcases le_total x 1 with h | h
    · exact ⟨Sum.inl (⟨x, hx.1, h⟩ : unitInterval), rfl⟩
    · exact ⟨Sum.inr (PUnit.unit, (⟨x - 1, by linarith, by linarith [hx.2]⟩ : unitInterval)),
        Subtype.ext (by show 1 + (x - 1) = x; ring)⟩
  proj_eq_iff x y := by
    constructor
    · intro h
      have h := congrArg Subtype.val h
      rcases x with (x : unitInterval) | ⟨⟨⟩, (x : unitInterval)⟩ <;>
        rcases y with (y : unitInterval) | ⟨⟨⟩, (y : unitInterval)⟩
      · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
      · change (x : ℝ) = 1 + y at h
        refine Or.inr ⟨PUnit.unit, Or.inl ⟨congrArg Sum.inl (Subtype.ext ?_),
          congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))⟩⟩
        · show (x : ℝ) = 1; linarith [x.2.2, y.2.1]
        · show (y : ℝ) = 0; linarith [x.2.2, y.2.1]
      · change 1 + (x : ℝ) = y at h
        refine Or.inr ⟨PUnit.unit, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_)),
          congrArg Sum.inl (Subtype.ext ?_)⟩⟩
        · show (x : ℝ) = 0; linarith [y.2.2, x.2.1]
        · show (y : ℝ) = 1; linarith [y.2.2, x.2.1]
      · change 1 + (x : ℝ) = 1 + y at h
        exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Subtype.ext (add_left_cancel h))))
    · rintro (rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact Subtype.ext (add_zero 1).symm
      · exact Subtype.ext (add_zero 1)

/-- A standard simplex is homeomorphic to the ball, its faces going to the sphere. -/
private theorem exists_homeomorph_stdSimplex (k : ℕ) :
    ∃ e : stdSimplex ℝ (Fin (k + 1 + 1)) ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      ∀ x, ‖(e x).1‖ = 1 ↔ ∃ j, x.1 j = 0 := by
  have hcont (i : Fin (k + 1)) : Continuous fun y : EuclideanSpace ℝ (Fin (k + 1)) => y i :=
    PiLp.continuous_apply 2 _ i
  have hsum : Continuous fun y : EuclideanSpace ℝ (Fin (k + 1)) => ∑ i, y i := by
    first
      | exact continuous_finset_sum _ fun i _ => hcont i
      | fun_prop
  have hsx (x : stdSimplex ℝ (Fin (k + 1 + 1))) :
      x.1 0 + ∑ i : Fin (k + 1), x.1 i.succ = 1 :=
    (Fin.sum_univ_succ x.1).symm.trans x.2.2
  let s : Set (EuclideanSpace ℝ (Fin (k + 1))) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}
  let f : stdSimplex ℝ (Fin (k + 1 + 1)) → s := fun x =>
    ⟨WithLp.toLp 2 fun i => x.1 i.succ, fun i => x.2.1 i.succ, by
      have h0 : 0 ≤ x.1 0 := x.2.1 0
      have h := hsx x
      show ∑ i : Fin (k + 1), x.1 i.succ ≤ 1
      linarith⟩
  let g : s → Fin (k + 1 + 1) → ℝ := fun y =>
    Fin.cons (α := fun _ => ℝ) (1 - ∑ i, y.1 i) fun i => y.1 i
  have g0 (y : s) : g y 0 = 1 - ∑ i, y.1 i := by
    first
      | rfl
      | simp [g]
  have gs (y : s) (i : Fin (k + 1)) : g y i.succ = y.1 i := by
    first
      | rfl
      | simp [g]
  have hg (y : s) : g y ∈ stdSimplex ℝ (Fin (k + 1 + 1)) := by
    have h1 : ∑ i, y.1 i ≤ 1 := y.2.2
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact le_of_le_of_eq (sub_nonneg.2 h1) (g0 y).symm
      · exact le_of_le_of_eq (y.2.1 j) (gs y j).symm
    · rw [Fin.sum_univ_succ, g0]
      simp only [gs]
      exact sub_add_cancel _ _
  have hgf (x : stdSimplex ℝ (Fin (k + 1 + 1))) (i : Fin (k + 1 + 1)) : g (f x) i = x.1 i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := hsx x
      have h0 : g (f x) 0 = 1 - ∑ i : Fin (k + 1), x.1 i.succ := g0 (f x)
      linarith
    · exact gs (f x) j
  have hx (i : Fin (k + 1 + 1)) :
      Continuous fun x : stdSimplex ℝ (Fin (k + 1 + 1)) => x.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have hfc : Continuous f :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin (k + 1) => hx i.succ)).subtype_mk _
  have hgc : Continuous g := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : Continuous fun y : s => 1 - ∑ i, y.1 i :=
        continuous_const.sub (hsum.comp continuous_subtype_val)
      exact h.congr fun y => (g0 y).symm
    · have h : Continuous fun y : s => y.1 j := (hcont j).comp continuous_subtype_val
      exact h.congr fun y => (gs y j).symm
  let c : stdSimplex ℝ (Fin (k + 1 + 1)) ≃ₜ s :=
    { toFun := f
      invFun := fun y => ⟨g y, hg y⟩
      left_inv := fun x => Subtype.ext (funext (hgf x))
      right_inv := fun y => Subtype.ext (PiLp.ext (gs y))
      continuous_toFun := hfc
      continuous_invFun := hgc.subtype_mk _ }
  haveI : CompactSpace (stdSimplex ℝ (Fin (k + 1 + 1))) := by
    first
      | infer_instance
      | exact isCompact_iff_compactSpace.1 (isCompact_stdSimplex _)
      | exact isCompact_iff_compactSpace.1 (isCompact_stdSimplex _ _)
  have hk : IsCompact s := isCompact_iff_compactSpace.2 c.compactSpace
  have hc : Convex ℝ s := by
    intro y hy z hz a b ha hb hab
    have e (i : Fin (k + 1)) : (a • y + b • z) i = a * y i + b * z i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun i => ?_, ?_⟩
    · exact le_of_le_of_eq (add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i)))
        (e i).symm
    · have hy2 : ∑ i, y i ≤ 1 := hy.2
      have hz2 : ∑ i, z i ≤ 1 := hz.2
      have h1 := mul_le_mul_of_nonneg_left hy2 ha
      have h2 := mul_le_mul_of_nonneg_left hz2 hb
      show ∑ i, (a • y + b • z) i ≤ 1
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
  let u : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun r => WithLp.toLp 2 fun _ => r
  have happ (y : EuclideanSpace ℝ (Fin (k + 1))) (ε r : ℝ) (i : Fin (k + 1)) :
      (y + ε • u r) i = y i + ε * r := by
    first
      | (simp [u]; done)
      | rfl
  have hpert (y : EuclideanSpace ℝ (Fin (k + 1))) (hy : y ∈ interior s)
      (v : EuclideanSpace ℝ (Fin (k + 1))) : ∃ ε : ℝ, 0 < ε ∧ y + ε • v ∈ s := by
    have hl : Continuous fun t : ℝ => y + t • v := by fun_prop
    have hm : (fun t : ℝ => y + t • v) ⁻¹' interior s ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage hl).mem_nhds (by
        show y + (0 : ℝ) • v ∈ interior s
        simpa only [zero_smul, add_zero] using hy)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hm
    have hb : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have h2 : y + (ε / 2) • v ∈ interior s := h hb
    exact ⟨ε / 2, half_pos hε, interior_subset h2⟩
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin (k + 1)) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by
    rw [Set.setOf_and, Set.setOf_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcont i)).inter
      (isOpen_lt hsum continuous_const)
  have hint : interior s =
      {y : EuclideanSpace ℝ (Fin (k + 1)) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by
    refine Set.Subset.antisymm (fun y hy => ⟨fun i => ?_, ?_⟩)
      (interior_maximal (fun y hy => ⟨fun i => (hy.1 i).le, hy.2.le⟩) ho)
    · obtain ⟨ε, hε, h⟩ := hpert y hy (u (-1))
      have h0 : 0 ≤ y i + ε * (-1) := le_of_le_of_eq (h.1 i) (happ y ε (-1) i)
      show 0 < y i
      linarith
    · obtain ⟨ε, hε, h⟩ := hpert y hy (u 1)
      have hl : ∑ i, y i < ∑ i, (y + ε • u 1) i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
          show y i < (y + ε • u 1) i
          rw [happ]
          linarith
      exact lt_of_lt_of_le hl h.2
  have hn : (interior s).Nonempty := by
    rw [hint]
    refine ⟨u (1 / ((k : ℝ) + 2)), fun i => ?_, ?_⟩
    · show 0 < 1 / ((k : ℝ) + 2)
      positivity
    · show ∑ _i : Fin (k + 1), 1 / ((k : ℝ) + 2) < 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one (by positivity)]
      push_cast
      linarith
  obtain ⟨h, -, h₂, h₃⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hk.isBounded
  rw [hk.isClosed.closure_eq] at h₂
  refine ⟨(c.trans (h.image s)).trans (Homeomorph.setCongr h₂), fun x => ?_⟩
  have hsph : ‖h (f x).1‖ = 1 ↔ (f x).1 ∈ frontier s := by
    rw [← mem_sphere_zero_iff_norm, ← h₃]
    exact h.injective.mem_set_image
  refine Iff.trans hsph ?_
  rw [hk.isClosed.frontier_eq, hint]
  have hsum1 := hsx x
  constructor
  · rintro ⟨-, hni⟩
    by_contra hne
    have hp (j : Fin (k + 1 + 1)) : 0 < x.1 j :=
      lt_of_le_of_ne (x.2.1 j) fun h => hne ⟨j, h.symm⟩
    refine hni ⟨fun i => hp i.succ, ?_⟩
    show ∑ i : Fin (k + 1), x.1 i.succ < 1
    linarith [hp 0]
  · rintro ⟨j, hj⟩
    refine ⟨(f x).2, fun hi => ?_⟩
    revert hj
    refine Fin.cases (fun h0 => ?_) (fun i hi' => ?_) j
    · have h0' : x.1 0 = 0 := h0
      have h1 : ∑ i : Fin (k + 1), x.1 i.succ < 1 := hi.2
      linarith
    · have h1 : 0 < x.1 i.succ := hi.1 i
      exact h1.ne' hi'

/-- A standard simplex is a compact manifold and a ball. -/
theorem exists_manifold_stdSimplex (k : ℕ) :
    ∃ X : Manifold (k + 1), Nonempty (X ≃ₜ stdSimplex ℝ (Fin (k + 2))) ∧ X.IsBall := by
  obtain ⟨e, -⟩ := exists_homeomorph_stdSimplex k
  exact ⟨ball k, ⟨e.symm⟩, ⟨Homeomorph.refl _⟩⟩

/-- The boundary of a simplex, the simplest closed polyhedral manifold, is a compact manifold
without boundary. -/
theorem exists_manifold_simplexBoundary (k : ℕ) :
    ∃ X : Manifold (k + 1), IsEmpty X.boundary ∧
      Nonempty (X ≃ₜ {x : Fin (k + 3) → ℝ | x ∈ stdSimplex ℝ (Fin (k + 3)) ∧ ∃ j, x j = 0}) := by
  obtain ⟨f, hf⟩ : ∃ f : stdSimplex ℝ (Fin (k + 3)) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
      ∀ x, ‖(f x).1‖ = 1 ↔ ∃ j, x.1 j = 0 := exists_homeomorph_stdSimplex (k + 1)
  let S : Set (Fin (k + 3) → ℝ) := {x | x ∈ stdSimplex ℝ (Fin (k + 3)) ∧ ∃ j, x j = 0}
  let a : S → stdSimplex ℝ (Fin (k + 3)) := fun x => ⟨x.1, x.2.1⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    fun y => ⟨y.1, Metric.sphere_subset_closedBall y.2⟩
  have hb : Continuous b := continuous_subtype_val.subtype_mk _
  have hfa (x : S) : (f (a x)).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    mem_sphere_zero_iff_norm.2 ((hf (a x)).2 x.2.2)
  have hfb (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) : (f.symm (b y)).1 ∈ S := by
    refine ⟨(f.symm (b y)).2, (hf _).1 ?_⟩
    rw [f.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 y.2
  let e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    { toFun := fun x => ⟨(f (a x)).1, hfa x⟩
      invFun := fun y => ⟨(f.symm (b y)).1, hfb y⟩
      left_inv := fun x => by
        have h := congrArg Subtype.val (f.symm_apply_apply (a x))
        exact Subtype.ext h
      right_inv := fun y => by
        have h := congrArg Subtype.val (f.apply_symm_apply (b y))
        exact Subtype.ext h
      continuous_toFun := (continuous_subtype_val.comp (f.continuous.comp ha)).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (f.symm.continuous.comp hb)).subtype_mk _ }
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = k + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let X : Manifold (k + 1) :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1
      compactSpace := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
      isTopologicalManifold := .of_chartedSpace_euclideanSpace }
  refine ⟨X, ⟨fun x => ?_⟩, ⟨e.symm⟩⟩
  exact (TopManifold.boundary_eq_empty_of_forall_exists_chart fun y : X =>
    ⟨chartAt (EuclideanSpace ℝ (Fin (k + 1))) y, mem_chart_source _ y⟩).subset x.2

/-- A compact convex body is a compact manifold and a ball, and its boundary is its frontier. -/
theorem exists_manifold_convexBody (k : ℕ) (s : Set (EuclideanSpace ℝ (Fin (k + 1))))
    (hc : Convex ℝ s) (hne : (interior s).Nonempty) (hs : IsCompact s) :
    ∃ (X : Manifold (k + 1)) (e : X ≃ₜ s), X.IsBall ∧
      ∀ x : X, x ∈ range X.boundaryIncl ↔ (e x).1 ∈ frontier s := by
  obtain ⟨h, -, h₂, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hs.isBounded
  rw [hs.isClosed.closure_eq] at h₂
  let f : s ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    (h.image s).trans (Homeomorph.setCongr h₂)
  let X : Manifold (k + 1) :=
    { carrier := s
      compactSpace := isCompact_iff_compactSpace.1 hs
      isTopologicalManifold := TopManifold.isTopologicalManifold_closedBall.of_homeomorph f.symm }
  refine ⟨X, Homeomorph.refl _, ⟨f⟩, fun x => ?_⟩
  refine (Set.ext_iff.1 (Subtype.range_coe (s := TopManifold.boundary (k + 1) s)) x).trans ?_
  rw [TopManifold.boundary_of_convex hc hne hs.isBounded hs.isClosed]
  rfl

/-- The boundary of the square consists of its four edges, corners included. -/
theorem boundary_square (s t : unitInterval) :
    ((s, t) : interval.prodInterval) ∈ range interval.prodInterval.boundaryIncl ↔
      s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 := by
  refine (Set.ext_iff.1 (Subtype.range_coe
    (s := TopManifold.boundary 2 (unitInterval × unitInterval))) (s, t)).trans ?_
  rw [TopManifold.IsTopologicalManifold.boundary_prod_unitInterval (k := 1)
    TopManifold.isTopologicalManifold_unitInterval, TopManifold.boundary_unitInterval]
  simp [or_assoc]

/-- A non-empty manifold has one dimension. -/
theorem dim_unique : ∀ (k m : ℕ) (X : Manifold k) (Y : Manifold m), Nonempty X →
    Nonempty (X ≃ₜ Y) → k = m := fun _ _ X Y hX ⟨e⟩ => by
  haveI := hX
  exact ((Y.isTopologicalManifold.of_homeomorph e.symm).dim_unique X.isTopologicalManifold).symm

/-- The circle is no surface. -/
theorem not_exists_surface_circle : ¬∃ X : Manifold 2, Nonempty (X ≃ₜ Circle) :=
  fun ⟨X, ⟨e⟩⟩ => TopManifold.not_isTopologicalManifold_two_circle
    (X.isTopologicalManifold.of_homeomorph e)

open ChainFactorization.BlobGluing in
/-- The box is decomposed into four balls: the first step makes the two halves, the second the
box, and the composite is the inclusion of each cell. -/
theorem ball_decomposition_box :
    (cellA.manifold.IsBall ∧ cellB.manifold.IsBall ∧ cellC.manifold.IsBall ∧
        cellD.manifold.IsBall) ∧
      (∀ x : cellA.manifold, (decomposition.proj (Sum.inl (Sum.inl x))).1 = x.1) ∧
      (∀ x : cellB.manifold, (decomposition.proj (Sum.inl (Sum.inr x))).1 = x.1) ∧
      (∀ x : cellC.manifold, (decomposition.proj (Sum.inr (Sum.inl x))).1 = x.1) ∧
      (∀ x : cellD.manifold, (decomposition.proj (Sum.inr (Sum.inr x))).1 = x.1) ∧
      ∀ z : ℝ, z ≠ 0 → wave z = Real.exp (-(1 / z ^ 2)) * Real.sin (1 / z) :=
  ⟨⟨cellA.isBall, cellB.isBall, cellC.isBall, cellD.isBall⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

open ChainFactorization.BlobGluing in
/-- The cells cover the box. -/
theorem ball_decomposition_box_surjective : Function.Surjective decomposition.proj :=
  decomposition.proj_surjective

open ChainFactorization.BlobGluing in
/-- The square glued in two steps to the torus maps by the two coverings. -/
theorem proj_torusDecomposition (s t : unitInterval) :
    torusDecomposition.proj ((s, t) : square) = (((s : ℝ) : UnitAddCircle), ((t : ℝ) : UnitAddCircle)) :=
  rfl

open ChainFactorization.BlobGluing in
/-- Some decomposition identifies three different points, as at the corners of the square. -/
theorem exists_triple_point : ∃ (X W : Manifold 2) (h : GluingSequence X W) (a b c : X),
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ h.proj a = h.proj b ∧ h.proj a = h.proj c := by
  refine ⟨square, torus, torusDecomposition, ((0 : unitInterval), (0 : unitInterval)),
    ((1 : unitInterval), (0 : unitInterval)), ((0 : unitInterval), (1 : unitInterval)),
    fun h => zero_ne_one (congrArg (fun q : unitInterval × unitInterval => q.1) h),
    fun h => zero_ne_one (congrArg (fun q : unitInterval × unitInterval => q.2) h),
    fun h => one_ne_zero (congrArg (fun q : unitInterval × unitInterval => q.1) h), ?_, ?_⟩
  · exact Prod.ext (AddCircle.coe_period 1).symm rfl
  · exact Prod.ext rfl (AddCircle.coe_period 1).symm

/-- A single gluing identifies at most two points. -/
theorem proj_eq_two : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (a b c : X),
    g.proj a = g.proj b → g.proj a = g.proj c → a = b ∨ a = c ∨ b = c := by
  intro k X W g a b c hb hc
  have hd := Set.disjoint_left.1 g.disjoint_range
  rcases (g.proj_eq_iff a b).1 hb with h | ⟨p, hp⟩
  · exact Or.inl h
  rcases (g.proj_eq_iff a c).1 hc with h | ⟨q, hq⟩
  · exact Or.inr (Or.inl h)
  right; right
  rcases hp with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ <;> rcases hq with ⟨ha', hc'⟩ | ⟨ha', hc'⟩
  · rw [hb', hc', g.fst_injective (Subtype.ext (ha.symm.trans ha'))]
  · exact (hd ⟨p, Subtype.ext (ha.symm.trans ha')⟩ ⟨q, rfl⟩).elim
  · exact (hd ⟨q, Subtype.ext (ha'.symm.trans ha)⟩ ⟨p, rfl⟩).elim
  · rw [hb', hc', g.snd_injective (Subtype.ext (ha.symm.trans ha'))]

/-- Decompositions compose, and their maps with them. -/
theorem proj_append : ∀ {k : ℕ} {X Z W : Manifold k} (h : GluingSequence X Z)
    (h' : GluingSequence Z W) (x : X), (h.append h').proj x = h'.proj (h.proj x)
  | _, _, _, _, .homeo _, .homeo _, _ => rfl
  | _, _, _, _, .homeo _, .glue _ _, _ => rfl
  | _, _, _, _, .glue g h, h', x => proj_append h h' (g.proj x)

/-- From a manifold without boundary a decomposition identifies nothing. -/
theorem proj_bijective_of_isEmpty_boundary : ∀ {k : ℕ} {X W : Manifold (k + 1)}
    (h : GluingSequence X W), IsEmpty X.boundary → Function.Bijective h.proj
  | _, _, _, .homeo e, _ => e.bijective
  | _, X, W, .glue (Z := Z) g h, hX => by
    have hg : Function.Injective g.proj := fun x y hxy => by
      rcases (g.proj_eq_iff x y).1 hxy with h | ⟨p, -⟩
      exacts [h, (hX.false (g.fst p)).elim]
    let e : X ≃ₜ Z := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective g.proj ⟨hg, g.proj_surjective⟩) g.proj.continuous
    have hZ : IsEmpty Z.boundary := ⟨fun z => hX.false ((Manifold.boundaryMap e).symm z)⟩
    exact (proj_bijective_of_isEmpty_boundary h hZ).comp ⟨hg, g.proj_surjective⟩

/-- The circle is not decomposed into the interval. -/
theorem isEmpty_sequence_circle_interval : IsEmpty (GluingSequence circle interval) :=
  ⟨fun h => by
    let e : circle ≃ₜ interval := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective h.proj (proj_bijective_of_isEmpty_boundary h isEmpty_boundary_circle))
      h.proj.continuous
    exact isEmpty_boundary_circle.false ((Manifold.boundaryMap e).symm
      ⟨(0 : unitInterval), TopManifold.boundary_unitInterval.symm.subset (by simp)⟩)⟩

/-- A piecewise linear parametrisation of a part of `S ⊆ ℝᴺ`: an open set of the closed half-space,
taken homeomorphically onto an open part of `S`, and agreeing at each point with one of finitely
many affine maps. -/
structure PLChart (n : ℕ) [NeZero n] {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N))) where
  /-- The parameters. -/
  dom : Set (EuclideanHalfSpace n)
  isOpen_dom : IsOpen dom
  /-- The parametrisation. -/
  toFun : dom → S
  isOpenEmbedding : IsOpenEmbedding toFun
  /-- The affine pieces. -/
  pieces : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))
  exists_piece : ∀ w : dom, ∃ a ∈ pieces, (toFun w : EuclideanSpace ℝ (Fin N)) = a w.1.1

/-- A compact piecewise linear manifold in `ℝᴺ`, possibly with boundary. -/
def IsCompactPLManifold (n : ℕ) [NeZero n] {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsCompact S ∧ ∀ x : S, ∃ φ : PLChart n S, x ∈ range φ.toFun

/-- The compact piecewise linear manifolds are manifolds, and their boundary consists of the
points parametrised by the bounding hyperplane. -/
theorem exists_manifold_of_isCompactPLManifold {k N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : IsCompactPLManifold (k + 1) S) :
    ∃ (X : Manifold (k + 1)) (e : X ≃ₜ S), ∀ (φ : PLChart (k + 1) S) (w : φ.dom),
      e.symm (φ.toFun w) ∈ range X.boundaryIncl ↔ w.1.1 0 = 0 := by
  have chart : ∀ (φ : PLChart (k + 1) S) (w : φ.dom),
      ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace (k + 1)),
        φ.toFun w ∈ Φ.source ∧ Φ (φ.toFun w) = w.1 := fun φ w => by
    have : Nonempty φ.dom := ⟨w⟩
    let Φ := φ.isOpen_dom.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    exact ⟨Φ.lift_openEmbedding φ.isOpenEmbedding, ⟨w, mem_univ _, rfl⟩,
      Φ.lift_openEmbedding_apply φ.isOpenEmbedding⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1
  have hM : TopManifold.IsTopologicalManifold (k + 1) S :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => by
      obtain ⟨φ, w, rfl⟩ := hS.2 x
      obtain ⟨Φ, hΦ, -⟩ := chart φ w
      exact ⟨Φ, hΦ⟩
  refine ⟨⟨S, hM⟩, Homeomorph.refl _, fun φ w => ?_⟩
  refine (Set.ext_iff.1 (Subtype.range_coe (s := TopManifold.boundary (k + 1) S))
    (φ.toFun w)).trans ?_
  obtain ⟨Φ, hΦ, h⟩ := chart φ w
  refine ⟨fun hx => ?_, fun h0 => ⟨Φ, hΦ, by rw [h]; exact h0⟩⟩
  by_contra h0
  refine (hM.mem_boundary_iff _).1 hx
    ⟨Φ.trans (EuclideanHalfSpace.expChart (k + 1)).symm, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨hΦ, ?_⟩
  show 0 < (Φ (φ.toFun w)).1 0
  rw [h]
  exact lt_of_le_of_ne w.1.2 (Ne.symm h0)

open scoped _root_.Manifold in
/-- A compact piecewise linear manifold, by an atlas on the half-space, is a manifold, and its
boundary is the boundary of the atlas. -/
theorem exists_manifold_of_isPLManifold {k : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    [PL.IsPLManifold (𝓡∂ (k + 1)) M] :
    ∃ (X : Manifold (k + 1)) (e : X ≃ₜ M),
      ∀ x : X, x ∈ range X.boundaryIncl ↔ e x ∈ (𝓡∂ (k + 1)).boundary M := by
  have hM : TopManifold.IsTopologicalManifold (k + 1) M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace (k + 1)) x, mem_chart_source _ x⟩
  refine ⟨⟨M, hM⟩, Homeomorph.refl _, fun x => ?_⟩
  refine (Set.ext_iff.1 (Subtype.range_coe (s := TopManifold.boundary (k + 1) M)) x).trans ?_
  rw [TopManifold.boundary_eq_modelBoundary]
  rfl

open scoped _root_.Manifold in
/-- In dimension `0` every manifold has a piecewise linear atlas. -/
theorem exists_isPLManifold_zero (X : Manifold 0) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 0)) X,
      @PL.IsPLManifold _ _ _ _ _ (𝓡 0) X _ C := by
  have := discreteTopology_zero X
  let C : ChartedSpace (EuclideanSpace ℝ (Fin 0)) X := ChartedSpace.ofDiscreteTopology
  refine ⟨C, @PL.IsPLManifold.mk _ _ _ _ _ _ _ _ C ⟨?_⟩⟩
  intro e e' _ _
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩ <;>
    exact PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
      (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _)

/-- The point of the tent over `x`. -/
def tentPoint (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, |x|]

/-- The tent, a bent segment in the plane. -/
def tent : Set (EuclideanSpace ℝ (Fin 2)) := tentPoint '' Icc (-1) 1

theorem continuous_tentPoint : Continuous tentPoint := by unfold tentPoint; fun_prop

/-- The parameter `v` in the closed half-line. -/
def param (v : ℝ) (hv : 0 ≤ v) : EuclideanHalfSpace 1 := ⟨WithLp.toLp 2 fun _ => v, hv⟩

theorem sign_mul_mem_Icc {s : ℝ} (hs : s = 1 ∨ s = -1) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    s * v ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := hv
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-- The parametrisation of the tent without one end that sends `0` to the other end and runs over
the bend. -/
def tentChart (s : ℝ) (hs : s = 1 ∨ s = -1) : PLChart 1 tent where
  dom := {t | t.1 0 < 2}
  isOpen_dom := isOpen_lt (by fun_prop) continuous_const
  toFun t := ⟨tentPoint (s * (t.1.1 0 - 1)),
    mem_image_of_mem _ (sign_mul_mem_Icc hs ⟨by linarith [t.1.2],
      by linarith [show t.1.1 0 < 2 from t.2]⟩)⟩
  isOpenEmbedding := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    let U : Set tent := {p | s * p.1 0 < 1}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have key : ∀ p : tent, p.1 0 ∈ Icc (-1 : ℝ) 1 ∧ tentPoint (p.1 0) = p.1 := by
      rintro ⟨_, x, hx, rfl⟩
      simpa [tentPoint] using hx
    let e : {t : EuclideanHalfSpace 1 | t.1 0 < 2} ≃ₜ U :=
      { toFun := fun t => ⟨⟨tentPoint (s * (t.1.1 0 - 1)),
            mem_image_of_mem _ (sign_mul_mem_Icc hs ⟨by linarith [t.1.2],
              by linarith [show t.1.1 0 < 2 from t.2]⟩)⟩,
          show s * (s * (t.1.1 0 - 1)) < 1 by
            rw [← mul_assoc, hs2]; linarith [show t.1.1 0 < 2 from t.2]⟩
        invFun := fun p => ⟨param (s * p.1.1 0 + 1)
            (by linarith [(sign_mul_mem_Icc hs (key p.1).1).1]),
          show s * p.1.1 0 + 1 < 2 by linarith [show s * p.1.1 0 < 1 from p.2]⟩
        left_inv := fun t => Subtype.ext (Subtype.ext (PiLp.ext fun i => by
          fin_cases i
          show s * (s * (t.1.1 0 - 1)) + 1 = t.1.1 0
          rw [← mul_assoc, hs2]; ring))
        right_inv := fun p => Subtype.ext (Subtype.ext (by
          show tentPoint (s * (s * p.1.1 0 + 1 - 1)) = p.1.1
          rw [add_sub_cancel_right, ← mul_assoc, hs2, one_mul]
          exact (key p.1).2))
        continuous_toFun :=
          ((continuous_tentPoint.comp (by fun_prop : Continuous
            fun t : {t : EuclideanHalfSpace 1 | t.1 0 < 2} => s * (t.1.1 0 - 1))).subtype_mk
              _).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact Continuous.subtype_mk (by fun_prop) _ }
    exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  pieces := open scoped Classical in
    Finset.image
      (fun v : EuclideanSpace ℝ (Fin 2) =>
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap.smulRight v
          ).toAffineMap + AffineMap.const ℝ _ (-v))
      {!₂[s, 1], !₂[s, -1]}
  exists_piece t := by
    classical
    rcases le_total 1 (t.1.1 0) with h | h
    · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), ?_⟩
      ext i; fin_cases i <;> rcases hs with rfl | rfl <;>
        simp [tentPoint, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (1 : ℝ)] <;> ring
    · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        ?_⟩
      ext i; fin_cases i <;> rcases hs with rfl | rfl <;>
        simp [tentPoint, abs_of_nonpos (sub_nonpos.2 h), abs_sub_comm (1 : ℝ)] <;> ring

/-- The parameter `v` of the tent. -/
def tentParam (v : ℝ) (h : 0 ≤ v) (h' : v < 2) :
    {t : EuclideanHalfSpace 1 | t.1 0 < 2} := ⟨param v h, h'⟩

theorem tentChart_tentParam {s : ℝ} (hs : s = 1 ∨ s = -1) (v : ℝ) (h : 0 ≤ v) (h' : v < 2) :
    ((tentChart s hs).toFun (tentParam v h h')).1 = tentPoint (s * (v - 1)) :=
  rfl

/-- The tent is a compact piecewise linear manifold. -/
theorem isCompactPLManifold_tent : IsCompactPLManifold 1 tent := by
  refine ⟨isCompact_Icc.image continuous_tentPoint, ?_⟩
  rintro ⟨_, x, ⟨h₁, h₂⟩, rfl⟩
  by_cases hx : x < 1
  · exact ⟨tentChart 1 (Or.inl rfl), tentParam (x + 1) (by linarith) (by linarith),
      Subtype.ext ((tentChart_tentParam _ _ _ _).trans (by norm_num))⟩
  · exact ⟨tentChart (-1) (Or.inr rfl), tentParam (1 - x) (by linarith) (by linarith),
      Subtype.ext ((tentChart_tentParam _ _ _ _).trans (by norm_num))⟩

/-- As a manifold the tent has its two ends for boundary, and its bend is no boundary point. -/
theorem exists_manifold_tent :
    ∃ (X : Manifold 1) (e : X ≃ₜ tent), ∀ x : tent,
      e.symm x ∈ range X.boundaryIncl ↔
        x.1 = !₂[(-1 : ℝ), 1] ∨ x.1 = !₂[(1 : ℝ), 1] := by
  obtain ⟨X, e, h⟩ := exists_manifold_of_isCompactPLManifold isCompactPLManifold_tent
  refine ⟨X, e, fun ⟨_, x, hx, hp⟩ => ?_⟩
  subst hp
  have ends : (tentPoint x = !₂[(-1 : ℝ), 1] ∨ tentPoint x = !₂[(1 : ℝ), 1]) ↔
      x = -1 ∨ x = 1 := by
    constructor
    · rintro (h | h)
      · exact Or.inl (by
          simpa [tentPoint] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h)
      · exact Or.inr (by
          simpa [tentPoint] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h)
    · rintro (rfl | rfl) <;> simp [tentPoint]
  rw [ends]
  by_cases h1 : x < 1
  · have hp : (tentChart 1 (Or.inl rfl)).toFun (tentParam (x + 1) (by linarith [hx.1])
        (by linarith)) = ⟨tentPoint x, x, hx, rfl⟩ :=
      Subtype.ext ((tentChart_tentParam _ _ _ _).trans (by norm_num))
    rw [← hp]
    refine (h _ _).trans (show x + 1 = 0 ↔ _ from ?_)
    simp [h1.ne, add_eq_zero_iff_eq_neg]
  · have hx1 : x = 1 := le_antisymm hx.2 (not_lt.1 h1)
    have hp : (tentChart (-1) (Or.inr rfl)).toFun (tentParam 0 le_rfl two_pos)
        = ⟨tentPoint x, x, hx, rfl⟩ :=
      Subtype.ext ((tentChart_tentParam _ _ _ _).trans (by norm_num [hx1]))
    rw [← hp]
    exact (h _ _).trans (iff_of_true rfl (Or.inr hx1))

/-- A point of a manifold glued to itself is a boundary point exactly when it comes from a boundary
point that lies in a copy of the seam at most over the rim. -/
theorem mem_boundary_gluing_iff {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (w : W) :
    w ∈ W.boundarySet ↔ ∃ x : X.boundary, g.proj x.1 = w ∧
      ∀ p : g.seam, g.fst p = x ∨ g.snd p = x → p ∈ g.seam.rim := by
  rw [QuantisationTheory.BlobBoundary.boundarySet_gluing g]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, fun p hp => by_contra fun hr =>
      hx (hp.imp (fun h => ⟨p, hr, h⟩) fun h => ⟨p, hr, h⟩)⟩
  · rintro ⟨x, rfl, hx⟩
    refine ⟨x, ?_, rfl⟩
    rintro (⟨p, hr, h⟩ | ⟨p, hr, h⟩)
    exacts [hr (hx p (Or.inl h)), hr (hx p (Or.inr h))]

end BlobComplex.ManifoldSanity

end
