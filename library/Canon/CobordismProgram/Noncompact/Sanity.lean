import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.CobordismCategory
import Canon.Bordism.Higher.FoldedStrip
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Postcompose
import Canon.CobordismProgram.Noncompact
import Canon.Lemmas.CobordismProgram.NoncompactDent
import Canon.Lemmas.CobordismProgram.NoncompactModels
import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.MonoidalFunEval
import Mathlib.Topology.Connected.Basic

/-!
# Tests for the noncompact part of the two-dimensional bordisms

* The disc as a 2-morphism from the circle to the empty 1-manifold (the cap, counit of the
  duality) and the saddle (its unit) belong to the noncompact part, and so does a dented disc,
  whose height has a local minimum.
* The disc from the empty 1-manifold to the circle does not, and neither does its union with the
  cap, in which the other component meets the source, nor does a closed torus.
* The condition depends on the surface alone; for an orientation bundle it is the source's.
* Objects and 1-morphisms all belong to it, a circle among them, and so does every composite in
  the direction of the 2-morphisms of cells that belong to it.
* Its evaluation at the point is the evaluation of all framed bordisms, restricted.
-/

noncomputable section

namespace CobordismProgram.NoncompactSanity

open CategoryTheory Opposite Simplicial HigherCat HigherBord Bundle

/-- A vertex of the level `(1, 1)` comes from the noncompact part exactly when it has the
condition on tuples. -/
theorem inPart_iff (σ : FramedSquare) :
    (∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = σ) ↔ IsNoncompactTuple σ :=
  ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun h => ⟨⟨σ, h⟩, rfl⟩⟩

/-- The cells of a surface cut out by one equation. -/
theorem mem_cell_levelSurface {k : Fin 2 → ℕ} {I : ∀ i, IntSimplex (k i) 0}
    {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ} (h : CutsOutSurface I G)
    (L : levelSurface I G → ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ (x : levelSurface I G) u, fderiv ℝ G (x.1.1, x.1.2.1) u = 0 → L x u = 0 → u = 0)
    (hc : Continuous fun p : levelSurface I G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => L p.1 p.2)
    (s : ExtSimplex 0) (lo hi : ∀ i, Fin (k i + 1)) (p : (ℕ → ℝ) × (Fin 2 → ℝ)) :
    p ∈ cellFibre I (StrSimplex.levelSurface I G h L hL hc).graphInf s lo hi ↔
      (∃ v, extendZero 1 v = p.1 ∧ G (v, p.2) = 0) ∧
        ∀ i, (I i).a (lo i) s < p.2 i ∧ p.2 i < (I i).b (hi i) s := by
  refine (and_congr_left' (mem_support_levelSurface h L hL hc (p.1, p.2, s))).trans ?_
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i =>
    ⟨lt_of_le_of_lt ((I i).a_mono _ _ (Fin.zero_le _) s) (h.2 i).1,
      lt_of_lt_of_le (h.2 i).2 ((I i).b_mono _ _ (Fin.le_last _) s)⟩⟩, h.2⟩⟩

/-- A surface `a H² + b X² = Y` with `a < 0` flows down to every lower cut. -/
theorem reachesSource_quadric {a b : ℝ} (ha : a < 0)
    (h : CutsOutSurface squareIntervals (foldQuadric a b 0 1))
    (L : levelSurface squareIntervals (foldQuadric a b 0 1) →
      ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ (x : levelSurface squareIntervals (foldQuadric a b 0 1)) u,
      fderiv ℝ (foldQuadric a b 0 1) (x.1.1, x.1.2.1) u = 0 → L x u = 0 → u = 0)
    (hc : Continuous fun p : levelSurface squareIntervals (foldQuadric a b 0 1) ×
      ((Fin 1 → ℝ) × (Fin 2 → ℝ)) => L p.1 p.2) :
    ReachesSource squareIntervals (StrSimplex.levelSurface _ _ h L hL hc).graphInf := by
  intro s lo hi _ p hp
  obtain ⟨⟨v, hv, hG⟩, hb⟩ := (mem_cell_levelSurface h L hL hc s lo hi p).1 hp
  by_cases hle : p.2 1 ≤ (squareIntervals 1).b (lo 1) s
  · exact ⟨p, mem_connectedComponentIn hp, hle⟩
  obtain ⟨S, hS, hpS, ⟨q, hqS, hqc⟩, hsub⟩ := exists_descending_set ha v p.2 hG (not_le.1 hle)
  rw [hv] at hpS
  refine ⟨q, hS.subset_connectedComponentIn hpS (fun y hy => ?_) hqS, hqc⟩
  obtain ⟨hy0, hx, hlow, hup⟩ := hsub y hy
  refine (mem_cell_levelSurface h L hL hc s lo hi y).2 ⟨hy0, Fin.forall_fin_two.2 ⟨hx ▸ hb 0,
    ((squareIntervals 1).lt _ s).trans_le hlow, hup.trans_lt (hb 1).2⟩⟩

/-- The disc from the circle to the empty 1-manifold is in the noncompact part. -/
theorem counit_inPart :
    ∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = PBordFrGamma.dualityCounit :=
  (inPart_iff _).2 fun _ => reachesSource_quadric (by norm_num) _ _ _ _

/-- The saddle from the identity to the evaluation followed by its adjoint is in it. -/
theorem unit_inPart :
    ∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = PBordFrGamma.dualityUnit 1 :=
  (inPart_iff _).2 fun _ => reachesSource_quadric (by norm_num) _ _ _ _

/-- A connected surface with a local minimum of the height belongs to the part as soon as it
reaches the source: circles may be born in it. -/
theorem dent_inPart :
    ∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = dentSquare := by
  refine (inPart_iff _).2 fun β s lo hi hle p hp => ?_
  obtain ⟨⟨v, hv, hG⟩, hb⟩ := (mem_cell_levelSurface isCutSurface_dent _ _ _ s lo hi p).1 hp
  by_cases hc : p.2 1 ≤ (squareIntervals 1).b (lo 1) s
  · exact ⟨p, mem_connectedComponentIn hp, hc⟩
  have hc' := not_le.1 hc
  have hlo : (lo 1 : ℕ) = 0 ∧ (hi 1 : ℕ) = 1 := by
    have h1 := (hb 1).2
    have h2 := (abs_lt_of_dentEquation hG (lt_of_le_of_lt ((squareIntervals 1).a_mono _ _
      (Fin.zero_le _) s) (hb 1).1)).2.2
    revert hc' h1
    generalize lo 1 = a
    generalize hi 1 = b
    fin_cases a <;> fin_cases b <;> intros <;>
      simp_all [squareIntervals, IntSimplex.constPair] <;> linarith
  have hl : lo 1 = 0 := Fin.ext hlo.1
  have hh : hi 1 = Fin.last _ := Fin.ext hlo.2
  rw [hl] at hc'
  obtain ⟨S, hS, hpS, ⟨q, hqS, hq1⟩, hsub⟩ := exists_preconnected_dent v p.2 hG hc'
  rw [hv] at hpS
  refine ⟨q, hS.subset_connectedComponentIn hpS (fun y hy => ?_) hqS, hl ▸ hq1⟩
  obtain ⟨hy0, hx, hlow, hup⟩ := hsub y hy
  refine (mem_cell_levelSurface isCutSurface_dent _ _ _ s lo hi y).2
    ⟨hy0, Fin.forall_fin_two.2
      ⟨?_, hl ▸ hh ▸ ⟨hlow, hup.trans_lt (show (3 / 5 : ℝ) < 1 by norm_num)⟩⟩⟩
  have hp0 := hb 0
  have hpx := (hsub _ hpS).2.1
  revert hp0
  generalize lo 0 = a
  generalize hi 0 = b
  fin_cases a <;> fin_cases b <;> intros <;>
    simp_all [squareIntervals, IntSimplex.constPair] <;> constructor <;> linarith

/-- The first cuts of both directions. -/
def first : ∀ i, Fin (((![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i).len + 1) := fun _ => 0

/-- The last cuts of both directions. -/
def final : ∀ i, Fin (((![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i).len + 1) := fun _ => Fin.last _

/-- The cell between the first and the last cuts is the open unit square. -/
theorem box_first_final {t : Fin 2 → ℝ} (s : ExtSimplex 0) :
    (∀ i, (squareIntervals i).a (first i) s < t i ∧ t i < (squareIntervals i).b (final i) s) ↔
      (0 < t 0 ∧ t 0 < 1) ∧ 0 < t 1 ∧ t 1 < 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.forall_fin_two.2 h⟩

/-- The disc from the empty 1-manifold to the circle is not in the noncompact part. -/
theorem cup_not_inPart :
    ¬ ∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = cupSquare := by
  rw [inPart_iff]
  intro h
  let s := ExtSimplex.vertex (0 : Fin 1)
  let p : (ℕ → ℝ) × (Fin 2 → ℝ) := (extendZero 1 ![1 / 2], ![1 / 2, 1 / 2])
  have hp : p ∈ cellFibre squareIntervals (cupSquare.1.2 0) s first final := by
    refine (mem_cell_levelSurface isCutSurface_cup _ _ _ s first final p).2
      ⟨⟨_, rfl, ?_⟩, (box_first_final s).2 ?_⟩ <;> norm_num [p, foldQuadric]
  obtain ⟨q, hq, hq1⟩ := h 0 s first final (fun _ => Fin.zero_le _) p hp
  obtain ⟨⟨v, -, hG⟩, -⟩ := (mem_cell_levelSurface isCutSurface_cup _ _ _ s first final q).1
    (connectedComponentIn_subset _ _ hq)
  have hq1' : q.2 1 ≤ 1 / 4 := hq1
  simp only [foldQuadric] at hG
  nlinarith [sq_nonneg (v 0 - 1 / 2), sq_nonneg (q.2 0 - 1 / 2)]

/-- The two discs have points over the source. -/
theorem discs_meet_source :
    ∃ q ∈ cellFibre squareIntervals (discsSquare.1.2 0) (ExtSimplex.vertex 0) first final,
      q.2 1 ≤ 1 / 4 := by
  refine ⟨(extendZero 1 ![1 / 2 + Real.sqrt (3 / 64)], ![1 / 2, 1 / 4]),
    (mem_cell_levelSurface isCutSurface_twoDiscs _ _ _ _ first final _).2
      ⟨⟨_, rfl, ?_⟩, (box_first_final _).2 ?_⟩, ?_⟩ <;>
    norm_num [twoDiscs, Real.sq_sqrt, div_pow]

/-- A component that misses the source keeps a bordism out, whatever the others do. -/
theorem discs_not_inPart :
    ¬ ∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = discsSquare := by
  rw [inPart_iff]
  intro h
  let s := ExtSimplex.vertex (0 : Fin 1)
  let p : (ℕ → ℝ) × (Fin 2 → ℝ) := (extendZero 1 ![1 / 2], ![1 / 2, 5 / 8])
  have hp : p ∈ cellFibre squareIntervals (discsSquare.1.2 0) s first final := by
    refine (mem_cell_levelSurface isCutSurface_twoDiscs _ _ _ s first final p).2
      ⟨⟨_, rfl, ?_⟩, (box_first_final s).2 ?_⟩ <;> norm_num [p, twoDiscs]
  obtain ⟨q, hq, hq1⟩ := h 0 s first final (fun _ => Fin.zero_le _) p hp
  have hq1' : q.2 1 ≤ 1 / 4 := hq1
  obtain ⟨y, hy, hy1⟩ := (isPreconnected_connectedComponentIn (x := p)
      (F := cellFibre squareIntervals (discsSquare.1.2 0) s first final)).intermediate_value hq
    (mem_connectedComponentIn hp) (f := fun y => y.2 1)
    ((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousOn
    (show (1 / 2 : ℝ) ∈ Set.Icc (q.2 1) (p.2 1) from ⟨by linarith, by norm_num [p]⟩)
  obtain ⟨⟨v, -, hG⟩, -⟩ := (mem_cell_levelSurface isCutSurface_twoDiscs _ _ _ s first final y).1
    (connectedComponentIn_subset _ _ hy)
  simp only [twoDiscs, show y.2 1 = 1 / 2 from hy1] at hG
  nlinarith [sq_nonneg (v 0 - 1 / 2), sq_nonneg (y.2 0 - 1 / 2)]

/-- The closed torus, which has no point over either cut, is not in the noncompact part. -/
theorem torus_not_inPart :
    ¬ ∃ q : ((PBordFrNcGamma.obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌,
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) q :
        FramedSquare) = torusSquare := by
  rw [inPart_iff]
  intro h
  let s := ExtSimplex.vertex (0 : Fin 1)
  let p : (ℕ → ℝ) × (Fin 2 → ℝ) := (extendZero 1 ![1 / 2], ![1 / 2, 5 / 8])
  have hp : p ∈ cellFibre squareIntervals (torusSquare.1.2 0) s first final := by
    refine (mem_cell_levelSurface isCutSurface_torus _ _ _ s first final p).2
      ⟨⟨_, rfl, ?_⟩, (box_first_final s).2 ?_⟩ <;> norm_num [p, torusEquation]
  obtain ⟨q, hq, hq1⟩ := h 0 s first final (fun _ => Fin.zero_le _) p hp
  obtain ⟨⟨v, -, hG⟩, -⟩ := (mem_cell_levelSurface isCutSurface_torus _ _ _ s first final q).1
    (connectedComponentIn_subset _ _ hq)
  have hq1' : q.2 1 ≤ 1 / 4 := hq1
  linarith [(abs_lt.1 (abs_lt_of_torusEquation hG).2.2).1]

/-- The inclusion is injective at every level. -/
theorem inclusion_injective (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    Function.Injective (((PBordFrNcGamma.inclusion.app m).app K).app L) :=
  fun _ _ h => Subtype.ext h

/-- All objects and all 1-morphisms are in the noncompact part. -/
theorem inclusion_bijective_of_eq_zero (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (hK : (K.unop 1).len = 0) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective (((PBordFrNcGamma.inclusion.app m).app K).app L) :=
  ⟨inclusion_injective m K L, fun p => ⟨⟨p, isNoncompactTuple_of_eq_zero hK p⟩, rfl⟩⟩

/-- The circle, a 1-morphism from the empty 0-manifold to itself with no point near the cuts of
the direction `0`, is in the noncompact part. -/
theorem circle_inPart :
    circleArrow ∈ Set.range
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋0⦌])).app (op ⦋0⦌)) :=
  ⟨⟨circleArrow, isNoncompactTuple_of_eq_zero rfl circleArrow⟩, rfl⟩

/-- The noncompact part of the framed bordisms is smaller than all of them. -/
theorem inclusion_not_surjective :
    ¬ Function.Surjective
      (((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌)) :=
  fun h => cup_not_inPart (h cupSquare)

/-- The framed noncompact part is the one for the trivial plane bundle over a point. -/
theorem framed_eq :
    PBordFrNcGamma = PBordStrNcGamma (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) :=
  rfl

/-- For every structure all objects and all 1-morphisms are in the noncompact part. -/
theorem str_inclusion_bijective_of_eq_zero {X : Type} [TopologicalSpace X] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] (m : SegalGamma)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) (hK : (K.unop 1).len = 0) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective ((((PBordStrNcGamma.inclusion F E).app m).app K).app L) :=
  ⟨fun _ _ h => Subtype.ext h, fun p => ⟨⟨p, isNoncompactTuple_of_eq_zero hK p⟩, rfl⟩⟩

/-- For every structure, in every level and for every number of entries, a simplex comes from
the noncompact part exactly when it has the condition on tuples. -/
theorem str_inPart_iff {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (p : StableStrTuple F E 2 2 m (fun i => (K.unop i).len) L.unop.len) :
    p ∈ Set.range ((((PBordStrNcGamma.inclusion F E).app m).app K).app L) ↔ IsNoncompactTuple p :=
  ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩

/-- In the part for the trivial plane bundle over a point there is the cap and not the cup. -/
theorem str_counit_not_cup :
    PBordFrGamma.dualityCounit ∈
        Set.range ((((PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).app (1 : ℕ)).app
            (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌)) ∧
      cupSquare ∉
        Set.range ((((PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).app (1 : ℕ)).app
            (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌)) :=
  ⟨counit_inPart, cup_not_inPart⟩

/-- The point of the noncompact part is the standard framed point. -/
theorem inclusion_point :
    ((PBordFrNcGamma.inclusion.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PBordFrNcGamma.point = PBordFrGamma.point 2 :=
  rfl

/-- The point of the noncompact part lies on the open square at the origin and its framing is the
identity: each coordinate vector goes to the coordinate vector of the same index. -/
theorem point_frame (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) (i : Fin 2) :
    ((((0 : ℕ → ℝ), t, ExtSimplex.vertex 0), ((0 : ℕ → ℝ), Pi.single i (1 : ℝ))),
        (⟨PUnit.unit, EuclideanSpace.single i (1 : ℝ)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))))) ∈
      PBordFrNcGamma.point.1.1.2 0 :=
  (PBordFrGamma.mem_point_graph 2 _).2 ⟨rfl, ht, rfl, rfl⟩

/-- Restricted along the inclusion, the evaluation at the point is that of all bordisms. -/
theorem evalPoint_restrict (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (symmMonoidalFun.precomp PBordFrNcGamma.inclusion C).app (op (zeroIndex 2)) ≫
        PBordFrNcGamma.evalPoint C = PBordFrGamma.evalPoint 2 C := by
  rw [PBordFrNcGamma.evalPoint, PBordFrGamma.evalPoint, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact coherentNat.precomp_evalAt _ _ _

/-- The point of the noncompact part has nothing else: all of it lies at the origin over the open
square, with no tangent vectors along `ℝ^∞`, framed by the coordinates. -/
theorem point_only
    (z : GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0)
    (hz : z ∈ PBordFrNcGamma.point.1.1.2 0) :
    z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
      z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ :=
  (PBordFrGamma.mem_point_graph 2 z).1 hz

/-- The identity theory of the noncompact part has the point as its value at the point. -/
theorem evalPoint_id :
    (PBordFrNcGamma.evalPoint PBordFrNcGamma).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 PBordFrNcGamma)) = PBordFrNcGamma.point :=
  symmMonoidalFun.evalObj_app_ofNatTrans (𝟙 _) _

/-- The value of a theory given by a natural transformation is its value on the point. -/
theorem evalPoint_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (Z : PBordFrNcGamma ⟶ C) :
    (PBordFrNcGamma.evalPoint C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans Z) =
      ((Z.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌) PBordFrNcGamma.point :=
  symmMonoidalFun.evalObj_app_ofNatTrans Z _

/-- The theory given by the inclusion into the framed bordisms has the framed point as its value
at the point. -/
theorem evalPoint_inclusion :
    (PBordFrNcGamma.evalPoint (PBordFrGamma 2 2)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans PBordFrNcGamma.inclusion) = PBordFrGamma.point 2 :=
  (evalPoint_ofNatTrans _).trans inclusion_point

section Composites

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {m : ℕ} {k : Fin 2 → ℕ}

/-- At a height inside an interval of cuts a surface goes on downwards within each open box. -/
theorem exists_lower (p : StableStrTuple F E 2 2 m k 0) (β : Fin m) (s : ExtSimplex 0)
    (lo hi : ∀ i, Fin (k i + 1)) (j : Fin (k 1 + 1)) {x : (ℕ → ℝ) × (Fin 2 → ℝ)}
    (hx : x ∈ cellFibre p.1.1 (p.1.2 β) s lo hi) (ha : (p.1.1 1).a j s ≤ x.2 1)
    (hb : x.2 1 ≤ (p.1.1 1).b j s) :
    ∃ y ∈ connectedComponentIn (cellFibre p.1.1 (p.1.2 β) s lo hi) x, y.2 1 < x.2 1 := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  have hM : ∀ z : TotalInf 2 0,
      z ∈ GraphInf.support F E (p.1.2 β) ↔ z ∈ Total.toInf '' σ.M := fun z => by
    rw [← hG, ← StrSimplex.image_graphInf]
    rfl
  obtain ⟨hxs, hxbox⟩ := hx
  have hxc : x ∈ cellFibre p.1.1 (p.1.2 β) s lo hi := ⟨hxs, hxbox⟩
  obtain ⟨z, hz, hzx⟩ := (hM _).1 hxs
  have hz1 : extendZero r z.1 = x.1 := congrArg Prod.fst hzx
  have hz2 : z.2.1 = x.2 := congrArg (fun w => w.2.1) hzx
  have hzs : z.2.2 = s := congrArg (fun w => w.2.2) hzx
  obtain ⟨hzM, c, f, -, hf, -, hon⟩ := σ.cut_submersive 1 j z hz
    (by rw [hI, hz2, hzs]; exact ha) (by rw [hI, hz2, hzs]; exact hb)
  obtain ⟨v, hv, hvw⟩ :=
    hon ((fun _ : {i : Fin 2 // 1 ≤ i} => (-1 : ℝ)), 0) ⟨trivial, Submodule.zero_mem _⟩
  obtain ⟨ε, hε, γ, hγ, hγM, hγ0, hγd⟩ :=
    hf.isLocalDefiningSubmersion.exists_smooth_curve hzM hv
  let path : ℝ → (ℕ → ℝ) × (Fin 2 → ℝ) := fun t => (extendZero r (γ t).1, (γ t).2.1)
  have h0 : path 0 = x := by
    show (extendZero r (γ 0).1, (γ 0).2.1) = x
    rw [hγ0]
    exact Prod.ext hz1 hz2
  have hext : Continuous (extendZero r) := continuous_pi fun i => by
    by_cases hi : i < r
    · simp only [extendZero, hi, dite_true]
      fun_prop
    · simp only [extendZero, hi, dite_false]
      fun_prop
  have hγc : ContinuousOn γ (Set.Ioo (-ε) ε) := hγ.continuousOn
  have hpath : ContinuousOn path (Set.Ioo (-ε) ε) :=
    ((hext.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).comp_continuousOn hγc
  have hmem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hopen : IsOpen {y : (ℕ → ℝ) × (Fin 2 → ℝ) |
      ∀ i, (p.1.1 i).a (lo i) s < y.2 i ∧ y.2 i < (p.1.1 i).b (hi i) s} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)).and
        (isOpen_lt ((continuous_apply i).comp continuous_snd) continuous_const)
  have hdy : HasDerivAt (fun t => (γ t).2.1 1) (-1) 0 := by
    have hL : v.2.1 1 = -1 := congrFun (congrArg Prod.fst hvw) ⟨1, le_rfl⟩
    rw [← hL]
    exact (((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) _))).hasFDerivAt).comp_hasDerivAt 0 hγd
  have hneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (γ t).2.1 1 < x.2 1 := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hdy).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
    filter_upwards [h.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, sub_zero, hγ0] at ht
    have := (div_neg_iff.1 ht).resolve_left fun h => (h.2.trans htpos).false
    linarith [this.1, show z.toAmbient.2.1 1 = x.2 1 from congrFun hz2 1]
  have hnhds : ∀ᶠ t in nhds (0 : ℝ), t ∈ Set.Ioo (-ε) ε ∧
      ∀ i, (p.1.1 i).a (lo i) s < (path t).2 i ∧ (path t).2 i < (p.1.1 i).b (hi i) s :=
    (isOpen_Ioo.eventually_mem hmem).and
      ((hpath.continuousAt (isOpen_Ioo.mem_nhds hmem)).eventually
        (hopen.mem_nhds (show _ by rw [h0]; exact hxbox)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  obtain ⟨t, hlow, ht⟩ := (hneg.and (Ioo_mem_nhdsGT hδ)).exists
  have hsub : ∀ u ∈ Set.Icc 0 t, u ∈ Set.Ioo (-ε) ε ∧
      ∀ i, (p.1.1 i).a (lo i) s < (path u).2 i ∧ (path u).2 i < (p.1.1 i).b (hi i) s :=
    fun u hu => hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ht.2)
  refine ⟨path t, (isPreconnected_Icc.image path
    (hpath.mono fun u hu => (hsub u hu).1)).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ht.1.le⟩, h0⟩ ?_ ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩, hlow⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwu⟩ := hγM u (hsub u hu).1
  refine ⟨(hM _).2 ⟨w, hw, ?_⟩, (hsub u hu).2⟩
  have h1 : w.1 = (γ u).1 := congrArg Prod.fst hwu
  have h2 : w.2.1 = (γ u).2.1 := congrArg (fun e => e.2.1) hwu
  have hs : w.2.2 = s := Subtype.ext (funext fun i => by
    have e1 := w.2.2.2
    have e2 := s.2
    rw [Fin.sum_univ_one] at e1 e2
    rw [Fin.fin_one_eq_zero i, e1, e2])
  exact Prod.ext (congrArg (extendZero r) h1) (Prod.ext h2 hs)

/-- The cuts of the first direction and two neighbouring cuts of the second one. -/
def neighbourCuts (j : Fin (k 1)) : ∀ i, Fin (![k 0, 1] i + 1) →o Fin (k i + 1)
  | 0 => OrderHom.id
  | 1 => ⟨![j.castSucc, j.succ], Fin.monotone_iff_le_succ.2 fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact (Fin.castSucc_lt_succ (i := j)).le⟩

/-- A composite of 2-morphisms is in the noncompact part exactly when each of its factors is. -/
theorem isNoncompactTuple_iff_factors (p : StableStrTuple F E 2 2 m k 0) :
    IsNoncompactTuple p ↔ ∀ j, IsNoncompactTuple (p.reindex (neighbourCuts j)) := by
  refine ⟨fun h j => h.reindex _, fun h β s => ?_⟩
  suffices H : ∀ (d : ℕ) (lo hi : ∀ i, Fin (k i + 1)), (∀ i, lo i ≤ hi i) →
      (hi 1 : ℕ) ≤ lo 1 + d → ∀ x ∈ cellFibre p.1.1 (p.1.2 β) s lo hi,
      ∃ q ∈ connectedComponentIn (cellFibre p.1.1 (p.1.2 β) s lo hi) x,
        q.2 1 ≤ (p.1.1 1).b (lo 1) s from fun lo hi hle => H (hi 1) lo hi hle (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro lo hi hle h1 x hx
    have he : hi 1 = lo 1 := le_antisymm (Fin.le_def.2 (by omega)) (hle 1)
    exact ⟨x, mem_connectedComponentIn hx, (he ▸ (hx.2 1).2).le⟩
  | succ d ih =>
    intro lo hi hle h1 x hx
    by_cases hd : (hi 1 : ℕ) ≤ lo 1 + d
    · exact ih lo hi hle hd x hx
    let j : Fin (k 1) := ⟨lo 1 + d, by omega⟩
    have hj : j.succ = hi 1 := Fin.ext (show (lo 1 : ℕ) + d + 1 = hi 1 by omega)
    let hi' := Function.update hi 1 j.castSucc
    have hle' : ∀ i, lo i ≤ hi' i := Fin.forall_fin_two.2 ⟨hle 0, by
      simp only [hi', Function.update_self]
      exact Fin.le_def.2 (show (lo 1 : ℕ) ≤ lo 1 + d by omega)⟩
    have hhi : ∀ i, hi' i ≤ hi i := Fin.forall_fin_two.2 ⟨le_rfl, by
      simp only [hi', Function.update_self, ← hj]
      exact (Fin.castSucc_lt_succ (i := j)).le⟩
    have hlower : ∀ y ∈ cellFibre p.1.1 (p.1.2 β) s lo hi, y.2 1 < (p.1.1 1).b j.castSucc s →
        ∃ q ∈ connectedComponentIn (cellFibre p.1.1 (p.1.2 β) s lo hi) y,
          q.2 1 ≤ (p.1.1 1).b (lo 1) s := fun y hy hyb => by
      have hy' : y ∈ cellFibre p.1.1 (p.1.2 β) s lo hi' := ⟨hy.1, Fin.forall_fin_two.2
        ⟨hy.2 0, by simp only [hi', Function.update_self]; exact ⟨(hy.2 1).1, hyb⟩⟩⟩
      obtain ⟨q, hq, hq1⟩ := ih lo hi' hle' (by simp [hi', j]) y hy'
      have hsub : cellFibre p.1.1 (p.1.2 β) s lo hi' ⊆ cellFibre p.1.1 (p.1.2 β) s lo hi :=
        fun w hw => ⟨hw.1, fun i => ⟨(hw.2 i).1,
          lt_of_lt_of_le (hw.2 i).2 ((p.1.1 i).b_mono _ _ (hhi i) s)⟩⟩
      exact ⟨q, connectedComponentIn_mono y hsub hq, hq1⟩
    by_cases hxb : x.2 1 < (p.1.1 1).b j.castSucc s
    · exact hlower x hx hxb
    let lo' : ∀ i, Fin (![k 0, 1] i + 1) := Fin.cons (lo 0) (fun _ => 0)
    let hi'' : ∀ i, Fin (![k 0, 1] i + 1) := Fin.cons (hi 0) (fun _ => 1)
    have hcell : cellFibre p.1.1 (p.1.2 β) s (fun i => neighbourCuts j i (lo' i))
        (fun i => neighbourCuts j i (hi'' i)) ⊆ cellFibre p.1.1 (p.1.2 β) s lo hi :=
      fun y hy => ⟨hy.1, Fin.forall_fin_two.2 ⟨hy.2 0,
        lt_of_le_of_lt ((p.1.1 1).a_mono _ _
          (Fin.le_def.2 (show (lo 1 : ℕ) ≤ lo 1 + d by omega)) s) (hy.2 1).1,
        lt_of_lt_of_eq (hy.2 1).2 (congrArg (fun i => (p.1.1 1).b i s) hj)⟩⟩
    have hxc : x ∈ cellFibre p.1.1 (p.1.2 β) s (fun i => neighbourCuts j i (lo' i))
        (fun i => neighbourCuts j i (hi'' i)) :=
      ⟨hx.1, Fin.forall_fin_two.2 ⟨hx.2 0,
        lt_of_lt_of_le ((p.1.1 1).lt j.castSucc s) (not_lt.1 hxb),
        lt_of_lt_of_eq (hx.2 1).2 (congrArg (fun i => (p.1.1 1).b i s) hj.symm)⟩⟩
    rw [← cellFibre_reindex] at hxc
    have hle'' : ∀ i, lo' i ≤ hi'' i := Fin.forall_fin_two.2 ⟨hle 0, Fin.zero_le _⟩
    obtain ⟨q, hq, hq1⟩ := h j β s lo' hi'' hle'' x hxc
    change q ∈ connectedComponentIn (cellFibre (fun i => (p.1.1 i).reindex (neighbourCuts j i))
      (p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (neighbourCuts j i)})
      s lo' hi'') x at hq
    rw [cellFibre_reindex] at hq
    have hq' := connectedComponentIn_mono x hcell hq
    have hqc := connectedComponentIn_subset _ _ hq'
    rw [connectedComponentIn_eq hq']
    rcases lt_or_eq_of_le (show q.2 1 ≤ (p.1.1 1).b j.castSucc s from hq1) with hlt | heq
    · exact hlower q hqc hlt
    obtain ⟨y, hy, hy1⟩ := exists_lower p β s lo hi j.castSucc hqc
      (heq ▸ ((p.1.1 1).lt j.castSucc s).le) heq.le
    rw [connectedComponentIn_eq hy]
    exact hlower y (connectedComponentIn_subset _ _ hy) (hy1.trans_eq heq)

end Composites

section Structures

/-- Whether a bordism is in the noncompact part depends on its surface alone: changing its
structure along fibrewise isomorphisms of bundles changes nothing. -/
theorem isNoncompactTuple_postcomp_iff {X X' F F' : Type} {E : X → Type} {E' : X' → Type}
    [TopologicalSpace X] [TopologicalSpace X'] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F E)]
    [TopologicalSpace (TotalSpace F' E')] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
    [VectorBundle ℝ F' E'] {m l : ℕ} {k : Fin 2 → ℕ}
    (Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E') (hΦ : IsFibrewiseIso Φ)
    (p : StableStrTuple F E 2 2 m k l) :
    IsNoncompactTuple (p.postcomp Φ hΦ) ↔ IsNoncompactTuple p := by
  simp only [IsNoncompactTuple, ReachesSource, cellFibre, StableStrTuple.postcomp,
    GraphInf.support_image_post]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

omit [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- A framing of a surface followed by a frame of `E` at one point is an `(X, E)`-structure. -/
theorem isFibrewiseIso_frame (x : X) (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] E x) :
    IsFibrewiseIso fun p : ExtSimplex 0 × TotalSpace (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (e p.2.2) := by
  refine ⟨?_, fun _ _ => x, fun _ _ => e, continuous_const, fun _ => rfl⟩
  have hsnd : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) => (p.2 : EuclideanSpace ℝ (Fin 2)) :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin 2))).continuous
  exact ((FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin 2)) E x).continuous.comp
    e.toLinearMap.continuous_of_finiteDimensional).comp (hsnd.comp continuous_snd)

/-- For oriented surfaces, that is, structures for an orientation bundle, an oriented disc from
the circle to the empty 1-manifold is in the noncompact part, while the disc from the empty
1-manifold to the circle, its union with a cap and a closed torus are not. -/
theorem oriented_part [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : IsOrientationBundle 2 E) :
    ∃ (x : X) (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] E x),
      PBordFrGamma.dualityCounit.postcomp _ (isFibrewiseIso_frame x e) ∈ Set.range
          ((((PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2)) E).app (1 : ℕ)).app
            (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌)) ∧
        ∀ σ ∈ [cupSquare, discsSquare, torusSquare],
          σ.postcomp _ (isFibrewiseIso_frame x e) ∉ Set.range
            ((((PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2)) E).app (1 : ℕ)).app
              (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌)) := by
  obtain ⟨Q, _, _, pr, φ, hφ⟩ := hE.2 (by norm_num)
  obtain ⟨x⟩ : Nonempty X := hφ.2.1.1.map pr
  let e := ((trivializationAt (EuclideanSpace ℝ (Fin 2)) E x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 2)) E x)).symm
  have hout : ∀ σ ∈ [cupSquare, discsSquare, torusSquare], ¬ IsNoncompactTuple σ := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun h => cup_not_inPart ((inPart_iff _).2 h),
      fun h => discs_not_inPart ((inPart_iff _).2 h),
      fun h => torus_not_inPart ((inPart_iff _).2 h)⟩
  exact ⟨x, e, (str_inPart_iff _ _ _ _).2
      ((isNoncompactTuple_postcomp_iff _ _ _).2 ((inPart_iff _).1 counit_inPart)),
    fun σ hσ h => hout σ hσ
      ((isNoncompactTuple_postcomp_iff _ _ _).1 ((str_inPart_iff _ _ _ _).1 h))⟩

end Structures

end CobordismProgram.NoncompactSanity

end
