/-
Two diagrams joined by moving points between the top of the first and the bottom of the second.
-/
import Canon.Lemmas.RibbonGraph.AvoidingPoints
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# Joining two diagrams by moving points

When the points of the top of a diagram and those of the bottom of another correspond with their
colours and directions, the two diagrams are joined into one: the first in the lowest quarter
of the cube, points moving to the corresponding ones in the second quarter, the second diagram
in the upper half.

## Main definitions

* `RibbonGraphB.middleFigure`: the world lines of moving points in the second quarter.

## Main results

* `RibbonGraphB.Diagram.exists_joined`: the joined diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The retraction of the cube onto its lowest quarter. -/
def quarter (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 / 4)

/-- The world lines, over the heights in `[1/4, 1/2]`, of framed coloured directed points. -/
def middleFigure {ι : Type w} (γ ν : ι → ℝ → ℝ × ℝ) (X : ι → C) (d : ι → Bool) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ i, ∃ t ∈ Icc (1 / 4 : ℝ) (1 / 2), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (((γ i t).1, (γ i t).2, t),
      (a * outward (d i)) • ((deriv (γ i) t).1, (deriv (γ i) t).2, 1),
      b • ((ν i t).1, (ν i t).2, 0) + c • ((deriv (γ i) t).1, (deriv (γ i) t).2, 1), X i)}

theorem squeeze_false_false (p : ℝ × ℝ × ℝ) : squeeze false (squeeze false p) = quarter p := by
  simp [squeeze, quarter, level]
  ring

theorem squeezeL_squeezeL (p : ℝ × ℝ × ℝ) : squeezeL (squeezeL p) = quarter p := by
  simp [squeezeL_apply, quarter]
  ring

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **Two diagrams joined by moving points.** -/
theorem Diagram.exists_joined {A B B' D : Boundary C} (F : Diagram A B) (G : Diagram B' D)
    {ι : Type w} [Finite ι] (a a' : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : range a = B.pts)
    (ha' : range a' = B'.pts) (hai : Function.Injective a) (hai' : Function.Injective a')
    (hX : ∀ i, (a i).2.2.1 = (a' i).2.2.1) (hd : ∀ i, (a i).2.2.2 = (a' i).2.2.2) :
    ∃ (H : Diagram A D) (γ ν : ι → ℝ → ℝ × ℝ),
      (∀ i, ContDiff ℝ ∞ (γ i) ∧ ContDiff ℝ ∞ (ν i) ∧ ∀ t, ν i t ≠ 0) ∧
      (∀ i t, γ i t ∈ openSquare) ∧ (∀ i j t, γ i t = γ j t → i = j) ∧
      (∀ i, ∀ t ≤ (1 / 4 : ℝ), γ i t = (a i).1 ∧ ν i t = (a i).2.1) ∧
      (∀ i t, (1 / 2 : ℝ) ≤ t → γ i t = (a' i).1 ∧ ν i t = (a' i).2.1) ∧
      H.figure.1 = ((fun z => (quarter z.1, quarter z.2.1, quarter z.2.2.1, z.2.2.2)) ''
          F.figure.1) ∪ middleFigure γ ν (fun i => (a i).2.2.1) (fun i => (a i).2.2.2) ∪
        ((fun z => (squeeze true z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) ''
          G.figure.1) ∧
      H.figure.2 = ((fun w => (quarter ∘ w.1, w.2)) '' F.figure.2) ∪
        ((fun w => (squeeze true ∘ w.1, w.2)) '' G.figure.2) := by
  have hmem : ∀ i, a i ∈ B.pts := fun i => ha ▸ mem_range_self i
  have hmem' : ∀ i, a' i ∈ B'.pts := fun i => ha' ▸ mem_range_self i
  obtain ⟨W, hWX, hWd, hW⟩ := MovingPoints.exists_of_ends (C := C)
    (p := fun i => (a i).1) (q := fun i => (a' i).1) (v := fun i => (a i).2.1)
    (w := fun i => (a' i).2.1) (fun i => B.mem_openSquare _ (hmem i))
    (fun i => B'.mem_openSquare _ (hmem' i))
    (fun i j h => hai (B.position_injective _ (hmem i) _ (hmem j) h))
    (fun i j h => hai' (B'.position_injective _ (hmem' i) _ (hmem' j) h))
    (fun i => B.framing_ne_zero _ (hmem i)) (fun i => B'.framing_ne_zero _ (hmem' i))
    (fun i => (a i).2.2.1) (fun i => (a i).2.2.2)
  have hX0 : B.pts = (W.boundary 0).pts := by
    rw [← ha]
    refine congrArg range (funext fun i => ?_)
    rw [(hW i).1, (hW i).2.2.1, hWX, hWd]
  have hX1 : B'.pts = (W.boundary 1).pts := by
    rw [← ha']
    refine congrArg range (funext fun i => ?_)
    simp only [(hW i).2.1, (hW i).2.2.2, hWX, hWd, hX i, hd i]
  obtain ⟨E, hE⟩ := W.exists_diagram B B' hX0 hX1
  obtain ⟨K, hK⟩ := F.exists_isStack E
  obtain ⟨H, hH⟩ := K.exists_isStack G
  refine ⟨H, fun i t => W.pos i (4 * t - 1), fun i t => W.frame i (4 * t - 1),
    fun i => ⟨(W.pos_contDiff i).comp (by fun_prop), (W.frame_contDiff i).comp (by fun_prop),
      fun t => W.frame_ne_zero i _⟩,
    fun i t => W.pos_mem i _, fun i j t h => W.pos_injective i j _ h, ?_, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hc⟩ := W.const_near
    intro i t ht
    have h := (hc i (4 * t - 1)).1 (by linarith)
    exact ⟨h.1.trans (hW i).1, h.2.trans (hW i).2.2.1⟩
  · obtain ⟨δ, hδ, hc⟩ := W.const_near
    intro i t ht
    have h := (hc i (4 * t - 1)).2 (by linarith)
    exact ⟨h.1.trans (hW i).2.1, h.2.trans (hW i).2.2.2⟩
  · rw [hH.1, Figure.map_squeeze, Figure.map_squeeze, hK.1, Figure.map_squeeze,
      Figure.map_squeeze, image_union, image_image, image_image, hE]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) rfl
    · refine Set.image_congr fun z _ => ?_
      simp only [squeeze_false_false, squeezeL_squeezeL]
    have hder : ∀ (i : ι) (s : ℝ), deriv (fun t => W.pos i (4 * t - 1)) s =
        (4 : ℝ) • deriv (W.pos i) (4 * s - 1) := fun i s => by
      have h1 : HasDerivAt (fun t : ℝ => 4 * t - 1) 4 s := by
        simpa using ((hasDerivAt_id s).const_mul (4 : ℝ)).sub_const 1
      exact (((W.pos_contDiff i).differentiable (by simp) _).hasDerivAt.scomp s h1).deriv
    ext z
    constructor
    · rintro ⟨_, ⟨i, s, hs, b, hb, b', hb', c, rfl⟩, rfl⟩
      refine ⟨i, (1 + s) / 4, ⟨by linarith [hs.1], by linarith [hs.2]⟩, b / 4, by linarith, b',
        hb', c / 4, ?_⟩
      simp only [hWX, hWd, hder, show 4 * ((1 + s) / 4) - 1 = s by ring]
      simp only [squeezeL_apply, squeeze, MovingPoints.curve, MovingPoints.velocity,
        MovingPoints.normal, level, Prod.smul_mk, Prod.mk_add_mk,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Bool.false_eq_true, if_true, if_false,
        Prod.mk.injEq]
      refine ⟨⟨trivial, trivial, by ring⟩, ⟨by ring, by ring, by ring⟩,
        ⟨by ring, by ring, by ring⟩, trivial⟩
    · rintro ⟨i, t, ht, b, hb, b', hb', c, rfl⟩
      refine ⟨_, ⟨i, 4 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 4 * b, by linarith, b',
        hb', 4 * c, rfl⟩, ?_⟩
      simp only [hWX, hWd, hder]
      simp only [squeezeL_apply, squeeze, MovingPoints.curve, MovingPoints.velocity,
        MovingPoints.normal, level, Prod.smul_mk, Prod.mk_add_mk,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Bool.false_eq_true, if_true, if_false,
        Prod.mk.injEq]
      refine ⟨⟨trivial, trivial, by ring⟩, ⟨by ring, by ring, by ring⟩,
        ⟨by ring, by ring, by ring⟩, trivial⟩
  · rw [hH.2, Figure.map_squeeze, Figure.map_squeeze, hK.2, Figure.map_squeeze,
      Figure.map_squeeze, image_union, image_image, image_image, hE]
    simp only [MovingPoints.figure, image_empty, union_empty]
    congr 1
    refine Set.image_congr fun w _ => ?_
    simp only [← Function.comp_assoc]
    exact Prod.ext (funext fun q => squeeze_false_false _) rfl

end RibbonGraphB
