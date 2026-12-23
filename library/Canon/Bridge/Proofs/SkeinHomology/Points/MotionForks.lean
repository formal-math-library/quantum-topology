/-
The five laws of forks against the standard motions of discs, in the plane.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.StandardMotions
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanesReindex

/-!
# Forks and the standard motions

Points at the planes of pairs inside planes of pairs are the framed centres of the discs of the
standard motions at their ends. Hence forks satisfy, in the plane, the five laws of associativity,
units, braiding and twist with the tracks of those motions.

## Main statements

* `RibbonGraphB.SkeinCat.pts_pairJuxtapose_configFrame`: configurations inside a pair.
* `RibbonGraphB.SkeinCat.fork_assoc_discFrames`, `fork_unit_left_discFrames`,
  `fork_unit_right_discFrames`, `fork_braiding_discFrames`.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff unitInterval Real

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A frame in a disc of a pair. -/
theorem pairMap_configFrame (i : Fin 2) {b v : ℂ} (hv : v ≠ 0) (h : ‖b‖ + ‖v‖ ≤ 1) :
    (pairMap i 0 (configFrame b v).1,
      fderiv ℝ (pairMap i 0) (configFrame b v).1 (configFrame b v).2) =
        configFrame ((pairSign i / 2 : ℝ) + 1 / 2 * b) (1 / 2 * v) := by
  rw [← configMap_pair]
  exact configFrame_comp (by norm_num) (by fin_cases i <;> norm_num [pairSign]) hv h

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The framed centres of a configuration inside one plane of a pair. -/
theorem image_framedPoints_configFrame (i : Fin 2) {n : ℕ} {b v : Fin n → ℂ} (a : Fin n → C)
    (hv : ∀ j, v j ≠ 0) (h : ∀ j, ‖b j‖ + ‖v j‖ ≤ 1) :
    (fun z => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pairPlane i).toFun z.1, z.2)) ''
        framedPoints (fun j => configFrame (b j) (v j)) a =
      framedPoints (fun j => configFrame ((pairSign i / 2 : ℝ) + 1 / 2 * b j) (1 / 2 * v j))
        a := by
  rw [framedPoints, ← range_comp]
  refine congrArg range (funext fun j => ?_)
  have e := pairMap_configFrame i (hv j) (h j)
  refine Prod.ext (TotalSpace.ext (congrArg Prod.fst e) (heq_of_eq ?_)) rfl
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (configFrame (b j) (v j)).2)
    mfderiv_eq_fderiv).trans (congrArg Prod.snd e)

/-- **Framed centres of configurations inside the two planes of a pair.** -/
theorem pts_pairJuxtapose_configFrame {P Q : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    {m n : ℕ} {b v : Fin m → ℂ} {b' v' : Fin n → ℂ} {a : Fin m → C} {a' : Fin n → C}
    (hv : ∀ j, v j ≠ 0) (h : ∀ j, ‖b j‖ + ‖v j‖ ≤ 1)
    (hv' : ∀ j, v' j ≠ 0) (h' : ∀ j, ‖b' j‖ + ‖v' j‖ ≤ 1)
    (hP : (boundary k θ P).pts = framedPoints (fun j => configFrame (b j) (v j)) a)
    (hQ : (boundary k θ Q).pts = framedPoints (fun j => configFrame (b' j) (v' j)) a') :
    (boundary k θ ((pairJuxtapose k θ).obj ![P, Q])).pts =
      framedPoints (fun j => configFrame (-(1 / 2) + 1 / 2 * b j) (1 / 2 * v j)) a ∪
        framedPoints (fun j => configFrame (1 / 2 + 1 / 2 * b' j) (1 / 2 * v' j)) a' := by
  have e0 : ((pairSign 0 / 2 : ℝ) : ℂ) = -(1 / 2) := by norm_num [pairSign]
  have e1 : ((pairSign 1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num [pairSign]
  refine (pts_inPlanes_obj k θ pairwiseDisjoint_pairPlane (fun _ => le_top) ![P, Q]).trans ?_
  have A := image_framedPoints_configFrame 0 a hv h
  have B := image_framedPoints_configFrame 1 a' hv' h'
  rw [e0, ← hP] at A
  rw [e1, ← hQ] at B
  rw [← A, ← B]
  ext z
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  exact Iff.rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem pts_rowBoundary_configFrame (a : C) : (rowBoundary (pointRow a)).pts =
    framedPoints (fun _ : Fin 1 => configFrame 0 1) fun _ => a := by
  rw [pts_rowBoundary_pointRow, framedPoints, range_unique, configFrame_zero]
  simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem pts_rowBoundary_unit : (rowBoundary (FreeMonoidalCategory.unit :
    FreeMonoidalCategory (C × Bool))).pts =
      framedPoints (fun _ : Fin 0 => configFrame 0 1) Fin.elim0 :=
  (image_empty _).trans (range_eq_empty _).symm

/-- The centres of the planes of a pair. -/
theorem pts_pairJuxtapose_points_configFrame (a b : C) :
    (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)])).pts =
      framedPoints (fun i => configFrame ((pairSign i / 2 : ℝ) : ℂ) (1 / 2)) ![a, b] := by
  rw [pts_pairJuxtapose_points]
  simp only [configFrame_pair]

section Union

variable {D : Type*} {f₀ : Fin 0 → (ℝ × ℝ) × (ℝ × ℝ)} {f₁ : Fin 1 → (ℝ × ℝ) × (ℝ × ℝ)}
  {f₂ : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)} {a₀ : Fin 0 → D}

theorem framedPoints_union₂₁ (a b c : D) :
    framedPoints f₂ ![a, b] ∪ framedPoints f₁ (fun _ => c) =
      framedPoints ![f₂ 0, f₂ 1, f₁ 0] ![a, b, c] := by
  ext z; simp [framedPoints, Fin.exists_fin_succ, eq_comm]; tauto

theorem framedPoints_union₁₂ (a b c : D) :
    framedPoints f₁ (fun _ => a) ∪ framedPoints f₂ ![b, c] =
      framedPoints ![f₁ 0, f₂ 0, f₂ 1] ![a, b, c] := by
  ext z; simp [framedPoints, Fin.exists_fin_succ, eq_comm]

theorem framedPoints_union_zero (a : Fin 1 → D) :
    framedPoints f₁ a ∪ framedPoints f₀ a₀ = framedPoints f₁ a := by
  ext z; simp [framedPoints]

theorem framedPoints_zero_union (a : Fin 1 → D) :
    framedPoints f₀ a₀ ∪ framedPoints f₁ a = framedPoints f₁ a := by
  ext z; simp [framedPoints]

end Union

variable {τ : ℝ → ℝ} (hτ : IsMotionTime τ) (r : ℕ)

include hτ in
/-- Three points bracketed to the left are where associativity starts. -/
theorem pts_assoc_start (a b c : C) :
    (boundary k θ ((pairJuxtapose k θ).obj ![(pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)], rowObj k θ (pointRow c)])).pts =
      framedPoints (discFrames (Canon.DiscMotion.assoc r)
        ![0, Fin.succ 0, Fin.succ (Fin.succ 0)] hτ.clock · 0) ![a, b, c] := by
  refine (pts_pairJuxtapose_configFrame k θ (Q := rowObj k θ (pointRow c))
    (fun _ => one_div_ne_zero two_ne_zero) (fun j => by fin_cases j <;> norm_num [pairSign])
    (fun _ => one_ne_zero) (fun _ => by simp) (pts_pairJuxtapose_points_configFrame k θ a b)
    (pts_rowBoundary_configFrame c)).trans ?_
  rw [framedPoints_union₂₁]
  refine congrArg (framedPoints · _) (funext fun i => ?_)
  refine Eq.trans (b := configFrame
    (![((hτ.clock 0 : ℝ) - 3) / 4, (2 * (hτ.clock 0 : ℝ) - 1) / 4,
      (2 + (hτ.clock 0 : ℝ)) / 4] i : ℝ)
    (![(1 + (hτ.clock 0 : ℝ)) / 4, 1 / 4, (2 - (hτ.clock 0 : ℝ)) / 4] i : ℝ)) ?_
    (match i with | 0 => rfl | 1 => rfl | 2 => rfl)
  fin_cases i <;> simp [hτ.bottom.self_of_nhds, pairSign] <;> norm_num

include hτ in
/-- Three points bracketed to the right are where associativity ends. -/
theorem pts_assoc_end (a b c : C) :
    (boundary k θ ((pairJuxtapose k θ).obj ![rowObj k θ (pointRow a), (pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow b), rowObj k θ (pointRow c)]])).pts =
      framedPoints (discFrames (Canon.DiscMotion.assoc r)
        ![0, Fin.succ 0, Fin.succ (Fin.succ 0)] hτ.clock · 1) ![a, b, c] := by
  refine (pts_pairJuxtapose_configFrame k θ (P := rowObj k θ (pointRow a))
    (fun _ => one_ne_zero) (fun _ => by simp)
    (fun _ => one_div_ne_zero two_ne_zero) (fun j => by fin_cases j <;> norm_num [pairSign])
    (pts_rowBoundary_configFrame a) (pts_pairJuxtapose_points_configFrame k θ b c)).trans ?_
  rw [framedPoints_union₁₂]
  refine congrArg (framedPoints · _) (funext fun i => ?_)
  refine Eq.trans (b := configFrame
    (![((hτ.clock 1 : ℝ) - 3) / 4, (2 * (hτ.clock 1 : ℝ) - 1) / 4,
      (2 + (hτ.clock 1 : ℝ)) / 4] i : ℝ)
    (![(1 + (hτ.clock 1 : ℝ)) / 4, 1 / 4, (2 - (hτ.clock 1 : ℝ)) / 4] i : ℝ)) ?_
    (match i with | 0 => rfl | 1 => rfl | 2 => rfl)
  fin_cases i <;> simp [hτ.top.self_of_nhds, pairSign] <;> norm_num

include hτ in
/-- A point beside no point is where the growing disc starts. -/
theorem pts_grow_start_right (a : C) (hn : ‖((-1 : ℝ) : ℂ)‖ = 1) :
    (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow a), rowObj k θ FreeMonoidalCategory.unit])).pts =
      framedPoints (discFrames (Canon.DiscMotion.grow r ((-1 : ℝ) : ℂ) hn)
        (fun _ : Fin 1 => 0) hτ.clock · 0) fun _ => a := by
  refine (pts_pairJuxtapose_configFrame k θ (P := rowObj k θ (pointRow a))
    (Q := rowObj k θ FreeMonoidalCategory.unit) (fun _ => one_ne_zero) (fun _ => by simp)
    (fun j => j.elim0) (fun j => j.elim0) (pts_rowBoundary_configFrame a)
    pts_rowBoundary_unit).trans ?_
  rw [framedPoints_union_zero]
  refine congrArg (framedPoints · _) (funext fun i => ?_)
  simp [discFrames, hτ.clock_zero, Canon.DiscMotion.grow]

include hτ in
/-- No point beside a point is where the growing disc starts. -/
theorem pts_grow_start_left (a : C) (hn : ‖((1 : ℝ) : ℂ)‖ = 1) :
    (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ FreeMonoidalCategory.unit, rowObj k θ (pointRow a)])).pts =
      framedPoints (discFrames (Canon.DiscMotion.grow r ((1 : ℝ) : ℂ) hn)
        (fun _ : Fin 1 => 0) hτ.clock · 0) fun _ => a := by
  refine (pts_pairJuxtapose_configFrame k θ (P := rowObj k θ FreeMonoidalCategory.unit)
    (Q := rowObj k θ (pointRow a)) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => one_ne_zero) (fun _ => by simp) pts_rowBoundary_unit
    (pts_rowBoundary_configFrame a)).trans ?_
  rw [framedPoints_zero_union]
  refine congrArg (framedPoints · _) (funext fun i => ?_)
  simp [discFrames, hτ.clock_zero, Canon.DiscMotion.grow]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
include hτ in
/-- A point at the centre is where the growing disc ends. -/
theorem pts_grow_end (a : C) {ε : ℂ} (hn : ‖ε‖ = 1) :
    (rowBoundary (pointRow a)).pts =
      framedPoints (discFrames (Canon.DiscMotion.grow r ε hn) (fun _ : Fin 1 => 0) hτ.clock · 1)
        fun _ => a := by
  rw [pts_rowBoundary_configFrame]
  refine congrArg (framedPoints · _) (funext fun i => ?_)
  simp [discFrames, hτ.clock_one, Canon.DiscMotion.grow]

variable (hθ : TensorCat.IsRibbon θ)

include hτ in
/-- **Associativity against its motion.** -/
theorem fork_assoc_discFrames (a b c : C) :
    (pairJuxtapose k θ).map (pairHom k θ (fork k θ hθ a b).hom (𝟙 _)) ≫
        (fork k θ hθ (a ⊗ b) c).hom ≫ (pointCoupon k θ hθ).map (α_ a b c).hom =
      frameTrack k θ (isRowPath_assoc hτ r).isFramePath (pts_assoc_start k θ hτ r a b c)
          (pts_assoc_end k θ hτ r a b c) ≫
        (pairJuxtapose k θ).map (pairHom k θ (𝟙 _) (fork k θ hθ b c).hom) ≫
          (fork k θ hθ a (b ⊗ c)).hom :=
  fork_assoc hθ a b c ⟨3, _, _, isRowPath_assoc hτ r, _, _, rfl⟩

include hτ in
/-- **The left unit against its motion.** -/
theorem fork_unit_left_discFrames (a : C) (hn : ‖((1 : ℝ) : ℂ)‖ = 1) :
    (pairJuxtapose k θ).map (pairHom k θ (unitFork k θ hθ).hom (𝟙 _)) ≫
        (fork k θ hθ (𝟙_ C) a).hom ≫ (pointCoupon k θ hθ).map (λ_ a).hom =
      frameTrack k θ (isRowPath_grow hτ r (ε := 1) (by norm_num) hn).isFramePath
          (pts_grow_start_left k θ hτ r a hn) (pts_grow_end hτ r a hn) :=
  fork_unit_left hθ a ⟨1, _, _, isRowPath_grow hτ r (ε := 1) (by norm_num) hn, _, _, rfl⟩

include hτ in
/-- **The right unit against its motion.** -/
theorem fork_unit_right_discFrames (a : C) (hn : ‖((-1 : ℝ) : ℂ)‖ = 1) :
    (pairJuxtapose k θ).map (pairHom k θ (𝟙 _) (unitFork k θ hθ).hom) ≫
        (fork k θ hθ a (𝟙_ C)).hom ≫ (pointCoupon k θ hθ).map (ρ_ a).hom =
      frameTrack k θ (isRowPath_grow hτ r (ε := -1) (by norm_num) hn).isFramePath
          (pts_grow_start_right k θ hτ r a hn) (pts_grow_end hτ r a hn) :=
  fork_unit_right hθ a ⟨1, _, _, isRowPath_grow hτ r (ε := -1) (by norm_num) hn, _, _, rfl⟩

include hτ in
/-- **The braiding against the half turn.** -/
theorem fork_braiding_discFrames (a b : C) :
    (fork k θ hθ a b).hom ≫ (pointCoupon k θ hθ).map (β_ a b).hom =
      frameTrack k θ (isCrossPath_halfTurn hτ r).isFramePath
          ((pts_pairJuxtapose_points k θ a b).trans (congrArg (framedPoints · _)
            (funext fun i => (halfTurn_frames_zero hτ r i).symm)))
          ((pts_pairJuxtapose_points_swap k θ a b).trans (congrArg (framedPoints · _)
            (funext fun i => (halfTurn_frames_one hτ r i).symm))) ≫
        (fork k θ hθ b a).hom :=
  fork_braiding k θ hθ a b (isCrossPath_halfTurn hτ r) (halfTurn_frames_zero hτ r)
    (halfTurn_frames_one hτ r) _ _

end SkeinCat

end RibbonGraphB

end
