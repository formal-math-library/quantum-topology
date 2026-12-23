/-
Planar surfaces from circles round discs up to the bounding circle.
-/
import Canon.Lemmas.CircleCore.Geometry.Circles
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSurfaces

/-!
# Planar surfaces up to the bounding circle

A surface from the circles round some discs up to the bounding circle is a chain of surfaces with
two levels, and surfaces with the same discs at the same level are joined by the straight path.

## Main results

* `AdditionalLemmas.Discs.SurfaceFamily.face_zero`: the upper end of a surface.
* `AdditionalLemmas.Discs.SurfaceFamily.bordism_eq`: surfaces as chains with two levels.
* `AdditionalLemmas.Discs.SurfaceFamily.exists_edge`: the straight path.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion Set

open scoped ContDiff Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

/-- **At its levels a path of surfaces is constant.** -/
theorem Circles.level_cell_mem_degenerate {m a : ℕ} {T : Circles m a}
    {h : Fin 2 → Fin m → ℝ × ℝ → ℝ} (H : ∀ i, T.IsHeight (h i)) (g : ⦋0⦌ ⟶ ⦋a⦌) :
    ((gridsMap (𝟙 _) (𝟙 _) g).app _).app _ (T.cell h H) ∈ SSet.degenerate _ 1 := by
  rw [Circles.map_cell]
  let T' := T.select g.toOrderHom
  have H' (i) : T'.IsHeight (h i) := (H i).select _
  let θ : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  refine ⟨0, Nat.one_pos, θ, T'.bordism (h 0) (H' 0), ?_⟩
  refine (PlanarFamily.toTuple_spatial (T'.family (fun _ : Fin 1 => h 0) fun _ => H' 0) θ).trans ?_
  have hI : ((T'.family (fun _ : Fin 1 => h 0) fun _ => H' 0).spatial θ).I = (T'.family h H').I :=
    funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  refine (and_congr Iff.rfl (by rw [hI])).trans (and_congr_left fun hx => ?_)
  have hx₁ : T'.level 0 < x.2.1 1 ∧ x.2.1 1 < T'.level 0 + 1 := hx 1
  have h₁ := ((H' 0).isCut β 0).eq_iff (q := (x.1 0, x.2.1 0)) hx₁.1.le hx₁.2.le
  have h₂ := ((Circles.isHeight_sum H' (fun i => ExtSimplex.mixWeight_nonneg i x.2.2.1)
    (ExtSimplex.sum_mixWeight x.2.2)).isCut β 0).eq_iff (q := (x.1 0, x.2.1 0)) hx₁.1.le hx₁.2.le
  refine Iff.trans ?_ (h₁.trans h₂.symm)
  exact Eq.congr_left (Circles.sum_mixWeight_mul (ExtSimplex.map θ x.2.2) _)

section Ends

variable {D : Set ((ℝ × ℝ) × ℝ × ℝ)} {a : ℝ} (ha : a ≤ 0)
  (hD : ∀ q ∈ region D, circleHeight q < 9 / 8)

/-- The circles round the discs `D` at the level `a`, and the bounding circle. -/
@[simps]
def endCircles : Circles 1 1 where
  discs _ := ![D, {((64, 64), 0, 1 / 2)}]
  level := ![a, 0]
  mono := Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact ha
  inside {β j q} hq := by
    fin_cases j
    · exact hD q hq
    · obtain ⟨_, rfl, hd⟩ := hq
      rwa [circleHeight_eq_discHeight]
  disjoint _ _ := Subsingleton.elim _ _

variable {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h₁ : IsCut (fun d : D => discHeight d.1) a h)
  (h₂ : IsCut (fun _ : Unit => circleHeight) 0 h)

include hh h₁ h₂ in
theorem isHeight_endCircles : (endCircles ha hD).IsHeight fun _ => h where
  contDiff _ := hh
  isCut _ j := by
    fin_cases j
    · exact h₁
    · rw [circleHeight_eq_discHeight] at h₂
      exact h₂.of_surjective (φ := fun _ => ⟨_, rfl⟩) fun ⟨_, rfl⟩ => ⟨(), rfl⟩

end Ends

end CircleCore

namespace Discs.SurfaceFamily

open CircleCore

section Bordism

variable {l : ℕ} {Z : SurfaceFamily l} (hZ : ∀ q ∈ region Z.discs, circleHeight q < 9 / 8)

theorem isHeight (i : Fin (l + 1)) : (endCircles Z.level_nonpos hZ).IsHeight fun _ => Z.height i :=
  isHeight_endCircles _ _ (Z.contDiff i) (Z.isCut i) (Z.isCut_zero i)

/-- **Surfaces are chains with two levels.** -/
theorem bordism_eq_cell :
    Z.bordism = (endCircles Z.level_nonpos hZ).cell (fun i _ => Z.height i) (isHeight hZ) := by
  have hI : Z.family.I = levelCuts ![Z.level, 0] (endCircles Z.level_nonpos hZ).mono l := by
    funext i
    match i with
    | 0 =>
      refine IntSimplex.ext (funext fun j => funext fun p => ?_)
        (funext fun j => funext fun p => ?_)
      · exact (Z.cut_zero j p).1.trans (by change Fin 2 at j; fin_cases j <;> rfl)
      · exact (Z.cut_zero j p).2.trans (by change Fin 2 at j; fin_cases j <;> rfl)
    | 1 =>
      exact IntSimplex.ext (funext fun j => funext fun p => (Z.cut_one j p).1)
        (funext fun j => funext fun p => (Z.cut_one j p).2)
    | 2 =>
      exact IntSimplex.ext (funext fun j => funext fun p => (Z.cut_two j p).1)
        (funext fun j => funext fun p => (Z.cut_two j p).2)
  rw [← Z.toTuple_family]
  exact PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => and_congr Iff.rfl (by rw [hI]; rfl)

end Bordism

variable {Z : SurfaceFamily 0} (hZ : ∀ q ∈ region Z.discs, circleHeight q < 9 / 8)

/-- A surface is the bordism of its height. -/
theorem bordism_eq :
    Z.bordism = (endCircles Z.level_nonpos hZ).bordism (fun _ => Z.height 0) (isHeight hZ 0) :=
  (bordism_eq_cell hZ).trans (Circles.cell_eq _ _ rfl fun _ _ _ _ _ _ =>
    Eq.congr_left (Finset.sum_congr rfl fun i _ => by rw [Fin.fin_one_eq_zero i]))

variable (Z) in
/-- The upper end of a planar surface is the bounding circle. -/
theorem face_zero :
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (0 : Fin 2))) Z.bordism = circle := by
  let φ := (consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))
  let ψ := (consFunctor 2).map
    (𝟙 ⦋1⦌ ×ₘ (consFunctor 1).map (SimplexCategory.δ (0 : Fin 2) ×ₘ 𝟙 (zeroIndex 1)))
  let Q := (PlanarFamily.ofGraph isGraphBordism_circle).reindex fun i => (φ i).toOrderHom
  have e : circle = Q.toTuple := by
    rw [← PlanarFamily.toTuple_reindex, PlanarFamily.toTuple_circle]
    rfl
  have e' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (0 : Fin 2))) Z.bordism =
      (Z.family.reindex fun i => (ψ i).toOrderHom).toTuple := by
    rw [← PlanarFamily.toTuple_reindex, Z.toTuple_family]
    exact congrArg (fun t => objMap t Z.bordism)
      (grids_map_right (PBordFrGamma 3 3) (1 : ℕ) (op ⦋1⦌) (SimplexCategory.δ (0 : Fin 2)).op)
  have hI : (Z.family.reindex fun i => (ψ i).toOrderHom).I = Q.I := by
    funext i
    match i with
    | 0 =>
      refine IntSimplex.ext (funext fun j => funext fun p => ?_)
        (funext fun j => funext fun p => ?_)
      · match j with
        | 0 => exact (Z.cut_zero (0 : Fin 2) p).1
        | 1 => exact (Z.cut_zero (1 : Fin 2) p).1
      · match j with
        | 0 => exact (Z.cut_zero (0 : Fin 2) p).2
        | 1 => exact (Z.cut_zero (1 : Fin 2) p).2
    | 1 =>
      refine IntSimplex.ext (funext fun j => funext fun p => ?_)
        (funext fun j => funext fun p => ?_)
      · match j with
        | 0 => exact (Z.cut_one (1 : Fin 2) p).1
      · match j with
        | 0 => exact (Z.cut_one (1 : Fin 2) p).2.trans (zero_add 1)
    | 2 =>
      refine IntSimplex.ext (funext fun j => funext fun p => ?_)
        (funext fun j => funext fun p => ?_)
      · match j with
        | 0 => exact (Z.cut_two (0 : Fin 1) p).1
      · match j with
        | 0 => exact (Z.cut_two (0 : Fin 1) p).2
  rw [e, e']
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  refine (and_congr Iff.rfl (by rw [hI])).trans (and_congr_left fun hx => ?_)
  have hs := ExtSimplex.sum_mixWeight x.2.2
  rw [Fin.sum_univ_one] at hs
  change ∑ i : Fin 1, ExtSimplex.mixWeight i x.2.2.1 * Z.height i (x.1 0, x.2.1 0) = x.2.1 1 ↔
    circleHeight (x.1 0, x.2.1 0) = x.2.1 1
  rw [Fin.sum_univ_one, hs, one_mul]
  have hx₁ : 0 < x.2.1 1 ∧ x.2.1 1 < 1 := hx 1
  simpa using (Z.isCut_zero 0).eq_iff hx₁.1.le (by linarith)

include hZ in
/-- **Surfaces with the same circles are joined by the straight path**, which is constant at both
ends. -/
theorem exists_edge {Z' : SurfaceFamily 0} (hd : Z'.discs = Z.discs) (hl : Z'.level = Z.level) :
    ∃ (P : SurfaceFamily 1) (s : SSet.Edge Z.bordism Z'.bordism),
      IsVertex Z P 0 ∧ IsVertex Z' P 1 ∧ s.edge = P.bordism ∧
        ∀ i : Fin 2, ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)).app _).app _ s.edge ∈
            SSet.degenerate _ 1 ∧
          ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ s.edge ∈
            (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  have h := Z'.isCut 0
  rw [hl] at h
  have h₁ : IsCut (fun d : Z.discs => discHeight d.1) Z.level (Z'.height 0) := by
    revert h
    rw [hd]
    exact id
  let P : SurfaceFamily 1 := .ofHeights (h := ![Z.height 0, Z'.height 0])
    (Fin.forall_fin_two.2 ⟨Z.contDiff 0, Z'.contDiff 0⟩) (Fin.forall_fin_two.2 ⟨Z.isCut 0, h₁⟩)
    (Fin.forall_fin_two.2 ⟨Z.isCut_zero 0, Z'.isCut_zero 0⟩) Z.level_nonpos
  have key {Z' : SurfaceFamily 0} {i : Fin 2} (hl : Z'.level = P.level)
      (hi : Z'.height 0 = P.height (i.succAbove 0)) :
      ((Bord 1 1).obj (op (zeroIndex 1))).map (SimplexCategory.δ i).op P.bordism = Z'.bordism :=
    (bordism_ext (Z := Z') (Z' := P.restrict (SimplexCategory.δ i)) hl
      (funext (Fin.forall_fin_one.2 hi))).symm
  have e := bordism_eq_cell (Z := P) hZ
  exact ⟨P, SSet.Edge.mk P.bordism (key rfl rfl) (key hl rfl), ⟨rfl, rfl, rfl⟩, ⟨hd, hl, rfl⟩, rfl,
    fun i => ⟨mem_of_eq_of_mem (congrArg _ e) (Circles.level_cell_mem_degenerate _ _),
      mem_of_eq_of_mem (congrArg _ e) (Circles.side_cell_mem_unitCells _ i)⟩⟩

end Discs.SurfaceFamily

end AdditionalLemmas
