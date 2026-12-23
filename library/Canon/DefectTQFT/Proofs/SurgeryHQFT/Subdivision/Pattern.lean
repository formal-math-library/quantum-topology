/-
Patterns of five vertices in a system and in the balls of moves.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Stellar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Exchange

/-!
# Patterns of five vertices

In a pattern the tetrahedra agree where their five coordinates agree, their signs alternate with
the missing vertex, and a degree of paths comes from potentials at the five vertices.  In a ball
with five coordinates whose two systems miss complementary vertices the two systems agree at
every common point of their coordinates.

## Main results

* `DefectTQFT.ModelBall.FiveCoordinates.cell_eq_cell_of_point_eq`: the two sides agree.
* `DefectTQFT.ModelBall.FiveCoordinates.exists_lift`: maps of one side descend to the ball.
* `DefectTQFT.TetraSystem.IsPattern.cell_eq_of_point_eq`: a pattern agrees with its coordinates.
* `DefectTQFT.TetraSystem.IsPattern.exists_sign`: the signs alternate.
* `DefectTQFT.SurgeryHQFT.PathDegree.exists_potential`: the potentials.
-/

open Function Set CategoryTheory MonoidalCategory Topology

universe w' v u

noncomputable section

namespace DefectTQFT

open TetraSystem
open ModelBall (point)

namespace ModelBall

/-- A point of the common face of two facets has one list of five coordinates. -/
theorem point_face_comm {p q : Fin 5} (h : q ≠ p) (w : stdSimplex ℝ (Fin 3)) :
    point p (stdSimplex.map (place p q).succAbove w) =
      point q (stdSimplex.map (place q p).succAbove w) := by
  rw [point, point, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f w) (funext fun i => succAbove_place_comm h i)

/-- Two facets share a point only on their common face. -/
theorem exists_face_of_point_eq {p q : Fin 5} (h : q ≠ p) {y y' : stdSimplex ℝ (Fin 4)}
    (e : point p y = point q y') : ∃ w, y = stdSimplex.map (place p q).succAbove w ∧
      y' = stdSimplex.map (place q p).succAbove w := by
  have hy : y (place p q) = 0 := by
    rw [← point_apply p y, succAbove_place h, e, point_apply_self]
  obtain ⟨w, hw⟩ := stdSimplex.exists_map_succAbove_eq (place p q) y hy
  exact ⟨w, hw.symm, point_injective q (by rw [← e, ← hw, point_face_comm h])⟩

theorem point_edgeCurve {p a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p) (s : unitInterval) :
    point p (edgeCurve (place p a) (place p b) s) = edgeCurve a b s := by
  have congr_ends : ∀ {a' b' : Fin 5}, a' = a → b' = b → edgeCurve a' b' s = edgeCurve a b s := by
    rintro _ _ rfl rfl
    rfl
  rw [point, map_edgeCurve]
  exact congr_ends (succAbove_place ha) (succAbove_place hb)

theorem point_edgeMiddle {p a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p) :
    point p (edgeMiddle (place p a) (place p b)) = edgeMiddle a b := by
  rw [point, map_edgeMiddle, succAbove_place ha, succAbove_place hb]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ} {M : ModelBall C ι n} {missing : ∀ i, Fin (M.system i).card ↪ Fin 5}
  (h : M.FiveCoordinates missing)

namespace FiveCoordinates

include h in
/-- **Systems that miss different vertices agree at equal coordinates.** -/
theorem cell_eq_cell_of_point_eq {i i' : ι} (hd : Disjoint (range (missing i)) (range (missing i')))
    {t : Fin (M.system i).card} {t' : Fin (M.system i').card} {y y' : stdSimplex ℝ (Fin 4)}
    (e : point (missing i t) y = point (missing i' t') y') :
    (M.system i).cell t y = (M.system i').cell t' y' := by
  have hf : ((M.system i).cell t y : ℝ × ℝ × ℝ) ∈ frontier M.space :=
    (h.mem_frontier_iff i t y).2 ⟨missing i' t', disjoint_right.1 hd ⟨t', rfl⟩, by
      rw [e, point_apply_self]⟩
  obtain ⟨t'', y'', e'⟩ := (M.system i').cell_surjective ((M.system i).cell t y)
  rw [← e', h.cell_eq_iff, ← h.point_eq_of_frontier i i' t t'' y y'' e'.symm hf]
  exact e

include h in
/-- Maps of the tetrahedra of one system that agree at equal coordinates descend to the ball. -/
theorem exists_lift {W : Type*} [TopologicalSpace W] (i : ι)
    (f : Fin (M.system i).card → C(stdSimplex ℝ (Fin 4), W))
    (hf : ∀ t t' y y', point (missing i t) y = point (missing i t') y' → f t y = f t' y') :
    ∃ E : C(M.space, W), ∀ t y, E ((M.system i).cell t y) = f t y := by
  have : CompactSpace M.space := isCompact_iff_compactSpace.1 M.isCompact_space
  let q : C((Σ _ : Fin (M.system i).card, stdSimplex ℝ (Fin 4)), M.space) :=
    ⟨fun z => (M.system i).cell z.1 z.2, continuous_sigma fun t => ((M.system i).cell t).continuous⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun x => by
    obtain ⟨t, y, hy⟩ := (M.system i).cell_surjective x
    exact ⟨⟨t, y⟩, hy⟩) q.continuous
  let F : C((Σ _ : Fin (M.system i).card, stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => f z.1 z.2, continuous_sigma fun t => (f t).continuous⟩
  have hF : FactorsThrough F q := fun z z' e => hf _ _ _ _ ((h.cell_eq_iff i _ _ _ _).1 e)
  exact ⟨hq.lift F hF, fun t y => DFunLike.congr_fun (hq.lift_comp F hF) ⟨t, y⟩⟩

end FiveCoordinates

end ModelBall

namespace TetraSystem.IsPattern

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card} (h : T.IsPattern P old)

include h in
/-- **In a pattern equal coordinates give one point.** -/
theorem cell_eq_of_point_eq {p q : Fin 5} (hp : p ∈ P) (hq : q ∈ P)
    {y y' : stdSimplex ℝ (Fin 4)} (e : point p y = point q y') :
    T.cell (old p) y = T.cell (old q) y' := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [ModelBall.point_injective p e]
  obtain ⟨w, rfl, rfl⟩ := ModelBall.exists_face_of_point_eq hpq.symm e
  exact T.cell_face _ _ (h.mate_old p hp q hq hpq) w

include h in
/-- **The signs of a pattern alternate with the missing vertex.** -/
theorem exists_sign (hP : P.Nonempty) :
    ∃ σ : Bool, ∀ p ∈ P, T.positive (old p) = xor σ (decide (Even (p : ℕ))) := by
  obtain ⟨r, hr⟩ := hP
  have key : ∀ (p q : Fin 5) (b b' : Bool), q ≠ p →
      (b == DualModel.isUpper (place p q)) = !(b' == DualModel.isUpper (place q p)) →
        b = xor (xor b' (decide (Even (q : ℕ)))) (decide (Even (p : ℕ))) := by decide
  refine ⟨xor (T.positive (old r)) (decide (Even (r : ℕ))), fun p hp => ?_⟩
  rcases eq_or_ne p r with rfl | hpr
  · cases T.positive (old p) <;> cases decide (Even (p : ℕ)) <;> rfl
  · exact key p r _ _ hpr.symm (T.direction _ _ (h.mate_old p hp r hr hpr))

end TetraSystem.IsPattern

namespace SurgeryHQFT.PathDegree

variable {W : Type} [TopologicalSpace W] {G : Type w'} [Group G] (ρ : PathDegree W G) {B : Set W}
  {T : TetraSystem W B}

theorem deg_edge_self (t : Fin T.card) (a : Fin 4) : ρ.deg (T.edge t a a) = 1 :=
  left_eq_mul.1 (ρ.deg_edge_trans T t a a a)

variable {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card}

/-- An edge that two tetrahedra of a pattern share has one degree. -/
theorem deg_edge_pattern (h : T.IsPattern P old) {p q a b : Fin 5} (hp : p ∈ P) (hq : q ∈ P)
    (hap : a ≠ p) (hbp : b ≠ p) (haq : a ≠ q) (hbq : b ≠ q) :
    ρ.deg (T.edge (old p) (place p a) (place p b)) =
      ρ.deg (T.edge (old q) (place q a) (place q b)) :=
  ρ.deg_eq_of_apply_eq _ _ fun s => h.cell_eq_of_point_eq hp hq
    (by rw [ModelBall.point_edgeCurve hap hbp, ModelBall.point_edgeCurve haq hbq])

/-- **Potentials at the five vertices of a pattern.** -/
theorem exists_potential (h : T.IsPattern P old) (hP : 2 ≤ P.card) {r : Fin 5} (hr : r ∉ P) :
    ∃ u : Fin 5 → G, ∀ p ∈ P, ∀ a b, a ≠ p → b ≠ p →
      ρ.deg (T.edge (old p) (place p a) (place p b)) = (u a)⁻¹ * u b := by
  have hex : ∀ a, ∃ p ∈ P, p ≠ a := fun a => Finset.exists_mem_ne hP a
  choose ch hch hcha using hex
  refine ⟨fun a => ρ.deg (T.edge (old (ch a)) (place (ch a) r) (place (ch a) a)),
    fun p hp a b ha hb => ?_⟩
  have hrp : ∀ {p}, p ∈ P → r ≠ p := fun hp e => hr (e ▸ hp)
  dsimp only
  rw [ρ.deg_edge_pattern h (hch a) hp (hrp (hch a)) (hcha a).symm (hrp hp) ha,
    ρ.deg_edge_pattern h (hch b) hp (hrp (hch b)) (hcha b).symm (hrp hp) hb]
  rw [ρ.deg_edge_trans T (old p) (place p r) (place p a) (place p b), inv_mul_cancel_left]

end SurgeryHQFT.PathDegree

end DefectTQFT

end
