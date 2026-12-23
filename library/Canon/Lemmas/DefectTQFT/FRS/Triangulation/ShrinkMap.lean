/-
Shrinking disjoint balls of a space to points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.ShrinkBall
import Canon.Lemmas.Jordan.Arc

/-!
# Shrinking disjoint balls

In a Hausdorff space with finitely many disjoint parametrised balls the smaller, concentric unit
balls are shrunk to points by a deformation which moves only the larger balls.

## Main definitions

* `DefectTQFT.FRS.IsBallFamily G R`: the maps `G` parametrise disjoint balls, of radii `R`.
* `DefectTQFT.FRS.shrinkMap G R a s`: the deformation at the time `s`.

## Main results

* `DefectTQFT.FRS.IsBallFamily.shrinkMap_eq_iff`: its fibres.
* `DefectTQFT.FRS.IsBallFamily.continuousOn_shrinkMap`: it is continuous.
-/

open Set Metric Function Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maps `G i` parametrise, on balls of radius `R i > 1`, disjoint balls of the space. -/
structure IsBallFamily (G : ι → E → X) (R : ι → ℝ) : Prop where
  one_lt : ∀ i, 1 < R i
  continuousOn : ∀ i, ContinuousOn (G i) (closedBall 0 (R i))
  injOn : ∀ i, InjOn (G i) (closedBall 0 (R i))
  isOpen : ∀ i, IsOpen (G i '' ball 0 (R i))
  disjoint : ∀ i j, i ≠ j → Disjoint (G i '' closedBall 0 (R i)) (G j '' closedBall 0 (R j))

open Classical in
/-- The deformation which shrinks the unit balls to their points `a i`. -/
def shrinkMap (G : ι → E → X) (R : ι → ℝ) (a : ι → E) (s : ℝ) (x : X) : X :=
  if h : ∃ i, ∃ q ∈ closedBall 0 (R i), G i q = x then
    G h.choose (shrinkBall (a h.choose) (R h.choose) s h.choose_spec.choose)
  else x

namespace IsBallFamily

variable {G : ι → E → X} {R : ι → ℝ} (h : IsBallFamily G R) {a : ι → E} {s : ℝ}
include h

omit [NormedSpace ℝ E] in
theorem eq_of_eq {i j : ι} {q q' : E} (hq : q ∈ closedBall 0 (R i)) (hq' : q' ∈ closedBall 0 (R j))
    (he : G i q = G j q') : i = j ∧ q = q' := by
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint i j hne) ⟨q, hq, rfl⟩ ⟨q', hq', he.symm⟩
  subst hij
  exact ⟨rfl, h.injOn i hq hq' he⟩

theorem shrinkMap_apply {i : ι} {q : E} (hq : q ∈ closedBall 0 (R i)) :
    shrinkMap G R a s (G i q) = G i (shrinkBall (a i) (R i) s q) := by
  have hex : ∃ i', ∃ q' ∈ closedBall 0 (R i'), G i' q' = G i q := ⟨i, q, hq, rfl⟩
  rw [shrinkMap, dif_pos hex]
  obtain ⟨hi, hqq⟩ := h.eq_of_eq hex.choose_spec.choose_spec.1 hq hex.choose_spec.choose_spec.2
  rw [hqq, hi]

omit h [TopologicalSpace X] in
theorem shrinkMap_of_notMem {x : X} (hx : ∀ i, x ∉ G i '' closedBall 0 (R i)) :
    shrinkMap G R a s x = x :=
  dif_neg fun ⟨i, q, hq, e⟩ => hx i ⟨q, hq, e⟩

omit h [TopologicalSpace X] [NormedSpace ℝ E] in
/-- Every point is in one of the balls or fixed. -/
theorem shrinkMap_cases (x : X) : (∃ i, ∃ q ∈ closedBall 0 (R i), G i q = x) ∨
    (∀ i, x ∉ G i '' closedBall 0 (R i)) := by
  by_cases hx : ∃ i, ∃ q ∈ closedBall 0 (R i), G i q = x
  · exact .inl hx
  · exact .inr fun i ⟨q, hq, e⟩ => hx ⟨i, q, hq, e⟩

theorem shrinkMap_mem (ha : ∀ i, ‖a i‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) {i : ι} {q : E}
    (hq : q ∈ closedBall 0 (R i)) : shrinkBall (a i) (R i) s q ∈ closedBall 0 (R i) := by
  rw [mem_closedBall_zero_iff] at hq ⊢
  exact norm_shrinkBall_le (ha i) hs (h.one_lt i).le hq

theorem shrinkMap_zero (x : X) : shrinkMap G R a 0 x = x := by
  rcases shrinkMap_cases (G := G) (R := R) x with ⟨i, q, hq, rfl⟩ | hx
  · rw [h.shrinkMap_apply hq, shrinkBall_zero]
  · exact shrinkMap_of_notMem hx

/-- **Fibres.** -/
theorem shrinkMap_eq_iff (ha : ∀ i, ‖a i‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) {x y : X} :
    shrinkMap G R a s x = shrinkMap G R a s y ↔ x = y ∨ s = 1 ∧
      ∃ i, x ∈ G i '' closedBall 0 1 ∧ y ∈ G i '' closedBall 0 1 := by
  constructor
  · intro heq
    rcases shrinkMap_cases (G := G) (R := R) x with ⟨i, q, hq, rfl⟩ | hx <;>
      rcases shrinkMap_cases (G := G) (R := R) y with ⟨j, q', hq', rfl⟩ | hy
    · rw [h.shrinkMap_apply hq, h.shrinkMap_apply hq'] at heq
      obtain ⟨rfl, he⟩ := h.eq_of_eq (h.shrinkMap_mem ha hs hq) (h.shrinkMap_mem ha hs hq') heq
      rcases (shrinkBall_eq_iff (h.one_lt i) (ha i) hs).1 he with rfl | ⟨h1, h2, h3⟩
      · exact .inl rfl
      · exact .inr ⟨h1, i, ⟨q, mem_closedBall_zero_iff.2 h2, rfl⟩,
          ⟨q', mem_closedBall_zero_iff.2 h3, rfl⟩⟩
    · rw [h.shrinkMap_apply hq, shrinkMap_of_notMem hy] at heq
      exact (hy i ⟨_, h.shrinkMap_mem ha hs hq, heq⟩).elim
    · rw [h.shrinkMap_apply hq', shrinkMap_of_notMem hx] at heq
      exact (hx j ⟨_, h.shrinkMap_mem ha hs hq', heq.symm⟩).elim
    · rw [shrinkMap_of_notMem hx, shrinkMap_of_notMem hy] at heq
      exact .inl heq
  · rintro (rfl | ⟨rfl, i, ⟨q, hq, rfl⟩, ⟨q', hq', rfl⟩⟩)
    · rfl
    · have hle := closedBall_subset_closedBall (x := (0 : E)) (h.one_lt i).le
      rw [h.shrinkMap_apply (hle hq), h.shrinkMap_apply (hle hq'),
        shrinkBall_one (h.one_lt i) (mem_closedBall_zero_iff.1 hq),
        shrinkBall_one (h.one_lt i) (mem_closedBall_zero_iff.1 hq')]

theorem surjective_shrinkMap (hs : s ∈ Icc (0 : ℝ) 1) : Surjective (shrinkMap G R a s) :=
    fun y => by
  rcases shrinkMap_cases (G := G) (R := R) y with ⟨i, p, hp, rfl⟩ | hy
  · obtain ⟨q, hq⟩ := surjective_shrinkBall (a := a i) (h.one_lt i) hs p
    have hqR : q ∈ closedBall 0 (R i) := by
      rw [mem_closedBall_zero_iff] at hp ⊢
      by_contra hlt
      rw [shrinkBall_of_le (h.one_lt i) (not_le.1 hlt).le] at hq
      exact hlt (hq ▸ hp)
    exact ⟨G i q, by rw [h.shrinkMap_apply hqR, hq]⟩
  · exact ⟨y, shrinkMap_of_notMem hy⟩

/-- The deformation is continuous. -/
theorem continuousOn_shrinkMap [Finite ι] [T2Space X] [ProperSpace E] (ha : ∀ i, ‖a i‖ ≤ 1) :
    ContinuousOn (uncurry (shrinkMap G R a)) (Icc 0 1 ×ˢ univ) := by
  have hK : ∀ i, IsCompact (closedBall (0 : E) (R i)) := fun i => isCompact_closedBall _ _
  -- the closed cover
  let K : Option ι → Set X := fun o => o.elim (⋃ i, G i '' ball 0 (R i))ᶜ
    fun i => G i '' closedBall 0 (R i)
  have hKc : ∀ o, IsClosed (K o) := fun o => by
    cases o with
    | none => exact (isOpen_iUnion h.isOpen).isClosed_compl
    | some i => exact ((hK i).image_of_continuousOn (h.continuousOn i)).isClosed
  have hcov : ∀ x, ∃ o, x ∈ K o := fun x => by
    by_cases hx : ∃ i, x ∈ G i '' ball 0 (R i)
    · obtain ⟨i, q, hq, rfl⟩ := hx
      exact ⟨some i, q, ball_subset_closedBall hq, rfl⟩
    · exact ⟨none, by simpa [K] using hx⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite fun o : Option ι =>
    (fun p : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × X)) => p.1.2) ⁻¹' K o).continuous ?_
    (fun o => (hKc o).preimage (by fun_prop)) fun o => ?_
  · exact iUnion_eq_univ_iff.2 fun p => hcov p.1.2
  cases o with
  | none =>
    refine (continuous_snd.comp continuous_subtype_val).continuousOn.congr fun p hp => ?_
    show shrinkMap G R a p.1.1 p.1.2 = p.1.2
    rcases shrinkMap_cases (G := G) (R := R) p.1.2 with ⟨i, q, hq, e⟩ | hx
    · rw [← e, h.shrinkMap_apply hq, shrinkBall_of_le (h.one_lt i)]
      by_contra hlt
      refine hp (mem_iUnion.2 ⟨i, q, ?_, e⟩)
      rw [mem_ball_zero_iff]
      exact not_le.1 hlt
    · exact shrinkMap_of_notMem hx
  | some i =>
    have hinv := Jordan.continuousOn_invFunOn (hK i) (h.continuousOn i) (h.injOn i)
    have h1 : ContinuousOn (fun p : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × X)) =>
        invFunOn (G i) (closedBall 0 (R i)) p.1.2) ((fun p => p.1.2) ⁻¹' K (some i)) :=
      hinv.comp (f := fun p : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × X)) => p.1.2)
        (continuous_snd.comp continuous_subtype_val).continuousOn fun p hp => hp
    have hcomp : ContinuousOn (fun p : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × X)) =>
        G i (shrinkBall (a i) (R i) p.1.1 (invFunOn (G i) (closedBall 0 (R i)) p.1.2)))
        ((fun p => p.1.2) ⁻¹' K (some i)) := by
      refine (h.continuousOn i).comp ((continuous_shrinkBall (a i) (R i)).comp_continuousOn
        (ContinuousOn.prodMk (continuous_fst.comp continuous_subtype_val).continuousOn h1)) ?_
      rintro p ⟨q, hq, e⟩
      exact h.shrinkMap_mem ha p.2.1 (invFunOn_mem ⟨q, hq, e⟩)
    refine hcomp.congr ?_
    rintro p ⟨q, hq, e⟩
    change G i q = p.1.2 at e
    show shrinkMap G R a p.1.1 p.1.2 =
      G i (shrinkBall (a i) (R i) p.1.1 (invFunOn (G i) (closedBall 0 (R i)) p.1.2))
    rw [← e, h.shrinkMap_apply hq, (h.injOn i).leftInvOn_invFunOn hq]

end IsBallFamily

end DefectTQFT.FRS

end
