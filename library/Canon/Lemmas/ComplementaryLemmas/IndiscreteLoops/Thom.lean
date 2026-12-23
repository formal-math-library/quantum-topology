import Canon.AlgebraicTopology.Bordism.MadsenTillmann
import Canon.Lemmas.ComplementaryLemmas.IndiscreteLoops.Basic

/-!
# A map of a Thom spectrum into an indiscrete infinite loop space

Away from its base point a Thom space consists of vectors of norm less than `1`, and the structure
maps of the Thom spectrum append a coordinate. So one may send the base point to the empty set and
every other point to the inside of the infinite cube: this is a map of spectra into the indiscrete
sequence of loop spaces, and it is not constant.

## Main results

* `ComplementaryLemmas.IndiscreteLoops.slices_thom`: the law of a map of spectra.
* `ComplementaryLemmas.IndiscreteLoops.sphereTower`: the tower whose Thom spectrum is the sphere spectrum.
-/

open CategoryTheory Manifold unitInterval

namespace ComplementaryLemmas.IndiscreteLoops

section Thom

variable {d n : ℕ} {X : Type} [TopologicalSpace X] [MulAction (GL (Fin n) ℝ) X]
  [ContinuousSMul (GL (Fin n) ℝ) X] (ξ : EquivariantGrassmannMap d n X)

/-- A vector of norm less than `1` is not the base point of the Thom space. -/
theorem mk_ne_thomPoint {q : ξ.normalDisc} (h : ‖q.1.2‖ ≠ 1) :
    (Quot.mk _ (.inl q) : ξ.ThomSpace) ≠ ξ.thomPoint.pt := fun e => h <| by
  let P : ξ.ThomSpace → Prop := Quot.lift (Sum.elim (fun q => ‖q.1.2‖ = 1) fun _ => True)
    (by rintro _ _ ⟨q, rfl, rfl, hq⟩; exact eq_true hq)
  exact (congrArg P e).mpr trivial

/-- A vector of norm `1` is the base point of the Thom space. -/
theorem mk_eq_thomPoint {q : ξ.normalDisc} (h : ‖q.1.2‖ = 1) :
    (Quot.mk _ (.inl q) : ξ.ThomSpace) = ξ.thomPoint.pt :=
  Quot.sound ⟨q, rfl, rfl, h⟩

end Thom

variable {d : ℕ} (T : GrassmannTower.{0} d)

/-- The map that sends the base point of a Thom space to the empty set and every other point to the
inside of the infinite cube. -/
noncomputable def thom (p : ℕ) : C((T.space p).right, Space) := by
  classical exact ⟨fun x => if x = (T.space p).pt then base else inside, continuous_top⟩

theorem thom_pt (p : ℕ) : thom T p (T.space p).pt = base :=
  if_pos rfl

theorem thom_of_ne {p : ℕ} {x : (T.space p).right} (h : x ≠ (T.space p).pt) :
    thom T p x = inside :=
  if_neg h

/-- The structure maps send a point to the base point only if it is the base point or the loop
coordinate is at an end. -/
theorem structureMap_eq_pt_iff {p : ℕ} (x : (T.space p).right) (s : I) :
    (T.structureMap p).right.hom (Quot.mk _ (x, s)) = (T.space (p + 1)).pt ↔
      x = (T.space p).pt ∨ s = 0 ∨ s = 1 := by
  have hpt : (T.structureMap p).right.hom (PointedTopCat.suspension.obj (T.space p)).pt =
      (T.space (p + 1)).pt := ConcreteCategory.congr_hom (Under.w (T.structureMap p)) PUnit.unit
  refine ⟨fun h => ?_, fun h => .trans (congrArg _ (Quot.sound ⟨h, .inl rfl⟩)) hpt⟩
  induction x using Quot.ind with
  | mk a =>
    rcases a with q | _
    · by_contra! hc
      obtain ⟨hq, h₀, h₁⟩ := hc
      refine mk_ne_thomPoint _ ?_ h
      have hq : ‖q.1.2‖ < 1 := lt_of_le_of_ne q.2.2 fun h => hq (mk_eq_thomPoint _ h)
      refine ne_of_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
      change ‖(Fin.snoc q.1.2 (2 * (s : ℝ) - 1) : Fin (p + 1) → ℝ) i‖ < 1
      cases i using Fin.lastCases with
      | last =>
        have h₀ : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => h₀ (Subtype.ext h.symm)
        have h₁ : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h₁ (Subtype.ext h)
        simp only [Fin.snoc_last, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact (norm_le_pi_norm q.1.2 i).trans_lt hq
    · exact .inl rfl

/-- The law of a map of spectra: on the image of a structure map, `thom` is given by the slices of its
value one level below. -/
theorem slices_thom (p : ℕ) (x : (T.space p).right) (s : I) :
    thom T (p + 1) ((T.structureMap p).right.hom (Quot.mk _ (x, s))) = slices (thom T p x) s := by
  by_cases h : (T.structureMap p).right.hom (Quot.mk _ (x, s)) = (T.space (p + 1)).pt
  · rw [h, thom_pt]
    refine Subtype.ext (Set.eq_empty_of_forall_notMem fun t ht => ?_).symm
    rcases (structureMap_eq_pt_iff T x s).1 h with rfl | h
    · rw [thom_pt] at ht
      exact ht
    · have hs := (cons_mem_interior.1 ((thom T p x).2 ht)).1
      exact h.elim hs.1 hs.2
  · rw [thom_of_ne T h]
    rw [structureMap_eq_pt_iff, not_or, not_or] at h
    rw [thom_of_ne T h.1]
    exact Subtype.ext (Set.ext fun t => ⟨fun ht => cons_mem_interior.2 ⟨h.2, ht⟩,
      fun ht => (cons_mem_interior.1 ht).2⟩)

/-- The tower of one-point spaces with the zero planes. Its Thom spectrum is the sphere spectrum. -/
def sphereTower : GrassmannTower.{0} 0 where
  X _ := Unit
  act _ := { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  contSMul _ := ⟨continuous_const⟩
  ξ _ := { toFun := fun _ => ⟨⊥, finrank_bot ℝ _⟩
           map_smul := fun _ _ => (Submodule.map_bot _).symm
           continuous_toFun := continuous_const }
  f _ := .id Unit
  compat p _ u := by
    simp only [Submodule.mem_bot]
    exact ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => funext fun i => by
      cases i using Fin.lastCases with
      | last => exact h.1
      | cast i => exact congrFun h.2 i⟩

/-- The centre of the sphere, a point of a Thom space other than the base point. -/
theorem exists_ne_pt (p : ℕ) : ∃ x : (sphereTower.space p).right, x ≠ (sphereTower.space p).pt :=
  ⟨Quot.mk _ (.inl ⟨((), 0), fun _ _ => dotProduct_zero _, by simp⟩),
    mk_ne_thomPoint _ (by simp)⟩

end ComplementaryLemmas.IndiscreteLoops
