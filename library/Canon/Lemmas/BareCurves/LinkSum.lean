/-
Lemmas only: the boundary links of disjoint unions of bare maps.
-/
import Canon.Lemmas.BareCurves.SkeinProduct
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain

/-!
# Boundary links of disjoint unions

The boundary of a disjoint union of two curves is the union of their boundaries.

## Main results

* `BareCurves.exists_isBoundaryLink_sum`: the boundary link of a disjoint union.
-/

open Homfly hiding thickening
open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ}

/-- Two disjoint links form a link. -/
theorem isSurfaceTangle_append {D D' : FramedCurves} (hD : IsSurfaceTangle F ∅ ∅ D)
    (hD' : IsSurfaceTangle F ∅ ∅ D')
    (hd : ∀ j j' t t', (D.2.2.2 j).1 t ≠ (D'.2.2.2 j').1 t') :
    IsSurfaceTangle F ∅ ∅ ⟨0, D.2.1 + D'.2.1, Fin.elim0, Fin.append D.2.2.2 D'.2.2.2⟩ := by
  obtain ⟨-, h1, -, h2, -, -, h3, -⟩ := hD
  obtain ⟨-, h1', -, h2', -, -, h3', -⟩ := hD'
  refine ⟨fun i => i.elim0, fun j => ?_, fun i => i.elim0, fun j j' t ht t' ht' h => ?_,
    fun i => i.elim0, fun i => i.elim0, fun j t => ?_, ?_, ?_, fun i => i.elim0⟩
  · induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using h1 j
    | right j => simpa only [Fin.append_right] using h1' j
  · induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left] at h
        exact (h2 j j' t ht t' ht' h).imp_left (congrArg _)
      | right j' =>
        simp only [Fin.append_left, Fin.append_right] at h
        exact absurd h (hd j j' t t')
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Fin.append_right] at h
        exact absurd h.symm (hd j' j t' t)
      | right j' =>
        simp only [Fin.append_right] at h
        exact (h2' j j' t ht t' ht' h).imp_left (congrArg _)
  · induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using h3 j t
    | right j => simpa only [Fin.append_right] using h3' j t
  · simp
  · simp

/-- The framed points of two links together. -/
theorem points_append {D D' : FramedCurves} (hD : IsSurfaceTangle F ∅ ∅ D)
    (hD' : IsSurfaceTangle F ∅ ∅ D')
    (hd : ∀ j j' t t', (D.2.2.2 j).1 t ≠ (D'.2.2.2 j').1 t') :
    FramedCurves.points ⟨0, D.2.1 + D'.2.1, Fin.elim0, Fin.append D.2.2.2 D'.2.2.2⟩ =
      D.points ∪ D'.points := by
  ext q
  rw [mem_union, hD.mem_points_iff, hD'.mem_points_iff,
    (isSurfaceTangle_append hD hD' hd).mem_points_iff]
  constructor
  · rintro ⟨j, h⟩
    induction j using Fin.addCases with
    | left j => exact .inl ⟨j, by simpa only [Fin.append_left] using h⟩
    | right j => exact .inr ⟨j, by simpa only [Fin.append_right] using h⟩
  · rintro (⟨j, h⟩ | ⟨j, h⟩)
    · exact ⟨Fin.castAdd _ j, by simpa only [Fin.append_left] using h⟩
    · exact ⟨Fin.natAdd _ j, by simpa only [Fin.append_right] using h⟩

variable {X : Type} [TopologicalSpace X] {Y : Set X} {i : thickening F → X}
  {f : ∀ m : thickening F, TangentSpace (𝓡 3) m}

/-- **The boundary link of a disjoint union.** -/
theorem exists_isBoundaryLink_sum {u v : BareMap Y} {D D' : ClosedLink F}
    (hD : IsBoundaryLink i f u.toFun D) (hD' : IsBoundaryLink i f v.toFun D')
    (hd : ∀ j j' t t', (D.1.2.2.2 j).1 t ≠ (D'.1.2.2.2 j').1 t') :
    ∃ L : ClosedLink F, L.1.points = D.1.points ∪ D'.1.points ∧
      IsBoundaryLink i f (u.sum v).toFun L := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hD
  obtain ⟨γ', h1', h2', h3', h4'⟩ := hD'
  let Γ : Fin (D.1.2.1 + D'.1.2.1) → ℝ → u.carrier ⊕ v.carrier :=
    Fin.append (fun j t => .inl (γ j t)) fun j t => .inr (γ' j t)
  have hl (j) : Γ (Fin.castAdd _ j) = fun t => .inl (γ j t) := Fin.append_left _ _ j
  have hr (j) : Γ (Fin.natAdd _ j) = fun t => .inr (γ' j t) := Fin.append_right _ _ j
  have e1 (j) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ j) ∧ Function.Periodic (Γ j) 1 := by
    induction j using Fin.addCases with
    | left j =>
      rw [hl]
      exact ⟨ContMDiff.inl.comp (h1 j).1, fun t => congrArg _ ((h1 j).2 t)⟩
    | right j =>
      rw [hr]
      exact ⟨ContMDiff.inr.comp (h1' j).1, fun t => congrArg _ ((h1' j).2 t)⟩
  have e2 (j t) : Γ j t ∈ (𝓡∂ 2).boundary (u.carrier ⊕ v.carrier) ∧
      0 < BorderedRiemannSurface.boundarySpeed (Γ j) univ t := by
    rw [ModelWithCorners.boundary_disjointUnion]
    induction j using Fin.addCases with
    | left j =>
      rw [hl]
      refine ⟨.inl ⟨_, (h2 j t).1, rfl⟩, ?_⟩
      simpa only [BorderedRiemannSurface.boundarySpeed, sum_chartAt_inl_apply] using (h2 j t).2
    | right j =>
      rw [hr]
      refine ⟨.inr ⟨_, (h2' j t).1, rfl⟩, ?_⟩
      simpa only [BorderedRiemannSurface.boundarySpeed, sum_chartAt_inr_apply] using (h2' j t).2
  have e3 (p) (hp : p ∈ (𝓡∂ 2).boundary (u.carrier ⊕ v.carrier)) :
      ∃! q : Fin (D.1.2.1 + D'.1.2.1) × ℝ, q.2 ∈ Ico 0 1 ∧ Γ q.1 q.2 = p := by
    rw [ModelWithCorners.boundary_disjointUnion] at hp
    obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := hp
    · obtain ⟨⟨j, t⟩, ⟨ht, h⟩, hu⟩ := h3 p hp
      refine ⟨(Fin.castAdd _ j, t), ⟨ht, by simp only [hl, h]⟩, ?_⟩
      rintro ⟨j', t'⟩ ⟨ht', h'⟩
      dsimp only at ht' h'
      induction j' using Fin.addCases with
      | left j' =>
        rw [hl] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (j', t') ⟨ht', Sum.inl_injective h'⟩)
        rfl
      | right j' =>
        rw [hr] at h'
        simp at h'
    · obtain ⟨⟨j, t⟩, ⟨ht, h⟩, hu⟩ := h3' p hp
      refine ⟨(Fin.natAdd _ j, t), ⟨ht, by simp only [hr, h]⟩, ?_⟩
      rintro ⟨j', t'⟩ ⟨ht', h'⟩
      dsimp only at ht' h'
      induction j' using Fin.addCases with
      | left j' =>
        rw [hl] at h'
        simp at h'
      | right j' =>
        rw [hr] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (j', t') ⟨ht', Sum.inr_injective h'⟩)
        rfl
  have e4 (j t) : ∃ m : thickening F, i m = Sum.elim u.toFun v.toFun (Γ j t) ∧
      (Fin.append D.1.2.2.2 D'.1.2.2.2 j).1 t = m ∧
        (Fin.append D.1.2.2.2 D'.1.2.2.2 j).2 t = f m := by
    induction j using Fin.addCases with
    | left j =>
      rw [hl, Fin.append_left]
      exact h4 j t
    | right j =>
      rw [hr, Fin.append_right]
      exact h4' j t
  exact ⟨⟨_, isSurfaceTangle_append D.2 D'.2 hd⟩, points_append D.2 D'.2 hd, Γ, e1, e2, e3, e4⟩

end BareCurves
