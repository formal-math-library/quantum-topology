/-
The lift of an isomorphism of world sheets to the doubles.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Lifts to the doubles

An isomorphism `f` of world sheets has exactly one lift to the doubles: it comes from the
diffeomorphism `(x, t) ↦ (f x, r x * t)` of the products with the line, which also carries one
connecting region onto the other.  So the lift carries the Lagrangian subspace to the Lagrangian
subspace.

## Main results

* `DefectTQFT.FRS.Double.exists_ambient`: the diffeomorphism of the products with the line.
* `DefectTQFT.FRS.Double.existsUnique_isLift`: the lift and its uniqueness.
* `DefectTQFT.FRS.Double.map_lagrangian`: the lift keeps the Lagrangian subspaces.
-/

open CategoryTheory MonoidalCategory MonObj Set AlgebraicTopology
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A} (D : Double X) (D' : Double Y) (f : WorldSheet.Iso X Y)

/-- The double lies on the level set. -/
theorem incl_level (s : D.surface.surface.carrier) : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
  (D.range_incl ▸ mem_range_self s : D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1})

/-- The points of the double off the middle are dense. -/
theorem dense_snd_ne_zero : Dense {s | (D.incl s).2 ≠ 0} :=
  Manifold.HalfSpace.dense_setOf_snd_ne_zero D.isBoundaryDefining.contMDiff
    (fun y hy => (D.isBoundaryDefining.eq_zero_iff y).1 hy) D.isBoundaryDefining.mfderiv_ne_zero
    D.contMDiff_incl D.injective_mfderiv_incl D.incl_level

/-- **The diffeomorphism over an isomorphism**: for a positive smooth `r` the map
`(x, t) ↦ (f x, r x * t)` carries the double onto the double and the connecting region onto the
connecting region, preserving orientation. -/
theorem exists_ambient : ∃ (r : X.carrier → ℝ)
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (Y.carrier × ℝ)),
    (∀ x, 0 < r x) ∧ (∀ p, Φ p = (f.toDiffeomorph p.1, r p.1 * p.2)) ∧
    (∀ x, D'.height (f.toDiffeomorph x) = r x ^ 2 * D.height x) ∧
    (X.orientation.prod realLine).Preserves (Y.orientation.prod realLine) Φ := by
  obtain ⟨r, Φ, -, hr, hΦ, hh, hp⟩ := Manifold.HalfSpace.exists_regionDiffeomorph X.orientation
    Y.orientation realLine f.toDiffeomorph f.preserves D.isBoundaryDefining.contMDiff
    D.isBoundaryDefining.nonneg D.isBoundaryDefining.eq_zero_iff
    D.isBoundaryDefining.mfderiv_ne_zero D'.isBoundaryDefining.contMDiff
    D'.isBoundaryDefining.nonneg D'.isBoundaryDefining.eq_zero_iff
    D'.isBoundaryDefining.mfderiv_ne_zero
  exact ⟨r, Φ, hr, hΦ, hh, hp⟩

variable {D D' f} {r : X.carrier → ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (Y.carrier × ℝ)}
  (hr : ∀ x, 0 < r x) (hΦ : ∀ p, Φ p = (f.toDiffeomorph p.1, r p.1 * p.2))
  (hh : ∀ x, D'.height (f.toDiffeomorph x) = r x ^ 2 * D.height x)

include hr hΦ hh

/-- The diffeomorphism keeps the regions. -/
theorem ambient_mem_region_iff (p : X.carrier × ℝ) :
    (Φ p).2 ^ 2 ≤ D'.height (Φ p).1 ↔ p.2 ^ 2 ≤ D.height p.1 := by
  rw [hΦ, hh, mul_pow]
  exact mul_le_mul_iff_right₀ (pow_pos (hr _) 2)

/-- The diffeomorphism keeps the level sets. -/
theorem ambient_mem_level_iff (p : X.carrier × ℝ) :
    (Φ p).2 ^ 2 = D'.height (Φ p).1 ↔ p.2 ^ 2 = D.height p.1 := by
  rw [hΦ, hh, mul_pow]
  exact mul_right_inj' (pow_pos (hr _) 2).ne'

/-- The diffeomorphism carries the double onto the double. -/
theorem image_range_incl : Φ '' range D.incl = range D'.incl := by
  rw [D.range_incl, D'.range_incl]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (ambient_mem_level_iff hr hΦ hh p).2 hp
  · intro hq
    refine ⟨Φ.symm q, (ambient_mem_level_iff hr hΦ hh _).1 ?_, Φ.apply_symm_apply q⟩
    rwa [Φ.apply_symm_apply]

/-- Every lift is the restriction of the diffeomorphism. -/
theorem IsLift.incl_apply {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g) (s : D.surface.surface.carrier) : D'.incl (g s) = Φ (D.incl s) := by
  obtain ⟨hgp, hgx⟩ := hg
  rw [hΦ]
  refine Prod.ext (hgx s) ?_
  have hsq : (D'.incl (g s)).2 ^ 2 = (r (D.incl s).1 * (D.incl s).2) ^ 2 := by
    rw [D'.incl_level, hgx, hh, mul_pow, D.incl_level]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  rcases eq_or_ne (D.incl s).2 0 with h0 | h0
  · rw [h, h0, mul_zero, neg_zero]
  exfalso
  have hfd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl s).1 :=
    f.toDiffeomorph.mdifferentiable (by simp) _
  have hpd : ∀ (t : D.surface.surface.carrier),
      MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) t := fun t =>
    (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
  have hpd' : ∀ (t : D'.surface.surface.carrier),
      MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) t := fun t =>
    (contMDiff_fst.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
  have heq : (fun y => (D'.incl y).1) ∘ g = f.toDiffeomorph ∘ fun y => (D.incl y).1 := funext hgx
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hpos' : 0 < (D'.incl (g s)).2 := by
      rw [h]
      exact neg_pos.2 (mul_neg_of_pos_of_neg (hr _) hneg)
    have h1 : D.surface.surface.orientation.PreservesAt Y.orientation
        ((fun y => (D'.incl y).1) ∘ g) s :=
      (D'.upper_orientation _ hpos').comp (hgp s) (hpd' _) (g.mdifferentiable (by simp) s)
    have h2 : D.surface.surface.orientation.PreservesAt (-Y.orientation)
        (f.toDiffeomorph ∘ fun y => (D.incl y).1) s :=
      ((f.preserves _).neg).comp (D.lower_orientation s hneg) hfd (hpd s)
    rw [heq] at h1
    exact h1.not_neg h2
  · have hneg' : (D'.incl (g s)).2 < 0 := by
      rw [h]
      exact neg_neg_of_pos (mul_pos (hr _) hpos)
    have h1 : D.surface.surface.orientation.PreservesAt (-Y.orientation)
        ((fun y => (D'.incl y).1) ∘ g) s :=
      (D'.lower_orientation _ hneg').comp (hgp s) (hpd' _) (g.mdifferentiable (by simp) s)
    have h2 : D.surface.surface.orientation.PreservesAt Y.orientation
        (f.toDiffeomorph ∘ fun y => (D.incl y).1) s :=
      (f.preserves _).comp (D.upper_orientation s hpos) hfd (hpd s)
    rw [heq] at h1
    exact h2.not_neg h1

/-- The restriction of the diffeomorphism is a lift. -/
theorem exists_isLift : ∃ g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier,
    D.IsLift D' f g ∧ ∀ s, D'.incl (g s) = Φ (D.incl s) := by
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_comp_eq D.contMDiff_incl D.injective_incl
    D.injective_mfderiv_incl D'.contMDiff_incl D'.injective_incl D'.injective_mfderiv_incl Φ
    (image_range_incl hr hΦ hh)
  have hgx : ∀ s, (D'.incl (g s)).1 = f.toDiffeomorph (D.incl s).1 := fun s => by
    rw [hg, hΦ]
  refine ⟨g, ⟨fun s => ?_, hgx⟩, hg⟩
  refine Manifold.Orientation.preservesAt_of_mem_closure (g.contMDiff.contMDiffAt.of_le (by simp))
    (g.mfderivToContinuousLinearEquiv (by simp) s).bijective
    (closure_mono (fun y hy => ?_) (D.dense_snd_ne_zero s))
  have hfd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl y).1 :=
    f.toDiffeomorph.mdifferentiable (by simp) _
  have hpd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) y :=
    (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
  have hpd' : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g y) :=
    (contMDiff_fst.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
  have heq : (fun y => (D'.incl y).1) ∘ g = f.toDiffeomorph ∘ fun y => (D.incl y).1 := funext hgx
  have h2 : (D'.incl (g y)).2 = r (D.incl y).1 * (D.incl y).2 := by rw [hg, hΦ]
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · refine Manifold.Orientation.PreservesAt.of_comp_left
      (D'.lower_orientation (g y) (h2 ▸ mul_neg_of_pos_of_neg (hr _) hneg)) ?_ hpd'
      (g.mdifferentiable (by simp) y)
    rw [heq]
    exact ((f.preserves _).neg).comp (D.lower_orientation y hneg) hfd hpd
  · refine Manifold.Orientation.PreservesAt.of_comp_left
      (D'.upper_orientation (g y) (h2 ▸ mul_pos (hr _) hpos)) ?_ hpd'
      (g.mdifferentiable (by simp) y)
    rw [heq]
    exact (f.preserves _).comp (D.upper_orientation y hpos) hfd hpd

omit hr hΦ hh

variable (D D' f)

/-- **The lift of an isomorphism of world sheets to the doubles exists and is unique.** -/
theorem existsUnique_isLift :
    ∃! g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier,
      D.IsLift D' f g := by
  obtain ⟨r, Φ, hr, hΦ, hh, -⟩ := exists_ambient D D' f
  obtain ⟨g, hg, hgi⟩ := exists_isLift hr hΦ hh
  refine ⟨g, hg, fun g' hg' => Diffeomorph.ext fun s => D'.injective_incl ?_⟩
  rw [IsLift.incl_apply hr hΦ hh hg' s, hgi]

variable {D D' f}

/-- **The lift carries the Lagrangian subspace to the Lagrangian subspace.** -/
theorem map_lagrangian {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g) :
    D'.surface.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      D.surface.lagrangian := by
  obtain ⟨r, Φ, hr, hΦ, hh, -⟩ := exists_ambient D D' f
  rw [D.lagrangian_eq, D'.lagrangian_eq]
  refine singularCohomologyB.map_range_eq_of_homeomorph _ _ _
    (Φ.toHomeomorph.subtype fun p => (ambient_mem_region_iff hr hΦ hh p).symm) ?_ ℝ 1
  ext s : 1
  exact Subtype.ext (IsLift.incl_apply hr hΦ hh hg s)

/-- Pulled the other way, the lift keeps the Lagrangian subspaces too. -/
theorem comap_lagrangian {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g) :
    D.surface.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      D'.surface.lagrangian := by
  rw [← map_lagrangian hg, Submodule.comap_map_eq_of_injective]
  refine Function.LeftInverse.injective
    (g := singularCohomologyB.map ℝ ℝ 1 ⟨g.symm, g.symm.continuous⟩) fun x => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  have hid : (⟨g, g.continuous⟩ : C(_, _)).comp ⟨g.symm, g.symm.continuous⟩ =
      ContinuousMap.id D'.surface.surface.carrier := by
    ext y
    exact g.apply_symm_apply y
  rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]

end DefectTQFT.FRS.Double
