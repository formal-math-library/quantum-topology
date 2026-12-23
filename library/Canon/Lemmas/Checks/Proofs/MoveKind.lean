/-
An elementary cobordism has one kind.
-/
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Knot.OrientedImage

/-!
# The kind of an elementary cobordism

Between two consecutive frames of a movie Bar-Natan sees at most one elementary string
interaction: a Reidemeister move, a cap, a cup or a saddle. The library counts the isotopies of the
plane, where there is none, as a fifth kind. The five kinds exclude one another: no cobordism
between two frames is an elementary cobordism of two kinds.

## Main results

* `Checks.MoveKind.exists_isProjectionOf_of_carrier_eq`: whether a link is in general position
  depends on its points alone.
* `Checks.MoveKind.kind_eq`: the kind of a step is determined by each of its cobordisms.
-/

open scoped Manifold ContDiff
open Diagram Knot

noncomputable section

namespace Checks.MoveKind

/-- The space of the links. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section GeneralPosition

variable {n : ℕ} {L L' : Link 𝓘(ℝ, E3) E3 n}

/-- Whether a link is in general position depends on its points alone. -/
theorem exists_isProjectionOf_of_carrier_eq (h : L.carrier = L'.carrier)
    (hL : ∃ D : PlaneDiagram n, D.IsProjectionOf L) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf L' := by
  obtain ⟨σ, hσ⟩ := L.exists_perm_range_subset_of_carrier_eq L' h
  obtain ⟨hd, ht, h3⟩ := (exists_isProjectionOf_iff L (fun i t => vertProj (L i t))
    fun _ _ => rfl).1 hL
  -- each point of the second link is a point of the first, with the same tangent
  have hpt : ∀ i s, ∃ t r : ℝ, L' i s = L (σ i) t ∧ r ≠ 0 ∧
      deriv (fun t => vertProj (L' i t)) s = r • deriv (fun t => vertProj (L (σ i) t)) t := by
    intro i s
    obtain ⟨t, r, hst, hr, hdr⟩ := Link.exists_ne_zero_smul_deriv_of_range_subset
      (L.contDiff (σ i)) (L.periodic (σ i)) (L.deriv_ne_zero (σ i))
      (fun _ _ h => (L.injective h).2) (L'.contDiff i) (hσ i) (L'.deriv_ne_zero i s)
    refine ⟨t, r, hst, hr, ?_⟩
    rw [deriv_vertProj_comp ((L'.contDiff i).differentiable (by simp) s),
      deriv_vertProj_comp ((L.contDiff (σ i)).differentiable (by simp) t), hdr]
    exact vertProjL.map_smul r _
  choose t r hst hr hdr using hpt
  have hsame : ∀ i j s s', SameParam (σ i) (σ j) (t i s) (t j s') → SameParam i j s s' := by
    rintro i j s s' ⟨hij, k, hk⟩
    refine L'.injective ?_
    rw [hst, hst, ← hij]
    rw [show t i s = t j s' + k * (2 * Real.pi) by linarith]
    exact (L.periodic (σ i)).int_mul k _
  refine (exists_isProjectionOf_iff L' (fun i t => vertProj (L' i t)) fun _ _ => rfl).2
    ⟨fun i s => ?_, fun i j s s' hss hne => ?_, fun i j k s s' s'' h1 h2 => ?_⟩
  · rw [hdr]
    exact smul_ne_zero (hr i s) (hd _ _)
  · rw [hdr, hdr]
    have := ht (σ i) (σ j) (t i s) (t j s') (by simpa only [hst] using hss)
      fun h => hne (hsame _ _ _ _ h)
    have h2 : ∀ (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
        planeDet (a • u) (b • v) = a * b * planeDet u v := fun a b u v => by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (hr _ _) (hr _ _)) this
  · exact (h3 (σ i) (σ j) (σ k) (t i s) (t j s') (t k s'') (by simpa only [hst] using h1)
      (by simpa only [hst] using h2)).imp (hsame _ _ _ _)
      (Or.imp (hsame _ _ _ _) (hsame _ _ _ _))

end GeneralPosition

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s s' : MovieStep X Y}

/-- A cobordism that is an isotopy of the plane is no Reidemeister move. -/
theorem not_isReidemeisterStep_of_isIsotopyStep (h : IsIsotopyStep F G E s) :
    ¬ IsReidemeisterStep F G E s' := by
  rintro ⟨Φ', e', D, c, r, t₀, hT', -, h0, h1, hreg, -⟩
  obtain ⟨Φ, e, hT, hgen, -⟩ := h
  have ht : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  refine (hreg t₀ ht).1 (exists_isProjectionOf_of_carrier_eq ?_ (hgen t₀ ht)) rfl
  ext x
  rw [← hT.2.2.2 t₀ ht, ← hT'.2.2.2 t₀ ht]

/-- A circle of a horizontal plane has a point. -/
theorem exists_norm_sq_eq (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ x : E3, x 2 = a ∧ ‖vertProj x - c‖ ^ 2 = ρ := by
  refine ⟨!₂[c 0 + Real.sqrt ρ, c 1, a], rfl, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp [vertProj, Fin.sum_univ_two, Real.sq_sqrt hρ]

/-- A cobordism that is a birth is no death. -/
theorem not_isDeathStep_of_isBirthStep (h : IsBirthStep F G E s) : ¬ IsDeathStep F G E s' := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c, r, a, τ, ρ, -, h0, h1, hout, hin, hρ, -⟩ := h
  rintro ⟨c', r', a', τ', ρ', hr', h0', h1', hout', hin', hρ', -⟩
  obtain ⟨ε, hε, hbot⟩ := E.bottom'
  obtain ⟨ε', hε', htop⟩ := E.top'
  have hF := (hbot 0 hε).1
  have hG := (htop 1 (sub_lt_self 1 hε')).1
  -- the first link has points only where the death sees the link stand still or its circle
  have hsub : ∀ x ∈ F.link.carrier, x ∈ G.link.carrier := by
    intro x hx
    have hx' : x ∉ vertCylinder (Metric.closedBall c r) := fun hx' => by
      have h2 := (((hin 0 h01 x hx').1 ((hF x).2 hx)).2).symm
      have h3 := (hρ 0 h01).1 h0
      rw [h2] at h3
      exact absurd h3 (not_lt.2 (sq_nonneg _))
    exact (hG x).1 ((hout 1 h11 x hx').2 hx)
  -- the circle that dies is a part of the first link and not of the last one
  obtain ⟨hρ0, hρr⟩ := (hρ' 0 h01).1 h0'
  obtain ⟨x, hxa, hxc⟩ := exists_norm_sq_eq c' a' hρ0.le
  have hxin : x ∈ vertCylinder (Metric.closedBall c' r') := by
    show vertProj x ∈ Metric.closedBall c' r'
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hr'.le).1 (hxc.trans_le hρr.le)
  have hxF : x ∈ F.link.carrier := (hF x).1 ((hin' 0 h01 x hxin).2 ⟨hxa, hxc⟩)
  have h2 := ((hin' 1 h11 x hxin).1 ((hG x).2 (hsub x hxF))).2
  have h3 := (hρ' 1 h11).2 h1'
  rw [← h2] at h3
  exact absurd h3 (not_lt.2 (sq_nonneg _))

/-- The kind of a step is determined by each of its elementary cobordisms. -/
theorem kind_eq (h : s.IsRealizedBy F G E) (h' : s'.IsRealizedBy F G E) : s.kind = s'.kind := by
  have hd := h.eulerCharacteristic_eq.symm.trans h'.eulerCharacteristic_eq
  unfold MovieStep.IsRealizedBy at h h'
  split at h <;> rename_i hk <;> split at h' <;> rename_i hk' <;> rw [hk, hk'] at hd ⊢ <;>
    first
    | rfl
    | exact absurd h' (not_isReidemeisterStep_of_isIsotopyStep h)
    | exact absurd h (not_isReidemeisterStep_of_isIsotopyStep h')
    | exact absurd h' (not_isDeathStep_of_isBirthStep h)
    | exact absurd h (not_isDeathStep_of_isBirthStep h')
    | exact absurd hd (by decide)

end Checks.MoveKind
