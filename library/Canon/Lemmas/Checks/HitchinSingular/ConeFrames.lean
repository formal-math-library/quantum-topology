/-
Flat bundles over the stable velocities and over the cone of a tuple.
-/
import Canon.Lemmas.Checks.HitchinSingular.Codimension
import Canon.Lemmas.Checks.HitchinSingular.StarFrames
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeConnected

/-!
# Flat bundles over the cone of a tuple

At a tuple in `SU(n)` with a central value at the relator, the positive velocities that are not
stable form a closed set of complex codimension at least two, unless the genus and `n` are two.  So
flat bundles over the stable ones are trivial.  The harmonic velocities with trivial infinitesimal
stabiliser and zero moment are a retract of the stable positive velocities.

## Main results

* `HitchinSingular.isClosed_not_isStable`: the velocities that are not stable form a closed set.
* `HitchinSingular.isFlatAcyclic_isStable`: flat bundles over the stable velocities are trivial.
* `HitchinSingular.isFlatAcyclic_cone`: flat bundles over the cone are trivial.
-/

open Filter Matrix Metric Module Set Topology FlatConnection FurtherTheory.Faithful LaszloCone
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace HitchinSingular

section Retract

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommGroup A] {S : Set X}
  {T : Set Y}

/-- Flat bundles over a retract are trivial when those over the larger space are. -/
theorem isFlatAcyclic_of_retract (hS : IsFlatAcyclic A S) {f : Y → X} {r : X → Y}
    (hf : ContinuousOn f T) (hfT : MapsTo f T S) (hr : ContinuousOn r S) (hrS : MapsTo r S T)
    (h : ∀ y ∈ T, r (f y) = y) : IsFlatAcyclic A T := fun c hc => by
  obtain ⟨b, hb⟩ := hS _ (hc.comp hr hrS)
  refine ⟨fun y => b (f y), fun y hy => ?_⟩
  obtain ⟨O, hO, hb⟩ := hb.comp hf hfT y hy
  refine ⟨O ∩ T, inter_mem hO self_mem_nhdsWithin, fun p hp q hq => ?_⟩
  have h1 : b (f p) * c (r (f p)) (r (f q)) = b (f q) := hb p hp.1 q hq.1
  rwa [h p hp.2, h q hq.2] at h1

end Retract

variable {n : ℕ} {κ : Type*} {𝕍 : Type*} [NormedAddCommGroup 𝕍] [InnerProductSpace ℂ 𝕍]
  {S : Set (Matrix (Fin n) (Fin n) ℂ)} {j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ}

variable (S) in
/-- The non-trivial projections that commute with `S` form a compact set. -/
theorem isCompact_projections : IsCompact (IsBimodel.projections S) := by
  have h1 : ∀ P : Matrix (Fin n) (Fin n) ℂ, P * P = P → (P ≠ 0 ↔ 1 ≤ ‖P‖) := fun P hP => by
    refine ⟨fun h0 => ?_, fun h h0 => ?_⟩
    · have h2 := norm_mul_le P P
      rw [hP] at h2
      exact (le_mul_iff_one_le_left (norm_pos_iff.2 h0)).1 h2
    · rw [h0, norm_zero] at h
      exact absurd h (not_le.2 one_pos)
  have h2 : IsBimodel.projections S = (Subalgebra.toSubmodule (Subalgebra.centralizer ℂ S) :
      Set (Matrix (Fin n) (Fin n) ℂ)) ∩
        {P | P * P = P ∧ star P = P ∧ 1 ≤ ‖P‖ ∧ 1 ≤ ‖1 - P‖} := by
    ext P
    constructor
    · rintro ⟨h2, h3, h4, h5⟩
      exact ⟨h2, h3.isIdempotentElem, h3.isSelfAdjoint.star_eq, (h1 P h3.isIdempotentElem).1 h4,
        (h1 _ h3.one_sub.isIdempotentElem).1 (sub_ne_zero.2 h5.symm)⟩
    · rintro ⟨h2, h3, h4, h5, h6⟩
      have h7 : IsStarProjection P := ⟨h3, h4⟩
      exact ⟨h2, h7, (h1 P h3).2 h5,
        (sub_ne_zero.1 ((h1 _ h7.one_sub.isIdempotentElem).2 h6)).symm⟩
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset fun P hP =>
    mem_closedBall_zero_iff.2 (IsStarProjection.norm_le P hP.2.1))
  rw [h2]
  refine (Submodule.closed_of_finiteDimensional _).inter ?_
  exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
    ((isClosed_eq continuous_star continuous_id).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)))

/-- A tuple that preserves the range of a non-trivial projection is not stable. -/
theorem not_isStable_of_mem_preserving {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P ∈ IsBimodel.projections S) {v : 𝕍} (hv : v ∈ preserving j P) : ¬IsStable S (j v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  intro h
  have hF : ∀ y, y ∈ LinearMap.ker (toLin' (1 - P)) ↔ P *ᵥ y = y := fun y => by
    rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  have h5 := h (LinearMap.ker (toLin' (1 - P))) (fun s hs y hy => by
    rw [hF] at hy ⊢
    rw [mulVec_mulVec, ← h1 s hs, ← mulVec_mulVec, hy]) fun i y hy => by
      have h6 : (1 - P) * j v i * P = 0 := congrFun (LinearMap.mem_ker.1 hv) i
      rw [hF] at hy
      rw [LinearMap.mem_ker, toLin'_apply, ← hy, mulVec_mulVec, mulVec_mulVec, h6, zero_mulVec]
  rcases h5 with h5 | h5
  · refine h3 (toLin'.injective (LinearMap.ext fun y => ?_))
    have h6 : P *ᵥ y ∈ LinearMap.ker (toLin' (1 - P)) := by
      rw [hF, mulVec_mulVec, h2.isIdempotentElem.eq]
    rw [h5] at h6
    simpa using h6
  · refine h4 (toLin'.injective (LinearMap.ext fun y => ?_))
    simpa using (hF y).1 (h5.ge (Submodule.mem_top (x := y)))

variable [FiniteDimensional ℂ 𝕍]

/-- **The vectors that are not stable form a closed set.** -/
theorem isClosed_not_isStable (hj : IsBimodel S j) : IsClosed {v | ¬IsStable S (j v)} := by
  have := isCompact_iff_compactSpace.1 (isCompact_projections S)
  have hj0 : Continuous j := j.continuous_of_finiteDimensional
  have h1 : IsClosed {p : IsBimodel.projections S × 𝕍 | p.2 ∈ preserving j p.1.1} := by
    have h2 : {p : IsBimodel.projections S × 𝕍 | p.2 ∈ preserving j p.1.1} =
        {p | (fun i => (1 - p.1.1) * j p.2 i * p.1.1) = 0} := rfl
    rw [h2]
    exact isClosed_eq (by fun_prop) continuous_const
  convert isClosedMap_snd_of_compactSpace _ h1 using 1
  ext v
  constructor
  · intro hv
    obtain ⟨P, h2, h3, h4, h5, h6⟩ := hj.exists_mem_preserving hv
    exact ⟨(⟨P, h2, h3, h4, h5⟩, v), h6, rfl⟩
  · rintro ⟨⟨P, v⟩, h2, rfl⟩
    exact not_isStable_of_mem_preserving P.2 h2

/-- **Flat bundles over the stable vectors are trivial** when the vectors that preserve the range of
a projection, together with the unipotent matrices that move this range, have complex codimension at
least two. -/
theorem isFlatAcyclic_isStable {A : Type*} [CommGroup A] (hj : IsBimodel S j)
    (hdim : ∀ P ∈ Subalgebra.centralizer ℂ S, IsStarProjection P → P ≠ 0 → P ≠ 1 →
      finrank ℂ (lowerPart S P) + finrank ℂ (preserving j P) + 2 ≤ finrank ℂ 𝕍) :
    IsFlatAcyclic A {v : 𝕍 | IsStable S (j v)} := by
  obtain ⟨D, hDc, hD, hU⟩ := hj.exists_countable_cover
  have := hDc.to_subtype
  have h := isFlatAcyclic_compl (A := A) (fun P : D => IsBimodel.contDiff_unipotentMap S j P.1)
    (fun P => ?_) hU (isClosed_not_isStable hj)
  · simpa only [compl_ofPred, not_not] using h
  · obtain ⟨h1, h2, h3, h4⟩ := hD P.2
    have := hdim P.1 h1 h2 h3 h4
    rw [finrank_prod, finrank_real_of_complex, finrank_real_of_complex, finrank_real_of_complex]
    omega

section Cone

variable {g : ℕ} {a : Tuple g n}

/-- **Flat bundles over the cone of a tuple are trivial**, unless the genus and `n` are two. -/
theorem isFlatAcyclic_cone {A : Type*} [CommGroup A] [NeZero n] (hg : 2 ≤ g) (hgn : g = 2 → 3 ≤ n)
    (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X) : IsFlatAcyclic A (cone a) := by
  have h := isFlatAcyclic_isStable (A := A) (isBimodel_incl (a := a)) fun P hPa hP h0 h1 =>
    finrank_preserving_add_two_le hg hgn hr hP hPa h0 h1
  obtain ⟨ρ, hcont, hρ, hρ'⟩ := (isBimodel_incl (a := a)).exists_retraction
  let R : Polarised a →ₗ[ℝ] Harmonic a := realPart a ∘ₗ (Polarised.val a).restrictScalars ℝ
  obtain ⟨f, hf⟩ := R.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => exists_realPart_eq hr w)
  have hfR : ∀ w, R (f w) = w := LinearMap.congr_fun hf
  have hfs : ∀ w ∈ cone a, _ := fun w hw =>
    isStable_of_realPart_mem_cone (v := f w) ((hfR w).symm ▸ hw)
  refine isFlatAcyclic_of_retract h (f := f) (r := fun v => R (ρ v))
    f.continuous_of_finiteDimensional.continuousOn (fun w hw => (hfs w hw).1)
      (R.continuous_of_finiteDimensional.comp_continuousOn hcont)
        (fun v hv => realPart_mem_cone (hρ v hv).1 (hρ v hv).2) fun w hw => ?_
  show R (ρ (f w)) = w
  rw [hρ' _ (hfs w hw).1 (hfs w hw).2, hfR]

end Cone

end HitchinSingular

end
