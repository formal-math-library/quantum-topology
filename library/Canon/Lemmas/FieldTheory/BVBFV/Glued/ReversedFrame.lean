/-
The reversed Lagrangian of the fibre of a gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FixedFrame
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Kinds

/-!
# The reversed frame

The sign change of the classes in `H(M, ∂₂M)` carries a Lagrangian of the fibre on which the form
of the seam is nondegenerate to one like it, with the frame `J e, -J f` and the opposite matrix.

## Main results

* `BVBFV.BoundaryGluing.isLagrangianIn_map_pairReversal`
* `BVBFV.BoundaryGluing.exists_isAdapted_pairReversal`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}

/-- **The reversed subspace is Lagrangian** in the orthogonal of the image. -/
theorem isLagrangianIn_map_pairReversal (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g))) :
    IsLagrangianIn (pairForm b₁ b₂) (fun g => (L g).map (pairReversal P₁ P₂ g))
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)) := by
  intro g
  have hsub : (L g).map (pairReversal P₁ P₂ g) ≤
      orthogonal (pairForm b₁ b₂) (fun g => LinearMap.range (Φ g)) g := by
    rintro _ ⟨x, hx, rfl⟩
    exact G.classReversal_mem_orthogonal hb₁ hb₂ hΦ ((hL g).1 hx)
  refine ⟨hsub, le_antisymm ?_ fun x hx => Submodule.mem_inf.2 ⟨?_, hsub hx⟩⟩
  · rintro x ⟨hx, hxW⟩
    refine ⟨pairReversal P₁ P₂ g x, ?_, pairReversal_pairReversal x⟩
    rw [← (hL g).2]
    refine ⟨mem_orthogonal_iff.2 fun k w hw => ?_, G.classReversal_mem_orthogonal hb₁ hb₂ hΦ hxW⟩
    have h0 := mem_orthogonal_iff.1 hx k _ ⟨w, hw, rfl⟩
    rw [← pairReversal_pairReversal w, pairForm_classReversal hb₁ hb₂, h0, neg_zero]
  · obtain ⟨y, hy, rfl⟩ := hx
    refine mem_orthogonal_iff.2 ?_
    rintro k _ ⟨z, hz, rfl⟩
    have hy' := Submodule.mem_inf.1 ((hL g).2.symm.le hy)
    rw [pairForm_classReversal hb₁ hb₂, mem_orthogonal_iff.1 hy'.1 k z hz, neg_zero]

/-- The form of the seam is nondegenerate on the reversed subspace. -/
theorem seamBilin_nondegenerate_map_pairReversal
    (hnd : ∀ g, ∀ x ∈ L g, (∀ k, ∀ w ∈ L k, G.seamBilin g k x w = 0) → x = 0) (g : ℤ) :
    ∀ x ∈ (L g).map (pairReversal P₁ P₂ g),
      (∀ k, ∀ w ∈ (L k).map (pairReversal P₁ P₂ k), G.seamBilin g k x w = 0) → x = 0 := by
  rintro _ ⟨x, hx, rfl⟩ h0
  rw [hnd g x hx fun k w hw => by
    simpa [seamBilin_classReversal] using h0 k _ ⟨w, hw, rfl⟩, map_zero]

/-- **The reversed frame is adapted to the reversed subspace.** -/
theorem exists_isAdapted_pairReversal (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    {m : ℕ} {u : GradedBasis (ResidualFields P)} {e f : Fin m → Σ g, PairResidual P₁ P₂ g}
    {v : GradedBasis (PairResidual P₁ P₂)} (h : IsAdapted (pairForm b₁ b₂) Φ L u e f v) :
    ∃ v', IsAdapted (pairForm b₁ b₂) Φ (fun g => (L g).map (pairReversal P₁ P₂ g)) u
      (fun r => ⟨(e r).1, pairReversal P₁ P₂ _ (e r).2⟩)
      (fun r => ⟨(f r).1, -pairReversal P₁ P₂ _ (f r).2⟩) v' := by
  classical
  let J₀ : ∀ g, ResidualFields P g ≃ₗ[ℝ] ResidualFields P g := fun g =>
    LinearEquiv.ofInvolutive (classReversal P g) classReversal_classReversal
  let J : ∀ g, PairResidual P₁ P₂ g ≃ₗ[ℝ] PairResidual P₁ P₂ g := fun g =>
    LinearEquiv.ofInvolutive (pairReversal P₁ P₂ g) pairReversal_pairReversal
  have hL' := G.isLagrangianIn_map_pairReversal hb₁ hb₂ hΦ hL
  have hmem : ∀ g, ∀ x ∈ L g, pairReversal P₁ P₂ g x ∈
      (L g).map (pairReversal P₁ P₂ g) := fun g x hx => ⟨x, hx, rfl⟩
  let sgn : GradedBasis (PairResidual P₁ P₂) := fun k => ((v k).map (J k)).unitsSMul fun i =>
    if ∃ r, f r = ⟨k, v k i⟩ then -1 else 1
  have hfe : ∀ k x, (∃ r, f r = ⟨k, x⟩) →
      ¬ ((∃ i, x = Φ k (u k i)) ∨ ∃ r, e r = ⟨k, x⟩) := by
    rintro k x ⟨r, hr⟩ hor
    have hd := h.dual r r
    rw [if_pos rfl, hr] at hd
    rcases hor with ⟨i, rfl⟩ | ⟨r', hr'⟩
    · rw [mem_orthogonal_iff.1 ((hL _).1 (h.mem r)) _ _ ⟨_, rfl⟩] at hd
      exact zero_ne_one hd
    · have hxL : x ∈ L k := by
        have := h.mem r'
        rw [hr'] at this
        exact this
      rw [mem_orthogonal_iff.1 (Submodule.mem_inf.1 ((hL _).2.symm.le (h.mem r))).1 _ _ hxL] at hd
      exact zero_ne_one hd
  have hadap : IsAdapted (pairForm b₁ b₂) Φ (fun g => (L g).map (pairReversal P₁ P₂ g))
      (fun g => (u g).map (J₀ g))
      (fun r => ⟨(e r).1, pairReversal P₁ P₂ _ (e r).2⟩)
      (fun r => ⟨(f r).1, -pairReversal P₁ P₂ _ (f r).2⟩) sgn := by
    refine ⟨fun r => hmem _ _ (h.mem r), fun k => ?_,
      fun r => Submodule.neg_mem _ (G.classReversal_mem_orthogonal hb₁ hb₂ hΦ (h.orth r)),
      fun r s => ?_, fun k x => ?_⟩
    · rw [← h.span_eq k, Submodule.map_span]
      refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro ⟨r, hr⟩
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj hr
        exact ⟨_, ⟨r, rfl⟩, eq_of_heq hx⟩
      · rintro ⟨y, ⟨r, hr⟩, rfl⟩
        exact ⟨r, by rw [hr]⟩
    · rw [map_neg, pairForm_classReversal hb₁ hb₂, neg_neg]
      exact h.dual r s
    · have hv : ∀ i, sgn k i = if ∃ r, f r = ⟨k, v k i⟩ then -pairReversal P₁ P₂ k (v k i)
          else pairReversal P₁ P₂ k (v k i) := fun i => by
        simp only [sgn, Basis.unitsSMul_apply, Basis.map_apply]
        split_ifs
        · simp [J]; rfl
        · simp [J]; rfl
      constructor
      · rintro ⟨i, rfl⟩
        rw [hv]
        rcases (h.range_iff k (v k i)).1 ⟨i, rfl⟩ with ⟨j, hj⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [if_neg fun hf => hfe k _ hf (Or.inl ⟨j, hj⟩), hj, G.pairReversal_identification hΦ]
          exact Or.inl ⟨j, rfl⟩
        · rw [if_neg fun hf => hfe k _ hf (Or.inr ⟨r, hr⟩)]
          exact Or.inr (Or.inl ⟨r, by rw [hr]⟩)
        · rw [if_pos ⟨r, hr⟩]
          exact Or.inr (Or.inr ⟨r, by rw [hr]⟩)
      · rintro (⟨j, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
        · obtain ⟨i, hi⟩ := (h.range_iff k _).2 (Or.inl ⟨j, rfl⟩)
          refine ⟨i, ?_⟩
          rw [hv, if_neg fun hf => hfe k _ hf (Or.inl ⟨j, hi⟩), hi,
            G.pairReversal_identification hΦ]
          rfl
        · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hr
          obtain ⟨i, hi⟩ := (h.range_iff _ _).2 (Or.inr (Or.inl ⟨r, rfl⟩))
          refine ⟨i, ?_⟩
          have he : e r = ⟨_, v _ i⟩ := by rw [hi]
          rw [hv, if_neg fun hf => hfe _ _ hf (Or.inr ⟨r, he⟩), hi]
          exact eq_of_heq hx
        · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hr
          obtain ⟨i, hi⟩ := (h.range_iff _ _).2 (Or.inr (Or.inr ⟨r, rfl⟩))
          refine ⟨i, ?_⟩
          have he : f r = ⟨_, v _ i⟩ := by rw [hi]
          rw [hv, if_pos ⟨r, he⟩, hi]
          exact eq_of_heq hx
  have hmem' : ∀ g, ∀ x ∈ (L g).map (pairReversal P₁ P₂ g),
      x ∈ orthogonal (pairForm b₁ b₂) (fun g => (L g).map (pairReversal P₁ P₂ g)) g ∧
      x ∈ orthogonal (pairForm b₁ b₂) (fun g => LinearMap.range (Φ g)) g := fun g x hx => by
    exact Submodule.mem_inf.1 ((hL' g).2.symm.le hx)
  exact hadap.exists_change_source
    (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic).2.2.2.1
    (fun g k x hx y hy => mem_orthogonal_iff.1 (hmem' g x hx).1 k y hy)
    (fun g x hx k z => mem_orthogonal_iff.1 (hmem' g x hx).2 k _ ⟨z, rfl⟩)
    (IsOddSymplectic.injective_of_preserves hb.isOddSymplectic hΦ.1) u

end BVBFV.BoundaryGluing
