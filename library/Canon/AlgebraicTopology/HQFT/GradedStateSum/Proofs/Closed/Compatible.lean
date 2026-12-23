/-
Compatible triangulations of class `C¹` of a compact space, with displacements homotopic to the
identity.
-/
import Canon.Lemmas.Topology.SupportedHomotopicId
import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Step

/-!
# Compatibility by displacements homotopic to the identity

On a compact space two triangulations of class `C¹` become compatible everywhere by displacements
supported, one at a time, in small balls of charts, so by displacements homotopic to the identity.

* `Canon.IsC1Triangulation.exists_compatible_homotopic`.
-/

open Set Function Metric Geometry
open scoped Topology

namespace Canon.IsC1Triangulation

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {𝔄 : Set (OpenPartialHomeomorph M F)}
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M}

/-- Two triangulations of class `C¹` of a compact space become compatible everywhere after
homeomorphisms homotopic to the identity. -/
theorem exists_compatible_homotopic [T2Space M] [CompactSpace M] (hat : IsC1Atlas 𝔄)
    (h𝔄 : ∀ p, ∃ φ ∈ 𝔄, p ∈ φ.source) (hf : IsC1Triangulation 𝔄 K f)
    (hg : IsC1Triangulation 𝔄 L g) :
    ∃ Φ Γ : M ≃ₜ M, (Φ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (Γ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧
      IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) univ := by
  classical
  have : ProperSpace F := FiniteDimensional.proper_real F
  choose φ hφ hp using h𝔄
  choose r hr hrt using fun p => (nhds_basis_closedBall (x := φ p p)).mem_iff.1
    ((φ p).open_target.mem_nhds ((φ p).map_source (hp p)))
  let D : M → Set M := fun p => (φ p).symm '' closedBall (φ p p) (r p / 2)
  let O : M → Set M := fun p => (φ p).source ∩ φ p ⁻¹' ball (φ p p) (r p)
  have hBc : ∀ p, IsCompact ((φ p).symm '' closedBall (φ p p) (r p)) := fun p =>
    (isCompact_closedBall _ _).image_of_continuousOn ((φ p).continuousOn_symm.mono (hrt p))
  have hOB : ∀ p, O p ⊆ (φ p).symm '' closedBall (φ p p) (r p) := fun p x hx =>
    ⟨φ p x, ball_subset_closedBall hx.2, (φ p).left_inv hx.1⟩
  have hDc : ∀ p, IsCompact (D p) := fun p => (isCompact_closedBall _ _).image_of_continuousOn
    ((φ p).continuousOn_symm.mono
      ((closedBall_subset_closedBall (half_le_self (hr p).le)).trans (hrt p)))
  have hDO : ∀ p, D p ⊆ O p := fun p => by
    rintro _ ⟨y, hy, rfl⟩
    have hyt := hrt p (closedBall_subset_closedBall (half_le_self (hr p).le) hy)
    refine ⟨(φ p).map_target hyt, ?_⟩
    rw [mem_preimage, (φ p).right_inv hyt]
    exact closedBall_subset_ball (half_lt_self (hr p)) hy
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (φ p).source ∩ φ p ⁻¹' ball (φ p p) (r p / 2))
    (fun p => (φ p).isOpen_inter_preimage isOpen_ball)
    fun p _ => mem_iUnion.2 ⟨p, hp p, mem_ball_self (half_pos (hr p))⟩
  suffices key : ∀ S : Finset M, ∃ (Φ Γ : M ≃ₜ M) (U : Set M),
      (Φ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (Γ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧ IsOpen U ∧
      (⋃ p ∈ S, D p) ⊆ U ∧ IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) U by
    obtain ⟨Φ, Γ, U, hΦ, hΓ, hf', hg', -, hDU, hc⟩ := key t
    refine ⟨Φ, Γ, hΦ, hΓ, hf', hg', fun s hs => (hc s hs).mono fun z hz => ⟨hz.1, ?_⟩⟩
    obtain ⟨p, hpt, hx, hxb⟩ := mem_iUnion₂.1 (ht (mem_univ ((Φ ∘ f) z)))
    exact hDU (mem_iUnion₂.2 ⟨p, hpt, _, ball_subset_closedBall hxb, (φ p).left_inv hx⟩)
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨Homeomorph.refl M, Homeomorph.refl M, ∅, .refl _, .refl _, hf, hg, isOpen_empty,
      by simp, fun s _ => ⟨by simp [continuousOn_empty], fun x hx => by simp at hx⟩⟩
  | insert a S _ ih =>
    obtain ⟨Φ, Γ, U, hΦ, hΓ, hf', hg', hU, hDU, hc⟩ := ih
    obtain ⟨Φ', Γ', U', hΦ', hΓ', hf'', hg'', hU', hDU', hc'⟩ :=
      hf'.exists_compatible_chart hat hg' hU hc
        (S.finite_toSet.isClosed_biUnion fun p _ => (hDc p).isClosed) hDU (hφ a)
        ((φ a).isOpen_inter_preimage isOpen_ball) inter_subset_left
        ((hBc a).of_isClosed_subset isClosed_closure
          (closure_minimal (hOB a) (hBc a).isClosed))
        (hDc a) (hDO a)
    have hhom : ∀ {H H' : M ≃ₜ M}, (∀ x ∉ O a, H' x = x) →
        (H : C(M, M)).Homotopic (ContinuousMap.id M) →
        ((H.trans H' : M ≃ₜ M) : C(M, M)).Homotopic (ContinuousMap.id M) := fun {H H'} h hH =>
      ((φ a).homotopic_id_of_supported (isCompact_closedBall _ _) (convex_closedBall _ _) (hrt a)
        H' fun x hx => h x fun hxO => hx (hOB a hxO)).comp hH
    refine ⟨Φ.trans Φ', Γ.trans Γ', U', hhom hΦ' hΦ, hhom hΓ' hΓ, hf'', hg'', hU', ?_, hc'⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hDU'

end Canon.IsC1Triangulation
