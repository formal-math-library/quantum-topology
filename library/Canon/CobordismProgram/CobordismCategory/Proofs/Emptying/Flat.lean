import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Transfer
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Members confined along a subspace and their regular fibres

A family is sliced along a subspace `Y` when bounds on the projection to `Y` bound the members
locally uniformly in the parameter.  A point `z` of `Y` is regular for a member when at its points
over `z` the tangent space maps onto `Y`; this is an open condition on the point and the
parameter.  The member made of the translates in `Y` of the fibre over a regular point, with the
transferred values, depends continuously on both.

## Main definitions

* `CobordismProgram.Emptying.IsSliced`: families confined along a subspace.
* `CobordismProgram.Emptying.IsInvariant`: members invariant under translations in a subspace.
* `CobordismProgram.Emptying.IsRegular`, `CobordismProgram.Emptying.flatten`.

## Main results

* `CobordismProgram.Emptying.IsSliced.eventually_isRegular`, `IsSliced.flatten`.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y Z : Submodule ℝ E} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] {v : P → Member D}

/-- A family of closed submanifolds in which bounded projection to `Y` bounds the members,
locally uniformly in the parameter. -/
structure IsSliced (D : FieldKind E) (d : ℕ) (Y : Submodule ℝ E) (v : P → Member D) : Prop where
  isFamily : IsFamily D d univ v
  bounded : ∀ s₀ R, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s), ‖Y.starProjection e‖ ≤ R → ‖e‖ ≤ C

/-- The member is unchanged by translations in `Z`. -/
def IsInvariant (Z : Submodule ℝ E) (μ : Member D) : Prop := ∀ y ∈ Z, ∀ e, μ (e + y) = μ e

/-- At every point of the member over `z` the tangent space projects onto `Y`. -/
def IsRegular (Y : Submodule ℝ E) (z : E) (μ : Member D) : Prop :=
  ∀ e ∈ carrier μ, Y.starProjection e = z →
    Y ≤ (tangentSpan (carrier μ) e).map Y.starProjection.toLinearMap

/-- The invariant member with the fibre of `μ` over `z`. -/
def flatten (Y : Submodule ℝ E) (z : E) (μ : Member D) : Member D :=
  transfer ((fun e ↦ e - Y.starProjection e + z) ⁻¹' carrier μ)
    (fun e ↦ e - Y.starProjection e + z) (fun _ ↦ ContinuousLinearMap.id ℝ E) fun _ ↦ μ

omit [FiniteDimensional ℝ E] in
/-- Invariant members keep their points under the directions of invariance. -/
theorem IsInvariant.mem_carrier_add {μ : Member D} (h : IsInvariant Z μ) {y e : E} (hy : y ∈ Z) :
    e + y ∈ carrier μ ↔ e ∈ carrier μ := by
  simp only [carrier, mem_ofPred_eq, h y hy e]

omit [FiniteDimensional ℝ E] in
/-- An invariant member is tangent to the translations. -/
theorem IsInvariant.le_tangentSpan {μ : Member D} (h : IsInvariant Z μ) {e : E}
    (he : e ∈ carrier μ) : Z ≤ tangentSpan (carrier μ) e := by
  intro y hy
  have hseg : segment ℝ e (e + y) ⊆ carrier μ := by
    rw [segment_eq_image']
    rintro _ ⟨t, -, rfl⟩
    exact (h.mem_carrier_add (by simpa using Z.smul_mem t hy)).2 he
  have := Submodule.subset_span (R := ℝ) (mem_tangentConeAt_of_segment_subset hseg)
  rwa [add_sub_cancel_left] at this

omit [FiniteDimensional ℝ E] in
/-- Translating a set translates its tangent spans. -/
theorem tangentSpan_add {S : Set E} {y e : E} (h : ∀ x, x + y ∈ S ↔ x ∈ S) :
    tangentSpan S (e + y) = tangentSpan S e := by
  have key : ∀ a b : E, (∀ x ∈ S, x + b ∈ S) → tangentSpan S a ≤ tangentSpan S (a + b) :=
    fun a b hb ↦ Submodule.span_le.2 fun v hv ↦ by
      have hd : HasFDerivWithinAt (fun x ↦ x + b) (ContinuousLinearMap.id ℝ E) S a :=
        ((hasFDerivAt_id a).add_const b).hasFDerivWithinAt
      refine Submodule.subset_span (tangentConeAt_mono ?_ (hd.mapsTo_tangent_cone hv))
      rintro _ ⟨x, hx, rfl⟩
      exact hb x hx
  refine le_antisymm ?_ (key e y fun x hx ↦ (h x).2 hx)
  simpa using key (e + y) (-y) fun x hx ↦ by
    have := (h (x + -y)).1
    simpa using this (by simpa using hx)

/-- A vector of `Y` orthogonal to a subspace which projects onto `Y` vanishes. -/
theorem eq_zero_of_le_map {T : Submodule ℝ E} (hY : Y ≤ T.map Y.starProjection.toLinearMap)
    {y : E} (hy : y ∈ Y) (hyT : y ∈ Tᗮ) : y = 0 := by
  obtain ⟨u, hu, huy⟩ := hY hy
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  suffices h : inner ℝ (Y.starProjection u) y = (0 : ℝ) by
    rwa [show Y.starProjection u = y from huy] at h
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hy]
  exact Submodule.inner_right_of_mem_orthogonal hu hyT

/-- A subspace projects onto `Y` exactly when its projection is invertible on `Y`. -/
theorem le_map_iff_isUnit_gram {T : Submodule ℝ E} :
    Y ≤ T.map Y.starProjection.toLinearMap ↔
      IsUnit (gram Y.starProjection T.starProjection) := by
  refine ⟨fun h ↦ isUnit_gram fun a ha b hb hab ↦ sub_eq_zero.1 ?_, fun h ↦ ?_⟩
  · exact eq_zero_of_le_map h (Y.sub_mem ha hb) ((Submodule.starProjection_apply_eq_zero_iff _).1
      (by rw [map_sub, hab, sub_self]))
  · let ψ : Y →ₗ[ℝ] E :=
      (Y.starProjection.toLinearMap ∘ₗ T.starProjection.toLinearMap) ∘ₗ Y.subtype
    have hψ : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun y hy ↦ by
      change Y.starProjection (T.starProjection y) = 0 at hy
      have hT : T.starProjection (y : E) = 0 := by
        have h₁ : inner ℝ (T.starProjection (y : E)) (y : E) = (0 : ℝ) :=
          Submodule.inner_left_of_mem_orthogonal y.2
            ((Submodule.starProjection_apply_eq_zero_iff _).1 hy)
        refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
        rwa [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 (T.starProjection_apply_mem _),
          real_inner_comm]
      refine Subtype.ext ((ContinuousLinearMap.isUnit_iff_bijective.1 h).1 ?_)
      simp [gram, hT, Submodule.starProjection_eq_self_iff.2 y.2]
    have hle : LinearMap.range ψ ≤ Y := by
      rintro _ ⟨y, rfl⟩
      exact Y.starProjection_apply_mem _
    intro x hx
    rw [← Submodule.eq_of_le_of_finrank_le hle (LinearMap.finrank_range_of_inj hψ).ge] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, T.starProjection_apply_mem (y : E), rfl⟩

namespace IsSliced

/-- Sliced families pull back. -/
theorem comp (hv : IsSliced D d Y v) (φ : C(P', P)) : IsSliced D d Y (v ∘ φ) :=
  ⟨hv.isFamily.comp φ, fun s₀ R ↦ by
    obtain ⟨C, hC⟩ := hv.bounded (φ s₀) R
    exact ⟨C, φ.continuous.continuousAt.eventually hC⟩⟩

/-- The graph of a sliced family is closed. -/
theorem isClosed_familyGraph (hv : IsSliced D d Y v) : IsClosed (familyGraph v) :=
  isClosed_of_closure_subset fun p hp ↦ hv.isFamily.isClosed p hp trivial

/-- Near a parameter the part of the members over a bounded part of `Y` is bounded. -/
theorem exists_nhds_isCompact (hv : IsSliced D d Y v) (s₀ : P) (R : ℝ) :
    ∃ (K : Set E), IsCompact K ∧
      ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s), ‖Y.starProjection e‖ ≤ R → e ∈ K := by
  obtain ⟨C, hC⟩ := hv.bounded s₀ R
  exact ⟨Metric.closedBall 0 C, isCompact_closedBall _ _,
    hC.mono fun s hs e he hR ↦ mem_closedBall_zero_iff.2 (hs e he hR)⟩

/-- Regular points stay regular. -/
theorem eventually_isRegular (hv : IsSliced D d Y v) {s₀ : P} {z₀ : E}
    (h : IsRegular Y z₀ (v s₀)) : ∀ᶠ q in 𝓝 (z₀, s₀), IsRegular Y q.1 (v q.2) := by
  obtain ⟨K, hK, hKv⟩ := hv.exists_nhds_isCompact s₀ (‖z₀‖ + 1)
  let Q : familyGraph v → E →L[ℝ] E := fun p ↦
    gram Y.starProjection (tangentSpan (carrier (v p.1.2)) p.1.1).starProjection
  have hQ : Continuous Q := by
    have h₁ : Continuous fun p : familyGraph v ↦
        (tangentSpan (carrier (v p.1.2)) p.1.1).starProjection :=
      continuous_tangentProjection hv.isFamily.isSubmanifold
    have h₂ : Continuous fun p : familyGraph v ↦
        (tangentSpan (carrier (v p.1.2)) p.1.1).starProjection ∘L Y.starProjection :=
      h₁.clm_comp continuous_const
    exact ((ContinuousLinearMap.adjoint.continuous.comp h₂).clm_comp h₂).add
      (continuous_const.sub continuous_const)
  obtain ⟨O, hO, hOQ⟩ := isOpen_induced_iff.1 (Units.isOpen.preimage hQ)
  have hgood : ∀ e ∈ K, ∀ᶠ x in 𝓝 (e, (z₀, s₀)),
      (x.1, x.2.2) ∈ familyGraph v → Y.starProjection x.1 = x.2.1 → (x.1, x.2.2) ∈ O := by
    intro e _
    have hc : Continuous fun x : E × (E × P) ↦ (x.1, x.2.2) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    by_cases he : (e, s₀) ∈ familyGraph v
    · by_cases hz : Y.starProjection e = z₀
      · have hu := le_map_iff_isUnit_gram.1 (h e he hz)
        have : (e, s₀) ∈ O := (show (⟨(e, s₀), he⟩ : familyGraph v) ∈ Subtype.val ⁻¹' O by
          rw [hOQ]; exact hu)
        filter_upwards [(hO.preimage hc).mem_nhds this] with x hx _ _ using hx
      · have hcl : IsClosed {x : E × (E × P) | Y.starProjection x.1 = x.2.1} :=
          isClosed_eq (Y.starProjection.continuous.comp continuous_fst)
            (continuous_fst.comp continuous_snd)
        filter_upwards [hcl.isOpen_compl.mem_nhds hz] with x hx _ hx' using absurd hx' hx
    · filter_upwards [(hv.isClosed_familyGraph.preimage hc).isOpen_compl.mem_nhds he] with x hx hx'
      exact absurd hx' hx
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := (z₀, s₀))
    (P := fun q e ↦ (e, q.2) ∈ familyGraph v → Y.starProjection e = q.1 → (e, q.2) ∈ O)
    fun e he ↦ by
      have := (hgood e he)
      rw [nhds_swap] at this
      exact Filter.eventually_map.1 this
  have hz : ∀ᶠ q : E × P in 𝓝 (z₀, s₀), ‖q.1‖ ≤ ‖z₀‖ + 1 :=
    ((continuous_fst.norm).tendsto (z₀, s₀)).eventually
      (eventually_le_nhds (lt_add_one ‖z₀‖))
  filter_upwards [hev, hz, continuous_snd.continuousAt.eventually hKv] with q hq hqz hqK e he hez
  refine le_map_iff_isUnit_gram.2 ?_
  have hmem : (⟨(e, q.2), he⟩ : familyGraph v) ∈ Subtype.val ⁻¹' O :=
    hq e (hqK e he (by rwa [hez])) he hez
  rwa [hOQ] at hmem

/-- A family pulled back by maps which keep the part orthogonal to `Y` and carry bounded parts
of `Y` to bounded ones is confined along `Y`. -/
theorem of_map (hv : IsSliced D d Y v) {v' : P' → Member D} (hv' : IsFamily D d univ v')
    {f : P' → P} (hf : Continuous f) {g : P' → E → E}
    (hg : ∀ s, ∀ e ∈ carrier (v' s), g s e ∈ carrier (v (f s)))
    (horth : ∀ s e, g s e - Y.starProjection (g s e) = e - Y.starProjection e)
    (hbd : ∀ s₀ R, ∃ R', ∀ᶠ s in 𝓝 s₀, ∀ e, ‖Y.starProjection e‖ ≤ R →
      ‖Y.starProjection (g s e)‖ ≤ R') : IsSliced D d Y v' := by
  refine ⟨hv', fun s₀ R ↦ ?_⟩
  obtain ⟨R', hR'⟩ := hbd s₀ R
  obtain ⟨C, hC⟩ := hv.bounded (f s₀) R'
  refine ⟨R + (C + R'), ?_⟩
  filter_upwards [hR', hf.continuousAt.eventually hC] with s hs hsC e he hR
  have h₁ := hsC _ (hg s e he) (hs e hR)
  have h₂ := norm_sub_le (g s e) (Y.starProjection (g s e))
  have h₃ := norm_add_le (Y.starProjection e) (e - Y.starProjection e)
  rw [add_sub_cancel, ← horth s e] at h₃
  linarith [hs e hR]

end IsSliced

variable {z : P → E}

/-- The points of a flattened member. -/
theorem mem_carrier_flatten {z : E} {μ : Member D} {e : E} :
    e ∈ carrier (flatten Y z μ) ↔ e - Y.starProjection e + z ∈ carrier μ := by
  rw [flatten, carrier_transfer (μ := fun _ ↦ μ) (g := fun e ↦ e - Y.starProjection e + z)
    (C := (fun e ↦ e - Y.starProjection e + z) ⁻¹' carrier μ) fun _ he ↦ he]
  rfl

/-- The flattened empty member is empty. -/
theorem flatten_emptyMember (z : E) : flatten Y z (emptyMember D) = emptyMember D :=
  funext fun e ↦ eq_none_of_notMem fun h ↦ by
    rw [mem_carrier_flatten, carrier_emptyMember] at h
    exact h

/-- Flattened members are invariant. -/
theorem isInvariant_flatten (z : E) (μ : Member D) : IsInvariant Y (flatten Y z μ) := by
  intro y hy e
  have hg : e + y - Y.starProjection (e + y) + z = e - Y.starProjection e + z := by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hy]
    abel
  set C := (fun e ↦ e - Y.starProjection e + z) ⁻¹' carrier μ with hC
  have hmem : ∀ x, x + y ∈ C ↔ x ∈ C := fun x ↦ by
    simp only [hC, mem_preimage, map_add, Submodule.starProjection_eq_self_iff.2 hy]
    rw [show x + y - (Y.starProjection x + y) = x - Y.starProjection x by abel]
  rw [flatten]
  by_cases he : e ∈ C
  · rw [transfer_of_mem he, transfer_of_mem ((hmem e).2 he), tangentSpan_add hmem]
    simp only [hg]
  · rw [transfer, transfer, if_neg he, if_neg fun h ↦ he ((hmem e).1 h)]

/-- The flattened members over regular points form a sliced family. -/
theorem IsSliced.flatten (hv : IsSliced D d Y v) (hz : Continuous z) (hzY : ∀ s, z s ∈ Y)
    (hreg : ∀ s, IsRegular Y (z s) (v s)) :
    IsSliced D d Y fun s ↦ flatten Y (z s) (v s) := by
  let g : E × P → E := fun q ↦ q.1 - Y.starProjection q.1 + z q.2
  have hg : IsSmoothAlongFibres g univ :=
    (IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × E ↦ x.1 - Y.starProjection x.1 + x.2)
      ((contDiff_fst.sub (Y.starProjection.contDiff.comp contDiff_fst)).add contDiff_snd) hz _)
  have hd : ∀ q, fibreDeriv g q = 1 - Y.starProjection := fun q ↦
    (((hasFDerivAt_id q.1).sub Y.starProjection.hasFDerivAt).add_const (z q.2)).fderiv
  have hP : ∀ q : E × P, Y.starProjection (g q) = z q.2 := fun q ↦ by
    simp only [g, map_add, map_sub, Submodule.starProjection_eq_self_iff.2 (hzY q.2),
      Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem q.1), sub_self, zero_add]
  have hfam : IsFamily D d univ fun s ↦ Emptying.flatten Y (z s) (v s) := by
    refine hv.isFamily.transfer_preimage (K := fun _ ↦ ContinuousLinearMap.id ℝ E) hg
      continuous_id continuousOn_const (fun q hq ↦ ?_) fun q hq w hw hKw ↦ ?_
    · refine eq_top_iff.2 fun x _ ↦ ?_
      obtain ⟨u, hu, hux⟩ := hreg q.2 _ hq (hP q) (Y.starProjection_apply_mem x)
      refine Submodule.mem_sup.2 ⟨_, ⟨x - u, ?_⟩, u, hu, sub_add_cancel x u⟩
      rw [hd]
      change x - u - Y.starProjection (x - u) = x - u
      rw [map_sub, show Y.starProjection u = Y.starProjection x from hux, sub_self, sub_zero]
    · rw [hd, sub_apply, one_apply_eq_self] at hw
      have h₀ := Submodule.inner_right_of_mem_orthogonal hw hKw
      rw [ContinuousLinearMap.id_apply] at h₀
      have h₁ : inner ℝ (w - Y.starProjection w) (Y.starProjection w) = (0 : ℝ) :=
        Submodule.inner_left_of_mem_orthogonal (Y.starProjection_apply_mem w)
          (Y.sub_starProjection_mem_orthogonal w)
      have hwY : w ∈ Y := by
        refine Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1 ?_).symm
        refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
        rw [inner_sub_right, h₀, h₁, sub_zero]
      exact eq_zero_of_le_map (hreg q.2 _ hq (hP q)) hwY hKw
  refine hv.of_map hfam continuous_id (g := fun s e ↦ g (e, s))
    (fun s e he ↦ mem_carrier_flatten.1 he) (fun s e ↦ ?_) fun s₀ R ↦ ?_
  · rw [hP (e, s)]
    exact add_sub_cancel_right _ _
  · refine ⟨‖z s₀‖ + 1, (hz.norm.tendsto s₀).eventually (eventually_le_nhds (lt_add_one _)) |>.mono
      fun s hs e _ ↦ ?_⟩
    rw [hP (e, s)]
    exact hs

end CobordismProgram.Emptying
