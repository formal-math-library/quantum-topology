/-
Curves of a bordered surface in the punctured surface obtained by capping.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PeripheralLoop

/-!
# Curves of a capped surface

The interior of a bordered surface is homeomorphic to the capped surface less the centres of the
discs: a radial stretch, supported in planes about the discs, opens each centre into a closed
disc.  The stretch can be kept off any compact set of the interior, so an essential curve of the
interior maps to an essential curve of the punctured surface.

## Main definitions

* `QuantumRep.Capping.onDiscs`: a self-map of the plane copied in every disc.

## Main results

* `QuantumRep.Capping.exists_homeomorph_interior`: the homeomorphism, equal to the capping on a
  given compact set of the interior.
* `QuantumRep.Capping.essential_image_curve`: essential curves stay essential.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

namespace Capping

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {n : ℕ}
      (κ : Capping S X n)

/-- The planes about the discs are open in the surface. -/
theorem isOpenEmbedding_disc (i : Fin n) : IsOpenEmbedding (κ.disc i) := by
  have hc := (κ.contMDiff_disc i).continuous
  refine .of_continuous_injective_isOpenMap hc (κ.injective_disc i) fun U hU => ?_
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) (κ.disc i z)
  set W := U ∩ κ.disc i ⁻¹' c.source
  have hW : IsOpen W := hU.inter (c.open_source.preimage hc)
  have himage : IsOpen (c ∘ κ.disc i '' W) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW
      (c.continuousOn.comp hc.continuousOn fun w hw => hw.2)
      fun a ha b hb h => κ.injective_disc i (c.injOn ha.2 hb.2 h)
  have hsrc : κ.disc i '' W ⊆ c.source := image_subset_iff.2 fun w hw => hw.2
  refine ⟨κ.disc i '' W, image_mono inter_subset_left, ?_, z, ⟨hz, mem_chart_source _ _⟩, rfl⟩
  rwa [← c.isOpen_image_iff_of_subset_source hsrc, ← image_comp]

/-- A self-map of the plane copied in every disc, the identity off the discs. -/
def onDiscs (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : X → X :=
  extend (fun q : Fin n × (EuclideanSpace ℝ (Fin 2)) => κ.disc q.1 q.2)
      (fun q => κ.disc q.1 (ψ q.2)) id

/-- The map copied in the discs, on a disc. -/
theorem onDiscs_disc (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin 2)) :
    κ.onDiscs ψ (κ.disc i z) = κ.disc i (ψ z) := by
  have h : Injective fun q : Fin n × (EuclideanSpace ℝ (Fin 2)) => κ.disc q.1 q.2 :=
    fun a b e => Prod.ext (κ.eq_of_disc_eq e).1 (κ.eq_of_disc_eq e).2
  exact h.extend_apply _ _ (i, z)

/-- The map copied in the discs, off the discs. -/
theorem onDiscs_of_notMem (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {y : X}
    (hy : ∀ i, y ∉ range (κ.disc i)) :
    κ.onDiscs ψ y = y :=
  extend_apply' _ _ _ fun ⟨q, hq⟩ => hy q.1 ⟨q.2, hq⟩

/-- Where a map is the identity, so is its copy. -/
theorem onDiscs_eq_self (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {y : X}
    (hy : ∀ i z, κ.disc i z = y → ψ z = z) :
    κ.onDiscs ψ y = y := by
  by_cases h : ∀ i, y ∉ range (κ.disc i)
  · exact κ.onDiscs_of_notMem ψ h
  · obtain ⟨i, hi⟩ := not_forall_not.1 h
    obtain ⟨z, rfl⟩ := hi
    rw [κ.onDiscs_disc, hy i z rfl]

/-- The copy of a composite is the composite of the copies. -/
theorem onDiscs_onDiscs (φ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (y : X) :
    κ.onDiscs φ (κ.onDiscs ψ y) = κ.onDiscs (φ ∘ ψ) y := by
  by_cases h : ∀ i, y ∉ range (κ.disc i)
  · simp [κ.onDiscs_of_notMem _ h]
  · obtain ⟨i, hi⟩ := not_forall_not.1 h
    obtain ⟨z, rfl⟩ := hi
    simp [onDiscs_disc]

/-- The copy of a map that is continuous on a set and the identity outside a ball is continuous
on the set copied. -/
theorem continuousOn_onDiscs [T2Space X] {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {R : ℝ} (hψ : ∀ z, R ≤ ‖z‖ → ψ z = z)
    {T : Set X} (hc : ∀ i, ContinuousOn ψ (κ.disc i ⁻¹' T)) : ContinuousOn (κ.onDiscs ψ) T := by
  intro y hy
  by_cases h : ∀ i, y ∉ κ.disc i '' closedBall 0 R
  · have hK : IsClosed (⋃ i, κ.disc i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image (κ.contMDiff_disc i).continuous).isClosed
    have hmem : (⋃ i, κ.disc i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ ∈ 𝓝 y :=
      hK.isOpen_compl.mem_nhds (by simpa using h)
    refine (continuousAt_id.congr ?_).continuousWithinAt
    filter_upwards [hmem] with x hx
    refine (κ.onDiscs_eq_self ψ fun i z hz => hψ z (le_of_not_ge fun hle => hx ?_)).symm
    exact mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hle, hz⟩
  · obtain ⟨i, hi⟩ := not_forall_not.1 h
    obtain ⟨z, -, rfl⟩ := hi
    rw [ContinuousWithinAt, ← (κ.isOpenEmbedding_disc i).map_nhdsWithin_preimage_eq T z,
      Filter.tendsto_map'_iff, κ.onDiscs_disc]
    refine Filter.Tendsto.congr (f₁ := κ.disc i ∘ ψ) (fun w => (κ.onDiscs_disc ψ i w).symm) ?_
    exact ((κ.contMDiff_disc i).continuous.tendsto _).comp (hc i z hy)

/-- The radial map of the plane with a given profile. -/
private def radial (p : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    (p ‖z‖ / ‖z‖) • z

private theorem norm_radial {p : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (hp : 0 ≤ p ‖z‖) :
    ‖radial p z‖ = p ‖z‖ := by
  rw [radial, norm_smul, norm_div, Real.norm_of_nonneg hp, norm_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

private theorem radial_radial {p q : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (hp : 0 < p ‖z‖)
    (hqp : q (p ‖z‖) = ‖z‖) : radial q (radial p z) = z := by
  have h := norm_radial hz hp.le
  rw [radial, h, hqp, radial, smul_smul, div_mul_div_cancel₀ hp.ne',
    div_self (norm_ne_zero_iff.2 hz), one_smul]

private theorem continuousOn_radial {p : ℝ → ℝ} (hp : Continuous p) :
    ContinuousOn (radial p) {0}ᶜ :=
  ((hp.comp continuous_norm).continuousOn.div continuous_norm.continuousOn
    fun _ hz => norm_ne_zero_iff.2 hz).smul continuousOn_id

/-- The image of the interior is the complement of the closed discs. -/
theorem image_interior :
    κ.map '' (𝓡∂ 2).interior S = (⋃ i, κ.disc i '' closedBall 0 1)ᶜ := by
  rw [← ModelWithCorners.compl_boundary, image_compl_eq_range_sdiff_image κ.injective_map,
    κ.range_map, κ.image_boundary, Set.sdiff_eq, ← compl_union, ← iUnion_union_distrib]
  refine congrArg _ (iUnion_congr fun i => ?_)
  rw [← image_union, ball_union_sphere]

variable [CompactSpace S] [T2Space X]

/-- The interior of the bordered surface is homeomorphic to the capped surface less the centres,
by a map equal to the capping on a given compact set of the interior. -/
theorem exists_homeomorph_interior {K : Set ↥((𝓡∂ 2).interior S \ (∅ : Set S))}
    (hK : IsCompact K) :
    ∃ h : ↥((𝓡∂ 2).interior S \ (∅ : Set S)) ≃ₜ ↥(κ.centresᶜ),
      ∀ x ∈ K, (h x : X) = κ.map x := by
  have hmem : ∀ y : X, y ∈ κ.map '' ((𝓡∂ 2).interior S \ ∅) ↔
      ∀ i z, κ.disc i z = y → 1 < ‖z‖ := by
    intro y
    rw [sdiff_empty, κ.image_interior]
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_closedBall_zero_iff, not_exists, not_and]
    exact ⟨fun h i z e => not_le.1 fun hz => h i z hz e,
      fun h i z hz e => (h i z e).not_ge hz⟩
  -- a radius below which the discs miss the compact set
  have hKX : IsClosed (κ.map '' (Subtype.val '' K)) :=
    ((hK.image continuous_subtype_val).image κ.contMDiff_map.continuous).isClosed
  have hR : ∀ i, ∃ R > 1, ∀ z, κ.disc i z ∈ κ.map '' (Subtype.val '' K) → R ≤ ‖z‖ := by
    intro i
    have hU : IsOpen (κ.disc i ⁻¹' (κ.map '' (Subtype.val '' K)))ᶜ :=
      (hKX.preimage (κ.contMDiff_disc i).continuous).isOpen_compl
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        (κ.disc i ⁻¹' (κ.map '' (Subtype.val '' K)))ᶜ := by
      rintro z hz ⟨_, ⟨x, -, rfl⟩, hx⟩
      exact ((hmem _).1 ⟨x, x.2, hx⟩ i z rfl).not_ge (mem_closedBall_zero_iff.1 hz)
    obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hU hsub
    rw [thickening_closedBall hδ zero_le_one] at hth
    exact ⟨δ + 1, by linarith, fun z hz => not_lt.1 fun h =>
      hth (mem_ball_zero_iff.2 h) hz⟩
  choose Rᵢ hR₁ hR₂ using hR
  obtain ⟨R, hR₁', hRle⟩ : ∃ R > 1, ∀ i, R ≤ Rᵢ i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨2, by norm_num, fun i => hn.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min Rᵢ
      exact ⟨Rᵢ i₀, hR₁ i₀, hi₀⟩
  have hR0 : (0 : ℝ) < R - 1 := by linarith
  let p : ℝ → ℝ := fun r => min r (R * (r - 1) / (R - 1))
  let q : ℝ → ℝ := fun r => max r (1 + (R - 1) * r / R)
  have hpid : ∀ r, R ≤ r → p r = r := fun r hr => min_eq_left <| by
    rw [le_div_iff₀ hR0]; nlinarith
  have hqid : ∀ r, R ≤ r → q r = r := fun r hr => max_eq_left <| by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; nlinarith
  have hppos : ∀ r, 1 < r → 0 < p r := fun r hr =>
    lt_min (by linarith) (div_pos (mul_pos (by linarith) (by linarith)) hR0)
  have hq1 : ∀ r, 0 < r → 1 < q r := fun r hr =>
    lt_max_of_lt_right (lt_add_of_pos_right _ (div_pos (mul_pos hR0 hr) (by linarith)))
  have hqp : ∀ r, 1 < r → q (p r) = r := fun r hr => by
    rcases le_or_gt R r with h | h
    · rw [hpid r h, hqid r h]
    · have hle : R * (r - 1) / (R - 1) ≤ r := by rw [div_le_iff₀ hR0]; nlinarith
      simp only [p, min_eq_right hle]
      have he : 1 + (R - 1) * (R * (r - 1) / (R - 1)) / R = r := by
        field_simp
        ring
      simp only [q, he]
      exact max_eq_right hle
  have hpq : ∀ r, 0 < r → p (q r) = r := fun r hr => by
    rcases le_or_gt R r with h | h
    · rw [hqid r h, hpid r h]
    · have hle : r ≤ 1 + (R - 1) * r / R := by
        rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]; nlinarith
      simp only [q, max_eq_right hle]
      have he : R * (1 + (R - 1) * r / R - 1) / (R - 1) = r := by
        field_simp
        ring
      simp only [p, he]
      exact min_eq_right hle
  have hρ : ∀ z : EuclideanSpace ℝ (Fin 2), R ≤ ‖z‖ → radial p z = z := fun z hz => by
    rw [radial, hpid _ hz, div_self (by linarith), one_smul]
  have hσ : ∀ z : EuclideanSpace ℝ (Fin 2), R ≤ ‖z‖ → radial q z = z := fun z hz => by
    rw [radial, hqid _ hz, div_self (by linarith), one_smul]
  have hne : ∀ {z : EuclideanSpace ℝ (Fin 2)}, 1 < ‖z‖ → z ≠ 0 := fun h e => by
    rw [e, norm_zero] at h
    exact absurd h (by norm_num)
  have hcentre : ∀ y : X, y ∈ κ.centresᶜ ↔ ∀ i z, κ.disc i z = y → z ≠ 0 := fun y => by
    refine ⟨fun h i z e hz => h ⟨i, by subst hz; exact e⟩, fun h ⟨i, e⟩ => h i 0 e rfl⟩
  have hto : ∀ y ∈ κ.map '' ((𝓡∂ 2).interior S \ ∅), κ.onDiscs (radial p) y ∈ κ.centresᶜ := by
    intro y hy
    by_cases h : ∀ i, y ∉ range (κ.disc i)
    · rw [κ.onDiscs_of_notMem _ h]
      exact (hcentre y).2 fun i z e => absurd ⟨z, e⟩ (h i)
    · obtain ⟨i, hi⟩ := not_forall_not.1 h
      obtain ⟨z, rfl⟩ := hi
      rw [κ.onDiscs_disc]
      refine (hcentre _).2 fun j w e => ?_
      obtain ⟨-, rfl⟩ := κ.eq_of_disc_eq e
      have hz := (hmem _).1 hy i z rfl
      rw [← norm_ne_zero_iff, norm_radial (hne hz) (hppos _ hz).le]
      exact (hppos _ hz).ne'
  have hinv : ∀ y ∈ κ.centresᶜ, κ.onDiscs (radial q) y ∈ κ.map '' ((𝓡∂ 2).interior S \ ∅) := by
    intro y hy
    by_cases h : ∀ i, y ∉ range (κ.disc i)
    · rw [κ.onDiscs_of_notMem _ h]
      exact (hmem y).2 fun i z e => absurd ⟨z, e⟩ (h i)
    · obtain ⟨i, hi⟩ := not_forall_not.1 h
      obtain ⟨z, rfl⟩ := hi
      rw [κ.onDiscs_disc]
      refine (hmem _).2 fun j w e => ?_
      obtain ⟨-, rfl⟩ := κ.eq_of_disc_eq e
      have hz := (hcentre _).1 hy i z rfl
      rw [norm_radial hz (zero_le_one.trans (hq1 _ (norm_pos_iff.2 hz)).le)]
      exact hq1 _ (norm_pos_iff.2 hz)
  let e : ↥(κ.map '' ((𝓡∂ 2).interior S \ ∅)) ≃ₜ ↥(κ.centresᶜ) :=
    { toFun := fun y => ⟨_, hto y y.2⟩
      invFun := fun y => ⟨_, hinv y y.2⟩
      left_inv := fun y => Subtype.ext <| by
        show κ.onDiscs _ (κ.onDiscs _ y) = y
        rw [κ.onDiscs_onDiscs]
        refine κ.onDiscs_eq_self _ fun i z hz => ?_
        have h1 := (hmem _).1 y.2 i z hz
        exact radial_radial (hne h1) (hppos _ h1) (hqp _ h1)
      right_inv := fun y => Subtype.ext <| by
        show κ.onDiscs _ (κ.onDiscs _ y) = y
        rw [κ.onDiscs_onDiscs]
        refine κ.onDiscs_eq_self _ fun i z hz => ?_
        have h1 := (hcentre _).1 y.2 i z hz
        exact radial_radial h1 (zero_lt_one.trans (hq1 _ (norm_pos_iff.2 h1)))
          (hpq _ (norm_pos_iff.2 h1))
      continuous_toFun := by
        refine Continuous.subtype_mk (ContinuousOn.domRestrict ?_) _
        refine κ.continuousOn_onDiscs hρ fun i => (continuousOn_radial (by fun_prop)).mono ?_
        exact fun z hz => hne ((hmem _).1 hz i z rfl)
      continuous_invFun := by
        refine Continuous.subtype_mk (ContinuousOn.domRestrict ?_) _
        refine κ.continuousOn_onDiscs hσ fun i => (continuousOn_radial (by fun_prop)).mono ?_
        exact fun z hz => (hcentre _).1 hz i z rfl }
  refine ⟨(κ.isClosedEmbedding_map.isEmbedding.homeomorphImage _).trans e, fun x hx => ?_⟩
  show κ.onDiscs (radial p) (κ.map x) = κ.map x
  exact κ.onDiscs_eq_self _ fun i z hz =>
    hρ z ((hRle i).trans (hR₂ i z ⟨x, mem_image_of_mem _ hx, hz.symm⟩))

/-- An essential simple closed curve of the interior of a bordered surface is one of the capped
surface less the centres. -/
theorem essential_image_curve {C : Set ↥((𝓡∂ 2).interior S \ (∅ : Set S))}
    (hC : Surface.IsSimpleClosedCurve C) (hC₀ : ¬ Surface.IsContractibleCurve C)
    (hC₁ : ¬ Surface.IsPeripheralLoop C) :
    ∃ C' : Set ↥(κ.centresᶜ), Subtype.val '' C' = κ.map '' (Subtype.val '' C) ∧
      Surface.IsSimpleClosedCurve C' ∧ ¬ Surface.IsContractibleCurve C' ∧
      ¬ Surface.IsPeripheralLoop C' := by
  obtain ⟨h, hh⟩ := κ.exists_homeomorph_interior hC.isCompact
  refine ⟨h '' C, ?_, hC.image h.isEmbedding,
    fun hc => hC₀ ((Surface.isContractibleCurve_image_homeomorph h C).1 hc),
    fun hp => hC₁ ?_⟩
  · rw [image_image, image_image]
    exact image_congr hh
  · have := hp.image_homeomorph h.symm
    rwa [← image_comp, h.symm_comp_self, image_id] at this

end Capping

end QuantumRep
