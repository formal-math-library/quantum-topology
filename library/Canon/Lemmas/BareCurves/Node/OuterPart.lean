/-
Lemmas only: curves that are near a curve with a node off small discs.
-/
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.BareCurves.Node.FlatChart
import Canon.Lemmas.BareCurves.Node.SheetCharts
import Canon.Lemmas.BareCurves.Node.SheetedPart
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ClosedTerm

/-!
# Curves near a curve with a node, off the node

Off small discs round the node a curve near a curve with a node is parametrised by the surface of
that curve.  Over the discs it consists of known sheets over a ring.

## Main definitions

* `BareCurves.IsOuterPart`: the parametrisation off small discs.

## Main results

* `BareCurves.IsOuterPart.isSheetedPart`: the part over the discs.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {S : Type} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {r : ℝ}

/-- The surface without small discs. -/
def offNode (Ω : Set ℂ) (κ : Fin n → ℂ → S) (r : ℝ) : Set S :=
  {p | ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ r → p ≠ κ k a}

theorem offNode_subset {s : ℝ} (h : r ≤ s) : offNode Ω κ s ⊆ offNode Ω κ r :=
  fun _ hp k a ha har => hp k a ha (har.trans h)

theorem compl_subset_offNode (hr : r < 15 / 8) :
    {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p}ᶜ ⊆ offNode Ω κ r :=
  fun _ hp k a ha har he => hp ⟨k, a, ha, har.trans_lt hr, he.symm⟩

variable [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} {i : M → X} {J' : ℝ → EndoField E X}
  {t₀ t : ℝ} {u : S → X} {v : BareMap (range i)} {e : S → v.carrier} {w : S → X}

variable (E φ U Ω κ) in
/-- Off small discs the map `e` parametrises the curve `v`, which there is the surface `w`.  The
first coordinate of the sheets of `w` is the point of the disc, and on the rest of `v` it is
small. -/
structure IsOuterPart (r t : ℝ) (v : BareMap (range i)) (e : S → v.carrier) (w : S → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding fun p : offNode Ω κ r => e p
  contMDiffOn : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e (offNode Ω κ r)
  injective_mfderiv : ∀ p ∈ offNode Ω κ r, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p)
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w
  mapsTo : MapsTo w ((𝓡∂ 2).boundary S) (range i)
  apply_eq : ∀ p ∈ offNode Ω κ r, v.toFun (e p) = w p
  apply_zero : ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → (t, w (κ k a)) ∈ U ∧ φ t (w (κ k a)) 0 = a
  norm_lt : ∀ y ∉ e '' offNode Ω κ r, (t, v.toFun y) ∈ U ∧ ‖φ t (v.toFun y) 0‖ < 2 * r

variable (Ω κ) in
/-- The part of a curve over the discs. -/
def innerPart (e : S → v.carrier) : Set v.carrier :=
  (e '' {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p}ᶜ)ᶜ

theorem HasSheets.isOpen_discs (h : HasSheets J' i t₀ u φ U Ω κ) (s : ℝ) :
    IsOpen {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < s ∧ κ k a = p} := by
  have h1 (k : Fin n) := (h.isOpenEmbedding k).isOpenMap {a | ‖(a : ℂ)‖ < s}
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  convert isOpen_iUnion h1 using 1
  ext p
  simp [and_left_comm]

theorem HasSheets.apply_mem_offNode (h : HasSheets J' i t₀ u φ U Ω κ) (k : Fin n) {a : ℂ}
    (ha : a ∈ Ω) (hr : r < ‖a‖) : κ k a ∈ offNode Ω κ r := fun l b hb hbr he => by
  obtain ⟨-, rfl⟩ := h.eq_and_eq ha hb he
  exact hr.not_ge hbr

namespace IsOuterPart

variable (ho : IsOuterPart E φ U Ω κ r t v e w) (h : HasSheets J' i t₀ u φ U Ω κ)
include ho

theorem injOn : InjOn e (offNode Ω κ r) := injOn_iff_injective.2 ho.isOpenEmbedding.injective

theorem isOpen_image {O : Set S} (hO : IsOpen O) (hOr : O ⊆ offNode Ω κ r) : IsOpen (e '' O) := by
  have h1 := ho.isOpenEmbedding.isOpenMap _ (hO.preimage continuous_subtype_val)
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hOr hp⟩, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- The parametrisation respects the boundary. -/
theorem mem_boundary_iff (hO : IsOpen (offNode Ω κ r)) {p : S} (hp : p ∈ offNode Ω κ r) :
    e p ∈ (𝓡∂ 2).boundary v.carrier ↔ p ∈ (𝓡∂ 2).boundary S := by
  let O : TopologicalSpace.Opens S := ⟨offNode Ω κ r, hO⟩
  have h1 := mem_boundary_iff_of_isOpenEmbedding (S := O) (f := fun p : O => e p)
    ho.isOpenEmbedding ⟨p, hp⟩
  exact h1.trans (mem_boundary_iff_of_isOpenEmbedding (S := O) hO.isOpenEmbedding_subtypeVal
    ⟨p, hp⟩).symm

theorem mem_innerPart_iff (hr : r < 15 / 8) {p : S} (hp : p ∈ offNode Ω κ r) :
    e p ∈ innerPart Ω κ e ↔ ∃ k, ∃ a ∈ Ω, r < ‖a‖ ∧ ‖a‖ < 15 / 8 ∧ κ k a = p := by
  constructor
  · intro h1
    by_contra! h2
    refine h1 ⟨p, fun ⟨k, a, ha, ha1, h3⟩ => h2 k a ha ?_ ha1 h3, rfl⟩
    exact not_le.1 fun h4 => hp k a ha h4 h3.symm
  · rintro ⟨k, a, ha, har, ha1, rfl⟩ ⟨p, hp', he⟩
    exact hp' ⟨k, a, ha, ha1, (ho.injOn (compl_subset_offNode hr hp') hp he).symm⟩

/-- The points over the discs. -/
theorem mem_and_norm_lt_or_exists (hr : r < 15 / 8) {y : v.carrier} (hy : y ∈ innerPart Ω κ e) :
    (t, v.toFun y) ∈ U ∧ (‖φ t (v.toFun y) 0‖ < 2 * r ∨
      ∃ k, ∃ a ∈ Ω, r < ‖a‖ ∧ ‖a‖ < 15 / 8 ∧ e (κ k a) = y ∧ φ t (v.toFun y) 0 = a) := by
  by_cases h1 : y ∈ e '' offNode Ω κ r
  · obtain ⟨p, hp, rfl⟩ := h1
    obtain ⟨k, a, ha, har, ha1, rfl⟩ := (ho.mem_innerPart_iff hr hp).1 hy
    have h2 := ho.apply_zero k a ha ha1
    rw [ho.apply_eq _ hp]
    exact ⟨h2.1, .inr ⟨k, a, ha, har, ha1, rfl, h2.2⟩⟩
  · exact ⟨(ho.norm_lt y h1).1, .inl (ho.norm_lt y h1).2⟩

/-- The derivative of the curve where it is parametrised. -/
theorem exists_curveDeriv_eq (hO : IsOpen (offNode Ω κ r))
    (hv : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) v.toFun) {p : S} (hp : p ∈ offNode Ω κ r) :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Surjective A ∧
      ∀ ξ, curveDeriv (E := E) w p ξ = curveDeriv (E := E) v.toFun (e p) (A ξ) := by
  set A := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderiv (𝓡∂ 2) (𝓡∂ 2) e p)
  have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) e p A :=
    ((ho.contMDiffOn.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hv (e p)).hasMFDerivAt.comp p h1).congr_of_eventuallyEq (f₁ := w)
    (mem_of_superset (hO.mem_nhds hp) fun q hq => (ho.apply_eq q hq).symm)
  have h3 : Function.Injective A.toLinearMap := ho.injective_mfderiv p hp
  exact ⟨A, LinearMap.injective_iff_surjective.1 h3, fun ξ =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L ξ) h2.mfderiv⟩

/-- The curve is immersed where the surface is. -/
theorem injective_mfderiv_toFun (hO : IsOpen (offNode Ω κ r))
    (hv : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) v.toFun) {p : S} (hp : p ∈ offNode Ω κ r)
    (hw : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w p)) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p)) := by
  obtain ⟨A, hA, h1⟩ := ho.exists_curveDeriv_eq hO hv hp
  refine (injective_iff_map_eq_zero (curveDeriv (E := E) v.toFun (e p))).2 fun ξ hξ => ?_
  obtain ⟨ξ, rfl⟩ := hA ξ
  rw [← h1] at hξ
  rw [(injective_iff_map_eq_zero (curveDeriv (E := E) w p)).1 hw ξ hξ, map_zero]

/-- The surface has complex tangent planes where the curve is parametrised. -/
theorem mem_range [IsManifold 𝓘(ℝ, E) ∞ X] (hO : IsOpen (offNode Ω κ r))
    (hJ : IsAlmostComplexStructure (J' t)) (hv : v.IsHolomorphic (fun _ => J' t)) {p : S}
    (hp : p ∈ offNode Ω κ r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    structureAt (J' t) (w p) (curveDeriv (E := E) w p ξ) ∈ range (curveDeriv (E := E) w p) := by
  obtain ⟨A, hA, h1⟩ := ho.exists_curveDeriv_eq hO (hv.1.mdifferentiable (by simp)) hp
  obtain ⟨ξ', hξ'⟩ := hA (turn (A ξ))
  refine ⟨ξ', ?_⟩
  rw [h1, h1, hξ', FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic hJ hv,
    ho.apply_eq p hp]

omit ho
include h

/-- The curve is immersed where its coordinates are. -/
theorem injective_mfderiv_of_flat (hv : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) v.toFun) {y : v.carrier}
    (hy : (t, v.toFun y) ∈ U)
    (h1 : ∀ ξ, mvfderiv (𝓡∂ 2) (fun y => φ t (v.toFun y)) y ξ = 0 → ξ = 0) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun y) := by
  obtain ⟨D, hD, -, -⟩ := h.isFlatChart.exists_hasMFDerivAt hy
  refine (injective_iff_map_eq_zero (curveDeriv (E := E) v.toFun y)).2 fun ξ hξ => h1 ξ ?_
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => L ξ)
    (hD.comp y (hv y).hasMFDerivAt).mfderiv).trans ((congrArg D hξ).trans (map_zero D))

include ho

/-- **The curve over the discs** consists of sheets over a ring. -/
theorem isSheetedPart [CompactSpace S] [T2Space S] (hv : v.IsHolomorphic (fun _ => J' t))
    (hr : 0 < r) (hr1 : 2 * r < 15 / 8) :
    IsSheetedPart (fun y => φ t (v.toFun y)) (innerPart Ω κ e) (2 * r) (15 / 8) Ω
      fun k a => e (κ k a) := by
  have hrr : r < 15 / 8 := by linarith
  have hN {y : v.carrier} (hy : y ∈ innerPart Ω κ e) := ho.mem_and_norm_lt_or_exists hrr hy
  have hd {y : v.carrier} (hy : y ∈ innerPart Ω κ e) : ∃ D : E →L[ℝ] Fin 3 → ℂ,
      (∀ ξ : E, D (J' t (v.toFun y) ξ) = Complex.I • D ξ) ∧
        HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun y => φ t (v.toFun y)) y
          (D.comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun y)) := by
    obtain ⟨D, hD, -, hJ⟩ := h.isFlatChart.exists_hasMFDerivAt (hN hy).1
    exact ⟨D, hJ, hD.comp y ((hv.1.mdifferentiable (by simp) y).hasMFDerivAt)⟩
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_, fun y hy hb => ?_, fun y hy => ?_, fun s hs => ?_,
    fun y hy => ?_, fun k => ?_, fun k a ha har ha1 => ?_, fun k l a ha har ha1 he => ?_,
    fun y hy hyr => ?_⟩
  · exact ((h.isOpen_discs _).isClosed_compl.isCompact.image_of_continuousOn
      (ho.contMDiffOn.continuousOn.mono (compl_subset_offNode hrr))).isClosed.isOpen_compl
  · obtain ⟨D, -, hD⟩ := hd hy
    exact hD.mdifferentiableAt
  · obtain ⟨D, hJ, hD⟩ := hd hy
    rw [show mvfderiv (𝓡∂ 2) (fun y => φ t (v.toFun y)) y = _ from hD.mfderiv]
    exact (congrArg (fun ξ : E => D ξ) (hv.2 y)).trans (hJ _)
  · exact (h.isFlatChart.mem_range_iff _ (hN hy).1).1 (v.mapsTo_boundary hb)
  · rcases (hN hy).2 with h1 | ⟨k, a, -, -, ha, -, h1⟩
    exacts [h1.trans hr1, h1 ▸ ha]
  · -- the part is closed over a smaller disc
    set s' := max s (2 * r)
    have hs' : s' < 15 / 8 := max_lt hs hr1
    have hrs : r < s' := by linarith [le_max_right s (2 * r)]
    have h1 : IsClosed (e '' offNode Ω κ s')ᶜ :=
      (ho.isOpen_image (h.isOpen_off (by linarith)) (offNode_subset hrs.le)).isClosed_compl
    have h2 : (e '' offNode Ω κ s')ᶜ ⊆ innerPart Ω κ e :=
      compl_subset_compl.2 (image_mono (compl_subset_offNode hs'))
    have h3 : {y ∈ innerPart Ω κ e | ‖φ t (v.toFun y) 0‖ ≤ s} =
        (e '' offNode Ω κ s')ᶜ ∩ (fun y => ‖φ t (v.toFun y) 0‖) ⁻¹' Iic s := by
      refine Subset.antisymm (fun y hy => ⟨?_, hy.2⟩) fun y hy => ⟨h2 hy.1, hy.2⟩
      rintro ⟨p, hp, rfl⟩
      have hp' := offNode_subset hrs.le hp
      obtain ⟨k, a, ha, har, ha1, rfl⟩ := (ho.mem_innerPart_iff hrr hp').1 hy.1
      have h4 := hy.2
      rw [ho.apply_eq _ hp', (ho.apply_zero k a ha ha1).2] at h4
      exact hp k a ha (h4.trans (le_max_left _ _)) rfl
    rw [h3]
    refine (ContinuousOn.preimage_isClosed_of_isClosed (fun y hy => ?_) h1 isClosed_Iic).isCompact
    obtain ⟨D, -, hD⟩ := hd (h2 hy)
    exact ((continuous_norm.comp (continuous_apply 0)).continuousAt.comp
      hD.continuousAt).continuousWithinAt
  · obtain ⟨y', hy', hne⟩ := v.isBare y
    exact ⟨y', hy', fun h1 => hne (h.isFlatChart.injOn t (hN (hy hy')).1
      (hN (hy mem_connectedComponent)).1 h1)⟩
  · exact ho.contMDiffOn.continuousOn.comp ((h.contMDiffOn k).continuousOn.mono fun a ha => ha.1)
      fun a ha => h.apply_mem_offNode k ha.1 (by linarith [ha.2.1])
  · have hp := h.apply_mem_offNode k ha (r := r) (by linarith)
    refine ⟨(ho.mem_innerPart_iff hrr hp).2 ⟨k, a, ha, by linarith, ha1, rfl⟩, ?_, ?_⟩
    · rw [ho.apply_eq _ hp]
      exact (ho.apply_zero k a ha ha1).2
    · rw [ho.mem_boundary_iff (h.isOpen_off (by linarith)) hp, h.mem_boundary_iff k a ha]
  · exact (h.eq_and_eq ha ha (ho.injOn (h.apply_mem_offNode k ha (by linarith))
      (h.apply_mem_offNode l ha (by linarith)) he)).1
  · rcases (hN hy).2 with h1 | ⟨k, a, ha, -, -, h1, h2⟩
    · exact absurd hyr h1.not_gt
    · rw [h2]
      exact ⟨ha, k, h1.symm⟩

end IsOuterPart

end BareCurves
