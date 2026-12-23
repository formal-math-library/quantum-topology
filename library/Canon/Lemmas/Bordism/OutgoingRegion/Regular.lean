/-
A compact region above a regular level of a function is a bordism with outgoing end.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.OutgoingRegion.Transport
import Canon.Lemmas.Bordism.ProperFilling.LevelBicollar
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Regular regions

The region `0 ≤ f` of an oriented manifold, for a smooth function `f` with `0` as a regular value,
is realised by a bordism from the empty manifold to the level `f = 0`, if it is compact and a
little more of the manifold as well.  If the level is connected, so is the component of the region
which contains it, a connected bordism.

## Main results

* `BordismB.exists_isOutgoingRegion_of_isCompact`: the region as a bordism.
* `BordismB.exists_isOutgoingRegion_of_isConnected`: the component of the level.
-/

open scoped Manifold ContDiff Topology
open Manifold Set Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **A regular region is a bordism**, with the points of positive height as its interior. -/
theorem exists_isOutgoingRegion_of_isCompact (o : Manifold.Orientation (𝓡∂ (m + 1)) X) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | -δ₀ ≤ f x})
    (hint : ∀ x, -δ₀ ≤ f x → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (T : ClosedOrientedManifold m) (H : BordismB (ClosedOrientedManifold.empty m) T)
      (j : H.carrier → X), IsOutgoingRegion o {x | 0 ≤ f x} H j ∧
        ∀ w, 0 < f (j w) ↔ w ∈ (𝓡∂ (m + 1)).interior H.carrier := by
  -- the bicollar of the level for the opposite function, turned round
  obtain ⟨L, δ, β, hδ, hδa, hβd, hβi, hβo, hβf, hβc⟩ :=
    exists_bicollar_of_isCompact o (f := fun x => -f x) hf.neg (c := 0) hδ₀
      (hK.of_isClosed_subset
        (isClosed_le (hf.continuous.neg.sub continuous_const).abs continuous_const)
        fun x hx => by
          have h := (abs_le.1 (show |-f x - 0| ≤ δ₀ from hx)).2
          show -δ₀ ≤ f x
          linarith)
      (fun x hx => hint x (by linarith [(abs_le.1 hx).2]))
      fun x hx hc => hreg x (neg_eq_zero.1 hx) (by
        have h1 : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x :=
          (hf x).mdifferentiableAt (by simp)
        have h3 : -mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0 := h1.hasMFDerivAt.neg.mfderiv.symm.trans hc
        exact neg_eq_zero.1 h3)
  let βn : ℝ × L.carrier → X := fun p => β (-p.1, p.2)
  have hneg : ∀ p : ℝ × L.carrier, |p.1| < δ → |((-p.1, p.2) : ℝ × L.carrier).1| < δ :=
    fun p hp => by simpa using hp
  have hn : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ βn p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun q : ℝ × L.carrier => (-q.1, q.2)) p :=
      ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.prodCongr
        (Diffeomorph.refl (𝓡 m) L.carrier ∞)).isLocalDiffeomorph p
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X h1 (hβd _ (hneg p hp))
  have hninj : Set.InjOn βn {p | |p.1| < δ} := fun p hp q hq h => by
    have h1 := hβi (hneg p hp) (hneg q hq) h
    exact Prod.ext (neg_injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
  have hfβ : ∀ p : ℝ × L.carrier, |p.1| < δ → f (βn p) = p.1 := fun p hp => by
    have h1 : -f (βn p) = 0 + -p.1 := hβf _ (hneg p hp)
    linarith
  obtain ⟨H, j, h1, h2, h3, h4, h5, ε, hε, h6⟩ := exists_outgoing_of_bicollar o L
    (ClosedOrientedManifold.empty m) βn f hδ hf.continuous
    (hK.of_isClosed_subset (isClosed_le continuous_const hf.continuous) fun x hx =>
      (neg_nonpos.2 hδ₀.le).trans hx)
    (fun x hx => hint x ((neg_nonpos.2 hδ₀.le).trans hx.le)) hn
    hninj (fun p hp => by
      have hp' : |(-halfLineCoord p.1, p.2).1| < δ := by
        rw [abs_neg, abs_of_nonneg (halfLineCoord_nonneg p.1)]
        exact hp
      exact Orientation.PreservesAt.halfCollar_neg (hβo _ hp')
        ((hβd _ hp').mdifferentiableAt (by simp))) hfβ fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hβc x (by simpa using hx)
      exact ⟨(-p.1, p.2), by simpa using hp, by simp [βn]⟩
  have hlt : ∀ y : L.carrier, ∀ᶠ p in 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier),
      p.1.1 0 < ε := fun y => setOf_coord_lt_mem_nhds hε y
  exact ⟨L, H, j, ⟨h1.continuous, h2, h3, fun w hw => (h4 w hw).1, fun w hw => (h4 w hw).2,
    fun y => ⟨βn, hn _ (by simpa using hδ), (hlt y).mono fun p hp => h6 p hp⟩⟩, h5⟩

/-- **The component of a connected regular level** in the region above it is a connected bordism,
with the points of positive height as its interior. -/
theorem exists_isOutgoingRegion_of_isConnected (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    {f : X → ℝ} (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | -δ₀ ≤ f x})
    (hint : ∀ x, -δ₀ ≤ f x → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hconn : IsConnected {x | f x = 0}) :
    ∃ (C : Set X) (T : ClosedOrientedManifold m) (H : BordismB (ClosedOrientedManifold.empty m) T)
      (j : H.carrier → X), IsOutgoingRegion o C H j ∧ ConnectedSpace H.carrier ∧
        {x | f x = 0} ⊆ C ∧ C ⊆ {x | 0 ≤ f x} ∧ IsClosed ({x | 0 ≤ f x} \ C) ∧
        ∀ w, 0 < f (j w) ↔ w ∈ (𝓡∂ (m + 1)).interior H.carrier := by
  obtain ⟨T, H, j, hj, hpos⟩ := exists_isOutgoingRegion_of_isCompact o hf hδ₀ hK hint hreg
  have hemb := hj.isClosedEmbedding
  have : LocallyConnectedSpace H.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) H.carrier
  have hlevel : {x | f x = 0} ⊆ range j := fun x hx => hj.range_eq ▸ (show 0 ≤ f x from hx.ge)
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨w₀, rfl⟩ := hlevel hx₀
  -- the component of the level, and the rest
  let c : Set H.carrier := connectedComponent w₀
  have hc : IsClopen c := isClopen_connectedComponent
  have hcl : ∀ w, f (j w) = 0 → w ∈ c := fun w hw => by
    have h1 : IsPreconnected (j ⁻¹' {x | f x = 0}) := by
      rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset hlevel]
      exact hconn.isPreconnected
    exact h1.subset_connectedComponent hx₀ hw
  let B : Set X := j '' cᶜ
  have hBpos : ∀ w ∈ cᶜ, 0 < f (j w) := fun w hw => by
    have h1 : j w ∈ {x | 0 ≤ f x} := hj.range_eq ▸ mem_range_self w
    exact lt_of_le_of_ne h1 fun h => hw (hcl w h.symm)
  have hB : IsClopen B := by
    refine ⟨hemb.isClosedMap _ hc.compl.1, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∉ H.outCollar '' {p | p.1.1 0 = 0} := fun h =>
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 ((hpos w).1 (hBpos w hw))
        (H.boundary_eq.ge (Or.inr h))
    rw [← (hj.isLocalDiffeomorphAt w hw').map_nhds_eq']
    exact image_mem_map (hc.compl.2.mem_nhds hw)
  -- the function pushed down on the other components
  classical
  let f' : X → ℝ := fun x => if x ∈ B then -(δ₀ + 1) else f x
  have hf'B : ∀ x ∈ B, f' x = -(δ₀ + 1) := fun x hx => if_pos hx
  have hf'B' : ∀ x ∉ B, f' x = f x := fun x hx => if_neg hx
  have hev : ∀ x ∉ B, f' =ᶠ[𝓝 x] f := fun x hx =>
    (hB.compl.2.eventually_mem hx).mono fun y hy => hf'B' y hy
  have hf's : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : x ∈ B
    · exact contMDiffAt_const.congr_of_eventuallyEq
        ((hB.2.eventually_mem hx).mono fun y hy => hf'B y hy)
    · exact (hf x).congr_of_eventuallyEq (hev x hx)
  have hle : ∀ x, -δ₀ ≤ f' x → x ∉ B ∧ -δ₀ ≤ f x := fun x hx => by
    by_cases hxB : x ∈ B
    · rw [hf'B x hxB] at hx
      linarith
    · exact ⟨hxB, hf'B' x hxB ▸ hx⟩
  have hset : {x | 0 ≤ f' x} = j '' c := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1, -⟩ := hle x ((neg_nonpos.2 hδ₀.le).trans hx)
      have h2 : x ∈ range j := hj.range_eq ▸ (show 0 ≤ f x from hf'B' x h1 ▸ hx)
      obtain ⟨w, rfl⟩ := h2
      exact ⟨w, by_contra fun h => h1 ⟨w, h, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have h1 : j w ∉ B := fun ⟨w', hw', h⟩ => hw' (hj.injective h ▸ hw)
      have h2 : j w ∈ {x | 0 ≤ f x} := hj.range_eq ▸ mem_range_self w
      show 0 ≤ f' (j w)
      rw [hf'B' _ h1]
      exact h2
  obtain ⟨T', H', j', hj', hpos'⟩ := exists_isOutgoingRegion_of_isCompact o hf's hδ₀
    (hK.of_isClosed_subset (isClosed_le continuous_const hf's.continuous) fun x hx => (hle x hx).2)
    (fun x hx => hint x (hle x hx).2) fun x hx => by
      have h1 := (hle x (by rw [hx]; exact neg_nonpos.2 hδ₀.le)).1
      rw [(hev x h1).mfderiv_eq]
      exact hreg x (hf'B' x h1 ▸ hx)
  have hrange : range j' = j '' c := hj'.range_eq.trans hset
  have hjB : ∀ w, j' w ∉ B := fun w => (hle _ ((neg_nonpos.2 hδ₀.le).trans
    (show j' w ∈ {x | 0 ≤ f' x} from hj'.range_eq ▸ mem_range_self w))).1
  refine ⟨j '' c, T', H', j', hset ▸ hj', ?_, fun x hx => ?_, ?_, ?_, fun w => ?_⟩
  · have h1 : IsConnected (range j') := by
      rw [hrange]
      exact isConnected_connectedComponent.image _ hj.continuous.continuousOn
    rw [← image_univ] at h1
    exact connectedSpace_iff_univ.2 ⟨h1.nonempty.of_image,
      hj'.isClosedEmbedding.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
  · obtain ⟨w, rfl⟩ := hlevel hx
    exact mem_image_of_mem j (hcl w hx)
  · rintro _ ⟨w, -, rfl⟩
    exact hj.range_eq ▸ mem_range_self w
  · have h1 : {x | 0 ≤ f x} \ j '' c = B := by
      rw [← hj.range_eq, ← image_univ, ← image_sdiff hj.injective, ← compl_eq_univ_sdiff]
    rw [h1]
    exact hB.1
  · rw [← hpos' w, hf'B' _ (hjB w)]

end BordismB
