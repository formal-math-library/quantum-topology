/-
Lifting small isotopies of conjugacy classes to tuples.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.ClassMap
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lifts of small isotopies of classes

A family of maps of the classes is small when the image of every class has a representative close
to each representative of the class.  The close representative is then unique, commutes with
conjugation and depends smoothly on the entries.  A small compactly supported isotopy of the
classes, with smooth inverse, so lifts to an equivariant isotopy of the representations.

## Main results

* `Casson.HeegaardLift.IsClassMap.exists_isEquivariantIsotopy_step`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard
open Canon.CassonHeegaard.Transverse (Entries)

variable {g n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- Every moved class has a representative close to each representative of the class. -/
def IsSmall (q : ↥(surfaceRepresentations g) → N) (σ : ℝ → N → N) : Prop :=
  ∀ t, ∀ x : ↥(surfaceRepresentations g), ∃ z : ↥(surfaceRepresentations g),
    q z = σ t (q x) ∧ IsClose x.1 z.1

open Classical in
/-- The representative of the moved class that is close to the tuple. -/
def liftStep (q : ↥(surfaceRepresentations g) → N) (σ : ℝ → N → N) (t : ℝ)
    (x : SUTwoTuple (Fin g × Fin 2)) : SUTwoTuple (Fin g × Fin 2) :=
  if h : ∃ (hx : x ∈ surfaceRepresentations g) (z : ↥(surfaceRepresentations g)),
      q z = σ t (q ⟨x, hx⟩) ∧ IsClose x z.1 then h.choose_spec.choose.1 else x

namespace IsClassMap

variable {q : ↥(surfaceRepresentations g) → N} (hq : IsClassMap n q) {σ τ : ℝ → N → N}
include hq

/-- The lift is the only close representative of the moved class. -/
theorem liftStep_eq {t : ℝ} {x z : ↥(surfaceRepresentations g)} (hz : q z = σ t (q x))
    (hc : IsClose x.1 z.1) : liftStep q σ t x.1 = z.1 := by
  have h : ∃ (hx : x.1 ∈ surfaceRepresentations g) (w : ↥(surfaceRepresentations g)),
      q w = σ t (q ⟨x.1, hx⟩) ∧ IsClose x.1 w.1 := ⟨x.2, z, hz, hc⟩
  rw [liftStep, dif_pos h]
  obtain ⟨hw, hwc⟩ := h.choose_spec.choose_spec
  obtain ⟨k, hk⟩ := (hq.eq_iff h.choose_spec.choose z).1 (hw.trans hz.symm)
  exact hwc.eq_of_conjugate hc hk

/-- A class that stays has its representatives fixed by the lift. -/
theorem liftStep_of_fixed {t : ℝ} {x : ↥(surfaceRepresentations g)} (h : σ t (q x) = q x) :
    liftStep q σ t x.1 = x.1 :=
  hq.liftStep_eq h.symm (isClose_self (isIrreducibleTuple_of_mem x.2))

/-- A small smooth family fixing the classes outside a compact set has a lift with a smooth
extension to the entries. -/
theorem exists_extension_liftStep (hsmall : IsSmall q σ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × N => σ p.1 p.2) {K : Set N}
    (hK : IsCompact K) (hfix : ∀ t, ∀ c ∉ K, σ t c = c) :
    ∃ F : ℝ → Entries g → Entries g, ContDiff ℝ ∞ (uncurry F) ∧
      ∀ t, ∀ x ∈ surfaceRepresentations g, F t (entries x) = entries (liftStep q σ t x) := by
  obtain ⟨C, hCs, hC, hCK⟩ := hq.exists_isCompact_lift hK
  let T : ℝ × Entries g → Set (Entries g) := fun p =>
    {v | ∀ x ∈ surfaceRepresentations g, entries x = p.2 → v = entries (liftStep q σ p.1 x)}
  have hT : ∀ p, Convex ℝ (T p) := fun p v hv w hw a b _ _ hab x hx he => by
    rw [hv x hx he, hw x hx he, ← add_smul, hab, one_smul]
  have hloc : ∀ p : ℝ × Entries g, ∃ U ∈ 𝓝 p, ∃ G : ℝ × Entries g → Entries g,
      ContMDiffOn 𝓘(ℝ, ℝ × Entries g) 𝓘(ℝ, Entries g) ∞ G U ∧ ∀ r ∈ U, G r ∈ T r := by
    intro p
    by_cases hp : p.2 ∈ entries '' C
    · obtain ⟨x₀', hx₀, hpe⟩ := hp
      obtain ⟨t₀, e₀⟩ := p
      change entries x₀' = e₀ at hpe
      subst hpe
      set x₀ : ↥(surfaceRepresentations g) := ⟨x₀', hCs hx₀⟩ with hx₀def
      obtain ⟨z₀, hz₀, hclose⟩ := hsmall t₀ x₀
      obtain ⟨OQ, hOQ, hxO, Q, hQ, hQq⟩ := hq.exists_extension x₀
      obtain ⟨OS, hOS, hzS, S, hS, hSz, hSq⟩ := hq.exists_section_through z₀
      obtain ⟨U, hU, hU₀, K', hK', hKz⟩ := hclose.exists_smooth_nearest
      let a : ℝ × Entries g → N := fun r => σ r.1 (Q r.2)
      have ha : ContMDiffOn 𝓘(ℝ, ℝ × Entries g) (𝓡 n) ∞ a {r | r.2 ∈ OQ} :=
        hσ.comp_contMDiffOn
          (f := fun r : ℝ × Entries g => (r.1, Q r.2))
          ((contDiff_fst.contMDiff.contMDiffOn).prodMk
            (hQ.comp contDiff_snd.contMDiff.contMDiffOn fun r hr => hr))
      let U₁ : Set (ℝ × Entries g) := {r | r.2 ∈ OQ} ∩ a ⁻¹' OS
      have hU₁ : IsOpen U₁ := ha.continuousOn.isOpen_inter_preimage
        (hOQ.preimage continuous_snd) hOS
      let b : ℝ × Entries g → Entries g × Entries g := fun r => (r.2, S (a r))
      have hb : ContMDiffOn 𝓘(ℝ, ℝ × Entries g) 𝓘(ℝ, Entries g × Entries g) ∞ b U₁ :=
        contDiff_snd.contMDiff.contMDiffOn.prodMk_space
          (hS.comp (ha.mono inter_subset_left) fun r hr => hr.2)
      let U₂ : Set (ℝ × Entries g) := U₁ ∩ b ⁻¹' U
      have hU₂ : IsOpen U₂ := hb.continuousOn.isOpen_inter_preimage hU₁ hU
      have ha₀ : a (t₀, entries x₀.1) = q z₀ := by
        show σ t₀ (Q (entries x₀.1)) = q z₀
        rw [hQq x₀ hxO, hz₀]
      have hp₂ : (t₀, entries x₀.1) ∈ U₂ := by
        refine ⟨⟨hxO, ?_⟩, ?_⟩
        · show a (t₀, entries x₀.1) ∈ OS
          rwa [ha₀]
        · show (entries x₀.1, S (a (t₀, entries x₀.1))) ∈ U
          rwa [ha₀, hSz]
      refine ⟨U₂, hU₂.mem_nhds hp₂, fun r => K' (b r),
        (contMDiffOn_iff_contDiffOn.2 hK').comp (hb.mono inter_subset_left) fun r hr => hr.2,
        fun r hr x hx he => ?_⟩
      obtain ⟨y, hy, hye⟩ := hSq (a r) hr.1.2
      have hbr : b r = (entries x, entries y.1) := by
        simp only [b, he, hye]
      obtain ⟨k, hkc, hke⟩ := hKz x y.1 (hbr ▸ hr.2)
      let z : ↥(surfaceRepresentations g) :=
        ⟨conjugate k y.1, CassonHeegaard.conjugate_mem y.2 k⟩
      have hqz : q z = σ r.1 (q ⟨x, hx⟩) := by
        rw [← hq.apply_eq (y := z) k rfl, hy, ← hQq ⟨x, hx⟩ (by simpa [he] using hr.1.1), he]
      show K' (b r) = _
      rw [hq.liftStep_eq (x := ⟨x, hx⟩) hqz hkc, hbr, ← hke]
    · refine ⟨{r | r.2 ∉ entries '' C}, ?_, fun r => r.2, contDiff_snd.contMDiff.contMDiffOn,
        fun r hr x hx he => ?_⟩
      · exact (((hC.image continuous_tupleEntries).isClosed.isOpen_compl).preimage
          continuous_snd).mem_nhds hp
      · have hxK : q ⟨x, hx⟩ ∉ K := fun h => hr ⟨x, hCK _ h, he⟩
        show r.2 = _
        rw [hq.liftStep_of_fixed (x := ⟨x, hx⟩) (hfix _ _ hxK), ← he]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × Entries g) hT hloc
  exact ⟨fun t e => G (t, e), contMDiff_iff_contDiff.1 G.contMDiff,
    fun t x hx => hG (t, entries x) x hx rfl⟩

/-- A small compactly supported isotopy of the classes, with smooth inverse, lifts to an
equivariant isotopy of the representations. -/
theorem exists_isEquivariantIsotopy_step (hsmall : IsSmall q σ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × N => σ p.1 p.2)
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × N => τ p.1 p.2)
    (hleft : ∀ t c, τ t (σ t c) = c) (hright : ∀ t c, σ t (τ t c) = c) (h0 : ∀ c, σ 0 c = c)
    {K : Set N} (hK : IsCompact K) (hfix : ∀ t, ∀ c ∉ K, σ t c = c) :
    ∃ Φ, IsEquivariantIsotopy Φ ∧ ∀ t, ∀ x : ↥(surfaceRepresentations g),
      ∃ h : Φ t x.1 ∈ surfaceRepresentations g, q ⟨_, h⟩ = σ t (q x) := by
  have hsmall' : IsSmall q τ := fun t z => by
    obtain ⟨x, hx⟩ := hq.surjective (τ t (q z))
    obtain ⟨w, hw, hxw⟩ := hsmall t x
    obtain ⟨k, hk⟩ := (hq.eq_iff w z).1 (by rw [hw, hx, hright])
    refine ⟨⟨conjugate k x.1, CassonHeegaard.conjugate_mem x.2 k⟩,
      ((hq.apply_eq k rfl).symm.trans hx), ?_⟩
    have := (hxw.conj k).symm
    rwa [hk] at this
  have hfix' : ∀ t, ∀ c ∉ K, τ t c = c := fun t c hc => by
    conv_lhs => rw [← hfix t c hc]
    exact hleft t c
  obtain ⟨F, hF, hFl⟩ := hq.exists_extension_liftStep hsmall hσ hK hfix
  obtain ⟨G, hG, hGl⟩ := hq.exists_extension_liftStep hsmall' hτ hK hfix'
  obtain ⟨C, hCs, hC, hCK⟩ := hq.exists_isCompact_lift hK
  have hmem : ∀ t x, x ∈ surfaceRepresentations g →
      liftStep q σ t x ∈ surfaceRepresentations g := fun t x hx => by
    obtain ⟨z, hz, hc⟩ := hsmall t ⟨x, hx⟩
    rw [hq.liftStep_eq (x := ⟨x, hx⟩) hz hc]
    exact z.2
  have hmem' : ∀ t x, x ∈ surfaceRepresentations g →
      liftStep q τ t x ∈ surfaceRepresentations g := fun t x hx => by
    obtain ⟨z, hz, hc⟩ := hsmall' t ⟨x, hx⟩
    rw [hq.liftStep_eq (x := ⟨x, hx⟩) hz hc]
    exact z.2
  have hl : ∀ t x, x ∈ surfaceRepresentations g → liftStep q τ t (liftStep q σ t x) = x :=
    fun t x hx => by
      obtain ⟨z, hz, hc⟩ := hsmall t ⟨x, hx⟩
      rw [hq.liftStep_eq (x := ⟨x, hx⟩) hz hc]
      exact hq.liftStep_eq (x := z) (z := ⟨x, hx⟩) (by rw [hz, hleft]) hc.symm
  have hr : ∀ t x, x ∈ surfaceRepresentations g → liftStep q σ t (liftStep q τ t x) = x :=
    fun t x hx => by
      obtain ⟨z, hz, hc⟩ := hsmall' t ⟨x, hx⟩
      rw [hq.liftStep_eq (x := ⟨x, hx⟩) hz hc]
      exact hq.liftStep_eq (x := z) (z := ⟨x, hx⟩) (by rw [hz, hright]) hc.symm
  refine ⟨liftStep q σ, ⟨⟨F, G, hF, hG, fun t x hx => ⟨hFl t x hx, ?_⟩⟩, fun t => ?_,
    fun x hx => hq.liftStep_of_fixed (x := ⟨x, hx⟩) (h0 _), ⟨C, hCs, hC, fun t x hx hxC =>
      hq.liftStep_of_fixed (x := ⟨x, hx⟩) (hfix t _ fun h => hxC (hCK _ h))⟩,
    fun t x hx k => ?_⟩, fun t x => ?_⟩
  · rw [hGl t _ (hmem t x hx), hl t x hx]
  · exact InvOn.bijOn (f' := liftStep q τ t) ⟨fun x hx => hl t x hx, fun x hx => hr t x hx⟩
      (fun x hx => hmem t x hx) fun x hx => hmem' t x hx
  · obtain ⟨z, hz, hc⟩ := hsmall t ⟨x, hx⟩
    rw [hq.liftStep_eq (x := ⟨x, hx⟩) hz hc]
    exact hq.liftStep_eq (x := ⟨conjugate k x, CassonHeegaard.conjugate_mem hx k⟩)
      (z := ⟨conjugate k z.1, CassonHeegaard.conjugate_mem z.2 k⟩)
      ((hq.apply_eq k rfl).symm.trans (hz.trans (congrArg (σ t) (hq.apply_eq k rfl)))) (hc.conj k)
  · obtain ⟨z, hz, hc⟩ := hsmall t x
    refine ⟨hmem t x.1 x.2, ?_⟩
    have e : (⟨_, hmem t x.1 x.2⟩ : ↥(surfaceRepresentations g)) = z :=
      Subtype.ext (hq.liftStep_eq hz hc)
    rw [e, hz]

end IsClassMap

end Casson.HeegaardLift

end
