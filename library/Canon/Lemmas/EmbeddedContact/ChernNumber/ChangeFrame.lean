/-
The change of the relative first Chern number under a change of trivialisation.
-/
import Canon.Lemmas.EmbeddedContact.ChernNumber
import Canon.Lemmas.EmbeddedContact.ChernNumber.EndTurns
import Canon.Lemmas.EmbeddedContact.ZeroCount.Puncture
import Canon.Lemmas.EmbeddedContact.End

/-!
# Change of trivialisation for the relative first Chern number

The relative first Chern number of a curve changes, with the trivialisation over the orbits at its
ends, by the turns of one trivialisation with respect to the other, counted with the multiplicities
of the ends.

## Main results

* `EmbeddedContact.IsTransverseSection.sum_add_sum_winding`: the zeros of two sections over a
  punctured surface.
* `EmbeddedContact.HasRelativeChernNumber.change_frame`: the change of trivialisation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Metric

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  {f : D → M} {s s' : D → EuclideanSpace ℝ (Fin 3)} {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}

/-- **Two sections over a punctured surface**: the signed numbers of zeros of two sections of the
contact planes along a map of a punctured surface differ by the winding numbers of their pairing
about the punctures. -/
theorem IsTransverseSection.sum_add_sum_winding [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D]
    (hα : Manifold3.IsContactForm o α) (he : ContMDiff (𝓡 3) (𝓡 n) ∞ e)
    (hinj : ∀ x, Function.Injective (diffAt e x)) {P Z Z' : Finset D} {k : D → ℤ}
    (h : IsTransverseSection α f (P : Set D)ᶜ s Z) (h' : IsTransverseSection α f (P : Set D)ᶜ s' Z')
    (hd : Disjoint Z Z') (hk : ∀ p ∈ P, ∀ᶠ r in 𝓝[>] (0 : ℝ), ContinuousLog.HasLogOn
      (fun ζ => (fun z => pairingMap α e (f z) (s z) (s' z))
        ((chartAt ℂ p).symm (chartAt ℂ p p + ζ)) * ζ ^ (-k p)) (sphere 0 r)) :
    ∑ z ∈ Z', zeroSign α f s' z + ∑ p ∈ P, k p = ∑ z ∈ Z, zeroSign α f s z := by
  classical
  have hU : IsOpen (P : Set D)ᶜ := P.finite_toSet.isClosed.isOpen_compl
  let w : D → ℂ := fun z => pairingMap α e (f z) (s z) (s' z)
  have hw : ∀ z ∉ P, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w z := fun z hz =>
    contMDiffAt_pairing hα.1 he (h.smooth z hz) (h'.smooth z hz)
  have hne : ∀ z ∈ Z, s' z ≠ 0 := fun z hz h0 =>
    Finset.disjoint_left.1 hd hz ((h'.mem_iff z).2 ⟨((h.mem_iff z).1 hz).1, h0⟩)
  have hne' : ∀ z ∈ Z', s z ≠ 0 := fun z hz h0 =>
    Finset.disjoint_left.1 hd ((h.mem_iff z).2 ⟨((h'.mem_iff z).1 hz).1, h0⟩) hz
  have h1 : ∀ z ∈ Z, ∃ w' : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w z w' ∧
      (SignType.sign w'.det : ℤ) = -zeroSign α f s z := fun z hz => by
    obtain ⟨hzU, h0⟩ := (h.mem_iff z).1 hz
    exact sign_det_pairing_left hα he (hinj _) (h.smooth z hzU) (h'.smooth z hzU)
      ((hU.eventually_mem hzU).mono fun z' hz' => h.apply_eq_zero z' hz')
      (h'.apply_eq_zero z hzU) (hne z hz) h0
  have h2 : ∀ z ∈ Z', ∃ w' : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w z w' ∧
      (SignType.sign w'.det : ℤ) = zeroSign α f s' z := fun z hz => by
    obtain ⟨hzU, h0⟩ := (h'.mem_iff z).1 hz
    exact sign_det_pairing hα he (hinj _) (h.smooth z hzU) (h'.smooth z hzU)
      (h.apply_eq_zero z hzU) ((hU.eventually_mem hzU).mono fun z' hz' => h'.apply_eq_zero z' hz')
      (hne' z hz) h0
  choose! w₁ hw₁ hs₁ using h1
  choose! w₂ hw₂ hs₂ using h2
  let w' : D → ℂ →L[ℝ] ℂ := fun z => if z ∈ Z then w₁ z else w₂ z
  have e₁ : ∀ z ∈ Z, w' z = w₁ z := fun z hz => if_pos hz
  have e₂ : ∀ z ∈ Z', w' z = w₂ z := fun z hz => if_neg fun h => Finset.disjoint_left.1 hd h hz
  have key := sum_sign_det_add_sum_winding P (w := w) (w' := w') (Z := Z ∪ Z') (n := k) hw
    (fun z => ?_) (fun z hz => ?_) hk
  · rw [Finset.sum_union hd, Finset.sum_congr rfl fun z hz => by rw [e₁ z hz, hs₁ z hz],
      Finset.sum_congr (s₁ := Z') rfl fun z hz => by rw [e₂ z hz, hs₂ z hz],
      Finset.sum_neg_distrib] at key
    linarith
  · rw [Finset.mem_union]
    refine ⟨fun h3 => ?_, fun ⟨hz, h0⟩ => ?_⟩
    · rcases h3 with h3 | h3
      · obtain ⟨hzU, h0⟩ := (h.mem_iff z).1 h3
        exact ⟨hzU, by simp [w, h0, pairingMap]⟩
      · obtain ⟨hzU, h0⟩ := (h'.mem_iff z).1 h3
        exact ⟨hzU, by simp [w, h0]⟩
    · exact (planeMap_eq_zero hα (h.apply_eq_zero z hz) (h'.apply_eq_zero z hz) (hinj _) h0).imp
        (fun h3 => (h.mem_iff z).2 ⟨hz, h3⟩) fun h3 => (h'.mem_iff z).2 ⟨hz, h3⟩
  · rcases Finset.mem_union.1 hz with h3 | h3
    · rw [e₁ z h3]
      exact ⟨hw₁ z h3, cast_sign_ne_zero.1 (hs₁ z h3 ▸ neg_ne_zero.2 (h.zeroSign_ne_zero z h3))⟩
    · rw [e₂ z h3]
      exact ⟨hw₂ z h3, cast_sign_ne_zero.1 (hs₂ z h3 ▸ h'.zeroSign_ne_zero z h3)⟩

variable {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M}

/-- The framing field of a framed surface is a frame over the orbit of each end. -/
theorem IsFramedSurface.frame_of_isEnd [T2Space M] (h : IsFramedSurface α ψ u) {p : u.Domain}
    (hp : p ∈ u.punctures) {σ : ℤˣ} {C : Set M} {m : ℕ} (he : u.IsEnd α p σ C m) :
    IsFrameOn α ψ C ∧ ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y := by
  obtain ⟨σ', C', m', he', h'⟩ := h.2.2.2.2 p hp
  obtain ⟨-, rfl, -⟩ := he.unique he'
  exact h'

/-- **Change of trivialisation**: the relative first Chern number changes by the turns of the new
trivialisation with respect to the old one, counted over the orbits at the ends with their
multiplicities, positively at the positive ends and negatively at the negative ones. -/
theorem HasRelativeChernNumber.change_frame [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {c c' : ℤ} (h : HasRelativeChernNumber α ψ u c)
    (h' : HasRelativeChernNumber α ψ' u c') {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    {m : u.Domain → ℕ} {w : u.Domain → ℤ} (he : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p))
    (hw : ∀ p ∈ u.punctures, HasFrameTurns α ψ ψ' (C p) (w p)) :
    c' = c + ∑ p ∈ u.punctures, (σ p : ℤ) * (m p * w p) := by
  obtain ⟨hu, s, K, hK, hKu, hs, hk, hψ, Z, hZ, ht, rfl⟩ := h
  obtain ⟨hu', s', K', hK', hKu', hs', hk', hψ', Z', hZ', ht', rfl⟩ := h'
  obtain ⟨L, hLu, hL, hLψ⟩ := hu.exists_isCompact
  have ⟨hm, hc, hT, _⟩ := hu
  have hU : IsOpen u.interior := u.isOpen_compl_punctures
  have h1 : IsTransverseSection α (fun z => (u.map z).2) u.interior s Z :=
    ⟨fun z hz => (hs z hz).contMDiffAt (hU.mem_nhds hz), fun z hz =>
      (GaugeAnalysis.covector_apply _ _).trans (hk z hz), fun z => Set.ext_iff.1 hZ z, ht⟩
  have h2 : IsTransverseSection α (fun z => (u.map z).2) u.interior s' Z' :=
    ⟨fun z hz => (hs' z hz).contMDiffAt (hU.mem_nhds hz), fun z hz =>
      (GaugeAnalysis.covector_apply _ _).trans (hk' z hz), fun z => Set.ext_iff.1 hZ' z, ht'⟩
  obtain ⟨s₁, Z₁, h3, ⟨K₁, hKu₁, hK₁, hs₁⟩, hd⟩ := h1.exists_disjoint hα hU Z'
  have hZ₁ : ∑ z ∈ Z₁, zeroSign α (fun z => (u.map z).2) s₁ z =
      ∑ z ∈ Z, zeroSign α (fun z => (u.map z).2) s z := by
    refine h3.sum_eq hα hU h1 ((hK.union hL).union hK₁) (union_subset (union_subset hKu hLu) hKu₁)
      fun z hz => ?_
    have h4 := hs₁ z fun h => hz.2 (.inr h)
    refine ⟨h4, ?_⟩
    rw [h4, hψ z ⟨hz.1, fun h => hz.2 (.inl (.inl h))⟩]
    exact hLψ z ⟨hz.1, fun h => hz.2 (.inl (.inr h))⟩
  obtain ⟨n, e, hes, hinj⟩ := Manifold.exists_contMDiff_injective_mfderiv (I := 𝓡 3)
    (isCompact_univ (X := M))
  have hinj : ∀ x, Function.Injective (diffAt e x) := fun x => hinj x (mem_univ x)
  have key := h3.sum_add_sum_winding (k := fun p => -((σ p : ℤ) * (m p * w p))) hα hes hinj h2 hd
    fun p hp => ?_
  · rw [hZ₁, Finset.sum_neg_distrib] at key
    linarith
  have hnear := (he p hp).eventually_hasTurns hα (hu.frame_of_isEnd hp (he p hp))
    (hu'.frame_of_isEnd hp (he p hp)) (hw p hp) hes hinj
    (W := fun z => pairingMap α e (u.map z).2 (s₁ z) (s' z)) ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with r hr hr0
    refine (hasLogOn_of_hasTurns (w := fun z => pairingMap α e (u.map z).2 (s₁ z) (s' z)) hr0
      hr.2.1 hr.1 hr.2.2).congr fun ζ _ => ?_
    rw [neg_neg]
  · have hpK : p ∉ K ∪ K' ∪ K₁ := fun h => (union_subset (union_subset hKu hKu') hKu₁) h hp
    filter_upwards [((hK.union hK').union hK₁).isClosed.isOpen_compl.mem_nhds hpK,
      (u.punctures.finite_toSet.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds (by simp)]
      with z hz hz' hzp
    have hzU : z ∈ u.interior := fun h => hz' ⟨h, hzp⟩
    refine ⟨(contMDiffAt_pairing hα.1 hes (h3.smooth z hzU) (h2.smooth z hzU)).continuousAt, ?_⟩
    rw [hs₁ z fun h => hz (.inr h), hψ z ⟨hzU, fun h => hz (.inl (.inl h))⟩,
      hψ' z ⟨hzU, fun h => hz (.inl (.inr h))⟩]

end EmbeddedContact
