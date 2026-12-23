/-
Closed connected four-manifolds are decomposed into traces of framed links.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandExists
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEndLevel
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEndModel
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.LowModel
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.MiddleBoxes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.ModelBand
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SphereLinkClass
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TraceClass
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.LowerPresentation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.LevelSlice
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseExistence

/-!
# Morse decomposition of a closed four-manifold

A handle order cuts a closed connected four-manifold at the levels below and above the handles of
index two into two low parts and a band.  Each low part, completed by the handles of the dotted
model, is a ball, and the band consists of handles, so the class of the manifold is a combination
of traces of framed links with result the sphere.

## Main results

* `BordismPresentation.Signature.mk_mem_of_traceClasses`: the decomposition.
* `BordismPresentation.Signature.exists_forall_mk_mem_sup_zmultiples`: the twist classes and one
  class generate.
-/

open scoped Manifold ContDiff
open Set Function
open Canon hiding ClosedOrientedManifold
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

variable {C : AddSubgroup (BordismGroup 4)}
  (hC : ∀ {N : ClosedOrientedManifold 3} [Nonempty N.carrier] {ι : Type}
    {τ : ι → Circle × ℂ → (ClosedOrientedManifold.sphere 3).carrier}
    {σ : ι → Circle × ℂ → N.carrier}
    {ψ : (ClosedOrientedManifold.sphere 3).carrier → N.carrier}
    (g : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation τ σ ψ)
    (e : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (ClosedOrientedManifold.sphere 3).carrier)
    (he : N.orientation.Preserves (ClosedOrientedManifold.sphere 3).orientation e),
    ((Filling.traceFilling g).map e he).delta Filling.ball ∈ C)

include hC in
/-- The part below the lower level differs from traces over that level by the classes of traces. -/
theorem delta_sublevel_mem
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    [IsManifold (𝓡 4) ∞ X] [CompactSpace X] {f : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → X → X} {a b : ℝ} (h : IsHandleOrder f V φ a b) {o : Manifold.Orientation (𝓡 4) X}
    {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] {κ : Y.carrier → X}
    (hr : range κ = f ⁻¹' {a})
    (hA : IsFlowEnd φ V o (sublevelOrbits f φ a) {x | f x ≤ a} κ)
    {F : SpatialFramedLink} {T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → Y.carrier} {s : Fin F.numComponents → ℝ × ℂ → Y.carrier}
    (hg : F.toLink.IsSurgeryGluing Y.toOther.orientation T ψ s)
    {σ : Fin F.numComponents → Circle × ℂ → Y.carrier}
    (g : IsFramedSurgeryGluing (ClosedOrientedManifold.sphere 3).toOther.orientation
      Y.toOther.orientation (sphereTube T) σ ψ) :
    hA.filling.delta (Filling.traceFilling g) ∈ C := by
  have : Nonempty (ClosedOrientedManifold.sphere 3).carrier := ⟨SphereThree.northPole⟩
  obtain ⟨k, K, κ', hA', hlow, -, ⟨e⟩⟩ := exists_model_iso h hr hA
  obtain ⟨n, c, hband⟩ := exists_isFlowBand_model hA' hlow
  obtain ⟨τ, σ', ψ', g₁, ⟨e'⟩⟩ := hband.exists_iso hA' (isFlowEnd_model k)
  obtain ⟨e''⟩ := nonempty_iso_model k
  obtain ⟨G, T', ψ'', s', σ'', g', hT', hg', hδ⟩ := Filling.exists_traceFilling_extend hg g g₁
  rw [Filling.delta_congr_left e, ← hδ, Filling.delta_congr_left e',
    Filling.delta_congr_left e'', Filling.delta_symm]
  refine C.neg_mem ?_
  rw [← Filling.delta_congr_left (Filling.mapReflIso (Filling.traceFilling g'))]
  exact hC g' _ _

include hC in
/-- **Morse decomposition**: the classes of traces with result the sphere contain those of the
closed connected four-manifolds. -/
theorem mk_mem_of_traceClasses
    (M : ClosedOrientedManifold 4) [ConnectedSpace M.carrier] : BordismGroup.mk M ∈ C := by
  obtain ⟨f, V₀, φ₀, a, b, h₀⟩ := exists_isHandleOrder M.carrier
  obtain ⟨V, φ, h, -, hdesc⟩ :=
    h₀.exists_descendsOff isClosed_empty (Z := ∅) ⟨∅, countable_empty, by simp, empty_subset _⟩
  set o := M.orientation.toOther
  have hne : ∀ c ∈ Icc a b, (f ⁻¹' {c}).Nonempty := fun c hc => by
    obtain ⟨p, hp, -⟩ := h.existsUnique_source
    obtain ⟨q, hq, -⟩ := h.existsUnique_sink
    obtain ⟨x, hx⟩ := intermediate_value_univ p q h.isMorse.1.continuous
      ⟨(h.index_low p 0 hp zero_le_one).le.trans hc.1,
        hc.2.trans (h.index_high q 4 hq (by norm_num)).le⟩
    exact ⟨x, hx⟩
  obtain ⟨N, κ, hκ, hκe, hκr⟩ := h.exists_levelSlices o a (.inl rfl)
  obtain ⟨N', κ', hκ', hκe', hκr'⟩ := h.exists_levelSlices o b (.inr rfl)
  set Y := ClosedOrientedManifold.ofOther N
  set Y' := ClosedOrientedManifold.ofOther N'
  have : Nonempty Y.carrier := let ⟨x, hx⟩ := hne a ⟨le_rfl, h.lt.le⟩; ⟨(hκr.superset hx).choose⟩
  have : Nonempty Y'.carrier :=
    let ⟨x, hx⟩ := hne b ⟨h.lt.le, le_rfl⟩; ⟨(hκr'.superset hx).choose⟩
  have hA := isFlowEnd_sublevel (Y := Y) (o := M.orientation) h.isMorse.1 h.isGradientLike h.isFlow
    (fun p hp => h.ne_low hp) hκ hκe.injective hκr
  have hA' := isFlowEnd_sublevel (Y := Y') (o := M.orientation) h.isMorse.1 h.isGradientLike
    h.isFlow (fun p hp => h.ne_high hp) hκ' hκe'.injective hκr'
  have hB := isFlowEnd_superlevel (Y := Y') (o := M.orientation) h.isMorse.1 h.isGradientLike
    h.isFlow (fun p hp => h.ne_high hp) hκ' hκe'.injective hκr'
  obtain ⟨n, c, hband⟩ := exists_middle_boxes (Y := Y) (Y' := Y') h o hdesc hκr hκr'
  obtain ⟨τ, σ₁, ψ₁, g₁, ⟨e⟩⟩ := hband.exists_iso hA hA'
  obtain ⟨U, -, -, U', -, T₀, ψ, s₀, hT₀, hg₀⟩ := h.exists_unlink_presentation hκ hκe hκr
  obtain ⟨T, s, hT, hg, g⟩ := Filling.exists_framedSurgeryGluing (M := Y) hT₀ hg₀
  obtain ⟨G, T₁, ψ', s₁, σ₁', g', hT₁, hg₁, hδ⟩ := Filling.exists_traceFilling_extend hg g g₁
  rw [← delta_filling_eq_mk h.isMorse.1.continuous h.isFlow hκr' hA' rfl hB rfl,
    ← Filling.delta_add hA'.filling (Filling.traceFilling g') hB.filling,
    ← Filling.delta_congr_left e, hδ,
    Filling.delta_symm hB.filling (Filling.traceFilling g')]
  refine C.add_mem (delta_sublevel_mem hC h hκr hA hg g)
    (C.neg_mem (delta_sublevel_mem hC h.neg ?_ hB hg₁ g'))
  rw [hκr']
  ext x
  simp

/-- **Closed connected four-manifolds are generated** by the twist classes and one class. -/
theorem exists_forall_mk_mem_sup_zmultiples :
    ∃ e₁ : BordismGroup 4, ∀ M : ClosedOrientedManifold 4, ConnectedSpace M.carrier →
      BordismGroup.mk M ∈ Filling.twistClasses ⊔ AddSubgroup.zmultiples e₁ := by
  obtain ⟨e₁, he₁⟩ := exists_delta_traceFilling_map_mem_sup_zmultiples
  exact ⟨e₁, fun M _ => mk_mem_of_traceClasses he₁ M⟩

end BordismPresentation.Signature

end
