/-
Equivariant isotopies of tuples induce compactly supported isotopies of conjugacy classes.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Lift

/-!
# Descent of equivariant isotopies

An equivariant isotopy of the irreducible representations of a surface induces, along a class map,
a compactly supported isotopy of the manifold of classes.  With the transversality theorem for
tuples this gives isotopies of the classes to general position.

## Main results

* `Casson.HeegaardLift.IsClassMap.exists_isotopy_descend`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard
open Canon.CassonHeegaard.Transverse (Entries)

variable {g n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {q : ↥(surfaceRepresentations g) → N}

namespace IsClassMap

variable (hq : IsClassMap n q)
include hq

/-- A conjugation invariant smooth family of maps of the representations induces a smooth family
of maps of the classes. -/
theorem contMDiff_descend {f : ℝ → ↥(surfaceRepresentations g) → ↥(surfaceRepresentations g)}
    {η : ℝ → N → N} (hη : ∀ t x, η t (q x) = q (f t x)) {F : ℝ → Entries g → Entries g}
    (hF : ContDiff ℝ ∞ (uncurry F)) (hFf : ∀ t x, F t (entries x.1) = entries (f t x).1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × N => η p.1 p.2 := by
  rintro ⟨t₀, c₀⟩
  obtain ⟨x₀, rfl⟩ := hq.surjective c₀
  obtain ⟨OS, hOS, hxS, S, hS, hSx, hSq⟩ := hq.exists_section_through x₀
  obtain ⟨OQ, hOQ, hfO, Q, hQ, hQq⟩ := hq.exists_extension (f t₀ x₀)
  have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, Entries g) ∞
      (fun p : ℝ × N => F p.1 (S p.2)) {p | p.2 ∈ OS} :=
    hF.contMDiff.comp_contMDiffOn (f := fun p : ℝ × N => (p.1, S p.2))
      (contMDiff_fst.contMDiffOn.prodMk_space (hS.comp contMDiff_snd.contMDiffOn fun p hp => hp))
  let V : Set (ℝ × N) := {p | p.2 ∈ OS} ∩ (fun p : ℝ × N => F p.1 (S p.2)) ⁻¹' OQ
  have hV : IsOpen V :=
    hb.continuousOn.isOpen_inter_preimage (hOS.preimage continuous_snd) hOQ
  have hp₀ : (t₀, q x₀) ∈ V := ⟨hxS, by show F t₀ (S (q x₀)) ∈ OQ; rwa [hSx, hFf]⟩
  refine ((hQ.comp (hb.mono inter_subset_left) fun p hp => hp.2).contMDiffAt
    (hV.mem_nhds hp₀)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hp₀] with p hp
  obtain ⟨x, hx, hxe⟩ := hSq p.2 hp.1
  have hFx : F p.1 (S p.2) = entries (f p.1 x).1 := by rw [← hxe, hFf]
  show η p.1 p.2 = Q (F p.1 (S p.2))
  rw [hFx, hQq _ (hFx ▸ hp.2), ← hx, hη]

/-- An equivariant isotopy of the representations induces a compactly supported isotopy of the
classes. -/
theorem exists_isotopy_descend {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsEquivariantIsotopy Φ) :
    ∃ ψ : ℝ → N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ ∧
      ∀ t, ∀ x : ↥(surfaceRepresentations g),
        ψ t (q x) = q ⟨Φ t x.1, (hΦ.bijOn t).mapsTo x.2⟩ := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
  obtain ⟨C, hCs, hC, hfix⟩ := hΦ.compactSupport
  have hex : ∀ t, ∀ y : ↥(surfaceRepresentations g),
      ∃ x : ↥(surfaceRepresentations g), Φ t x.1 = y.1 := fun t y => by
    obtain ⟨x, hx, hxy⟩ := (hΦ.bijOn t).surjOn y.2
    exact ⟨⟨x, hx⟩, hxy⟩
  choose inv hinv using hex
  let f : ℝ → ↥(surfaceRepresentations g) → ↥(surfaceRepresentations g) :=
    fun t x => ⟨Φ t x.1, (hΦ.bijOn t).mapsTo x.2⟩
  have hf : ∀ t x y, q x = q y → q (f t x) = q (f t y) := fun t x y h => by
    obtain ⟨k, hk⟩ := (hq.eq_iff x y).1 h
    refine (hq.eq_iff _ _).2 ⟨k, ?_⟩
    show conjugate k (Φ t x.1) = Φ t y.1
    rw [← hΦ.map_conjugate t x.1 x.2 k, hk]
  have hi : ∀ t x y, q x = q y → q (inv t x) = q (inv t y) := fun t x y h => by
    obtain ⟨k, hk⟩ := (hq.eq_iff x y).1 h
    refine (hq.eq_iff _ _).2 ⟨k, (hΦ.bijOn t).injOn (CassonHeegaard.conjugate_mem (inv t x).2 k)
      (inv t y).2 ?_⟩
    rw [hΦ.map_conjugate t _ (inv t x).2 k, hinv, hinv, hk]
  choose sec hsec using hq.surjective
  let η : ℝ → N → N := fun t c => q (f t (sec c))
  let θ : ℝ → N → N := fun t c => q (inv t (sec c))
  have hη : ∀ t x, η t (q x) = q (f t x) := fun t x => hf t _ _ (hsec _)
  have hθ : ∀ t x, θ t (q x) = q (inv t x) := fun t x => hi t _ _ (hsec _)
  have hηs := hq.contMDiff_descend hη hF fun t x => (hFG t x.1 x.2).1
  have hθs := hq.contMDiff_descend hθ hG fun t x => by
    have h := (hFG t (inv t x).1 (inv t x).2).2
    rwa [hinv] at h
  have hfi : ∀ t x, f t (inv t x) = x := fun t x => Subtype.ext (hinv t x)
  have hif : ∀ t x, inv t (f t x) = x := fun t x =>
    Subtype.ext ((hΦ.bijOn t).injOn (inv t (f t x)).2 x.2 (hinv t (f t x)))
  have hl : ∀ t c, θ t (η t c) = c := fun t c => by
    obtain ⟨x, rfl⟩ := hq.surjective c
    rw [hη, hθ, hif]
  have hr : ∀ t c, η t (θ t c) = c := fun t c => by
    obtain ⟨x, rfl⟩ := hq.surjective c
    rw [hθ, hη, hfi]
  let ψ : ℝ → N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N := fun t =>
    { toFun := η t
      invFun := θ t
      left_inv := hl t
      right_inv := hr t
      contMDiff_toFun := hηs.comp (f := fun c : N => (t, c)) (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hθs.comp (f := fun c : N => (t, c))
        (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨ψ, ⟨hηs, Diffeomorph.ext fun c => ?_, q '' (Subtype.val ⁻¹' C), ?_, fun t c hc => ?_⟩,
    hη⟩
  · obtain ⟨x, rfl⟩ := hq.surjective c
    show η 0 (q x) = q x
    rw [hη]
    exact congrArg q (Subtype.ext (hΦ.zero x.1 x.2))
  · refine IsCompact.image ?_ hq.continuous
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hCs]
    exact hC
  · obtain ⟨x, rfl⟩ := hq.surjective c
    show η t (q x) = q x
    rw [hη]
    exact congrArg q (Subtype.ext (hfix t x.1 x.2 fun h => hc ⟨x, h, rfl⟩))

end IsClassMap

end Casson.HeegaardLift

end
