/-
The relative first Chern number of a curve does not depend on the section that defines it.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Ends
import Canon.Lemmas.EmbeddedContact.ZeroCount.Move

/-!
# Uniqueness of the relative first Chern number

The relative first Chern number of a curve is the signed number of zeros of a section of the contact
planes that is the framing field near the punctures.  The framing field has no zeros there, as the
curve is near its orbits, so any two such sections have the same signed number of zeros.

## Main results

* `EmbeddedContact.IsFramedSurface.exists_isCompact`: outside a compact set the framing field has no
  zeros along the curve.
* `EmbeddedContact.HasRelativeChernNumber.eq`: the relative first Chern number is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M}

/-- A vector field has no zeros near a point where it is continuous and not zero. -/
theorem eventually_field_ne_zero {y : M}
    (h : ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y) (h0 : ψ y ≠ 0) :
    ∀ᶠ x in 𝓝 y, ψ x ≠ 0 := by
  have h1 := ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3)) _).1 h).2
  have h2 : ContinuousAt (fun x => tangentCoordChange (𝓡 3) x y x (ψ x)) y := h1
  refine (h2.eventually_ne (y := 0) ?_).mono fun x hx hx0 => hx ?_
  · exact fun h3 => h0 ((tangentCoordChange_self (I := 𝓡 3) (v := (show EuclideanSpace ℝ (Fin 3)
      from ψ y)) (mem_extChartAt_source y)).symm.trans h3)
  · rw [hx0]
    exact map_zero _

/-- Outside a compact set of the punctured surface the framing field has no zeros along a framed
surface. -/
theorem IsFramedSurface.exists_isCompact [T2Space M] (h : IsFramedSurface α ψ u) :
    ∃ K ⊆ u.interior, IsCompact K ∧ ∀ z ∈ u.interior \ K, ψ (u.map z).2 ≠ 0 := by
  obtain ⟨-, hc, hT, -, hp⟩ := h
  have h1 : ∀ p ∈ u.punctures, ∃ O : Set u.Domain, IsOpen O ∧ p ∈ O ∧
      ∀ z ∈ O, z ≠ p → ψ (u.map z).2 ≠ 0 := fun p hpu => by
    obtain ⟨σ, C, m, he, hf, hψ⟩ := hp p hpu
    have hV : {x | ψ x ≠ 0} ∈ 𝓝ˢ C :=
      mem_nhdsSet_iff_forall.2 fun y hy => eventually_field_ne_zero (hψ y hy) (hf y hy).2
    obtain ⟨V, hVo, hCV, hVψ⟩ := mem_nhdsSet_iff_exists.1 hV
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 ((he.eventually_mem hVo hCV).mono
      fun z hz hzp => hVψ (hz hzp))
    exact ⟨O, hOo, hpO, hO⟩
  choose! O hO hpO hOψ using h1
  refine ⟨(⋃ p ∈ u.punctures, O p)ᶜ, fun z hz hzp => hz (mem_biUnion hzp (hpO z hzp)),
    (isOpen_biUnion hO).isClosed_compl.isCompact, fun z hz => ?_⟩
  obtain ⟨p, hpu, hzO⟩ := mem_iUnion₂.1 (not_not.1 hz.2)
  exact hOψ p hpu z hzO fun e => hz.1 (e ▸ hpu)

/-- **The relative first Chern number** of a curve is unique: it does not depend on the section
whose zeros are counted. -/
theorem HasRelativeChernNumber.eq [T2Space M] (hα : Manifold3.IsContactForm o α) {c c' : ℤ}
    (h : HasRelativeChernNumber α ψ u c) (h' : HasRelativeChernNumber α ψ u c') : c = c' := by
  obtain ⟨hu, s, K, hK, hKu, hs, hk, hψ, Z, hZ, ht, rfl⟩ := h
  obtain ⟨-, s', K', hK', hKu', hs', hk', hψ', Z', hZ', ht', rfl⟩ := h'
  obtain ⟨L, hLu, hL, hLψ⟩ := hu.exists_isCompact
  obtain ⟨hm, hc, hT, -⟩ := hu
  have hU : IsOpen u.interior := u.isOpen_compl_punctures
  have h1 : IsTransverseSection α (fun z => (u.map z).2) u.interior s Z :=
    ⟨fun z hz => (hs z hz).contMDiffAt (hU.mem_nhds hz), fun z hz =>
      (GaugeAnalysis.covector_apply _ _).trans (hk z hz), fun z => Set.ext_iff.1 hZ z, ht⟩
  have h2 : IsTransverseSection α (fun z => (u.map z).2) u.interior s' Z' :=
    ⟨fun z hz => (hs' z hz).contMDiffAt (hU.mem_nhds hz), fun z hz =>
      (GaugeAnalysis.covector_apply _ _).trans (hk' z hz), fun z => Set.ext_iff.1 hZ' z, ht'⟩
  refine h1.sum_eq hα hU h2 ((hK.union hK').union hL) (union_subset (union_subset hKu hKu') hLu)
    fun z hz => ?_
  have h3 := hψ z ⟨hz.1, fun h => hz.2 (.inl (.inl h))⟩
  refine ⟨h3.trans (hψ' z ⟨hz.1, fun h => hz.2 (.inl (.inr h))⟩).symm, ?_⟩
  rw [h3]
  exact hLψ z ⟨hz.1, fun h => hz.2 (.inr h)⟩

end EmbeddedContact

end
