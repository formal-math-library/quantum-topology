/-
Relative intersection numbers by representatives in `[-1, 1] × M`.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.Symmetry
import Canon.Lemmas.EmbeddedContact.Representative.Collar
import Canon.Lemmas.EmbeddedContact.Representative.Existence
import Canon.Lemmas.EmbeddedContact.Representative.Slices
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Invariance
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GlobalFrames
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure

/-!
# The relative intersection number by representatives

Hutchings (*An index inequality for embedded pseudoholomorphic curves in symplectizations*, §2)
defines the relative intersection number `Q_τ(Z, Z')` of two relative classes by transverse
representatives `S` and `S'` in `[-1, 1] × M`, as `#(S ∩ S') - l_τ(S, S')`.  The library pushes one
of two surfaces in `ℝ × M` off the orbits along the trivialisation `τ`.  Both give the same number.

## Main results

* `EmbeddedContact.IsRepresentative.hasRelativeIntersection_iff`: any two representatives give the
  relative intersection number.
* `EmbeddedContact.hasRelativeIntersection_iff_exists_isRepresentative`: the definition of the
  source and that of the library agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u v S S' : Parametrisation M} {l q : ℤ}

/-- The heights of the levels of a stretched surface. -/
theorem tendsto_one_sub_tanh {T : ℝ} (hT : 0 < T) :
    Tendsto (fun x : ℝ => 1 - Real.tanh (T * x)) atTop (𝓝[>] 0) := by
  have h1 : Tendsto Real.tanh atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun x =>
      (Real.tanh_lt_one x).trans hc⟩
    filter_upwards [eventually_gt_atTop (Real.artanh (max c 0))] with x hx
    have h2 : max c 0 ∈ Ioo (-1 : ℝ) 1 := ⟨by simp, by simp [hc]⟩
    rw [← Real.artanh_tanh x,
      Real.artanh_lt_artanh_iff h2 ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩] at hx
    exact (le_max_left c 0).trans_lt hx
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => sub_pos.2 (Real.tanh_lt_one _)⟩
  simpa using (h1.comp (tendsto_id.const_mul_atTop hT)).const_sub 1

/-- A surface that represents the class of a framed one is framed when it is stretched, and it has
the same ends and the same class. -/
theorem IsRepresentative.stretch [T2Space M]
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (h : IsRepresentative α u S) :
    IsFramedSurface α ψ S.stretch ∧ ∃ P N : Set M →₀ ℕ, u.HasEnds α P N ∧
      S.stretch.HasEnds α P N ∧ HasSameClass (⋃ C ∈ P.support ∪ N.support, C) u S.stretch := by
  obtain ⟨hS, P, N, hPN, ⟨σ, C, m, hr, hP, hN⟩, hc⟩ := h
  have h1 : S.stretch.HasEnds α P N := ⟨σ, C, m, fun p hp => (hr p hp).isEnd_stretch hS, hP, hN⟩
  exact ⟨hS.isFramedSurface_stretch fun p hp σ C m h2 => ⟨(hu.isFrameOn hPN (Finsupp.support_add
    (Parametrisation.HasEnds.mem_support h1 hp (h2.isEnd_stretch hS)))).2.1,
      fun y _ => hψ.continuous.continuousAt⟩, P, N, hPN, h1, hc⟩

/-- **The relative intersection number by representatives.**  Let `M` be a closed three-manifold
with a contact form, and let the section `ψ` of the tangent bundle give a trivialisation `τ` of the
contact planes over the orbits at the ends of the surfaces `u` and `v`.  If `S` and `S'` in
`[-1, 1] × M` represent the classes of `u` and `v`, have transverse common points inside and
disjoint braids near their boundaries, then the relative intersection number of `u` and `v` is the
number of these points, with signs, less the linking number of the boundaries:
`Q_τ(u, v) = #(S ∩ S') - l_τ(S, S')`. -/
theorem IsRepresentative.hasRelativeIntersection_iff [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) (hS : IsRepresentative α u S)
    (hS' : IsRepresentative α v S')
    (ht : TransverseOn α S.map S'.map (S.interior ×ˢ S'.interior)) (hl : HasLinking α ψ S S' l) :
    HasRelativeIntersection α ψ u v q ↔
      q = intersectionCount α S.map S'.map (S.interior ×ˢ S'.interior) - l := by
  obtain ⟨e, he⟩ := FloerAnalysis.SpinClass.exists_isLocalFrameOn_univ o
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  have hs {u v : Parametrisation M} : HasRelativeIntersection α ψ u v q ↔
      HasRelativeIntersection α ψ v u q :=
    ⟨fun h => h.symm hα hJ he hψ, fun h => h.symm hα hJ he hψ⟩
  obtain ⟨h1, P, N, h2, h3, h4⟩ := hS.stretch hψ hu
  obtain ⟨h1', P', N', h2', h3', h4'⟩ := hS'.stretch hψ hv
  obtain ⟨σ, C, m, σ', C', m', k, hr, hr', hk, rfl⟩ := hl
  rw [hasRelativeIntersection_congr hα hJ he hψ hu h1 h2 h3 h4, hs,
    hasRelativeIntersection_congr hα hJ he hψ hv h1' h2' h3' h4', hs,
    hasRelativeIntersection_iff_of_isBraidEnd hα he hψ h1 h1'
      (fun p hp => (hr p hp).isEnd_stretch hS.1)
      (fun p hp => (hr' p hp).isEnd_stretch hS'.1) (l := k) ?_
      (hS.1.transverseOn_stretch hS'.1 ht)]
  · rw [← hS.1.intersectionCount_stretch hS'.1]
    exact Iff.rfl
  · intro p hp p' hp' hσ hC
    obtain ⟨γ, T, Ψ, hγ, hΨ, A, hA, A', hA', h⟩ := hk p hp p' hp' hσ hC
    have h0 := hr p hp
    have h0' := hr' p' hp'
    rw [← hγ] at h0
    rw [← hC, ← hγ, ← hσ] at h0'
    obtain ⟨x₀, R, g, hg, hRg⟩ := h0.exists_isBraidEnd hα hΨ.toIsOrbitTube hΨ.isReebOrbit hS.1
    obtain ⟨x₁, R', g', hg', hRg'⟩ := h0'.exists_isBraidEnd hα hΨ.toIsOrbitTube hΨ.isReebOrbit hS'.1
    refine ⟨γ, T, Ψ, x₀, x₁, R, R', g, g', hΨ, hg, hg', ?_⟩
    obtain ⟨ρ, N₀, κ, η, hc⟩ := hΨ.exists_isTubeChart hΨ.isReebOrbit
    exact hasLinkingNumber_of_isSlice (S := S) (S' := S') hc
      (tendsto_one_sub_tanh hΨ.isReebOrbit.1) hg.isEndCover hg.tendsto
      (fun b hb => by rw [sub_sub_cancel, hRg b hb]) hg'.isEndCover hg'.tendsto
      (fun b hb => by rw [sub_sub_cancel, hRg' b hb]) hA hA' (h ρ hc.pos)

/-- **Hutchings' definition of the relative intersection number**: for two surfaces `u` and `v` in
`ℝ × M` it is `#(S ∩ S') - l_τ(S, S')` for some representatives `S` and `S'` in `[-1, 1] × M` of
their classes, with transverse common points inside and disjoint braids near their boundaries. -/
theorem hasRelativeIntersection_iff_exists_isRepresentative [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    HasRelativeIntersection α ψ u v q ↔ ∃ (S S' : Parametrisation M) (l : ℤ),
      IsRepresentative α u S ∧ IsRepresentative α v S' ∧
      TransverseOn α S.map S'.map (S.interior ×ˢ S'.interior) ∧ HasLinking α ψ S S' l ∧
      q = intersectionCount α S.map S'.map (S.interior ×ˢ S'.interior) - l := by
  refine ⟨fun h => ?_, fun ⟨S, S', l, hS, hS', ht, hl, hq⟩ =>
    (hS.hasRelativeIntersection_iff hα hψ hu hv hS' ht hl).2 hq⟩
  obtain ⟨P, hP, -⟩ := h.exists_isMotion hα
  obtain ⟨S, S', l, hS, hS', ht, hl⟩ := exists_isRepresentative hα hP hu hv
  exact ⟨S, S', l, hS, hS', ht, hl, (hS.hasRelativeIntersection_iff hα hψ hu hv hS' ht hl).1 h⟩

end EmbeddedContact
