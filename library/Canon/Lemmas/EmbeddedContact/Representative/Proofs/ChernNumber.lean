/-
Relative first Chern numbers by representatives in `[-1, 1] × M`.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.EmbeddedContact.Representative.Proofs.Formula
import Canon.Lemmas.EmbeddedContact.SurfaceClass.ChernNumber

/-!
# The relative first Chern number by representatives

Hutchings (*An index inequality for embedded pseudoholomorphic curves in symplectizations*, §2)
defines the relative first Chern number `c_τ(Z)` of a relative class `Z` by a compact surface `S`
that represents `Z`, as the number of zeros of a section of the contact planes along `S` that is
non-vanishing and constant with respect to the trivialisation `τ` on the boundary.  The library
takes sections along the surfaces in `ℝ × M` themselves.  Both give the same number.

## Main definitions

* `EmbeddedContact.IsAdaptedSection`: a section with transverse zeros along a compact surface, which
  is constant with respect to the trivialisation on the boundary.

## Main results

* `EmbeddedContact.IsRepresentative.hasRelativeChernNumber_iff`: any representative and any section
  of this kind give the relative first Chern number.
* `EmbeddedContact.hasRelativeChernNumber_iff_exists_isRepresentative`: the definition of the source
  and that of the library agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3
open BorderedFloer.Strips.Adjunction (HasOrder)

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u S : Parametrisation M} {s : S.Domain → EuclideanSpace ℝ (Fin 3)} {c : ℤ}

variable (α J ψ S s) in
/-- The map `s` is a smooth section of the contact planes along the compact surface `S`, with
transverse zeros, that is non-vanishing and constant on the boundary with respect to the
trivialisation given by `ψ`: near each boundary circle it has no zero, and its winding number in the
frame `(ψ, J ψ)` along the circle is zero. -/
structure IsAdaptedSection : Prop where
  /-- The section is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
    (fun z => (⟨(S.map z).2, s z⟩ : TangentBundle (𝓡 3) M)) S.interior
  /-- Its values lie in the contact planes. -/
  apply_eq_zero : ∀ z ∈ S.interior, α (S.map z).2 (fun _ => s z) = 0
  /-- Its zeros are transverse. -/
  zeroSign_ne_zero : ∀ z ∈ S.interior, s z = 0 → zeroSign α (fun z => (S.map z).2) s z ≠ 0
  /-- It does not turn in the frame along the boundary. -/
  hasOrder : ∀ p ∈ S.punctures, HasOrder (fun ζ => frameCoord α J ψ
    (S.map ((chartAt ℂ p).symm ζ)).2 (s ((chartAt ℂ p).symm ζ))) (chartAt ℂ p p) 0

/-- A section with transverse zeros that is constant on the boundary has finitely many zeros. -/
theorem IsAdaptedSection.finite_zeros (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hS : IsBoundedSurface α S) (h : IsAdaptedSection α J ψ S s) :
    {z ∈ S.interior | s z = 0}.Finite := by
  have : CompactSpace S.Domain := hS.compactSpace
  have : T2Space S.Domain := hS.t2Space
  by_contra hinf
  obtain ⟨z, hz⟩ := Set.Infinite.exists_accPt_principal hinf
  refine accPt_iff_frequently_nhdsNE.1 hz ?_
  by_cases hzS : z ∈ S.interior
  · have hs : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun z => (⟨(S.map z).2, s z⟩ : TangentBundle (𝓡 3) M)) z' :=
      (S.isOpen_interior.eventually_mem hzS).mono fun z' hz' =>
        h.contMDiffOn.contMDiffAt (S.isOpen_interior.mem_nhds hz')
    by_cases h0 : s z = 0
    · exact (eventually_ne_zero_of_zeroSign_ne_zero hα hJ hs h0 (h.zeroSign_ne_zero z hzS h0)).mono
        fun z' h1 h2 => h1 h2.2
    · exact nhdsWithin_le_nhds ((eventually_ne_zero (f := fun z => (S.map z).2)
        hs.self_of_nhds.continuousAt h0).mono fun z' h1 h2 => h1 h2.2)
  · have h1 := (tendsto_chartAt z).eventually (h.hasOrder z (not_not.1 hzS)).eventually_ne_zero
    filter_upwards [h1, nhdsWithin_le_nhds ((chartAt ℂ z).open_source.mem_nhds
      (mem_chart_source ℂ z))] with z' h2 h3 h4
    rw [(chartAt ℂ z).left_inv h3, h4.2, frameCoord_eq] at h2
    exact h2 (map_zero _)

/-- **The relative first Chern number by representatives.**  Let `M` be a closed three-manifold with
a contact form, and let the section `ψ` of the contact planes give a trivialisation `τ` of them over
the orbits at the ends of the surface `u`.  If the compact surface `S` in `[-1, 1] × M` represents
the class of `u`, then the relative first Chern number of `u` is the number of the zeros, counted
with signs, of any section of the contact planes along `S` that has transverse zeros and is constant
with respect to `τ` on the boundary. -/
theorem IsRepresentative.hasRelativeChernNumber_iff [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : IsFramedSurface α ψ u) (hS : IsRepresentative α u S)
    (hs : IsAdaptedSection α J ψ S s) :
    HasRelativeChernNumber α ψ u c ↔
      c = ∑ᶠ z ∈ {z ∈ S.interior | s z = 0}, zeroSign α (fun z => (S.map z).2) s z := by
  classical
  obtain ⟨e, he⟩ := FloerAnalysis.SpinClass.exists_isLocalFrameOn_univ o
  obtain ⟨h1, P, N, h2, h3, h4⟩ := hS.stretch hψ hu
  obtain ⟨a, ha⟩ := exists_hasRelativeChernNumber hα hψ hψα hu
  obtain ⟨b, hb⟩ := exists_hasRelativeChernNumber hα hψ hψα h1
  have hab : a = b := by
    refine h4.relativeChernNumber_eq hα he (fun C hC => ?_) h2 h3 Subset.rfl ha hb
    obtain ⟨σ, C', k, hk, rfl, rfl⟩ := h2
    obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem_support_union hC
    obtain ⟨-, γ, T, -, hγ, hC, -⟩ := hk p hp
    exact ⟨γ, T, hγ, hC⟩
  have : T2Space S.Domain := hS.1.t2Space
  have hfin := hs.finite_zeros hα hJ hS.1
  have hZ {z : S.Domain} (hz : z ∈ hfin.toFinset) : z ∉ S.punctures := (hfin.mem_toFinset.1 hz).1
  let n : S.Domain → ℤ := fun z =>
    if z ∈ S.punctures then 0 else zeroSign α (fun z => (S.map z).2) s z
  have hn (z : S.Domain) (hz : z ∈ hfin.toFinset) :
      HasSectionOrder α J (fun z => (S.map z).2) s z (n z) := by
    have hz' := hfin.mem_toFinset.1 hz
    rw [show n z = _ from if_neg (hZ hz)]
    exact hasSectionOrder_zeroSign hα hJ ((S.isOpen_interior.eventually_mem hz'.1).mono
      fun z' h => hs.contMDiffOn.contMDiffAt (S.isOpen_interior.mem_nhds h)) hz'.2
        (hs.zeroSign_ne_zero z hz'.1 hz'.2)
  have hn' (p : S.Domain) (hp : p ∈ S.punctures) : HasOrder (fun ζ => frameCoord α J ψ
      (S.map ((chartAt ℂ p).symm ζ)).2 (s ((chartAt ℂ p).symm ζ))) (chartAt ℂ p p) (n p) := by
    rw [show n p = 0 from if_pos hp]
    exact hs.hasOrder p hp
  have hbs : b = ∑ᶠ z ∈ {z ∈ S.interior | s z = 0}, zeroSign α (fun z => (S.map z).2) s z := by
    refine (hb.eq_sum hα hJ (fun z hz => hZ hz) (hs.contMDiffOn.continuousOn.mono sdiff_subset)
      hs.apply_eq_zero (fun z hz h0 => hz.2 (hfin.mem_toFinset.2 ⟨hz.1, h0⟩)) hn hn').trans
        ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun z hz => if_neg (hZ hz))
          (Finset.sum_eq_zero fun p hp => if_pos hp)).trans ((add_zero _).trans ?_))
    exact (finsum_mem_eq_finite_toFinset_sum _ hfin).symm
  exact ⟨fun h => (h.unique hα hJ ha).trans (hab.trans hbs), fun h => h ▸ hbs ▸ hab ▸ ha⟩

/-- **Hutchings' definition of the relative first Chern number**: for a surface `u` in `ℝ × M` it is
the number of the zeros, with signs, of some section of the contact planes along a compact surface
in `[-1, 1] × M` that represents the class of `u`; the section has transverse zeros and is constant
with respect to the trivialisation on the boundary. -/
theorem hasRelativeChernNumber_iff_exists_isRepresentative [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : IsFramedSurface α ψ u) :
    HasRelativeChernNumber α ψ u c ↔
      ∃ (S : Parametrisation M) (s : S.Domain → EuclideanSpace ℝ (Fin 3)),
        IsRepresentative α u S ∧ IsAdaptedSection α J ψ S s ∧
          c = ∑ᶠ z ∈ {z ∈ S.interior | s z = 0}, zeroSign α (fun z => (S.map z).2) s z := by
  refine ⟨fun h => ?_, fun ⟨S, s, hS, hs, h⟩ =>
    (hS.hasRelativeChernNumber_iff hα hJ hψ hψα hu hs).2 h⟩
  obtain ⟨e, he⟩ := FloerAnalysis.SpinClass.exists_isLocalFrameOn_univ o
  obtain ⟨q, hq⟩ := exists_hasRelativeIntersection hα he hψ hu hu
  obtain ⟨P, hP, -⟩ := hq.exists_isMotion hα
  obtain ⟨S, -, -, hS, -⟩ := exists_isRepresentative hα hP hu hu
  obtain ⟨h1, -⟩ := hS.stretch hψ hu
  obtain ⟨b, -, s, K, hK, hKi, hs, hsα, hsψ, Z, hZ, hsZ, -⟩ :=
    exists_hasRelativeChernNumber hα hψ hψα h1
  have hT : T2Space S.Domain := hS.1.t2Space
  have : T2Space S.stretch.Domain := hT
  have h2 : IsAdaptedSection α J ψ S s := by
    refine ⟨hs, hsα, fun z hz h0 => hsZ z ?_, fun p hp => ?_⟩
    · exact Finset.mem_coe.1 (hZ ▸ (⟨hz, h0⟩ : z ∈ {z ∈ S.stretch.interior | s z = 0}))
    · have hcof (A : Finset S.Domain) : ∀ᶠ z in 𝓝[≠] p, z ∉ A :=
        nhdsNE_le_cofinite p A.finite_toSet.compl_mem_cofinite
      have hout : ∀ᶠ z in 𝓝[≠] p, z ∉ K :=
        nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKi h hp)
      have h3 : ∀ᶠ z in 𝓝[≠] p, (α (S.map z).2 (fun _ => s z) = 0 ∧ s z ≠ 0) ∧
          s z = ψ (S.map z).2 := by
        filter_upwards [hcof S.punctures, hcof Z, hout] with z h1 h2 h3
        exact ⟨⟨hsα z h1, fun h => h2 (Finset.mem_coe.1
          (hZ ▸ (⟨h1, h⟩ : z ∈ {z ∈ S.stretch.interior | s z = 0})))⟩, hsψ z ⟨h1, h3⟩⟩
      refine (hasOrder_sectionRatio_self (f := fun z => (S.map z).2) hα hJ
        (h3.mono fun _ h => h.1)).congr ((tendsto_chartAt_symm p).eventually
          (p := fun z => frameCoord α J ψ (S.map z).2 (s z) =
            sectionRatio α J (fun z => (S.map z).2) s s z) (h3.mono fun z h => ?_))
      exact (frameCoord_eq ..).trans (congrArg (fun v => planeCoord (E := EuclideanSpace ℝ (Fin 3))
        (Manifold.extDeriv (𝓡 3) α (S.map z).2) (J (S.map z).2) v (s z)) h.2.symm)
  exact ⟨S, s, hS, h2, (hS.hasRelativeChernNumber_iff hα hJ hψ hψα hu h2).1 h⟩

end EmbeddedContact
