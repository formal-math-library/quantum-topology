/-
Homotopic surfaces in a symplectisation have the same relative class.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.EmbeddedContact.Representative.Basic
import Canon.Lemmas.EmbeddedContact.StandardEnd
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Homotopic surfaces have the same class

Let the projections to `M` of two punctured surfaces be homotopic, such that the homotopy tends to a
closed set `L` at the punctures.  Then both surfaces have the same class relative to `L`.

## Main result

* `EmbeddedContact.hasSameClass_of_homotopy`
-/

open scoped Manifold ContDiff Topology unitInterval
open Set AlgebraicTopology Filter

noncomputable section

namespace EmbeddedContact

universe u v

variable {M : Type u} [TopologicalSpace M]

/-- **Collapsing a set.**  Let `F` be continuous on an open set, and let it tend to the closed set
`L` at the other points.  Then it gives a continuous map to the one-point compactification of the
complement of `L`, which takes all these points to infinity. -/
private theorem continuous_of_collapse [T2Space M] {L : Set M} (hL : IsClosed L) {X : Type*}
    [TopologicalSpace X] {W : Set X} (hW : IsOpen W) {F : X → M} (hF : ContinuousOn F W)
    (hend : ∀ x ∉ W, ∀ O ∈ 𝓝ˢ L, ∀ᶠ y in 𝓝 x, y ∈ W → F y ∈ O) {g : X → OnePoint ↥Lᶜ}
    (hg : ∀ x ∈ W, ∀ h : F x ∈ Lᶜ, g x = ((⟨F x, h⟩ : ↥Lᶜ) : OnePoint ↥Lᶜ))
    (hg' : ∀ x, (x ∈ W → F x ∈ L) → g x = OnePoint.infty) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ W ∧ F x ∈ Lᶜ
  · refine ContinuousOn.continuousAt (s := W ∩ F ⁻¹' Lᶜ) ?_
      ((hF.isOpen_inter_preimage hW hL.isOpen_compl).mem_nhds hx)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h1 : Continuous fun y : ↥(W ∩ F ⁻¹' Lᶜ) => (⟨F y, y.2.2⟩ : ↥Lᶜ) :=
      (hF.mono inter_subset_left).domRestrict.subtype_mk _
    exact (OnePoint.continuous_coe.comp h1).congr fun y => (hg y y.2.1 y.2.2).symm
  · rw [ContinuousAt, hg' x fun h => by_contra fun h' => hx ⟨h, h'⟩]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    have hO : IsOpen ((↑) '' K : Set M)ᶜ :=
      (hK.2.image continuous_subtype_val).isClosed.isOpen_compl
    have hLO : L ⊆ ((↑) '' K : Set M)ᶜ := by
      rintro _ hy ⟨y, -, rfl⟩
      exact y.2 hy
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ W → F y ∈ ((↑) '' K : Set M)ᶜ := by
      by_cases hxW : x ∈ W
      · have h2 : F x ∈ L := by_contra fun h' => hx ⟨hxW, h'⟩
        exact ((hF.continuousAt (hW.mem_nhds hxW)).eventually
          (hO.mem_nhds (hLO h2))).mono fun y hy _ => hy
      · exact hend x hxW _ (hO.mem_nhdsSet.2 hLO)
    filter_upwards [h1] with y hy
    by_cases h2 : y ∈ W ∧ F y ∈ Lᶜ
    · exact .inl ⟨_, fun h3 => hy h2.1 ⟨_, h3, rfl⟩, (hg y h2.1 h2.2).symm⟩
    · exact .inr (hg' y fun h => by_contra fun h' => h2 ⟨h, h'⟩)

/-- The image of a chain under a composition, for spaces in two universes. -/
theorem singularChainTransport_push {X X' : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] {Y : Type*} [TopologicalSpace Y] (g : C(X', Y)) (f : C(X, X')) (n : ℕ)
    (c : singularChain X n) : singularChainTransport g n (singularChainPush n f c) =
      singularChainTransport (g.comp f) n c := by
  simp only [singularChainTransport, singularChainPush, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  rfl

omit [TopologicalSpace M] in
/-- The collapse depends on the projection of the punctured surface to `M` only. -/
private theorem collapse_congr {L : Set M} {u : Parametrisation M} {f f' : u.Domain → ℝ × M}
    (h : ∀ z ∈ u.interior, (f z).2 = (f' z).2) :
    collapse L (u.withMap f) = collapse L (u.withMap f') := by
  refine funext fun z : u.Domain => ?_
  have h1 (f : u.Domain → ℝ × M) (hz : z ∈ u.interior ∧ (f z).2 ∈ Lᶜ) :
      collapse L (u.withMap f) z = ((⟨(f z).2, hz.2⟩ : ↥Lᶜ) : OnePoint ↥Lᶜ) := dif_pos hz
  have h2 (f : u.Domain → ℝ × M) (hz : ¬ (z ∈ u.interior ∧ (f z).2 ∈ Lᶜ)) :
      collapse L (u.withMap f) z = OnePoint.infty := dif_neg hz
  by_cases hz : z ∈ u.interior ∧ (f' z).2 ∈ Lᶜ
  · rw [h1 f' hz, h1 f ⟨hz.1, (h z hz.1).symm ▸ hz.2⟩]
    exact congrArg _ (Subtype.ext (h z hz.1))
  · rw [h2 f' hz, h2 f fun h' => hz ⟨h'.1, h z h'.1 ▸ h'.2⟩]

/-- **Homotopic surfaces have the same class** relative to a closed set that the homotopy tends to
at the punctures. -/
theorem hasSameClass_of_homotopy [T2Space M] {L : Set M} (hL : IsClosed L) {u : Parametrisation M}
    [IsManifold 𝓘(ℂ) ω u.Domain] [CompactSpace u.Domain] [T2Space u.Domain]
    {f : u.Domain → ℝ × M} {F : ℝ × u.Domain → M} (hF : ContinuousOn F (Icc 0 1 ×ˢ u.interior))
    (h0 : ∀ z ∈ u.interior, F (0, z) = (u.map z).2) (h1 : ∀ z ∈ u.interior, F (1, z) = (f z).2)
    (hend : ∀ p ∈ u.punctures, ∀ O ∈ 𝓝ˢ L, ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, F (t, z) ∈ O) :
    HasSameClass L u (u.withMap f) := by
  have hu : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  let G : C(I × u.Domain, OnePoint ↥Lᶜ) :=
  { toFun := fun x => collapse L (u.withMap fun z => (0, F (x.1, z))) x.2
    continuous_toFun := by
      refine continuous_of_collapse hL (W := {x : I × u.Domain | x.2 ∈ u.interior})
        (F := fun x => F (x.1, x.2)) (hu.preimage continuous_snd)
        (hF.comp (by fun_prop) fun x hx => ⟨x.1.2, hx⟩) (fun x hx O hO => ?_)
        (fun x hx h => dif_pos ⟨hx, h⟩) fun x hx => dif_neg fun h => h.2 (hx h.1)
      have h2 := eventually_nhdsWithin_iff.1 (hend x.2 (of_not_not hx) O hO)
      filter_upwards [continuousAt_snd.eventually h2] with y hy hyu
      exact hy (fun h3 => hx (show x.2 ∈ u.interior from mem_singleton_iff.1 h3 ▸ hyu)) y.1 y.1.2 }
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    (complexOrientation u.Domain) Complex.finrank_real_complex
  obtain ⟨r, hr, h2, -⟩ := exists_singularChainBoundary_prismOperator
    (ContinuousMap.id (I × u.Domain)) 2 z
  have h3 : singularChainBoundary u.Domain 2 z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact disjoint_empty _) hz.2.1 hz.2.1
  refine ⟨‹_›, ‹IsManifold 𝓘(ℂ) ω u.Domain›, G.comp (homotopySlice (.id _) 0),
    G.comp (homotopySlice (.id _) 1), z, z, -singularChainTransport G 3 (prismOperator (.id _) 2 z),
    collapse_congr (f := fun z => (0, F (0, z))) (f' := u.map) h0,
    collapse_congr (f := fun z => (0, F (1, z))) (f' := f) h1, hz, hz, ?_⟩
  rw [map_neg, singularChainBoundary_transport, hr, h2 h3, sub_zero, map_sub,
    singularChainTransport_push, singularChainTransport_push, neg_sub]
  rfl

end EmbeddedContact
