/-
Isotopies read in a chart of the total space of a quotient covering map, extended
equivariantly.
-/
import Canon.Lemmas.Covering.EquivariantSupport

/-!
# Equivariant extension of an isotopy given in a chart

Let `c : U ≃ₜ X` be a chart of an open subset `U` of a Hausdorff space `E`.  A self-map of `X`
that fixes the points off a compact set `C` is carried to the self-map of `E` which is the
given map read through the chart on `U` and the identity elsewhere
(`Homeomorph.chartExtend`); it is continuous, also with a parameter, and a homeomorphism when
the given map is.

When `E` is the total space of a quotient covering map `p : E → S` for a group `G` and the
translates of the compact set `c⁻¹(C)` are pairwise disjoint, an isotopy of `X` supported in `C`
and starting at the identity gives a homeomorphism of `E` that commutes with `G`, acts on every
translate of `c⁻¹(C)` as the end of the isotopy read through the chart, fixes the other points,
and covers a homeomorphism of `S` isotopic to the identity
(`IsQuotientCoveringMap.exists_homeomorph_isotopicB_of_chart`).
-/

open Topology Set Filter

open scoped unitInterval

namespace Homeomorph

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {U : Set E}

/-- The self-map of `E` which is the self-map `f` of `X` read through the chart `c : U ≃ₜ X`
on the set `U`, and the identity outside `U`. -/
noncomputable def chartExtend (c : U ≃ₜ X) (f : X → X) (e : E) : E :=
  open Classical in if h : e ∈ U then (c.symm (f (c ⟨e, h⟩)) : E) else e

/-- On the domain of the chart the carried map is the given map read through the chart. -/
theorem chartExtend_coe (c : U ≃ₜ X) (f : X → X) (u : U) :
    chartExtend c f (u : E) = (c.symm (f (c u)) : E) := by
  rw [chartExtend, dif_pos u.2]

/-- Outside the domain of the chart the carried map is the identity. -/
theorem chartExtend_of_notMem (c : U ≃ₜ X) (f : X → X) {e : E} (he : e ∉ U) :
    chartExtend c f e = e := by
  rw [chartExtend, dif_neg he]

/-- The carried map fixes the points of the domain of the chart at which the given map fixes
the chart coordinate. -/
theorem chartExtend_of_apply_eq (c : U ≃ₜ X) (f : X → X) (u : U) (h : f (c u) = c u) :
    chartExtend c f (u : E) = u := by
  rw [chartExtend_coe, h, Homeomorph.symm_apply_apply]

/-- The carried map of a composite is the composite of the carried maps. -/
theorem chartExtend_comp (c : U ≃ₜ X) (f f' : X → X) (e : E) :
    chartExtend c f (chartExtend c f' e) = chartExtend c (f ∘ f') e := by
  by_cases he : e ∈ U
  · have h1 := chartExtend_coe c f' ⟨e, he⟩
    have h2 := chartExtend_coe c (f ∘ f') ⟨e, he⟩
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, chartExtend_coe, Homeomorph.apply_symm_apply]
  · rw [chartExtend_of_notMem c f' he, chartExtend_of_notMem c f he,
      chartExtend_of_notMem c _ he]

/-- The carried map of the identity is the identity. -/
theorem chartExtend_id (c : U ≃ₜ X) (e : E) : chartExtend c id e = e := by
  by_cases he : e ∈ U
  · exact chartExtend_of_apply_eq c id ⟨e, he⟩ rfl
  · exact chartExtend_of_notMem c id he

/-- The image in `E` of a compact set of chart coordinates is compact. -/
theorem isCompact_coe_preimage (c : U ≃ₜ X) {C : Set X} (hC : IsCompact C) :
    IsCompact ((fun u : U => (u : E)) '' (c ⁻¹' C)) := by
  have h : c ⁻¹' C = c.symm '' C := by
    ext u
    constructor
    · intro hu
      exact ⟨c u, hu, c.symm_apply_apply u⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [h]
  exact (hC.image c.symm.continuous).image continuous_subtype_val

/-- **Continuity of the carried maps, with a parameter.**  Let `c : U ≃ₜ X` be a chart of an
open subset of a Hausdorff space `E`.  If `F : T × X → X` is continuous and every `F (t, ·)`
fixes the points off a compact set `C`, then the maps `F (t, ·)` read through the chart and
extended by the identity form a continuous map on `T × E`. -/
theorem continuous_chartExtend [T2Space E] (hU : IsOpen U) (c : U ≃ₜ X) {C : Set X}
    (hC : IsCompact C) {T : Type*} [TopologicalSpace T] {F : T × X → X} (hF : Continuous F)
    (hFC : ∀ t, ∀ x, x ∉ C → F (t, x) = x) :
    Continuous fun q : T × E => chartExtend c (fun x => F (q.1, x)) q.2 := by
  have hK : IsClosed ((fun u : U => (u : E)) '' (c ⁻¹' C)) :=
    (isCompact_coe_preimage c hC).isClosed
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, e₀⟩
  by_cases he : e₀ ∈ U
  · -- near a point of the chart domain
    have hopen : IsOpen (Prod.snd ⁻¹' U : Set (T × E)) := hU.preimage continuous_snd
    have hon : ContinuousOn (fun q : T × E => chartExtend c (fun x => F (q.1, x)) q.2)
        (Prod.snd ⁻¹' U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : (Prod.snd ⁻¹' U : Set (T × E)).domRestrict
          (fun q : T × E => chartExtend c (fun x => F (q.1, x)) q.2) =
          fun q => (c.symm (F (q.1.1, c ⟨q.1.2, q.2⟩)) : E) := by
        funext q
        exact chartExtend_coe c (fun x => F (q.1.1, x)) ⟨q.1.2, q.2⟩
      rw [h]
      refine continuous_subtype_val.comp (c.symm.continuous.comp (hF.comp ?_))
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        (c.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    exact hon.continuousAt (hopen.mem_nhds he)
  · -- near a point off the support the maps are the identity
    have hopen : IsOpen (Prod.snd ⁻¹' ((fun u : U => (u : E)) '' (c ⁻¹' C))ᶜ : Set (T × E)) :=
      hK.isOpen_compl.preimage continuous_snd
    have heK : e₀ ∉ (fun u : U => (u : E)) '' (c ⁻¹' C) := by
      rintro ⟨u, -, rfl⟩
      exact he u.2
    have hon : ContinuousOn (fun q : T × E => chartExtend c (fun x => F (q.1, x)) q.2)
        (Prod.snd ⁻¹' ((fun u : U => (u : E)) '' (c ⁻¹' C))ᶜ) := by
      refine continuous_snd.continuousOn.congr fun q hq => ?_
      by_cases hq2 : q.2 ∈ U
      · have hcC : c ⟨q.2, hq2⟩ ∉ C := fun h => hq ⟨⟨q.2, hq2⟩, h, rfl⟩
        exact chartExtend_of_apply_eq c _ ⟨q.2, hq2⟩ (hFC q.1 _ hcC)
      · exact chartExtend_of_notMem c _ hq2
    exact hon.continuousAt (hopen.mem_nhds heK)

/-- A homeomorphism of `X` that fixes the points off a compact set, read through a chart
`c : U ≃ₜ X` of an open subset of a Hausdorff space `E` and extended by the identity, is a
homeomorphism of `E`. -/
noncomputable def chartExtendHomeomorph [T2Space E] (hU : IsOpen U) (c : U ≃ₜ X) {C : Set X}
    (hC : IsCompact C) (ψ : X ≃ₜ X) (hψ : ∀ x, x ∉ C → ψ x = x) : E ≃ₜ E where
  toFun := chartExtend c ψ
  invFun := chartExtend c ψ.symm
  left_inv e := by
    rw [chartExtend_comp]
    have h : (ψ.symm ∘ ψ : X → X) = id := funext ψ.symm_apply_apply
    rw [h, chartExtend_id]
  right_inv e := by
    rw [chartExtend_comp]
    have h : (ψ ∘ ψ.symm : X → X) = id := funext ψ.apply_symm_apply
    rw [h, chartExtend_id]
  continuous_toFun :=
    (continuous_chartExtend (T := PUnit.{1}) (F := fun q => ψ q.2) hU c hC
      (ψ.continuous.comp continuous_snd) fun _ => hψ).comp (Continuous.prodMk_right PUnit.unit)
  continuous_invFun :=
    (continuous_chartExtend (T := PUnit.{1}) (F := fun q => ψ.symm q.2) hU c hC
      (ψ.symm.continuous.comp continuous_snd) fun _ x hx => by
        rw [Homeomorph.symm_apply_eq, hψ x hx]).comp (Continuous.prodMk_right PUnit.unit)

end Homeomorph

namespace IsQuotientCoveringMap

variable {E S X : Type*} [TopologicalSpace E] [TopologicalSpace S] [TopologicalSpace X]
  {p : E → S} {G : Type*} [Group G] [MulAction G E] {U : Set E}

/-- **Equivariant extension of an isotopy given in a chart.**  Let `p : E → S` be a quotient
covering map for `G` between Hausdorff spaces, `c : U ≃ₜ X` a chart of an open subset of `E`,
and `Ψ` a jointly continuous family of homeomorphisms of `X`, indexed by the unit interval,
starting at the identity and fixing the points off a compact set `C`.  If the translates of the
compact set `c⁻¹(C)` are pairwise disjoint, there are a homeomorphism `Φ` of `E` commuting with
`G` and the homeomorphism `φ` of `S` that it covers, such that `Φ` is the conjugate by `g` of
`Ψ 1` read through the chart on every translate `g • c⁻¹(C)`, fixes the points outside these
translates, and `φ` is isotopic to the identity. -/
theorem exists_homeomorph_isotopicB_of_chart [T2Space E] [T2Space S]
    (hp : IsQuotientCoveringMap p G) (hU : IsOpen U) (c : U ≃ₜ X) {C : Set X}
    (hC : IsCompact C) (Ψ : I → X ≃ₜ X) (hΨ : Continuous fun q : I × X => Ψ q.1 q.2)
    (hΨ0 : Ψ 0 = Homeomorph.refl X) (hΨC : ∀ t, ∀ x, x ∉ C → Ψ t x = x)
    (hdisj : ∀ g : G, ((g • ·) '' ((fun u : U => (u : E)) '' (c ⁻¹' C)) ∩
      (fun u : U => (u : E)) '' (c ⁻¹' C)).Nonempty → g = 1) :
    ∃ (Φ : E ≃ₜ E) (φ : S ≃ₜ S), (∀ (g : G) (e : E), Φ (g • e) = g • Φ e) ∧
      (∀ e, φ (p e) = p (Φ e)) ∧
      (∀ (g : G) (u : U), c u ∈ C → Φ (g • (u : E)) = g • (c.symm (Ψ 1 (c u)) : E)) ∧
      (∀ x, (∀ g : G, g • x ∉ (fun u : U => (u : E)) '' (c ⁻¹' C)) → Φ x = x) ∧
      (Homeomorph.refl S).IsotopicB φ := by
  have hKc : IsCompact ((fun u : U => (u : E)) '' (c ⁻¹' C)) :=
    Homeomorph.isCompact_coe_preimage c hC
  -- the isotopy of `E` read through the chart
  let F : C(I × E, E) :=
    ⟨fun q => Homeomorph.chartExtend c (fun x => Ψ q.1 x) q.2,
      Homeomorph.continuous_chartExtend hU c hC hΨ hΨC⟩
  have hF : ∀ t, IsHomeomorph fun e => F (t, e) := fun t =>
    (Homeomorph.chartExtendHomeomorph hU c hC (Ψ t) (hΨC t)).isHomeomorph
  have hFK : ∀ t, ∀ x, x ∉ (fun u : U => (u : E)) '' (c ⁻¹' C) → F (t, x) = x := by
    intro t x hx
    by_cases hxU : x ∈ U
    · have hcC : c ⟨x, hxU⟩ ∉ C := fun h => hx ⟨⟨x, hxU⟩, h, rfl⟩
      exact Homeomorph.chartExtend_of_apply_eq c _ ⟨x, hxU⟩ (hΨC t _ hcC)
    · exact Homeomorph.chartExtend_of_notMem c _ hxU
  have hF0 : ∀ x, F (0, x) = x := by
    intro x
    change Homeomorph.chartExtend c (fun x => Ψ 0 x) x = x
    rw [hΨ0]
    exact Homeomorph.chartExtend_id c x
  obtain ⟨Φ, φ, hΦG, hφ, hΦK, hΦid, hiso⟩ := hp.exists_homeomorph_isotopicB_of_support
    hKc.isClosed hdisj (hp.locallyFinite_smul_of_isCompact hKc) F hF hFK hF0
  refine ⟨Φ, φ, hΦG, hφ, fun g u hu => ?_, hΦid, hiso⟩
  rw [hΦK g _ ⟨u, hu, rfl⟩]
  exact congrArg (g • ·) (Homeomorph.chartExtend_coe c _ u)

end IsQuotientCoveringMap
