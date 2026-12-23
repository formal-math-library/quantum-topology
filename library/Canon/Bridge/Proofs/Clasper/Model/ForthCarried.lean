/-
The standard link of an atlas of star charts carried onto the link of its clasper of the other
part of the library.
-/
import Canon.Bridge.Proofs.Clasper.CarriedLink
import Canon.Bridge.Proofs.Clasper.Model.AtlasIsotopy
import Canon.Bridge.Proofs.Clasper.Model.Forth
import Canon.Bridge.Proofs.Clasper.Polar.Isotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Split

/-!
# The framed link of an atlas carried onto that of the other clasper

Tubes that are the standard solid tori in the star charts are carried onto the link of
`Clasper.IsAtlas.toOtherClasper` by a diffeomorphism which is the identity outside a compact
subset of the neighbourhood covered by the charts and on the set which the atlas avoids.

## Main results

* `Clasper.IsAtlas.exists_isCarriedLink_toOtherClasper`: the diffeomorphism.
* `Clasper.IsAtlas.exists_toOther`: the clasper with it.
-/

open Set Function Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

open Canon.Clasper (Constituent hairpin framingPlane)
open Polar (polarPoint coreRadius coreHeight supportRegion movingRegion)

/-- The polar isotopy at a constituent of a clasper given by maps of the models. -/
theorem ForthModel.exists_isotopy (S : ForthModel) {nl nd nn : ℕ}
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ supportRegion (chartDomain c) ∧
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), o.Preserves o (ψ.diffeo 1)) ∧
      (∀ (j : Fin (kindOf c).numEnds) (t : ℝ),
        slotRot (endSlotOf _ j) (stdTube (t, 0)) ∈ supportRegion (chartDomain c)) ∧
      (∀ (j : Fin (kindOf c).numEnds) φ,
        ψ.toFun 1 (slotRot (endSlotOf _ j) (polarPoint φ (coreRadius φ) (coreHeight φ))) =
          slotRot (endSlotOf _ j) (polarPoint φ (S.radius (kindOf c) φ)
            (S.height (kindOf c) φ 0))) ∧
      ∃ ε > 0, ∀ (j : Fin (kindOf c).numEnds), ∀ t a : ℝ, |a| < ε →
        let ζ := (stdTube (t, (a : ℂ))).2
        let d := ‖ζ‖ - coreRadius ζ.arg
        ψ.toFun 1 (slotRot (endSlotOf _ j) (stdTube (t, (a : ℂ)))) = slotRot (endSlotOf _ j)
          (polarPoint ζ.arg (S.radius (kindOf c) ζ.arg + d)
            (S.height (kindOf c) ζ.arg d)) := by
  set k := kindOf c
  set K : Set (Fin 3) := range (endSlotOf k)
  have hD : ∀ i ∈ K, ∀ q ∈ leafDomain, slotRot i q ∈ chartDomain c := by
    rintro _ ⟨j, rfl⟩ q hq
    have := slotRot_endSlot_mem_chartDomain_of_mem_leafDomain (endPlace c j) hq
    rwa [endConstituent_endPlace, endSlot_endPlace] at this
  have hV := Polar.movingRegion_subset_supportRegion hD
  have hsep : K.Subsingleton ∨ ∀ φ,
      (Polar.auxHeight φ = Polar.auxHeight (φ - 2 * Real.pi / 3) →
        S.radius k φ < S.radius k (φ - 2 * Real.pi / 3)) ∧
      (S.radius k φ = S.radius k (φ - 2 * Real.pi / 3) →
        0 < (Polar.auxHeight φ - Polar.auxHeight (φ - 2 * Real.pi / 3)) *
          (S.height k φ 0 - S.height k (φ - 2 * Real.pi / 3) 0)) := by
    have hsub : k.numEnds = 1 → K.Subsingleton := by
      rintro hk _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact congrArg _ (Fin.ext (by have := i.2; have := j.2; omega))
    clear_value k
    cases k
    exacts [Or.inr S.node_sep, Or.inl (hsub rfl), Or.inl (hsub rfl)]
  obtain ⟨ψ, h1, h2, h3, ε, hε, h4⟩ := Polar.exists_polarIsotopy (K := K) (S.contDiff_radius k)
    (S.periodic_radius k) (S.contDiff_height k) (S.periodic_height k) (S.radius_band k)
    (S.radius_bounds k) hsep (Polar.isOpen_supportRegion (isOpen_chartDomain c)) hV
  refine ⟨ψ, h1, h2, fun j t => hV ?_, fun j => h3 _ ⟨j, rfl⟩, ε, hε,
    fun j => h4 _ ⟨j, rfl⟩⟩
  exact ⟨_, ⟨j, rfl⟩, _, _, _, congrArg _ (Polar.polarPoint_arg t).symm, Or.inl ⟨rfl, rfl⟩⟩

/-- Carried to the polar surfaces, the real annulus of the standard solid torus lies near its
core in the image of the framing plane. -/
theorem ForthModel.eventually_mem_plane (S : ForthModel) (k : Constituent) (j : Fin k.numEnds)
    (b tw : Bool) (t : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
      let ζ := (stdTube (t, (a : ℂ))).2
      let d := ‖ζ‖ - coreRadius ζ.arg
      slotRot (endSlotOf k j) (polarPoint ζ.arg (S.radius k ζ.arg + d) (S.height k ζ.arg d)) ∈
        S.chart k '' (k.turn j '' framingPlane) ∪ slotRot (endSlotOf k j) ''
          (endFlip b tw '' (S.edge tw '' (Canon.Clasper.edgeTurn b '' framingPlane))) := by
  set ζ₀ := (stdTube (t, 0)).2 with hζ₀
  have hn : ‖ζ₀ - 1‖ = 2 := by simp [hζ₀, stdTube, Complex.norm_exp_ofReal_mul_I]
  have hne : ζ₀ ≠ 0 := fun e => by simp [e] at hn
  obtain ⟨θ, hθ, he⟩ := Polar.exists_argBranch hne
  have hd : ∀ η : ℂ, Complex.exp (θ η * Complex.I) = Complex.exp (η.arg * Complex.I) →
      coreRadius η.arg = coreRadius (θ η) := fun η hη =>
    (Polar.periodic_eq Polar.periodic_coreRadius hη).symm
  -- the coordinates of the annulus in the branch
  have hc : Continuous fun a : ℝ => stdTube (t, (a : ℂ)) :=
    contDiff_stdTube.continuous.comp (continuous_const.prodMk Complex.continuous_ofReal)
  have hζ : Tendsto (fun a : ℝ => (stdTube (t, (a : ℂ))).2) (𝓝 0) (𝓝 ζ₀) :=
    (continuous_snd.comp hc).tendsto' 0 _ (by simp [hζ₀])
  have hlim : Tendsto (fun a : ℝ => (θ (stdTube (t, (a : ℂ))).2,
      ‖(stdTube (t, (a : ℂ))).2‖ - coreRadius (θ (stdTube (t, (a : ℂ))).2))) (𝓝 0)
      (𝓝 (θ ζ₀, 0)) := by
    have h0 : ‖ζ₀‖ - coreRadius (θ ζ₀) = 0 := by
      rw [← hd ζ₀ he.self_of_nhds, ← Polar.norm_eq_coreRadius_arg hn, sub_self]
    have := ((hθ.continuousAt.prodMk (continuous_norm.continuousAt.sub
      (Polar.contDiff_coreRadius.continuous.continuousAt.comp hθ.continuousAt))).tendsto.comp hζ)
    rw [Pi.sub_apply, comp_apply, h0] at this
    exact this
  filter_upwards [hζ.eventually he, hlim.eventually (S.plane k j b tw (θ ζ₀))] with a hη hp
  have e : ∀ ρ h, polarPoint (stdTube (t, (a : ℂ))).2.arg ρ h =
      polarPoint (θ (stdTube (t, (a : ℂ))).2) ρ h := fun ρ h => by rw [polarPoint, polarPoint, hη]
  dsimp only
  rw [e, hd _ hη, ← Polar.periodic_eq (S.periodic_radius _) hη,
    ← Polar.periodic_eq (S.periodic_height _ _) hη]
  exact hp

namespace IsAtlas

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Standard tubes in the star charts are carried onto the link of the clasper of the other
part of the library by a diffeomorphism supported in the atlas which fixes the set avoided. -/
theorem exists_isCarriedLink_toOtherClasper
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (S : ForthModel)
    {τ : Fin ne × Bool → Circle × ℂ → M} (hl : Canon.IsFramedLinkTubes o.toOther τ)
    (hτ : ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Canon.IsOrientationPreserving o.toOther o.toOther Φ ∧
      (∀ x ∉ ⋃ c, χ c '' chartDomain c, Φ x = x) ∧ (∀ x ∈ γ, Φ x = x) ∧
      (∃ K, IsCompact K ∧ K ⊆ (⋃ c, χ c '' chartDomain c) ∧ ∀ x ∉ K, Φ x = x) ∧
      (h.toOtherClasper S).IsCarriedLink Φ (Equiv.refl _) τ := by
  choose ψ hsupp hor hcoremem hcore ε hε hann using fun c => S.exists_isotopy c
  obtain ⟨Ψ, hΨsupp, hΨor, hΨ⟩ := h.exists_pushed ψ hsupp hor
  have hfix : ∀ x ∉ ⋃ c, χ c '' supportRegion (chartDomain c), Ψ.diffeo 1 x = x := fun x hx =>
    Ψ.fixed 1 x fun hs => hx (iUnion_mono (fun c => image_mono (hsupp c)) (hΨsupp hs))
  refine ⟨Ψ.diffeo 1, (o.preserves_toOther_iff o _).2 hΨor,
    fun x hx => hfix x fun hs => hx (iUnion_mono (fun c => image_mono fun p hp => hp.1.1.1) hs),
    fun x hx => hfix x fun hs => ?_, ⟨Ψ.support, Ψ.isCompact_support,
      hΨsupp.trans (iUnion_mono fun c => image_mono fun p hp => (hsupp c hp).1.1.1),
      Ψ.fixed 1⟩, hl, fun i => ?_, fun i z => ?_⟩
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hs
    exact h.notMem_of_mem_supportRegion hp hx
  · obtain ⟨x, rfl⟩ := ends.surjective i
    obtain ⟨⟨v, j⟩, rfl⟩ := (placeEquiv nl nd nn).surjective x
    rw [placeEquiv_apply]
    dsimp only
    refine Eq.trans ?_ (h.halfEdgeImage_toOtherClasper S v j
      Canon.Clasper.hairpin_subset_leafRegion).symm
    generalize constituentEquiv nl nd nn v = c at j ⊢
    rw [S.core _ j _ _]
    have key : ∀ t : ℝ, Ψ.diffeo 1 (τ (ends (endPlace c j)) (Circle.exp t, 0)) =
        χ c (slotRot (endSlotOf _ j) (polarPoint (stdTube (t, 0)).2.arg
          (S.radius (kindOf c) (stdTube (t, 0)).2.arg)
          (S.height (kindOf c) (stdTube (t, 0)).2.arg 0))) := fun t => by
      rw [hτ _ _ _ (by simp), endConstituent_endPlace, endSlot_endPlace,
        SupportedIsotopy.diffeo_apply,
        hΨ c _ (hcoremem c j t), ← hcore c j, Polar.polarPoint_arg]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_range_self (stdTube ((z : ℂ).arg, 0)).2.arg, by
        simp only [comp_apply, ← key, Circle.exp_arg]⟩
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      obtain ⟨t, ht⟩ := Polar.exists_stdTube_eq φ
      refine ⟨Circle.exp t, (key t).trans ?_⟩
      dsimp only
      rw [← hcore c j φ, ← ht, ← hcore c j, Polar.polarPoint_arg]
  · obtain ⟨x, rfl⟩ := ends.surjective i
    obtain ⟨⟨v, j⟩, rfl⟩ := (placeEquiv nl nd nn).surjective x
    rw [placeEquiv_apply]
    dsimp only
    refine (Eventually.mono ?_ fun a ha => ((h.halfEdgeImage_toOtherClasper S v j
      Canon.Clasper.framingPlane_subset_leafRegion).symm.subset ha))
    generalize constituentEquiv nl nd nn v = c at j ⊢
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    have hc : Continuous fun a : ℝ => stdTube (t, (a : ℂ)) :=
      contDiff_stdTube.continuous.comp (continuous_const.prodMk Complex.continuous_ofReal)
    have hmem : ∀ᶠ a : ℝ in 𝓝 0,
        slotRot (endSlotOf _ j) (stdTube (t, (a : ℂ))) ∈ supportRegion (chartDomain c) :=
      ((contDiff_slotRot _).continuous.comp hc).continuousAt.eventually
        ((Polar.isOpen_supportRegion (isOpen_chartDomain c)).eventually_mem
          (by simpa using hcoremem c j t))
    have hsmall : ∀ᶠ a : ℝ in 𝓝 0, |a| < ε c ∧ |a| ≤ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (hε c) one_pos)] with a ha
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at ha
      exact ⟨ha.1, ha.2.le⟩
    filter_upwards [hsmall, hmem, S.eventually_mem_plane (kindOf c) j
      (ends (endPlace c j)).2 (twist (ends (endPlace c j)).1) t] with a ha hm hp
    rw [SupportedIsotopy.diffeo_apply,
      hτ _ _ _ (by rw [Complex.norm_real]; exact ha.2), endConstituent_endPlace, endSlot_endPlace,
      hΨ c _ hm, hann c j t a ha.1]
    exact mem_image_of_mem _ hp

/-- Maps of the models turn an atlas of star charts with its standard tubes into a graph clasper
of the other part of the library with the same incidences and a carried link. -/
theorem exists_toOther (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (S : ForthModel)
    {τ : Fin ne × Bool → Circle × ℂ → M} (hl : Canon.IsFramedLinkTubes o.toOther τ)
    (hτ : ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ (P : Canon.GraphClasper o.toOther) (e : Fin P.numConstituents ≃ Fin nl ⊕ Fin nd ⊕ Fin nn)
      (i : Fin ne × Bool ≃ Fin P.numEdges × Bool) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      (∀ v, P.kind v = kindOf (e v)) ∧ P.numEdges = ne ∧ P.numNodes = nn ∧
      (∀ v w, P.Adjacent v w ↔
        ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1) ∧
      P.IsFor γ ∧ ((∀ d, ∃ a, diskLeaf d ∩ γ = {a}) → P.IsSimpleFor γ) ∧
      P.region ⊆ (⋃ c, χ c '' chartDomain c) ∧
      Canon.IsOrientationPreserving o.toOther o.toOther Φ ∧
      (∀ x ∉ ⋃ c, χ c '' chartDomain c, Φ x = x) ∧ (∀ x ∈ γ, Φ x = x) ∧
      (∃ K, IsCompact K ∧ K ⊆ (⋃ c, χ c '' chartDomain c) ∧ ∀ x ∉ K, Φ x = x) ∧
      P.IsCarriedLink Φ i τ := by
  obtain ⟨Φ, h1, h2, h3, h3', h4⟩ := h.exists_isCarriedLink_toOtherClasper S hl hτ
  exact ⟨h.toOtherClasper S, constituentEquiv nl nd nn, Equiv.refl _, Φ, fun _ => rfl, rfl,
    h.numNodes_toOtherClasper S, h.adjacent_toOtherClasper_iff S, h.toOtherClasper_isFor S,
    h.toOtherClasper_isSimpleFor S, h.region_toOtherClasper_subset S, h1, h2, h3, h3', h4⟩

end IsAtlas

end Clasper
