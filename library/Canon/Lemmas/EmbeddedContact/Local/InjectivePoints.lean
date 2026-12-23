/-
The injective points of a holomorphic curve in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.Topology.Grid.SideFunction

/-!
# The injective points of a holomorphic curve

A somewhere injective holomorphic curve in the symplectisation is an injective immersion off
countably many points.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.eventually_exists_map_eq_or_ne`: double points are
  isolated or fill a neighbourhood.
* `EmbeddedContact.Parametrisation.IsTamedCurve.countable_compl`: off countably many points a curve
  is an injective immersion.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Parametrisation

/-- Isolated points do not separate a surface. -/
theorem isPreconnected_diff_of_isolated {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    {A Z : Set D} (hA : IsOpen A) (hc : IsPreconnected A) (hZ : ∀ z ∈ A, ∀ᶠ y in 𝓝[≠] z, y ∉ Z) :
    IsPreconnected (A \ Z) := by
  refine hc.sdiff_of_forall_exists_nhds fun z hz U hU => ?_
  obtain ⟨S, hS, hSo, hzS⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU (hA.mem_nhds hz.1))
    (eventually_nhdsWithin_iff.1 (hZ z hz.1)))
  obtain ⟨W, hWo, hzW, hWS, hWc, hWne⟩ := SurfaceHomogeneous.exists_nhd_diff_singleton hSo hzS
  have h1 : (W ∩ A) \ Z = W \ {z} := by
    ext y
    exact ⟨fun hy => ⟨hy.1.1, fun h => hy.2 (h ▸ hz.2)⟩,
      fun hy => ⟨⟨hy.1, (hS (hWS hy.1)).1.2⟩, (hS (hWS hy.1)).2 hy.2⟩⟩
  exact ⟨W, hWo.mem_nhds hzW, fun y hy => (hS (hWS hy)).1.1, h1 ▸ hWc, h1 ▸ hWne⟩

/-- Isolated points are countable. -/
theorem countable_of_isolated {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {A Z : Set X} (hZ : ∀ z ∈ A, ∀ᶠ y in 𝓝[≠] z, y ∉ Z) : (Z ∩ A).Countable := by
  refine (HereditarilyLindelofSpace.isLindelof (Z ∩ A)).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin (mem_codiscreteWithin.2 fun x hx =>
      disjoint_principal_right.2 ?_))
  filter_upwards [hZ x hx] with y hy h using hy (not_not.1 h.2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

namespace IsTamedCurve

variable [T2Space M] (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
include hX hu

/-- The points with the values of isolated points are isolated. -/
theorem eventually_forall_map_ne {Z : Set u.Domain}
    (hZ : ∀ z ∈ u.interior, ∀ᶠ y in 𝓝[≠] z, y ∉ Z) {z : u.Domain} (hz : z ∈ u.interior) :
    ∀ᶠ y in 𝓝[≠] z, ∀ c ∈ Z, c ∈ u.interior → u.map y ≠ u.map c := by
  let K := {w ∈ u.interior | |(u.map w).1| ≤ |(u.map z).1| + 1}
  have hc : ContinuousAt u.map z :=
    hu.2.2.2.2.1.continuousOn.continuousAt (hu.isOpen_interior.mem_nhds hz)
  have hK : (K \ Zᶜ).Finite := (hu.isCompact_height _).finite_sdiff_of_mem_codiscreteWithin
    (mem_codiscreteWithin.2 fun x hx => disjoint_principal_right.2 (by
      filter_upwards [hZ x hx.1] with y hy h using hy (not_not.1 h.2)))
  have h1 : ∀ᶠ y in 𝓝[≠] z, ∀ c ∈ K \ Zᶜ, u.map y ≠ u.map c := by
    refine (eventually_all_finite hK).2 fun c _ => ?_
    by_cases h : u.map z = u.map c
    · exact h ▸ hu.eventually_map_ne hX hz
    · exact (hc.eventually_ne h).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds ((continuous_fst.continuousAt.comp hc).abs
    |>.eventually_lt_const (lt_add_one |(u.map z).1|))] with y h2 h3 c hcZ hci h4
  exact h2 c ⟨⟨hci, h4 ▸ h3.le⟩, not_not.2 hcZ⟩ h4

/-- Double points are isolated near the points with immersed fibre, or fill a neighbourhood. -/
theorem eventually_exists_map_eq_or_ne {z : u.Domain} (hz : z ∈ u.interior)
    (hi : ∀ z' ∈ u.interior, u.map z' = u.map z → curveDeriv u z' ≠ 0) :
    (∀ᶠ y in 𝓝 z, ∃ y' ∈ u.interior, y' ≠ y ∧ u.map y' = u.map y) ∨
      ∀ᶠ y in 𝓝[≠] z, ¬∃ y' ∈ u.interior, y' ≠ y ∧ u.map y' = u.map y := by
  refine or_iff_not_imp_right.2 fun h0 => ?_
  let P (y : u.Domain) : Prop := ∃ y' ∈ u.interior, y' ≠ y ∧ u.map y' = u.map y
  have := hu.2.1
  have hc {y} (hy : y ∈ u.interior) : ContinuousAt u.map y :=
    hu.2.2.2.2.1.continuousOn.continuousAt (hu.isOpen_interior.mem_nhds hy)
  have : Nonempty u.Domain := ⟨z⟩
  choose! g hg using fun y (h : P y) => h
  -- the partners of double points near `z` accumulate at a point `w`
  let l := 𝓝[≠] z ⊓ 𝓟 {y | P y}
  have hl : l.NeBot := frequently_mem_iff_neBot.1 h0
  have hlz {p : u.Domain → Prop} (h : ∀ᶠ y in 𝓝 z, p y) : ∀ᶠ y in l, p y :=
    h.filter_mono (inf_le_left.trans nhdsWithin_le_nhds)
  have hlP : ∀ᶠ y in l, y ≠ z ∧ P y := inter_mem_inf self_mem_nhdsWithin (mem_principal_self _)
  obtain ⟨w, hw, hwl⟩ := (hu.isCompact_height (|(u.map z).1| + 1)).exists_mapClusterPt_of_frequently
    (l := l) (f := g) (Eventually.frequently (by
      filter_upwards [hlP, hlz ((continuous_fst.continuousAt.comp (hc hz)).abs
        |>.eventually_lt_const (lt_add_one |(u.map z).1|))] with y h1 h2
      exact ⟨(hg y h1.2).1, (hg y h1.2).2.2 ▸ h2.le⟩))
  rw [mapClusterPt_iff_frequently] at hwl
  have hwz : u.map z = u.map w := by
    by_contra hne
    obtain ⟨V, hV, V', hV', hd⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hne)
    obtain ⟨y, h1, h2, h3⟩ := ((hwl _ (hc hw.1 hV')).and_eventually
      ((hlz (hc hz hV)).and hlP)).exists
    exact disjoint_left.1 hd h2 ((hg y h3.2).2.2 ▸ h1)
  by_cases h : w = z
  · obtain ⟨U, hU, hUi⟩ := hu.exists_injOn hX hz (hi z hz rfl)
    obtain ⟨y, h1, h2, h3⟩ := ((hwl U (h ▸ hU)).and_eventually ((hlz hU).and hlP)).exists
    exact absurd (hUi h1 h2 (hg y h3.2).2.2) (hg y h3.2).2.1
  rcases hu.exists_factor hX hu hz hw.1 hwz (hi w hw.1 hwz.symm) with
    ⟨N, hN, N', hN', h1⟩ | ⟨ψ, hψ, hψz, h1⟩
  · obtain ⟨y, h2, h3, h4⟩ := ((hwl N' hN').and_eventually ((hlz hN).and hlP)).exists
    exact absurd (h1 y h3 _ h2 (hg y h4.2).2.2.symm) h4.1
  · filter_upwards [h1, hψ.continuousAt.eventually_mem (hu.isOpen_interior.mem_nhds (hψz ▸ hw.1)),
      (hψ.continuousAt.ne_iff_eventually_ne continuousAt_id).1 (hψz ▸ h)] with y h2 h3 h4
    exact ⟨ψ y, h3, h4, h2.symm⟩

/-- **A holomorphic curve is an injective immersion off countably many points.** -/
theorem countable_compl {S : Set u.Domain}
    (hS : S = {z ∈ u.interior | (∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) ∧
      curveDeriv u z ≠ 0}) :
    IsOpen S ∧ Sᶜ.Countable := by
  have := hu.1
  have := neBot_nhdsNE (D := u.Domain)
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ u.Domain
  -- the points without critical points in their fibre
  let B : Set u.Domain := {y | ∃ c, curveDeriv u c = 0 ∧ c ∈ u.interior ∧ u.map y = u.map c}
  have hB : ∀ z ∈ u.interior, ∀ᶠ y in 𝓝[≠] z, y ∉ B := fun z hz =>
    (hu.eventually_forall_map_ne hX (Z := {c | curveDeriv u c = 0})
      (fun y hy => hu.eventually_curveDeriv_ne_zero hX hy) hz).mono
      fun y hy ⟨c, h1, h2, h3⟩ => hy c h1 h2 h3
  let Q : Set u.Domain := {y | ∃ y' ∈ u.interior, y' ≠ y ∧ u.map y' = u.map y}
  have hi : ∀ z ∈ u.interior \ B, ∀ z' ∈ u.interior, u.map z' = u.map z → curveDeriv u z' ≠ 0 :=
    fun z hz z' hz' h h0 => hz.2 ⟨z', h0, hz', h.symm⟩
  have hSQ : S = (u.interior \ B) \ Q := by
    ext z
    rw [hS]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_⟩, fun ⟨z', h4, h5, h6⟩ => h5 (h2 z' h4 h6)⟩
      rintro ⟨c, h4, h5, h6⟩
      exact h3 (h2 c h5 h6.symm ▸ h4)
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, fun z' h3 h4 => by_contra fun h5 => h2 ⟨z', h3, h5, h4⟩,
        hi z h1 z h1.1 rfl⟩
  have hQ : ∀ z ∈ u.interior \ B, ∀ᶠ y in 𝓝[≠] z, y ∉ Q := by
    refine (forall_or_forall_eventually (isPreconnected_diff_of_isolated hu.isOpen_interior
      hu.isPreconnected_interior hB) fun z hz =>
        hu.eventually_exists_map_eq_or_ne hX hz.1 (hi z hz)).resolve_left fun h => ?_
    obtain ⟨z, hz⟩ : S.Nonempty := hS ▸ hu.2.2.2.2.2.2.2
    rw [hSQ] at hz
    exact hz.2 (h z hz.1)
  refine ⟨isOpen_iff_eventually.2 fun z hz => ?_, ?_⟩
  · rw [hSQ] at hz ⊢
    filter_upwards [hu.isOpen_interior.mem_nhds hz.1.1, eventually_nhdsWithin_iff.1 (hB z hz.1.1),
      eventually_nhdsWithin_iff.1 (hQ z hz.1)] with y h1 h2 h3
    rcases eq_or_ne y z with rfl | h
    · exact hz
    · exact ⟨⟨h1, h2 h⟩, h3 h⟩
  · refine ((u.punctures.countable_toSet.union (countable_of_isolated hB)).union
      (countable_of_isolated hQ)).mono fun z hz => ?_
    by_cases h1 : z ∈ u.interior
    · by_cases h2 : z ∈ B
      · exact .inl (.inr ⟨h2, h1⟩)
      · exact .inr ⟨by_contra fun h3 => hz (hSQ ▸ ⟨⟨h1, h2⟩, h3⟩), h1, h2⟩
    · exact .inl (.inl (not_not.1 h1))

end IsTamedCurve

/-- A holomorphic curve in the symplectisation is an injective immersion off countably many
points. -/
theorem IsCurve.countable_compl [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) {S : Set u.Domain}
    (hS : S = {z ∈ u.interior | (∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) ∧
      curveDeriv u z ≠ 0}) :
    IsOpen S ∧ Sᶜ.Countable :=
  (hu.isTamedCurve hα hJ).countable_compl
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure hS

end EmbeddedContact.Parametrisation
