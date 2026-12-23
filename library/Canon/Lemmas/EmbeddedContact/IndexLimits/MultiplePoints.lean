/-
Multiple points of holomorphic currents.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Currents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Ends
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# Multiple points of currents

A holomorphic current in a symplectisation is the limit of the constant sequence, so it is near each
point a union of discs that meet only there, and it has finitely many ends.  So only finitely many
points are common points or double points of its components.

## Main results

* `EmbeddedContact.isResolution_of_isNondegenerateBelow`,
  `EmbeddedContact.isResolution_of_isTamedCurve`: the components of a current have finitely many
  common points and double points.
* `EmbeddedContact.Parametrises.finite_multiple`: this statement for symplectisations.
-/

open Filter Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u u' : Parametrisation M} {w : ℝ × M → ℕ} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

namespace Parametrisation.IsTamedCurve

/-- **A curve in the support** is a disc in the support near a point where it is injective. -/
theorem isSupportDisc (hu : u.IsTamedCurve α X) (hw : ∀ x ∈ u.image, w x ≠ 0) {z : u.Domain}
    (hz : z ∈ u.interior) {O : Set u.Domain} (hO : O ∈ 𝓝 z) (hi : InjOn u.map O) :
    IsSupportDisc X w (u.map ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
  obtain ⟨O', hO', ho, hz'⟩ := mem_nhds_iff.1 hO
  have h1 := (chartAt ℂ z).isOpen_inter_preimage_symm (ho.inter hu.isOpen_interior)
  have h2 := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  refine ⟨_, h1, ⟨mem_chart_target ℂ z, by rw [mem_preimage, h2]; exact ⟨hz', hz⟩⟩, ?_, ?_, ?_⟩
  · exact ⟨(hu.isHolomorphicMap_chart z).1.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩,
      fun ζ hζ => (hu.isHolomorphicMap_chart z).2 ζ ⟨hζ.1, hζ.2.2⟩⟩
  · exact fun ζ hζ ζ' hζ' h => (chartAt ℂ z).symm.injOn hζ.1 hζ'.1
      (hi (hO' hζ.2.1) (hO' hζ'.2.1) h)
  · exact fun ζ hζ => hw _ (mem_image_of_mem _ hζ.2.2)

/-- **Two discs through a point with one branch** have the same points. -/
theorem eventually_exists_eq (hu : u.IsTamedCurve α X) (hu' : u'.IsTamedCurve α X)
    (hw : ∀ x ∈ u.image, w x ≠ 0) (hw' : ∀ x ∈ u'.image, w x ≠ 0) {z : u.Domain} {z' : u'.Domain}
    (hz : z ∈ u.interior) (hz' : z' ∈ u'.interior) (h : u.map z = u'.map z')
    (hi : ∃ O ∈ 𝓝 z, InjOn u.map O) (hi' : ∃ O ∈ 𝓝 z', InjOn u'.map O)
    (h1 : HasOneBranch X w (u.map z)) {O : Set u'.Domain} (hO : O ∈ 𝓝 z') :
    ∀ᶠ y in 𝓝[≠] z, ∃ y' ∈ O, u'.map y' = u.map y := by
  obtain ⟨N, hN, hi⟩ := hi
  obtain ⟨N', hN', hi'⟩ := hi'
  have h2 := h1 _ _ _ _ (hu.isSupportDisc hw hz hN hi) (hu'.isSupportDisc hw' hz' hN' hi')
    (by simp [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)])
    (by simp [(chartAt ℂ z').left_inv (mem_chart_source ℂ z'), h])
  refine eventually_nhdsNE_of_chartAt (P := fun y => ∃ y' ∈ O, u'.map y' = u.map y) ?_
  have h3 : u'.map '' O ∈ Filter.map (u'.map ∘ (chartAt ℂ z').symm) (𝓝[≠] (chartAt ℂ z' z')) := by
    refine mem_map.2 (mem_of_superset (nhdsWithin_le_nhds
      (((chartAt ℂ z').continuousAt_symm (mem_chart_target ℂ z')).preimage_mem_nhds
        (by rwa [(chartAt ℂ z').left_inv (mem_chart_source ℂ z')]))) fun ζ hζ =>
          mem_image_of_mem _ hζ)
  rw [← h2] at h3
  exact h3

/-- **A point with one branch** is taken only once. -/
theorem eq_of_hasOneBranch [T2Space M] (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
    (hw : ∀ x ∈ u.image, w x ≠ 0) {z z' : u.Domain} (hz : z ∈ u.interior) (hz' : z' ∈ u.interior)
    (h : u.map z = u.map z') (hi : ∃ O ∈ 𝓝 z, InjOn u.map O) (hi' : ∃ O ∈ 𝓝 z', InjOn u.map O)
    (h1 : HasOneBranch X w (u.map z)) : z = z' := by
  by_contra hne
  have := hu.2.1
  obtain ⟨U, U', hU, hU', hzU, hzU', hd⟩ := t2_separation hne
  have h2 := hu.eventually_exists_eq hu hw hw hz hz' h hi hi' h1
    (inter_mem (hU'.mem_nhds hzU') (hu.isOpen_interior.mem_nhds hz'))
  have h3 : (u.injectivePoints ∩ {z}ᶜ)ᶜ.Countable := by
    rw [compl_inter, compl_compl]
    exact (hu.countable_compl hX rfl).2.union (countable_singleton z)
  obtain ⟨y, ⟨⟨hy, hyi, -⟩, hyz⟩, h4, hyU⟩ := h3.dense_of_chartedSpace.inter_nhds_nonempty
    (inter_mem (eventually_nhdsWithin_iff.1 h2) (hU.mem_nhds hzU))
  obtain ⟨y', hy', h5⟩ := h4 hyz
  exact disjoint_left.1 hd hyU (hyi y' hy'.2 h5 ▸ hy'.1)

/-- **A curve is locally injective**, since the points with several branches are isolated. -/
theorem exists_injOn_of_hasOneBranch [T2Space M] (hX : IsInvariantStructure X)
    (hu : u.IsTamedCurve α X) (hw : ∀ x ∈ u.image, w x ≠ 0) {z : u.Domain} (hz : z ∈ u.interior)
    (h1 : ∀ᶠ x in 𝓝[≠] u.map z, HasOneBranch X w x) : ∃ O ∈ 𝓝 z, InjOn u.map O := by
  have h2 := hu.eventually_map_ne hX hz
  have h3 : Tendsto u.map (𝓝[≠] z) (𝓝[≠] u.map z) := tendsto_nhdsWithin_iff.2
    ⟨(hu.continuousAt hz).mono_left nhdsWithin_le_nhds, h2⟩
  have h4 := eventually_nhdsWithin_iff.1 ((h2.and (h3.eventually h1)).and
    ((hu.eventually_curveDeriv_ne_zero hX hz).and
      (eventually_nhdsWithin_of_eventually_nhds (hu.isOpen_interior.eventually_mem hz))))
  refine ⟨_, h4, fun y hy y' hy' h => ?_⟩
  by_cases hyz : y = z
  · subst hyz
    by_contra hne
    exact (hy' (Ne.symm hne)).1.1 h.symm
  by_cases hyz' : y' = z
  · subst hyz'
    exact ((hy hyz).1.1 h).elim
  obtain ⟨⟨-, h5⟩, h6, h7⟩ := hy hyz
  obtain ⟨-, h6', h7'⟩ := hy' hyz'
  exact hu.eq_of_hasOneBranch hX hw h7 h7' h (hu.exists_injOn hX h7 h6) (hu.exists_injOn hX h7' h6')
    h5

end Parametrisation.IsTamedCurve

variable [CompactSpace M] [T2Space M]

/-- **A current has finitely many multiple points**, if the short closed orbits are
nondegenerate. -/
theorem isResolution_of_isNondegenerateBelow (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    {L : ℝ} (hn : IsNondegenerateBelow α L) (hp : action α p < L) (hm : action α m < L)
    {v : ↥𝒞.support → Parametrisation M}
    (hv : ∀ k, (v k).IsTamedCurve α X ∧ (v k).image = k)
    (hpm : HasFamilyEnds α v (fun k => 𝒞 (k : Set (ℝ × M))) p m) : IsResolution α X p m 𝒞 v := by
  refine ⟨fun k => (hv k).1, fun k => (hv k).2, hpm, ?_⟩
  have hXi := hX.toIsInvariantStructure
  have h𝒞 : IsTamedCurrent α X p m 𝒞 := by
    obtain ⟨P, N, h1, h2, h3⟩ := hpm
    exact ⟨v, P, N, fun k => ⟨(hv k).1, (hv k).2, h1 k⟩, h2, h3⟩
  obtain ⟨c, N, d, A, φ, -, ht, hfar⟩ := h𝒞.exists_isTiledCurrent hα he hX
  obtain ⟨w, hw, hwS, hZ⟩ := ht.exists_tendstoCurve hα hX (h𝒞.isClosed hα)
  have hend (σ : ℤˣ) : HasCurveEnds α X w σ (if σ = 1 then p else m) := by
    refine hw.hasCurveEnds hα hX (fun _ => ht.isDiscCount) hn hZ ?_ ?_
      tendsto_natCast_atTop_atTop fun b hb _ => by simpa using hfar σ b hb
    all_goals split_ifs
    exacts [h𝒞.isOrbitSet.1, h𝒞.isOrbitSet.2, hp, hm]
  have hwv (k : ↥𝒞.support) : ∀ x ∈ (v k).image, w x ≠ 0 := fun x hx =>
    hwS.ge (currentWeight_ne_zero_iff.2 ⟨k, k.2, (hv k).2 ▸ hx⟩)
  refine (hw.finite_not_hasOneBranch hXi (hend 1) (hend (-1))).subset fun q hq h => hq ?_
  have hi (k : ↥𝒞.support) {z : (v k).Domain} (hz : z ∈ (v k).interior) :=
    (hv k).1.exists_injOn_of_hasOneBranch hXi (hwv k) hz (hw.eventually_hasOneBranch hXi _)
  intro ⟨k, z⟩ ⟨hz, hzq⟩ ⟨k', z'⟩ ⟨hz', hzq'⟩
  obtain rfl : k = k' := by
    have h1 := (hv k).1.eventually_exists_eq (hv k').1 (hwv k) (hwv k') hz hz'
      (hzq.trans hzq'.symm) (hi k hz) (hi k' hz') (hzq.symm ▸ h)
      ((hv k').1.isOpen_interior.mem_nhds hz')
    have h2 := (hv k).1.image_eq_of_eventually hXi (hv k').1 hz
      ((eventually_nhdsWithin_iff.1 h1).mono fun y hy => ?_)
    · exact Subtype.ext ((hv k).2.symm.trans (h2.trans (hv k').2))
    · by_cases hyz : y = z
      · exact ⟨z', hz', by rw [hyz]; exact hzq'.trans hzq.symm⟩
      · exact hy hyz
  exact congrArg (Sigma.mk k) ((hv k).1.eq_of_hasOneBranch hXi (hwv k) hz hz' (hzq.trans hzq'.symm)
    (hi k hz) (hi k hz') (hzq.symm ▸ h))

/-- **A current has finitely many multiple points.** -/
theorem isResolution_of_isTamedCurve (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hn : IsNondegenerateReeb α) {v : ↥𝒞.support → Parametrisation M}
    (hv : ∀ k, (v k).IsTamedCurve α X ∧ (v k).image = k)
    (hpm : HasFamilyEnds α v (fun k => 𝒞 (k : Set (ℝ × M))) p m) : IsResolution α X p m 𝒞 v :=
  isResolution_of_isNondegenerateBelow hα he hX
    (isNondegenerateBelow_of_isNondegenerateReeb hn (max (action α p) (action α m) + 1))
    ((le_max_left _ _).trans_lt (lt_add_one _)) ((le_max_right _ _).trans_lt (lt_add_one _)) hv hpm

/-- **A current in a symplectisation** has finitely many multiple points. -/
theorem Parametrises.finite_multiple (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) {v : ↥𝒞.support → Parametrisation M}
    (hv : Parametrises α J p m 𝒞 v) : {q | ¬ (fibre v q).Subsingleton}.Finite :=
  (isResolution_of_isTamedCurve hα he (isTamedStructure_complexStructure hα hJ) hn
    (fun k => ⟨(hv.isCurve k).isTamedCurve hα hJ, hv.image_eq k⟩) hv.exists_ends).finite_multiple

end EmbeddedContact
