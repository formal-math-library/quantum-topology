/-
Trivialisations of flat bundles from a compact cover, and from neighbourhoods of all points.
-/
import Canon.Lemmas.Checks.HitchinSingular.StarFrames

/-!
# Gluing of flat trivialisations

## Main results

* `HitchinSingular.exists_isFlatFrame_of_isCompact`: a flat bundle over an open set `I` is trivial
  over the part of `I` in the image of a compact set when its pullback is and the fibres are
  connected.
* `HitchinSingular.exists_isFlatFrame_of_forall`: a flat bundle over a subset `I` of a compact space
  whose flat bundles are trivial is trivial when it is near every point of the space, if these
  points have small neighbourhoods with a connected part in `I`.
-/

open Filter Set Topology FurtherTheory.Faithful

namespace HitchinSingular

variable {X M A : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M] [CommGroup A]
  {I : Set M} {c : M → M → A}

/-- **Descent of trivialisations** along the map of a compact set. -/
theorem exists_isFlatFrame_of_isCompact {K : Set X} (hK : IsCompact K) {f : X → M}
    (hf : ContinuousOn f K) (hI : IsOpen I) (hKI : IsFlatAcyclic A (K ∩ f ⁻¹' I))
    (hfib : ∀ y ∈ I, IsPreconnected (K ∩ f ⁻¹' {y})) (hc : IsFlatCocycle c I) :
    ∃ b, IsFlatFrame c (f '' K ∩ I) b := by
  obtain ⟨b, hb⟩ := hKI _ (hc.comp (hf.mono inter_subset_left) fun w hw => hw.2)
  have hbK : ∀ w ∈ K, f w ∈ I → ∀ᶠ w' in 𝓝[K] w, b w * c (f w) (f w') = b w' := fun w hw hwI => by
    obtain ⟨O, hO, h⟩ := hb w ⟨hw, hwI⟩
    rw [nhdsWithin_inter_of_mem' (hf w hw (hI.mem_nhds hwI))] at hO
    filter_upwards [hO] with w' hw' using h w (mem_of_mem_nhdsWithin hw hO) w' hw'
  have hfib' : ∀ w ∈ K, ∀ w' ∈ K, f w = f w' → f w ∈ I → b w = b w' := fun w hw w' hw' h hwI => by
    refine eq_of_isPreconnected (hfib _ hwI) (fun v hv => ⟨{v' | b v' = b v}, ?_, fun p hp => hp⟩)
      ⟨hw, rfl⟩ ⟨hw', h.symm⟩
    have h1 : f v ∈ I := (show f v = f w from hv.2) ▸ hwI
    filter_upwards [nhdsWithin_mono v inter_subset_left (hbK v hv.1 h1), self_mem_nhdsWithin]
      with v' h2 h3
    rw [show f v' = f v from h3.2.trans hv.2.symm, hc.self h1, mul_one] at h2
    exact h2.symm
  have hb' : ∀ y, ∃ a, y ∈ I → ∀ w ∈ K, f w = y → b w = a := fun y => by
    by_cases h : ∃ w ∈ K, f w = y
    · obtain ⟨w, hw, rfl⟩ := h
      exact ⟨b w, fun hwI w' hw' h => (hfib' w hw w' hw' h.symm hwI).symm⟩
    · exact ⟨1, fun _ w hw hwy => absurd ⟨w, hw, hwy⟩ h⟩
  choose b' hb' using hb'
  refine ⟨b', fun x hx => ?_⟩
  obtain ⟨O, hO, h⟩ := hc x hx.2
  have key : ∀ᶠ y in 𝓝 x, ∀ w ∈ K, w ∈ K → f w = y → b w = b' x * c x y := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    rw [nhds_prod_eq]
    by_cases hwx : f w = x
    · have h1 := eventually_nhdsWithin_iff.1 (hbK w hw (hwx ▸ hx.2))
      filter_upwards [h1.prod_inr (𝓝 x)] with p h2 h3 h4
      rw [← h2 h3, h4, hwx, hb' x hx.2 w hw hwx]
    · obtain ⟨U, V, hU, hV, hwU, hxV, hUV⟩ := t2_separation hwx
      have h1 := eventually_nhdsWithin_iff.1 (hf w hw (hU.mem_nhds hwU))
      filter_upwards [h1.prod_inr (𝓝 x), (hV.eventually_mem hxV).prod_inl (𝓝 w)] with p h2 h3 h4 h5
      exact absurd (h5 ▸ h3) (disjoint_left.1 hUV (h2 h4))
  have hOx : O ∈ 𝓝[f '' K ∩ I] x := nhdsWithin_mono x inter_subset_right hO
  refine ⟨_, inter_mem (inter_mem hOx self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds key), ?_⟩
  have hb : ∀ y ∈ f '' K ∩ I, (∀ w ∈ K, w ∈ K → f w = y → b w = b' x * c x y) →
      b' y = b' x * c x y := by
    rintro y ⟨⟨w, hw, rfl⟩, hy⟩ h1
    rw [← hb' _ hy w hw rfl, h1 w hw hw rfl]
  rintro p ⟨⟨hpO, hpK⟩, hp⟩ q ⟨⟨hqO, hqK⟩, hq⟩
  rw [hb p hpK hp, hb q hqK hq, mul_assoc, h x (mem_of_mem_nhdsWithin hx.2 hO) p hpO q hqO]

/-- **Gluing of trivialisations** near all points of a compact space. -/
theorem exists_isFlatFrame_of_forall [CompactSpace M] [LocallyConnectedSpace M]
    (hM : IsFlatAcyclic A (univ : Set M))
    (hd : Dense I) (hI : ∀ m, ∀ O ∈ 𝓝 m, ∃ C ∈ 𝓝[I] m, IsPreconnected C ∧ C ⊆ O ∩ I)
    (hc : ∀ m : M, ∃ O ∈ 𝓝 m, ∃ b, IsFlatFrame c (O ∩ I) b) :
    ∃ b, IsFlatFrame c I b := by
  have hc' : ∀ m : M, ∃ O b, IsOpen O ∧ m ∈ O ∧ IsFlatFrame c (O ∩ I) b := fun m => by
    obtain ⟨O, hO, b, hb⟩ := hc m
    exact ⟨interior O, b, isOpen_interior, mem_interior_iff_mem_nhds.2 hO,
      hb.mono (inter_subset_inter_left _ interior_subset)⟩
  choose O b hO hmO hb using hc'
  have hne : ∀ m, (𝓝[I] m).NeBot := fun m => mem_closure_iff_nhdsWithin_neBot.1 (hd m)
  -- the quotients of two trivialisations are constant near every point
  have key : ∀ x y p, ∃ k, p ∈ O x ∩ O y → ∀ᶠ q in 𝓝[I] p, b x q / b y q = k := fun x y p => by
    by_cases hp : p ∈ O x ∩ O y
    · obtain ⟨C, hC, hCc, hCO⟩ := hI p _ (((hO x).inter (hO y)).mem_nhds hp)
      have := hne p
      obtain ⟨z, hz⟩ := Filter.nonempty_of_mem hC
      refine ⟨b x z / b y z, fun _ => mem_of_superset hC fun q hq => ?_⟩
      exact div_eq_of_isFlatFrame hCc ((hb x).mono fun w hw => ⟨(hCO hw).1.1, (hCO hw).2⟩)
        ((hb y).mono fun w hw => ⟨(hCO hw).1.2, (hCO hw).2⟩) hq hz
    · exact ⟨1, fun h => absurd h hp⟩
  choose t ht using key
  have ht' : ∀ x y, ∀ p ∈ O x ∩ O y, ∀ᶠ q in 𝓝 p, t x y q = t x y p := fun x y p hp => by
    filter_upwards [eventually_nhds_nhdsWithin.2 (ht x y p hp),
      ((hO x).inter (hO y)).mem_nhds hp] with q hq hq'
    have := hne q
    obtain ⟨z, h1, h2⟩ := ((ht x y q hq').and hq).exists
    exact h1.symm.trans h2
  have ht'' : ∀ x y z, ∀ p ∈ O x ∩ O y ∩ O z, t x z p / t y z p = t x y p := fun x y z p hp => by
    have := hne p
    obtain ⟨q, h1, h2, h3⟩ := ((ht x z p ⟨hp.1.1, hp.2⟩).and ((ht y z p ⟨hp.1.2, hp.2⟩).and
      (ht x y p hp.1))).exists
    rw [← h1, ← h2, ← h3, div_div_div_cancel_right]
  obtain ⟨B, hB⟩ := exists_flatSection hM hO hmO (β := fun x q => t x q q) fun x y p hp => by
    filter_upwards [ht' x y p hp, ((hO x).inter (hO y)).mem_nhds hp] with q hq hq'
    rw [ht'' x y q q ⟨hq', hmO q⟩, ht'' x y p p ⟨hp, hmO p⟩, hq]
  refine ⟨fun q => b q q * B q, fun x hx => ?_⟩
  obtain ⟨N, hN, h⟩ := hb x x ⟨hmO x, hx⟩
  rw [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
    ((hO x).mem_nhds (hmO x)))] at hN
  have hx' : ∀ᶠ q in 𝓝[I] x, b q q * B q = b x q * (B x / t x x x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hB x x (hmO x)),
      mem_nhdsWithin_of_mem_nhds ((hO x).mem_nhds (hmO x))] with q hq h1 h2
    rw [← h1, ← (ht x q q ⟨h2, hmO q⟩).self_of_nhdsWithin hq, div_div_eq_mul_div, mul_div_cancel,
      mul_comm]
  refine ⟨N ∩ {q | b q q * B q = b x q * (B x / t x x x)}, inter_mem hN hx', ?_⟩
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
  exact (congrArg (· * c p q) hp').trans
    ((mul_right_comm _ _ _).trans ((congrArg (· * _) (h p hp q hq)).trans hq'.symm))

end HitchinSingular
