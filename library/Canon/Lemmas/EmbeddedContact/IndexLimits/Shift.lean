/-
The relative intersection number of two surfaces from those with cylinders over orbits.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Translates
import Canon.Lemmas.EmbeddedContact.IndexLimits.Ends
import Canon.Lemmas.EmbeddedContact.IndexLimits.Symmetry
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Intersections with a far translate

Move one of two punctured surfaces far up the line.  Then the other one meets only its lower ends
and has only its upper ends met by it, so that all intersections are intersections with covers of
cylinders over orbits.

## Main definitions

* `EmbeddedContact.IsEndNhd v Q N p σ V`: a neighbourhood `V` of the puncture `p` of the surface `v`
  in which the surface is near its end.

## Main results

* `EmbeddedContact.eventually_hasIntersectionNumber_biUnion`: the intersections of a surface with
  the far ends of another one.
* `EmbeddedContact.HasRelativeIntersection.eq_sum`: the relative intersection number of two surfaces
  from those with the cylinders over the orbits at their ends.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- Finitely many points have disjoint neighbourhoods in given ones. -/
theorem exists_pairwiseDisjoint_nhds {D : Type*} [TopologicalSpace D] [T2Space D] [CompactSpace D]
    (A : Finset D) {S : D → Set D} (h : ∀ p ∈ A, S p ∈ 𝓝 p) : ∃ V : D → Set D,
      (A : Set D).PairwiseDisjoint V ∧
        ∀ p ∈ A, IsOpen (V p) ∧ p ∈ V p ∧ V p ⊆ S p ∧ closure (V p) \ {p} ⊆ (A : Set D)ᶜ := by
  obtain ⟨U, hU, hUd⟩ := A.finite_toSet.t2_separation
  have h1 (p : D) (hp : p ∈ A) : ∃ V : Set D, IsOpen V ∧ p ∈ V ∧ closure V ⊆ U p ∩ S p := by
    obtain ⟨W, hW, hWc, hWS⟩ :=
      exists_mem_nhds_isClosed_subset (inter_mem ((hU p).2.mem_nhds (hU p).1) (h p hp))
    exact ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW,
      (closure_minimal interior_subset hWc).trans hWS⟩
  choose! V hV hpV hVS using h1
  refine ⟨V, hUd.mono_on fun p hp => subset_closure.trans ((hVS p hp).trans inter_subset_left),
    fun p hp => ⟨hV p hp, hpV p hp, subset_closure.trans ((hVS p hp).trans inter_subset_right),
      fun q hq hqA => ?_⟩⟩
  exact disjoint_left.1 (hUd hp hqA (Ne.symm hq.2)) (hVS p hp hq.1).1 (hU q).1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {q : ℤ}
  {x y : Set M → ℤ}

/-- The set `V` is an open neighbourhood of the puncture `p` of the surface `v` and not near other
punctures.  Over `V` the surface has heights of the sign `σ`, and the map `Q` of `M` takes it to
`N`. -/
structure IsEndNhd (v : Parametrisation M) (Q : M → M) (N : Set M) (p : v.Domain) (σ : ℤˣ)
    (V : Set v.Domain) : Prop where
  isOpen : IsOpen V
  mem : p ∈ V
  closure_subset : closure V \ {p} ⊆ v.interior
  mem_of_mem {z : v.Domain} : z ∈ V \ {p} → Q (v.map z).2 ∈ N
  pos {z : v.Domain} : z ∈ V \ {p} → 0 < ((σ : ℤ) : ℝ) * (v.map z).1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [T2Space M] in
/-- The punctures of a surface have disjoint neighbourhoods in which the surface is near its ends,
and its heights elsewhere are bounded. -/
theorem exists_isEndNhd [T2Space v.Domain] [CompactSpace v.Domain]
    (hv : ContinuousOn v.map v.interior) {σ : v.Domain → ℤˣ} {C : v.Domain → Set M}
    (hC : ∀ p ∈ v.punctures, TendsToEnd (fun _ => v.map) p (σ p) (C p)) {Q : M → M}
    (hQ : Continuous Q) {N : Set M} (hN : IsOpen N)
    (hCN : ∀ p ∈ v.punctures, ∀ x ∈ C p, Q x ∈ N) :
    ∃ (V : v.Domain → Set v.Domain) (H : ℝ), (v.punctures : Set v.Domain).PairwiseDisjoint V ∧
      (∀ p ∈ v.punctures, IsEndNhd v Q N p (σ p) (V p)) ∧ IsCompact (⋃ p ∈ v.punctures, V p)ᶜ ∧
        ∀ z ∈ (⋃ p ∈ v.punctures, V p)ᶜ, z ∈ v.interior ∧ |(v.map z).1| ≤ H := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨V, hVd, hV⟩ := exists_pairwiseDisjoint_nhds v.punctures
    (S := fun p => {z | z ≠ p → Q (v.map z).2 ∈ N ∧ 0 < ((σ p : ℤ) : ℝ) * (v.map z).1})
    fun p hp => eventually_nhdsWithin_iff.1 ((((hC p hp).near
      ((hN.preimage hQ).mem_nhdsSet.2 (hCN p hp))).and ((hC p hp).height 0)).mono fun z hz =>
        ⟨hz.1 0 h0, hz.2 0 h0⟩)
  have hK : IsCompact (⋃ p ∈ v.punctures, V p)ᶜ :=
    (isOpen_biUnion fun p hp => (hV p hp).1).isClosed_compl.isCompact
  have hKv : (⋃ p ∈ v.punctures, V p)ᶜ ⊆ v.interior := fun z hz hzp =>
    hz (mem_biUnion (x := z) hzp (hV z hzp).2.1)
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn (hv.mono hKv).fst
  exact ⟨V, H, hVd, fun p hp => ⟨(hV p hp).1, (hV p hp).2.1, (hV p hp).2.2.2,
    fun hz => ((hV p hp).2.2.1 hz.1 hz.2).1, fun hz => ((hV p hp).2.2.1 hz.1 hz.2).2⟩, hK,
      fun z hz => ⟨hKv hz, hH z hz⟩⟩

/-- **Far ends of one sign** meet a surface in covers of cylinders. -/
theorem eventually_hasIntersectionNumber_biUnion {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [T2Space D] [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × M} {U K : Set D} (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : IsFramedSurface α ψ v) {σ : v.Domain → ℤˣ} {C : v.Domain → Set M} {k : v.Domain → ℕ}
    (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (k p)) {Q : M → M}
    (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q) {N : Set M} (hN : IsOpen N)
    (hgN : ∀ z ∈ U, (g z).2 ∈ N → z ∈ K) (hCN : ∀ p ∈ v.punctures, ∀ x ∈ C p, Q x ∈ N)
    {V : v.Domain → Set v.Domain} (hVd : (v.punctures : Set v.Domain).PairwiseDisjoint V)
    (hV : ∀ p ∈ v.punctures, IsEndNhd v Q N p (σ p) (V p)) {τ : ℤˣ}
    (hx : ∀ p ∈ v.punctures, σ p = τ → ∃ γ T, IsReebOrbit α γ T ∧ range γ = C p ∧
      HasIntersectionNumber α (U ×ˢ (orbitCylinder γ T).interior) g ((orbitCylinder γ T).moved Q)
        (x (C p))) :
    ∀ᶠ c : ℝ in atTop, HasIntersectionNumber α
      (⋃ p ∈ v.punctures.filter (σ · = τ), U ×ˢ (V p \ {p})) g
        (fun w => raise (-((τ : ℤ) * c)) (v.moved Q w))
          (∑ p ∈ v.punctures with σ p = τ, k p * x (C p)) := by
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv
  have h1 := (Finset.eventually_all (v.punctures.filter (σ · = τ))).2 fun p hp => by
    obtain ⟨hp, hσ⟩ := Finset.mem_filter.1 hp
    obtain ⟨γ, T, h1, h2, h3⟩ := hx p hp hσ
    have h4 : v.IsEnd α p τ (range γ) (k p) := by
      rw [h2, ← hσ]
      exact hC p hp
    exact h4.eventually_hasIntersectionNumber hα he hU hg hK hKU hv h1 hQ (N := N)
      (hN.mem_nhdsSet.2 (by
        rintro _ ⟨z, hz, rfl⟩
        exact hCN p hp z (h2 ▸ hz))) hgN (hV p hp).isOpen (hV p hp).mem (hV p hp).closure_subset
      (fun w hw => (hV p hp).mem_of_mem hw) h3
  filter_upwards [h1] with c hc
  exact HasIntersectionNumber.biUnion (fun p hp p' hp' hpp' => (Disjoint.set_prod_right
    ((hVd (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp').1 hpp').mono sdiff_subset
      sdiff_subset) U U)) hc

/-- **A surface and a far translate of another one** meet in covers of cylinders. -/
theorem eq_sum_of_isEnd (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) {σ : u.Domain → ℤˣ}
    {C : u.Domain → Set M} {k : u.Domain → ℕ} {σ' : v.Domain → ℤˣ} {C' : v.Domain → Set M}
    {k' : v.Domain → ℕ} (hC : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (k p))
    (hC' : ∀ p ∈ v.punctures, v.IsEnd α p (σ' p) (C' p) (k' p)) {Q : M → M}
    (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q)
    (hd : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, ∀ x ∈ C' p', Q x ∉ C p)
    (h : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved Q) q)
    (hx : ∀ p ∈ v.punctures, σ' p = -1 → ∃ γ T, IsReebOrbit α γ T ∧ range γ = C' p ∧
      HasIntersectionNumber α (u.interior ×ˢ (orbitCylinder γ T).interior) u.map
        ((orbitCylinder γ T).moved Q) (x (C' p)))
    (hy : ∀ p ∈ u.punctures, σ p = 1 → ∃ γ T, IsReebOrbit α γ T ∧ range γ = C p ∧
      HasIntersectionNumber α ((orbitCylinder γ T).interior ×ˢ v.interior) (orbitCylinder γ T).map
        (v.moved Q) (y (C p))) :
    q = ∑ p ∈ v.punctures with σ' p = -1, k' p * x (C' p) +
      ∑ p ∈ u.punctures with σ p = 1, k p * y (C p) := by
  have horbit {w : Parametrisation M} {p : w.Domain} {τ : ℤˣ} {B : Set M} {m : ℕ}
      (h : w.IsEnd α p τ B m) : TendsToEnd (fun _ => w.map) p τ B ∧ IsCompact B := by
    refine ⟨h.tendsToEnd hα, isCompact_of_mem_reebOrbits hα ?_⟩
    obtain ⟨-, γ, T, -, hγ, hB, -⟩ := h
    exact ⟨γ, T, hγ, hB⟩
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv
  have hvQ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (v.moved Q) v.interior :=
    (contMDiff_fst.comp_contMDiffOn hvs).prodMk
      (hQ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hvs))
  -- disjoint neighbourhoods of the orbits and of the moved orbits
  obtain ⟨N, N', hN, hN', hCN, hCN', hNN⟩ := SeparatedNhds.of_isCompact_isCompact
    (u.punctures.isCompact_biUnion fun p hp => (horbit (hC p hp)).2)
    (v.punctures.isCompact_biUnion fun p hp => (horbit (hC' p hp)).2.image hQ.continuous)
    (disjoint_left.2 fun z hz hz' => by
      obtain ⟨p, hp, h1⟩ := mem_iUnion₂.1 hz
      obtain ⟨p', hp', z, h2, rfl⟩ := mem_iUnion₂.1 hz'
      exact hd p hp p' hp' z h2 h1)
  have hCN1 : ∀ p ∈ u.punctures, ∀ x ∈ C p, id x ∈ N := fun p hp x hx =>
    hCN (mem_iUnion₂.2 ⟨p, hp, hx⟩)
  have hCN2 : ∀ p ∈ v.punctures, ∀ x ∈ C' p, Q x ∈ N' := fun p hp x hx =>
    hCN' (mem_iUnion₂.2 ⟨p, hp, mem_image_of_mem Q hx⟩)
  obtain ⟨V, H, hVd, hV, hK, hKH⟩ := exists_isEndNhd hus.continuousOn
    (fun p hp => (horbit (hC p hp)).1) continuous_id hN hCN1
  obtain ⟨V', H', hVd', hV', hK', hKH'⟩ := exists_isEndNhd hvs.continuousOn
    (fun p hp => (horbit (hC' p hp)).1) hQ.continuous hN' hCN2
  have hmem {z : u.Domain} (hz : z ∈ u.interior) (hzN : (u.map z).2 ∈ N') :
      z ∈ (⋃ p ∈ u.punctures, V p)ᶜ := fun h => by
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 hNN ((hV p hp).mem_of_mem ⟨hzp, fun h => hz (h ▸ hp)⟩) hzN
  have hmem' {w : v.Domain} (hw : w ∈ v.interior) (hwN : (v.moved Q w).2 ∈ N) :
      w ∈ (⋃ p ∈ v.punctures, V' p)ᶜ := fun h => by
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 hNN hwN ((hV' p hp).mem_of_mem ⟨hwp, fun h => hw (h ▸ hp)⟩)
  have h1 := eventually_hasIntersectionNumber_biUnion hα he u.isOpen_interior hus hK
    (fun z hz => (hKH z hz).1) hv hC' hQ hN' (fun z hz => hmem hz) hCN2 hVd' hV' hx
  have h2 := eventually_hasIntersectionNumber_biUnion hα he v.isOpen_interior hvQ hK'
    (fun z hz => (hKH' z hz).1) hu hC contMDiff_id hN (fun z hz => hmem' hz) hCN1 hVd hV
      fun p hp hσ => by
        obtain ⟨γ, T, hγ, hC, h2⟩ := hy p hp hσ
        exact ⟨γ, T, hγ, hC, preimage_swap_prod _ _ ▸ h2.swap⟩
  obtain ⟨c, ⟨h1, h2⟩, hc⟩ := ((h1.and h2).and (eventually_gt_atTop (|H| + |H'|))).exists
  let F (t : ℝ) (w : v.Domain) : ℝ × M := ((v.map w).1 + t * c, Q (v.map w).2)
  let U₁ : Set (u.Domain × v.Domain) :=
    ⋃ p ∈ v.punctures.filter (σ' · = -1), u.interior ×ˢ (V' p \ {p})
  let U₂ : Set (u.Domain × v.Domain) :=
    ⋃ p ∈ u.punctures.filter (σ · = 1), (V p \ {p}) ×ˢ v.interior
  have h3 : HasIntersectionNumber α U₁ u.map (F 1)
      (∑ p ∈ v.punctures with σ' p = -1, k' p * x (C' p)) :=
    h1.congr (fun _ _ => rfl) fun r _ => by simp [F, raise, Parametrisation.moved]
  have h4 : HasIntersectionNumber α U₂ u.map (F 1)
      (∑ p ∈ u.punctures with σ p = 1, k p * y (C p)) := by
    have h5 := (h2.swap.raise c).congr (f := u.map) (f' := F 1) (fun r _ => ?_) fun r _ => ?_
    · convert h5 using 1
      simp [U₂, preimage_iUnion, preimage_swap_prod]
    · simp [raise, Parametrisation.moved]
    · simp [F, raise, Parametrisation.moved]
  have hS := u.isOpen_interior.prod v.isOpen_interior
  have hF : ContinuousOn (fun r : ℝ × v.Domain => F r.1 r.2) (Icc 0 1 ×ˢ v.interior) := by
    have h5 := hvs.continuousOn.comp (f := fun r : ℝ × v.Domain => r.2) (s := Icc 0 1 ×ˢ v.interior)
      continuousOn_snd fun r hr => hr.2
    exact (h5.fst.add (by fun_prop)).prodMk (hQ.continuous.comp_continuousOn h5.snd)
  have huc : ContinuousOn (fun r : ℝ × u.Domain => u.map r.2) (Icc 0 1 ×ˢ u.interior) :=
    hus.continuousOn.comp continuousOn_snd fun r hr => hr.2
  have hQc := hQ.continuous.comp (continuous_snd (X := ℝ))
  have hFe : ∀ p ∈ v.punctures,
      TendsToEnd F p (σ' p) ((fun r : ℝ × M => Q r.2) '' (Icc 0 1 ×ˢ C' p)) ∧
        IsCompact ((fun r : ℝ × M => Q r.2) '' (Icc 0 1 ×ˢ C' p)) := fun p hp =>
    ⟨((horbit (hC' p hp)).1.add c).map (Q := fun _ => Q) hQc,
      (isCompact_Icc.prod (horbit (hC' p hp)).2).image hQc⟩
  have hFd : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' →
      Disjoint (C p) ((fun r : ℝ × M => Q r.2) '' (Icc 0 1 ×ˢ C' p')) := fun p hp p' hp' _ =>
    disjoint_left.2 (by
      rintro _ h5 ⟨r, hr, rfl⟩
      exact hd p hp p' hp' r.2 hr.2 h5)
  have h5 : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (F 1) q :=
    HasIntersectionNumber.of_tendsToEnd (G := fun _ => u.map) huc hF
      (fun p hp => horbit (hC p hp)) hFe hFd
      (h.congr (fun _ _ => rfl) fun r _ => by simp [F, Parametrisation.moved])
  have h6 := isCompact_setOf_eq_at (G := fun _ => u.map) huc hF (fun p hp => horbit (hC p hp)) hFe
    hFd (right_mem_Icc.2 zero_le_one)
  have hU₁S : U₁ ⊆ u.interior ×ˢ v.interior := iUnion₂_subset fun p hp r hr =>
    ⟨hr.1, (hV' p (Finset.mem_filter.1 hp).1).closure_subset ⟨subset_closure hr.2.1, hr.2.2⟩⟩
  have hU₂S : U₂ ⊆ u.interior ×ˢ v.interior := iUnion₂_subset fun p hp r hr =>
    ⟨(hV p (Finset.mem_filter.1 hp).1).closure_subset ⟨subset_closure hr.1.1, hr.1.2⟩, hr.2⟩
  have hU₁ : IsOpen U₁ := isOpen_biUnion fun p hp => u.isOpen_interior.prod
    ((hV' p (Finset.mem_filter.1 hp).1).isOpen.sdiff isClosed_singleton)
  have hU₂ : IsOpen U₂ := isOpen_biUnion fun p hp =>
    ((hV p (Finset.mem_filter.1 hp).1).isOpen.sdiff isClosed_singleton).prod v.isOpen_interior
  have hU₂N {r : u.Domain × v.Domain} (hr : r ∈ U₂) : (u.map r.1).2 ∉ N' := fun h => by
    obtain ⟨p, hp, hr⟩ := mem_iUnion₂.1 hr
    exact disjoint_left.1 hNN ((hV p (Finset.mem_filter.1 hp).1).mem_of_mem hr.1) h
  have hU₁N {r : u.Domain × v.Domain} (hr : r ∈ U₁) (h : u.map r.1 = F 1 r.2) :
      (u.map r.1).2 ∈ N' := by
    obtain ⟨p, hp, hr⟩ := mem_iUnion₂.1 hr
    exact h ▸ (hV' p (Finset.mem_filter.1 hp).1).mem_of_mem hr.2
  have hcase {r : u.Domain × v.Domain} (hr : r ∈ u.interior ×ˢ v.interior)
      (h : u.map r.1 = F 1 r.2) : r ∈ U₁ ∪ U₂ := by
    have h7 : (u.map r.1).1 = (v.map r.2).1 + c := by simpa [F] using congrArg Prod.fst h
    have h8 : (u.map r.1).2 = Q (v.map r.2).2 := congrArg Prod.snd h
    have h9 := le_abs_self H
    have h10 := le_abs_self H'
    by_cases hrV : r.1 ∈ (⋃ p ∈ u.punctures, V p)ᶜ
    · have h11 := abs_le.1 (hKH _ hrV).2
      have hrV' : r.2 ∈ ⋃ p ∈ v.punctures, V' p := by
        by_contra h12
        have h13 := abs_le.1 (hKH' _ h12).2
        linarith
      obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hrV'
      have hrp' : r.2 ∈ V' p \ {p} := ⟨hrp, fun h => hr.2 (h ▸ hp)⟩
      have h12 := (hV' p hp).pos hrp'
      refine .inl (mem_biUnion (x := p) (Finset.mem_filter.2 ⟨hp, ?_⟩) ⟨hr.1, hrp'⟩)
      refine (Int.units_eq_one_or (σ' p)).resolve_left fun h13 => ?_
      rw [h13, Units.val_one, Int.cast_one, one_mul] at h12
      linarith [abs_nonneg H']
    · obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 (not_not.1 hrV)
      have hrp' : r.1 ∈ V p \ {p} := ⟨hrp, fun h => hr.1 (h ▸ hp)⟩
      have h11 : Q (v.map r.2).2 ∈ N := h8 ▸ (hV p hp).mem_of_mem hrp'
      have h11 := abs_le.1 (hKH' _ (hmem' hr.2 h11)).2
      have h12 := (hV p hp).pos hrp'
      refine .inr (mem_biUnion (x := p) (Finset.mem_filter.2 ⟨hp, ?_⟩) ⟨hrp', hr.2⟩)
      refine (Int.units_eq_one_or (σ p)).resolve_right fun h13 => ?_
      rw [h13, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h12
      linarith [abs_nonneg H]
  have hcont : ContinuousOn (fun r : u.Domain × v.Domain => (u.map r.1, F 1 r.2))
      (u.interior ×ˢ v.interior) :=
    (hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (hF.comp (f := fun r : u.Domain × v.Domain => ((1 : ℝ), r.2)) (by fun_prop) fun r hr =>
        ⟨right_mem_Icc.2 zero_le_one, hr.2⟩)
  have h7 := h3.restrict (Ω := U₁ ∩ {r | (u.map r.1).2 ∈ N'})
    ((hcont.mono hU₁S).fst.snd.isOpen_inter_preimage hU₁ hN') hU₁ inter_subset_left
    (hcont.mono hU₁S) (by
      convert h6.inter_right hU₂.isClosed_compl using 1
      ext r
      exact ⟨fun hr => ⟨⟨hU₁S hr.1, hr.2⟩, fun h => hU₂N h (hU₁N hr.1 hr.2)⟩, fun hr =>
        ⟨(hcase hr.1.1 hr.1.2).resolve_right hr.2, hr.1.2⟩⟩) fun r hr h => ⟨hr, hU₁N hr h⟩
  exact HasIntersectionNumber.unique hα he hS hcont h5 ((h7.add (disjoint_left.2 fun r hr hr' =>
    hU₂N hr' hr.2) h4).mono (union_subset (inter_subset_left.trans hU₁S) hU₂S) fun r hr h =>
      (hcase hr h).imp_left fun h' => ⟨h', hU₁N h' h⟩)

/-- An orbit at an end is counted. -/
theorem mem_support_sum_single {ι X : Type*} {s : Finset ι} {C : ι → X} {k : ι → ℕ} {p : ι}
    (hp : p ∈ s) (hk : 0 < k p) : C p ∈ (∑ p ∈ s, Finsupp.single (C p) (k p)).support := by
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  intro h
  have h1 := Finset.sum_eq_zero_iff.1 h p hp
  rw [Finsupp.single_eq_same] at h1
  exact hk.ne' h1

/-- **The relative intersection number of two surfaces** comes from the lower ends of the second one
and the upper ends of the first one, since these are the parts that meet after the second surface is
moved far up: each end at the orbit `C` counts like a cover of the cylinder over `C`. -/
theorem HasRelativeIntersection.eq_sum (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (h : HasRelativeIntersection α ψ u v q) {P N P' N' : Set M →₀ ℕ} (hu : u.HasEnds α P N)
    (hv : v.HasEnds α P' N')
    (hx : ∀ C ∈ N'.support, ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ u (orbitCylinder γ T) (x C))
    (hy : ∀ C ∈ P.support, ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ v (orbitCylinder γ T) (y C)) :
    q = N'.sum (fun C k => k * x C) + P.sum fun C k => k * y C := by
  obtain ⟨σ, C, k, hC, rfl, rfl⟩ := hu
  obtain ⟨σ', C', k', hC', rfl, rfl⟩ := hv
  obtain ⟨Q, hQ, -⟩ := h.exists_isMotion hα
  have hsum {ι : Type} {s : Finset ι} {C : ι → Set M} {k : ι → ℕ} {x : Set M → ℤ} :
      (∑ p ∈ s, Finsupp.single (C p) (k p)).sum (fun C k => k * x C) = ∑ p ∈ s, k p * x (C p) := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; push_cast; ring)]
    simp
  have horbit {w : Parametrisation M} {p : w.Domain} {τ : ℤˣ} {B : Set M} {m : ℕ}
      (h : w.IsEnd α p τ B m) : B ∈ reebOrbits α := by
    obtain ⟨-, γ, T, -, hγ, hB, -⟩ := h
    exact ⟨γ, T, hγ, hB⟩
  have hd := (Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' => by
      obtain ⟨_, B, _, h1, h2, -⟩ := h.2.1.2.2.2.2 p' hp'
      obtain ⟨-, rfl, -⟩ := h1.unique (hC' p' hp')
      exact hQ.eventually_notMem hα (horbit (hC p hp)) (horbit h1) h2
  -- one short motion for all ends
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ v.punctures, σ' p = -1 → ∃ γ T, IsReebOrbit α γ T ∧
      range γ = C' p ∧ HasIntersectionNumber α (u.interior ×ˢ (orbitCylinder γ T).interior) u.map
        ((orbitCylinder γ T).moved (Q ε)) (x (C' p)) :=
    (Finset.eventually_all _).2 fun p hp => eventually_imp_distrib_left.2 fun hσ => by
      obtain ⟨γ, T, hγ, hγC, h1⟩ :=
        hx _ (mem_support_sum_single (Finset.mem_filter.2 ⟨hp, hσ⟩) (hC' p hp).1)
      exact (h1.eventually_hasIntersectionNumber hα hJ he hQ).mono fun ε h2 =>
        ⟨γ, T, hγ, hγC, h2.2⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ u.punctures, σ p = 1 → ∃ γ T, IsReebOrbit α γ T ∧
      range γ = C p ∧ HasIntersectionNumber α ((orbitCylinder γ T).interior ×ˢ v.interior)
        (orbitCylinder γ T).map (v.moved (Q ε)) (y (C p)) :=
    (Finset.eventually_all _).2 fun p hp => eventually_imp_distrib_left.2 fun hσ => by
      obtain ⟨γ, T, hγ, hγC, h1⟩ :=
        hy _ (mem_support_sum_single (Finset.mem_filter.2 ⟨hp, hσ⟩) (hC p hp).1)
      exact ((h1.symm hα hJ he hψ).eventually_hasIntersectionNumber hα hJ he hQ).mono fun ε h2 =>
        ⟨γ, T, hγ, hγC, h2.2⟩
  obtain ⟨ε, ⟨⟨-, h3⟩, h4⟩, h5, h6⟩ :=
    (((h.eventually_hasIntersectionNumber hα hJ he hQ).and hd).and (h1.and h2)).exists
  rw [hsum, hsum]
  exact eq_sum_of_isEnd hα he h.1 h.2.1 hC hC'
    (hQ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) h4 h3 h5 h6

end EmbeddedContact
