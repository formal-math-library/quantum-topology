/-
The relative intersection number and the intersections of two surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame

/-!
# Relative intersection numbers and common points

Two surfaces in a symplectisation that do not meet near their punctures have an intersection number.
If the second surface is pushed a little, then the common points stay near the old ones, but there
are new ones near the punctures, and the relative intersection number counts all of them.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.hasEndNumber_zero`: surfaces do not meet near ends at
  different orbits.
* `EmbeddedContact.HasRelativeIntersection.exists_eq_add`: the relative intersection number is the
  intersection number and the numbers of the ends.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

section End

variable {p : u.Domain} {p' : v.Domain} {σ σ' : ℤˣ} {C C' : Set M} {m m' : ℕ}

/-- Near ends at different orbits or at different ends of the line two surfaces do not meet, also if
one of them is moved a little. -/
theorem Parametrisation.IsEnd.exists_eventually_ne [T2Space M] (hα : IsContactForm o α)
    (hp : u.IsEnd α p σ C m) (hp' : v.IsEnd α p' σ' C' m') (hne : ¬(σ = σ' ∧ C = C'))
    {Q : ℝ → M → M} (hQ : Continuous fun q : ℝ × M => Q q.1 q.2) (hQ0 : ∀ x, Q 0 x = x) :
    ∃ N ∈ 𝓝 p, ∃ N' ∈ 𝓝 p', ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ N \ {p}, ∀ w ∈ N' \ {p'},
      u.map z ≠ v.moved (Q ε) w := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_cases hσ : σ = σ'
  · have hCo : C ∈ reebOrbits α := by
      obtain ⟨-, γ, T, c, hγ, hC, -⟩ := hp
      exact ⟨γ, T, hγ, hC⟩
    have hCo' : C' ∈ reebOrbits α := by
      obtain ⟨-, γ, T, c, hγ, hC, -⟩ := hp'
      exact ⟨γ, T, hγ, hC⟩
    have hC' := isCompact_of_mem_reebOrbits hα hCo'
    obtain ⟨N, N', hN, hN', hCN, hCN', hNN⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_of_mem_reebOrbits hα hCo) hC' (disjoint_left.2 fun x hx hx' =>
        hne ⟨hσ, eq_of_mem_reebOrbits hα hCo hCo' hx hx'⟩)
    obtain ⟨S, S', hS, hS', h0S, hCS, hSN⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) hC' (hN'.preimage hQ) (by
        rintro ⟨t, x⟩ ⟨rfl, hx⟩
        simpa [hQ0] using hCN' hx)
    refine ⟨_, eventually_nhdsWithin_iff.1 ((hp.tendsToEnd hα).near (hN.mem_nhdsSet.2 hCN)), _,
      eventually_nhdsWithin_iff.1 ((hp'.tendsToEnd hα).near (hS'.mem_nhdsSet.2 hCS)), ?_⟩
    filter_upwards [hS.mem_nhds (h0S rfl)] with ε hε z hz w hw he
    have h1 : Q ε (v.map w).2 ∈ N' := hSN (a := (ε, (v.map w).2)) ⟨hε, hw.1 hw.2 0 h0⟩
    exact disjoint_left.1 hNN (hz.1 hz.2 0 h0) (he ▸ h1)
  · exact ⟨_, eventually_nhdsWithin_iff.1 ((hp.tendsToEnd hα).height 0), _,
      eventually_nhdsWithin_iff.1 ((hp'.tendsToEnd hα).height 0), .of_forall fun ε z hz w hw he =>
        hσ (eq_of_pos_mul (x := (u.map z).1) (hz.1 hz.2 0 h0) (he ▸ hw.1 hw.2 0 h0))⟩

/-- Near ends at different orbits or at different ends of the line there are no common points. -/
theorem Parametrisation.IsEnd.hasEndNumber_zero [T2Space M] (hα : IsContactForm o α)
    (hp : u.IsEnd α p σ C m) (hp' : v.IsEnd α p' σ' C' m') (hne : ¬(σ = σ' ∧ C = C')) :
    HasEndNumber α ψ u v p p' 0 := by
  refine ⟨?_, fun P hP N hN N' hN' => ?_⟩
  · obtain ⟨N, hN, N', hN', h⟩ := hp.exists_eventually_ne hα hp' hne (Q := fun _ x => x)
      continuous_snd fun _ => rfl
    exact ⟨N, hN, N', hN', h.self_of_nhds⟩
  · obtain ⟨S, hS, S', hS', h⟩ := hp.exists_eventually_ne hα hp' hne hP.contMDiff.continuous
      hP.map_zero
    obtain ⟨U, hUN, hU, hpU⟩ := mem_nhds_iff.1 (inter_mem hN hS)
    obtain ⟨U', hUN', hU', hpU'⟩ := mem_nhds_iff.1 (inter_mem hN' hS')
    refine ⟨U, hUN.trans inter_subset_left, U', hUN'.trans inter_subset_left, hU, hU', hpU, hpU',
      ?_⟩
    filter_upwards [nhdsWithin_le_nhds h] with ε hε
    exact hasIntersectionNumber_zero fun r hr =>
      hε _ ⟨(hUN hr.1.1).2, hr.1.2⟩ _ ⟨(hUN' hr.2.1).2, hr.2.2⟩

end End

/-- **Relative intersection numbers and common points**: if two surfaces do not meet near their
punctures, then their relative intersection number is their intersection number and the numbers of
the pairs of ends at the same orbits. -/
theorem HasRelativeIntersection.exists_eq_add [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : ℤ}
    (hq : HasRelativeIntersection α ψ u v q) {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    {a : u.Domain → ℕ} (hu : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (a p))
    {σ' : v.Domain → ℤˣ} {C' : v.Domain → Set M} {a' : v.Domain → ℕ}
    (hv : ∀ p ∈ v.punctures, v.IsEnd α p (σ' p) (C' p) (a' p)) {k : u.Domain → v.Domain → ℤ}
    (hk : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures,
      (σ p = σ' p' ∧ C p = C' p' → HasEndNumber α ψ u v p p' (k p p')) ∧
        (¬ (σ p = σ' p' ∧ C p = C' p') → k p p' = 0)) :
    IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2} ∧
      ∃ n, HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map v.map n ∧
        q = n + ∑ p ∈ u.punctures, ∑ p' ∈ v.punctures, k p p' := by
  have hend : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, HasEndNumber α ψ u v p p' (k p p') := by
    intro p hp p' hp'
    by_cases h : σ p = σ' p' ∧ C p = C' p'
    · exact (hk p hp p' hp').1 h
    · exact (hk p hp p' hp').2 h ▸ (hu p hp).hasEndNumber_zero hα (hv p' hp') h
  obtain ⟨P, hP, hPq⟩ := hq.exists_isMotion hα
  obtain ⟨⟨hu1, hu2, hu3, hus, -⟩, ⟨hv1, hv2, hv3, hvs, -⟩, -⟩ := hq
  have hPc := hP.contMDiff.continuous
  have hΩ := u.isOpen_interior.prod v.isOpen_interior
  have huc : ContinuousOn (fun q : ℝ × u.Domain => u.map q.2) (Icc 0 1 ×ˢ u.interior) :=
    hus.continuousOn.comp continuousOn_snd fun q hq => hq.2
  have hvc : ContinuousOn (fun q : ℝ × v.Domain => v.map q.2) (Icc 0 1 ×ˢ v.interior) :=
    hvs.continuousOn.comp continuousOn_snd fun q hq => hq.2
  have hC := fun p hp => (hu p hp).tendsToEnd hα
  have hC' := fun p' hp' => (hv p' hp').tendsToEnd hα
  -- the common points of the surfaces
  have hZ : IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2} := by
    have h1 := (isCompact_setOf_mem_and_eq huc hvc hC hC' isClosed_univ fun p hp p' hp' t => by
      obtain ⟨N, hN, N', hN', h⟩ := (hend p hp p' hp').1
      filter_upwards [continuous_snd.continuousAt.eventually (prod_mem_nhds hN hN')]
        with x hx _ _ h1 h2 using h _ ⟨hx.1, h1⟩ _ ⟨hx.2, h2⟩).image continuous_snd
    convert h1 using 1
    ext r
    exact ⟨fun hr => ⟨(0, r), ⟨mem_univ _, left_mem_Icc.2 zero_le_one, hr.1.1, hr.1.2, hr.2⟩, rfl⟩,
      by
        rintro ⟨x, hx, rfl⟩
        exact ⟨⟨hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2⟩⟩
  obtain ⟨n, hn⟩ := exists_hasIntersectionNumber hα u.isOpen_interior v.isOpen_interior hΩ
    subset_rfl hus hvs hZ
  refine ⟨hZ, n, hn, ?_⟩
  obtain ⟨K, hK, hZK, hKΩ⟩ := isOrientedAtlas_pairChart.exists_isCompact_between hZ hΩ
    fun r hr => hr.1
  -- neighbourhoods of the punctures
  obtain ⟨N, hN, hNd⟩ := u.punctures.finite_toSet.t2_separation
  obtain ⟨N', hN', hNd'⟩ := v.punctures.finite_toSet.t2_separation
  have hU : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, ∃ (U : Set u.Domain) (U' : Set v.Domain),
      (U ⊆ N p ∧ IsOpen U ∧ p ∈ U) ∧ (U' ⊆ N' p' ∧ IsOpen U' ∧ p' ∈ U') ∧ Disjoint K (U ×ˢ U') ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasIntersectionNumber α ((U \ {p}) ×ˢ (U' \ {p'})) u.map
        (v.moved (P ε)) (k p p') := by
    intro p hp p' hp'
    obtain ⟨S, hS, S', hS', hSK⟩ := mem_nhds_prod_iff.1
      (hK.isClosed.isOpen_compl.mem_nhds (x := (p, p')) fun h => (hKΩ h).1 hp)
    obtain ⟨U, hUN, U', hUN', hU, hU', hpU, hpU', h⟩ := (hend p hp p' hp').2 P hP
      _ (inter_mem ((hN p).2.mem_nhds (hN p).1) hS)
      _ (inter_mem ((hN' p').2.mem_nhds (hN' p').1) hS')
    exact ⟨U, U', ⟨fun z hz => (hUN hz).1, hU, hpU⟩, ⟨fun w hw => (hUN' hw).1, hU', hpU'⟩,
      disjoint_left.2 fun r hr hr' => hSK ⟨(hUN hr'.1).2, (hUN' hr'.2).2⟩ hr, h⟩
  choose! U U' hU hU' hKU hUk using hU
  -- the common points after a short motion
  let W : Set (u.Domain × v.Domain) :=
    interior K ∪ ⋃ p ∈ u.punctures, ⋃ p' ∈ v.punctures, U p p' ×ˢ U' p p'
  have hW : IsOpen W := isOpen_interior.union (isOpen_biUnion fun p hp => isOpen_biUnion
    fun p' hp' => (hU p hp p' hp').2.1.prod (hU' p hp p' hp').2.1)
  have hPv {Q : ℝ → ℝ} (hQ : Continuous Q) : ContinuousOn
      (fun q : ℝ × v.Domain => v.moved (P (Q q.1)) q.2) (Icc 0 1 ×ˢ v.interior) :=
    hvc.fst.prodMk (hPc.comp_continuousOn ((hQ.comp continuous_fst).continuousOn.prodMk hvc.snd))
  have hWε : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ r ∈ u.interior ×ˢ v.interior,
      u.map r.1 = v.moved (P ε) r.2 → r ∈ W := by
    have h1 := isCompact_setOf_mem_and_eq huc (hPv continuous_id) hC
      (fun p hp => (hC' p hp).map hPc) hW.isClosed_compl fun p hp p' hp' t => by
        filter_upwards [continuous_snd.continuousAt.eventually (hW.mem_nhds (.inr (mem_biUnion hp
          (mem_biUnion hp' ⟨(hU p hp p' hp').2.2, (hU' p hp p' hp').2.2⟩))))]
          with x hx hxW using absurd hx hxW
    have h2 := (h1.image continuous_fst).isClosed.isOpen_compl.mem_nhds (x := 0) (by
      rintro ⟨⟨t, r⟩, hx, rfl⟩
      refine hx.1 (.inl (hZK ⟨⟨hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2.trans ?_⟩))
      simp [hP.map_zero])
    filter_upwards [nhdsWithin_le_nhds h2, Icc_mem_nhdsGE one_pos] with ε hε hε' r hr he
    exact not_not.1 fun h => hε ⟨(ε, r), ⟨h, hε', hr.1, hr.2, he⟩, rfl⟩
  obtain ⟨δ, hδ, hδW⟩ := (nhdsGE_basis (0 : ℝ)).eventually_iff.1 hWε
  obtain ⟨ε, ⟨hεq, hεk⟩, hε⟩ := ((hPq.and ((Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' => hUk p hp p' hp')).and
      (Ioo_mem_nhdsGT hδ)).exists
  have hcont : ContinuousOn (fun r : u.Domain × v.Domain => (u.map r.1, v.moved (P ε) r.2))
      (u.interior ×ˢ v.interior) :=
    (hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk ((continuousOn_moved
      hvs.continuousOn (hPc.comp (f := fun x : M => (ε, x)) (by fun_prop))).comp continuousOn_snd
        fun r hr => hr.2)
  have h1 : HasIntersectionNumber α (interior K) u.map (v.moved (P (0 * ε))) n :=
    (hn.restrict isOpen_interior hΩ (interior_subset.trans hKΩ)
      ((hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
        (hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2)) hZ
      fun r hr he => hZK ⟨hr, he⟩).congr (fun _ _ => rfl) fun r _ => by
        simp [Parametrisation.moved, hP.map_zero]
  have h2 := h1.of_homotopy (G := fun _ => u.map) (H := fun t => v.moved (P (t * ε)))
    isOpen_interior (interior_subset.trans hKΩ) huc (hPv (continuous_mul_const ε))
    (isCompact_common huc (hPv (continuous_mul_const ε)) hK hKΩ fun t ht r hr he => by
      rcases hδW ⟨mul_nonneg ht.1 hε.1.le, (mul_le_of_le_one_left hε.1.le ht.2).trans_lt hε.2⟩ r
        (hKΩ hr) he with h | h
      · exact h
      · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
        obtain ⟨p', hp', h⟩ := mem_iUnion₂.1 h
        exact absurd h (disjoint_left.1 (hKU p hp p' hp') hr))
  have h3 := HasIntersectionNumber.biUnion (α := α) (g := u.map) (g' := v.moved (P ε))
    (s := u.punctures ×ˢ v.punctures)
    (Ω := fun r => (U r.1 r.2 \ {r.1}) ×ˢ (U' r.1 r.2 \ {r.2})) (n := fun r => k r.1 r.2)
    (fun r hr s hs hrs => disjoint_left.2 fun x hx hx' => by
      obtain ⟨hp, hp'⟩ := Finset.mem_product.1 hr
      obtain ⟨hq, hq'⟩ := Finset.mem_product.1 hs
      exact hrs (Prod.ext
        (hNd.elim_set hp hq x.1 ((hU _ hp _ hp').1 hx.1.1) ((hU _ hq _ hq').1 hx'.1.1))
        (hNd'.elim_set hp' hq' x.2 ((hU' _ hp _ hp').1 hx.2.1) ((hU' _ hq _ hq').1 hx'.2.1))))
    fun r hr => hεk _ (Finset.mem_product.1 hr).1 _ (Finset.mem_product.1 hr).2
  rw [one_mul] at h2
  rw [Finset.sum_product] at h3
  refine HasIntersectionNumber.unique hα he hΩ hcont hεq ((h2.add ?_ h3).mono
    (union_subset (interior_subset.trans hKΩ) (iUnion₂_subset fun i hi r hr => ?_))
      fun r hr he => ?_)
  · refine disjoint_left.2 fun r hr hr' => ?_
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hr'
    obtain ⟨hp, hp'⟩ := Finset.mem_product.1 hi
    exact disjoint_left.1 (hKU _ hp _ hp') (interior_subset hr) ⟨h.1.1, h.2.1⟩
  · obtain ⟨hp, hp'⟩ := Finset.mem_product.1 hi
    exact ⟨fun h => hr.1.2 (hNd.elim_set h hp r.1 (hN r.1).1 ((hU _ hp _ hp').1 hr.1.1)),
      fun h => hr.2.2 (hNd'.elim_set h hp' r.2 (hN' r.2).1 ((hU' _ hp _ hp').1 hr.2.1))⟩
  · refine (hδW ⟨hε.1.le, hε.2⟩ r hr he).imp_right fun h => ?_
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
    obtain ⟨p', hp', h⟩ := mem_iUnion₂.1 h
    exact mem_biUnion (x := (p, p')) (Finset.mem_product.2 ⟨hp, hp'⟩)
      ⟨⟨h.1, fun e => hr.1 (e ▸ hp)⟩, h.2, fun e => hr.2 (e ▸ hp')⟩

end EmbeddedContact
