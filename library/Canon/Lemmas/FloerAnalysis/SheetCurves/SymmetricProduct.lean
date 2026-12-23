/-
Holomorphic curves in the product of the plane with a surface as maps to the symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LocalTuples
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Curves and maps to the symmetric product

A holomorphic curve in the product of a connected part of the plane with a compact surface consists
of copies of the surface and the graph of a holomorphic map to the symmetric product.

## Main results

* `FloerAnalysis.exists_tuple_of_isSheetCurveAt`: near a parameter.
* `FloerAnalysis.exists_mdifferentiableOn_of_isSheetCurveAt`: over a part of the plane.
-/

open Filter Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {N : ℂ → S → ℕ∞} {σ₀ : ℂ} {g : ℕ}

/-- The union of unordered tuples is holomorphic. -/
theorem mdifferentiableAt_appendTuple {a b : ℕ}
    (p : SymmetricProductSpace S a × SymmetricProductSpace S b) :
    MDifferentiableAt ((𝓘(ℂ, Fin a → ℂ)).prod 𝓘(ℂ, Fin b → ℂ)) 𝓘(ℂ, Fin (a + b) → ℂ)
      Stab.appendTuple p := by
  obtain ⟨φ, hφ, hp, hq, hev⟩ := Stab.exists_appendTuple_inChart p
  have hc {d : ℕ} := IsManifold.subset_maximalAtlas (n := ω) (I := 𝓘(ℂ, Fin d → ℂ))
    (chart_mem_atlas_symmetricProduct (d := d) hφ)
  refine ((contMDiffAt_iff_of_mem_maximalAtlas (n := ω)
    (IsManifold.mem_maximalAtlas_prod hc hc) hc hp hq).2
      ⟨Stab.continuous_appendTuple.continuousAt, ?_⟩).mdifferentiableAt (by simp)
  exact (Stab.contDiff_mulCoefficients.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Sums of holomorphic unordered tuples are holomorphic. -/
theorem exists_points_eq_sum {ι : Type*} (Z : Finset ι) {d : ι → ℕ}
    {u : (i : ι) → ℂ → SymmetricProductSpace S (d i)}
    (hu : ∀ i ∈ Z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin (d i) → ℂ) (u i) σ₀) :
    ∃ (m : ℕ) (v : ℂ → SymmetricProductSpace S m), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v σ₀ ∧
      ∀ σ, points (v σ) = ∑ i ∈ Z, points (u i σ) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => SymmetricProductSpace.mk Fin.elim0, mdifferentiableAt_const, fun σ => ?_⟩
    rw [Finset.sum_empty, ← Multiset.card_eq_zero, card_points]
  | insert i Z hi ih =>
    obtain ⟨m, v, hv, h⟩ := ih fun j hj => hu j (Finset.mem_insert_of_mem hj)
    refine ⟨d i + m, fun σ => Stab.appendTuple (u i σ, v σ),
      (mdifferentiableAt_appendTuple _).comp σ₀ ((hu i (Finset.mem_insert_self i Z)).prodMk hv),
      fun σ => ?_⟩
    rw [Stab.points_appendTuple, h, Finset.sum_insert hi]

open Classical in
/-- **A curve near a parameter** is given by a holomorphic unordered tuple of points, and perhaps
copies of the surface. -/
theorem exists_tuple_of_isSheetCurveAt [CompactSpace S] [ConnectedSpace S]
    (h : ∀ p, IsSheetCurveAt N (σ₀, p)) :
    ∃ (d : ℕ) (u : ℂ → SymmetricProductSpace S d), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u σ₀ ∧
      (∀ᶠ σ in 𝓝[≠] σ₀, ∀ p, ((points (u σ)).count p : ℕ∞) = N σ p) ∧
      ((∃ p, N σ₀ p ≠ ⊤) → ∀ p, ((points (u σ₀)).count p : ℕ∞) = N σ₀ p) := by
  let Q : S → Prop := fun p => ∃ V ∈ 𝓝 p, (∀ᶠ σ in 𝓝[≠] σ₀, ∀ q ∈ V, N σ q = 0) ∧
    ∀ q ∈ V, N σ₀ q = 0 ∨ N σ₀ q = ⊤
  -- the points to which sheets tend are isolated
  have hQ (p₀ : S) : ∀ᶠ p in 𝓝[≠] p₀, Q p := by
    obtain ⟨V, -, hV, hp₀, d, u, hu, hu₀, -, hN, -⟩ := (h p₀).exists_tuple univ_mem
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hV.mem_nhds hp₀] with p hp hne
    obtain ⟨A, A', hA, hA', hpA', hpA, hd⟩ := t2_separation hne
    refine (h p).exists_forall_eq_zero (inter_mem (hV.mem_nhds hp) (hA.mem_nhds hpA'))
      (Eventually.frequently ?_)
    filter_upwards [hN, (hu.continuousAt.eventually_mem ((isOpen_setOf_forall_mem hA').mem_nhds
      fun x hx => hu₀ x hx ▸ hpA)).filter_mono nhdsWithin_le_nhds] with σ h1 h2 q hq
    rw [← h1 q hq.1, Multiset.count_eq_zero_of_notMem fun h3 => disjoint_left.1 hd hq.2 (h2 q h3)]
    exact Or.inl rfl
  have hZ : {p | ¬ Q p}.Finite := by
    by_contra hinf
    obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_univ
      (subset_univ _)
    exact accPt_iff_frequently_nhdsNE.1 hz ((hQ z).mono fun p hp => not_not.2 hp)
  obtain ⟨U, hU, hd⟩ := hZ.t2_separation
  choose V hVU hV hzV d u hu hu₀ hpts hN hN₀ using
    fun z => (h z).exists_tuple ((hU z).2.mem_nhds (hU z).1)
  obtain ⟨m, v, hv, hsum⟩ := exists_points_eq_sum hZ.toFinset fun z _ => hu z
  have key {σ : ℂ} (h1 : ∀ z, ¬ Q z → ∀ p ∈ points (u z σ), p ∈ V z)
      (h2 : ∀ z, ¬ Q z → ∀ p ∈ V z, ((points (u z σ)).count p : ℕ∞) = N σ p)
      (h3 : ∀ p ∈ (⋃ z ∈ {p | ¬ Q p}, V z)ᶜ, N σ p = 0) (p : S) :
      ((points (v σ)).count p : ℕ∞) = N σ p := by
    rw [hsum, Multiset.count_sum']
    by_cases hp : ∃ z, ¬ Q z ∧ p ∈ V z
    · obtain ⟨z, hz, hp⟩ := hp
      rw [Finset.sum_eq_single z, h2 z hz p hp]
      · intro z' hz' hne
        refine Multiset.count_eq_zero_of_notMem fun h4 => ?_
        exact disjoint_left.1 (hd (hZ.mem_toFinset.1 hz') hz hne)
          (hVU z' (h1 z' (hZ.mem_toFinset.1 hz') p h4)) (hVU z hp)
      · exact fun h4 => absurd (hZ.mem_toFinset.2 hz) h4
    · rw [h3 p (by simpa using hp), Nat.cast_eq_zero]
      exact Finset.sum_eq_zero fun z hz => Multiset.count_eq_zero_of_notMem fun h4 =>
        hp ⟨z, hZ.mem_toFinset.1 hz, h1 z (hZ.mem_toFinset.1 hz) p h4⟩
  refine ⟨m, v, hv, ?_, fun ⟨p₀, hp₀⟩ => ?_⟩
  · have h3 : ∀ᶠ σ in 𝓝[≠] σ₀, ∀ p ∈ (⋃ z ∈ {p | ¬ Q p}, V z)ᶜ, N σ p = 0 := by
      rw [eventually_nhdsWithin_iff]
      refine ((isOpen_biUnion fun z _ => hV z).isClosed_compl.isCompact
        |>.eventually_forall_of_forall_eventually (P := fun σ p => σ ≠ σ₀ → N σ p = 0)
          fun p hp => ?_).mono fun σ hσ h1 p hp => hσ p hp h1
      obtain ⟨W, hW, hW', -⟩ : Q p := by
        by_contra hp'
        exact hp (mem_biUnion hp' (hzV p))
      filter_upwards [(eventually_nhdsWithin_iff.1 hW').prodMk_nhds hW] with z hz h3
        using hz.1 h3 z.2 hz.2
    filter_upwards [h3, (eventually_all_finite hZ).2 fun z _ => hN z,
      (eventually_all_finite hZ).2 fun z _ => (hpts z).filter_mono nhdsWithin_le_nhds]
      with σ h3 h2 h1 using key h1 h2 h3
  · have hl : IsLocallyConstant fun p => N σ₀ p = ⊤ :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
        filter_upwards [(hV p).mem_nhds (hzV p)] with q hq
        obtain h1 | h1 := hN₀ p
        · simp [h1 q hq, h1 p (hzV p)]
        · simp [← h1 q hq, ← h1 p (hzV p)]
    have hall (p) : N σ₀ p ≠ ⊤ := fun hp => hp₀ ((hl.apply_eq_of_preconnectedSpace p p₀).mp hp)
    refine key (fun z _ => (hpts z).self_of_nhds) (fun z _ => (hN₀ z).resolve_left fun h1 =>
      hall z (h1 z (hzV z))) fun p hp => ?_
    obtain ⟨W, hW, -, hW'⟩ : Q p := by
      by_contra hp'
      exact hp (mem_biUnion hp' (hzV p))
    exact (hW' p (mem_of_mem_nhds hW)).resolve_right (hall p)

open Classical in
/-- **Curves over a part of the plane** are copies of the surface and the graph of a holomorphic map
to the symmetric product. -/
theorem exists_mdifferentiableOn_of_isSheetCurveAt [CompactSpace S] [ConnectedSpace S]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hN : ∀ σ ∈ Ω, ∀ p, IsSheetCurveAt N (σ, p))
    {σ₁ : ℂ} (h1 : σ₁ ∈ Ω) (h2 : ∀ p, N σ₁ p ≠ ⊤) (hg : ∑ᶠ p, (N σ₁ p).toNat = g) :
    (∀ σ ∈ Ω, (∃ p, N σ p ≠ ⊤) → ∀ p, N σ p ≠ ⊤) ∧
    (∀ σ ∈ Ω, ∀ᶠ τ in 𝓝[≠] σ, ∀ p, N τ p ≠ ⊤) ∧ ∃ u : ℂ → SymmetricProductSpace S g,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) u Ω ∧ ∀ σ ∈ Ω, (∀ p, N σ p ≠ ⊤) → ∀ p,
        ((SymmetricProductSpace.points (u σ)).count p : ℕ∞) = N σ p := by
  choose! d u hu hev h₀ using fun σ hσ => exists_tuple_of_isSheetCurveAt (hN σ hσ)
  have hfin : ∀ σ ∈ Ω, ∀ᶠ τ in 𝓝[≠] σ, ∀ p, N τ p ≠ ⊤ := fun σ hσ =>
    (hev σ hσ).mono fun τ hτ p => hτ p ▸ ENat.natCast_ne_top _
  have hpts (σ) (hσ : σ ∈ Ω) : ∀ᶠ τ in 𝓝 σ, ∃ hτ : τ ∈ Ω,
      points (u σ hσ τ) = points (u τ hτ τ) := by
    filter_upwards [hΩ.mem_nhds hσ, eventually_nhdsWithin_iff.1 ((hev σ hσ).and (hfin σ hσ))]
      with τ hτ h3
    refine ⟨hτ, ?_⟩
    obtain rfl | hne := eq_or_ne τ σ
    · rfl
    · refine Multiset.ext.2 fun p => Nat.cast_injective (R := ℕ∞) ?_
      rw [(h3 hne).1 p, h₀ τ hτ ⟨p, (h3 hne).2 p⟩ p]
  have hd : ∀ σ ∈ Ω, d σ = g := fun σ hσ => by
    have h3 : ContinuousOn d Ω := fun σ hσ => by
      refine ContinuousAt.continuousWithinAt (EventuallyEq.tendsto ?_)
      filter_upwards [hpts σ hσ] with τ ⟨hτ, h3⟩
      rw [← card_points (u τ hτ τ), ← h3, card_points]
    have h4 (p) : (N σ₁ p).toNat = (points (u σ₁ h1 σ₁)).count p := by
      rw [← h₀ σ₁ h1 ⟨p, h2 p⟩ p, ENat.toNat_natCast]
    rw [hc.constant h3 hσ h1, ← hg, ← card_points (u σ₁ h1 σ₁), ← Multiset.toFinset_sum_count_eq]
    simp only [h4]
    exact (finsum_eq_sum_of_support_subset _ fun p hp => by simpa using hp).symm
  have hw : ∀ σ : ℂ, ∃ s : SymmetricProductSpace S g, ∀ hσ : σ ∈ Ω,
      points s = points (u σ hσ σ) := fun σ => by
    by_cases hσ : σ ∈ Ω
    · exact ⟨⟨points (u σ hσ σ), (card_points _).trans (hd σ hσ)⟩, fun _ => rfl⟩
    · exact ⟨SymmetricProductSpace.mk fun _ => Classical.arbitrary S, fun h => absurd h hσ⟩
  choose w hw using hw
  have aux {σ : ℂ} {m : ℕ} (v : ℂ → SymmetricProductSpace S m) (hm : m = g)
      (hv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v σ) : ∃ v' : ℂ → SymmetricProductSpace S g,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v' σ ∧ ∀ τ, points (v' τ) = points (v τ) := by
    subst hm
    exact ⟨v, hv, fun _ => rfl⟩
  refine ⟨fun σ hσ ⟨p₀, hp₀⟩ p => ?_, hfin, w, fun σ hσ => ?_, fun σ hσ h3 p => ?_⟩
  · exact h₀ σ hσ ⟨p₀, hp₀⟩ p ▸ ENat.natCast_ne_top _
  · obtain ⟨v, hv, hv'⟩ := aux (u σ hσ) (hd σ hσ) (hu σ hσ)
    refine (hv.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [hpts σ hσ] with τ ⟨hτ, h3⟩
    exact SymmetricProductSpace.ext (by rw [hw τ hτ, hv', h3])
  · rw [hw σ hσ, h₀ σ hσ ⟨p, h3 p⟩]

open Classical in
/-- A curve over a part of the plane that is a tuple over one parameter is the graph of a
holomorphic map to the symmetric product, and copies of the surface. -/
theorem exists_mdifferentiableOn_of_eq_count [CompactSpace S] [ConnectedSpace S]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (h : ∀ σ ∈ Ω, ∀ p, IsSheetCurveAt N (σ, p))
    {σ₁ : ℂ} (h1 : σ₁ ∈ Ω) {w : SymmetricProductSpace S g} (hw : ∀ p, N σ₁ p = (points w).count p) :
    ∃ v : ℂ → SymmetricProductSpace S g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v Ω ∧
      ∀ σ ∈ Ω, (∃ p, N σ p ≠ ⊤) → ∀ p, ((points (v σ)).count p : ℕ∞) = N σ p := by
  obtain ⟨hfin, -, v, hv, hvN⟩ := exists_mdifferentiableOn_of_isSheetCurveAt (g := g) hΩ hc h h1
    (fun p => by rw [hw]; exact ENat.natCast_ne_top _) (by
      simp only [hw, ENat.toNat_natCast]
      refine (finsum_eq_sum_of_support_subset _ fun p hp => ?_).trans
        ((Multiset.toFinset_sum_count_eq (points w)).trans (card_points w))
      simpa using hp)
  exact ⟨v, hv, fun σ hσ hp => hvN σ hσ (hfin σ hσ hp)⟩

end FloerAnalysis
