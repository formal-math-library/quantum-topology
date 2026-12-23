/-
Lemmas only: the value of the terms of a count is the sum over the curves without closed components.
-/
import Canon.Lemmas.BareCurves.Value.BraneUnique
import Canon.Lemmas.BareCurves.Value.OpenCount

/-!
# The sum of the terms

The value of the terms of a count is the sum over the solutions without closed components, as the
term of each other solution is zero.

## Main results

* `BareCurves.IsListFor.exists_append`: lists of a part can be completed.
* `BareCurves.IsBraneSeries.isOpenCount`: **the value is the sum** over these solutions.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A list of a part, which contains all maps isomorphic to its members, can be completed to a list
of the whole set. -/
theorem IsListFor.exists_append {X : Type} [TopologicalSpace X] {L : Set X} {R R' : Set (BareMap L)}
    {m m' : ℕ} {u : Fin m → BareMap L} {v : Fin m' → BareMap L} (hu : IsListFor R u)
    (hv : IsListFor R' v) (hR : R' ⊆ R) (h : ∀ w ∈ R', ∀ w' ∈ R, w.IsIsomorphic w' → w' ∈ R') :
    ∃ (l : ℕ) (w : Fin l → BareMap L), (∀ k, w k ∈ R \ R') ∧ IsListFor R (Fin.append v w) := by
  obtain ⟨l, e, he⟩ := hu.exists_part (R' := R \ R') sdiff_subset fun k w hw hwk =>
    ⟨hu.1 k, fun hk => hw.2 (h _ hk _ hw.1 hwk.symm)⟩
  refine ⟨l, _, he.1, fun k => ?_, fun w hw => ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]
      exact hR (hv.1 k)
    · rw [Fin.append_right]
      exact (he.1 k).1
  · by_cases hw' : w ∈ R'
    · obtain ⟨k, hk, hk'⟩ := hv.2 w hw'
      refine ⟨Fin.castAdd l k, by simpa using hk, fun j => ?_⟩
      refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
      · simp only [Fin.append_left] at hj
        rw [hk' j hj]
      · simp only [Fin.append_right] at hj
        exact ((he.1 j).2 (h w hw' _ (he.1 j).1 hj)).elim
    · obtain ⟨k, hk, hk'⟩ := he.2 w ⟨hw, hw'⟩
      refine ⟨Fin.natAdd m' k, by simpa using hk, fun j => ?_⟩
      refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
      · simp only [Fin.append_left] at hj
        exact (hw' (h _ (hv.1 j) w hw hj.symm)).elim
      · simp only [Fin.append_right] at hj
        rw [hk' j hj]

/-- A map that is isomorphic to one without closed components has none. -/
theorem mem_reduced_of_isIsomorphic {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}
    (hu : u ∈ BareMap.reduced L) (h : u.IsIsomorphic v) : v ∈ BareMap.reduced L := fun p => by
  obtain ⟨e, -, -⟩ := h
  obtain ⟨q, hq, hq'⟩ := hu (e.symm p)
  refine ⟨e q, ?_, ?_⟩
  · have h1 := e.toHomeomorph.continuous.image_connectedComponent_subset (e.symm p) ⟨q, hq, rfl⟩
    have h2 : e.toHomeomorph (e.symm p) = p := e.apply_symm_apply p
    rwa [h2] at h1
  · rw [← ModelWithCorners.compl_interior] at hq' ⊢
    exact fun h3 => hq' ((BorderedRiemannSurface.apply_mem_interior_iff e q).1 h3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X} {F : Set ℂ}
  [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}

/-- **The value of the terms** is the sum over the solutions without closed components. -/
theorem IsBraneSeries.isOpenCount {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X}
    {hJ : IsAlmostComplexStructure J} (hσ : σ.IsTamed J)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {x : CompletedSkein F}
    (hx : IsBraneSeries B σ hJ A x) : IsOpenCount B σ hJ A x := by
  intro n
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (1 - n))
  obtain ⟨f, ⟨ε₁, hε₁, hf⟩, hval⟩ := (hx n y).2 hy.symm
  obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup F (1 - n)
  obtain ⟨ε, ⟨-, hv⟩, hε⟩ := ((hval V π fun x hx => (hπ x).2 hx).and (Ioo_mem_nhdsGT hε₁)).exists
  refine ⟨ε, hε.1, fun Λ hΛ hgood => ?_⟩
  obtain ⟨⟨m₀, u₀, hu₀⟩, hv⟩ := hv Λ hΛ fun u hu => ⟨(hgood u hu).1, (hgood u hu).2.2⟩
  have hfu {u} (hu : u ∈ Λ.solutions {A} n ()) := hf u _ (fun p => isWithin_mono hσ hε.1.le hε.2.le
    (hΛ () u hu.1.choose p _)) hu.1.choose_spec hu.2.1 (by simpa using hu.2.2) (hgood u hu).1
      (isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) hu) (hgood u hu).2.1
  have hsub : BareMap.reduced (range i) ∩ Λ.solutions {A} n () ⊆ Λ.solutions {A} n () :=
    inter_subset_right
  have hred : ∀ w ∈ BareMap.reduced (range i) ∩ Λ.solutions {A} n (), ∀ w' ∈ Λ.solutions {A} n (),
      w.IsIsomorphic w' → w' ∈ BareMap.reduced (range i) ∩ Λ.solutions {A} n () :=
    fun w hw w' hw' h => ⟨mem_reduced_of_isIsomorphic hw.1 h, hw'⟩
  refine ⟨⟨m₀, u₀, hu₀⟩, ?_, fun m u w D hu hw => ?_⟩
  · obtain ⟨m, e, he⟩ := hu₀.exists_part hsub fun k v hv hvk => hred v hv _ (hu₀.1 k) hvk
    exact ⟨m, _, he⟩
  · obtain ⟨l, u', hu', hall⟩ := hu₀.exists_append hu hsub hred
    choose w' hw' using fun k => (hgood _ (hu' k).1).2.2
    have h1 := hv _ _ (Fin.append w w') hall (Fin.addCases (fun k => by simpa using (hw k).1)
      fun k => by simpa using hw' k)
    rw [Fin.sum_univ_add] at h1
    simp only [Fin.append_left, Fin.append_right] at h1
    have h2 (k) : π (f (u' k)) = 0 := by
      rw [(hfu (hu' k).1).2 fun h => (hu' k).2 ⟨h, (hu' k).1⟩, map_zero]
    let : Module ℚ (CountSkein F) :=
      .compHom _ ((HahnSeries.C : _ →+* Scalars).comp LaurentPolynomial.C)
    have h3 (k) : w k • π (f (u k)) = π ((HahnSeries.single (-eulerCharacteristic (u k).carrier)
        (LaurentPolynomial.C (w k) * LaurentPolynomial.T
          (B.chain.linkingNumber hJ (u k).toFun)) : Scalars) • linkClass (D k)) := by
      have h4 (z : CountSkein F) :
        w k • z = (HahnSeries.C (LaurentPolynomial.C (w k)) : Scalars) • z := rfl
      rw [(hfu (hu.1 k).2).1 (hu.1 k).1 (D k) (hw k).2, ← map_rat_smul π, h4, smul_smul,
        HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
    simp only [h2, h3, smul_zero, Finset.sum_const_zero, add_zero, ← map_sum] at h1
    rw [← hy]
    refine QuotientAddGroup.eq.2 ((hπ _).1 ?_)
    rw [map_add, map_neg, h1, neg_add_cancel]

end BareCurves
