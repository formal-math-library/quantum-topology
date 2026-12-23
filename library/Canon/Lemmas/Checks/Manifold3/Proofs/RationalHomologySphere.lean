/-
A rational homology 3-sphere is orientable and has the rational homology of the 3-sphere.
-/
import Canon.Lemmas.FloerAnalysis.INV.FirstBetti
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Manifold3.RationalHomologySphere
import Canon.Manifold3.VirtualFibringCriterion.Proofs.EulerCountClosed

/-!
# Rational homology 3-spheres

A rational homology sphere is defined as a closed connected 3-manifold `M` whose first integral
homology group is finite.  Other sources take a closed orientable 3-manifold with `b₁(M) = 0`, or
a closed 3-manifold with the rational homology of the 3-sphere.  The three conditions agree.  In
particular a closed connected 3-manifold which is not orientable has infinite first homology: its
Euler characteristic is zero, and its third homology vanishes.

## Main results

* `Checks.RationalHomologySphere.exists_isLocallyConsistent_of_restrict_ne_zero`: a top class with
  non-zero restrictions gives an orientation.
* `Checks.RationalHomologySphere.isRationalHomologySphere_iff_bettiNumber`,
  `Checks.RationalHomologySphere.isRationalHomologySphere_iff_hasHomologyOfSphere`: the agreement.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open Manifold3 (IsRationalHomologySphere)
open scoped Manifold

namespace Checks.RationalHomologySphere

section Group

variable {H : Type*} [AddCommGroup H] {g g' c : H}

/-- Every element of an infinite cyclic group is a multiple, by a natural number, of one of the
two generators. -/
theorem exists_generator_nsmul_eq (hg : Function.Bijective fun r : ℤ => r • g) (c : H) :
    ∃ g' : H, (Function.Bijective fun r : ℤ => r • g') ∧ ∃ k : ℕ, k • g' = c := by
  obtain ⟨k, rfl⟩ := hg.2 c
  rcases Int.natAbs_eq k with h | h
  · exact ⟨g, hg, k.natAbs, by rw [← natCast_zsmul, ← h]⟩
  · refine ⟨-g, ?_, k.natAbs, ?_⟩
    · have h1 : (fun r : ℤ => r • -g) = (fun r : ℤ => r • g) ∘ Neg.neg :=
        funext fun r => (zsmul_neg g r).trans (neg_zsmul g r).symm
      rw [h1]
      exact hg.comp neg_involutive.bijective
    · change _ = k • g
      rw [← natCast_zsmul, zsmul_neg, ← neg_zsmul, ← h]

/-- A non-zero element of an infinite cyclic group is a multiple, by a natural number, of one
generator alone. -/
theorem eq_of_nsmul_eq (hg : Function.Bijective fun r : ℤ => r • g)
    (hg' : Function.Bijective fun r : ℤ => r • g') (hc : c ≠ 0) {k k' : ℕ} (hk : k • g = c)
    (hk' : k' • g' = c) : g = g' := by
  obtain ⟨a, ha : a • g = g'⟩ := hg.2 g'
  obtain ⟨b, hb : b • g' = g⟩ := hg'.2 g
  have hab : b * a = 1 := hg.1 (by
    change (b * a) • g = (1 : ℤ) • g
    rw [mul_zsmul, ha, hb, one_zsmul])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [← ha, one_zsmul]
  · have h : (k : ℤ) = -k' := hg.1 (by
      change (k : ℤ) • g = (-k' : ℤ) • g
      rw [natCast_zsmul, hk, ← hk', ← ha, neg_zsmul, neg_zsmul, one_zsmul, natCast_zsmul, smul_neg])
    obtain rfl : k = 0 := by omega
    exact (hc (hk.symm.trans (zero_nsmul g))).elim

end Group

/-- If the restriction of a top class of a manifold to the local homology at every point is not
zero, then the generators of which it is a positive multiple form an orientation. -/
theorem exists_isLocallyConsistent_of_restrict_ne_zero {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (z : homologyAlong ℤ (univ : Set M) n)
    (hz : ∀ x : M, (homologyAlong.restrict ℤ (subset_univ {x}) n).hom z ≠ 0) :
    ∃ ν : ∀ x : M, homologyAlong ℤ ({x} : Set M) n,
      (∀ x, Submodule.span ℤ {ν x} = ⊤) ∧ IsLocallyConsistent ℤ n ν := by
  have key : ∀ x : M, ∃ g : homologyAlong ℤ ({x} : Set M) n,
      (Function.Bijective fun r : ℤ => r • g) ∧
      ∃ k : ℕ, k • g = (homologyAlong.restrict ℤ (subset_univ {x}) n).hom z := fun x => by
    obtain ⟨g, hg⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
      (chartAt (EuclideanSpace ℝ (Fin n)) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
    exact exists_generator_nsmul_eq
      ((congrArg Function.Bijective (funext fun r => int_smul_eq_zsmul _ r g)).mp hg) _
  choose ν hν k hk using key
  have hspan : ∀ {A : Set M} (g : homologyAlong ℤ A n),
      (Function.Bijective fun r : ℤ => r • g) → Submodule.span ℤ {g} = ⊤ := fun g hg =>
    Submodule.eq_top_iff'.2 fun w => by
      obtain ⟨r, hr⟩ := hg.2 w
      exact Submodule.mem_span_singleton.2 ⟨r, (int_smul_eq_zsmul _ r g).trans hr⟩
  refine ⟨ν, fun x => hspan _ (hν x), fun x => ?_⟩
  obtain ⟨A, hA, -, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict ℤ
    (chartAt (EuclideanSpace ℝ (Fin n)) x) (mem_chart_source _ x) (Filter.univ_mem (f := 𝓝 x))
  have hbij : ∀ (y : M) (hy : y ∈ A), Function.Bijective
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom := fun y hy =>
    have := hiso y hy n
    ConcreteCategory.bijective_of_isIso _
  have hsmul : ∀ (y : M) (hy : y ∈ A) (w : homologyAlong ℤ A n),
      (Function.Bijective fun r : ℤ =>
        r • (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom w) ↔
      Function.Bijective fun r : ℤ => r • w := fun y hy w => by
    rw [← (hbij y hy).of_comp_iff']
    exact iff_of_eq (congrArg Function.Bijective (funext fun r => (map_zsmul _ r w).symm))
  have hxA := mem_of_mem_nhds hA
  obtain ⟨g, hg⟩ := (hbij x hxA).2 (ν x)
  have hgz : k x • g = (homologyAlong.restrict ℤ (subset_univ A) n).hom z :=
    (hbij x hxA).1 (by
      rw [map_nsmul, hg, hk, homologyAlong.restrict_restrict])
  refine ⟨interior A, isOpen_interior, mem_interior_iff_mem_nhds.2 hA,
    (homologyAlong.restrict ℤ interior_subset n).hom g, fun y hy => ?_⟩
  have hyA := interior_subset hy
  rw [homologyAlong.restrict_restrict]
  refine eq_of_nsmul_eq (k := k x) (k' := k y)
    ((hsmul y hyA g).2 ((hsmul x hxA g).1 (hg.symm ▸ hν x))) (hν y) (hz y) ?_ (hk y)
  rw [← map_nsmul, hgz, homologyAlong.restrict_restrict]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A closed connected 3-manifold with non-trivial third homology is orientable. -/
theorem nonempty_rOrientation_of_nontrivial
    (h : Nontrivial ((singularChainComplexB ℤ (univ : Set M)).homology 3)) :
    Nonempty (ROrientation ℤ 3 M) := by
  have hnat : ∀ (x : M) (w : (singularChainComplexB ℤ (univ : Set M)).homology 3),
      (homologyAlong.restrict ℤ (subset_univ {x}) 3).hom
        ((relativeHomology.fromAbsolute ℤ (univ : Set M) (univ : Set M)ᶜ (subset_univ _) 3).hom w) =
        (relativeHomology.fromAbsolute ℤ (univ : Set M) {x}ᶜ (subset_univ _) 3).hom w := fun x w =>
    congrArg (fun f => f.hom w) (relativeHomology.fromAbsolute_comp_map_id ℤ
      (subset_univ (univ : Set M)ᶜ) (subset_univ {x}ᶜ) (mapsTo_univ _ _)
      (fun _ hx => (hx (mem_univ _)).elim) 3)
  obtain ⟨z, hz⟩ := exists_ne (0 : (singularChainComplexB ℤ (univ : Set M)).homology 3)
  obtain ⟨ν, hν, hνc⟩ := exists_isLocallyConsistent_of_restrict_ne_zero
    ((relativeHomology.fromAbsolute ℤ (univ : Set M) (univ : Set M)ᶜ (subset_univ _) 3).hom z)
    fun x h => hz (eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
      (Manifold.exists_chart_halfSpace (d := 2)) x z ((hnat x z).symm.trans h))
  exact (ROrientation.exists_of_isLocallyConsistent ν hν hνc).nonempty

/-- The third homology of a closed connected 3-manifold embeds into the integers. -/
theorem exists_injective_homology_three :
    ∃ f : singularHomology ℤ 3 M →ₗ[ℤ] ℤ, Function.Injective f := by
  let e : singularHomology ℤ 3 M ≃ₗ[ℤ] (singularChainComplexB ℤ (univ : Set M)).homology 3 :=
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 3
      (Homeomorph.Set.univ M)).symm
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (chartAt (EuclideanSpace ℝ (Fin 3)) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
  let f : (singularChainComplexB ℤ (univ : Set M)).homology 3 →ₗ[ℤ]
      homologyAlong ℤ ({x} : Set M) 3 :=
    (relativeHomology.fromAbsolute ℤ (univ : Set M) {x}ᶜ (subset_univ _) 3).hom
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz =>
    eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
      (Manifold.exists_chart_halfSpace (d := 2)) x z hz
  let e₁ := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ).symm
  exact ⟨e₁.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap,
    fun _ _ hab => e.injective (hf (e₁.injective hab))⟩

/-- The third Betti number of a closed connected 3-manifold is at most one. -/
theorem toNat_bettiNumber_three_le_one : (bettiNumber 3 M).toNat ≤ 1 := by
  obtain ⟨f, hf⟩ := exists_injective_homology_three (M := M)
  rw [toNat_bettiNumber]
  rcases subsingleton_or_nontrivial (singularHomology ℤ 3 M) with h | h
  · exact (Module.finrank_zero_of_subsingleton (R := ℤ) (M := singularHomology ℤ 3 M)).trans_le
      zero_le_one
  · exact (Manifold3.finrank_eq_one_of_injective_int f hf).le

/-- A closed connected 3-manifold with first Betti number zero has second Betti number zero and
third Betti number one, as its Euler characteristic is zero. -/
theorem toNat_bettiNumber_two_three (h : bettiNumber 1 M = 0) :
    (∃ N, IsHomologyFinite M N) ∧ (bettiNumber 2 M).toNat = 0 ∧ (bettiNumber 3 M).toNat = 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hT : IsTopologicalManifold 3 M := .of_chartedSpace_euclideanSpace
  obtain ⟨hN, hχ⟩ := Manifold3.eulerCharacteristic_eq_zero_of_closed hT
    boundary_eq_empty_of_chartedSpace
  rw [eulerCharacteristic_eq_sum_range 4 fun n hn =>
    Manifold.bettiNumber_eq_zero_of_dim_lt 2 M (by omega)] at hχ
  have h3 := toNat_bettiNumber_three_le_one (M := M)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h,
    bettiNumber_zero_of_pathConnectedSpace, map_one, map_zero] at hχ
  norm_num at hχ
  exact ⟨hN, by omega, by omega⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The first Betti number of a rational homology sphere is zero. -/
theorem bettiNumber_one_eq_zero (h : IsRationalHomologySphere (𝓡 3) M) : bettiNumber 1 M = 0 := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  rw [bettiNumber_eq_rank, rank_eq_zero_iff]
  exact fun x => ⟨addOrderOf x, by exact_mod_cast (addOrderOf_pos x).ne',
    (int_smul_eq_zsmul _ _ x).trans ((natCast_zsmul x _).trans (addOrderOf_nsmul_eq_zero x))⟩

/-- A closed connected 3-manifold with first Betti number zero is a rational homology sphere. -/
theorem isRationalHomologySphere_of_bettiNumber (h : bettiNumber 1 M = 0) :
    IsRationalHomologySphere (𝓡 3) M := by
  obtain ⟨⟨N, hN⟩, -⟩ := toNat_bettiNumber_two_three h
  have := hN.1 1
  refine ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.finite_of_fg_torsion _ fun {x} => ?_⟩
  rw [bettiNumber_eq_rank, rank_eq_zero_iff] at h
  obtain ⟨a, ha, hax⟩ := h x
  exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hax⟩

/-- **A closed connected 3-manifold is a rational homology sphere exactly if it is orientable and
its first Betti number is zero.** -/
theorem isRationalHomologySphere_iff_bettiNumber :
    IsRationalHomologySphere (𝓡 3) M ↔ Nonempty (ROrientation ℤ 3 M) ∧ bettiNumber 1 M = 0 := by
  refine ⟨fun h => ⟨nonempty_rOrientation_of_nontrivial ?_, bettiNumber_one_eq_zero h⟩,
    fun h => isRationalHomologySphere_of_bettiNumber h.2⟩
  have h3 := (toNat_bettiNumber_two_three (bettiNumber_one_eq_zero h)).2.2
  refine not_subsingleton_iff_nontrivial.1 fun hs => zero_ne_one (α := ℕ) ?_
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ≃ₗ[ℤ]
      (singularChainComplexB ℤ (univ : Set M)).homology 3 :=
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 3
      (Homeomorph.Set.univ M)).symm
  rw [← h3, toNat_bettiNumber, e.finrank_eq, Module.finrank_zero_of_subsingleton]

/-- **A closed connected 3-manifold is a rational homology sphere exactly if it has the rational
homology of the 3-sphere**, in every degree. -/
theorem isRationalHomologySphere_iff_hasHomologyOfSphere :
    IsRationalHomologySphere (𝓡 3) M ↔ HasHomologyOfSphere ℚ 3 M := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨fun h i => ?_, fun h => isRationalHomologySphere_of_bettiNumber
    (FloerAnalysis.INV.bettiNumber_one_eq_zero_of_hasHomologyOfSphere h)⟩
  have h1 := bettiNumber_one_eq_zero h
  obtain ⟨⟨N, hN⟩, h2, h3⟩ := toNat_bettiNumber_two_three h1
  have hfin : Module.Finite ℚ (singularHomology ℚ i M) := IsHomologyFinite.finite_homology_rat hN i
  have hrank : Module.finrank ℚ (singularHomology ℚ i M) = (bettiNumber i M).toNat :=
    finrank_homology_rat_eq_bettiNumber M i
  have hone : Module.finrank ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) = 1 :=
    (ULift.moduleEquiv (R := ℚ) (M := ℚ)).finrank_eq.trans (Module.finrank_self ℚ)
  have hline : (bettiNumber i M).toNat = 1 →
      Nonempty (singularHomology ℚ i (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) ≃ₗ[ℚ]
        ModuleCat.of ℚ (ULift.{0} ℚ)) →
      Nonempty (singularHomology ℚ i M ≃ₗ[ℚ]
        singularHomology ℚ i (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :=
    fun hi ⟨e⟩ => ⟨(LinearEquiv.ofFinrankEq _ _ (hrank.trans (hi.trans hone.symm))).trans e.symm⟩
  by_cases hi0 : i = 0
  · subst hi0
    exact hline (by rw [bettiNumber_zero_of_pathConnectedSpace, map_one])
      (nonempty_singularHomology_zero_sphere_linearEquiv _ three_ne_zero)
  by_cases hi3 : i = 3
  · subst hi3
    exact hline h3 (nonempty_singularHomology_sphere_linearEquiv _ three_ne_zero)
  have hi : (bettiNumber i M).toNat = 0 := by
    obtain rfl | rfl | h4 : i = 1 ∨ i = 2 ∨ 3 < i := by omega
    · rw [h1, map_zero]
    · exact h2
    · rw [Manifold.bettiNumber_eq_zero_of_dim_lt 2 M h4, map_zero]
  have : Subsingleton (singularHomology ℚ i M) := Module.finrank_zero_iff.1 (hrank.trans hi)
  have : Subsingleton
      (singularHomology ℚ i (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :=
    subsingleton_singularHomology_sphere hi0 hi3
  exact ⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩

end Checks.RationalHomologySphere
