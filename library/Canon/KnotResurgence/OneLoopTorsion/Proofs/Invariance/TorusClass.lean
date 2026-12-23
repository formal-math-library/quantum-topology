import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Coefficients
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.TorusTwoCyclic
import Canon.Lemmas.Triangulation.HomologyVanishing
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The fundamental class of an embedded torus

A torus in a triangulated space contains no tetrahedron, and its second integral homology is
cyclic.  So when it is a subcomplex of two triangulations, signs on its triangles that make a
cycle give a generator for each, and the comparison takes one to plus or minus the other.

## Main results

* `SpineCalculus.Singular.card_le_three_of_carrier_subset`
* `SpineCalculus.Singular.exists_generator_chainsIn`
* `SpineCalculus.Singular.exists_units_comparison`
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision AlgebraicTopology CategoryTheory

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- A torus contains no simplex with more than three vertices. -/
theorem card_le_three_of_carrier_subset (T : TriangulationB X) (e : A ≃ₜ Circle × Circle)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (hsA : T.carrier s ⊆ A) : s.card ≤ 3 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hpos : 0 < s.card := Finset.card_pos.2 (T.nonempty_of_mem s hs)
  let σ : T.Simplex (s.card - 1) := ⟨s, hs, (Nat.sub_add_cancel hpos).symm⟩
  let D : Set (Fin (s.card - 1) → ℝ) := Metric.ball 0 1
  have hmem : ∀ y ∈ D, σ.cellFun y ∈ A := fun y hy => by
    obtain ⟨x, hx, -, -⟩ := σ.cellFun_eq (Metric.ball_subset_closedBall hy)
    exact hx ▸ hsA (toSingular_mem_carrier T σ x)
  have hcont : Continuous fun y : D => e ⟨σ.cellFun y, hmem y y.2⟩ :=
    e.continuous.comp ((σ.continuousOn_cellFun.mono Metric.ball_subset_closedBall).domRestrict
      |>.subtype_mk _)
  have h0 : (0 : Fin (s.card - 1) → ℝ) ∈ D := Metric.mem_ball_self one_pos
  set p := e ⟨σ.cellFun 0, hmem 0 h0⟩
  let χ : OpenPartialHomeomorph (Circle × Circle)
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (chartAt (EuclideanSpace ℝ (Fin 1)) p.2)
  have hop : IsOpen ((fun y : D => e ⟨σ.cellFun y, hmem y y.2⟩) ⁻¹' χ.source) :=
    χ.open_source.preimage hcont
  set U := Subtype.val '' ((fun y : D => e ⟨σ.cellFun y, hmem y y.2⟩) ⁻¹' χ.source)
  have hU : IsOpen U := Metric.isOpen_ball.isOpenMap_subtype_val _ hop
  have hne : U.Nonempty :=
    ⟨0, ⟨0, h0⟩, ⟨mem_chart_source _ p.1, mem_chart_source _ p.2⟩, rfl⟩
  classical
  let F : (Fin (s.card - 1) → ℝ) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun y => if h : y ∈ D then χ (e ⟨σ.cellFun y, hmem y h⟩) else 0
  have hF : ContinuousOn F U := by
    rintro _ ⟨y, hy, rfl⟩
    refine (ContinuousAt.continuousWithinAt ?_)
    refine (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.continuousAt_iff).1 ?_
    refine ContinuousAt.congr ((χ.continuousAt hy).comp
      (f := fun z : D => e ⟨σ.cellFun z, hmem z z.2⟩) hcont.continuousAt)
      (Filter.Eventually.of_forall fun z => ?_)
    simp [F]
  have hinj : Set.InjOn F U := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [F, y.2, z.2, dite_true] at h
    exact σ.injOn_cellFun (Metric.ball_subset_closedBall y.2) (Metric.ball_subset_closedBall z.2)
      (congrArg Subtype.val (e.injective (χ.injOn hy hz h)))
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU hne hF hinj
  rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_euclideanSpace_fin] at h
  omega

/-- The chain in the space of a singular chain of a subspace. -/
def subspaceChain (A : Set X) (k : ℕ) :
    (singularChainComplexB ℤ A).X k →ₗ[ℤ] Chains X ℤ k :=
  (Finsupp.lmapDomain ℤ ℤ fun σ => (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp
    (TopCat.toSSetObjEquiv (TopCat.of A) _ σ)) ∘ₗ
    (singularChainLinearEquivFinsupp ℤ A k).toLinearMap

/-- Chains of a subspace are determined by their chains in the space. -/
theorem subspaceChain_injective (A : Set X) (k : ℕ) : Function.Injective (subspaceChain A k) :=
  (Finsupp.mapDomain_injective fun _ _ h => (TopCat.toSSetObjEquiv _ _).injective
    (ContinuousMap.ext fun x => Subtype.ext (ContinuousMap.congr_fun h x))).comp
    (singularChainLinearEquivFinsupp ℤ A k).injective

/-- The chain of a simplex of a subspace. -/
theorem subspaceChain_singularSimplexChain {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of A)).obj (Opposite.op (SimplexCategory.mk k))) :
    subspaceChain A k (singularSimplexChain ℤ σ) =
      Finsupp.single ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp
        (TopCat.toSSetObjEquiv (TopCat.of A) _ σ)) 1 := by
  simp [subspaceChain, singularChainLinearEquivFinsupp_singularSimplexChain]

/-- The chains of a subspace are the chains in it. -/
theorem range_subspaceChain (A : Set X) (k : ℕ) :
    LinearMap.range (subspaceChain A k) = chainsIn ℤ ℤ {A} k := by
  classical
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨c, rfl⟩ σ hσ
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    exact ⟨A, rfl, by rintro _ ⟨p, rfl⟩; exact Subtype.prop _⟩
  · rw [← Finsupp.sum_single z]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    obtain ⟨U, hUA, hU⟩ := hz hσ
    rw [Set.mem_singleton_iff.1 hUA] at hU
    let σ' : C(Splx k, A) := ⟨fun p => ⟨σ p, hU ⟨p, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    refine ⟨z σ • singularSimplexChain ℤ ((TopCat.toSSetObjEquiv (TopCat.of A) _).symm σ'), ?_⟩
    rw [map_zsmul, subspaceChain_singularSimplexChain, Equiv.apply_symm_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- The boundary of a chain of a subspace. -/
theorem bdry_subspaceChain {k : ℕ} (c : (singularChainComplexB ℤ A).X (k + 1)) :
    (LocalSystem.trivial X ℤ ℤ).bdry k (subspaceChain A (k + 1) c) =
      subspaceChain A k (((singularChainComplexB ℤ A).d (k + 1) k).hom c) := by
  refine LinearMap.congr_fun (singularChain_linearMap_ext ℤ (f :=
    (LocalSystem.trivial X ℤ ℤ).bdry k ∘ₗ subspaceChain A (k + 1)) (g :=
    subspaceChain A k ∘ₗ ((singularChainComplexB ℤ A).d (k + 1) k).hom) fun σ => ?_) c
  simp only [LinearMap.comp_apply]
  rw [d_singularSimplexChain, subspaceChain_singularSimplexChain, LocalSystem.bdry_single,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, subspaceChain_singularSimplexChain]
  congr 2

/-- **The second homology of a torus in a space is cyclic.** -/
theorem exists_generator_chainsIn (e : A ≃ₜ Circle × Circle) :
    ∃ g ∈ (LocalSystem.trivial X ℤ ℤ).cycles 2, g ∈ chainsIn ℤ ℤ {A} 2 ∧
      ∀ z ∈ (LocalSystem.trivial X ℤ ℤ).cycles 2, z ∈ chainsIn ℤ ℤ {A} 2 →
        ∃ n : ℤ, ∃ y ∈ chainsIn ℤ ℤ {A} 3,
          z = n • g + (LocalSystem.trivial X ℤ ℤ).bdry 2 y := by
  set K := singularChainComplexB ℤ A
  obtain ⟨e₀, he₀⟩ := SingularHomology.exists_generator_homologyTwo_torus
  let Φ := singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
    e.toHomotopyEquiv
  obtain ⟨w, hw, hwc⟩ := exists_cycleClass (R := ℤ) (K := K) 2 (Φ.symm e₀)
  have hcyc : ∀ x, IsCycle ℤ K 2 x ↔
      subspaceChain A 2 x ∈ (LocalSystem.trivial X ℤ ℤ).cycles 2 := fun x => by
    rw [isCycle_succ_iff, LocalSystem.cycles, LinearMap.mem_ker, bdry_subspaceChain]
    exact ⟨fun h => by rw [h, map_zero], fun h => subspaceChain_injective A 1 (h.trans
      (map_zero _).symm)⟩
  refine ⟨subspaceChain A 2 w, (hcyc w).1 hw, range_subspaceChain A 2 ▸ ⟨w, rfl⟩,
    fun z hz hzA => ?_⟩
  rw [← range_subspaceChain] at hzA
  obtain ⟨x, rfl⟩ := hzA
  obtain ⟨n, hn⟩ := he₀ (Φ (cycleClass ℤ K 2 x))
  have hx := (hcyc x).2 hz
  rw [cycleClass_of_isCycle ℤ 2 _ hw] at hwc
  rw [cycleClass_of_isCycle ℤ 2 _ hx] at hn
  let cx : K.cycles 2 := (K.sc 2).moduleCatCyclesIso.inv.hom ⟨x, hx⟩
  let cw : K.cycles 2 := (K.sc 2).moduleCatCyclesIso.inv.hom ⟨w, hw⟩
  have hsub : (K.homologyπ 2).hom (cx - n • cw) = 0 := by
    rw [map_sub, map_zsmul, hwc, sub_eq_zero]
    exact Φ.injective (hn.symm.trans ((map_zsmul Φ n (Φ.symm e₀)).trans
      (congrArg (n • ·) (Φ.apply_symm_apply e₀))).symm)
  obtain ⟨b, hb⟩ := K.exists_toCycles_eq_of_homologyπ_eq_zero 3 2 (by simp) _ hsub
  have hb' : (K.d 3 2).hom b = x - n • w := by
    have h := congrArg (fun c => (K.iCycles 2).hom c) hb
    simp only [map_sub, map_zsmul] at h
    rw [iCycles_moduleCatCyclesIso_inv ℤ 2 x hx, iCycles_moduleCatCyclesIso_inv ℤ 2 w hw] at h
    rw [← K.toCycles_i 3 2]
    exact h
  refine ⟨n, subspaceChain A 3 b, range_subspaceChain A 3 ▸ ⟨b, rfl⟩, ?_⟩
  rw [bdry_subspaceChain, hb', map_sub, map_zsmul, add_sub_cancel]

/-- **The comparison of the signed triangles of a torus.**  When signs on the triangles of a torus
make cycles for two triangulations, the comparison takes one to plus or minus the other. -/
theorem exists_units_comparison {T T' : TriangulationB X} {N : ℕ}
    (h : (LocalSystem.trivial X ℤ ℤ).IsFineFor T T' N)
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t)
    (e : A ≃ₜ Circle × Circle) {ε : T.Simplex 2 → ℤ} {ε' : T'.Simplex 2 → ℤ}
    (hε : T.IsTriangleSigning A ε) (hε' : T'.IsTriangleSigning A ε') (h0 : ε ≠ 0) (h0' : ε' ≠ 0)
    (hc : (LocalSystem.trivial X ℤ ℤ).simplexBdry T 1 (Finsupp.equivFunOnFinite.symm ε) = 0)
    (hc' : (LocalSystem.trivial X ℤ ℤ).simplexBdry T' 1 (Finsupp.equivFunOnFinite.symm ε') = 0) :
    ∃ s : ℤˣ, (LocalSystem.trivial X ℤ ℤ).comparison T T' N 2 (Finsupp.equivFunOnFinite.symm ε) =
      (s : ℤ) • Finsupp.equivFunOnFinite.symm ε' := by
  set ℒ := LocalSystem.trivial X ℤ ℤ
  obtain ⟨g, hg, hgA, hgen⟩ := exists_generator_chainsIn e
  have hzero : ∀ (U : TriangulationB X) (d : U.Simplex 3 →₀ ℤ),
      d ∈ simplicesIn U ℤ ℤ A 3 → d = 0 := fun U d hd => by
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun q hq => ?_)
    have h3 := card_le_three_of_carrier_subset U e q.2.1 (hd hq)
    have h4 := q.2.2
    omega
  have hunit : ∀ (U : TriangulationB X),
      (∀ x ∈ A, ∃ t ∈ U.faces, U.carrier t ⊆ A ∧ x ∈ U.carrier t) →
      ∀ η : U.Simplex 2 → ℤ, U.IsTriangleSigning A η → η ≠ 0 →
      ℒ.simplexBdry U 1 (Finsupp.equivFunOnFinite.symm η) = 0 →
      Finsupp.equivFunOnFinite.symm η ∈ simplicesIn U ℤ ℤ A 2 ∧
        ∃ s : ℤˣ, ∃ y ∈ chainsIn ℤ ℤ {A} 3,
          ofSimplices U ℤ ℤ 2 (Finsupp.equivFunOnFinite.symm η) = (s : ℤ) • g + ℒ.bdry 2 y := by
    intro U hU η hη hη0 hηc
    set c := Finsupp.equivFunOnFinite.symm η
    have hcA : c ∈ simplicesIn U ℤ ℤ A 2 := fun q hq => by
      by_contra hqA
      exact Finsupp.mem_support_iff.1 hq ((hη q).2 hqA)
    obtain ⟨n, y, hy, hn⟩ := hgen _ (ℒ.ofSimplices_mem_cycles U (LinearMap.mem_ker.2 hηc))
      (LocalSystem.ofSimplices_mem_chainsIn U hcA)
    obtain ⟨w, -, hwA, y₁, hy₁, hw⟩ := ℒ.exists_add_bdry_eq U hU hg hgA
    obtain ⟨d, hdA, hd⟩ := ℒ.exists_simplexBdry_eq U hU (c := c - n • w)
      (add_mem hy (Submodule.smul_mem _ n hy₁)) (by
        rw [map_sub, map_smul, hn, map_add, map_smul, hw, smul_add]
        abel)
    rw [hzero U d hdA, map_zero, eq_comm, sub_eq_zero] at hd
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hη0
    have hqA : U.carrier q.1 ⊆ A := by
      by_contra hqA
      exact hq ((hη q).2 hqA)
    have hn1 : IsUnit n := by
      refine isUnit_of_dvd_one ?_
      have he : η q = n * w q := by simpa [c] using congrArg (fun f => f q) hd
      rcases (hη q).1 hqA with h1 | h1
      · exact ⟨w q, h1.symm.trans he⟩
      · exact ⟨-w q, by rw [mul_neg, ← he, h1, neg_neg]⟩
    exact ⟨hcA, hn1.unit, y, hy, hn⟩
  obtain ⟨hcA, s, y, hy, hs⟩ := hunit T hA ε hε h0 hc
  obtain ⟨hcA', s', y', hy', hs'⟩ := hunit T' hA' ε' hε' h0' hc'
  obtain ⟨-, y₂, hy₂, hhom⟩ := ℒ.comparison_homologous h hA' (LinearMap.mem_ker.2 hc) hcA
  refine ⟨s * s', ?_⟩
  obtain ⟨d, hdA, hd⟩ := ℒ.exists_simplexBdry_eq T' hA'
    (c := ℒ.comparison T T' N 2 (Finsupp.equivFunOnFinite.symm ε) -
      ((s * s' : ℤˣ) : ℤ) • Finsupp.equivFunOnFinite.symm ε')
    (sub_mem (add_mem hy₂ hy) (Submodule.smul_mem _ ((s * s' : ℤˣ) : ℤ) hy')) (by
      rw [map_sub, map_smul, hhom, hs, hs', map_sub, map_add, map_smul, smul_add, smul_smul,
        Units.val_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
      abel)
  rw [hzero T' d hdA, map_zero, eq_comm, sub_eq_zero] at hd
  exact hd

end SpineCalculus.Singular

end
