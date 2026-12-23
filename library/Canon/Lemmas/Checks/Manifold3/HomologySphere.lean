/-
A closed 3-manifold without first homology has the homology of the 3-sphere.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.Duality.EndVanishing
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Manifold3.HomologySphereSecond
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.TopManifold.FundamentalClassClosed
import Canon.Lemmas.TopManifold.OrientationChains
import Mathlib.Data.ZMod.Basic

/-!
# Integral homology spheres have the homology of the sphere

An integral homology sphere is defined as a closed connected 3-manifold `M` with `H₁(M; ℤ) = 0`.
Other sources ask for the homology of the 3-sphere in every degree.  The two conditions agree:
such an `M` is orientable, its third homology is infinite cyclic, and its second homology is
torsion by Poincaré duality and torsion-free because a fundamental cycle generates the top
homology modulo every prime.

## Main results

* `Checks.HomologySphere.exists_d_eq_of_smul_eq_d`: the homology of a closed connected oriented
  manifold in the degree below the dimension has no torsion.
* `Checks.HomologySphere.hasHomologyOfSphere`,
  `Checks.HomologySphere.isIntegralHomologySphere_iff`: the agreement.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped Manifold

namespace Checks.HomologySphere

section Chains

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- An integral chain which vanishes modulo `p` is a multiple of `p`. -/
theorem exists_eq_smul_of_changeCoeff_eq_zero (p : ℕ) {x : (singularChainComplexB ℤ X).X n}
    (hx : singularChainComplexB.changeCoeff (Int.castRingHom (ZMod p)) X n x = 0) :
    ∃ y, x = (p : ℤ) • y := by
  let e := singularChainLinearEquivFinsupp ℤ X n
  have h : Finsupp.mapRange (Int.castRingHom (ZMod p)) (map_zero _) (e x) = 0 :=
    (singularChainLinearEquivFinsupp (ZMod p) X n).symm.map_eq_zero_iff.1 hx
  refine ⟨e.symm ((e x).mapRange (· / (p : ℤ)) (Int.zero_ediv _)), e.injective ?_⟩
  rw [map_zsmul, e.apply_symm_apply]
  ext s
  have hs : ((e x s : ℤ) : ZMod p) = 0 := DFunLike.congr_fun h s
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hs)).symm

/-- Every chain modulo `p` is the reduction of an integral chain. -/
theorem changeCoeff_surjective (p : ℕ) :
    Function.Surjective (singularChainComplexB.changeCoeff (Int.castRingHom (ZMod p)) X n) :=
  (singularChainLinearEquivFinsupp (ZMod p) X n).symm.surjective.comp
    ((Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective).comp
      (singularChainLinearEquivFinsupp ℤ X n).surjective)

/-- Integral chains have no torsion. -/
theorem smul_injective {p : ℤ} (hp : p ≠ 0) {x y : (singularChainComplexB ℤ X).X n}
    (h : p • x = p • y) : x = y := by
  let e := singularChainLinearEquivFinsupp ℤ X n
  refine e.injective (zsmul_right_injective hp ?_)
  simpa only [map_zsmul] using congrArg e h

/-- The class of a combination of two cycles. -/
theorem cycleClass_sub_smul {R : Type} [CommRing R] {K : ChainComplex (ModuleCat.{0} R) ℕ}
    {x y : K.X n} (hx : IsCycle R K n x) (hy : IsCycle R K n y) (r : R) :
    IsCycle R K n (x - r • y) ∧
      cycleClass R K n (x - r • y) = cycleClass R K n x - r • cycleClass R K n y := by
  let g : K.X n →ₗ[R] (K.sc n).X₃ := (K.sc n).g.hom
  let φ : LinearMap.ker g →ₗ[R] K.homology n :=
    (K.homologyπ n).hom ∘ₗ (K.sc n).moduleCatCyclesIso.inv.hom
  let x' : LinearMap.ker g := ⟨x, hx⟩
  let y' : LinearMap.ker g := ⟨y, hy⟩
  have h : IsCycle R K n (x - r • y) := (x' - r • y').2
  refine ⟨h, (cycleClass_of_isCycle R n _ h).trans ?_⟩
  rw [cycleClass_of_isCycle R n _ hx, cycleClass_of_isCycle R n _ hy]
  exact (map_sub φ x' (r • y')).trans (congrArg (φ x' - ·) (map_smul φ r y'))

/-- The class of a combination of two integral cycles. -/
theorem cycleClass_sub_zsmul {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} {x y : K.X n}
    (hx : IsCycle ℤ K n x) (hy : IsCycle ℤ K n y) (k : ℤ) :
    cycleClass ℤ K n (x - k • y) = cycleClass ℤ K n x - k • cycleClass ℤ K n y := by
  have h := (cycleClass_sub_smul hx hy k).2
  exact (congrArg (fun w => cycleClass ℤ K n (x - w)) (int_smul_eq_zsmul _ k y).symm).trans
    (h.trans (congrArg (cycleClass ℤ K n x - ·) (int_smul_eq_zsmul _ k _)))

end Chains

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {d : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M]

/-- **No torsion below the top degree.**  On a closed connected oriented manifold of dimension
`d + 1`, a chain of degree `d` with a prime multiple that is a boundary is itself a boundary. -/
theorem exists_d_eq_of_smul_eq_d (hM : IsTopologicalManifold (d + 1) M)
    (μ : ROrientation ℤ (d + 1) M) {p : ℕ} (hp : p.Prime)
    {c : (singularChainComplexB ℤ (univ : Set M)).X d}
    {b : (singularChainComplexB ℤ (univ : Set M)).X (d + 1)}
    (h : (p : ℤ) • c = ((singularChainComplexB ℤ (univ : Set M)).d (d + 1) d).hom b) :
    ∃ f, c = ((singularChainComplexB ℤ (univ : Set M)).d (d + 1) d).hom f := by
  have hpF : Fact p.Prime := ⟨hp⟩
  have hY : ∀ y : M, ∃ (U : Set M) (φ : U → EuclideanHalfSpace (d + 1)),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
    obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
    exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let K := singularChainComplexB ℤ (univ : Set M)
  let K' := singularChainComplexB (ZMod p) (univ : Set M)
  let ρ := Int.castRingHom (ZMod p)
  let red (k : ℕ) : K.X k →+ K'.X k := singularChainComplexB.changeCoeff ρ (univ : Set M) k
  let D (k : ℕ) : K.X (k + 1) →+ K.X k := (K.d (k + 1) k).hom.toAddMonoidHom
  let D' (k : ℕ) : K'.X (k + 1) →+ K'.X k := (K'.d (k + 1) k).hom.toAddMonoidHom
  have hred : ∀ k (y : K.X (k + 1)), red k (D k y) = D' k (red (k + 1) y) := fun k y =>
    singularChainComplexB.changeCoeff_d ρ y
  have hdd : ∀ y : K.X (d + 2), D d (D (d + 1) y) = 0 := fun y =>
    congrArg (fun g => g.hom y) (K.d_comp_d (d + 2) (d + 1) d)
  have hp0 : ∀ {k} (v : K'.X k), (p : ℤ) • v = 0 := fun v => by
    rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, CharP.cast_eq_zero, zero_smul]
  -- the fundamental cycle
  obtain ⟨z, hz⟩ := exists_homology_fromAbsolute_eq hM μ
  obtain ⟨m, hm, hmz⟩ := exists_cycleClass ℤ (d + 1) z
  have hm0 : D d m = 0 := (isCycle_succ_iff ℤ d m).1 hm
  have hα : IsCycle (ZMod p) K' (d + 1) (red (d + 1) m) :=
    (isCycle_succ_iff _ d _).2 ((hred d m).symm.trans (by rw [hm0, map_zero]))
  have hβ : IsCycle (ZMod p) K' (d + 1) (red (d + 1) b) :=
    (isCycle_succ_iff _ d _).2 ((hred d b).symm.trans ((congrArg (red d) h.symm).trans (by
      rw [map_zsmul, hp0])))
  -- it is not a boundary modulo `p`
  have hα0 : cycleClass (ZMod p) K' (d + 1) (red (d + 1) m) ≠ 0 := by
    intro h0
    obtain ⟨y', hy'⟩ := exists_d_eq_of_cycleClass_eq_zero (ZMod p) (d + 1) _ hα h0
    obtain ⟨y, rfl⟩ := changeCoeff_surjective p y'
    obtain ⟨g, hg⟩ := exists_eq_smul_of_changeCoeff_eq_zero p (x := m - D (d + 1) y) (by
      change red (d + 1) _ = 0
      rw [map_sub, hred, sub_eq_zero]
      exact hy'.symm)
    have hg0 : IsCycle ℤ K (d + 1) g := (isCycle_succ_iff _ d _).2 (by
      refine smul_injective (Int.natCast_ne_zero.2 hp.ne_zero) ?_
      change (p : ℤ) • D d g = _
      rw [← map_zsmul, ← hg, map_sub, hm0, hdd, zsmul_zero, sub_zero])
    have hmg : z = (p : ℤ) • cycleClass ℤ K (d + 1) g := by
      have h1 := cycleClass_sub_zsmul hm hg0 (p : ℤ)
      have h2 : m - (p : ℤ) • g = D (d + 1) y := by rw [← hg, sub_sub_cancel]
      rw [← hmz]
      exact sub_eq_zero.1 (h1.symm.trans ((congrArg (cycleClass ℤ K (d + 1)) h2).trans
        (cycleClass_d ℤ (d + 1) y)))
    obtain ⟨ν, hν⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
      (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x) (mem_chart_source _ x)
      finrank_euclideanSpace_fin
    have hbij := (span_singleton_eq_top_iff_bijective_smul hν _).1 (μ.toFun x).span_eq_top
    obtain ⟨k, hk⟩ := hbij.2 ((relativeHomology.fromAbsolute ℤ (univ : Set M) {x}ᶜ
      (subset_univ _) (d + 1)).hom (cycleClass ℤ K (d + 1) g))
    have hinj : ∀ r s : ℤ, r • (μ.toFun x).val = s • (μ.toFun x).val → r = s := fun r s h =>
      hbij.1 ((int_smul_eq_zsmul _ r _).trans (h.trans (int_smul_eq_zsmul _ s _).symm))
    have hμg := (hz x).symm.trans ((congrArg _ hmg).trans (map_zsmul _ _ _))
    have hkg := hk.symm.trans (int_smul_eq_zsmul _ k _)
    have h1 : (1 : ℤ) = p * k := hinj _ _ (by
      rw [one_zsmul, mul_zsmul]
      exact hμg.trans (congrArg ((p : ℤ) • ·) hkg))
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) h1.symm)
  -- so every class modulo `p` is a multiple of its class
  let f : K'.homology (d + 1) →ₗ[ZMod p] homologyAlong (ZMod p) ({x} : Set M) (d + 1) :=
    (relativeHomology.fromAbsolute (ZMod p) (univ : Set M) {x}ᶜ (subset_univ _) (d + 1)).hom
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz =>
    eq_zero_of_fromAbsolute_compl_singleton_eq_zero (ZMod p) hY x z hz
  obtain ⟨ν, hν⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source (ZMod p)
    (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x) (mem_chart_source _ x)
    finrank_euclideanSpace_fin
  obtain ⟨r, hr⟩ := hν.2 (f (cycleClass (ZMod p) K' (d + 1) (red (d + 1) m)))
  obtain ⟨s, hs⟩ := hν.2 (f (cycleClass (ZMod p) K' (d + 1) (red (d + 1) b)))
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hα0 (hf ((hr.symm.trans (zero_smul _ _)).trans (map_zero f).symm))
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (s * r⁻¹)
  have hβα : cycleClass (ZMod p) K' (d + 1) (red (d + 1) b) =
      (k : ZMod p) • cycleClass (ZMod p) K' (d + 1) (red (d + 1) m) := hf (by
    rw [map_smul, ← hr, ← hs, hk]
    change s • ν = (s * r⁻¹) • r • ν
    rw [smul_smul, inv_mul_cancel_right₀ hr0])
  obtain ⟨hc, hc0⟩ := cycleClass_sub_smul hβ hα (k : ZMod p)
  rw [hβα, sub_self] at hc0
  obtain ⟨y', hy'⟩ := exists_d_eq_of_cycleClass_eq_zero (ZMod p) (d + 1) _ hc hc0
  obtain ⟨y, rfl⟩ := changeCoeff_surjective p y'
  obtain ⟨g, hg⟩ := exists_eq_smul_of_changeCoeff_eq_zero p (x := b - k • m - D (d + 1) y) (by
    change red (d + 1) _ = 0
    rw [map_sub, map_sub, hred, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), sub_eq_zero]
    exact hy'.symm)
  refine ⟨g, smul_injective (Int.natCast_ne_zero.2 hp.ne_zero) (h.trans ?_)⟩
  change D d b = (p : ℤ) • D d g
  rw [← map_zsmul, ← hg, map_sub, map_sub, map_zsmul, hm0, hdd, zsmul_zero, sub_zero, sub_zero]

/-- The homology of a closed connected oriented manifold in the degree below the dimension is
torsion-free. -/
theorem eq_zero_of_zsmul_eq_zero (hM : IsTopologicalManifold (d + 1) M)
    (μ : ROrientation ℤ (d + 1) M) {k : ℤ} (hk : k ≠ 0)
    {z : (singularChainComplexB ℤ (univ : Set M)).homology d} (hz : k • z = 0) : z = 0 := by
  have key : ∀ {p : ℕ}, p.Prime → ∀ z : (singularChainComplexB ℤ (univ : Set M)).homology d,
      (p : ℤ) • z = 0 → z = 0 := by
    intro p hp z hz
    obtain ⟨c, hc, rfl⟩ := exists_cycleClass ℤ d z
    have e : ∀ {A : Type} [AddCommGroup A] (a : A), a - (1 - (p : ℤ)) • a = (p : ℤ) • a :=
      fun a => by rw [sub_zsmul, one_zsmul]; abel
    have hpc : IsCycle ℤ (singularChainComplexB ℤ (univ : Set M)) d ((p : ℤ) • c) :=
      (congrArg (IsCycle ℤ _ d) ((congrArg (c - ·) (int_smul_eq_zsmul _ _ c)).trans (e c))).mp
        (cycleClass_sub_smul hc hc (1 - p : ℤ)).1
    have h1 := cycleClass_sub_zsmul hc hc (1 - p : ℤ)
    rw [e, e, hz] at h1
    obtain ⟨b, hb⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ d _ hpc h1
    obtain ⟨f, rfl⟩ := exists_d_eq_of_smul_eq_d hM μ hp hb.symm
    exact cycleClass_d ℤ d f
  have hnat : ∀ m : ℕ, m ≠ 0 → ∀ z : (singularChainComplexB ℤ (univ : Set M)).homology d,
      (m : ℤ) • z = 0 → z = 0 := by
    intro m
    induction m using Nat.recOnMul with
    | zero => exact fun h => (h rfl).elim
    | one => exact fun _ z hz => by simpa using hz
    | prime p hp => exact fun _ => key hp
    | mul a b ha hb =>
      intro h z hz
      rw [Nat.cast_mul, mul_zsmul] at hz
      exact hb (right_ne_zero_of_mul h) z (ha (left_ne_zero_of_mul h) _ hz)
  refine hnat k.natAbs (Int.natAbs_ne_zero.2 hk) z ?_
  rcases Int.natAbs_eq k with h | h
  · rw [← h, hz]
  · rw [← neg_eq_iff_eq_neg.2 h, neg_zsmul, hz, neg_zero]

/-- A connected manifold without first homology has a consistent choice of generators of its
local homology. -/
theorem exists_isLocallyConsistent {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h : Subsingleton (singularHomology ℤ 1 M)) :
    ∃ ν : ∀ x : M, homologyAlong ℤ ({x} : Set M) n,
      (∀ x, Submodule.span ℤ {ν x} = ⊤) ∧ IsLocallyConsistent ℤ n ν := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨Φ, -, hΦ⟩ := exists_chart_target_eq_univ (chartAt (EuclideanSpace ℝ (Fin n)) x)
    (mem_chart_source _ x)
  have he := Φ.symm.isOpenEmbedding hΦ
  obtain ⟨o⟩ := ROrientation.nonempty_euclideanSpace ℤ n
  exact exists_isLocallyConsistent_of_surjective_homology
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin n)) y, mem_chart_source _ y⟩)
    ⟨Φ.symm, he.continuous⟩ he (fun c => ⟨0, h.elim _ _⟩)
    (fun w => (o.toFun w).span_eq_top) fun w => by
      obtain ⟨U, hU, hw, z, -, hz⟩ := o.locally_consistent w
      exact ⟨U, hU, hw, z, hz⟩

/-- The second homology of a closed oriented 3-manifold without first homology is torsion. -/
theorem exists_zsmul_eq_zero_two {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {O : singularChain M 3 → M → Prop} (hO : IsOrientation O)
    (h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) : ∃ k : ℤ, k ≠ 0 ∧ k • z = 0 := by
  have hH1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
    (singularHomologyLinearEquivOfCoefficients
      (A := ModuleCat.of ℤ ℤ) (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm
      1 M).toEquiv.subsingleton
  have hD := Oriented.isPoincareDualityOn_univ hO (by norm_num : (3 : ℕ) ≠ 0)
  have : Subsingleton (singularCohomologyB ℚ M ℚ 2) :=
    hD.subsingleton_singularCohomologyB hO fun q hq φ hφ => by
      obtain rfl : q = 1 := by omega
      obtain ⟨γ, hγ⟩ := singularCocyclesB_le_singularCoboundariesB_one_of_subsingleton hH1
        (mem_compactSupportCocycles.1 hφ).2
      exact mem_compactSupportCoboundaries_succ.2
        ⟨γ, ⟨univ, isCompact_univ, subset_rfl,
          fun σ hσ => (hσ (stdSimplex.vertex 0) (mem_univ _)).elim⟩, hγ⟩
  have := subsingleton_singularHomology_rat (X := M) 2
  let e := singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of ℤ ℤ) (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm 2 M
  obtain ⟨k, hk, hk0⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero
    (z := e.symm z) (Subsingleton.elim _ _)
  exact ⟨k, hk, e.symm.injective ((map_zsmul e.symm k z).trans (hk0.trans (map_zero e.symm).symm))⟩

/-- **An integral homology sphere has the homology of the 3-sphere**, in every degree. -/
theorem hasHomologyOfSphere {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) : HasHomologyOfSphere ℤ 3 M := by
  obtain ⟨-, _, _, -, _, h1⟩ := hM
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hT : IsTopologicalManifold 3 M := .of_chartedSpace_euclideanSpace
  obtain ⟨ν, hν, hνc⟩ := exists_isLocallyConsistent (n := 3) h1
  obtain ⟨μ, hμ⟩ := ROrientation.exists_of_isLocallyConsistent ν hν hνc
  obtain ⟨O, hO, -⟩ := exists_isOrientation_of_isLocallyConsistent
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩) hν hνc
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  let e (i : ℕ) : (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj A).obj (TopCat.of M)) ≃ₗ[ℤ]
      (singularChainComplexB ℤ (univ : Set M)).homology i :=
    (singularHomologyLinearEquivOfHomeomorph A i (Homeomorph.Set.univ M)).symm
  have hz : ∀ {i : ℕ}, i ≠ 0 → i ≠ 3 → Subsingleton
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj A).obj (TopCat.of M)) →
      Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj A).obj (TopCat.of M)) ≃ₗ[ℤ]
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj A).obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)))) := fun hi hi' h =>
    have := subsingleton_singularHomology_sphere (M := A) hi hi'
    ⟨0⟩
  have hY : ∀ y : M, ∃ (U : Set M) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
    obtain ⟨Φ, hΦ⟩ := hT.exists_halfSpace_chart y
    exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
  intro i
  rcases i with _ | _ | _ | _ | i
  · exact ⟨(singularHomologyZeroLinearEquivOfPathConnected A M).trans
      (nonempty_singularHomology_zero_sphere_linearEquiv A three_ne_zero).some.symm⟩
  · exact hz one_ne_zero (by norm_num) h1
  · refine hz two_ne_zero (by norm_num) ⟨fun a b => sub_eq_zero.1 ?_⟩
    obtain ⟨k, hk, hk0⟩ := exists_zsmul_eq_zero_two hO h1 (a - b)
    exact (e 2).injective ((eq_zero_of_zsmul_eq_zero hT μ hk
      ((map_zsmul (e 2) k _).symm.trans ((congrArg (e 2) hk0).trans (map_zero _)))).trans
        (map_zero _).symm)
  · obtain ⟨x⟩ : Nonempty M := inferInstance
    let f : (singularChainComplexB ℤ (univ : Set M)).homology 3 →ₗ[ℤ]
        homologyAlong ℤ ({x} : Set M) 3 :=
      (relativeHomology.fromAbsolute ℤ (univ : Set M) {x}ᶜ (subset_univ _) 3).hom
    obtain ⟨z, hz⟩ : ∃ z, f z = (μ.toFun x).val :=
      (exists_homology_fromAbsolute_eq hT μ).imp fun z hz => hz x
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz =>
      eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ hY x z hz
    obtain ⟨g, hg⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
      (chartAt (EuclideanSpace ℝ (Fin 3)) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
    have hbij := (span_singleton_eq_top_iff_bijective_smul hg _).1 (μ.toFun x).span_eq_top
    have hbij' : Function.Bijective (LinearMap.toSpanSingleton ℤ _ z) := by
      have h : ⇑f ∘ LinearMap.toSpanSingleton ℤ _ z =
          LinearMap.toSpanSingleton ℤ _ (μ.toFun x).val :=
        funext fun r => (f.map_smul r z).trans (by rw [hz]; rfl)
      exact ⟨.of_comp (f := f) (by rw [h]; exact hbij.1), fun w => by
        obtain ⟨r, hr⟩ := hbij.2 (f w)
        exact ⟨r, hf ((congrFun h r).trans hr)⟩⟩
    exact ⟨(e 3).trans ((LinearEquiv.ofBijective _ hbij').symm.trans
      (ULift.moduleEquiv.symm.trans
        (nonempty_singularHomology_sphere_linearEquiv A three_ne_zero).some.symm))⟩
  · have hv := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ hY
      isCompact_univ).1 (i + 4) (by omega)
    have hempty : IsEmpty ↥((univ : Set M)ᶜ) := by rw [compl_univ]; infer_instance
    have hbij := relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
      (subset_univ ((univ : Set M)ᶜ)) (i + 4)
    have : Subsingleton ((singularChainComplexB ℤ (univ : Set M)).homology (i + 4)) :=
      ⟨fun a b => hbij.1 ((hv _).trans (hv _).symm)⟩
    exact hz (by omega) (by omega) (e (i + 4)).toEquiv.subsingleton

/-- **The two definitions of an integral homology sphere agree**: a closed connected 3-manifold
has trivial first homology exactly when it has the homology of the 3-sphere. -/
theorem isIntegralHomologySphere_iff {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M ↔ HasHomologyOfSphere ℤ 3 M :=
  ⟨hasHomologyOfSphere, fun h => ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance,
    inferInstance, inferInstance,
    @Function.Injective.subsingleton _ _ _ (h 1).some.injective
      (subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ)) one_ne_zero
        (by norm_num))⟩⟩

end Checks.HomologySphere
