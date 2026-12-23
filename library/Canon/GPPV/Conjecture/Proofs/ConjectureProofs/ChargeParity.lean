import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Loops
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Equivalence
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Characteristic

/-!
# The Chern classes of charges are even

The linking matrix `B` of a surgery presentation gives the relations `∑ i, B j i μ i = 0` between
the meridian classes.  A charge is `1` plus the row sums of `B` off the diagonal, modulo `2`, and
the diagonal of a symmetric matrix lies in its image modulo `2`; so `∑ (k j - 1) μ j` is even.

## Main statements

* `ConjectureProofs.GPPV.sum_linkingMatrix_zsmul_meridian_eq_zero`: the relations.
* `ConjectureProofs.GPPV.exists_two_smul_of_hasChargeClass`: the Chern class is even.
-/

open AlgebraicTopology Finset Metric
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

omit [T2Space M] [CompactSpace M] in
/-- The meridian classes of a surgery satisfy the relations of the linking matrix. -/
theorem sum_linkingMatrix_zsmul_meridian_eq_zero [PathConnectedSpace M]
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    (μ : Fin n → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) (j : Fin n) :
    ∑ i, L.linkingMatrix (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) j i •
      cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ i)) = (0 : H1 M) := by
  let x : M := Classical.arbitrary M
  let f : Additive (FundamentalGroup M x) →+ H1 M :=
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
  refine hφ.sum_linkingMatrix_zsmul_eq_zero ((singularCohomologyOneEquivHom ℤ M (H1 M) x).symm f)
    _ (fun i ν hν => ?_) j
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup M x, FundamentalGroup.RepresentsLoop g ν :=
    ⟨_, (FundamentalGroup.representsLoop_mulEquivOfPath_iff (PathConnectedSpace.somePath _ x)).2
      (FundamentalGroup.representsLoop_fromPath (FundamentalGroup.circleLoop ν) ν fun _ => rfl)⟩
  refine (Manifold3.evalLoop_circleLoop_eq_of_representsLoop (x₀ := x) _ hg).trans ?_
  refine (DFunLike.congr_fun ((singularCohomologyOneEquivHom ℤ M (H1 M) x).apply_symm_apply f)
    (Additive.ofMul g)).trans ?_
  refine (cycleClass_loopChain hg).symm.trans ?_
  rw [symm_loopChain]
  refine congrArg (fun s => cycleClass ℤ (singularChainComplexB ℤ M) 1
    (singularChainComplexB.ofSimplex ℤ 1 s)) (ContinuousMap.ext fun s => ?_)
  rw [hμ, ContinuousMap.comp_apply, hν]
  congr 2
  rw [Circle.loopSimplex_apply, Circle.coe_exp,
    show (stdSimplexHomeomorphUnitInterval s : ℝ) = (s : Fin 2 → ℝ) 1 from rfl]
  push_cast
  ring_nf

/-- Modulo the relations of a symmetric matrix `B`, a combination whose coefficients are `1`
plus the row sums of `B` off the diagonal, modulo `2`, differs from the sum of all by twice a
class. -/
theorem exists_two_smul_of_relations {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℤ} (hB : B.IsSymm) (c : ι → G)
    (hrel : ∀ j, ∑ i, B j i • c i = 0) (k : ι → ℤ)
    (hk : ∀ j, (2 : ℤ) ∣ k j - 1 - ∑ i ∈ Finset.univ.erase j, B j i) :
    ∃ g : G, ∑ j, k j • c j - ∑ j, c j = 2 • g := by
  have hker : ∀ z : ι → ℤ, ∑ j, (∑ i, B j i * z i) • c j = 0 := fun z => by
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_smul, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
      show (B j i * z i) • c j = z i • B i j • c j by rw [hB.apply i j, mul_comm, mul_smul],
      ← Finset.smul_sum, hrel, smul_zero]
  obtain ⟨C, hC⟩ := Canon.exists_isCharacteristicSet hB
  let z : ι → ℤ := fun i => 1 - if i ∈ C then 1 else 0
  have heven : ∀ j, (2 : ℤ) ∣ k j - 1 - ∑ i, B j i * z i := by
    intro j
    have hz : (2 : ℤ) ∣ B j j - ∑ i ∈ C, B j i := by
      have := hC j
      rw [← Int.cast_sum] at this
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 this
    have e : ∑ i, B j i * z i = ∑ i, B j i - ∑ i ∈ C, B j i := by
      simp [z, mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_mem]
    have := hk j
    rw [e, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    omega
  choose d hd using heven
  refine ⟨∑ j, d j • c j, ?_⟩
  rw [← natCast_zsmul _ (2 : ℕ), Nat.cast_ofNat, Finset.smul_sum,
    ← add_zero (∑ j, (2 : ℤ) • d j • c j), ← hker z,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_smul, ← add_smul, ← hd j, sub_add_cancel, sub_smul, one_smul]

/-- **The Chern class of a charge is twice a class.** -/
theorem exists_two_smul_of_hasChargeClass (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∀ σ h, HasChargeClass o σ h → ∃ g : H1 M, h = 2 • g := by
  classical
  rintro σ h ⟨n, L, Tb, φ, k, hh⟩
  have : ConnectedSpace M := hM.2.2.2.2.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨hsurgery, hdvd, -⟩ := hh.1
  obtain ⟨-, -, -, -, -, he, -⟩ := id hsurgery
  let γ : Fin n → C(Circle, M) := fun j => ⟨_, he.continuous.comp (f := fun z : Circle =>
    (⟨Tb j (0, (z : ℂ)), Tb.mem_complement j 0 z.coe_ne_zero⟩ : L.complement))
      (Continuous.subtype_mk ((Tb.contMDiff j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) _)⟩
  have hμ : ∀ j s, ((γ j).comp Circle.loopSimplex) s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))) := fun j s => by
    show φ (Tb j (0, (Circle.loopSimplex s : ℂ))) = _
    rw [loopSimplex_coe]
  have key : ∀ {A : Type} [AddCommGroup A] (m : ℤ) (c : A), (m - 1) • c = m • c - c :=
    fun m c => by rw [sub_smul, one_smul]
  have e : ∑ j, (k j - 1) • circleClass (γ j) =
      ∑ j, k j • circleClass (γ j) - ∑ j, circleClass (γ j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => key (k j) (circleClass (γ j))
  obtain ⟨-, rfl⟩ := (FurtherTheory.ChargeChern.isChargeChernClass_iff _ hμ σ h).1 hh
  refine (exists_congr fun g => Eq.congr_left e).2 ?_
  refine exists_two_smul_of_relations (L.linkingMatrix_isSymm _) _
    (sum_linkingMatrix_zsmul_meridian_eq_zero hsurgery _ hμ) k fun j => ?_
  have := hdvd j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), L.sphereLinkingNumber_self, add_zero] at this
  refine (congrArg (fun s => (2 : ℤ) ∣ k j - 1 - s) (Finset.sum_congr rfl fun i hi => ?_)).mp this
  simp [Knot.Link.linkingMatrix, (Finset.ne_of_mem_erase hi).symm]

end ConjectureProofs.GPPV
