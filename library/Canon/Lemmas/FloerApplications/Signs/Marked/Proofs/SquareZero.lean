/-
Lemmas only: the blocked differential of a rigid diagram squares to zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerPair
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.BlockedEnds
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEndDiagram
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels

/-!
# The square of the blocked differential

The broken pairs of rigid orbits over a class of index two that meets neither kind of points are
made of orbits that meet neither, as multiplicities of discs are non-negative, and their signs
cancel.  So on a rigid diagram, with any number of basepoints, the signed count of the discs that
meet neither kind of points squares to zero at generic paths (Ozsváth and Szabó, proof of
Theorem 4.1).

## Main results

* `FarFloer.Signs.hasBlockedSquareZero`: the square.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.TR
open FloerAnalysis.MinusDifferential (BrokenPair)

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A class meets neither kind of points as soon as its multiplicities there are zero. -/
theorem isBlockedClass_of_isMaslovIndex
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x y : D.Generator}
    {φ : Degeneration.Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (h : ∀ q ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ 0) :
    IsBlockedClass D z x y φ := by
  refine ⟨fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ, hw, fun q hq n => ?_⟩
  obtain ⟨ha, hb⟩ := notMem_of_mem_offCurves (hz q hq)
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique ha hb hn (h q hq),
    fun hn => hn ▸ h q hq⟩

/-- A blocked class has index one. -/
theorem IsBlockedClass.isMaslovIndex {x y : D.Generator}
    {φ : Degeneration.Cls D.lower D.upper x y} (h : IsBlockedClass D z x y φ) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := by
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  exact h.1 μ hμ ▸ hμ

/-- The orbits of a broken pair over a class that meets neither kind of points meet neither. -/
theorem isBlockedClass_of_brokenPair (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {x v : D.Generator} {χ : Degeneration.Cls D.lower D.upper x v}
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hzχ : ∀ q ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q χ 0)
    (b : BrokenPair D J χ) :
    IsBlockedClass D z x b.1 b.2.1.1 ∧ IsBlockedClass D z b.1 v b.2.2.1.1 := by
  obtain ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ, hj⟩, ⟨O, u₁, hu₁, -⟩, O', u₂, hu₂, -⟩ := b
  rw [← hj] at hw hzχ
  obtain ⟨hw₁, hw₂⟩ := isWFree_and_of_juxtapose A hJ hu₁ hu₂ hw
  have hzero := fun q hq => isClassMultiplicity_zero_of_juxtapose (hz q hq)
    (fun n hn => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu₁ (hz q hq) hn)
    (fun n hn => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu₂ (hz q hq) hn)
    (hzχ q hq)
  exact ⟨isBlockedClass_of_isMaslovIndex hz hφ hw₁ fun q hq => (hzero q hq).1,
    isBlockedClass_of_isMaslovIndex hz hψ hw₂ fun q hq => (hzero q hq).2⟩

/-- **The blocked differential squares to zero** at generic paths of a rigid diagram, whatever
the number of its basepoints. -/
theorem hasBlockedSquareZero (hR : IsRigid D z) : HasBlockedSquareZero D z := by
  intro A
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨U, hUo, hUd, hU⟩ := A.holdsForGenericPath_isMinusRegular hp hp'
  refine ⟨U, hUo, hUd, fun J hJU o => ?_⟩
  obtain ⟨hJ, hr⟩ := hU J hJU
  have hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun _ hq => hR.vanishes.mem_offCurves hq
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have hfin : ∀ a b : D.Generator, Finite (Σ φ : {φ // IsBlockedClass D z a b φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 (lowerTorus D) (upperTorus D)
        a.1 b.1 φ.1)) := fun a b => by
    have := finite_disc_isWFree A hp hp' hR.isAdmissible hJ hr.isHatRegular a b
    refine Finite.of_injective (β := {t : Degeneration.Disc D.lower D.upper J.1 a b //
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1})
      (fun t => ⟨⟨⟨t.1.1, t.1.2.isMaslovIndex⟩, t.2⟩, t.1.2.2.1⟩) ?_
    rintro ⟨⟨φ, h⟩, O⟩ ⟨⟨φ', h'⟩, O'⟩ he
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 (Subtype.mk.inj he)
    obtain rfl : φ = φ' := congrArg Subtype.val h₁
    obtain rfl := eq_of_heq h₂
    rfl
  have hcomp : ∀ x v : D.Generator, ∑ y, o.signedCount J.1 x y (IsBlockedClass D z x y) *
      o.signedCount J.1 y v (IsBlockedClass D z y v) = 0 := fun x v => by
    have := hfin x
    have := fun y => hfin y v
    simp only [signedCount_eq_finsum o (hfin _ _)]
    refine sum_finsum_mul_finsum_eq_zero
      (fun y (t : Σ φ : {φ // IsBlockedClass D z x y φ}, ↥(unparametrizedModuli
        𝓘(ℝ, Fin D.d → ℂ) J.1 (lowerTorus D) (upperTorus D) x.1 y.1 φ.1)) =>
          o.diskSign (x := x) (y := y) J.1 t.1.1 t.2.1)
      (fun y (t : Σ φ : {φ // IsBlockedClass D z y v φ}, ↥(unparametrizedModuli
        𝓘(ℝ, Fin D.d → ℂ) J.1 (lowerTorus D) (upperTorus D) y.1 v.1 φ.1)) =>
          o.diskSign (x := y) (y := v) J.1 t.1.1 t.2.1)
      (fun y s t => juxtapose s.1.1 t.1.1) fun χ => ?_
    by_cases hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2 ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ ∧
        ∀ q ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q χ 0
    · obtain ⟨hμ, hw, hzχ⟩ := hχ
      have h := finsum_diskSign_mul_eq_zero_of_isWFree (x := x) (z := v) (χ := χ) (J := J.1) A
        (fun _ hK => hK) o hp hp' hJ
        (fun a b u hu hne => A.isRegularDisc_of_isMinusRegular (x := a) (y := b) (u := u)
          hJ hr hu hne) hμ hw
      have hsplit := isBlockedClass_of_brokenPair A hJ hz hw hzχ
      let E : BrokenPair D J.1 χ ≃ {t : Σ y : D.Generator,
          (Σ φ : {φ // IsBlockedClass D z x y φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J.1
            (lowerTorus D) (upperTorus D) x.1 y.1 φ.1)) ×
          Σ φ : {φ // IsBlockedClass D z y v φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J.1
            (lowerTorus D) (upperTorus D) y.1 v.1 φ.1) //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        { toFun := fun b => ⟨⟨b.1, ⟨⟨b.2.1.1, (hsplit b).1⟩, b.2.2.2.1⟩,
            ⟨⟨b.2.2.1.1, (hsplit b).2⟩, b.2.2.2.2⟩⟩, b.2.2.1.2.2⟩
          invFun := fun t => ⟨t.1.1, ⟨t.1.2.1.1.1, t.1.2.1.1.2.isMaslovIndex⟩,
            ⟨t.1.2.2.1.1, t.1.2.2.1.2.isMaslovIndex, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (finsum_comp_equiv E).symm.trans h
    · refine finsum_eq_zero_of_forall_eq_zero ?_
      rintro ⟨⟨y, ⟨⟨φ, hφ⟩, O⟩, ⟨⟨ψ, hψ⟩, O'⟩⟩, rfl⟩
      refine absurd ⟨?_, ?_, fun q hq => ?_⟩ hχ
      · exact (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
          y.2 v.2 hφ.isMaslovIndex hψ.isMaslovIndex _).2 (by norm_num)
      · exact ((isWFree_juxtapose_iff (fun i => D.w_notMem i) x.2 y.2 v.2 φ ψ).1 hφ.2.1).2 hψ.2.1
      · simpa using isClassMultiplicity_juxtapose (hz q hq) x.2 y.2 v.2
          ((hφ.2.2 q hq 0).2 rfl) ((hψ.2.2 q hq 0).2 rfl)
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  rw [← univ_sum_single (blockedDifferential z o J.1 (single x 1)), map_sum,
    Finsupp.finsetSum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hcomp x v)
  rw [← mul_one (blockedDifferential z o J.1 (single x 1) y), ← smul_single', map_smul,
    Finsupp.smul_apply, smul_eq_mul, blockedDifferential_single_apply,
    blockedDifferential_single_apply]

end FarFloer.Signs

end
