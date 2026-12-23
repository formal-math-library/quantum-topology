/-
Four arcs of the vacuum circle of a finite net.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCorner
import Canon.Lemmas.ConformalNet.FiniteSummands
import Canon.Lemmas.Subfactor.QuasiBasisBlocks
import Canon.Lemmas.VonNeumann.DualizableIndex

/-!
# Four arcs of the vacuum circle of a finite net

For a finite conformal net and four cuts of the vacuum circle the algebra of two opposite arcs
has finite index in the commutant of that of the other two: the summands are treated one by one.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_quasiBasis_fourArcs`: finite index.
* `ConformalNet.Net.CircleRep.IsVacuum.exists_quasiBasis_bimodule`: the same read on a bimodule.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

namespace Net

variable {A : Net}

namespace CircleRep

variable {C : CircleRep A}

/-- The algebra of two arcs commutes with that of the two complementary ones. -/
theorem twoArcs_le_commutant {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 4) (h₁ : b - a < 4) (h₂ : c - b < 4) (h₃ : d - c < 4) (h₄ : a + 4 - d < 4) :
    C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃ ≤
      (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant := by
  refine generated_le fun z hz => ?_
  simp only [twoArcs, SetLike.mem_coe]
  rw [mem_commutant_generated_iff]
  refine fun g hg => ?_
  have key : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4),
      J.hi ≤ K.lo → K.hi ≤ J.lo + 4 → ∀ u ∈ C.algebra J hJ, ∀ v ∈ C.algebra K hK,
        u * v = v * u := fun hJ hK e₁ e₂ u hu v hv =>
    mem_commutant_iff.1 (C.algebra_le_commutant hJ hK e₁ e₂ hv) u hu
  suffices main : ∀ g ∈ (↑(C.algebra ⟨b, c, hbc⟩ h₂) ∪ ↑(C.algebra ⟨d, a + 4, hda⟩ h₄) :
      Set (C.space →L[ℂ] C.space)), g * z = z * g from
    ⟨main g hg, main _ (hg.imp star_mem star_mem)⟩
  rintro u (hu | hu) <;> rcases hz with hz | hz
  · exact (key h₁ h₂ le_rfl (show c ≤ a + 4 by linarith) z hz u hu).symm
  · exact key h₂ h₃ le_rfl (show d ≤ b + 4 by linarith) u hu z hz
  · exact (key h₁ h₄ (show b ≤ d by linarith) le_rfl z hz u hu).symm
  · exact (key h₃ h₄ le_rfl (show a + 4 ≤ c + 4 by linarith) z hz u hu).symm

/-- The operator of a central family is central in the algebra of two arcs. -/
theorem projAct_mem_centreAlgebra (P : CentralFamily A) {J K : Interval} (hJ : J.hi - J.lo < 4)
    (hK : K.hi - K.lo < 4) : C.projAct P ∈ centreAlgebra (C.twoArcs J K hJ hK) := by
  refine (mem_centreAlgebra _).2 ⟨subset_generated _ (Or.inl ?_), ?_⟩
  · rw [← C.act_proj P hJ]
    exact C.act_mem_algebra J hJ _
  · rw [twoArcs, mem_commutant_generated_iff]
    rintro g (hg | hg)
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
      exact ⟨(C.commute_projAct P hJ x).symm.eq, by
        rw [← StarHomClass.map_star]; exact (C.commute_projAct P hJ _).symm.eq⟩
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
      exact ⟨(C.commute_projAct P hK x).symm.eq, by
        rw [← StarHomClass.map_star]; exact (C.commute_projAct P hK _).symm.eq⟩

/-- **Finite nets have finite index on four arcs of the vacuum circle.** -/
theorem IsVacuum.exists_quasiBasis_fourArcs (hC : C.IsVacuum) (hA : A.IsConformal)
    (hf : A.IsFinite) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 4)
    (h₁ : b - a < 4) (h₂ : c - b < 4) (h₃ : d - c < 4) (h₄ : a + 4 - d < 4) :
    ∃ (n : ℕ) (E : (C.space →L[ℂ] C.space) → C.space →L[ℂ] C.space)
      (e : Fin n → C.space →L[ℂ] C.space),
      Subfactor.IsExpectation (C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃)
        (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant E ∧
      Subfactor.IsQuasiBasis (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant E e := by
  obtain ⟨n, P, hμ, ho, hone⟩ := hf.exists_centralFamily
  have hN : ∀ i, C.projAct (P i) ∈ centreAlgebra (C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃) :=
    fun i => C.projAct_mem_centreAlgebra (P i) h₁ h₃
  have hN' : ∀ i, C.projAct (P i) ∈
      centreAlgebra (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄) :=
    fun i => C.projAct_mem_centreAlgebra (P i) h₂ h₄
  have hM : ∀ i, C.projAct (P i) ∈
      centreAlgebra (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant := fun i => by
    refine (mem_centreAlgebra _).2 ⟨((mem_centreAlgebra _).1 (hN' i)).2, ?_⟩
    rw [commutant_commutant]
    exact ((mem_centreAlgebra _).1 (hN' i)).1
  refine Subfactor.exists_quasiBasis_of_corners
    (C.twoArcs_le_commutant hab hbc hcd hda h₁ h₂ h₃ h₄)
    (fun i => C.isStarProjection_projAct (P i)) (fun i j hij => ?_) ?_ hN hM fun i => ?_
  · show C.act upperHalf _ ((P i).proj upperHalf) * C.act upperHalf _ ((P j).proj upperHalf) = 0
    rw [← _root_.map_mul, ho i j hij, _root_.map_zero]
  · show ∑ i, C.act upperHalf _ ((P i).proj upperHalf) = 1
    rw [← map_sum, hone, _root_.map_one]
  have hCP := hC.corner (P i)
  obtain ⟨E, -, -, hfin⟩ := hCP.exists_expectation_fourArcs ((P i).isConformal_summand hA) (hμ i).1
    hab hbc hcd hda h₁ h₂ h₃ h₄
  replace hfin : Subfactor.kosakiIndex (centralCorner (hN i)) (centralCorner (hM i)) E ≠ ⊤ := by
    rw [centralCorner_commutant (hN' i) (hM i) (C.isStarProjection_projAct (P i)),
      C.centralCorner_twoArcs (P i) h₁ h₃ (hN i), C.centralCorner_twoArcs (P i) h₂ h₄ (hN' i)]
    exact hfin
  have hd : Nontrivial (fixedSpace (C.projAct (P i))) ∧ (centralCorner (hN i)).IsFactorB ∧
      (centralCorner (hM i)).IsFactorB ∧
      Subfactor.IsExpectation (centralCorner (hN i)) (centralCorner (hM i)) E := by
    by_contra hd
    exact hfin (iInf_neg hd)
  have := hd.1
  rw [Subfactor.kosakiIndex_eq_quasiBasisIndex hd.2.1 hd.2.2.1 hd.2.2.2] at hfin
  obtain ⟨k, e, r, he, -⟩ := Subfactor.exists_basis_of_quasiBasisIndex_ne_top hfin
  exact ⟨k, E, e, hd.2.2.2, he⟩

/-- When a unitary carries the algebra of the left action of a bimodule onto that of two opposite
arcs and the algebra of its right action onto that of the other two, an expectation between these
has a finite quasi-basis. -/
theorem IsVacuum.exists_quasiBasis_bimodule (hC : C.IsVacuum) (hA : A.IsConformal)
    (hf : A.IsFinite)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 4)
    (h₁ : b - a < 4) (h₂ : c - b < 4) (h₃ : d - c < 4) (h₄ : a + 4 - d < 4)
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (X : Bimodule M N) (U : X.space ≃ₗᵢ[ℂ] C.space)
    (hl : ∀ z, U.conjStarAlgEquiv z ∈ C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃ ↔ z ∈ X.leftImage)
    (hr : ∀ z, U.conjStarAlgEquiv z ∈
      (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant ↔ z ∈ X.rightCommutant) :
    ∃ (n : ℕ) (E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space)
      (e : Fin n → X.space →L[ℂ] X.space),
      Subfactor.IsExpectation X.leftImage X.rightCommutant E ∧
        Subfactor.IsQuasiBasis X.rightCommutant E e := by
  obtain ⟨n, E, e, hE, he⟩ := hC.exists_quasiBasis_fourArcs hA hf hab hbc hcd hda h₁ h₂ h₃ h₄
  set σ := U.conjStarAlgEquiv
  have hr' : ∀ y, σ.symm y ∈ X.rightCommutant ↔
      y ∈ (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant := fun y => by
    rw [← hr, σ.apply_symm_apply]
  have hl' : ∀ y, σ.symm y ∈ X.leftImage ↔
      y ∈ C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃ := fun y => by
    rw [← hl, σ.apply_symm_apply]
  refine ⟨n, fun z => σ.symm (E (σ z)), fun k => σ.symm (e k), ?_, ?_⟩
  · refine ⟨fun z hz => (hr z).1 (hE.le ((hl z).2 hz)), fun z hz => (hl' _).2
      (hE.map_mem ((hr z).2 hz)), fun z hz w hw => ?_, fun r z hz => ?_, fun z hz h0 => ?_,
      fun x hx z hz w hw => ?_, fun x hx => ?_⟩
    · simp only [_root_.map_add, hE.map_add ((hr z).2 hz) ((hr w).2 hw)]
    · simp only [_root_.map_smul, hE.map_smul r ((hr z).2 hz)]
    · exact map_nonneg σ.symm (hE.map_nonneg ((hr z).2 hz) (map_nonneg σ h0))
    · simp only [_root_.map_mul,
        hE.map_mul_mul ((hl x).2 hx) ((hr z).2 hz) ((hl w).2 hw), σ.symm_apply_apply]
    · simp only [hE.map_of_mem ((hl x).2 hx), σ.symm_apply_apply]
  · refine ⟨fun k => (hr' _).2 (he.mem k), fun z hz => ?_⟩
    have h := congrArg σ.symm (he.expansion ((hr z).2 hz))
    simp only [map_sum, _root_.map_mul, σ.symm_apply_apply] at h
    simpa only [_root_.map_mul, StarHomClass.map_star, σ.apply_symm_apply] using h

end CircleRep

end Net

end ConformalNet
