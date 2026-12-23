/-
The hat complex of a knot with a diagram of genus zero.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.FloerAnalysis.TensorV
import Canon.GridConcordance.HolomorphicHatComplex
import Canon.Lemmas.FloerAnalysis.BP.NormalisedSphere
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GradingExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.FloerAnalysis.Grid.TauToGrid
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.GridConcordance.Symmetry.Reverse
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.VanishingDifferential

/-!
# Diagrams without circles

A knot with a diagram of genus zero has a diagram of genus one with at most one generator.
Compared with a grid, the hat complex of that diagram is one generator of degree zero, and the
symmetry of the Alexander polynomial puts it at level zero; so the Alexander polynomial of the
knot is `1`.  On the diagram without circles the symmetric product is a point, every family of
endomorphisms is generic, and the filtered hat complex is the same one generator.

## Main results

* `FloerAnalysis.Grid.equivalent_pointComplex_of_isDiagramOf`: the hat complex of the knot.
* `FloerAnalysis.Grid.isHolomorphicHatComplex_pointComplex`: the complex of the diagram.
* `FloerAnalysis.Grid.exists_isHolomorphicHatComplex_of_genus_zero`: both together.
* `FloerAnalysis.Grid.holdsForGenericPath_isHolomorphicHatComplex_genus_zero`: for generic paths,
  from the counts in nice diagrams and the extra pairs of basepoints.
-/

open Set HeegaardFloer GridConcordance
open FloerAnalysis.BP (pointComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FloerAnalysis.Grid

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {C₀ : GridConcordance.FilteredComplex} {m : ℕ} {G : Diagram (m + 1)}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : Fin 0 → Set S} {w₀ z₀ : S}

/-- The graded Euler characteristic of a complex with one generator of degree zero. -/
theorem eulerCharacteristic_eq_T (C : GridConcordance.FilteredComplex) (x : C.Generator)
    (hx : ∀ y, y = x) (hm : C.maslov x = 0) :
    C.eulerCharacteristic = LaurentPolynomial.T (C.level x) := by
  rw [GridConcordance.FilteredComplex.eulerCharacteristic,
    finsum_eq_single _ x fun y hy => absurd (hx y) hy, hm, Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- A knot whose hat complex is one generator of bidegree zero has Alexander polynomial `1`. -/
theorem isNormalizedAlexanderPolynomial_one (h₀ : IsHatKnotComplex K C₀)
    (e : C₀.Equivalent (pointComplex PUnit)) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) := by
  have h : IsHatKnotComplex K (pointComplex PUnit) :=
    ⟨h₀.1, fun n G hG i => (h₀.2 n G hG i).trans e⟩
  have h1 := h.isNormalizedAlexanderPolynomial
  rw [eulerCharacteristic_eq_T (pointComplex PUnit) PUnit.unit (fun _ => rfl) rfl] at h1
  exact LaurentPolynomial.T_zero (R := ℤ) ▸ h1

/-- **The hat complex of a knot with a diagram of genus zero** is one generator of bidegree
zero, given the comparison of diagrams of genus one with a grid diagram. -/
theorem equivalent_pointComplex_of_isDiagramOf
    (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
        ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
          IsHatComplex D J (Set.finite_range z).toFinset C ∧
          (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
          (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hG : G.Presents K') (h₀ : IsHatKnotComplex K' C₀)
    (h : IsKnotFilteredComplex.IsDiagramOf a b w₀ z₀ K) :
    C₀.Equivalent (pointComplex PUnit) := by
  obtain ⟨D, z, hk, -, hD, hadm, hone⟩ := exists_isKnotDiagramOf_genus_one_of_isDiagramOf h
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, -, -, C, μ, κ, hC, hdeg, e⟩ :=
    A.exists_generic_near_complexStructure (hcmp D z hk hD hadm A) Filter.univ_mem
  obtain ⟨eG, -⟩ := hC
  have : Subsingleton C.Generator := eG.subsingleton
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ e
  obtain rfl := eq_zero_of_isHatKnotComplex_shift h₀ hdeg e₀
  obtain ⟨v, hv, -, hnv⟩ := exists_cycle_of_equivalent_shiftComplex h₀ e₀
  have hv0 : v ≠ 0 := fun h0 => hnv (h0 ▸ Submodule.zero_mem _)
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hv0
  rw [Finsupp.zero_apply] at hx
  have hm : C.maslov x = 0 := (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hx)
  have hd : ∀ p q, C.d (Finsupp.single p 1) q = 0 := fun p q => by
    by_contra hne
    have h1 := C.maslov_of_mem_support p q (Finsupp.mem_support_iff.2 hne)
    rw [Subsingleton.elim q p] at h1
    omega
  -- the symmetry of the Alexander polynomial puts the generator at level zero
  have hshift : IsHatKnotComplex K' (shiftComplex C 0 κ) :=
    ⟨h₀.1, fun n G' hG' i => (h₀.2 n G' hG' i).trans e₀⟩
  have hinv := hshift.isNormalizedAlexanderPolynomial.2.1
  rw [eulerCharacteristic_eq_T (shiftComplex C 0 κ) x
    (fun y : C.Generator => Subsingleton.elim y x)
    ((add_zero (C.maslov x)).trans hm), LaurentPolynomial.invert_T] at hinv
  have hl : C.level x + κ = 0 := by
    have h1 := congrArg LaurentPolynomial.degree hinv
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h1
    have h2 : -(C.level x + κ) = C.level x + κ := WithBot.coe_injective h1
    omega
  have : Unique C.Generator := uniqueOfSubsingleton x
  refine e₀.trans (equivalent_of_entries (C := shiftComplex C 0 κ) (C' := pointComplex PUnit)
    (Equiv.ofUnique C.Generator PUnit) (fun y : C.Generator => ?_)
    (fun y : C.Generator => ?_) fun (p q : C.Generator) => ?_)
  · change (0 : ℤ) = C.maslov y + 0
    rw [Subsingleton.elim y x, hm, add_zero]
  · change (0 : ℤ) = C.level y + κ
    rw [Subsingleton.elim y x, hl]
  · exact (hd p q).symm

/-- **The knot-filtered complex of a diagram without circles** of a knot with Alexander
polynomial `1`, at every family of endomorphisms: one generator of bidegree zero. -/
theorem isHolomorphicHatComplex_pointComplex
    (h : IsKnotFilteredComplex.IsDiagramOf a b w₀ z₀ K)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]))
    (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IsHolomorphicHatComplex a b w₀ z₀ J K (pointComplex PUnit) := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  have : Unique ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := hU
  have hidx : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S 0) y),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
    fun x y φ h1 => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h1)
  have hhat : IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b w₀ J = 0 :=
    VanishingDifferential.linearCombination_diskCount_eq_zero J hidx
      fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk a b w₀ φ 0
  refine ⟨fun _ => 0, fun _ => 0, 0, _, _, ⟨h,
    (VanishingDifferential.minusDifferential_eq_zero J hidx _).symm,
    ⟨PointModel.isAlmostComplexPath J, fun x y φ h1 => absurd h1 (hidx x y φ)⟩,
    fun x y φ h1 => absurd h1 (hidx x y φ),
    ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩, ?_, ?_, fun _ => rfl,
    fun _ => rfl⟩, Equiv.ofUnique PUnit _, fun _ => rfl, fun _ => rfl, fun x y => ?_⟩
  · rw [(PointModel.hasClassMaslovIndex_iff _ a b φ μ).mp hμ,
      (PointModel.hasClassMultiplicity_iff _ a b w₀ φ n).mp hn]
    ring
  · rw [(PointModel.hasClassMultiplicity_iff _ a b w₀ φ nw).mp hw,
      (PointModel.hasClassMultiplicity_iff _ a b z₀ φ nz).mp hz]
  · rw [hhat]
    refine ⟨Finsupp.single default 1, (Finsupp.mem_supported _ _).2 fun x _ => rfl,
      LinearMap.zero_apply _, ?_, fun c _ => ?_⟩
    · rw [LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
      exact one_ne_zero
    · rw [LinearMap.range_zero, Submodule.mem_bot, Submodule.mem_bot, sub_eq_zero]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (c default) with h0 | h0
      · exact Or.inl (Finsupp.ext fun q => by rw [Unique.eq_default q, h0, Finsupp.zero_apply])
      · exact Or.inr (Finsupp.ext fun q => by
          rw [Unique.eq_default q, h0, Finsupp.single_eq_same])
  · rw [IsKnotFilteredComplex.eulerSum, finsum_unique, Int.negOnePow_zero, Units.val_one,
      one_smul, LaurentPolynomial.T_zero]
    exact hΔ
  · exact (map_zero MvPolynomial.constantCoeff).symm

/-- **The case of genus zero.**  On a diagram without circles of a knot, every family of
endomorphisms gives a filtered hat complex equivalent to the hat complex of the knot. -/
theorem exists_isHolomorphicHatComplex_of_genus_zero
    (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
        ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
          IsHatComplex D J (Set.finite_range z).toFinset C ∧
          (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
          (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hG : G.Presents K.reverse) (h₀ : IsHatKnotComplex K C₀)
    (h : IsKnotFilteredComplex.IsDiagramOf a b w₀ z₀ K)
    (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    ∃ C, IsHolomorphicHatComplex a b w₀ z₀ J K C ∧ C.Equivalent C₀ :=
  have e := equivalent_pointComplex_of_isDiagramOf hcmp hG h₀.reverse h
  ⟨pointComplex PUnit,
    isHolomorphicHatComplex_pointComplex h (isNormalizedAlexanderPolynomial_one h₀ e) J, e.symm⟩

/-- **The case of genus zero at generic paths**, from the proved counts in nice diagrams and the effect
of extra pairs of basepoints. -/
theorem holdsForGenericPath_isHolomorphicHatComplex_genus_zero
    (hBP : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
      ∀ z' : Fin D'.k → D'.Surface,
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
      ∀ data' : AnalyticData D',
      ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
          (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
            ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
          ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
            IsHatComplex D' J' (Set.finite_range z').toFinset C' →
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
            ∃ μ a : ℤ,
              C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
              (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
                GradedModule.GradedTensor (ZMod 2)
                  (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                  (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                    fun _ => (p.2 : ℚ)) (e, s))) ∧
              ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
                degreeHomology (vPower (D.k - 1)) e))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (S : Type)
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    (a b : Fin 0 → Set S) (w z : S) (B : Set S) (V : Set (SymmetricProductSpace S 0))
    (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) (C₀ : GridConcordance.FilteredComplex)
    (h₀ : IsHatKnotComplex K C₀) :
    HoldsForGenericPath hT fun J =>
      ∃ C, IsHolomorphicHatComplex a b w z J K C ∧ C.Equivalent C₀ := by
  obtain ⟨n, G₀, hG₀⟩ := h₀.1
  obtain ⟨m, rfl⟩ := hG₀.exists_add_two
  obtain ⟨hG, hcmp⟩ := exists_gridComparison hG₀
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    counts_in_nice_diagrams_polygonDomain
    fun D z hK hD data D' hk' z' hK' hD' data' => hBP K D z hK hD data D' hk' z' hK' hD' data'
  exact ⟨univ, IsGδ.univ, dense_univ, fun J _ =>
    exists_isHolomorphicHatComplex_of_genus_zero hcmp hG h₀ h J.1⟩

end FloerAnalysis.Grid
