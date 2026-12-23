/-
Right inverses of generalised Laplacians near every point.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Globalise
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Transfer.Assembly
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.DoubledBundle
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Semiregular

/-!
# Local right inverses

A local parametrix of the two term complex of a generalised Laplacian `D`, restricted from the
second copy of the bundle to the first, is a right inverse of `D` up to smoothing.

## Main results

* `BVTheory.IsLocalParametrix.exists_isRightInverse`: right inverses from local parametrices.
* `BVTheory.IsGeneralisedLaplacian.exists_isRightInverse`: the right inverses.
-/

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Function Set Filter

noncomputable section

universe u

namespace BVTheory

attribute [-simp] Fin.natAdd_eq_addNat

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- A proper map of two copies of a bundle, read from one half to another, is proper. -/
theorem IsProperFieldMap.halves {A : FieldOp E.double} (hA : IsProperFieldMap A)
    (ι : (Fin E.size → ℝ) →L[ℝ] (Fin E.double.size → ℝ))
    (π : (Fin E.double.size → ℝ) →L[ℝ] (Fin E.size → ℝ))
    (hι : ∀ x v, (E.double.proj x).mulVec (ι v) = ι ((E.proj x).mulVec v))
    (hπ : ∀ x w, π ((E.double.proj x).mulVec w) = (E.proj x).mulVec (π w)) :
    IsProperFieldMap fun u x => π (A (fun y => ι (u y)) x) := by
  have hs : ∀ {u : M → Fin E.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.double.size → ℝ) ∞ fun y => ι (u y) := fun hu =>
    ι.contMDiff.comp hu
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun m Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
    fun C hC => ?_, fun C hC => ?_⟩
  · funext x
    rw [show (fun y => ι ((u + v) y)) = (fun y => ι (u y)) + fun y => ι (v y) from
      funext fun y => ι.map_add _ _, hA.map_add _ _ (hs hu) (hs hv)]
    exact π.map_add _ _
  · funext x
    rw [show (fun y => ι ((c • u) y)) = c • fun y => ι (u y) from funext fun y => ι.map_smul c _,
      hA.map_smul c _ (hs hu)]
    exact π.map_smul c _
  · exact π.contMDiff.comp (hA.contMDiff_family m (fun t y => ι (Φ t y)) (ι.contMDiff.comp hΦ))
  · funext x
    rw [show (fun y => ι (E.projectField u y)) = E.double.projectField fun y => ι (u y) from
      funext fun y => (hι y (u y)).symm, hA.apply_projectField _ (hs hu)]
  · funext x
    exact (hπ x _).symm.trans (congrArg π (congrFun (hA.projectField_apply _ (hs hu)) x))
  · obtain ⟨C', hC', h⟩ := hA.exists_input C hC
    refine ⟨C', hC', fun u hu h0 x hx => ?_⟩
    show π (A (fun y => ι (u y)) x) = 0
    rw [h (fun y => ι (u y)) (hs hu) (fun y hy => (h0 y hy).mono fun z hz => by simp [hz]) x hx]
    exact π.map_zero
  · obtain ⟨C', hC', h⟩ := hA.exists_output C hC
    refine ⟨C', hC', fun u hu hsub x hx => ?_⟩
    show π (A (fun y => ι (u y)) x) = 0
    rw [h (fun y => ι (u y)) (hs hu) ((tsupport_comp_subset ι.map_zero u).trans hsub) x hx]
    exact π.map_zero

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {D : FieldOp E}

omit [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- **A local parametrix of the two term complex gives a right inverse** up to smoothing, of
degree zero and living over the support of the parametrix. -/
theorem IsLocalParametrix.exists_isRightInverse {U W : Set M} {H : FieldOp E.double}
    (hH : IsLocalParametrix μ (doubleOp D) U W H) (hDf : IsFieldOperator 0 D) {θ : M → ℝ}
    (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) (hθc : HasCompactSupport θ) (hθW : tsupport θ ⊆ W) :
    ∃ L L' K, IsRightInverse μ D θ L L' K ∧ IsHomogeneousFieldMap 0 L ∧
      ∃ C ⊆ U, IsCompact C ∧ ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        ((∀ y ∈ C, u =ᶠ[𝓝 y] 0) → L u = 0) ∧ ∀ x ∉ C, L u x = 0 := by
  obtain ⟨H', hH'⟩ := hH.exists_transpose
  obtain ⟨K, hK, ⟨C, hC, hKC⟩, hKP, hKR⟩ := hH.isSmoothingMap_mulField θ hθ hθc hθW
  have hpair : IsTransposePair μ (H ∘ mulField E.double θ : FieldOp E.double)
      (mulField E.double θ ∘ H' : FieldOp E.double) := hH'.comp (isTransposePair_mulField hθ)
  set A : FieldOp E.double := H ∘ mulField E.double θ
  set A' : FieldOp E.double := mulField E.double θ ∘ H'
  let L : FieldOp E := fun u y => firstHalf E.size (A (fun z => inSecond E.size (u z)) y)
  let L' : FieldOp E := fun v y => secondHalf E.size (A' (fun z => inFirst E.size (v z)) y)
  have hin : ∀ (y : M) (v : Fin E.size → ℝ),
      (E.double.proj y).mulVec (inFirst E.size v) = inFirst E.size ((E.proj y).mulVec v) :=
    fun y v => by
      refine ext_halves ((firstHalf_double_proj y _).trans ?_)
        ((secondHalf_double_proj y _).trans ?_)
      · rw [show firstHalf E.size (inFirst E.size v) = v from funext fun a => by simp]
        exact funext fun a => by simp
      · rw [show secondHalf E.size (inFirst E.size v) = 0 from funext fun a => by simp,
          Matrix.mulVec_zero]
        exact funext fun a => by simp
  have hL : IsProperFieldMap L := hpair.left.halves (inSecond E.size) (firstHalf E.size)
    double_proj_inSecond firstHalf_double_proj
  have hL' : IsProperFieldMap L' := hpair.right.halves (inFirst E.size) (secondHalf E.size) hin
    secondHalf_double_proj
  have hins : ∀ {u : M → Fin E.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.double.size → ℝ) ∞ fun z => inSecond E.size (u z) := fun hu =>
    (inSecond E.size).contMDiff.comp hu
  obtain ⟨C₀, hC₀U, hC₀, hin₀, hout₀⟩ := hH.exists_support
  have hhom : IsHomogeneousFieldMap 0 L := fun u hu a y h => by
    refine hH.isHomogeneous _ ((isProperFieldMap_mulField hθ).contMDiff_apply (hins hu))
      (Fin.castAdd E.size a) y fun z i hi => ?_
    simp only [mulField_apply, Pi.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    show (E.double.proj z).mulVec (inSecond E.size (u z)) i = 0
    rw [double_proj_inSecond]
    induction i using Fin.addCases with
    | left c => simp
    | right c =>
      simp only [Fin.append_left, Fin.append_right] at hi
      rw [inSecond_natAdd]
      show ∑ b, E.proj z c b * u z b = 0
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : E.degree c = E.degree b
      · rw [h z b (by omega), mul_zero]
      · rw [E.proj_eq_zero z c b hb, zero_mul]
  have hzero : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ((∀ y ∈ C₀, u =ᶠ[𝓝 y] 0) → L u = 0) ∧ ∀ y ∉ C₀, L u y = 0 := fun u hu => by
    have hz := (isProperFieldMap_mulField (E := E.double) hθ).contMDiff_apply (hins hu)
    refine ⟨fun h0 => funext fun y => ?_, fun y hy => ?_⟩
    · show firstHalf E.size (A (fun z => inSecond E.size (u z)) y) = 0
      rw [show A (fun z => inSecond E.size (u z)) = 0 from hin₀ _ hz fun q hq => ?_]
      · exact (firstHalf E.size).map_zero
      · filter_upwards [h0 q hq] with w hw
        funext c
        simp [mulField_apply, FieldBundle.projectField, hw]
    · show firstHalf E.size (A (fun z => inSecond E.size (u z)) y) = 0
      rw [show A (fun z => inSecond E.size (u z)) y = 0 from hout₀ _ hz y hy]
      exact (firstHalf E.size).map_zero
  refine ⟨L, L', fun p q a b => K p q (Fin.natAdd E.size a) (Fin.natAdd E.size b),
    ⟨⟨hL, hL', fun u v hu huc hv hvc => ?_⟩, fun a b => hK _ _, ⟨C, hC, fun p q hp => ?_⟩,
      fun p q => ?_, fun u hu huc p a => ?_⟩, hhom, C₀, hC₀U, hC₀, hzero⟩
  · have h := hpair.integral_eq (fun z => inSecond E.size (u z)) (fun z => inFirst E.size (v z))
      (hins hu) (huc.comp_left (map_zero _)) ((inFirst E.size).contMDiff.comp hv)
      (hvc.comp_left (map_zero _))
    refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
      (h.trans (integral_congr_ae (.of_forall fun y => ?_)))
    · show _ = ∑ i : Fin (E.size + E.size), A (fun z => inSecond E.size (u z)) y i *
        inFirst E.size (v y) i
      rw [Fin.sum_univ_add]
      simp [L]
    · show ∑ i : Fin (E.size + E.size), inSecond E.size (u y) i *
        A' (fun z => inFirst E.size (v z)) y i = _
      rw [Fin.sum_univ_add]
      simp [L']
  · funext a b
    exact congrFun (congrFun (hKC p q (.inl hp)) _) _
  · funext a b
    have e : K p q * E.double.proj q = K p q := by
      rw [← hKP p q, Matrix.mul_assoc, E.double.proj_mul_proj]
    have h := congrFun (congrFun e (Fin.natAdd E.size a)) (Fin.natAdd E.size b)
    refine Eq.trans ?_ h
    show _ = ∑ j : Fin (E.size + E.size), K p q (Fin.natAdd E.size a) j *
      E.double.proj q j (Fin.natAdd E.size b)
    rw [Fin.sum_univ_add]
    simp [doubleMatrix]
    rfl
  · obtain ⟨r, hr⟩ := hDf.isDiffOp
    set z : M → Fin E.double.size → ℝ := mulField E.double θ fun y => inSecond E.size (u y) with hz
    have hz1 : z = fun y => inSecond E.size (θ y • (E.proj y).mulVec (u y)) := funext fun y => by
      rw [map_smul]
      exact congrArg (θ y • ·) (double_proj_inSecond y (u y))
    have hzP : E.double.projectField z = z := funext fun y => by
      rw [hz1]
      refine (double_proj_inSecond y _).trans (congrArg (inSecond E.size) ?_)
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, E.proj_mul_proj]
    have hQz : doubleOp D z = 0 := funext fun y => by
      show inSecond E.size (D (fun q => firstHalf E.size (z q)) y) = 0
      rw [show (fun q => firstHalf E.size (z q)) = 0 from funext fun q => funext fun b => by
        rw [hz1]; simp, hr.map_zero, Pi.zero_apply, map_zero]
    have hH0 : H 0 = 0 := hH'.left.map_zero
    have h := hKR (fun y => inSecond E.size (u y)) (hins hu) p (Fin.natAdd E.size a)
    simp only [comp_apply, homotopyRemainder, ← hz, hzP, hQz, hH0, sub_zero] at h
    have e1 : z p (Fin.natAdd E.size a) = θ p * E.projectField u p a := by
      rw [hz1]
      simp [FieldBundle.projectField]
    have e2 : doubleOp D (H z) p (Fin.natAdd E.size a) = D (L u) p a := inSecond_natAdd _ a
    rw [Pi.sub_apply, Pi.sub_apply, e1, e2] at h
    have e3 : ∫ y, ∑ j, K p y (Fin.natAdd E.size a) j * inSecond E.size (u y) j ∂μ =
        ∫ y, ∑ b, K p y (Fin.natAdd E.size a) (Fin.natAdd E.size b) * u y b ∂μ :=
      integral_congr_ae (.of_forall fun y => by
        show ∑ j : Fin (E.size + E.size), K p y (Fin.natAdd E.size a) j *
          inSecond E.size (u y) j = _
        rw [Fin.sum_univ_add]
        simp)
    rw [← e3]
    exact eq_add_of_sub_eq' h

/-- **A generalised Laplacian has right inverses up to smoothing near every point.** -/
theorem IsGeneralisedLaplacian.exists_isRightInverse (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) (hDf : IsFieldOperator 0 D) (x : M) :
    ∃ θ L L' K, IsRightInverse μ D θ L L' K ∧ θ =ᶠ[𝓝 x] 1 := by
  obtain ⟨W, hW, hxW, H, hH⟩ := (hD.isEllipticComplex_doubleOp hDf).exists_isLocalParametrix hμ
    isOpen_univ (mem_univ x)
  obtain ⟨θ, hθ, hθc, hθW, hθ1⟩ := exists_bump_eq_one (n := n) hW (finite_singleton x)
    (singleton_subset_iff.2 hxW)
  obtain ⟨L, L', K, hR, -⟩ := hH.exists_isRightInverse hDf hθ hθc hθW
  exact ⟨θ, L, L', K, hR, hθ1 x rfl⟩

end BVTheory
