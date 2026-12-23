/-
The Thom class of a complex vector bundle and that of its oriented real bundle.
-/
import Canon.AlgebraicTopology.IntegralEulerClass
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSum
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CubeValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ThomFrame
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.OrientationInvariance

/-!
# The Thom class of the real bundle

The fibres of a complex vector bundle are oriented by the real bases `v₁, i v₁, …, vₙ, i vₙ`.  With
these orientations the Thom classes of the real bundle are those of the complex bundle.

## Main definition

* `ComparisonTheorems.FramingNumber.realBasis`: the real basis of a complex basis.

## Main results

* `ComparisonTheorems.FramingNumber.vectorBundle_real`: a complex vector bundle is a real vector bundle.
* `ComparisonTheorems.FramingNumber.isThomClass_iff_isIntegralThomClass`: its Thom classes.
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology Bundle FurtherTheory Module

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {T : Type} [AddCommGroup T] [Module ℂ T] {n : ℕ}

/-- The real basis `v₁, i v₁, …, vₙ, i vₙ` of a complex basis. -/
def realBasis (v : Basis (Fin n) ℂ T) : Basis (Fin (2 * n)) ℝ T :=
  (Complex.basisOneI.smulTower' v).reindex (finProdFinEquiv.trans (finCongr (mul_comm n 2)))

/-- The vectors of the real basis. -/
theorem realBasis_apply (v : Basis (Fin n) ℂ T) (k : Fin (2 * n)) :
    realBasis v k = Complex.basisOneI ((finProdFinEquiv.trans
      (finCongr (mul_comm n 2))).symm k).2 • v ((finProdFinEquiv.trans
        (finCongr (mul_comm n 2))).symm k).1 := by
  rw [realBasis, Basis.reindex_apply, Basis.smulTower'_apply]

/-- The real coordinates are the real and imaginary parts of the complex coordinates. -/
theorem complexOfReal_equivFun (v : Basis (Fin n) ℂ T) (t : T) :
    complexOfReal n ((realBasis v).equivFun t) = v.equivFun t := by
  funext j
  have h (r : Fin 2) : (realBasis v).equivFun t ⟨2 * j + r, by omega⟩ =
      Complex.basisOneI.repr (v.equivFun t j) r := by
    have e : (finProdFinEquiv.trans (finCongr (mul_comm n 2))).symm ⟨2 * j + r, by omega⟩ =
        (j, r) := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [add_comm]
    rw [Basis.equivFun_apply, realBasis, Basis.repr_reindex_apply, Basis.smulTower'_repr, e]
    rfl
  have h0 := h 0
  have h1 := h 1
  rw [Complex.coe_basisOneI_repr] at h0 h1
  exact Complex.ext h0 h1

/-- The class of the complex orientation of `ℂ^n`, read in `ℝ^(2n)`. -/
theorem map_complexOfReal_complexGenerator (n : ℕ) :
    map ℤ ℤ (2 * n) (complexOfReal n) (mapsTo_complexOfReal n) (complexGenerator n) =
      (-1 : ℤ) ^ (2 * n * (2 * n + 1) / 2) • euclideanGenerator ℤ (2 * n) := by
  have h := evalChain_complexGenerator_cubeChain n
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_euclideanGenerator ℤ (2 * n)
    (map ℤ ℤ (2 * n) (complexOfReal n) (mapsTo_complexOfReal n) (complexGenerator n))
  rw [hr, map_smul, evalChain_euclideanGenerator_cubeChain, smul_eq_mul] at h
  have hs : (-1 : ℤ) ^ (2 * n * (2 * n + 1) / 2) * (-1) ^ (2 * n * (2 * n + 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hr, mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (h.trans hs.symm)]

/-- **The orientation.**  A class is the generator of the orientation by the real basis of a complex
basis when the complex coordinates carry the class of the complex orientation to it. -/
theorem isOrientationGenerator_realBasis_iff [TopologicalSpace T] (v : Basis (Fin n) ℂ T)
    {φ : (Fin n → ℂ) ≃L[ℂ] T} (hφ : ∀ z, φ z = ∑ i, z i • v i)
    (hm : Set.MapsTo (φ : C(Fin n → ℂ, T)) {0}ᶜ {0}ᶜ)
    (c : relativeCohomology ℤ T ℤ ({0}ᶜ : Set T) (2 * n)) :
    IsOrientationGenerator (2 * n) (realBasis v).orientation c ↔
      map ℤ ℤ (2 * n) (φ : C(Fin n → ℂ, T)) hm c = complexGenerator n := by
  let κ : (Fin n → ℂ) ≃L[ℝ] (Fin (2 * n) → ℝ) := (realBasis (Pi.basisFun ℂ (Fin n))).equivFunL
  let ψ : T ≃L[ℝ] (Fin n → ℂ) :=
    ⟨φ.symm.toLinearEquiv.restrictScalars ℝ, φ.symm.continuous, φ.continuous⟩
  let χ : T ≃L[ℝ] (Fin (2 * n) → ℝ) := ψ.trans κ
  have hv (j : Fin n) : φ (Pi.basisFun ℂ (Fin n) j) = v j := by
    simp [hφ, Pi.single_apply, ite_smul]
  have hχ : (realBasis v).map χ.toLinearEquiv = Pi.basisFun ℝ (Fin (2 * n)) := by
    refine Basis.eq_of_apply_eq fun k => ?_
    have h : φ.symm (realBasis v k) = realBasis (Pi.basisFun ℂ (Fin n)) k := by
      rw [ContinuousLinearEquiv.symm_apply_eq, realBasis_apply, realBasis_apply, map_smul, hv]
    change κ (φ.symm (realBasis v k)) = _
    rw [h]
    funext i
    exact (Basis.equivFun_self _ _ _).trans (by simp [Pi.single_apply, eq_comm])
  have hg : map ℤ ℤ (2 * n) (κ : C(Fin n → ℂ, Fin (2 * n) → ℝ)) κ.mapsTo_compl_zero
      ((-1 : ℤ) ^ (2 * n * (2 * n + 1) / 2) • euclideanGenerator ℤ (2 * n)) =
        complexGenerator n := by
    rw [← map_complexOfReal_complexGenerator]
    refine map_map_of_comp_eq_id ℤ ℤ (2 * n) _ _ _ _ (ContinuousMap.ext fun z => ?_) _
    exact complexOfReal_equivFun (Pi.basisFun ℂ (Fin n)) z
  have ho : Orientation.map (Fin (2 * n)) χ.toLinearEquiv (realBasis v).orientation =
      (Pi.basisFun ℝ (Fin (2 * n))).orientation := by
    rw [← Basis.orientation_map, hχ]
  have h₁ : Set.MapsTo ((⟨χ, χ.continuous⟩ : C(T, Fin (2 * n) → ℝ)).comp (φ : C(Fin n → ℂ, T)))
      {0}ᶜ {0}ᶜ := χ.mapsTo_compl_zero.comp hm
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [map_eq_map_of_map_orientation_eq ℤ ℤ (2 * n) (2 * n) θ χ _ (hθ.trans ho.symm), ← hg]
    refine (map_map ℤ ℤ (2 * n) _ _ _ _ _ h₁).trans ?_
    refine LinearMap.congr_fun (map_congr ℤ ℤ (2 * n) _ _ (ContinuousMap.ext fun z => ?_)) _
    exact congrArg κ (φ.symm_apply_apply z)
  · intro h
    refine ⟨χ, ho, ?_⟩
    rw [← map_map_of_comp_eq_id ℤ ℤ (2 * n) (φ : C(Fin n → ℂ, T))
      (⟨ψ, ψ.continuous⟩ : C(T, Fin n → ℂ)) hm ψ.mapsTo_compl_zero
      (ContinuousMap.ext φ.apply_symm_apply) c, h, ← hg]
    exact map_map ℤ ℤ (2 * n) _ _ _ _ _ χ.mapsTo_compl_zero

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- A complex vector bundle is a real vector bundle. -/
theorem vectorBundle_real : VectorBundle ℝ F V := by
  have h : ∀ (e : Trivialization F (π F V)) [MemTrivializationAtlas e], e.IsLinear ℝ := fun e _ =>
    ⟨fun _ hb => ⟨(e.linear ℂ hb).map_add, fun r => (e.linear ℂ hb).map_smul (r : ℂ)⟩⟩
  refine ⟨h, fun e e' _ _ => ?_⟩
  refine ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).continuous.comp_continuousOn
    (continuousOn_coordChange ℂ e e')).congr fun b hb => ContinuousLinearMap.ext fun v => ?_
  exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply (R := ℂ) e' hb v).symm

attribute [local instance] vectorBundle_real

/-- **The Thom classes** of a complex vector bundle are those of its real bundle, with the complex
orientations of the fibres. -/
theorem isThomClass_iff_isIntegralThomClass [FiniteDimensional ℂ F] (hF : finrank ℂ F = n)
    {o : ∀ b, Orientation ℝ (V b) (Fin (2 * n))}
    (ho : ∀ b, ∃ v : Basis (Fin n) ℂ (V b), o b = (realBasis v).orientation)
    (u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n)) :
    IsThomClass F V n u ↔ IsIntegralThomClass (2 * n) F V o u := by
  have key (b : B) : ∃ φ : (Fin n → ℂ) ≃L[ℂ] V b,
      IsOrientationGenerator (2 * n) (o b) (map ℤ ℤ (2 * n) (fiberInclusion F V b)
        (mapsTo_fiberInclusion F V b) u) ↔ map ℤ ℤ (2 * n) (fibreFrame F V b φ)
          (mapsTo_fibreFrame F V b φ) u = complexGenerator n := by
    obtain ⟨v, hv⟩ := ho b
    obtain ⟨φ, hφ⟩ := exists_continuousLinearEquiv hF v.linearIndependent
    refine ⟨φ, ?_⟩
    have hm : Set.MapsTo (φ : C(Fin n → ℂ, V b)) {0}ᶜ {0}ᶜ := fun z hz h =>
      hz (φ.map_eq_zero_iff.1 h)
    rw [hv, isOrientationGenerator_realBasis_iff v hφ hm]
    exact Eq.congr_left (map_map ℤ ℤ (2 * n) (fiberInclusion F V b) (φ : C(Fin n → ℂ, V b)) _ hm u
      (mapsTo_fibreFrame F V b φ))
  constructor
  · intro h b
    obtain ⟨φ, hφ⟩ := key b
    exact hφ.2 (h b φ)
  · intro h
    refine isThomClass_of_exists fun b => ?_
    obtain ⟨φ, hφ⟩ := key b
    exact ⟨φ, hφ.1 (h b)⟩

end ComparisonTheorems.FramingNumber
