/-
The Euler class of the tautological line bundle over the Riemann sphere.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Canon.Lemmas.RelativeCohomology.SphereLineSection

/-!
# The tautological line bundle over the Riemann sphere

The tautological complex line bundle over the Riemann sphere has the Euler number `-1`: its section
`x ↦ conj x / (1 + |x|²)` vanishes at `0` alone and turns once clockwise there.

## Main definition

* `ComparisonTheorems.FramingNumber.sphereLine`: the bundle, as a complex vector bundle.

## Main result

* `ComparisonTheorems.FramingNumber.exists_sphereLine_euler`: its Euler class, for an integral multiple
  of the class of the complex orientation on the fibres.
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology Bundle OpenCochains OnePoint Set

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The tautological line bundle over the Riemann sphere, as a complex vector bundle. -/
def sphereLine : VectorBundleCore ℂ (OnePoint ℂ) ℂ (Fin 2) where
  baseSet := sphereBaseSet
  isOpen_baseSet := isOpen_sphereBaseSet
  indexAt := Bundle.sphereLine.indexAt
  mem_baseSet_at := Bundle.sphereLine.mem_baseSet_at
  coordChange i j x := sphereTransition i j x • ContinuousLinearMap.id ℂ ℂ
  coordChange_self := Bundle.sphereLine.coordChange_self
  continuousOn_coordChange i j :=
    ((Bundle.sphereLine.continuousOn_coordChange i j).clm_apply
      (continuousOn_const (c := (1 : ℂ)))).congr (fun _ _ => (mul_one _).symm) |>.smul
        continuousOn_const
  coordChange_comp := Bundle.sphereLine.coordChange_comp

/-- Complex conjugation, as a continuous map. -/
def conjMap : C(ℂ, ℂ) := ⟨starRingEnd ℂ, Complex.continuous_conj⟩

/-- Conjugation keeps the numbers other than zero. -/
theorem mapsTo_conjMap : MapsTo conjMap ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
  fun _ hx h => hx ((map_eq_zero (starRingEnd ℂ)).1 h)

/-- Conjugation reverses the complex orientation of the plane. -/
theorem map_conjMap_complexClass :
    map ℤ ℤ 2 conjMap mapsTo_conjMap (complexClass ℤ) = -complexClass ℤ := by
  have h : MapsTo (complexCoords.comp conjMap) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    mapsTo_complexCoords.comp mapsTo_conjMap
  have h' : MapsTo ((⟨reflectLast 1, (reflectLast 1).continuous⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).comp
      complexCoords) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    (reflectLast 1).mapsTo_compl_zero.comp mapsTo_complexCoords
  rw [complexClass_eq_neg_euclideanGenerator, map_map ℤ ℤ 2 complexCoords conjMap _ _ _ h, map_neg,
    map_neg, map_congr ℤ ℤ 2 h h' ?_, ← map_map ℤ ℤ 2 _ complexCoords
      (reflectLast 1).mapsTo_compl_zero mapsTo_complexCoords, map_reflectLast_euclideanGenerator,
    map_neg]
  ext z i
  fin_cases i <;> simp [complexCoords, conjMap, reflectLast_apply, Fin.last]

/-- Near its zero the section of the tautological bundle is homotopic to the conjugation, as a map
to the fibre over `0`. -/
theorem map_sphereFinite_map_sphereSection
    (u : relativeCohomology ℤ (TotalSpace ℂ Bundle.sphereLine.Fiber) ℤ
      (deletedSpace ℂ Bundle.sphereLine.Fiber) 2) :
    map ℤ ℤ 2 sphereFinite mapsTo_sphereFinite
        (map ℤ ℤ 2 sphereSection mapsTo_sphereSection u) =
      map ℤ ℤ 2 conjMap mapsTo_conjMap
        (map ℤ ℤ 2 (fiberInclusion ℂ Bundle.sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
          (mapsTo_fiberInclusion ℂ Bundle.sphereLine.Fiber _) u) := by
  have hq : ∀ (t : unitInterval) (x : ℂ), ((1 + (1 - (t : ℝ)) * Complex.normSq x : ℝ) : ℂ) ≠ 0 :=
    fun t x => Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (sub_nonneg.2 t.2.2) (Complex.normSq_nonneg x))).ne'
  let H : C(unitInterval × ℂ, TotalSpace ℂ Bundle.sphereLine.Fiber) :=
    sphereLineChartZero.comp ⟨fun p => (((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2,
        (starRingEnd ℂ) p.2 / ((1 + (1 - (p.1 : ℝ)) * Complex.normSq p.2 : ℝ) : ℂ)),
      (((Complex.continuous_ofReal.comp (continuous_const.sub
          (continuous_subtype_val.comp continuous_fst))).mul continuous_snd).prodMk
        ((Complex.continuous_conj.comp continuous_snd).div
          (Complex.continuous_ofReal.comp (continuous_const.add ((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).mul
              (Complex.continuous_normSq.comp continuous_snd)))) fun p => hq p.1 p.2))⟩
  have h0 : MapsTo (sphereSection.comp sphereFinite) ({0}ᶜ : Set ℂ)
      (deletedSpace ℂ Bundle.sphereLine.Fiber) := mapsTo_sphereSection.comp mapsTo_sphereFinite
  have h1 : MapsTo ((fiberInclusion ℂ Bundle.sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ)).comp conjMap)
      ({0}ᶜ : Set ℂ) (deletedSpace ℂ Bundle.sphereLine.Fiber) :=
    (mapsTo_fiberInclusion ℂ Bundle.sphereLine.Fiber _).comp mapsTo_conjMap
  refine (map_map ℤ ℤ 2 _ _ _ _ u h0).trans (Eq.trans ?_ (map_map ℤ ℤ 2 _ _ _ _ u h1).symm)
  refine LinearMap.congr_fun (map_eq_of_homotopy ℤ ℤ 2 h0 h1 H (fun x => ?_) (fun x => ?_)
    fun t x hx => ?_) u
  · change sphereLineChartZero (((1 - (0 : ℝ) : ℝ) : ℂ) * x, _ /
      ((1 + (1 - (0 : ℝ)) * Complex.normSq x : ℝ) : ℂ)) = sphereLineChartZero (x, _)
    rw [sub_zero, Complex.ofReal_one, one_mul, one_mul]
  · change sphereLineChartZero (((1 - (1 : ℝ) : ℝ) : ℂ) * x, _ /
      ((1 + (1 - (1 : ℝ)) * Complex.normSq x : ℝ) : ℂ)) = _
    rw [sub_self, Complex.ofReal_zero, zero_mul, zero_mul, add_zero, Complex.ofReal_one, div_one,
      sphereLineChartZero_apply]
    rfl
  · change sphereLineChartZero _ ∈ _
    rw [sphereLineChartZero_apply]
    exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hx) (hq t x)

/-- The class of the complex orientation of the plane has the value `1` on the square around `0`. -/
theorem evalChain_complexClass :
    evalChain ℤ ℤ (squareChain planeToComplex) singularChainBoundary_squareChain_planeToComplex_mem
      (complexClass ℤ) = 1 := by
  obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _ (euclideanGenerator ℤ (1 + 1))
  have h := evalChain_euclideanGenerator_two ℤ
  rw [← hχ, evalChain_mk] at h
  rw [complexClass_eq_neg_euclideanGenerator, map_neg, map_neg]
  change -(evalChain ℤ ℤ _ _ (map ℤ ℤ (1 + 1) complexCoords mapsTo_complexCoords
    (euclideanGenerator ℤ (1 + 1)))) = 1
  rw [← hχ, map_mk, evalChain_mk]
  refine neg_eq_iff_eq_neg.2 (Eq.trans ?_ h)
  refine (linearCombination_singularCochainMap_squareChain ℤ _ _ χ.1).trans ?_
  refine congrArg (fun g => Finsupp.linearCombination ℤ χ.1 (squareChain g)) ?_
  ext p i
  fin_cases i <;> simp [complexCoords, planeToComplex, planeToEuclidean]

section Frames

variable {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F] (V : B → Type)
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- The map of a complex vector space to the total space given by a linear map to the fibre over
`b`. -/
def linearFrame {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (b : B)
    (φ : E ≃L[ℂ] V b) : C(E, TotalSpace F V) :=
  ⟨fun z => ⟨b, φ z⟩, (FiberBundle.continuous_totalSpaceMk F V b).comp φ.continuous⟩

/-- Nonzero vectors go to nonzero vectors. -/
theorem mapsTo_linearFrame {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (b : B)
    (φ : E ≃L[ℂ] V b) : MapsTo (linearFrame F V b φ) ({0}ᶜ : Set E) (nonzeroVectors F V) :=
  fun _ hz h => hz (φ.map_eq_zero_iff.1 h)

variable {F V}

/-- For a class of a complex line bundle, the linear identifications of a fibre with `ℂ^1` and one
with `ℂ` are the same test. -/
theorem map_linearFrame_iff (k : ℤ) (v : relativeCohomology ℤ (TotalSpace F V) ℤ
    (nonzeroVectors F V) 2) (b : B) (φ₀ : ℂ ≃L[ℂ] V b) :
    (∀ φ : (Fin 1 → ℂ) ≃L[ℂ] V b, map ℤ ℤ 2 (linearFrame F V b φ) (mapsTo_linearFrame F V b φ) v =
        k • complexGenerator 1) ↔
      map ℤ ℤ 2 (linearFrame F V b φ₀) (mapsTo_linearFrame F V b φ₀) v = k • complexClass ℤ := by
  have hl : MapsTo (⟨fun z _ => z, by fun_prop⟩ : C(ℂ, Fin 1 → ℂ)) ({0}ᶜ : Set ℂ)
    ({0}ᶜ : Set (Fin 1 → ℂ)) := fun z hz h => hz (congrFun h 0)
  constructor
  · intro hv
    have h := congrArg (map ℤ ℤ 2 _ hl)
      (hv ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans φ₀))
    rw [complexGenerator_one, map_smul, map_map_of_comp_eq_id ℤ ℤ 2 oneCoord _ mapsTo_oneCoord hl
      (ContinuousMap.ext fun z => rfl), map_map ℤ ℤ 2 _ _ _ hl v
        ((mapsTo_linearFrame F V b _).comp hl)] at h
    refine Eq.trans ?_ h
    exact LinearMap.congr_fun (map_congr ℤ ℤ 2 _ _ (ContinuousMap.ext fun z => rfl)) v
  · intro hv φ
    have ha : φ₀.symm (φ 1) ≠ 0 := fun h =>
      one_ne_zero (φ.map_eq_zero_iff.1 (φ₀.symm.map_eq_zero_iff.1 h))
    have e : linearFrame F V b φ =
        ((linearFrame F V b φ₀).comp (scalarMap (φ₀.symm (φ 1)))).comp oneCoord := by
      refine ContinuousMap.ext fun z => congrArg (TotalSpace.mk b) ?_
      change φ z = φ₀ (φ₀.symm (φ 1) * z 0)
      rw [mul_comm, ← smul_eq_mul, map_smul, φ₀.apply_symm_apply, ← map_smul]
      exact congrArg φ (funext fun i => by rw [Subsingleton.elim i 0]; simp)
    have h1 : MapsTo ((linearFrame F V b φ₀).comp (scalarMap (φ₀.symm (φ 1)))) ({0}ᶜ : Set ℂ)
      (nonzeroVectors F V) := (mapsTo_linearFrame F V b φ₀).comp (mapsTo_scalarMap ha)
    have h2 : MapsTo (((linearFrame F V b φ₀).comp (scalarMap (φ₀.symm (φ 1)))).comp oneCoord)
      ({0}ᶜ : Set (Fin 1 → ℂ)) (nonzeroVectors F V) := h1.comp mapsTo_oneCoord
    rw [complexGenerator_one, ← map_mul_complexClass ℤ ha, ← map_smul, ← map_smul, ← hv,
      map_map ℤ ℤ 2 _ _ _ _ v h1, map_map ℤ ℤ 2 _ _ _ _ v h2]
    exact LinearMap.congr_fun (map_congr ℤ ℤ 2 _ _ e) v

end Frames

/-- The projection of a real vector bundle pulls exactly one class back to the absolute class of a
relative class `u`: the pull-back of `u` along the zero section. -/
theorem map_projection_eq_forget_iff {B : Type} [TopologicalSpace B] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} {S : Set (TotalSpace F E)}
    (u : relativeCohomology ℤ (TotalSpace F E) ℤ S n) (x : singularCohomologyB ℤ B ℤ n) :
    singularCohomologyB.map ℤ ℤ n (Bundle.projection F E) x = forget ℤ (TotalSpace F E) ℤ S n u ↔
      x = forget ℤ B ℤ ∅ n (map ℤ ℤ n (zeroSectionMap F E) (mapsTo_empty _ _) u) := by
  constructor
  · intro h
    rw [forget_map, ← h, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      projection_comp_zeroSectionMap, singularCohomologyB.map_id, LinearMap.id_apply]
  · rintro rfl
    have h := map_projection_map_zeroSectionMap F E ℤ n
      (map ℤ ℤ n (ContinuousMap.id _) (mapsTo_empty _ _) u)
    rw [map_map ℤ ℤ n _ (zeroSectionMap F E) _ _ u (mapsTo_empty _ _)] at h
    exact ((forget_map ℤ ℤ n (Bundle.projection F E) (mapsTo_empty _ ∅) _).symm.trans
      (congrArg (forget ℤ _ ℤ ∅ n) h)).trans (forget_map_id ℤ ℤ n _ u)

/-- Let a section of a real vector bundle map the subset `T` of the base to `S`.  The pull-back of a
class `u` relative to `S` along the zero section takes on a cycle, which is homologous relative to
`T` to a chain `c`, the value on `c` of the pull-back of `u` along the section. -/
theorem linearCombination_eq_evalChain_section {B : Type} [TopologicalSpace B] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} {S : Set (TotalSpace F E)}
    (u : relativeCohomology ℤ (TotalSpace F E) ℤ S n) (σ : C(B, TotalSpace F E))
    (hσ : ∀ b, (σ b).proj = b) {T : Set B} (hT : MapsTo σ T S) {ψ : singularCocyclesB ℤ B ℤ n}
    (hψ : Submodule.Quotient.mk ψ =
      forget ℤ B ℤ ∅ n (map ℤ ℤ n (zeroSectionMap F E) (mapsTo_empty _ _) u))
    {c z : singularChain B n} (hc : singularChainBoundary B n c ∈ singularChainsIn B T (n - 1))
    (hz : singularChainBoundary B n z = 0) (h : HomologousRel T c z) :
    Finsupp.linearCombination ℤ ψ.1 z = evalChain ℤ ℤ c hc (map ℤ ℤ n σ hT u) := by
  have hz' : singularChainBoundary B n z ∈ singularChainsIn B (∅ : Set B) (n - 1) := by
    rw [hz]
    exact Submodule.zero_mem _
  have e1 := map_map ℤ ℤ n (ContinuousMap.id (TotalSpace F E)) (zeroSectionMap F E)
    (mapsTo_empty _ S) (mapsTo_empty _ ∅) u (mapsTo_empty _ _)
  rw [map_zeroSectionMap_eq_map_section F E ℤ n σ hσ] at e1
  have e2 : map ℤ ℤ n (zeroSectionMap F E) (mapsTo_empty _ S) u =
      map ℤ ℤ n (ContinuousMap.id B) (mapsTo_empty _ T) (map ℤ ℤ n σ hT u) := by
    refine e1.symm.trans ?_
    rw [map_map ℤ ℤ n _ σ _ _ u (mapsTo_empty _ S), map_map ℤ ℤ n σ _ hT _ u (mapsTo_empty _ S)]
    rfl
  rw [← evalChain_map_id_of_homologousRel hc hz' h, ← e2]
  have e3 : (Submodule.Quotient.mk ⟨ψ.1, mem_relativeCochains_iff_forall.2 fun s hs =>
      absurd (hs (stdSimplex.vertex 0)) (notMem_empty _), ψ.2⟩ : relativeCohomology ℤ B ℤ ∅ n) =
      map ℤ ℤ n (zeroSectionMap F E) (mapsTo_empty _ S) u :=
    (forget_empty_bijective ℤ ℤ rfl n).1 hψ
  rw [← e3, evalChain_mk]

/-- **The Euler class of the tautological line bundle.**  Let `k` be an integer.  Exactly one class
`u` of the total space relative to the nonzero vectors restricts, along every linear identification
of `ℂ^1` with a fibre, to `k` times the class of the complex orientation, and the projection pulls
exactly one class `e` of the sphere back to the absolute class of `u`.  It has the value `-k` on the
cycles that cover `0` once counterclockwise. -/
theorem exists_sphereLine_euler (k : ℤ) :
    ∃ (u : relativeCohomology ℤ (TotalSpace ℂ sphereLine.Fiber) ℤ
        (nonzeroVectors ℂ sphereLine.Fiber) 2) (e : singularCohomologyB ℤ (OnePoint ℂ) ℤ 2),
      (∀ v, (∀ (b : OnePoint ℂ) (φ : (Fin 1 → ℂ) ≃L[ℂ] sphereLine.Fiber b),
        map ℤ ℤ 2 (linearFrame ℂ sphereLine.Fiber b φ)
          (mapsTo_linearFrame ℂ sphereLine.Fiber b φ) v = k • complexGenerator 1) ↔ v = u) ∧
      (∀ x, singularCohomologyB.map ℤ ℤ 2
          ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ sphereLine.Fiber⟩ x =
        forget ℤ (TotalSpace ℂ sphereLine.Fiber) ℤ (nonzeroVectors ℂ sphereLine.Fiber) 2 u ↔
          x = e) ∧
      ∀ (ψ : singularCocyclesB ℤ (OnePoint ℂ) ℤ 2) (z : singularChain (OnePoint ℂ) 2),
        Submodule.Quotient.mk ψ = e → singularChainBoundary (OnePoint ℂ) 2 z = 0 →
          HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z →
            Finsupp.linearCombination ℤ ψ.1 z = -k := by
  obtain ⟨u, hu, huniq, -⟩ := sphereLine_thomClass (k • complexClass ℤ)
  refine ⟨u, forget ℤ (OnePoint ℂ) ℤ ∅ 2 (map ℤ ℤ 2 (zeroSectionMap ℂ Bundle.sphereLine.Fiber)
    (mapsTo_empty _ _) u), fun v => ?_, fun x => ?_, fun ψ z hψ hz h => ?_⟩
  · rw [forall_congr' fun b => map_linearFrame_iff k v b (ContinuousLinearEquiv.refl ℂ ℂ)]
    refine ⟨fun hv => huniq v (hv ((0 : ℂ) : OnePoint ℂ)), ?_⟩
    rintro rfl b
    exact hu b
  · exact map_projection_eq_forget_iff ℂ Bundle.sphereLine.Fiber u x
  · rw [linearCombination_eq_evalChain_section ℂ Bundle.sphereLine.Fiber u sphereSection
      sphereSection_proj mapsTo_sphereSection hψ singularChainBoundary_sphereSquare_mem hz h]
    have hloc := map_sphereFinite_map_sphereSection u
    obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _
      (map ℤ ℤ 2 sphereSection mapsTo_sphereSection u)
    have h1 := congrArg (evalChain ℤ ℤ (squareChain planeToComplex)
      singularChainBoundary_squareChain_planeToComplex_mem) hloc
    rw [← hχ, map_mk, evalChain_mk] at h1
    rw [← hχ, evalChain_mk, sphereSquare, ← linearCombination_singularCochainMap_squareChain ℤ]
    refine h1.trans ?_
    have h2 : (map ℤ ℤ 2 (fiberInclusion ℂ Bundle.sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
      (mapsTo_fiberInclusion ℂ Bundle.sphereLine.Fiber _) u :
        relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) = k • complexClass ℤ := hu _
    refine (congrArg (fun c => evalChain ℤ ℤ _ _ (map ℤ ℤ 2 conjMap mapsTo_conjMap c)) h2).trans ?_
    rw [map_smul, map_conjMap_complexClass, map_smul, map_neg, evalChain_complexClass, smul_neg,
      smul_eq_mul, mul_one]

end ComparisonTheorems.FramingNumber
