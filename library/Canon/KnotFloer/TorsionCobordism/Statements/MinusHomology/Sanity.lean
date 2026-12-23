/-
Tests for minus knot Floer homology.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.KnotFloer.TorsionCobordism.Statements.MinusHomology
import Canon.KnotFloer.TorsionCobordism.Statements.MinusHomology.Witnesses.Torsion
import Canon.KnotFloer.TorsionOrder.Sanity
import Canon.Lemmas.FurtherTheory.KnotFloerTau.Isotopy
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.KnotFloer.CliffordTriple
import Canon.Lemmas.MixedLemmas.KnotFloer.Bigon
import Canon.Lemmas.MixedLemmas.KnotFloer.OneArrow
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex
import Canon.Models.FurtherTheory.TrefoilDiagram.Tau

/-!
# Tests for minus knot Floer homology

* The differential: on a diagram of a knot its coefficients are the counts of disks of the source,
  `n_w(φ) = 0` and the power `v^{n_z(φ)}`, and some power of `v` kills the torsion of the homology.
* The bigon in the first symmetric product of the plane: with `z` in it the homology is `F₂[v] / v`,
  with `w` in it free of rank two, and with both basepoints off it zero.
* Every knot: the module is finitely generated, and it is the same for isotopic knots and for
  isomorphic modules.
* The unknot: every diagram of genus one with one crossing gives `F₂[v]`, and no other module; so
  does the grid diagram of grid number two.
* The right-handed trefoil: for every marked set, open set and metric a generic path on the diagram
  of genus one has the module `F₂[v] ⊕ F₂[v] / v`, and no other.  Its torsion order is `1`, and so
  is its distance from the module of the unknot.
-/

namespace MixedLemmas.KnotFloer

open HeegaardFloer

open scoped Manifold ContDiff

/-! ### The differential -/

section Formula

/-- Setting `U = 0` and `V = v` in a polynomial keeps the coefficients of the powers of `V`. -/
theorem coeff_aeval (p : MvPolynomial (Fin 2) (ZMod 2)) (k : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff k (MvPolynomial.aeval
      ![0, (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))] p) =
      MvPolynomial.coeff (Finsupp.single 1 (k 0)) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_two, MvPolynomial.coeff_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul]
    by_cases h0 : m 0 = 0
    · have hk : m = Finsupp.single 1 (k 0) ↔ Finsupp.single 0 (m 1) = k := by
        constructor
        · intro h
          ext
          simp [h]
        · rintro rfl
          ext i
          fin_cases i <;> simp [h0]
      simp [h0, MvPolynomial.coeff_X_pow, hk]
    · have hk : m ≠ Finsupp.single 1 (k 0) := fun h => h0 (by simp [h])
      simp [h0, hk]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The differential on a generator: that of the full complex with `U = 0` and `V = v`. -/
theorem IsMinusHomology.differential_single (a b : Fin d → Set S) (w z : S)
    (x : ↥(torus a ∩ torus b)) :
    IsMinusHomology.differential a b w z J (Finsupp.single x 1) =
      (minusDifferential a b ![w, z] J (Finsupp.single x 1)).mapRange
        (MvPolynomial.aeval ![0, MvPolynomial.X 0]) (map_zero _) := by
  rw [differential, Finsupp.linearCombination_single, one_smul]

/-- A diagram of a knot has finitely many generators. -/
theorem finite_generators_of_isDiagramOf (h : IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    Finite ↥(torus a ∩ torus b) := by
  obtain ⟨H₁, H₂, α, β, ι, -, hc, ha, hb⟩ := h
  have hα : ∀ k u, ∃ p, ι p = α k u := fun k u => by
    rw [← Set.mem_range, hc.complexStructure.range_eq]
    exact hc.isPointed.lower_subset k ⟨u, rfl⟩
  have hβ : ∀ k u, ∃ p, ι p = β k u := fun k u => by
    rw [← Set.mem_range, hc.complexStructure.range_eq]
    exact hc.isPointed.upper_subset k ⟨u, rfl⟩
  choose α₀ hα₀ using hα
  choose β₀ hβ₀ using hβ
  obtain ⟨h₁, h₂, h₁₂⟩ := DiagramClasses.isCurveFamily_and_crosses (a := α₀) (b := β₀) hc
    fun k u => ⟨hα₀ k u, hβ₀ k u⟩
  obtain rfl : a = fun k => Set.range (α₀ k) := funext fun k => by
    rw [ha k, show α k = ι ∘ α₀ k from funext fun u => (hα₀ k u).symm, Set.range_comp,
      Set.preimage_image_eq _ hc.complexStructure.isEmbedding.injective]
  obtain rfl : b = fun k => Set.range (β₀ k) := funext fun k => by
    rw [hb k, show β k = ι ∘ β₀ k from funext fun u => (hβ₀ k u).symm, Set.range_comp,
      Set.preimage_image_eq _ hc.complexStructure.isEmbedding.injective]
  exact (FloerAnalysis.finite_generators h₁ h₂ h₁₂).to_subtype

/-- **The formula of the source.**  On a diagram of a knot with relative gradings, the coefficient
of `v^k · y` in the differential of `x` is the number modulo two of the holomorphic disks `φ` from
`x` to `y` of Maslov index one with `n_w(φ) = 0` and `n_z(φ) = k`. -/
theorem IsMinusHomology.coeff_differential (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {M A : ↥(torus a ∩ torus b) → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A)
    (x y : ↥(torus a ∩ torus b)) (k : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 k)
        (IsMinusHomology.differential a b w z J (Finsupp.single x 1) y) =
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ k := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := finite_generators_of_isDiagramOf h
  rw [differential_single, Finsupp.mapRange_apply, coeff_aeval, Finsupp.single_eq_same]
  refine (LinkComplexSanity.coeff_minusDifferential_single SymmetricProductSpace.mk a b ![w, z] J
    (fun x y => Set.Subsingleton.finite fun m hm m' hm' => ?_) x y _).trans
    (LinkComplexSanity.diskCount_congr _ a b J fun φ hφ => ?_)
  · obtain ⟨φ, hφ, -, h1⟩ := LinkComplexSanity.exists_class_of_diskCount_ne_zero _ a b J hm
    obtain ⟨φ', hφ', -, h1'⟩ := LinkComplexSanity.exists_class_of_diskCount_ne_zero _ a b J hm'
    have hw := (h1 0 _).2 rfl
    have hz := (h1 1 _).2 rfl
    have hw' := (h1' 0 _).2 rfl
    have hz' := (h1' 1 _).2 rfl
    have e1 := hMA.1 x y φ 1 _ hφ hw
    have e2 := hMA.1 x y φ' 1 _ hφ' hw'
    have e3 := hMA.2 x y φ _ _ hw hz
    have e4 := hMA.2 x y φ' _ _ hw' hz'
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · show m 0 = m' 0
      omega
    · show m 1 = m' 1
      omega
  · obtain ⟨μ, hμ, hμ'⟩ := KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMaslovIndex h φ
    obtain ⟨hw, hz⟩ := KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMultiplicity h φ
    constructor
    · rintro ⟨-, h1⟩
      exact ⟨(h1 0 0).2 (by simp), (h1 1 k).2 (by simp)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun μ' h' => (hμ' μ' h').trans (hμ' 1 hφ).symm, fun i n => ?_⟩
      fin_cases i
      · exact ⟨fun hn => by simpa using hw.unique hn h0, fun hn => by simp_all⟩
      · exact ⟨fun hn => by simpa using hz.unique hn h1, fun hn => by simp_all⟩

/-- **Torsion.**  On a diagram of a knot with relative gradings some power of `v` kills the torsion of
the homology. -/
theorem IsMinusHomology.exists_pow_smul_eq_zero (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {M A : ↥(torus a ∩ torus b) → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A) :
    ∃ l : ℕ, ∀ (p : MvPolynomial (Fin 1) (ZMod 2))
      (c : Grid.endHomology (IsMinusHomology.differential a b w z J)), p ≠ 0 → p • c = 0 →
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ l • c = 0 := by
  have : Finite ↥(torus a ∩ torus b) := finite_generators_of_isDiagramOf h
  obtain ⟨l, hl⟩ := exists_pow_smul_mem_range A (IsMinusHomology.differential a b w z J)
    fun x y k hk => by
      rw [coeff_differential J h hMA] at hk
      obtain ⟨φ, -, hw, hz⟩ := LinkComplexSanity.exists_class_of_diskCount_ne_zero _ a b J hk
      simpa using hMA.2 x y φ _ _ hw hz
  refine ⟨l, fun p c hp hc => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc ⊢
  exact hl p c.1 hp hc

end Formula

/-! ### The bigon -/

section Bigon

variable {w z : ℂ} {i j : ℕ}

/-- The complex of the bigon: for basepoints `w`, `z` that the bigon covers `i` and `j` times, the
one generator goes to `0 ^ i * v ^ j` times the other. -/
theorem IsMinusHomology.differential_bigon (hw : BigonCovers w i) (hz : BigonCovers z j) :
    ∃ x y : ↥(torus bigonLine ∩ torus bigonArc), x ≠ y ∧ (∀ t, t = x ∨ t = y) ∧
      IsMinusHomology.differential bigonLine bigonArc w z bigonPath (Finsupp.single x 1) =
          Finsupp.single y (0 ^ i * MvPolynomial.X 0 ^ j) ∧
        IsMinusHomology.differential bigonLine bigonArc w z bigonPath (Finsupp.single y 1) = 0 := by
  obtain ⟨x, y, hxy, hall, h⟩ := exists_bigon_generators
  obtain ⟨hx, hy⟩ := h ![w, z] (Finsupp.equivFunOnFinite.symm ![i, j]) fun t => by
    fin_cases t
    · exact hw
    · exact hz
  refine ⟨x, y, hxy, hall, ?_, ?_⟩
  · rw [differential_single, hx, Finsupp.mapRange_single, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
    simp
  · rw [differential_single, hy, Finsupp.mapRange_zero]

/-- **The basepoint `z` is counted by `v`.**  With `z` in the bigon and `w` off it, the homology is
`F₂[v]` modulo `v`. -/
theorem IsMinusHomology.ofPath_bigon_iff_of_second (hw : BigonCovers w 0) (hz : BigonCovers z 1)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    IsMinusHomology.OfPath bigonLine bigonArc w z bigonPath H ↔
      Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] MvPolynomial (Fin 1) (ZMod 2) ⧸
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))}) := by
  obtain ⟨x, y, hxy, hall, hx, hy⟩ := differential_bigon hw hz
  rw [pow_zero, one_mul, pow_one] at hx
  obtain ⟨e⟩ := nonempty_endHomology_equiv_of_single hxy (MvPolynomial.X_ne_zero 0) hx
    fun t ht => by rw [(hall t).resolve_left ht, hy]
  have : IsEmpty {t // t ≠ x ∧ t ≠ y} := ⟨fun t => (hall t.1).elim t.2.1 t.2.2⟩
  have e' := e.trans LinearEquiv.uniqueProd
  exact ⟨fun ⟨f⟩ => ⟨f.trans e'⟩, fun ⟨f⟩ => ⟨f.trans e'.symm⟩⟩

/-- **Disks through `w` are not counted.**  With `w` in the bigon the differential vanishes,
wherever `z` lies off the curves, and the homology is free of rank two. -/
theorem IsMinusHomology.ofPath_bigon_iff_of_first (hw : BigonCovers w 1) (hz : BigonCovers z j)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    IsMinusHomology.OfPath bigonLine bigonArc w z bigonPath H ↔
      Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        MvPolynomial (Fin 1) (ZMod 2) × MvPolynomial (Fin 1) (ZMod 2)) := by
  obtain ⟨x, y, hxy, hall, hx, hy⟩ := differential_bigon hw hz
  have h0 : differential bigonLine bigonArc w z bigonPath = 0 := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    rcases hall t with rfl | rfl
    · simpa using hx
    · simpa using hy
  have hbij : Function.Bijective ((Finsupp.lapply x).prod (Finsupp.lapply y) :
      (↥(torus bigonLine ∩ torus bigonArc) →₀ MvPolynomial (Fin 1) (ZMod 2))
        →ₗ[MvPolynomial (Fin 1) (ZMod 2)] _) := by
    refine ⟨fun c c' h => Finsupp.ext fun t => ?_, fun r =>
      ⟨Finsupp.single x r.1 + Finsupp.single y r.2, by simp [hxy, hxy.symm]⟩⟩
    rcases hall t with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  obtain ⟨e⟩ := nonempty_endHomology_zero_equiv (R := MvPolynomial (Fin 1) (ZMod 2))
    (V := ↥(torus bigonLine ∩ torus bigonArc) →₀ MvPolynomial (Fin 1) (ZMod 2))
  rw [OfPath, h0]
  have e' := e.trans (LinearEquiv.ofBijective _ hbij)
  exact ⟨fun ⟨f⟩ => ⟨f.trans e'⟩, fun ⟨f⟩ => ⟨f.trans e'.symm⟩⟩

/-- With both basepoints off the bigon it is counted without the variable, and the homology is
zero. -/
theorem IsMinusHomology.ofPath_bigon_iff_of_off (hw : BigonCovers w 0) (hz : BigonCovers z 0)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    IsMinusHomology.OfPath bigonLine bigonArc w z bigonPath H ↔ Subsingleton H := by
  obtain ⟨x, y, hxy, hall, hx, hy⟩ := differential_bigon hw hz
  rw [pow_zero, one_mul, pow_zero] at hx
  obtain ⟨e⟩ := nonempty_endHomology_equiv_of_single hxy one_ne_zero hx
    fun t ht => by rw [(hall t).resolve_left ht, hy]
  have : IsEmpty {t // t ≠ x ∧ t ≠ y} := ⟨fun t => (hall t.1).elim t.2.1 t.2.2⟩
  have : Subsingleton (MvPolynomial (Fin 1) (ZMod 2) ⧸
      Ideal.span {(1 : MvPolynomial (Fin 1) (ZMod 2))}) :=
    Ideal.Quotient.subsingleton_iff.2 Ideal.span_singleton_one
  exact ⟨fun ⟨f⟩ => (f.trans e).toEquiv.subsingleton, fun _ =>
    ⟨LinearEquiv.ofSubsingleton _ _ |>.trans e.symm⟩⟩

end Bigon

/-! ### Every knot -/

section Knots

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {H H' : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))}

/-- Property.  Minus knot Floer homology is a finitely generated module over `F₂[v]`. -/
theorem IsMinusHomology.finite (h : IsMinusHomology K H) :
    Module.Finite (MvPolynomial (Fin 1) (ZMod 2)) H := by
  obtain ⟨S, _, _, _, _, d, a, b, w, z, B, V, η, hD, -, -, hT, hP⟩ := h
  obtain ⟨J, -, -, ⟨e⟩⟩ := GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) hP
  have := finite_generators_of_isDiagramOf hD
  exact Module.Finite.equiv e.symm

/-- Non-example.  A free module of infinite rank is the minus knot Floer homology of no knot. -/
theorem not_isMinusHomology_of_infinite_rank :
    ¬ IsMinusHomology K (ModuleCat.of _ (ℕ →₀ MvPolynomial (Fin 1) (ZMod 2))) := fun h => by
  have : Module.Finite (MvPolynomial (Fin 1) (ZMod 2))
      (ℕ →₀ MvPolynomial (Fin 1) (ZMod 2)) := h.finite
  rcases Module.finite_finsupp_iff.1 this with h | h | ⟨-, h⟩
  · exact h.false 0
  · exact not_subsingleton _ h
  · exact not_finite ℕ

/-- Property.  A module isomorphic to the minus knot Floer homology of a knot is one. -/
theorem IsMinusHomology.congr (h : IsMinusHomology K H)
    (e : H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] H') : IsMinusHomology K H' := by
  obtain ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hD, hB, hV, hT, G, hG, hd, hP⟩ := h
  exact ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hD, hB, hV, hT, G, hG, hd, fun J hJ =>
    (hP J hJ).map e.symm.trans⟩

/-- Property.  Isotopic knots have the same minus knot Floer homology. -/
theorem IsMinusHomology.of_isotopicB (hK : K.IsotopicB K') (h : IsMinusHomology K H) :
    IsMinusHomology K' H := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hD, hrest⟩ := h
  exact ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η,
    FurtherTheory.isDiagramOf_map_diffeomorph hD (ψ 1)
      (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1) (hψ1 0), hrest⟩

end Knots

/-! ### The unknot -/

section Unknot

open HeegaardFloer.TorusModel Real

/-- On a diagram of genus one with one crossing there is no disk to count: for every path and all
basepoints the homology is free of rank one. -/
theorem IsMinusHomology.ofPath_angleTorus_iff (x₀ y₀ : ℝ) (w z : AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    IsMinusHomology.OfPath (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J H ↔
      Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] MvPolynomial (Fin 1) (ZMod 2)) := by
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := x₀) (y₀ := y₀)
  have : Subsingleton ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) :=
    hU.instSubsingleton
  have h0 : differential (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J = 0 := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    refine (differential_single J _ _ w z t).trans ?_
    have hd : minusDifferential (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) ![w, z] J =
        0 := VanishingDifferential.minusDifferential_eq_zero J
      (fun x y φ hφ => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 hφ)) _
    rw [hd]
    exact Finsupp.mapRange_zero
  obtain ⟨e⟩ := nonempty_endHomology_zero_equiv (R := MvPolynomial (Fin 1) (ZMod 2))
    (V := ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) →₀
      MvPolynomial (Fin 1) (ZMod 2))
  rw [OfPath, h0]
  have e' := e.trans (Finsupp.uniqueLinearEquiv _ _ hU.default)
  exact ⟨fun ⟨f⟩ => ⟨f.trans e'⟩, fun ⟨f⟩ => ⟨f.trans e'.symm⟩⟩

/-- **Value: the unknot has `HFK⁻ = F₂[v]`.** -/
theorem isMinusHomology_unknot : IsMinusHomology Knot.unknot.toSphere
    (ModuleCat.of _ (MvPolynomial (Fin 1) (ZMod 2))) := by
  refine IsMinusHomology.of_isotopicB Knot.isotopic_unknot_toSphere_cliffordUnknot.symm
    ⟨AngleTorus, inferInstance, inferInstance, inferInstance, inferInstance, 1,
      meridian (Circle.exp π), longitude (Circle.exp π), _, _, CliffordTriple.markedPoint,
      CliffordTriple.nearSet, AngleTorus.flatMetric, KnotFilteredSanity.isDiagramOf_clifford,
      CliffordTriple.meetsEveryRegion, CliffordTriple.disjoint_closure,
      ⟨_, CliffordTriple.isNearlySymmetric⟩, ?_⟩
  exact GenericPathSanity.holdsForGenericPath_of_forall fun J _ =>
    (IsMinusHomology.ofPath_angleTorus_iff π π _ _ J _).2 ⟨LinearEquiv.refl _ _⟩

/-- **The unknot, on both sides of the comparison.**  The minus grid homology of the grid diagram of
grid number two is the minus knot Floer homology of the unknot. -/
theorem isMinusHomology_unknotTwo : IsMinusHomology Knot.unknot.toSphere
    (ModuleCat.of _ (Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0])) := by
  obtain ⟨e⟩ := KnotFloer.TorsionOrderSanity.nonempty_unknot_linearEquiv
  exact isMinusHomology_unknot.congr e.symm

end Unknot

/-! ### The trefoil -/

section Trefoil

open FurtherTheory.TrefoilDiagram Set

variable {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
  TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

/-- The complex of the right-handed trefoil on its diagram of genus one: of the two disks of index
one from the middle crossing one covers `w` and is dropped, and the other covers `z` once. -/
theorem IsMinusHomology.differential_trefoil (hJ : IsOddPath J) (i : Fin 3) :
    IsMinusHomology.differential (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J
      (Finsupp.single (gen i) 1) =
        if i = 1 then Finsupp.single (gen 2) (MvPolynomial.X 0) else 0 := by
  classical
  refine Finsupp.ext fun y => MvPolynomial.ext _ _ fun m => ?_
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  have hm : m = Finsupp.single 0 (m 0) := by ext; simp
  have hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) wPoint zPoint maslovGrading alexanderGrading :=
    isRelativeGrading_iff.2 (by simp [maslovGrading, alexanderGrading])
  rw [hm, coeff_differential J isDiagramOf hMA]
  by_cases h : (i = 1 ∧ j = 2) ∧ m 0 = 1
  · obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
    refine (diskCount_eq_one hJ (by simp [height]) ⟨(multiplicity_wPoint_iff _ _).2 (by simp),
      (multiplicity_zPoint_iff _ _).2 (by simp [h1])⟩).trans ?_
    simp [h1, MvPolynomial.coeff_X]
  · trans 0
    · by_contra h0
      obtain ⟨φ, hφ, hw, hz⟩ := LinkComplexSanity.exists_class_of_diskCount_ne_zero _ _ _ J h0
      have e1 := (isMaslovIndex_iff φ 1).1 hφ
      have e2 := (multiplicity_wPoint_iff φ _).1 hw
      have e3 := (multiplicity_zPoint_iff φ _).1 hz
      revert h e1 e2 e3
      fin_cases i <;> fin_cases j <;> simp [height]
    · by_cases hi : i = 1
      · by_cases hj : j = 2
        · have h1 : m 0 ≠ 1 := fun h1 => h ⟨⟨hi, hj⟩, h1⟩
          rw [if_pos hi, hj, Finsupp.single_eq_same, MvPolynomial.coeff_X, if_neg]
          exact fun h2 => h1 (by simpa using (DFunLike.congr_fun h2 0).symm)
        · rw [if_pos hi, Finsupp.single_eq_of_ne fun h2 => hj (gen_bijective.1 h2),
            MvPolynomial.coeff_zero]
      · rw [if_neg hi, Finsupp.zero_apply, MvPolynomial.coeff_zero]

/-- For a path that counts the disk off `w` oddly, the homology of the right-handed trefoil on its
diagram of genus one is `F₂[v] ⊕ F₂[v] / v`. -/
theorem IsMinusHomology.ofPath_trefoil_iff (hJ : IsOddPath J)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    IsMinusHomology.OfPath (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J H ↔
      Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] MvPolynomial (Fin 1) (ZMod 2) ×
        (MvPolynomial (Fin 1) (ZMod 2) ⧸
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))})) := by
  have hx := differential_trefoil hJ 1
  rw [if_pos rfl] at hx
  obtain ⟨e⟩ := nonempty_endHomology_equiv_of_single
    (fun h => absurd (gen_bijective.1 h) (by decide)) (MvPolynomial.X_ne_zero 0) hx fun t ht => by
      obtain ⟨i, rfl⟩ := gen_bijective.2 t
      rw [differential_trefoil hJ, if_neg fun h => ht (congrArg gen h)]
  have h0 : ∀ t : {t // t ≠ gen 1 ∧ t ≠ gen 2}, t.1 = gen 0 := fun t => by
    obtain ⟨i, hi⟩ := gen_bijective.2 t.1
    have h1 := t.2
    rw [← hi] at h1 ⊢
    fin_cases i
    · rfl
    · exact absurd rfl h1.1
    · exact absurd rfl h1.2
  have : Subsingleton {t // t ≠ gen 1 ∧ t ≠ gen 2} :=
    ⟨fun s t => Subtype.ext ((h0 s).trans (h0 t).symm)⟩
  have e' := e.trans ((Finsupp.uniqueLinearEquiv _ _ ⟨gen 0,
    fun h => absurd (gen_bijective.1 h) (by decide),
    fun h => absurd (gen_bijective.1 h) (by decide)⟩).prodCongr (LinearEquiv.refl _ _))
  exact ⟨fun ⟨f⟩ => ⟨f.trans e'⟩, fun ⟨f⟩ => ⟨f.trans e'.symm⟩⟩

/-- **The trefoil.**  For every marked set in the regions, every open set off the two tori and every
metric, a generic path on the diagram of the right-handed trefoil has the homology
`F₂[v] ⊕ F₂[v] / v` and, up to isomorphism, no other. -/
theorem IsMinusHomology.holdsForGenericPath_trefoil_iff {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (hB : MeetsEveryRegion (range ∘ lowerCurve) (range ∘ upperCurve) B)
    (hV : Disjoint (closure V) (torus (range ∘ lowerCurve) ∪ torus (range ∘ upperCurve)))
    (hT : ∃ J, IsNearlySymmetric (range ∘ lowerCurve) (range ∘ upperCurve) B V η J)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    HoldsForGenericPath hT (fun J => IsMinusHomology.OfPath (range ∘ lowerCurve)
      (range ∘ upperCurve) wPoint zPoint J H) ↔
      Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] MvPolynomial (Fin 1) (ZMod 2) ×
        (MvPolynomial (Fin 1) (ZMod 2) ⧸
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))})) := by
  obtain ⟨b, hb, A, rfl, rfl, rfl⟩ := exists_analyticData_of_triple hB hV hT
  have hodd := holdsForGenericPath_odd_lensClass hb A
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨J, hJ, hn⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hodd h
    exact (ofPath_trefoil_iff hJ.2 H).1 hn
  · obtain ⟨G, hG, hd, hP⟩ := hodd
    exact ⟨G, hG, hd, fun J hJ => (ofPath_trefoil_iff (hP J hJ).2 H).2 h⟩

/-- **Value: the right-handed trefoil has `HFK⁻ = F₂[v] ⊕ F₂[v] / v`.** -/
theorem isMinusHomology_rightTrefoil : IsMinusHomology (Knot.torusKnot 3 2 (by decide))
    (ModuleCat.of _ (MvPolynomial (Fin 1) (ZMod 2) × (MvPolynomial (Fin 1) (ZMod 2) ⧸
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))}))) := by
  obtain ⟨A, -⟩ := exists_analyticData
  refine IsMinusHomology.of_isotopicB Manifold3.TrefoilDiagram.isotopic_torusKnot_knot.symm
    ⟨AngleTorus, inferInstance, inferInstance, inferInstance, diagram.nonemptySurface, 1,
      range ∘ lowerCurve, range ∘ upperCurve, wPoint, zPoint, A.marked, A.nearDiagonal, A.metric,
      isDiagramOf, A.meetsEveryRegion, A.disjoint_closure, A.exists_isNearlySymmetric, ?_⟩
  exact (IsMinusHomology.holdsForGenericPath_trefoil_iff A.meetsEveryRegion A.disjoint_closure
    A.exists_isNearlySymmetric _).2 ⟨LinearEquiv.refl _ _⟩

/-- Value.  The module of the right-handed trefoil has torsion order `1`, as the torus knot of type
`(3, 2)` must, and its distance from the module of the unknot is `1` as well. -/
theorem powTorsionOrder_and_powRangeDistance_rightTrefoil :
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (MvPolynomial (Fin 1) (ZMod 2) × (MvPolynomial (Fin 1) (ZMod 2) ⧸
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))})) = 1 ∧
      Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (MvPolynomial (Fin 1) (ZMod 2) × (MvPolynomial (Fin 1) (ZMod 2) ⧸
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))}))
        (MvPolynomial (Fin 1) (ZMod 2)) = 1 := by
  have h := KnotFloer.TorsionOrderSanity.powRangeDistance_prod_free 1
  have h1 := KnotFloer.TorsionOrderSanity.powTorsionOrder_quotient 1
  rw [pow_one, Nat.cast_one] at h h1
  have hle := h1.symm.le.trans (Module.powTorsionOrder_le_of_injective
    (LinearMap.inr (MvPolynomial (Fin 1) (ZMod 2)) (MvPolynomial (Fin 1) (ZMod 2)) _)
      LinearMap.inr_injective)
  refine ⟨le_antisymm ((le_max_left _ _).trans (((Module.max_powTorsionOrder_le_powRangeDistance
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)) fun h0 => ?_)).trans h.le)) hle, h⟩
  rw [h0, KnotFloer.TorsionOrderSanity.powTorsionOrder_free] at hle
  exact absurd hle (by decide)

end Trefoil

end MixedLemmas.KnotFloer
