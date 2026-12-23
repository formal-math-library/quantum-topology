import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.AlgebraicGeometry.DoubledLine
import Canon.Lemmas.AlgebraicGeometry.SingularHypersurface
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceSmooth
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tests for smooth separated schemes of finite type

The point, the affine line, their disjoint union, projective spaces and products of members qualify;
every member is of finite type.  A hypersurface qualifies exactly when its equation and the
derivatives of the equation generate the unit ideal, so crossing lines, the cuspidal cubic and
inseparable points do not.  An infinite disjoint union of points, the complement of the origin in
infinitely many variables, the line with a doubled origin and a closed point of the spectrum of the
integers do not qualify.
-/

namespace DerivedGeometry.SmoothVarietiesSanity

open AlgebraicGeometry CategoryTheory Limits

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- The base qualifies. -/
theorem base_mem (k : Type u) [CommRing k] :
    smoothSeparatedFiniteType k (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
  ⟨show Smooth (𝟙 (Spec (CommRingCat.of k))) from inferInstance,
    show IsSeparated (𝟙 (Spec (CommRingCat.of k))) from inferInstance,
    show QuasiCompact (𝟙 (Spec (CommRingCat.of k))) from inferInstance⟩

/-- The affine line qualifies. -/
theorem line_mem (k : Type u) [CommRing k] :
    smoothSeparatedFiniteType k
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))) := by
  refine ⟨?_, show IsSeparated (Spec.map _) from inferInstance,
    show QuasiCompact (Spec.map _) from inferInstance⟩
  change Smooth (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

/-- The disjoint union of the point and the affine line qualifies: the dimension may vary. -/
theorem point_coprod_line_mem (k : Type u) [CommRing k] :
    smoothSeparatedFiniteType k (Over.mk (coprod.desc (𝟙 (Spec (CommRingCat.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))))) := by
  let f := 𝟙 (Spec (CommRingCat.of k))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  have h₁ : Smooth (coprod.inl ≫ coprod.desc f g) :=
    (coprod.inl_desc f g).symm ▸ inferInstanceAs (Smooth f)
  have h₂ : Smooth (coprod.inr ≫ coprod.desc f g) := (coprod.inr_desc f g).symm ▸ (line_mem k).1
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
  refine ⟨(IsZariskiLocalAtSource.iff_of_openCover (coprodOpenCover.{u, u} _ _)).2 ?_,
    inferInstanceAs (IsSeparated (coprod.desc f g)),
    inferInstanceAs (QuasiCompact (coprod.desc f g))⟩
  rintro (_ | _)
  exacts [h₁, h₂]

/-- **Projective space qualifies**, over any ring and in any dimension. -/
theorem projectiveSpace_mem (k : Type u) [CommRing k] (n : ℕ) :
    smoothSeparatedFiniteType k
      (Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))))) :=
  ⟨smooth_projectiveSpaceToBase n k, (isProper_projectiveSpaceToBase n k).toIsSeparated,
    inferInstanceAs (QuasiCompact (projectiveSpaceToBase n k))⟩

/-- **The Jacobian criterion**: a hypersurface in affine space over a field qualifies exactly when
its equation and the partial derivatives of the equation generate the unit ideal. -/
theorem hypersurface_mem_iff {k : Type u} [Field k] {n : ℕ} {f : MvPolynomial (Fin n) k}
    (hf : f ≠ 0) :
    smoothSeparatedFiniteType k (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {f}))))) ↔
      Ideal.span (insert f (Set.range fun i => MvPolynomial.pderiv i f)) = ⊤ := by
  rw [← SingularHypersurface.formallySmooth_iff (mem_nonZeroDivisors_of_ne_zero hf)]
  constructor
  · intro h
    have hs : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {f})))) := h.1
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
    exact (RingHom.smooth_algebraMap.1 hs).formallySmooth
  · intro h
    refine ⟨?_, show IsSeparated (Spec.map _) from inferInstance,
      show QuasiCompact (Spec.map _) from inferInstance⟩
    change Smooth (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2
      ⟨h, Algebra.FinitePresentation.quotient ⟨{f}, by simp⟩⟩

open MvPolynomial in
/-- A hypersurface with a singular point, with coordinates in any extension of the field, does not
qualify. -/
theorem hypersurface_not_mem {k : Type u} [Field k] {n : ℕ} {f : MvPolynomial (Fin n) k}
    (hf : f ≠ 0) {K : Type u} [Field K] [Algebra k K] (x : Fin n → K) (h0 : aeval x f = 0)
    (h1 : ∀ i, aeval x (pderiv i f) = 0) :
    ¬ smoothSeparatedFiniteType k (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {f}))))) := by
  rw [hypersurface_mem_iff hf, ← SingularHypersurface.formallySmooth_iff
    (mem_nonZeroDivisors_of_ne_zero hf)]
  exact SingularHypersurface.not_formallySmooth (mem_nonZeroDivisors_of_ne_zero hf) x h0 h1

open MvPolynomial in
/-- Two crossing lines over a field are flat, separated and of finite presentation, and do not
qualify: their crossing is not a smooth point. -/
theorem node_not_mem {k : Type u} [Field k] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)})))
    Flat f ∧ LocallyOfFinitePresentation f ∧ IsSeparated f ∧ QuasiCompact f ∧
      ¬ smoothSeparatedFiniteType k (Over.mk f) := by
  refine ⟨?_, ?_, inferInstance, inferInstance, hypersurface_not_mem
    (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (0 : Fin 2 → k) (by simp) fun i => by
      simp [Derivation.leibniz]⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.quotient ⟨{X 0 * X 1}, by simp⟩)

open MvPolynomial in
/-- The cuspidal cubic `y² = x³` over a field does not qualify. -/
theorem cusp_not_mem {k : Type u} [Field k] :
    ¬ smoothSeparatedFiniteType k (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k)}))))) :=
  hypersurface_not_mem (fun h => by simpa using congrArg (aeval ![(0 : k), 1]) h)
    (0 : Fin 2 → k) (by simp) fun i => by simp [Derivation.leibniz_pow]

open MvPolynomial in
/-- The plane curve `xy = c` qualifies when `c` is not zero. -/
theorem hyperbola_mem {k : Type u} [Field k] {c : k} (hc : c ≠ 0) :
    smoothSeparatedFiniteType k (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 * X 1 - C c : MvPolynomial (Fin 2) k)}))))) := by
  have h0 : pderiv 0 (X 0 * X 1 - C c : MvPolynomial (Fin 2) k) = X 1 := by
    simp [Derivation.leibniz]
  have h1 : C c⁻¹ * C c = (1 : MvPolynomial (Fin 2) k) := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  rw [hypersurface_mem_iff fun h => by simpa using congrArg (aeval ![1, c + 1]) h,
    Ideal.eq_top_iff_one, show (1 : MvPolynomial (Fin 2) k) =
      C c⁻¹ * (X 0 * pderiv 0 (X 0 * X 1 - C c) - (X 0 * X 1 - C c)) by
        rw [h0]; linear_combination -h1]
  exact Ideal.mul_mem_left _ _ (sub_mem
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨0, rfl⟩))) (Ideal.subset_span (.inl rfl)))

open MvPolynomial in
/-- In characteristic `p` the point `x ^ p = a` is finite over the field, and is itself the spectrum
of a field when `a` has no `p`-th root.  It does not qualify: smooth says more than regular. -/
theorem inseparable_not_mem {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (a : k) :
    ¬ smoothSeparatedFiniteType k (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin 1) k ⧸
        Ideal.span {(X 0 ^ p - C a : MvPolynomial (Fin 1) k)}))))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) a) hp
  exact hypersurface_not_mem (fun h => Polynomial.X_pow_sub_C_ne_zero hp a (by
    simpa using congrArg (aeval fun _ => (Polynomial.X : Polynomial k)) h)) (fun _ => b)
    (by simp [hb]) fun i => by simp [Derivation.leibniz_pow]

/-- A member is of finite type over the base. -/
theorem finiteType_of_mem {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    (h : smoothSeparatedFiniteType k X) : LocallyOfFiniteType X.hom ∧ CompactSpace X.left := by
  obtain ⟨hs, -, hq⟩ := h
  exact ⟨inferInstance, QuasiCompact.compactSpace_of_compactSpace X.hom⟩

/-- The product of two members is a member. -/
theorem product_mem {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}
    (hX : smoothSeparatedFiniteType k X) (hY : smoothSeparatedFiniteType k Y) :
    smoothSeparatedFiniteType k (Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)) := by
  obtain ⟨_, _, _⟩ := hX
  obtain ⟨_, _, _⟩ := hY
  exact ⟨show Smooth (pullback.fst X.hom Y.hom ≫ X.hom) from inferInstance,
    show IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom) from inferInstance,
    show QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom) from inferInstance⟩

/-- The base change of a member is a member. -/
theorem baseChange_mem {k K : Type u} [CommRing k] [CommRing K] (φ : k →+* K)
    {X : Over (Spec (CommRingCat.of k))} (hX : smoothSeparatedFiniteType k X) :
    smoothSeparatedFiniteType K
      (Over.mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom φ)))) := by
  obtain ⟨_, _, _⟩ := hX
  exact ⟨show Smooth (pullback.snd _ _) from inferInstance,
    show IsSeparated (pullback.snd _ _) from inferInstance,
    show QuasiCompact (pullback.snd _ _) from inferInstance⟩

/-- Countably many copies of a point are not of finite type. -/
theorem infinite_points_not_mem (k : Type u) [Field k] :
    ¬ smoothSeparatedFiniteType k
      (Over.mk (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k)))) := by
  intro h
  have : CompactSpace (∐ fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k) : Scheme.{u}) :=
    (finiteType_of_mem h).2
  have := (sigmaMk (fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k))).symm.compactSpace
  let e : (Σ _ : ULift.{u} ℕ, Spec (CommRingCat.of k)) → ULift.{u} ℕ := Sigma.fst
  have he : Continuous e := continuous_sigma fun _ => continuous_const
  have hs : Function.Surjective e := fun i => ⟨⟨i, Classical.arbitrary _⟩, rfl⟩
  have : CompactSpace (ULift.{u} ℕ) := hs.compactSpace he
  have : Finite (ULift.{u} ℕ) := finite_of_compact_of_discrete
  exact not_finite (ULift.{u} ℕ)

/-- In infinitely many variables the complement of the origin is an open subscheme that is not
quasi-compact, so it does not qualify. -/
theorem punctured_space_not_mem :
    ¬ smoothSeparatedFiniteType (MvPolynomial ℕ ℚ)
      (Over.mk (Scheme.Opens.ι (X := Spec (CommRingCat.of (MvPolynomial ℕ ℚ)))
        (⨆ i : ℕ, PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial ℕ ℚ)))) := by
  intro h
  set U : TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial ℕ ℚ)) :=
    ⨆ i : ℕ, PrimeSpectrum.basicOpen (MvPolynomial.X i) with hU
  have hc : CompactSpace U := (finiteType_of_mem h).2
  obtain ⟨S, hS⟩ := (isCompact_iff_compactSpace.mpr hc : IsCompact (U : Set _)).elim_finite_subcover
    (fun i : ℕ => (PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial ℕ ℚ) :
      Set (PrimeSpectrum (MvPolynomial ℕ ℚ)))) (fun i => (PrimeSpectrum.basicOpen _).2)
    (by rw [hU, TopologicalSpace.Opens.coe_iSup])
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset S
  let φ : MvPolynomial ℕ ℚ →+* ℚ := MvPolynomial.eval fun i => if i ∈ S then 0 else 1
  let q : PrimeSpectrum (MvPolynomial ℕ ℚ) := ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  have hq : q ∈ U := TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by
    show MvPolynomial.X j ∉ RingHom.ker φ
    simp [φ, RingHom.mem_ker, hj]⟩
  obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.mp (hS hq)
  exact hqi (by simp [q, φ, RingHom.mem_ker, hi])

open DoubledLine in
/-- The line with a doubled origin is smooth and quasi-compact.  It is not separated, so it does not
qualify. -/
theorem doubledLine_not_mem (k : Type u) [Field k] :
    Smooth (toSpec k) ∧ QuasiCompact (toSpec k) ∧
      ¬ smoothSeparatedFiniteType k (Over.mk (toSpec k)) := by
  refine ⟨(@IsZariskiLocalAtSource.iff_of_openCover @Smooth.{u}
    HasRingHomProperty.instIsZariskiLocalAtSource _ _ _ (glueData k).openCover).mpr fun i => ?_,
    (quasiCompact_iff_compactSpace _).mpr (compactSpace_doubledLine k),
    fun h => not_isSeparated_toSpec k h.2.1⟩
  rw [openCover_f_toSpec]
  exact (line_mem k).1

/-- The closed point of residue field `ZMod 2` is not smooth over the integers. -/
theorem closedPoint_not_mem :
    ¬ smoothSeparatedFiniteType ℤ
      (Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))) := by
  intro h
  have hs : Smooth (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) := h.1
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  have hf : Module.Flat ℤ (ZMod 2) := by
    have := hs.flat
    exact RingHom.flat_algebraMap_iff.mp this
  have h2 : Function.Injective fun x : ZMod 2 => (2 : ℤ) • x :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  exact absurd (@h2 1 0 (by decide)) (by decide)

end DerivedGeometry.SmoothVarietiesSanity
