import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AnyField
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve

/-!
# Two charts of a smooth projective curve

A smooth projective connected curve over an algebraically closed field is covered by the regular
loci of a non-constant rational function `t` and of its inverse. Both are affine, meet in the
open subset where `t` is invertible, and their functions are Dedekind domains finite over the
polynomials in the coordinate, so they form a two-chart curve.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover`: two such affine charts on the scheme.
* `ClassicalLanglands.Picard.TwoChartCover.toTwoChartCurve`: their rings.
* `ClassicalLanglands.Picard.exists_twoChartCover`: every non-constant rational function gives
  one; `ClassicalLanglands.Picard.exists_twoChartCover_regular_iff` describes both its charts.
* `ClassicalLanglands.Picard.exists_twoChartCover_notMem`: one has a given point outside the first
  chart.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Polynomial AlgebraicSet
open ClassicalLanglands.CurveBridge CurveField

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Two affine opens covering a curve over `k` with coordinates that are inverse to each other on
their intersection, invertible exactly there, and over whose polynomials the functions on the
two opens are finite. -/
structure TwoChartCover where
  /-- The first chart. -/
  U₀ : X.Opens
  /-- The second chart. -/
  U₁ : X.Opens
  isAffineOpen₀ : IsAffineOpen U₀
  isAffineOpen₁ : IsAffineOpen U₁
  sup_eq_top : U₀ ⊔ U₁ = ⊤
  nonempty_inf : Nonempty ↑(U₀ ⊓ U₁)
  /-- The coordinate on the first chart. -/
  t : Γ(X, U₀)
  /-- The coordinate on the second chart. -/
  s : Γ(X, U₁)
  basicOpen_t : X.basicOpen t = U₀ ⊓ U₁
  basicOpen_s : X.basicOpen s = U₀ ⊓ U₁
  mul_eq_one : X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op t *
    X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op s = 1
  finite₀ : letI := (constants f U₀).toAlgebra
    (aeval t : k[X] →ₐ[k] Γ(X, U₀)).toRingHom.Finite
  finite₁ : letI := (constants f U₁).toAlgebra
    (aeval s : k[X] →ₐ[k] Γ(X, U₁)).toRingHom.Finite
  transcendental₀ : letI := (constants f U₀).toAlgebra
    Transcendental k t
  transcendental₁ : letI := (constants f U₁).toAlgebra
    Transcendental k s

variable {f} [IsAlgClosed k] [IsSmoothProjectiveCurve f]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] in
/-- Functions on a chart are, up to a power of the coordinate, restrictions of functions on the
whole chart. -/
theorem exists_pow_mul_mem_range {U V : X.Opens} (hU : IsAffineOpen U) (hVU : V ≤ U) (t : Γ(X, U))
    (hV : V = X.basicOpen t) (a : Γ(X, V)) :
    ∃ n : ℕ, X.presheaf.map (homOfLE hVU).op t ^ n * a ∈
      Set.range (X.presheaf.map (homOfLE hVU).op) := by
  let _ := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen t (homOfLE hVU) hV
  obtain ⟨⟨b, _, n, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t) a
  exact ⟨n, b, hb.symm.trans (by rw [mul_comm, ← map_pow]; rfl)⟩

/-- The rings of the two charts and of their intersection form a two-chart curve. -/
noncomputable def TwoChartCover.toTwoChartCurve (C : TwoChartCover f) : TwoChartCurve k :=
  letI := CurveBridge.isIntegral f
  letI : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  letI : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  letI := C.nonempty_inf
  letI := (constants f C.U₀).toAlgebra
  letI := (constants f C.U₁).toAlgebra
  letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  { A₀ := Γ(X, C.U₀)
    A₁ := Γ(X, C.U₁)
    A := Γ(X, C.U₀ ⊓ C.U₁)
    isDedekind₀ := AnyField.isDedekindDomain_of_isAffineOpen f C.isAffineOpen₀
    isDedekind₁ := AnyField.isDedekindDomain_of_isAffineOpen f C.isAffineOpen₁
    isDedekind := AnyField.isDedekindDomain_of_isAffineOpen f
      (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
    t := C.t
    s := C.s
    i₀ := { (X.presheaf.map (homOfLE inf_le_left).op).hom with
      commutes' := map_constants f inf_le_left }
    i₁ := { (X.presheaf.map (homOfLE inf_le_right).op).hom with
      commutes' := map_constants f inf_le_right }
    injective₀ := map_injective_of_isIntegral X (homOfLE inf_le_left)
    injective₁ := map_injective_of_isIntegral X (homOfLE inf_le_right)
    exists_pow₀ := exists_pow_mul_mem_range C.isAffineOpen₀ inf_le_left C.t C.basicOpen_t.symm
    exists_pow₁ := exists_pow_mul_mem_range C.isAffineOpen₁ inf_le_right C.s C.basicOpen_s.symm
    mul_eq_one := C.mul_eq_one
    finite₀ := C.finite₀
    finite₁ := C.finite₁
    transcendental₀ := C.transcendental₀
    transcendental₁ := C.transcendental₁ }

variable (f)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] in
/-- A section whose rational function is transcendental is transcendental over the constants. -/
theorem transcendental_of_germToFunctionField [AlgebraicGeometry.IsIntegral X] {U : X.Opens}
    [Nonempty U] (s : Γ(X, U))
    (hs : letI := functionFieldAlgebra f; Transcendental k (X.germToFunctionField U s)) :
    letI := (constants f U).toAlgebra
    Transcendental k s := by
  let _ := functionFieldAlgebra f
  let _ := (constants f U).toAlgebra
  let g : Γ(X, U) →ₐ[k] X.functionField :=
    { (X.germToFunctionField U).hom with commutes' := germToFunctionField_constants f U }
  exact fun h => hs (h.algHom g)

/-- The regular loci of a non-constant rational function and of its inverse are a cover by two
affine charts with inverse coordinates. -/
theorem exists_twoChartCover_regular_iff [AlgebraicGeometry.IsIntegral X] {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; Transcendental k t) :
    letI := functionFieldAlgebra f
    ∃ C : TwoChartCover f, (∀ x : closedPoints X, x.1 ∈ C.U₀ ↔ t ∈ (toPlace f x).ring) ∧
      ∀ x : closedPoints X, x.1 ∈ C.U₁ ↔ t⁻¹ ∈ (toPlace f x).ring := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have ht' : Transcendental k t⁻¹ := fun h => ht (inv_inv t ▸ h.inv)
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨U₀, hne₀, hU₀⟩ := exists_opens_regular_iff f t
  obtain ⟨U₁, hne₁, hU₁⟩ := exists_opens_regular_iff f t⁻¹
  have hgen (U : X.Opens) (hU : Nonempty U) : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.2).2 (by simpa using hU.elim fun w => ⟨w.1, w.2⟩)
  have hsec (U : X.Opens) [Nonempty U] (z : X.functionField)
      (h : ∀ x : closedPoints X, x.1 ∈ U ↔ z ∈ (toPlace f x).ring) :
      ∃ s : Γ(X, U), X.germToFunctionField U s = z := by
    refine exists_germToFunctionField_eq z fun x hx => ?_
    rcases eq_genericPoint_or_isClosed f x with h' | hcl
    · exact mem_range_algebraMap_stalk_genericPoint h' z
    · exact (mem_toPlace_ring_iff f ⟨x, hcl⟩ z).1 ((h ⟨x, hcl⟩).1 hx)
  obtain ⟨s₀, hs₀⟩ := hsec U₀ t hU₀
  obtain ⟨s₁, hs₁⟩ := hsec U₁ t⁻¹ hU₁
  -- the open subset of a regular locus where the function is invertible
  have hbasic (U V : X.Opens) [Nonempty U] [Nonempty V] (z : X.functionField) (s : Γ(X, U))
      (hz : z ≠ 0) (hs : X.germToFunctionField U s = z)
      (hU : ∀ x : closedPoints X, x.1 ∈ U ↔ z ∈ (toPlace f x).ring)
      (hV : ∀ x : closedPoints X, x.1 ∈ V ↔ z⁻¹ ∈ (toPlace f x).ring) :
      X.basicOpen s = U ⊓ V := by
    ext x
    simp only [SetLike.mem_coe, Opens.mem_inf]
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · refine iff_of_true ?_ ⟨hgen U ‹_›, hgen V ‹_›⟩
      exact (Scheme.mem_basicOpen X s _ (hgen U ‹_›)).2 (isUnit_iff_ne_zero.2 (hs ▸ hz))
    · by_cases hxU : x ∈ U
      · rw [mem_basicOpen_iff_ord f s ⟨x, hcl⟩ hxU, hs, hV ⟨x, hcl⟩,
          mem_ring_iff _ (inv_ne_zero hz), ord_inv]
        have := (mem_ring_iff _ hz).1 ((hU ⟨x, hcl⟩).1 hxU)
        constructor
        · exact fun ⟨_, h⟩ => ⟨hxU, by omega⟩
        · exact fun ⟨_, h⟩ => ⟨hz, by omega⟩
      · exact iff_of_false (fun h => hxU (X.basicOpen_le s h)) fun h => hxU h.1
  have : Nonempty ↑(U₀ ⊓ U₁) := ⟨⟨_, hgen U₀ hne₀, hgen U₁ hne₁⟩⟩
  refine ⟨
    { U₀ := U₀
      U₁ := U₁
      isAffineOpen₀ := isAffineOpen_of_regular_iff f ht hU₀
      isAffineOpen₁ := isAffineOpen_of_regular_iff f ht' hU₁
      sup_eq_top := top_unique fun x _ => ?_
      nonempty_inf := this
      t := s₀
      s := s₁
      basicOpen_t := hbasic U₀ U₁ t s₀ ht0 hs₀ hU₀ hU₁
      basicOpen_s := (hbasic U₁ U₀ t⁻¹ s₁ (inv_ne_zero ht0) hs₁ hU₁
        (by simpa using hU₀)).trans (inf_comm _ _)
      mul_eq_one := X.germToFunctionField_injective (U₀ ⊓ U₁) ?_
      finite₀ := finite_aeval_of_regular_imp_mem f (isAffineOpen_of_regular_iff f ht hU₀) s₀
        fun x hx => (hU₀ x).2 (hs₀ ▸ hx)
      finite₁ := finite_aeval_of_regular_imp_mem f (isAffineOpen_of_regular_iff f ht' hU₁) s₁
        fun x hx => (hU₁ x).2 (hs₁ ▸ hx)
      transcendental₀ := transcendental_of_germToFunctionField f s₀ (hs₀ ▸ ht)
      transcendental₁ := transcendental_of_germToFunctionField f s₁ (hs₁ ▸ ht') }, hU₀, hU₁⟩
  · rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact Opens.mem_sup.2 (.inl (hgen U₀ hne₀))
    · exact Opens.mem_sup.2 (((toPlace f ⟨x, hcl⟩).ring.mem_or_inv_mem t).imp
        (hU₀ ⟨x, hcl⟩).2 (hU₁ ⟨x, hcl⟩).2)
  · simp only [map_mul, map_one, Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    simp only [Scheme.germToFunctionField] at hs₀ hs₁
    rw [hs₀, hs₁, mul_inv_cancel₀ ht0]

/-- A non-constant rational function gives a cover whose first chart is its regular locus. -/
theorem exists_twoChartCover [AlgebraicGeometry.IsIntegral X] {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; Transcendental k t) :
    letI := functionFieldAlgebra f
    ∃ C : TwoChartCover f, ∀ x : closedPoints X, x.1 ∈ C.U₀ ↔ t ∈ (toPlace f x).ring :=
  (exists_twoChartCover_regular_iff f ht).imp fun _ h => h.1

/-- Every closed point lies outside the first chart of some cover. -/
theorem exists_twoChartCover_notMem (x : closedPoints X) :
    ∃ C : TwoChartCover f, x.1 ∉ C.U₀ ∧ x.1 ∈ C.U₁ := by
  have := CurveBridge.isIntegral f
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := X.functionField)
  -- a transcendental function with a pole at `x`
  obtain ⟨t, ht, htx⟩ : ∃ t : X.functionField, Transcendental k t ∧ t ∉ (toPlace f x).ring := by
    by_cases h : u ∈ (toPlace f x).ring
    · obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos (toPlace f x) h
      have hne : u - algebraMap k X.functionField a ≠ 0 := fun e =>
        hu (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
      have hpos := ha.resolve_left fun e => hne (sub_eq_zero.2 e)
      refine ⟨(u - algebraMap k X.functionField a)⁻¹, fun e => hu ?_, fun e => ?_⟩
      · have := e.inv
        rw [inv_inv] at this
        simpa using this.add (isAlgebraic_algebraMap a)
      · have := (mem_ring_iff _ (inv_ne_zero hne)).1 e
        rw [ord_inv] at this
        omega
    · exact ⟨u, hu, h⟩
  obtain ⟨C, hC⟩ := exists_twoChartCover f ht
  have hx₀ : x.1 ∉ C.U₀ := fun e => htx ((hC x).1 e)
  have := C.sup_eq_top.ge (Opens.mem_top x.1)
  exact ⟨C, hx₀, (Opens.mem_sup.1 this).resolve_left hx₀⟩

end ClassicalLanglands.Picard
