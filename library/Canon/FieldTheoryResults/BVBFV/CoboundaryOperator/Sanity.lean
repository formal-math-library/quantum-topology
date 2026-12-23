/-
Tests for coboundary operators on functionals.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator
import Canon.FieldTheoryResults.BVBFV.CoboundaryOperator
import Canon.FieldTheoryResults.BVBFV.StateSpace.Sanity
import Canon.FieldTheoryResults.BVBFV.StateProduct.Sanity
import Canon.FieldTheoryResults.BVBFV.VertexSum.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.LeadingPart
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualStateImage
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionAdditive
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionUnique
import Canon.Lemmas.FieldTheoryResults.BVBFV.TensorDifferential

/-!
# Tests for coboundary operators

Moving the value on no variables to an odd vector is a coboundary operator, to an even one none,
nor is inserting the vector, nor moving its square, which is not linear, nor moving out of the
space. On the states of finitely many points the derivative by a field of degree minus one is a
coboundary operator and the differential of a tensor product; the identity is none. The boundary
operator `Ω` of BF theory and `ħ² Δ + Ω` are coboundary operators, and `Ω` is the differential of
a tensor product on two complementary unions of boundary components, for one pair of differentials
only.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.CoboundaryOperatorSanity

open scoped Manifold ContDiff
open _root_.BVBFV hiding fieldValue
open QuantisationTheory.BVBFV StateSpaceSanity PointFunctional

set_option maxSynthPendingDepth 3

attribute [local instance] emptyChartedSpace emptyIsManifold

/-! ### Functionals of one coordinate -/

/-- The graded space of one line of degree `d`. -/
abbrev oneLine (d : ℤ) : GradedSpace.{0} where
  Index := Unit
  space _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  degree _ := d

/-- The unit vector of the line. -/
abbrev lineUnit (d : ℤ) : (oneLine d).Point :=
  ⟨(), 1⟩

/-- The value on no variables, moved to the unit vector. -/
def moveToUnit {R : Type} [Zero R] (d : ℤ) (F : List (oneLine d).Point → R) :
    List (oneLine d).Point → R :=
  fun l => if l = [lineUnit d] then F [] else 0

/-- The move acts in each order. -/
theorem isFormalImage_moveToUnit (d : ℤ) (F : List (oneLine d).Point → LaurentSeries ℂ) :
    IsFormalImage (moveToUnit d) F (moveToUnit d F) := by
  intro l e
  by_cases hl : l = [lineUnit d]
  · have hz : ∀ p : ℤ × ℕ, p ≠ (e, 0) →
        (PowerSeries.coeff p.2 (moveToUnit d (orderPart F p.1) l)).coeff e = 0 := by
      rintro ⟨e', K⟩ hp
      simp only [moveToUnit, if_pos hl, orderPart, constantCoefficient, PowerSeries.coeff_C]
      split_ifs with hK
      · rw [VertexSumSanity.coeff_hbarMonomial, if_neg fun h => hp (by rw [h, hK])]
      · rfl
    refine ⟨(Set.finite_singleton (e, 0)).subset fun p hp => by
      by_contra h
      exact hp (hz p h), ?_⟩
    rw [finsum_eq_single _ (e, 0) hz]
    simp [moveToUnit, hl, orderPart, constantCoefficient, VertexSumSanity.coeff_hbarMonomial]
  · simp [moveToUnit, hl]

/-- Moving is linear over Laurent series. -/
def moveToUnitLinear (d : ℤ) :
    (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine d).Point → LaurentSeries ℂ)) →ₗ[LaurentSeries ℂ]
      (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine d).Point → LaurentSeries ℂ)) where
  toFun F := ⟨moveToUnit d F.1, trivial⟩
  map_add' F G := Subtype.ext <| funext fun l => by
    by_cases h : l = [lineUnit d] <;> simp [moveToUnit, h]
  map_smul' c F := Subtype.ext <| funext fun l => by
    by_cases h : l = [lineUnit d] <;> simp [moveToUnit, h]

/-- **Moving to an odd vector is a coboundary operator.** -/
theorem isCoboundaryOperator_moveToUnit : IsCoboundaryOperator (moveToUnit 1) ⊤ := by
  refine ⟨moveToUnitLinear 1, fun F => isFormalImage_moveToUnit 1 F.1, ?_, fun m F hm l hl => ?_⟩
  · refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
    show moveToUnit 1 (moveToUnit 1 F.1) l = 0
    simp [moveToUnit]
  · show moveToUnit 1 F.1 l = 0
    by_cases h : l = [lineUnit 1]
    · subst h
      simp only [moveToUnit, if_true]
      refine hm [] fun h0 => hl ?_
      simp [GradedSpace.listDegree] at h0 ⊢
      omega
    · simp [moveToUnit, h]

/-- A square-zero operator that keeps the degree is none. -/
theorem not_isCoboundaryOperator_degree :
    ¬ IsCoboundaryOperator (moveToUnit 0) ⊤ := by
  rintro ⟨L, h1, -, hd⟩
  let F : (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine 0).Point → LaurentSeries ℂ)) :=
    ⟨fun l => if l = [] then 1 else 0, trivial⟩
  have hF' : (L F).1 = moveToUnit 0 F.1 := by
    funext l
    ext e
    rw [(h1 F l e).2, (isFormalImage_moveToUnit 0 _ l e).2]
  have := hd 0 F (fun l hl => if_neg fun e => hl (by simp [e, GradedSpace.listDegree]))
    [lineUnit 0] (by simp [GradedSpace.listDegree])
  rw [hF'] at this
  simp [F, moveToUnit] at this

/-- The square of the value on no variables, moved to the unit vector. -/
def moveSquare {R : Type} [MulZeroClass R] (F : List (oneLine 1).Point → R) :
    List (oneLine 1).Point → R :=
  fun l => if l = [lineUnit 1] then F [] * F [] else 0

/-- An operator of degree one and square zero that is not linear is none: two times the constant
goes to four times the image of one. -/
theorem not_isCoboundaryOperator_moveSquare : ¬ IsCoboundaryOperator moveSquare ⊤ := by
  classical
  rintro ⟨L, h1, -, -⟩
  let F : (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine 1).Point → LaurentSeries ℂ)) :=
    ⟨fun l => if l = [] then 1 else 0, trivial⟩
  have hval : ∀ c : ℂ, ((L (HahnSeries.single (0 : ℤ) c • F)).1 [lineUnit 1]).coeff 0 = c * c := by
    intro c
    rw [(h1 _ [lineUnit 1] 0).2, finsum_eq_single _ (0, 0) fun p hp => ?_]
    · have hsq : hbarMonomial c 0 * hbarMonomial c 0 = hbarMonomial (c * c) 0 := by
        simp [hbarMonomial]
      simp [F, moveSquare, orderPart, constantCoefficient, hsq, VertexSumSanity.coeff_hbarMonomial]
    · obtain ⟨e, K⟩ := p
      have he : e ≠ 0 ∨ K ≠ 0 := by
        by_contra h
        push Not at h
        exact hp (by rw [h.1, h.2])
      rcases he with he | hK
      · simp [F, moveSquare, orderPart, HahnSeries.coeff_single_of_ne he, constantCoefficient,
          hbarMonomial]
      · simp [moveSquare, orderPart, constantCoefficient, PowerSeries.coeff_C, hK, ← map_mul]
  have h := hval 2
  rw [map_smul] at h
  have h' := hval 1
  rw [HahnSeries.single_zero_one, one_smul] at h'
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_zero_mul,
    h'] at h
  norm_num at h

/-- The value on a list without its first vector, if that is the unit. -/
def insertUnit {R : Type} [Zero R] (d : ℤ) (F : List (oneLine d).Point → R) :
    List (oneLine d).Point → R
  | x :: r => open scoped Classical in if x = lineUnit d then F r else 0
  | [] => 0

open scoped Classical in
/-- Inserting the unit twice does not give zero on the constant one. -/
theorem not_isFormalImage_insertUnit_zero {F' : List (oneLine 1).Point → LaurentSeries ℂ}
    (h₁ : IsFormalImage (insertUnit 1) one F') : ¬ IsFormalImage (insertUnit 1) F' 0 := by
  intro h2
  have hF' : (F' [lineUnit 1]).coeff 0 = 1 := by
    rw [(h₁ [lineUnit 1] 0).2, finsum_eq_single _ (0, 0) fun p hp => ?_]
    · simp [insertUnit, one, List.length_nil, orderPart, constantCoefficient,
        VertexSumSanity.coeff_hbarMonomial]
    · obtain ⟨e, K⟩ := p
      simp only [insertUnit, if_true, one, List.length_nil, orderPart, constantCoefficient,
        PowerSeries.coeff_C]
      split_ifs with hK
      · rw [VertexSumSanity.coeff_hbarMonomial]
        split_ifs with he
        · exact absurd (by rw [he, hK]) hp
        · rfl
      · rfl
  have h3 := (h2 [lineUnit 1, lineUnit 1] 0).2
  rw [finsum_eq_single _ (0, 0) fun p hp => ?_] at h3
  · simp [insertUnit, orderPart, constantCoefficient, VertexSumSanity.coeff_hbarMonomial,
      hF'] at h3
  · obtain ⟨e, K⟩ := p
    simp only [insertUnit, if_true, orderPart, constantCoefficient, PowerSeries.coeff_C]
    split_ifs with hK
    · rw [VertexSumSanity.coeff_hbarMonomial]
      split_ifs with he
      · exact absurd (by rw [he, hK]) hp
      · rfl
    · rfl

/-- An operator of degree one that does not square to zero is none. -/
theorem not_isCoboundaryOperator_insertUnit : ¬ IsCoboundaryOperator (insertUnit 1) ⊤ := by
  rintro ⟨L, h1, h0, -⟩
  let F : (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine 1).Point → LaurentSeries ℂ)) :=
    ⟨one, trivial⟩
  refine not_isFormalImage_insertUnit_zero (h1 F) ?_
  have := h1 (L F)
  rwa [show L (L F) = 0 from LinearMap.congr_fun h0 F] at this

/-- **Moving to an odd vector is the differential of a tensor product** with the line of the
constant one, on which it is zero. -/
theorem isTensorProductDifferential_moveToUnit :
    IsTensorProductDifferential (moveToUnit 1) (moveToUnitLinear 1)
      (0 : Submodule.span (LaurentSeries ℂ) {one} →ₗ[LaurentSeries ℂ] _) := by
  refine isTensorProductDifferential_of (H := ⊤) (L := moveToUnitLinear 1)
    (LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)) (LinearMap.zero_comp 0)
    (fun m F hm l hl => ?_) (fun m g _ l _ => rfl) (fun F => isFormalImage_moveToUnit 1 F.1)
    (fun _ _ _ _ => trivial) fun p f g _ => ?_
  · show moveToUnit 1 (moveToUnit 1 F.1) l = 0
    simp [moveToUnit]
  · show moveToUnit 1 F.1 l = 0
    by_cases h : l = [lineUnit 1]
    · subst h
      simp only [moveToUnit, if_true]
      refine hm [] fun h0 => hl ?_
      simp [GradedSpace.listDegree] at h0 ⊢
      omega
    · simp [moveToUnit, h]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 g.2
    show moveToUnit 1 (mul f.1 g.1) = mul (moveToUnit 1 f.1) g.1 + _ • mul f.1 0
    rw [← hc, _root_.BVBFV.mul_smul', _root_.BVBFV.mul_smul', mul_one', mul_one', mul_zero',
      smul_zero, add_zero]
    funext l
    by_cases h : l = [lineUnit 1] <;> simp [moveToUnit, h]

/-- **The parts square to zero:** inserting the unit is no differential of a tensor product with
the line of the constant one. -/
theorem not_isTensorProductDifferential_insertUnit
    (T₁ : (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine 1).Point → LaurentSeries ℂ)) →ₗ[
      LaurentSeries ℂ] (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine 1).Point → LaurentSeries ℂ)))
    (T₂ : Submodule.span (LaurentSeries ℂ) {one} →ₗ[LaurentSeries ℂ]
      Submodule.span (LaurentSeries ℂ) {one}) :
    ¬ IsTensorProductDifferential (insertUnit 1) T₁ T₂ := by
  intro hT
  have ⟨hsq, _, h₁, h₂, _⟩ := hT
  let F : (⊤ : Submodule (LaurentSeries ℂ) (List (oneLine 1).Point → LaurentSeries ℂ)) :=
    ⟨one, trivial⟩
  let g : Submodule.span (LaurentSeries ℂ) {(one : List (oneLine 1).Point → LaurentSeries ℂ)} :=
    ⟨one, Submodule.mem_span_singleton_self _⟩
  have h0 : HasDegree 0 (one : List (oneLine 1).Point → LaurentSeries ℂ) := fun l hl =>
    if_neg fun e => hl (by simp [List.length_eq_zero_iff.1 e, GradedSpace.listDegree])
  have hg : (T₂ g).1 = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (T₂ g).2
    have := h₂ 0 g h0 [] (by simp [GradedSpace.listDegree])
    rw [← hc] at this ⊢
    simp [one] at this
    simp [this]
  have himage : ∀ (p : ℤ) (f : (⊤ : Submodule (LaurentSeries ℂ) _)), HasDegree p f.1 →
      IsFormalImage (insertUnit 1) f.1 (T₁ f).1 := fun p f hf => by
    have := hT.isFormalImage_mul hf (g := g) h0
    rwa [hg, mul_zero', smul_zero, add_zero, mul_one', mul_one'] at this
  refine not_isFormalImage_insertUnit_zero (himage 0 F h0) ?_
  have := himage 1 (T₁ F) (h₁ 0 F h0)
  rwa [show T₁ (T₁ F) = 0 from LinearMap.congr_fun hsq F] at this

/-- The functional one on no variables. -/
def valueOnNone : List (oneLine 1).Point → LaurentSeries ℂ :=
  fun l => if l = [] then 1 else 0

/-- **The image stays in the space:** moving out of the line of that functional is no coboundary
operator on it. -/
theorem not_isCoboundaryOperator_line :
    ¬ IsCoboundaryOperator (moveToUnit 1) (Submodule.span (LaurentSeries ℂ) {valueOnNone}) := by
  rintro ⟨L, h1, -, -⟩
  let F : Submodule.span (LaurentSeries ℂ) {valueOnNone} :=
    ⟨valueOnNone, Submodule.mem_span_singleton_self _⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (L F).2
  have h : (L F).1 [lineUnit 1] = 1 := by
    ext e
    rw [(h1 F [lineUnit 1] e).2, ← (isFormalImage_moveToUnit 1 F.1 [lineUnit 1] e).2]
    simp [F, moveToUnit, valueOnNone]
  rw [← hc] at h
  simp [valueOnNone] at h

/-! ### Derivatives by a field -/

/-- Inserting a fixed variable acts order by order. -/
theorem isFormalImage_insertion {G : GradedSpace.{0}} (x : G.Point)
    (F : List G.Point → LaurentSeries ℂ) : IsFormalImage (insertion x) F (insertion x F) := by
  intro l e
  have hz : ∀ p : ℤ × ℕ, p ≠ (e, 0) →
      (PowerSeries.coeff p.2 (insertion x (orderPart F p.1) l)).coeff e = 0 := by
    rintro ⟨e', K⟩ hp
    simp only [insertion, orderPart, constantCoefficient, PowerSeries.coeff_C]
    split_ifs with hK
    · rw [VertexSumSanity.coeff_hbarMonomial, if_neg fun h => hp (by rw [h, hK])]
    · rfl
  refine ⟨(Set.finite_singleton (e, 0)).subset fun p hp => by
    by_contra h
    exact hp (hz p h), ?_⟩
  rw [finsum_eq_single _ (e, 0) hz]
  simp [insertion, orderPart, constantCoefficient, VertexSumSanity.coeff_hbarMonomial]

/-- The identity has every functional as its image. -/
theorem isFormalImage_identity {G : GradedSpace.{0}} (F : List G.Point → LaurentSeries ℂ) :
    IsFormalImage id F F := by
  intro l e
  have hz : ∀ p : ℤ × ℕ, p ≠ (e, 0) →
      (PowerSeries.coeff p.2 (id (orderPart F p.1) l)).coeff e = 0 := by
    rintro ⟨e', K⟩ hp
    simp only [id_eq, orderPart, constantCoefficient, PowerSeries.coeff_C]
    split_ifs with hK
    · rw [VertexSumSanity.coeff_hbarMonomial, if_neg fun h => hp (by rw [h, hK])]
    · rfl
  refine ⟨(Set.finite_singleton (e, 0)).subset fun p hp => by
    by_contra h
    exact hp (hz p h), ?_⟩
  rw [finsum_eq_single _ (e, 0) hz]
  simp [orderPart, constantCoefficient, VertexSumSanity.coeff_hbarMonomial]

/-- Inserting a fixed variable, as a linear map. -/
def insertionLinear {G : GradedSpace.{0}} (x : G.Point) :
    (⊤ : Submodule (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ)) →ₗ[LaurentSeries ℂ]
      (⊤ : Submodule (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ)) where
  toFun F := ⟨insertion x F.1, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inserting a variable of degree minus one obeys the Leibniz rule. -/
theorem insertion_mul {G : GradedSpace.{0}} {x : G.Point} (hx : G.degree x.1 = -1) {p : ℤ}
    {f : List G.Point → LaurentSeries ℂ} (hf : HasDegree p f) (g : List G.Point → LaurentSeries ℂ) :
    insertion x (mul f g) =
      mul (insertion x f) g + ((p.negOnePow : ℤˣ) : ℤ) • mul f (insertion x g) := by
  have h : insertion x (mul f g) = mul (insertion x f) g +
      mul (twist (G.degree x.1) f) (insertion x g) := funext fun l => mul_cons f g x l
  rw [h, hx, twist_of_hasDegree hf, _root_.BVBFV.smul_mul', koszulSign, neg_one_mul,
    Int.negOnePow_neg, Int.cast_smul_eq_zsmul]

/-- **On finitely many points the derivative by a field of degree minus one is the differential of
a tensor product on two complementary parts**: the Leibniz rule with the Koszul sign. -/
theorem isTensorProductDifferential_insertion {N : Type} [TopologicalSpace N] [DiscreteTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [CompactSpace N] [Finite N] {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N) (s : Set N)
    (x : (boundarySpace 0 N Unit aPart).Point)
    (hx : (boundarySpace 0 N Unit aPart).degree x.1 = -1) :
    ∃ (T₁ : supportedStates Unit Empty aPart Empty.elim oN s →ₗ[LaurentSeries ℂ]
        supportedStates Unit Empty aPart Empty.elim oN s)
      (T₂ : supportedStates Unit Empty aPart Empty.elim oN sᶜ →ₗ[LaurentSeries ℂ]
        supportedStates Unit Empty aPart Empty.elim oN sᶜ),
      (∀ f, (T₁ f).1 = insertion x f.1) ∧ (∀ g, (T₂ g).1 = insertion x g.1) ∧
        IsTensorProductDifferential (insertion x) T₁ T₂ := by
  let part : ∀ t : Set N, supportedStates Unit Empty aPart Empty.elim oN t →ₗ[LaurentSeries ℂ]
      supportedStates Unit Empty aPart Empty.elim oN t := fun t =>
    { toFun := fun f => ⟨insertion x f.1, (mem_stateSpace_iff_of_dim_zero oN).2
        ⟨insertion_mem f.2.1.1 x, fun pre => f.2.1.2.1 (x :: pre)⟩, fun pre => f.2.2 (x :: pre)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdeg : ∀ (F : List (boundarySpace 0 N Unit aPart).Point → LaurentSeries ℂ) (m : ℤ),
      HasDegree m F → HasDegree (m + 1) (insertion x F) := fun F m hm l hl => by
    refine hm (x :: l) fun h => hl ?_
    rw [listDegree_cons, hx] at h
    omega
  have hsquare : ∀ (t : Set N) (f : supportedStates Unit Empty aPart Empty.elim oN t),
      part t (part t f) = 0 := fun t f => by
    refine Subtype.ext (funext fun l => ?_)
    show f.1 (x :: x :: l) = 0
    have h := f.2.1.1.2.2 [] l x x
    rw [hx, List.nil_append] at h
    simp [koszulSign] at h
    ext e
    exact self_eq_neg.1 (congrArg (fun z : LaurentSeries ℂ => z.coeff e) h :
      (f.1 (x :: x :: l)).coeff e = -(f.1 (x :: x :: l)).coeff e)
  exact ⟨part s, part sᶜ, fun _ => rfl, fun _ => rfl, isTensorProductDifferential_of (H := ⊤)
    (L := insertionLinear x) (LinearMap.ext (hsquare s)) (LinearMap.ext (hsquare sᶜ))
    (fun m f hm => hdeg _ _ hm) (fun m g hm => hdeg _ _ hm) (fun F => isFormalImage_insertion x F.1)
    (fun _ _ _ _ => trivial) fun p f g hf => insertion_mul hx hf g.1⟩

/-- The derivative by a vector on formal functions. -/
def derivativeLinear {G : GradedSpace.{0}} (x : G.Point) :
    formalFunctions G (LaurentSeries ℂ) →ₗ[LaurentSeries ℂ]
      formalFunctions G (LaurentSeries ℂ) where
  toFun f := ⟨insertion x f.1, insertion_mem f.2 _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The derivative by a vector of degree minus one is the differential of a tensor product** on
two copies of the formal functions: it changes sign past an odd factor. -/
theorem isTensorProductDifferential_derivative {G : GradedSpace.{0}} {x : G.Point}
    (hx : G.degree x.1 = -1) :
    IsTensorProductDifferential (insertion x) (derivativeLinear x) (derivativeLinear x) := by
  have hsquare : derivativeLinear x ∘ₗ derivativeLinear x = 0 :=
    LinearMap.ext fun f => Subtype.ext (funext fun l => by
      show f.1 (x :: x :: l) = 0
      have h := f.2.2.2 [] l x x
      rw [hx, List.nil_append] at h
      simp [koszulSign] at h
      ext e
      exact self_eq_neg.1 (congrArg (fun z : LaurentSeries ℂ => z.coeff e) h :
        (f.1 (x :: x :: l)).coeff e = -(f.1 (x :: x :: l)).coeff e))
  have hdeg : ∀ (m : ℤ) (f : formalFunctions G (LaurentSeries ℂ)),
      HasDegree m f.1 → HasDegree (m + 1) (derivativeLinear x f).1 := fun m f hm l hl => by
    refine hm (x :: l) fun h => hl ?_
    rw [listDegree_cons, hx] at h
    omega
  exact isTensorProductDifferential_of (H := ⊤) (L := insertionLinear x) hsquare hsquare hdeg hdeg
    (fun F => isFormalImage_insertion _ F.1) (fun _ _ _ _ => trivial)
    fun p f g hf => insertion_mul hx hf g.1

/-- **The identity is no differential of a tensor product**: on constants it keeps the degree. -/
theorem not_isTensorProductDifferential_id
    (T₁ : supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt Set.univ →ₗ[LaurentSeries ℂ]
      supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt Set.univ)
    (T₂ : supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt Set.univᶜ →ₗ[LaurentSeries ℂ]
      supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt Set.univᶜ) :
    ¬ IsTensorProductDifferential
      (id : _ → List (boundarySpace 0 Pt Unit (∅ : Set Pt)).Point → StateRing) T₁ T₂ := by
  intro hT
  have ⟨_, _, h₁, h₂, _⟩ := hT
  have h0 : HasDegree 0 (one : List (boundarySpace 0 Pt Unit (∅ : Set Pt)).Point →
      LaurentSeries ℂ) := fun l hl => if_neg fun e => hl (by
    simp [List.length_eq_zero_iff.1 e, GradedSpace.listDegree])
  set f : supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt Set.univ :=
    ⟨one, StateProductSanity.one_mem_supportedStates _ _⟩
  set g : supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt Set.univᶜ :=
    ⟨one, StateProductSanity.one_mem_supportedStates _ _⟩
  have hd₁ : (T₁ f).1 [] = 0 := h₁ 0 f h0 [] (by simp [GradedSpace.listDegree])
  have hd₂ : (T₂ g).1 [] = 0 := h₂ 0 g h0 [] (by simp [GradedSpace.listDegree])
  have h1 := (hT.isFormalImage_mul (f := f) (g := g) h0 h0 [] 0).2
  have hone : (mul f.1 g.1) [] = 1 := by simp [f, g, one]
  rw [← (isFormalImage_identity (mul f.1 g.1) [] 0).2, hone] at h1
  simp [hd₁, hd₂] at h1

/-- That derivative is not zero: at the point the value of a field gives one. -/
theorem insertion_fieldValue :
    insertion (⟨Sum.inr (bLetter.inDegree 0), pointUnit⟩ :
      (boundarySpace 0 Pt Unit (∅ : Set Pt)).Point) fieldValue [] = 1 ∧
      Odd ((boundarySpace 0 Pt Unit (∅ : Set Pt)).degree (Sum.inr (bLetter.inDegree 0))) := by
  refine ⟨?_, ⟨-1, ?_⟩⟩
  · simp only [insertion, fieldValue]
    erw [oneField_self]
    simp [valueAtPoint, pointUnit]
  · simp [boundarySpace, compositeSpace, compositeDegree, bLetter]

/-- **On the states of finitely many points the derivative by a field of degree minus one is a
coboundary operator:** differentiating twice gives zero as the field is odd. -/
theorem isCoboundaryOperator_insertion {N : Type} [TopologicalSpace N] [DiscreteTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [CompactSpace N] [Finite N] {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N)
    (x : (boundarySpace 0 N Unit aPart).Point)
    (hx : (boundarySpace 0 N Unit aPart).degree x.1 = -1) :
    IsCoboundaryOperator (insertion x) (stateSpace Unit aPart Empty Empty.elim oN) := by
  refine ⟨{ toFun := fun F => ⟨insertion x F.1, (mem_stateSpace_iff_of_dim_zero oN).2
              ⟨insertion_mem F.2.1 x, fun pre => F.2.2.1 (x :: pre)⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl },
    fun F => isFormalImage_insertion x F.1, ?_, fun m F hm l hl => ?_⟩
  · refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
    show F.1 (x :: x :: l) = 0
    have h := F.2.1.2.2 [] l x x
    rw [hx, List.nil_append] at h
    simp [koszulSign] at h
    ext e
    have he : (F.1 (x :: x :: l)).coeff e = -(F.1 (x :: x :: l)).coeff e :=
      congrArg (fun z : LaurentSeries ℂ => z.coeff e) h
    exact self_eq_neg.1 he
  · refine hm (x :: l) fun h => hl ?_
    rw [listDegree_cons, hx] at h
    omega

/-! ### The operators of BF theory -/

/-- **The differentials of the factors are unique:** on the homogeneous states of two complementary
unions of components the operator determines both. -/
theorem eq_of_isTensorProductDifferential {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    {ι : Type} {aPart : Set N} {oN : Manifold.Orientation (𝓡 n) N} {s : Set N} (hs : IsClopen s)
    {T : (List (boundarySpace n N ι aPart).Point → StateRing) →
      List (boundarySpace n N ι aPart).Point → StateRing}
    {T₁ T₁' : supportedStates ι Empty aPart Empty.elim oN s →ₗ[LaurentSeries ℂ]
      supportedStates ι Empty aPart Empty.elim oN s}
    {T₂ T₂' : supportedStates ι Empty aPart Empty.elim oN sᶜ →ₗ[LaurentSeries ℂ]
      supportedStates ι Empty aPart Empty.elim oN sᶜ}
    (h : IsTensorProductDifferential T T₁ T₂) (h' : IsTensorProductDifferential T T₁' T₂') :
    (∀ p f, HasDegree p f.1 → T₁ f = T₁' f) ∧ ∀ q g, HasDegree q g.1 → T₂ g = T₂' g :=
  Union.factor_differentials_unique hs (T₁ := T₁) (T₁' := T₁') (T₂ := T₂) (T₂' := T₂')
    (h.choose_spec.choose_spec.choose 0) (h'.choose_spec.choose_spec.choose 0)
    (fun _ _ _ _ => h.isFormalImage_mul) fun _ _ _ _ => h'.isFormalImage_mul

section Theories

variable {n : ℕ} {ι 𝔤 : Type} [Fintype ι] [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {P : PolarisedManifold n}

open scoped Classical in
/-- **The boundary operator of BF theory is a coboundary operator** on the states of the boundary,
for a unimodular Lie algebra and all gauge-fixing data. -/
theorem isCoboundaryOperator_omega_bf (hn : 1 ≤ n) (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (W : ResidualSpace P) :
    IsCoboundaryOperator (W.omega (Interaction.bf n P.M b))
      (stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation) := by
  have hmodel : IsBFOrSplitChernSimons (fun P => Interaction.bf n P.M b) (fun _ => Set.univ)
    signConstants := .bf hn b h
  exact isCoboundaryOperator_omega W (Nat.one_le_iff_ne_zero.1 hn)
    (satisfiesCME_of_isBFOrSplitChernSimons hmodel P)
    (isUnimodular_of_isBFOrSplitChernSimons hmodel P) (hiddenFacesVanish_bf W.smooth_propagator b)
    (three_le_arity_of_isBFOrSplitChernSimons hmodel P)
    (hasBoundedWords_of_isBFOrSplitChernSimons hmodel P _)

open scoped Classical in
/-- **It is the differential of a tensor product** on the states of two complementary unions of
boundary components. -/
theorem isTensorProductDifferential_omega_bf (hn : 1 ≤ n) (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (W : ResidualSpace P)
    {s : Set P.N} (hs : IsClopen s) :
    ∃ (T₁ : Module.End (LaurentSeries ℂ)
        (supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation s))
      (T₂ : Module.End (LaurentSeries ℂ)
        (supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation sᶜ)),
      IsTensorProductDifferential (W.omega (Interaction.bf n P.M b)) T₁ T₂ :=
  Union.isTensorProductDifferential_omega (V := fun P => Interaction.bf n P.M b) (.bf hn b h) W
    (isCoboundaryOperator_omega_bf hn b h W) s hs

open scoped Classical in
/-- **The operator `ħ² Δ + Ω` of BF theory is a coboundary operator** on the states of residual and
boundary fields whose order is bounded below. -/
theorem isCoboundaryOperator_master_bf (hn : 1 ≤ n) (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (W : ResidualSpace P) :
    IsCoboundaryOperator (W.master (Interaction.bf n P.M b))
      (boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation) := by
  have hmodel : IsBFOrSplitChernSimons (fun P => Interaction.bf n P.M b) (fun _ => Set.univ)
    signConstants := .bf hn b h
  have hn0 := Nat.one_le_iff_ne_zero.1 hn
  have h3 := three_le_arity_of_isBFOrSplitChernSimons hmodel P
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons hmodel P
  have hV := isUnimodular_of_isBFOrSplitChernSimons hmodel P
  have hhidden : HiddenFacesVanish (Interaction.bf n P.M b) W.gaugeData :=
    hiddenFacesVanish_bf W.smooth_propagator b
  have hwords := hasBoundedWords_of_isBFOrSplitChernSimons hmodel P
  set H := boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation
  have hex : ∀ F : H, ∃ F' : H, IsFormalImage (W.master (Interaction.bf n P.M b)) F F' := by
    intro F
    obtain ⟨c, hc⟩ := F.2.2
    obtain ⟨F', hF', -⟩ := RegularPrimitive.exists_isFormalImage_master_boundedSymmetric W hn0 hcme
      hV hhidden h3 (mem_boundedSymmetric_of_mem_boundedOrderStates F.2) hc
    exact ⟨⟨F', RegularPrimitive.mem_boundedOrderStates_master W hn0 hcme hV hhidden h3 F.2 hF'⟩,
      hF'⟩
  choose L hL using hex
  have huniq : ∀ {F : H} {G : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point →
      LaurentSeries ℂ}, IsFormalImage (W.master (Interaction.bf n P.M b)) F G → (L F).1 = G :=
    fun {F G} h => funext fun l => HahnSeries.ext (funext fun e =>
      (hL F l e).2.trans (h l e).2.symm)
  refine ⟨{ toFun := L, map_add' := fun F G => Subtype.ext (huniq ?_),
            map_smul' := fun κ F => Subtype.ext (huniq ?_) }, hL, ?_, fun m F hm => ?_⟩
  · exact isFormalImage_add (hasCombinations_masterOperator (G := W.gaugeData) P.boundaryOrientation
      hn0 P.isClopen_aPart) (hL F) (hL G)
  · exact isFormalImage_masterOperator_series_smul W W.propagator hn0 h3 (hwords _) F.2 (hL F) κ
  · refine LinearMap.ext fun F => Subtype.ext (huniq ?_)
    exact RegularPrimitive.isFormalImage_master_zero W hn0 hcme hV hhidden h3
      (mem_boundedSymmetric_of_mem_boundedOrderStates F.2) (hL F)
  · exact RegularPrimitive.hasDegree_master W hn0 F.2.1.1 hm (hL F)

/-! ### The operators of BF theory, by its fields and brackets -/

/-- The images of a functional under `Ω` are its images under the operator of the faces. -/
theorem isFormalImage_boundaryOperator {W : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {F F' : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ (LaurentSeries ℂ)) :
    IsFormalImage (W.boundaryOperator V) F F' ↔ IsFormalImage (W.omega V.toInteraction) F F' :=
  forall₂_congr fun l e => by
    simp only [fun p => W.boundaryOperator_eq (V := V) (deg := Empty.elim) (chi := fun r => r.elim)
      (chiDual := fun r => r.elim) (F := orderPart F p) (ResidualStates.orderPart_mem hF p).2.1]
    rfl

/-- The images of a functional under `ħ² Δ + Ω` are those with the operator of the faces. -/
theorem isFormalImage_masterOperator {W : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {F F' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ (LaurentSeries ℂ)) :
    IsFormalImage (W.masterOperator V) F F' ↔ IsFormalImage (W.master V.toInteraction) F F' :=
  forall₂_congr fun l e => by
    simp only [fun p => W.masterOperator_eq (V := V) (chi := fun r => (W.chi r).1)
      (chiDual := fun r => (W.chiDual r).1) (F := orderPart F p)
      (ResidualStates.orderPart_mem hF p).2.1]
    rfl

open scoped Classical in
/-- **The boundary operator `Ω` of BF theory is a coboundary operator** on the states of the
boundary, for a unimodular Lie algebra and all gauge-fixing data. -/
theorem isCoboundaryOperator_boundaryOperator_bf (hn : 1 ≤ n) (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (W : ResidualSpace P) :
    IsCoboundaryOperator (W.boundaryOperator (BFLikeTheory.bf n P.M b))
      (stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation) := by
  obtain ⟨L, hL, h2, hdeg⟩ := isCoboundaryOperator_omega_bf hn b h W
  exact ⟨L, fun F => (isFormalImage_boundaryOperator F.2.1).2 (hL F), h2, hdeg⟩

open scoped Classical in
/-- **`Ω` is the differential of a tensor product** on the states of two complementary unions of
boundary components. -/
theorem isTensorProductDifferential_boundaryOperator_bf (hn : 1 ≤ n) (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (W : ResidualSpace P)
    {s : Set P.N} (hs : IsClopen s) :
    ∃ (T₁ : Module.End (LaurentSeries ℂ)
        (supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation s))
      (T₂ : Module.End (LaurentSeries ℂ)
        (supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation sᶜ)),
      IsTensorProductDifferential (W.boundaryOperator (BFLikeTheory.bf n P.M b)) T₁ T₂ := by
  obtain ⟨T₁, T₂, hT⟩ := isTensorProductDifferential_omega_bf hn b h W hs
  refine ⟨T₁, T₂, hT.congr (H := formalFunctionals _ (LaurentSeries ℂ))
    (fun f hf g hg => _root_.BVBFV.mul_mem hf.1.1 hg.1.1) fun F hF F' hF' => ?_⟩
  exact (isFormalImage_boundaryOperator (V := BFLikeTheory.bf n P.M b) hF).2 hF'

open scoped Classical in
/-- **`ħ² Δ + Ω` is a coboundary operator** on the states of residual and boundary fields whose
order is bounded below. -/
theorem isCoboundaryOperator_masterOperator_bf (hn : 1 ≤ n) (b : Module.Basis ι ℝ 𝔤)
    (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (W : ResidualSpace P) :
    IsCoboundaryOperator (W.masterOperator (BFLikeTheory.bf n P.M b))
      (boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation) := by
  obtain ⟨L, hL, h2, hdeg⟩ := isCoboundaryOperator_master_bf hn b h W
  exact ⟨L, fun F => (isFormalImage_masterOperator F.2.1.1).2 (hL F), h2, hdeg⟩

end Theories

end FieldTheoryResults.BVBFV.CoboundaryOperatorSanity

end
