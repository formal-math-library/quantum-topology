/-
Tests for the quantum grading of embedded decorated cobordisms.
-/
import Canon.Khovanov.Mutation.Embedded.Sanity
import Canon.Khovanov.Mutation.EmbeddedGraded
import Canon.Khovanov.Mutation.EmbeddedType
import Canon.Khovanov.Mutation.Sanity
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DegreeRecord
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.GradedRestriction
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ModelDiscs
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation
import Canon.Lemmas.StatementNotions.Mutation.EllGrading

/-!
# Tests for the quantum grading of embedded decorated cobordisms

Examples of morphisms of the graded category: the cap and the cup lower the shift by one, the saddle
raises it by one, a curtain raises it by two for every dot, and a sphere with three dots raises it
by four.

The degree is well defined: isotopic decorated cobordisms have the same degree, and the three local
relations are homogeneous.  So a decorated cobordism that is not zero is a morphism of the graded
category for the right shifts alone, and the morphisms between two curves are the direct sum of the
morphisms between the curves with different shifts.

Shifts: to add an integer to all shifts is an equivalence of categories.  The circle is the direct
sum of two empty curves, one with a smaller and one with a larger shift.

Restrictions: a functor has at most one, it has one if and only if it takes morphisms of degree zero
to morphisms of degree zero, the functor that forgets the embedding has one, and a constant functor
has none.
-/

namespace ComparisonTheorems.WehrliEmbedded.GradedSanity

open Set Function CategoryTheory AlgebraicTopology BarNatan BarNatan.CylinderCobordism
open BarNatan.EmbeddedCob3 (crossNegObj crossPosObj)
open EmbeddedSanity (cap cup dottedCap dottedCup saddle undotted roundSphere dottedSphere
  exists_isBall_roundSphere emptyCurve loopCurve ofCurve exists_value closedValue_roundSphere
  id_emptyCurve_ne_zero homMk_cup_cap homMk_cup_cap_dot homMk_cup_cap_dots homMk_cap_cup)

/-! ### Degrees of some decorated cobordisms -/

/-- The cap has degree one between curves without shifts. -/
theorem degree_cap (n₁ n₂ : ℤ) : cap.degree n₁ n₂ = 1 + n₂ - n₁ := by
  have h : eulerCharacteristic cap.surface = 1 :=
    have : ContractibleSpace cap.surface := contractibleSpace_cap
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _
  rw [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure, h]
  simp [cap, undotted]

/-- The cup has degree one between curves without shifts. -/
theorem degree_cup (n₁ n₂ : ℤ) : cup.degree n₁ n₂ = 1 + n₂ - n₁ := by
  have h : eulerCharacteristic cup.surface = 1 :=
    have : ContractibleSpace cup.surface := contractibleSpace_cup
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _
  rw [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure, h]
  simp [cup, undotted]

/-- The saddle has degree minus one between curves without shifts. -/
theorem degree_saddle (n₁ n₂ : ℤ) : saddle.degree n₁ n₂ = -1 + n₂ - n₁ := by
  have h : eulerCharacteristic saddle.surface = 1 :=
    have : ContractibleSpace saddle.surface := contractibleSpace_saddle
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _
  rw [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure, h]
  have h4 : ({1, -1, Complex.I, -Complex.I} : Set ℂ).ncard = 4 := by
    have h5 : (1 : ℂ) ≠ -1 ∧ (1 : ℂ) ≠ Complex.I ∧ (1 : ℂ) ≠ -Complex.I ∧ (-1 : ℂ) ≠ Complex.I ∧
        (-1 : ℂ) ≠ -Complex.I ∧ Complex.I ≠ -Complex.I := by
      norm_num [Complex.ext_iff]
    rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair] <;> simp [h5]
  rw [h4]
  simp only [saddle, undotted, ncard_empty]
  push_cast
  ring

/-- The round sphere has Euler characteristic two. -/
theorem eulerCharacteristic_roundSphere : eulerCharacteristic roundSphere = 2 := by
  obtain ⟨e, he, hes⟩ := exists_isBall_roundSphere
  have he' : Topology.IsOpenEmbedding e :=
    FurtherNotions.AnnularCobordism.IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  rw [← hes, ← eulerCharacteristic_eq_of_homeomorph (he'.isEmbedding.homeomorphImage _),
    FurtherNotions.AnnularCobordism.eulerCharacteristic_sphere]

/-- A round sphere has degree two, and every dot on it lowers the degree by two. -/
theorem degree_dottedSphere {D : Set (ℂ × ℝ)} (hD : D.Finite) (h : D ⊆ roundSphere) (n₁ n₂ : ℤ) :
    (dottedSphere D hD h).degree n₁ n₂ = 2 - 2 * D.ncard + n₂ - n₁ := by
  rw [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure, dottedSphere,
    eulerCharacteristic_roundSphere]
  simp

/-- Example.  The curtain over a curve with the dots `D`. -/
def dottedCurtain {P O : Set ℂ} (hO : IsSmoothing P O) (D : Set (ℂ × ℝ)) (hD : D.Finite)
    (h : D ⊆ EmbeddedCob3.curtain O ∩ interior solidCylinder) : DecoratedCobordism P O O where
  __ := DecoratedCobordism.id hO
  dots := D
  finite_dots := hD
  dots_subset := h

/-- Every dot on a curtain lowers the degree by two. -/
theorem degree_dottedCurtain {P O : Set ℂ} (hO : IsSmoothing P O) {D : Set (ℂ × ℝ)} (hD : D.Finite)
    (h : D ⊆ EmbeddedCob3.curtain O ∩ interior solidCylinder) (n₁ n₂ : ℤ) :
    (dottedCurtain hO D hD h).degree n₁ n₂ = -2 * D.ncard + n₂ - n₁ := by
  have h1 : (dottedCurtain hO D hD h).eulerMeasure = 0 := DecoratedCobordism.eulerMeasure_id hO
  rw [DecoratedCobordism.degree, h1, dottedCurtain]
  ring

/-! ### Morphisms of the graded category -/

/-- The cap is a morphism from the circle to the empty curve if it lowers the shift by one. -/
theorem homMk_cap_mem_hom (n : ℤ) :
    EmbeddedCobEll.homMk cap ∈ EmbeddedShiftedEll.Hom (loopCurve, n) (emptyCurve, n - 1) :=
  Submodule.subset_span ⟨cap, (degree_cap n (n - 1)).trans (by push_cast; ring), rfl⟩

/-- The cup is a morphism from the empty curve to the circle if it lowers the shift by one. -/
theorem homMk_cup_mem_hom (n : ℤ) :
    EmbeddedCobEll.homMk cup ∈ EmbeddedShiftedEll.Hom (emptyCurve, n) (loopCurve, n - 1) :=
  Submodule.subset_span ⟨cup, (degree_cup n (n - 1)).trans (by push_cast; ring), rfl⟩

/-- The saddle is a morphism between the two smoothings of a crossing if it raises the shift by one.
-/
theorem homMk_saddle_mem_hom (n : ℤ) :
    EmbeddedCobEll.homMk (O := ofCurve crossNegObj) (O' := ofCurve crossPosObj) saddle ∈
      EmbeddedShiftedEll.Hom (ofCurve crossNegObj, n) (ofCurve crossPosObj, n + 1) :=
  Submodule.subset_span ⟨saddle, (degree_saddle n (n + 1)).trans (by push_cast; ring), rfl⟩

/-- The curtain over a curve with some dots is a morphism if it raises the shift by two for every
dot. -/
theorem homMk_dottedCurtain_mem_hom {P : Set ℂ} (O : EmbeddedCobEll P) {D : Set (ℂ × ℝ)}
    (hD : D.Finite) (h : D ⊆ EmbeddedCob3.curtain O.curve ∩ interior solidCylinder) (n : ℤ) :
    EmbeddedCobEll.homMk (dottedCurtain O.isSmoothing_curve D hD h) ∈
      EmbeddedShiftedEll.Hom (O, n) (O, n + 2 * D.ncard) :=
  Submodule.subset_span ⟨_, (degree_dottedCurtain O.isSmoothing_curve hD h n _).trans
    (by push_cast; ring), rfl⟩

open FurtherNotions.AnnularCobordism KhovanovB.Wehrli

variable {P O₁ O₂ O₃ : Set ℂ} {X Y Z : DecoratedCobordism P O₁ O₂}

/-! ### The degree is well defined -/

/-- The surface of a decorated cobordism is of finite type. -/
theorem exists_isHomologyFinite (X : DecoratedCobordism P O₁ O₂) :
    ∃ N, IsHomologyFinite X.surface N :=
  exists_isHomologyFinite_of_isNeatSurface X.isCobordism.2.2.2.2.1 X.isCobordism.2.2.1
    X.surface_subset

/-- Isotopic decorated cobordisms have homeomorphic surfaces. -/
theorem nonempty_homeomorph_of_isotopic (h : X.Isotopic Y) : Nonempty (X.surface ≃ₜ Y.surface) := by
  obtain ⟨H, hH, hb, -, hs, -⟩ := h
  have hX := X.surface_subset
  have h1 := hb 1 (right_mem_Icc.2 zero_le_one)
  have hc : ContinuousOn (H 1) solidCylinder :=
    hH.comp (f := fun p => ((1 : ℝ), p)) (by fun_prop) fun p hp =>
      ⟨right_mem_Icc.2 zero_le_one, hp⟩
  have := isCompact_iff_compactSpace.1 X.isCobordism.2.2.1
  have he := (Continuous.isClosedEmbedding (f := fun p : X.surface => H 1 p)
    (continuousOn_iff_continuous_domRestrict.1 (hc.mono hX)) fun p q h =>
      Subtype.ext (h1.1.injOn (hX p.2) (hX q.2) h)).isEmbedding
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr (by rw [← hs]; ext z; simp))⟩

/-- Isotopic decorated cobordisms have the same degree. -/
theorem degree_eq_of_isotopic (h : X.Isotopic Y) (n₁ n₂ : ℤ) : X.degree n₁ n₂ = Y.degree n₁ n₂ := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isotopic h
  obtain ⟨H, -, hb, -, -, hd⟩ := h
  have h1 : Y.dots.ncard = X.dots.ncard := by
    rw [← hd]
    exact ((hb 1 (right_mem_Icc.2 zero_le_one)).1.injOn.mono
      (X.dots_subset_surface.trans X.surface_subset)).ncard_image
  rw [DecoratedCobordism.degree, DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure,
    DecoratedCobordism.eulerMeasure, eulerCharacteristic_eq_of_homeomorph e, h1]

variable {e : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}

/-- A ball is openly embedded in space. -/
theorem isOpenEmbedding_of_isBall (he : IsBall e) : Topology.IsOpenEmbedding e :=
  IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩

/-- The neck-cutting relation is homogeneous: cutting a neck and putting a dot on one of the two new
discs keeps the degree. -/
theorem degree_eq_of_neck (he : IsBall e) (hX : X.LooksLike e neck ∅) (hY : Y.LooksLike e caps {p})
    (h : X.AgreeOff Y e) (n₁ n₂ : ℤ) : Y.degree n₁ n₂ = X.degree n₁ n₂ := by
  have he' := isOpenEmbedding_of_isBall he
  obtain ⟨N, hN⟩ := exists_isHomologyFinite X
  obtain ⟨B, hBe, hB, hout, fA, fD, fI, hχ⟩ := exists_isCompact_core he' hX.1 hY.1 h.1
  have h1 := FurtherNotions.eulerCharacteristic_eq_add_two he'.isOpen_range hB.isClosed hBe hout hN
    fA fD fI hχ
  have h0 : e p ∉ X.dots := fun h => notMem_empty p (hX.2.subset h)
  have h2 : Y.dots.ncard = X.dots.ncard + 1 := by
    rw [eq_insert_of_preimage_eq he.2.1 hX.2 hY.2 h.2, ncard_insert_of_notMem h0 X.finite_dots]
  simp only [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure, h1, h2]
  push_cast
  ring

/-- The dot relation is homogeneous: leaving out a split sphere with one dot keeps the degree. -/
theorem degree_eq_of_sphere (he : IsBall e) (hX : X.LooksLike e sphere {p}) (hY : Y.LooksLike e ∅ ∅)
    (h : X.AgreeOff Y e) (n₁ n₂ : ℤ) : Y.degree n₁ n₂ = X.degree n₁ n₂ := by
  have he' := isOpenEmbedding_of_isBall he
  obtain ⟨N, hN⟩ := exists_isHomologyFinite Y
  have hK : IsCompact (e '' sphere) := isCompact_sphere.image he'.continuous
  have i : X.surface ∩ range e = e '' sphere := by rw [← hX.1, image_preimage_eq_inter_range]
  have hd : Disjoint Y.surface (range e) := disjoint_left.2 (by
    rintro _ hx ⟨y, rfl⟩
    exact hY.1.le hx)
  have hU : X.surface = e '' sphere ∪ Y.surface := by
    rw [← i, ← hd.sdiff_eq_left, ← h.1, inter_union_sdiff]
  have e' := he'.isEmbedding.homeomorphImage sphere
  have h1 : X.dots = insert (e p) Y.dots := eq_insert_of_preimage_eq he.2.1 hY.2 hX.2 h.2.symm
  have h2 : e p ∉ Y.dots := fun h => notMem_empty p (hY.2.subset h)
  have hd' := hd.symm.mono_left (image_subset_range e sphere)
  have hS : IsHomologyFinite ↥(e '' sphere) 4 :=
    (isHomologyFinite_sphere 2).of_homeomorph (sphereHomeomorph.symm.trans e')
  have h3 : eulerCharacteristic X.surface = 2 + eulerCharacteristic Y.surface := by
    rw [hU, FurtherNotions.eulerCharacteristic_union_of_isClosed hK.isClosed
      Y.isCobordism.2.2.1.isClosed hd' (hS.mono (le_max_left 4 N)) (hN.mono (le_max_right 4 N)),
      ← eulerCharacteristic_eq_of_homeomorph e', eulerCharacteristic_sphere]
  simp only [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure, h1, h3,
    ncard_insert_of_notMem h2 Y.finite_dots]
  push_cast
  ring

/-! ### The morphisms are graded -/

variable {O O' : EmbeddedCobEll P}

open Classical in
/-- The part of degree `d` of a morphism between two curves without shifts. -/
theorem exists_component (O O' : EmbeddedCobEll P) (d : ℚ) :
    ∃ f : (O ⟶ O') →ₗ[ZMod 2] (O ⟶ O'), ∀ S : DecoratedCobordism P O.curve O'.curve,
      f (EmbeddedCobEll.homMk S) = if S.degree 0 0 = d then EmbeddedCobEll.homMk S else 0 := by
  refine (EmbeddedCobEll.existsUnique_linearMap (O := O) (O' := O') _ (fun X Y h => ?_)
    (fun e X he h => ?_) (fun e X Y p he hX hY h => ?_)
    fun e X Y Z p q he hp hq hX hY hZ hXY hXZ => ?_).exists
  · rw [degree_eq_of_isotopic h, EmbeddedCobEll.homMk_eq_of_isotopic h]
  · rw [EmbeddedCobEll.homMk_eq_zero he h, ite_self]
  · rw [degree_eq_of_sphere he hX hY h, EmbeddedCobEll.homMk_eq_of_sphere he hX hY h]
  · rw [degree_eq_of_neck he hX hY hXY, degree_eq_of_neck he hX hZ hXZ,
      EmbeddedCobEll.homMk_eq_add he hp hq hX hY hZ hXY hXZ]
    split_ifs <;> simp

/-- The degree with shifts and the degree without. -/
theorem degree_eq_zero_iff (S : DecoratedCobordism P O₁ O₂) (n₁ n₂ : ℤ) :
    S.degree n₁ n₂ = 0 ↔ S.degree 0 0 = n₁ - n₂ := by
  simp only [DecoratedCobordism.degree, Int.cast_zero]
  constructor <;> intro h <;> linarith

/-- The class of a decorated cobordism that is not zero is a morphism of the graded category exactly
for the shifts for which it has degree zero. -/
theorem homMk_mem_hom_iff {S : DecoratedCobordism P O.curve O'.curve}
    (hS : EmbeddedCobEll.homMk S ≠ 0) (n₁ n₂ : ℤ) :
    EmbeddedCobEll.homMk S ∈ EmbeddedShiftedEll.Hom (O, n₁) (O', n₂) ↔ S.degree n₁ n₂ = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨S, h, rfl⟩⟩
  obtain ⟨f, hf⟩ := exists_component O O' (n₁ - n₂ : ℚ)
  have h1 : EmbeddedShiftedEll.Hom (O, n₁) (O', n₂) ≤ LinearMap.eqLocus f .id :=
    Submodule.span_le.2 (by
      rintro _ ⟨T, hT, rfl⟩
      exact (hf T).trans (if_pos ((degree_eq_zero_iff T n₁ n₂).1 hT)))
  have h2 : f (EmbeddedCobEll.homMk S) = EmbeddedCobEll.homMk S := h1 h
  by_contra hne
  rw [hf, if_neg fun h => hne ((degree_eq_zero_iff S n₁ n₂).2 h)] at h2
  exact hS h2.symm

/-- The degree of a decorated cobordism is an integer. -/
theorem exists_degree_eq (S : DecoratedCobordism P O₁ O₂) : ∃ n : ℤ, S.degree 0 n = 0 := by
  have h : (2 : ℚ) * eulerCharacteristic O₁ = P.ncard := by
    exact_mod_cast two_mul_eulerCharacteristic S.isCobordism.1
  refine ⟨2 * S.dots.ncard + eulerCharacteristic O₁ - eulerCharacteristic S.surface, ?_⟩
  simp only [DecoratedCobordism.degree, DecoratedCobordism.eulerMeasure]
  push_cast
  linarith

/-- **The morphisms are graded.**  Every morphism between two curves is in exactly one way a sum of
morphisms of the graded category, from the first curve without a shift to the second curve with
different shifts. -/
theorem isInternal_hom (O O' : EmbeddedCobEll P) :
    DirectSum.IsInternal (S := Submodule (ZMod 2) (O ⟶ O')) fun n : ℤ =>
      EmbeddedShiftedEll.Hom (O, 0) (O', n) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · obtain ⟨f, hf⟩ := exists_component O O' (0 - n : ℚ)
    refine Submodule.disjoint_def.2 fun g hg hg' => ?_
    have h1 : EmbeddedShiftedEll.Hom (O, 0) (O', n) ≤ LinearMap.eqLocus f .id :=
      Submodule.span_le.2 (by
        rintro _ ⟨T, hT, rfl⟩
        exact (hf T).trans (if_pos (by simpa using (degree_eq_zero_iff T 0 n).1 hT)))
    have h2 : ⨆ (m : ℤ) (_ : m ≠ n), (EmbeddedShiftedEll.Hom (O, 0) (O', m) :
        Submodule (ZMod 2) (O ⟶ O')) ≤ LinearMap.ker f :=
      iSup₂_le fun m hm => Submodule.span_le.2 (by
        rintro _ ⟨T, hT, rfl⟩
        refine (hf T).trans (if_neg fun h => hm ?_)
        have h3 := (degree_eq_zero_iff T 0 m).1 hT
        rw [h] at h3
        exact_mod_cast (by simpa using h3 : (n : ℚ) = m).symm)
    exact (h1 hg).symm.trans (h2 hg')
  · refine eq_top_iff.2 fun g _ => ?_
    refine (Submodule.span_le.2 ?_ : Submodule.span (ZMod 2) _ ≤ _)
      (EmbeddedCobEll.mem_span_homMk g)
    rintro _ ⟨S, rfl⟩
    obtain ⟨n, hn⟩ := exists_degree_eq S
    exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨S, hn, rfl⟩)

/-! ### Morphisms of degree zero and others -/

/-- The identity of the empty curve has degree zero only between equal shifts. -/
theorem id_mem_hom_iff (n₁ n₂ : ℤ) :
    𝟙 emptyCurve ∈ EmbeddedShiftedEll.Hom (emptyCurve, n₁) (emptyCurve, n₂) ↔ n₁ = n₂ := by
  have h := id_emptyCurve_ne_zero
  rw [← EmbeddedCobEll.homMk_id] at h ⊢
  rw [homMk_mem_hom_iff h, degree_eq_zero_iff, DecoratedCobordism.degree_id, eq_comm, sub_eq_zero,
    Int.cast_inj]

/-- The sphere with three dots has degree minus four: it is a morphism of the graded category
exactly from a shift to the shift that is larger by four. -/
theorem homMk_dottedSphere_mem_hom_iff {D : Set (ℂ × ℝ)} (hD : D.Finite) (h : D ⊆ roundSphere)
    (h3 : D.ncard = 3) (n₁ n₂ : ℤ) :
    EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve) (dottedSphere D hD h) ∈
      EmbeddedShiftedEll.Hom (emptyCurve, n₁) (emptyCurve, n₂) ↔ n₂ = n₁ + 4 := by
  have h0 : EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
      (dottedSphere D hD h) ≠ 0 := by
    obtain ⟨ε, hε⟩ := exists_value
    intro h0
    have h1 := (hε _).symm.trans (congrArg ε h0)
    rw [map_zero] at h1
    have h2 : closedValue roundSphere D = 0 := h1
    rw [closedValue_roundSphere D h, h3, closedFactor, if_pos (by decide)] at h2
    exact pow_ne_zero _ Polynomial.X_ne_zero h2
  rw [homMk_mem_hom_iff h0, degree_dottedSphere, h3]
  constructor
  · intro h
    have : (n₂ : ℚ) = n₁ + 4 := by
      push_cast at h
      linarith
    exact_mod_cast this
  · rintro rfl
    push_cast
    ring

/-! ### The degree shift functors -/

/-- Only the difference of the two shifts matters for the morphisms. -/
theorem hom_add (O O' : EmbeddedCobEll P) (m n₁ n₂ : ℤ) :
    EmbeddedShiftedEll.Hom (O, m + n₁) (O', m + n₂) = EmbeddedShiftedEll.Hom (O, n₁) (O', n₂) := by
  have h : ∀ S : DecoratedCobordism P O.curve O'.curve,
      S.degree (m + n₁) (m + n₂) = S.degree n₁ n₂ := fun S => by
    simp only [DecoratedCobordism.degree]
    push_cast
    ring
  simp only [EmbeddedShiftedEll.Hom, h]

/-- The functor `{m}`, which adds `m` to the shift of a curve and keeps the morphisms. -/
def degreeShift (P : Set ℂ) (m : ℤ) : EmbeddedShiftedEll P ⥤ EmbeddedShiftedEll P where
  obj X := ((X.1, m + X.2) : EmbeddedShiftedEll.Obj P)
  map {X Y} f := ⟨f.1, (hom_add X.1 Y.1 m X.2 Y.2).ge f.2⟩

/-- **The degree shift functors** are equivalences of categories. -/
theorem isEquivalence_degreeShift (m : ℤ) : (degreeShift P m).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (Subtype.mk.inj h)⟩
  full := ⟨fun {X Y} f => ⟨⟨f.1, (hom_add X.1 Y.1 m X.2 Y.2).le f.2⟩, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨((Y.1, Y.2 - m) : EmbeddedShiftedEll.Obj P),
    ⟨eqToIso (Prod.ext rfl (add_sub_cancel m Y.2))⟩⟩⟩

/-! ### Delooping -/

/-- The curve `O` with the shift `n`. -/
def shifted (O : EmbeddedCobEll P) (n : ℤ) : EmbeddedShiftedEll P :=
  ((O, n) : EmbeddedShiftedEll.Obj P)

/-- A decorated cobordism of degree zero as a morphism of the graded category. -/
noncomputable def homMk {n₁ n₂ : ℤ} (S : DecoratedCobordism P O.curve O'.curve)
    (h : S.degree n₁ n₂ = 0) : shifted O n₁ ⟶ shifted O' n₂ :=
  ⟨EmbeddedCobEll.homMk S, Submodule.subset_span ⟨S, h, rfl⟩⟩

/-- A dot lowers the degrees of the cap and of the cup by two. -/
theorem degree_dottedCap (n₁ n₂ : ℤ) : dottedCap.degree n₁ n₂ = -1 + n₂ - n₁ ∧
    dottedCup.degree n₁ n₂ = -1 + n₂ - n₁ := by
  have h1 := degree_cap n₁ n₂
  have h2 := degree_cup n₁ n₂
  have h3 : cap.dots = ∅ ∧ cup.dots = ∅ := ⟨rfl, rfl⟩
  have h4 : dottedCap.dots.ncard = 1 ∧ dottedCup.dots.ncard = 1 :=
    ⟨ncard_singleton _, ncard_singleton _⟩
  have h5 : dottedCap.eulerMeasure = cap.eulerMeasure ∧ dottedCup.eulerMeasure = cup.eulerMeasure :=
    ⟨rfl, rfl⟩
  simp only [DecoratedCobordism.degree, h3, h4, h5, ncard_empty] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  constructor <;> linarith

/-- **Delooping.**  The circle with the shift `m` is the direct sum of two empty curves with the
shifts `m - 1` and `m + 1`. -/
noncomputable def deloop (m : ℤ) :
    Limits.BinaryBicone (shifted emptyCurve (m - 1)) (shifted emptyCurve (m + 1)) where
  pt := shifted loopCurve m
  fst := homMk cap (by rw [degree_cap]; push_cast; ring)
  snd := homMk dottedCap (by rw [(degree_dottedCap _ _).1]; push_cast; ring)
  inl := homMk dottedCup (by rw [(degree_dottedCap _ _).2]; push_cast; ring)
  inr := homMk cup (by rw [degree_cup]; push_cast; ring)
  inl_fst := Subtype.ext homMk_cup_cap_dot.1
  inl_snd := Subtype.ext homMk_cup_cap_dots
  inr_fst := Subtype.ext homMk_cup_cap
  inr_snd := Subtype.ext homMk_cup_cap_dot.2

/-- The circle with the shift `m` is a direct sum. -/
noncomputable def isBilimitDeloop (m : ℤ) : (deloop m).IsBilimit :=
  Limits.isBinaryBilimitOfTotal (deloop m) (Subtype.ext homMk_cap_cup)

/-- **Delooping.**  In the graded category the circle with the shift `m` is a direct sum of the
empty curves with the shifts `m - 1` and `m + 1`. -/
theorem exists_isBilimit_loopCurve (m : ℤ) :
    ∃ b : Limits.BinaryBicone (shifted emptyCurve (m - 1)) (shifted emptyCurve (m + 1)),
      b.pt = shifted loopCurve m ∧ Nonempty b.IsBilimit :=
  ⟨deloop m, rfl, ⟨isBilimitDeloop m⟩⟩

/-! ### Restrictions -/

variable {k : ℕ} {F : EmbeddedCobEll P ⥤ CobEll k} {G G' : EmbeddedShiftedEll P ⥤ ShiftedEll k}

/-- A functor has at most one restriction. -/
theorem isRestriction_unique (h : IsRestriction F G) (h' : IsRestriction F G') : G = G' := by
  have hc := h.1.trans h'.1.symm
  have ho : G.obj = G'.obj := funext fun X =>
    Prod.ext (congrArg smoothing (Functor.congr_obj hc X)) ((h.2 X).trans (h'.2 X).symm)
  obtain ⟨o, m, _, _⟩ := G
  obtain ⟨o', m', _, _⟩ := G'
  obtain rfl : o = o' := ho
  congr
  funext X Y f
  exact (ShiftedEll.forget k).map_injective (by simpa using Functor.congr_hom hc f)

/-- A functor has a restriction exactly if it takes morphisms of degree zero to morphisms of degree
zero between the same shifts. -/
theorem exists_isRestriction_iff : (∃ G, IsRestriction F G) ↔
    ∀ (X Y : EmbeddedShiftedEll P) (f : X ⟶ Y), F.map f.1 ∈
      CobEll.homogeneous (smoothing (F.obj X.1)) (smoothing (F.obj Y.1)) (X.2 - Y.2) := by
  constructor
  · rintro ⟨G, h, h'⟩ X Y f
    have ho : G.obj = fun X => (smoothing (F.obj X.1), X.2) := funext fun X =>
      Prod.ext (congrArg smoothing (Functor.congr_obj h X)) (h' X)
    obtain ⟨o, m, _, _⟩ := G
    obtain rfl : o = _ := ho
    have h1 : (m f).1 = F.map f.1 :=
      (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _))
    exact h1 ▸ (m f).2
  · intro h
    exact ⟨{ obj := fun X => (smoothing (F.obj X.1), X.2)
             map := fun {X Y} f => ⟨F.map f.1, h X Y f⟩
             map_id := fun X => Subtype.ext (F.map_id X.1)
             map_comp := fun f g => Subtype.ext (F.map_comp f.1 g.1) }, rfl, fun _ => rfl⟩

/-- **Example.**  Let the points `p i` be numbered counterclockwise along the circle.  There is a
functor that forgets the embedding and has a restriction, which takes a curve with the shift `n` to
a smoothing with the shift `n` that records the curve. -/
theorem exists_forgetsEmbedding_isRestriction {k : ℕ} {p : Fin k → ℂ} (hp : Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) :
    ∃ (F : EmbeddedCobEll (range p) ⥤ CobEll k) (G : EmbeddedShiftedEll (range p) ⥤ ShiftedEll k),
      ForgetsEmbedding p F ∧ IsRestriction F G ∧ ∀ (O : EmbeddedCobEll (range p)) (n : ℤ),
        (G.obj ((O, n) : EmbeddedShiftedEll.Obj (range p))).shift = n ∧
          ∃ γ, RecordsCurve p O.curve
            (G.obj ((O, n) : EmbeddedShiftedEll.Obj (range p))).smoothing γ := by
  obtain ⟨F, hF, _⟩ := exists_forgetsEmbedding_linear hp h
  have := hF.1
  have hd := hF.keepsDegree hp
  refine ⟨F, hd.restrict, hF, hd.isRestriction, fun O n => ⟨rfl, ?_⟩⟩
  obtain ⟨-, γ, hγ, -⟩ := hF
  exact ⟨γ O, hγ O⟩

/-- A constant functor has no restriction: it takes the zero morphism from a curve to the same curve
with another shift to an identity, which does not have degree zero between different shifts. -/
theorem not_exists_isRestriction_const : ¬ ∃ G, IsRestriction
    ((Functor.const (EmbeddedCobEll ∅)).obj (CobEll.of (Smoothing.circles 0))) G := by
  rw [exists_isRestriction_iff]
  intro h
  have h1 := h (emptyCurve, 0) (emptyCurve, 1) ⟨0, zero_mem _⟩
  have h2 := (StatementNotions.WehrliGrading.iSupIndep_homogeneous (Smoothing.circles 0)
    (Smoothing.circles 0)).pairwiseDisjoint (show (0 : ℤ) ≠ 0 - 1 by norm_num)
  have h3 : 𝟙 (CobEll.of (Smoothing.circles 0)) = 0 :=
    Submodule.disjoint_def.1 h2 _ (CobEll.id_mem_homogeneous _) h1
  refine KhovanovB.Wehrli.BracketTests.t_ne_zero.1 ?_
  rw [← Category.comp_id KhovanovB.Wehrli.BracketTests.t, h3, Limits.comp_zero]

end ComparisonTheorems.WehrliEmbedded.GradedSanity
