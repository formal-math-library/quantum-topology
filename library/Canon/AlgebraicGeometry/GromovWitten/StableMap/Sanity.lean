/-
Tests for stable maps to the complex projective line.
-/
import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.FurtherNotions.StableMap.ConstantMap
import Canon.Lemmas.FurtherNotions.StableMap.ContractedCurve
import Canon.Lemmas.FurtherNotions.StableMap.DegreeZero
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverStableFamily
import Canon.Lemmas.FurtherNotions.StableMap.Line
import Canon.Lemmas.FurtherNotions.StableMap.LineContraction
import Canon.Lemmas.FurtherNotions.StableMap.ThreeLines
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Tests for stable maps to the projective line

Isomorphisms onto the line are stable, and so are the maps of positive degree from smooth projective
curves. A double cover `w² = b(x)` of the line is stable if and only if it is ramified and its
branch points are at most double. So lines that meet in one or more points are stable, and a
cuspidal cubic is not; neither is a curve with three lines through a point. From two lines that meet
in three points every map is stable, even a constant one. If they meet in one or two points, a map
that is constant on one of them is not stable, and neither is a constant map of one line. The
inclusion of the affine line and that of a double point are not stable.

A family over a point is a stable map, and families have inverse images. A family of double covers
is one of stable maps if and only if its members are, as in the Legendre family of cubics. Families
fail for want of properness, of flatness, of a base of finite type, or because the map is not one
over `ℂ`.
-/

namespace FurtherNotions.StableMapSanity

open CategoryTheory AlgebraicGeometry Limits Polynomial StatementNotions.GromovWitten StableMap

/-- An isomorphism onto the projective line is stable of genus zero and degree one. -/
theorem isStableMap_of_isIso {C : Scheme.{0}} (φ : C ⟶ (projectiveLine ℂ).left) [IsIso φ] :
    IsStableMap φ 0 1 :=
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  ⟨inferInstance, connectedSpace_of_isIso φ, hasAxesChart_of_isIso φ, finrank_cohomology_of_isIso φ,
    fun η _ => congrFun (Scheme.Hom.finrank_eq_one_of_isIso φ) η, finite_automorphisms_of_mono φ⟩

/-- A map of positive degree from a smooth projective connected curve is stable. -/
theorem isStableMap_of_isSmoothProjectiveCurve {C : Scheme.{0}} (φ : C ⟶ (projectiveLine ℂ).left)
    [IsSmoothProjectiveCurve (φ ≫ (projectiveLine ℂ).hom)] {g d : ℕ}
    (hg : ∀ [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)],
      Module.finrank ℂ (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
        (SheafOfModules.unit C.ringCatSheaf) 1) = g)
    {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ) (hd : φ.finrank η = d)
    (hpos : 0 < d) : IsStableMap φ g d :=
  isStableMap_of_smooth φ hg hη hd hpos

/-- The double cover `w² = b(x)` of the projective line that a polynomial `b` of degree at most
`2 m` gives is a stable map if and only if `m` is positive and no zero of `b`, among them infinity,
has a multiplicity above two. Its genus is then `m - 1` and its degree is two. -/
theorem isStableMap_doubleCover_iff {m : ℕ} {b : ℂ[X]} (hb : b.natDegree ≤ 2 * m) {g d : ℕ} :
    IsStableMap (doubleCover ℂ hb).toLine g d ↔ 0 < m ∧ (∀ a, ¬(X - C a) ^ 3 ∣ b) ∧
      2 * m ≤ b.natDegree + 2 ∧ g = m - 1 ∧ d = 2 :=
  FurtherNotions.StableMap.isStableMap_doubleCover_iff hb

/-- The conic `w² = x² + a` as a double cover of the line. -/
noncomputable abbrev conic (a : ℂ) : LineGluing ℂ :=
  doubleCover ℂ (m := 1) (b := X ^ 2 + C a) natDegree_X_pow_add_C.le

/-- A conic is a stable map of genus zero and degree two. For `a = 0` it is a pair of lines that
meet in a point. -/
theorem isStableMap_conic (a : ℂ) : IsStableMap (conic a).toLine 0 2 :=
  (isStableMap_doubleCover_iff _).2 ⟨one_pos, fun c h => by
    simpa using natDegree_le_of_dvd h (X_pow_add_C_ne_zero two_pos a), by simp, rfl, rfl⟩

/-- The lines `w = x` and `w = -x`, which meet over zero and infinity, as a double cover. -/
noncomputable abbrev twoLines : LineGluing ℂ :=
  doubleCover ℂ (m := 2) (b := (X ^ 2 : ℂ[X])) (by simp)

/-- Two lines that meet in two points are a stable map of genus one and degree two. -/
theorem isStableMap_twoLines : IsStableMap twoLines.toLine 1 2 :=
  (isStableMap_doubleCover_iff _).2 ⟨two_pos, fun c h => by
    simpa using natDegree_le_of_dvd h (pow_ne_zero 2 X_ne_zero), by simp, rfl, rfl⟩

/-- The cuspidal cubic `w² = x³` as a double cover of the line. -/
noncomputable abbrev cuspidalCubic : LineGluing ℂ :=
  doubleCover ℂ (m := 2) (b := (X ^ 3 : ℂ[X])) (by simp)

/-- A cuspidal cubic is not the domain of a stable map. -/
theorem not_isStableMap_cuspidalCubic {φ : cuspidalCubic.glued ⟶ (projectiveLine ℂ).left}
    (hφ : φ ≫ (projectiveLine ℂ).hom = cuspidalCubic.toLine ≫ (projectiveLine ℂ).hom) (g d : ℕ) :
    ¬ IsStableMap φ g d := fun h =>
  ((hasAxesChart_doubleCover_iff _).1 (hφ ▸ h.exists_etale)).1 0 (by simp)

/-- A curve with three lines through a point is not the domain of a stable map: only two branches
meet at a node. -/
theorem not_isStableMap_of_threeLines {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left}
    (i : Spec (CommRingCat.of ThreeLines) ⟶ C) [IsOpenImmersion i]
    (hi : i ≫ φ ≫ (projectiveLine ℂ).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ThreeLines))) (g d : ℕ) :
    ¬ IsStableMap φ g d := fun h =>
  not_hasAxesChart_threeLines
    (x := ⟨RingHom.ker (threeLinesPoint (0 : ℂ) 0 (by simp)), RingHom.ker_isPrime _⟩)
    (fun i => (threeLinesPoint_mk _ i).trans (by fin_cases i <;> rfl))
    (hi ▸ HasAxesChart.comap i (h.exists_etale _))

/-- The lines `w = x² - x` and `w = x - x²`, which meet over zero, one and infinity, as a double
cover. -/
noncomputable abbrev threePoints : LineGluing ℂ :=
  doubleCover ℂ (m := 3) (b := ((X ^ 2 - X) ^ 2 : ℂ[X])) (by compute_degree!)

/-- Two lines that meet in three points have only finitely many automorphisms, so that every map
from them is stable, whether or not it is constant on one of them. -/
theorem isStableMap_threePoints {φ : threePoints.glued ⟶ (projectiveLine ℂ).left}
    (hφ : φ ≫ (projectiveLine ℂ).hom = threePoints.toLine ≫ (projectiveLine ℂ).hom) {d : ℕ}
    (hd : ∀ η : (projectiveLine ℂ).left, IsGenericPoint η Set.univ → φ.finrank η = d) :
    IsStableMap φ 2 d := by
  have h : (X ^ 2 - X : ℂ[X]).natDegree = 2 := by compute_degree!
  exact h ▸ isStableMap_of_lines _ (by rw [h]) separable_sq_sub dvd_rfl hφ hd

/-- A constant map from two lines that meet in three points is stable. -/
theorem isStableMap_constant_threePoints {y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left}
    (hy : y ≫ (projectiveLine ℂ).hom = 𝟙 _) :
    IsStableMap ((threePoints.toLine ≫ (projectiveLine ℂ).hom) ≫ y) 2 0 :=
  isStableMap_threePoints (by rw [Category.assoc, hy, Category.comp_id]) fun _ hη =>
    finrank_constant hη hy _

/-- A map from the lines `w = x` and `w = -x` that is constant on the second one is not stable, if
the lines meet over zero alone or over zero and infinity: a contracted line needs three special
points. -/
theorem not_isStableMap_of_secondLine {m : ℕ} (hm : m = 1 ∨ m = 2)
    (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * m)
    {φ : (doubleCover ℂ hb).glued ⟶ (projectiveLine ℂ).left}
    {y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left}
    (hφ : secondLine hb ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ y) (g d : ℕ) :
    ¬ IsStableMap φ g d := fun h =>
  have := Scheme.Modules.isSeparated_of_spec (projectiveLine ℂ).hom
  (infinite_automorphisms_lines hb hm hφ).not_finite h.finite_automorphisms

/-- The contraction of one of two lines that meet in a point is not stable, although it has degree
one on the other line. -/
theorem exists_contraction_not_isStableMap (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * 1) :
    ∃ φ : (doubleCover ℂ hb).glued ⟶ (projectiveLine ℂ).left,
      firstLine hb ≫ φ = firstLine hb ≫ (doubleCover ℂ hb).toLine ∧ ∀ g d, ¬ IsStableMap φ g d :=
  have ⟨φ, _, h₁, h₂⟩ := exists_contraction hb
  ⟨φ, h₁, not_isStableMap_of_secondLine (.inl rfl) hb h₂⟩

/-- The genus and the degree of a stable map are determined by the map. -/
theorem genus_degree_unique {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {g d g' d' : ℕ}
    (h : IsStableMap φ g d) (h' : IsStableMap φ g' d') : g = g' ∧ d = d' := by
  let : HasDerivedCategory.{1} C.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  exact ⟨h.genus.symm.trans h'.genus, (h.degree η hη).symm.trans (h'.degree η hη)⟩

/-- A stable map has degree zero if and only if it is constant. -/
theorem degree_eq_zero_iff_constant {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}
    (h : IsStableMap φ g d) : d = 0 ↔ ∃ y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left,
      y ≫ (projectiveLine ℂ).hom = 𝟙 _ ∧ φ = (φ ≫ (projectiveLine ℂ).hom) ≫ y :=
  degree_eq_zero_iff h

/-- For a stable map of positive degree the first cohomology of the pull back of `O(-1)` has
dimension `g + d - 1`. -/
theorem finrank_cohomology_tautological {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}
    (h : IsStableMap φ g d) (hd : 0 < d) [HasDerivedCategory.{1} C.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] :
    Module.finrank ℂ (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
      (GromovWitten.pullbackTautologicalLine φ) 1) = g + d - 1 := by
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  have := h.isProper
  have := h.isReduced
  have := h.connectedSpace
  exact (GromovWitten.cohomology_pullbackTautologicalLine φ h.topologicalKrullDim_le hη
    (h.degree η hη) hd h.genus).2.2

/-- A constant map from the projective line is not stable. -/
theorem not_isStableMap_constant (y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left)
    (g d : ℕ) : ¬ IsStableMap ((projectiveLine ℂ).hom ≫ y) g d :=
  FurtherNotions.StableMap.not_isStableMap_constant y g d

/-- The inclusion of the affine line is not stable, as the line is not proper. -/
theorem not_isStableMap_chart (g d : ℕ) :
    ¬ IsStableMap (projectiveLine.chart ℂ 0) g d := fun h => by
  have hp := h.isProper
  rw [projectiveLine.chart_hom] at hp
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)))) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨hp, inferInstance⟩
  have hf : (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)).Finite := (IsFinite.SpecMap_iff _).1 this
  have : Module.Finite ℂ (MvPolynomial (Fin 1) ℂ) := RingHom.finite_algebraMap.1 hf
  exact (MvPolynomial.transcendental_X ℂ (0 : Fin 1)) (Algebra.IsAlgebraic.isAlgebraic _)

/-- The inclusion of a double point is not stable, as a nodal curve is reduced. -/
theorem not_isStableMap_doublePoint (g d : ℕ) :
    ¬ IsStableMap (Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℂ) fun _ : Fin 1 => (DualNumber.eps : DualNumber ℂ)).toRingHom) ≫
        projectiveLine.chart ℂ 0) g d := fun h => by
  have := h.isReduced
  have : IsReduced (DualNumber ℂ) := (affine_isReduced_iff _).1 this
  have := IsReduced.eq_zero (DualNumber.eps : DualNumber ℂ) ⟨2, by simp [pow_two]⟩
  simpa using congrArg TrivSqZeroExt.snd this

/-- The domain of a stable map is not empty. -/
theorem not_isStableMap_empty (g d : ℕ) :
    ¬ IsStableMap (Scheme.emptyTo (projectiveLine ℂ).left) g d := fun h =>
  have := h.connectedSpace
  isEmptyElim (Classical.arbitrary (∅ : Scheme.{0}))

/-- A family over a point is a stable map. -/
theorem isStableFamily_iff_isStableMap {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left}
    {g d : ℕ} :
    IsStableFamily (A := ℂ) (φ ≫ (projectiveLine ℂ).hom) φ g d ↔ IsStableMap φ g d :=
  FurtherNotions.StableMap.isStableFamily_iff_isStableMap

/-- The inverse image of a family of stable maps along a map of bases of finite type is a family of
stable maps. -/
theorem isStableFamily_baseChange {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
    {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} (h : IsStableFamily π f g d) (a : A →ₐ[ℂ] B) :
    IsStableFamily (pullback.snd π (Spec.map (CommRingCat.ofHom (a : A →+* B))))
      (pullback.fst _ _ ≫ f) g d :=
  FurtherNotions.StableMap.isStableFamily_baseChange h a (IsPullback.of_hasPullback _ _)

/-- A family of double covers of the line is a family of stable maps if and only if its members are
stable maps. -/
theorem isStableFamily_doubleCover_iff {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {m : ℕ} {b : A[X]} (hb : b.natDegree ≤ 2 * m) {g d : ℕ} :
    IsStableFamily (doubleCoverBase ℂ hb) (doubleCover ℂ hb).toLine g d ↔ ∀ p : A →ₐ[ℂ] ℂ,
      0 < m ∧ (∀ a, ¬(X - C a) ^ 3 ∣ b.map (p : A →+* ℂ)) ∧
        2 * m ≤ (b.map (p : A →+* ℂ)).natDegree + 2 ∧ g = m - 1 ∧ d = 2 :=
  StableMap.isStableFamily_doubleCover_iff hb

/-- The Legendre family `w² = x (x - 1) (x - t)` over the line with coordinate `t`. -/
noncomputable abbrev legendre : ℂ[X][X] := X * (X - 1) * (X - C X)

theorem natDegree_legendre_le : legendre.natDegree ≤ 2 * 2 := by
  unfold legendre
  compute_degree!

/-- The Legendre family is a family of stable maps of genus one and degree two. Two of the cubics in
it have a node. -/
theorem isStableFamily_legendre : IsStableFamily (doubleCoverBase ℂ natDegree_legendre_le)
    (doubleCover ℂ natDegree_legendre_le).toLine 1 2 := by
  refine (isStableFamily_doubleCover_iff _).2 fun p => ?_
  have hp : legendre.map (p : ℂ[X] →+* ℂ) = X * (X - 1) * (X - C (p X)) := by simp
  have h3 : (X * (X - 1) * (X - C (p X)) : ℂ[X]).natDegree = 3 := by compute_degree!
  rw [hp]
  refine ⟨two_pos, fun a ha => ?_, by lia, rfl, rfl⟩
  have h := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C a).pow 3) (by monicity!) ha
    (by simp [h3])
  have h0 : a = 0 := by simpa using (congrArg (eval 0) h).symm
  have h1 := congrArg (eval 1) h
  simp [h0] at h1

/-- The line over the disjoint union of the affine line and its generic point is not a family of
stable maps, as it is not proper. -/
theorem not_isStableFamily_genericPoint (g d : ℕ) :
    ¬ IsStableFamily (pullback.snd (projectiveLine ℂ).hom (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (ℂ[X] × RatFunc ℂ)))) ≫ Spec.map (CommRingCat.ofHom
        (algebraMap ℂ[X] (ℂ[X] × RatFunc ℂ)))) (pullback.fst _ _) g d := fun h => by
  let B := ℂ[X] × RatFunc ℂ
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
  let q : pullback (projectiveLine ℂ).hom b ⟶ _ := pullback.snd _ _
  let σ : Spec (CommRingCat.of B) ⟶ pullback (projectiveLine ℂ).hom b :=
    pullback.lift (b ≫ projectiveLine.chartPoint ℂ 0 0) (𝟙 _) (by
      rw [Category.assoc, projectiveLine.chartPoint_hom, Category.comp_id, Category.id_comp])
  have hσ : σ ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsProper (σ ≫ q) := hσ ▸ inferInstance
  have : IsProper σ := .of_comp σ q
  have := h.isProper
  have hp : IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] B))) := by
    rw [← Category.id_comp (Spec.map _), ← hσ, Category.assoc]
    infer_instance
  have hf : (algebraMap ℂ[X] B).Finite :=
    (IsFinite.SpecMap_iff _).1 (IsFinite.iff_isProper_and_isAffineHom.2 ⟨hp, inferInstance⟩)
  have : Module.Finite ℂ[X] B := RingHom.finite_algebraMap.1 hf
  have : Module.Finite ℂ[X] (RatFunc ℂ) :=
    .of_surjective (LinearMap.snd ℂ[X] ℂ[X] (RatFunc ℂ)) Prod.snd_surjective
  exact Polynomial.not_isField ℂ (isField_of_isIntegral_of_isField
    (RatFunc.algebraMap_injective ℂ) (Field.toIsField (RatFunc ℂ)))

/-- The line over the reduced point of a double point is not a family of stable maps over the
double point, as it is not flat. -/
theorem not_isStableFamily_reducedPoint (g d : ℕ) :
    ¬ IsStableFamily (A := DualNumber ℂ) ((projectiveLine ℂ).hom ≫ Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) (𝟙 _) g d := fun h => by
  have := h.flat
  let r : DualNumber ℂ →+* MvPolynomial (Fin 1) ℂ :=
    (algebraMap ℂ _).comp (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
  have hr : Flat (Spec.map (CommRingCat.ofHom r)) := by
    have : Spec.map (CommRingCat.ofHom r) = projectiveLine.chart ℂ 0 ≫ (projectiveLine ℂ).hom ≫
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) := by
      rw [← Category.assoc, projectiveLine.chart_hom, ← Spec.map_comp]
      rfl
    rw [this]
    infer_instance
  let := r.toAlgebra
  have : Module.Flat (DualNumber ℂ) (MvPolynomial (Fin 1) ℂ) := Flat.SpecMap_iff.1 hr
  have h0 (c : DualNumber ℂ) (hc : c.fst = 0) (m : MvPolynomial (Fin 1) ℂ) : c • m = 0 := by
    rw [Algebra.smul_def]
    change algebraMap ℂ _ c.fst * m = 0
    rw [hc, map_zero, zero_mul]
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (ι := Fin 1)
    (f := fun _ => (DualNumber.eps : DualNumber ℂ)) (x := fun _ => (1 : MvPolynomial (Fin 1) ℂ))
    (Finset.sum_eq_zero fun i _ => h0 _ DualNumber.fst_eps _)
  refine one_ne_zero ((h1 0).trans (Finset.sum_eq_zero fun j _ => h0 _ ?_ _))
  have := h2 j
  simpa using congrArg TrivSqZeroExt.snd this

/-- The line is not a family of stable maps over the complex numbers once its structure map is
followed by complex conjugation: the map to the projective line is one over `ℂ`. -/
theorem not_isStableFamily_conj (g d : ℕ) :
    ¬ IsStableFamily (A := ℂ) ((projectiveLine ℂ).hom ≫ Spec.map (CommRingCat.ofHom
      (starRingEnd ℂ))) (𝟙 _) g d := fun h => by
  have h1 := congrArg (projectiveLine.chartPoint ℂ 0 0 ≫ ·) h.comp_hom
  simp only [Category.id_comp, ← Category.assoc, projectiveLine.chartPoint_hom] at h1
  rw [← Spec.map_comp, ← Spec.map_id] at h1
  have h2 := ConcreteCategory.congr_hom (Spec.map_injective h1) Complex.I
  have h3 : Complex.I = star Complex.I := h2
  simp [Complex.ext_iff] at h3
  norm_num at h3

/-- The base of a family of stable maps is of finite type: the empty scheme, which has no fibres
over the points of `ℂ`, is no family over the spectrum of the field of rational functions. -/
theorem not_isStableFamily_ratFunc {C : Scheme.{0}} (π : C ⟶ Spec (CommRingCat.of (RatFunc ℂ)))
    (f : C ⟶ (projectiveLine ℂ).left) (g d : ℕ) : ¬ IsStableFamily π f g d := fun h => by
  have := h.finiteType
  have : Module.Finite ℂ (RatFunc ℂ) := finite_of_finite_type_of_isJacobsonRing ℂ (RatFunc ℂ)
  exact RatFunc.transcendental_X (K := ℂ) (Algebra.IsAlgebraic.isAlgebraic _)

end FurtherNotions.StableMapSanity
