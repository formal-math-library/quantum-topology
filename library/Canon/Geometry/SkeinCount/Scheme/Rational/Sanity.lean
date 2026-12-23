/-
Tests for rational weights.
-/
import Canon.Geometry.SkeinCount.Scheme.Rational
import Canon.Geometry.SkeinCount.Scheme.Sanity
import Canon.Geometry.SkeinCount.Scheme.Witnesses.RationalCount
import Canon.Lemmas.SkeinCount.Hyperbolic.Sign

/-!
# Tests for rational weights

* The completed skein maps to the one with rational coefficients, and there half the empty link is a
  class which does not come from it.
* Integral weights are adequate if and only if they are so as rational ones, and their count is the
  same.
* A scheme with a single curve is adequate with the weight one half.  Weights must be locally
  constant, and a crossing may have the same weight as its smoothing.
* The count is unique, and does not depend on the regular parameter.
-/

namespace SkeinsOnBranes.RationalTest

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

section Skein

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A series as one with rational coefficients. -/
def series : SeriesSpace IM M →+ RationalSeries IM M where
  toFun f := HahnSeries.ofSuppBddBelow (fun n => rationalLinks (f.coeff n))
    (f.2.elim fun n₀ h => ⟨n₀, fun n hn => not_lt.1 fun h' => hn
      ((congrArg rationalLinks (h n h')).trans (map_zero _))⟩)
  map_zero' := HahnSeries.ext (funext fun _ => map_zero rationalLinks)
  map_add' f g := HahnSeries.ext (funext fun n => map_add rationalLinks (f.coeff n) (g.coeff n))

theorem coeff_series (f : SeriesSpace IM M) (n : ℤ) :
    (series f).coeff n = rationalLinks (f.coeff n) :=
  rfl

variable [IsManifold IM ∞ M] (o : Manifold.Orientation IM M)

/-- The completed skein maps to the one with rational coefficients. -/
def skein : CompletedSkein o →+ RationalSkein o :=
  QuotientAddGroup.lift (relationClosure o).toAddSubgroup
    ((RationalSkein.mk o).toAddMonoidHom.comp series) fun f hf =>
      (Submodule.Quotient.mk_eq_zero _).2 fun _ => ⟨1, one_ne_zero, f, hf, fun _ _ => one_smul _ _⟩

theorem skein_mk (f : SeriesSpace IM M) :
    skein o (CompletedSkein.mk o f) = RationalSkein.mk o (series f) :=
  rfl

/-- The coefficient of the empty link in one degree, with all framing variables set to one. -/
def emptyValue (n : ℤ) : RationalSeries IM M →+ ℚ where
  toFun f := AddMonoidAlgebra.lift ℚ ℚ (ConnectedComponents M →₀ ℤ) 1
    (f.coeff n (SeriesTest.emptyLink IM M))
  map_zero' := map_zero _
  map_add' f g := map_add (AddMonoidAlgebra.lift ℚ ℚ (ConnectedComponents M →₀ ℤ) 1)
    (f.coeff n (SeriesTest.emptyLink IM M)) (g.coeff n (SeriesTest.emptyLink IM M))

omit [IsManifold IM ∞ M] in
/-- The coefficient of the empty link in a series with integral coefficients is an integer. -/
theorem emptyValue_series (f : SeriesSpace IM M) (n : ℤ) : emptyValue n (series f) =
    SeriesTest.evalSigns 1 (f.coeff n (SeriesTest.emptyLink IM M)) := by
  have h : (AddMonoidAlgebra.lift ℚ ℚ (ConnectedComponents M →₀ ℤ) 1).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom (ConnectedComponents M →₀ ℤ) (Int.castRingHom ℚ)) =
        (Int.castRingHom ℚ).comp (SeriesTest.evalSigns 1) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun v => ?_
    · simp [SeriesTest.evalSigns]
    · simp [SeriesTest.evalSigns]
  exact DFunLike.congr_fun h _

/-- It vanishes on the series which are zero in the completed skein. -/
theorem emptyValue_eq_zero {f : RationalSeries IM M} (hf : RationalSkein.mk o f = 0) (n : ℤ) :
    emptyValue n f = 0 := by
  obtain ⟨k, hk, g, hg, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 hf (n + 1)
  have h1 : k • emptyValue n f = emptyValue n (series g) := by
    rw [← map_zsmul]
    exact congrArg (fun y => AddMonoidAlgebra.lift ℚ ℚ (ConnectedComponents M →₀ ℤ) 1
      (y (SeriesTest.emptyLink IM M))) (h n (by omega))
  have h2 : SeriesTest.evalSigns 1 (g.coeff n (SeriesTest.emptyLink IM M)) = 0 :=
    SeriesSpace.value_eq_zero (ev := SeriesTest.evalSigns 1)
      (φ := (SeriesTest.evalSigns 1).toAddMonoidHom.comp
        (Finsupp.applyAddHom (SeriesTest.emptyLink IM M))) (fun p y => map_mul (SeriesTest.evalSigns 1) p _)
      (SeriesTest.evalSigns_relators o 1) ((Submodule.Quotient.mk_eq_zero _).2 hg) n
  rw [emptyValue_series, h2, Int.cast_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_left hk

variable (IM M) in
omit [IsManifold IM ∞ M] in
/-- The series that is `r` times the empty link. -/
def emptySeries (r : ℚ) : RationalSeries IM M :=
  HahnSeries.single 0 (Finsupp.single (SeriesTest.emptyLink IM M) (.single 0 r))

omit [IsManifold IM ∞ M] in
theorem coeff_emptySeries (r : ℚ) (n : ℤ) : (emptySeries IM M r).coeff n =
    if n = 0 then Finsupp.single (SeriesTest.emptyLink IM M) (.single 0 r) else 0 := by
  split_ifs with h
  · rw [h]
    exact HahnSeries.coeff_single_same _ _
  · exact HahnSeries.coeff_single_of_ne h

omit [IsManifold IM ∞ M] in
/-- The value of the empty link in the series that is `r` times the empty link. -/
theorem emptyValue_emptySeries (r : ℚ) : emptyValue 0 (emptySeries IM M r) = r := by
  show AddMonoidAlgebra.lift ℚ ℚ (ConnectedComponents M →₀ ℤ) 1 ((emptySeries IM M r).coeff 0 _) = _
  rw [coeff_emptySeries, if_pos rfl, Finsupp.single_eq_same]
  simp

/-- The multiples of the empty link are not zero. -/
theorem mk_emptySeries_ne_zero {r : ℚ} (hr : r ≠ 0) :
    RationalSkein.mk o (emptySeries IM M r) ≠ 0 := fun h =>
  hr ((emptyValue_emptySeries r).symm.trans (emptyValue_eq_zero o h 0))

/-- **Half the empty link** is a class with rational coefficients which does not come from the
completed skein; its double is the empty link. -/
theorem half_emptyLink : RationalSkein.mk o (emptySeries IM M (1 / 2)) ∉ range (skein o) ∧
    2 • RationalSkein.mk o (emptySeries IM M (1 / 2)) =
      skein o (.mk o (.link (SeriesTest.emptyLink IM M))) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := (relationClosure o).mkQ_surjective x
    have h : RationalSkein.mk o (series g - emptySeries IM M (1 / 2)) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.2 hx)
    have h1 := emptyValue_eq_zero o h 0
    rw [map_sub, emptyValue_series, emptyValue_emptySeries, sub_eq_zero] at h1
    have h3 : (2 * SeriesTest.evalSigns 1 (g.coeff 0 (SeriesTest.emptyLink IM M)) : ℤ) = 1 := by
      exact_mod_cast (by rw [h1]; norm_num : (2 * (SeriesTest.evalSigns 1
        (g.coeff 0 (SeriesTest.emptyLink IM M)) : ℤ) : ℚ) = 1)
    omega
  · rw [skein_mk, ← map_nsmul]
    refine congrArg _ (HahnSeries.ext (funext fun n => ?_))
    show 2 • (emptySeries IM M (1 / 2)).coeff n = rationalLinks _
    rw [coeff_emptySeries, SeriesSpace.coeff_link]
    split_ifs
    · rw [Finsupp.smul_single, AddMonoidAlgebra.smul_single]
      exact Eq.trans (by norm_num) (rationalLinks_single _ 0 1).symm
    · simp

end Skein

section Space

open Skein Homfly KauffmanSphere.Unlink SeriesTest
open Manifold.Orientation (euclidean)

/-- **A sum with unbounded denominators**: the relation of the unknot and its band turned once,
taken in every degree with any rational factor, sums up to zero. -/
theorem mk_sum_of_twists (r : ℕ → ℚ) (f : RationalSeries 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n = if 0 ≤ n then
      Finsupp.single (OrientedLinkClass.mk (Function.update (flatBands 1) 0 (turnedBand (0 : Fin 1)))
          (isBandFamily_update_flatBands 1 0)) (.single 0 (r n.toNat)) -
        Finsupp.single (OrientedLinkClass.mk (flatBands 1) (isBandFamily_flatBands 1))
          (.single (.single ((0 : E3) : ConnectedComponents E3) 1) (r n.toNat))
      else 0) : RationalSkein.mk (euclidean 3) f = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 fun N => ?_
  let t (d : ℕ) : SeriesSpace 𝓘(ℝ, E3) E3 :=
    (HahnSeries.single (d : ℤ) 1 : LaurentSeries (FramingRing E3)) •
      (.link (.mk _ (isBandFamily_update_flatBands 1 0)) -
        (HahnSeries.single 0 (a 0 1) : LaurentSeries (FramingRing E3)) •
          .link (.mk _ (isBandFamily_flatBands 1)))
  have ht (d : ℕ) : series (t d) ∈ rationalClosure (euclidean 3) := fun _ =>
    ⟨1, one_ne_zero, t d, fun _ => ⟨_, Submodule.smul_mem _ _
      (Submodule.subset_span (twist_mem_relators 1 0)), fun _ _ => rfl⟩, fun _ _ => one_smul _ _⟩
  obtain ⟨k, hk, g, hg, h⟩ := Submodule.sum_mem (rationalClosure (euclidean 3))
    (fun d (_ : d ∈ Finset.range N.toNat) => Submodule.smul_mem _ (r d) (ht d)) N
  refine ⟨k, hk, g, hg, fun n hn => ?_⟩
  rw [← h n hn, hf n]
  let c : RationalSeries 𝓘(ℝ, E3) E3 →+ _ :=
    { toFun := fun f => f.coeff n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hc (d : ℕ) : c (r d • series (t d)) = r d • rationalLinks ((t d).coeff n) := rfl
  refine congrArg (k • ·) (Eq.trans ?_ (map_sum c _ _).symm)
  simp only [hc, t, SeriesSpace.coeff_single_smul, one_smul, coeff_twist]
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [if_pos h0, Finset.sum_eq_single m]
    · have h1 : rationalLinks (Finsupp.single (OrientedLinkClass.mk _
          (isBandFamily_update_flatBands 1 0)) 1) = Finsupp.single _ (.single 0 ((1 : ℤ) : ℚ)) :=
        rationalLinks_single _ 0 1
      have h2 : rationalLinks (Finsupp.single (OrientedLinkClass.mk _ (isBandFamily_flatBands 1))
          (a 0 1)) = Finsupp.single _ (.single _ ((1 : ℤ) : ℚ)) := rationalLinks_single _ _ 1
      rw [if_pos (sub_self _), map_sub, h1, h2, smul_sub, Finsupp.smul_single, Finsupp.smul_single,
        AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, Int.cast_one, smul_eq_mul,
        mul_one, Int.toNat_natCast]
    · intro d _ hd
      rw [if_neg (by omega), map_zero, smul_zero]
    · intro hm
      rw [Finset.mem_range] at hm
      omega
  · rw [if_neg h0]
    exact (Finset.sum_eq_zero fun d _ => by rw [if_neg (by omega), map_zero, smul_zero]).symm

end Space

section Scheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  (S : PerturbationScheme B.toBraneFamily A) {P : Set S.Param}

/-- **Integral schemes**: integers are adequate weights if and only if they are so as rational
numbers. -/
theorem isRationallyAdequate_intCast_iff {w : S.Param → S.Point → ℤ} :
    S.IsRationallyAdequate P (fun l c => (w l c : ℚ)) ↔ S.IsAdequate P w := by
  refine ⟨fun h => ?_, fun h => h.isRationallyAdequate_comp (by simp)⟩
  simpa using h.isAdequate_comp (φ := fun x => if x.den = 1 then x.num else 0) fun x => by
    rw [Rat.neg_den, Rat.neg_num]
    split_ifs <;> simp

/-- The count of an integral scheme is the same for the weights as rational numbers. -/
theorem isRationalCount_intCast {w : S.Param → S.Point → ℤ} {l : S.Param}
    {x : CompletedSkein B.orientation} (h : S.IsSkeinCount P w l x) :
    S.IsRationalCount P (fun l c => (w l c : ℚ)) l (skein B.orientation x) := by
  obtain ⟨hS, hl, hfin, f, ⟨link, hlink, hf⟩, rfl⟩ := h
  refine ⟨(isRationallyAdequate_intCast_iff S).2 hS, hl, hfin, series f, ⟨link, hlink, fun n => ?_⟩,
    rfl⟩
  rw [coeff_series, hf, finsum_mem_eq_finite_toFinset_sum _ (hfin (-n)),
    finsum_mem_eq_finite_toFinset_sum _ (hfin (-n)), map_sum]
  exact Finset.sum_congr rfl fun c _ => rationalLinks_single _ _ _

/-- **The count is unique**: it does not depend on the bands that frame the boundaries. -/
theorem isRationalCount_unique [T2Space M] {w : S.Param → S.Point → ℚ} {l : S.Param}
    {x y : RationalSkein B.orientation} (hx : S.IsRationalCount P w l x)
    (hy : S.IsRationalCount P w l y) : x = y := by
  obtain ⟨-, -, -, f, ⟨L, hL, hf⟩, rfl⟩ := hx
  obtain ⟨-, -, -, g, ⟨L', hL', hg⟩, rfl⟩ := hy
  refine congrArg _ (HahnSeries.ext (funext fun n => ?_))
  show f.coeff n = g.coeff n
  rw [hf, hg]
  refine finsum_mem_congr rfl fun c hc => ?_
  obtain ⟨k, b, hb, h, h'⟩ := hL c hc.1
  obtain ⟨k', b', hb', h1, h1'⟩ := hL' c hc.1
  rw [h', h1', h.linkClass_eq h1]

/-- **A single curve may have the weight one half**, or any other: the empty curve is adequate with
it. -/
theorem isRationallyAdequate_emptyCurve (B : RadialBraneFamily σ IM M) (r : ℚ) :
    (emptyCurve B).scheme.IsRationallyAdequate univ fun _ _ => r := by
  have h := (SchemeSanity.isAdequate_emptyCurve B 1).isRationallyAdequate_comp
    (φ := fun n => n * r) fun x => by simp
  simpa using h

/-- The empty curve with the weight `r` counts as `r` times the empty link. -/
theorem isRationalCount_emptyCurve (B : RadialBraneFamily σ IM M) (r : ℚ) :
    (emptyCurve B).scheme.IsRationalCount univ (fun _ _ => r) ()
      (.mk B.orientation (emptySeries IM M r)) := by
  have hm : ∀ q, (emptyCurve B).scheme.curve ((emptyCurve B).point q) = NodalMap.empty E X :=
    (emptyCurve B).map_point
  refine ⟨isRationallyAdequate_emptyCurve B r, mem_univ _,
    fun n => (finite_univ.image _).subset (sep_subset _ _), _,
    ⟨fun _ => SeriesTest.emptyLink IM M, ?_, fun n => ?_⟩, rfl⟩
  · rintro _ ⟨q, -, rfl⟩
    refine ⟨0, Fin.elim0, .of_fin_zero _, ?_, rfl⟩
    rw [hm]
    exact ⟨.of_fin_zero _, Fin.elim0, fun k => k.elim0, fun p => p.elim, fun k => k.elim0⟩
  · have hset : {c ∈ (emptyCurve B).scheme.moduli () |
        ((emptyCurve B).scheme.curve c).smoothedEuler = -n} =
          if n = 0 then {(emptyCurve B).point ()} else ∅ := by
      refine Set.ext fun c => ⟨?_, ?_⟩
      · rintro ⟨⟨q, -, rfl⟩, h⟩
        rw [hm, smoothedEuler_empty] at h
        rw [if_pos (by omega)]
        rfl
      · split_ifs with h
        · rintro rfl
          exact ⟨mem_image_of_mem _ (mem_univ _), by rw [hm, smoothedEuler_empty, h, neg_zero]⟩
        · exact fun h => h.elim
    rw [coeff_emptySeries, hset]
    split_ifs
    · rw [finsum_mem_singleton, hm, linkingNumber_empty]
    · exact finsum_mem_empty.symm

/-- **The count of a single curve of weight one half** does not come from the completed skein with
integral coefficients. -/
theorem exists_isRationalCount_half (B : RadialBraneFamily σ IM M) :
    ∃ x ∉ range (skein B.orientation),
      (emptyCurve B).scheme.IsRationalCount univ (fun _ _ => 1 / 2) () x :=
  ⟨_, (half_emptyLink B.orientation).1, isRationalCount_emptyCurve B (1 / 2)⟩

end Scheme

/-- **Invariance**: on a solid torus in a six-manifold the counts at two regular parameters are
equal, if along paths finitely many topological types have an Euler characteristic above any given
number. -/
theorem eq_of_isRationalCount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 6) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {B : RadialBraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {A : B.RelativeClass}
    (S : PerturbationScheme B.toBraneFamily A) {P : Set S.Param} {w : S.Param → S.Point → ℚ}
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) {a b : S.Param}
    (hfin : ∀ (γ : Path a b) (n : ℤ), ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {x y : RationalSkein B.orientation} (hx : S.IsRationalCount P w a x)
    (hy : S.IsRationalCount P w b y) : x = y := by
  obtain ⟨hS, ha, -, f, hf, rfl⟩ := hx
  obtain ⟨-, hb, -, g, hg, rfl⟩ := hy
  exact hS.mk_eq_mk hdim hJ ha hb hfin hf hg

/-! ### Discs of the standing cylinder and of a torus -/

/-- A moving disc may have any rational weight. -/
theorem isRationallyAdequate_moving (r : ℚ) :
    Cylinder.moving.scheme.IsRationallyAdequate univ fun _ _ => r := by
  have h := (SchemeSanity.isAdequate_moving 1).isRationallyAdequate_comp
    (φ := fun n => n * r) fun x => by simp
  simpa using h

/-- An odd function to the integers which doubles the halves of integers. -/
theorem exists_double : ∃ φ : ℚ → ℤ, (∀ x, φ (-x) = -φ x) ∧ ∀ n : ℤ, φ (n / 2) = n := by
  refine ⟨fun x => if (2 * x).den = 1 then (2 * x).num else 0, fun x => ?_, fun n => ?_⟩
  · simp only [mul_neg, Rat.neg_den, Rat.neg_num]
    split_ifs <;> simp
  · simp [mul_div_cancel₀]

/-- Its weight must not jump. -/
theorem not_isRationallyAdequate_jump : ¬ Cylinder.moving.scheme.IsRationallyAdequate univ
    fun l c => (Cylinder.jump l c : ℚ) / 2 := by
  intro h
  obtain ⟨φ, hφ, h2⟩ := exists_double
  exact SchemeSanity.not_isAdequate_jump (by simpa only [h2] using h.isAdequate_comp hφ)

/-- It must not do so along a path of codimension one either. -/
theorem not_isWeightedPath_jump : ¬ Cylinder.moving.scheme.IsWeightedPath
    (fun l c => (Cylinder.jump l c : ℚ) / 2) (Cylinder.affinePath (-1) 1) := by
  intro h
  obtain ⟨φ, hφ, h2⟩ := exists_double
  exact SchemeSanity.not_isGenericPath_jump (by simpa only [h2] using h.isGenericPath_comp hφ)

/-- Infinitely many discs of one type are not compact, so no path through them is generic. -/
theorem not_isWeightedPath_integers
    (w : Unit → (Cylinder.discs fun _ : Unit => range ((↑) : ℤ → ℝ)).Point → ℚ) :
    ¬ (Cylinder.discs fun _ : Unit => range ((↑) : ℤ → ℝ)).scheme.IsWeightedPath w (.refl ()) :=
  fun h => SchemeSanity.not_isGenericPath_integers _ h.isGenericPath

/-- A scheme in which a disc vanishes at a parameter has no counts, whatever the weights. -/
theorem not_isRationalCount_vanishing {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → Cylinder.vanishing.Point → ℚ) (l : ℝ)
    (x : RationalSkein Cylinder.standing.orientation) :
    ¬ Cylinder.vanishing.scheme.IsRationalCount P w l x :=
  fun h => SchemeSanity.not_isAdequate_vanishing ha hb _ h.1.isAdequate

/-- **Coherence**: a nodal curve comes with its normalisation. -/
theorem not_isRationallyAdequate_lone {P : Set Unit} (w : Unit → Cylinder.lone.Point → ℚ) :
    ¬ Cylinder.lone.scheme.IsRationallyAdequate P w :=
  fun h => SchemeSanity.not_isAdequate_lone _ h.isAdequate

/-- The path through a hyperbolic crossing is generic for any one weight. -/
theorem isWeightedPath_crossing {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℚ) :
    Hyperbolic.crossing.scheme.IsWeightedPath (fun _ _ => r) (Cylinder.affinePath a b) := by
  have h := (AdditionalLemmas.Hyperbolic.isGenericPath_crossing ha hb).isWeightedPath_comp
    (φ := fun n => n * r) fun x => by simp
  simpa using h

open Hyperbolic Wall in
/-- **Gluing**: pairs of discs which pass through each other, of weight `u`, and the discs into
which they are smoothed, of weight `v`, are adequate if `u = v`.  The converse is not tested here.
-/
theorem isRationallyAdequate_crossing_of_eq (u v : ℚ) :
    u = v → crossing.scheme.IsRationallyAdequate ({0}ᶜ : Set ℝ)
      (fun _ c => if (crossing.map c).smoothedEuler = 2 then u else v) := by
  rintro rfl
  have h1 : crossing.scheme.IsAdequate ({0}ᶜ : Set ℝ) (fun _ _ => 1) := by
    first
      | exact AdditionalLemmas.Hyperbolic.isAdequate_crossing
      | exact AdditionalLemmas.Wall.isAdequate_crossing
      | exact AdditionalLemmas.Hyperbolic.Wall.isAdequate_crossing
      | exact AdditionalLemmas.isAdequate_crossing
      | exact SchemeSanity.isAdequate_crossing
      | simpa using SchemeSanity.isAdequate_crossing_of_eq 1 1 rfl
      | simpa using (SchemeSanity.isAdequate_crossing_iff 1 1).2 rfl
  have h := h1.isRationallyAdequate_comp (φ := fun n => n * u) fun x => by simp
  simpa using h

end

end SkeinsOnBranes.RationalTest
