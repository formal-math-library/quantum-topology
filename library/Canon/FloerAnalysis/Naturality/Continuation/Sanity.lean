/-
Tests for families over the strip with given ends and for continuation maps.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.LevelMap.Sanity
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple.Sanity
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Lemmas.FloerTheory.ContinuationTests.InducedFromInfinity
import Canon.Lemmas.FloerTheory.ContinuationTests.StripFamilyValues
import Canon.Lemmas.FloerTheory.ContinuationU.Commutes
import Canon.Lemmas.FloerTheory.StripExamples.MovingShear
import Canon.Lemmas.FloerTheory.StripExamples.SymBigonTransverse
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.FloerAnalysis.Naturality.TransverseCrossing
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.PairStrips
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Tests for families over the strip and continuation maps

* A family that does not depend on `t` is one from a path to itself in `U` exactly when the path
  is nearly symmetric and lies in `U`; the set may be enlarged, the empty set has no family;
  reversing `t` exchanges the ends; the ends are determined by the family and are paths of nearly
  symmetric structures in `U`.
* On the torus a smooth function of `t` gives a family between the complex structure and a
  sheared one in the set of the sheared structures, and none in the set of the complex structure
  alone; it is none in the other direction, none with the ends at `t = 0`, and no constant
  family joins the two; the opposite of the complex structure gives no family, nor does a jump,
  nor an excursion that leaves the set in the middle.
* On the torus between a meridian and a longitude the complex structure gives a regular family,
  with the constant strip as one of its strips.
* In the first symmetric product of the plane, between the real axis and the unit circle, the
  complex structure gives a regular family with infinitely many strips in a class of index one.
* On a diagram of genus one of the sphere a family that moves the complex structure is regular and
  gives a bijective continuation map between two different paths in the set of the sheared
  structures; in the set of the complex structure alone there is none.
* With both curves of the torus shrunk to one point the complex structure gives no regular
  family, although its moduli spaces are finite.
* On the zero-fold symmetric product every family is regular, and its map of complexes is the
  identity.
* The map of complexes sends `[x, i]` to the strips out of `x`, each at the level lowered by its
  multiplicity.
* The count of a regular family is the sum over the classes.  On the zero-fold symmetric product,
  and on the torus between a meridian and a longitude for the complex structure, it is `1` at
  multiplicity zero and `0` elsewhere; there is nothing to count between points off the tori or for
  a family without square `-1`.
* On the diagram of genus zero of the sphere the continuation map is the identity and no other.
* A strip of a family of the data has no negative multiplicity at a marked point, so the map of
  complexes commutes with `U` in every flavour, and with finitely many multiplicities the maps on
  `-` and `+` come from that on all levels.  It does not see the family outside `0 ≤ s ≤ 1`.
* On the standard diagram of genus one of the sphere the family at the complex structure is
  regular, counts one strip at multiplicity zero, and makes the identity, which is not zero, the
  one continuation map of the set of the complex structure.
* In the symmetric square of two planes a family sheared by a polynomial has one strip of index zero
  and multiplicity one for every root of an equation, all in one class, and none in the opposite
  direction.
-/

noncomputable section

namespace FloerAnalysis.NaturalityContinuationSanity

open scoped Manifold ContDiff Real Topology Polynomial

open Complex Metric Set HeegaardFloer

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- The notion of a path given back: a family independent of `t` is one from a path to itself
exactly when the path is nearly symmetric and lies in the set. -/
theorem isStripFamily_const_iff (hd : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g) :
    IsStripFamily a b B V g U J J T (fun s _ => J s) ↔
      J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g U := by
  constructor
  · rintro ⟨hK, h⟩
    refine ⟨⟨(ContinuationSanity.isAlmostComplexFamily_const_iff J).1 hK, fun s hs x hx v => ?_,
      fun s hs => ?_⟩, fun s hs => (h s hs 0).1.2⟩
    · exact (h s hs 0).1.1.2.2.1 0 ⟨le_rfl, zero_le_one⟩ x hx v
    · exact (h s hs 0).1.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩
  · intro h
    exact ⟨(ContinuationSanity.isAlmostComplexFamily_const_iff J).2 h.1.1, fun s hs _ =>
      ⟨⟨NearlySymmetricTripleSanity.model_apply_of_path hd h.1 hs, h.2 s hs⟩, fun _ => rfl,
        fun _ => rfl⟩⟩

/-- A family in a set is one in every larger set. -/
theorem isStripFamily_mono_set
    {U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (h : IsStripFamily a b B V g U J J' T K) (hU : U ⊆ U') :
    IsStripFamily a b B V g U' J J' T K :=
  ⟨h.1, fun s hs t => ⟨⟨(h.2 s hs t).1.1, hU (h.2 s hs t).1.2⟩, (h.2 s hs t).2⟩⟩

/-- Non-example. No family lies in the empty set of structures. -/
theorem not_isStripFamily_empty : ¬ IsStripFamily a b B V g ∅ J J' T K :=
  fun h => (h.2 0 ⟨le_rfl, zero_le_one⟩ 0).1.2

/-- A family stays one with a longer middle piece. -/
theorem isStripFamily_mono {T' : ℝ} (h : IsStripFamily a b B V g U J J' T K) (hT : T ≤ T') :
    IsStripFamily a b B V g U J J' T' K :=
  ⟨h.1, fun s hs t => ⟨(h.2 s hs t).1, fun ht => (h.2 s hs t).2.1 (by linarith),
    fun ht => (h.2 s hs t).2.2 (by linarith)⟩⟩

/-- Reversing the direction of the strip exchanges the ends. -/
theorem isStripFamily_reverse (h : IsStripFamily a b B V g U J J' T K) :
    IsStripFamily a b B V g U J' J T (fun s t => K s (-t)) := by
  refine ⟨⟨fun s hs t => h.1.1 s hs (-t), ?_⟩, fun s hs t => ⟨(h.2 s hs (-t)).1,
    fun ht => (h.2 s hs (-t)).2.2 (by linarith), fun ht => (h.2 s hs (-t)).2.1 (by linarith)⟩⟩
  exact h.1.2.comp
    (((contDiff_fst.prodMk contDiff_snd.neg).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn
    fun z hz => ⟨⟨hz.1.1, mem_univ _⟩, mem_univ _⟩

/-- The ends are determined by the family. -/
theorem isStripFamily_ends_unique {J₁ J₁' : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T₁ : ℝ}
    {U₁ : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (h : IsStripFamily a b B V g U J J' T K) (h₁ : IsStripFamily a b B V g U₁ J₁ J₁' T₁ K) :
    EqOn J J₁ (Icc (0 : ℝ) 1) ∧ EqOn J' J₁' (Icc (0 : ℝ) 1) :=
  ⟨fun s hs => ((h.2 s hs (min (-T) (-T₁) - 1)).2.1 (by
      linarith [min_le_left (-T) (-T₁)])).symm.trans
      ((h₁.2 s hs _).2.1 (by linarith [min_le_right (-T) (-T₁)])),
    fun s hs => ((h.2 s hs (max T T₁ + 1)).2.2 (by
      linarith [le_max_left T T₁])).symm.trans
      ((h₁.2 s hs _).2.2 (by linarith [le_max_right T T₁]))⟩

/-- A family between two paths makes the first one nearly symmetric. -/
theorem isNearlySymmetricPathFor_left (h : IsStripFamily a b B V g U J J' T K) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J := by
  have e : ∀ s ∈ Icc (0 : ℝ) 1, K s (-T - 1) = J s :=
    fun s hs => (h.2 s hs _).2.1 (by linarith)
  refine ⟨⟨fun s hs p v => ?_, ?_⟩, fun s hs x hx v => ?_, fun s hs => ?_⟩
  · rw [← e s hs]
    exact h.1.1 s hs _ p v
  · refine ContMDiffOn.congr (h.1.2.comp
      (((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd).contMDiffOn
        (f := fun z : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          ((z.1, -T - 1), z.2)))
      fun z hz => ⟨⟨hz.1, mem_univ _⟩, mem_univ _⟩) fun z hz => ?_
    simp only [Function.comp_apply]
    rw [← e z.1 hz.1]
  · rw [← e s hs]
    exact (h.2 s hs _).1.1.2.2.1 0 ⟨le_rfl, zero_le_one⟩ x hx v
  · rw [← e s hs]
    exact (h.2 s hs _).1.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩

/-- A family between two paths makes the second one nearly symmetric. -/
theorem isNearlySymmetricPathFor_right (h : IsStripFamily a b B V g U J J' T K) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J' :=
  isNearlySymmetricPathFor_left (isStripFamily_reverse h)

/-- Both ends lie in the set of the family. -/
theorem mem_of_isStripFamily (h : IsStripFamily a b B V g U J J' T K) :
    ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U ∧ J' s ∈ U := fun s hs =>
  ⟨(h.2 s hs _).2.1 (sub_one_lt (-T)) ▸ (h.2 s hs _).1.2,
    (h.2 s hs _).2.2 (lt_add_one T) ▸ (h.2 s hs _).1.2⟩

/-- Between points off one of the tori there is nothing to count. -/
theorem continuationCount_eq_zero_of_notMem {z : S} {x y : SymmetricProductSpace S d}
    (hx : x ∉ torus a ∩ torus b) (n : ℤ) : continuationCount a b z K x y n = 0 := by
  have h : ∀ φ : WhitneyClass (torus a) (torus b) x y, False := by
    intro φ
    obtain ⟨⟨u, h1, -, h3, h4⟩, -⟩ := Quot.exists_rep φ
    have hz : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → u z ∈ torus a ∩ torus b :=
      fun z hz => ⟨h3 z (by simp [hz]) (by simp [hz]), h4 z (by simp [hz]) (by simp [hz])⟩
    have hm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    exact hx (h1 ⟨-I, hm⟩ rfl ▸ hz ⟨-I, hm⟩ rfl)
  unfold continuationCount
  refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2)) (eq_empty_of_forall_notMem ?_)).trans
    (by simp)
  rintro u ⟨φ, -⟩
  exact h φ

/-- For a family without square `-1` nothing is counted. -/
theorem continuationCount_eq_zero_of_not_family {z : S} {x y : SymmetricProductSpace S d}
    (hK : ¬ IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (n : ℤ) :
    continuationCount a b z K x y n = 0 := by
  simp [continuationCount, continuationModuli, hK]

/-- Value. For a regular family the count is the sum of the numbers of strips in the single classes,
when finitely many classes have index zero and the multiplicity. -/
theorem continuationCount_eq_sum (hK : IsRegularStripFamily a b K) (z : S)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (n : ℤ) (F : Finset (WhitneyClass (torus a) (torus b) x y))
    (hF : ∀ φ, φ ∈ F ↔ (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
      ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n) :
    continuationCount a b z K x y n = ∑ φ ∈ F,
      ((continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ).ncard : ZMod 2) := by
  have h := Set.Finite.ncard_biUnion F.finite_toSet
    (s := continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y)
    (fun φ hφ => hK.2 x hx y hy φ ((((hF φ).1 hφ).1 0).2 rfl))
    fun φ _ ψ _ hne => Set.disjoint_left.2 fun u hu hu' => hne (hu.2.2.1.symm.trans hu'.2.2.1)
  rw [finsum_mem_coe_finset] at h
  rw [← Nat.cast_sum, ← h, continuationCount]
  congr 2
  ext u
  simp only [mem_iUnion, Finset.mem_coe, hF]
  exact exists_congr fun φ => by tauto

end General

/-! ### The torus -/

section Torus

open HeegaardFloer.TorusShear ShearFamily

/-- The family that passes from the complex structure to the sheared one as `t` grows. -/
def transitionFamily : StripFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  fun _ t => shearField (Real.smoothTransition t)

/-- Example. A family that varies with `t`, between two different paths. -/
theorem isStripFamily_transitionFamily :
    IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
        markedPoint cornerSet AngleTorus.flatMetric (range shearField) (fun _ => shearField 0)
        (fun _ => shearField 1) 1 transitionFamily ∧
      shearField 0 ≠ shearField 1 := by
  refine ⟨⟨⟨fun s _ t p v => ?_, ?_⟩, fun s _ t => ⟨⟨(isNearlySymmetric_shearField _).1, _, rfl⟩,
    fun ht => ?_, fun ht => ?_⟩⟩, fun h => zero_ne_one (shearField_crossing_injective (congrFun h _))⟩
  · exact (isNearlySymmetric_shearField (Real.smoothTransition t)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩ p v
  · exact (contMDiff_shearField.comp
      (((Real.smoothTransition.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffOn
  · exact congrArg shearField (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact congrArg shearField (Real.smoothTransition.one_of_one_le ht.le)

/-- Non-example. The same family does not go from the second path to the first. -/
theorem not_isStripFamily_transitionFamily_swap :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric univ (fun _ => shearField 1) (fun _ => shearField 0)
      1 transitionFamily := fun h =>
  isStripFamily_transitionFamily.2
    ((isStripFamily_ends_unique isStripFamily_transitionFamily.1 h).1 ⟨le_rfl, zero_le_one⟩)

/-- Non-example. The same family is not at the second path as soon as `t` is positive. -/
theorem not_isStripFamily_transitionFamily_zero :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric univ (fun _ => shearField 0) (fun _ => shearField 1)
      0 transitionFamily := fun h =>
  (Real.smoothTransition.lt_one_of_lt_one (show (1 / 2 : ℝ) < 1 by norm_num)).ne
    (shearField_crossing_injective
      (congrFun ((h.2 0 ⟨le_rfl, zero_le_one⟩ (1 / 2)).2.2 (by norm_num)) crossing))

/-- Non-example. The constant family at the first path does not reach the second. -/
theorem not_isStripFamily_const (T : ℝ) :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric univ (fun _ => shearField 0) (fun _ => shearField 1)
      T (fun _ _ => shearField 0) := fun h =>
  isStripFamily_transitionFamily.2 ((h.2 0 ⟨le_rfl, zero_le_one⟩ (T + 1)).2.2 (by linarith))

/-- Non-example. The opposite of the complex structure gives no family: it is not nearly
symmetric. -/
theorem not_isStripFamily_neg (T : ℝ) :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric univ
      (fun _ x => -(complexStructure (SymmetricProductSpace AngleTorus 1) x))
      (fun _ x => -(complexStructure (SymmetricProductSpace AngleTorus 1) x)) T
      (fun _ _ x => -(complexStructure (SymmetricProductSpace AngleTorus 1) x)) := by
  intro h
  have hm : SymmetricProductSpace.mk (fun _ : Fin 1 => AngleTorus.mk (-1) (-1)) ∈ cornerSet :=
    isNearlySymmetricData_cornerSet.2.2.1 ⟨_, ⟨0, rfl⟩, rfl⟩
  have h1 : -(I • fun _ : Fin 1 => (1 : ℂ)) = I • fun _ : Fin 1 => (1 : ℂ) :=
    (h.2 0 ⟨le_rfl, zero_le_one⟩ 0).1.1.2.2.1 0 ⟨le_rfl, zero_le_one⟩ _ hm fun _ => 1
  have h2 := congrArg Complex.im (congrFun h1 0)
  norm_num at h2

/-- Non-example. The family that passes from the complex structure to the sheared one leaves the
set whose one member is the complex structure. -/
theorem not_isStripFamily_transitionFamily_singleton :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric {shearField 0} (fun _ => shearField 0)
      (fun _ => shearField 1) 1 transitionFamily := fun h => by
  have h1 := (mem_of_isStripFamily h 0 ⟨le_rfl, zero_le_one⟩).2
  exact isStripFamily_transitionFamily.2 h1.symm

/-- Non-example. A family that jumps at time zero is none: it is not smooth in the time. -/
theorem not_isStripFamily_jump :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric univ (fun _ => shearField 0) (fun _ => shearField 1)
      1 fun _ t => shearField (if t ≤ 0 then 0 else 1) :=
  FloerTheory.ContinuationTests.not_isStripFamily_jump 1 univ

/-- Non-example. An excursion to the sheared structure and back leaves, at time zero, the set whose
one member is the complex structure, although both of its ends are there. -/
theorem not_isStripFamily_excursion :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric {shearField 0} (fun _ => shearField 0)
      (fun _ => shearField 0) 1
      fun _ t => shearField (Real.smoothTransition (t + 1) - Real.smoothTransition t) :=
  FloerTheory.ContinuationTests.not_isStripFamily_excursion 1

/-- The coordinate of a point of the first symmetric product of the torus. -/
def coordinate : C(SymmetricProductSpace AngleTorus 1, AngleTorus) :=
  ⟨fun x => TorusModel.symmDiffeomorph.symm x 0,
    (continuous_apply 0).comp TorusModel.symmDiffeomorph.symm.continuous⟩

/-- The coordinate of a class is the point of the tuple. -/
theorem coordinate_mk (p : Fin 1 → AngleTorus) : coordinate (SymmetricProductSpace.mk p) = p 0 :=
  congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) 0

/-- For the complex structure, a holomorphic disc between the meridian and the longitude is the
constant one. -/
theorem eq_const_of_holomorphic_torus
    {x y : SymmetricProductSpace AngleTorus 1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : IsWhitneyDisk (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) u) :
    u = ContinuousMap.const _ crossing := by
  have h := TorusDiscs.eq_const 0 0 (x := x) (y := y) (u := u)
  rw [Circle.exp_zero] at h
  exact h hu hhol

/-- Value, on a closed surface. Between the meridian and the longitude through `(1, 1)` the
count for the complex structure is one at multiplicity zero, for the constant disc at the
crossing, and zero at every other multiplicity. -/
theorem continuationCount_torus (n : ℤ) :
    continuationCount (TorusModel.meridian 1) (TorusModel.longitude 1) (AngleTorus.mk (-1) (-1))
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) crossing crossing n
      = if n = 0 then 1 else 0 := by
  have hz : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num at this
  have hx : crossing ∈ torus (TorusModel.meridian 1) ∩ torus (TorusModel.longitude 1) := by
    rw [TorusModel.torus_inter_torus]
    rfl
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ crossing with hcdef
  have hW : IsWhitneyDisk (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1))
      crossing crossing c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hmult : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian 1)
      (TorusModel.longitude 1) (AngleTorus.mk (-1) (-1)) (Quot.mk _ ⟨c, hW⟩) m ↔ m = 0 := by
    have h0 : HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian 1)
        (TorusModel.longitude 1) (AngleTorus.mk (-1) (-1)) (Quot.mk _ ⟨c, hW⟩) 0 := by
      refine ⟨c, hW, rfl, ∅, 0, fun z hz' => ⟨?_, fun h => absurd h (by simp)⟩,
        fun z h => absurd h (by simp), by simp⟩
      rintro ⟨p, hp, k, hk⟩
      have hcz : diskExtension c z = crossing := by simp [c, diskExtension, dif_pos hz']
      rw [hcz] at hp
      rw [TorusModel.mk_injective hp] at hk
      exact absurd (congrArg Prod.fst hk) hz.symm
    exact fun m => ⟨fun h => DiagramClasses.hasClassMultiplicity_unique
      (a := TorusModel.meridian 1) (b := TorusModel.longitude 1)
      (fun _ h' => hz h') (fun _ h' => hz h') h h0, fun h => h ▸ h0⟩
  have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) crossing crossing
      (Quot.mk _ ⟨c, hW⟩) := by
    have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = crossing := fun z hz => by
      simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
    refine ⟨(ContinuationSanity.isAlmostComplexFamily_const_iff _).2
      ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, contMDiffOn_const.congr hev,
      fun z hz => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  have key : ∀ φ u, u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) crossing crossing φ →
        u = c ∧ φ = Quot.mk _ ⟨c, hW⟩ := by
    intro φ u hu
    obtain ⟨-, hW', hφ, hhol⟩ := (Set.ext_iff.1 (ContinuationSanity.continuationModuli_const
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) φ) u).1 hu
    obtain rfl := eq_const_of_holomorphic_torus hW' hhol
    exact ⟨rfl, hφ.symm⟩
  unfold continuationCount
  split_ifs with hn
  · subst hn
    have hset : ∀ u, (∃ φ : WhitneyClass (torus (TorusModel.meridian 1))
        (torus (TorusModel.longitude 1)) crossing crossing,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (TorusModel.meridian 1)
          (TorusModel.longitude 1) φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian 1)
          (TorusModel.longitude 1) (AngleTorus.mk (-1) (-1)) φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
          (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) crossing crossing φ) ↔
        u = c := fun u => ⟨fun ⟨φ, _, _, hu⟩ => (key φ u hu).1, fun h =>
          ⟨_, TorusModel.isMaslovIndex_iff hx hx _, hmult, h ▸ hmem⟩⟩
    simp [hset]
  · have hset : ∀ u φ, (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian 1)
        (TorusModel.longitude 1) (AngleTorus.mk (-1) (-1)) φ m ↔ m = n) →
        u ∉ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
          (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) crossing crossing φ :=
      fun u φ hm hu => hn ((hm 0).1 ((key φ u hu).2 ▸ (hmult 0).2 rfl)).symm
    refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2)) (eq_empty_of_forall_notMem ?_)).trans
      (by simp)
    rintro u ⟨φ, -, hm, hu⟩
    exact hset u φ hm hu

/-- Example. At the crossing of the meridian and the longitude the family that stays at the complex
structure is regular, and the constant strip is one of its strips. -/
theorem isRegularStripFamily_crossing :
    IsRegularStripFamily (TorusModel.meridian 1) (TorusModel.longitude 1)
        (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) ∧
      ∃ φ : WhitneyClass (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1))
          crossing crossing,
        (continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
          (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1))
          crossing crossing φ).Nonempty := by
  have hx : crossing ∈ torus (TorusModel.meridian 1) ∩ torus (TorusModel.longitude 1) := by
    rw [TorusModel.torus_inter_torus]
    rfl
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ crossing
  have hW : IsWhitneyDisk (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1))
      crossing crossing c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = crossing := fun z hz => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
  have key : ∀ {x y : SymmetricProductSpace AngleTorus 1}
      {φ : WhitneyClass (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) x y},
      ∀ u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
        (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1)) x y φ, u = c :=
    fun u ⟨_, hu, _, hhol⟩ => eq_const_of_holomorphic_torus hu hhol
  refine ⟨⟨fun x hx' y hy' φ u hu => ?_, fun x _ y _ φ _ => Set.Subsingleton.finite
    fun u hu u' hu' => (key u hu).trans (key u' hu').symm⟩, Quot.mk _ ⟨c, hW⟩, c,
    (ContinuationSanity.isAlmostComplexFamily_const_iff _).2
      ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, contMDiffOn_const.congr hev,
    fun z hz => ?_⟩
  · rw [TorusModel.torus_inter_torus] at hx' hy'
    obtain rfl : x = crossing := hx'
    obtain rfl : y = crossing := hy'
    obtain rfl : u = c := key u hu
    obtain ⟨-, _, rfl, -⟩ := hu
    obtain ⟨r, hr, hmap, hlin, hsurj⟩ := TorusCrossing.exists_stripRep_crossing hW
    refine ⟨r, hr, fun p _ => ?_, hlin, hsurj⟩
    rw [hmap]
    unfold diskExtension
    split <;> rfl
  · rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm

/-- The curves shrunk to the crossing. -/
def pointCurve : Fin 1 → Set AngleTorus :=
  fun _ => {AngleTorus.mk 1 1}

/-- Their torus is the crossing. -/
theorem torus_pointCurve : torus pointCurve = {crossing} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨fun _ => AngleTorus.mk 1 1, fun _ => rfl, rfl⟩)
  rintro _ ⟨p, hp, rfl⟩
  exact congrArg SymmetricProductSpace.mk (funext fun i => hp i)

/-- The strips between the shrunk curves are finitely many in every class. -/
theorem finite_continuationModuli_pointCurve {x y : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus pointCurve) (torus pointCurve) x y) :
    (continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus pointCurve) (torus pointCurve) x y φ).Finite := by
  have hc : crossing ∈ torus (TorusModel.meridian 1) ∩ torus (TorusModel.longitude 1) := by
    rw [TorusModel.torus_inter_torus]
    rfl
  refine Set.Subsingleton.finite fun u hu u' hu' => ?_
  have key : ∀ v ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus pointCurve) (torus pointCurve) x y φ, v = ContinuousMap.const _ crossing := by
    intro v hv
    obtain ⟨-, hW, -, hhol⟩ := hv
    obtain ⟨h1, h2, h3, h4⟩ := hW
    have hm : ∀ q, q ∈ torus pointCurve → q = crossing := fun q hq => by
      rwa [torus_pointCurve] at hq
    exact eq_const_of_holomorphic_torus (x := x) (y := y) ⟨h1, h2,
      fun z hn hr => hm _ (h3 z hn hr) ▸ hc.1, fun z hn hr => hm _ (h4 z hn hr) ▸ hc.2⟩ hhol
  exact (key u hu).trans (key u' hu').symm

/-- Non-example. With both curves shrunk to the crossing the constant strip is not cut out
transversally, as no frame carries `ℝ` onto the zero tangent space, so the complex structure gives
no regular family, although its moduli spaces are finite. -/
theorem not_isRegularStripFamily_pointCurve :
    ¬ IsRegularStripFamily pointCurve pointCurve
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) := by
  intro h
  have hx : crossing ∈ torus pointCurve ∩ torus pointCurve := by simp [torus_pointCurve]
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ crossing with hcdef
  have hW : IsWhitneyDisk (torus pointCurve) (torus pointCurve) crossing crossing c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = crossing := fun z hz => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
  have hc : c ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus pointCurve) (torus pointCurve) crossing crossing (Quot.mk _ ⟨c, hW⟩) := by
    refine ⟨(ContinuationSanity.isAlmostComplexFamily_const_iff _).2
      ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, contMDiffOn_const.congr hev,
      fun z hz => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  obtain ⟨r, hr, -⟩ := h.1 _ hx _ hx _ c hc
  have h0 : ∀ v ∈ tangentVectors (d := 1) (torus pointCurve) (r.map (1, 0)), v = 0 := by
    rintro v ⟨γ, -, hsub, -, rfl⟩
    have e : γ = fun _ => crossing := funext fun τ => by
      simpa [torus_pointCurve] using hsub (mem_range_self τ)
    rw [e, mfderiv_const]
    rfl
  have h1 : r.frame (1, 0) (fun _ => 1) = 0 := h0 _ <| by
    rw [← (hr.2.2.2.2.1 0).1]
    exact ⟨_, fun _ => Complex.one_im, rfl⟩
  have h2 := congrArg (r.coframe (1, 0)) h1
  rw [← ContinuousLinearMap.comp_apply,
    ((hr.2.1 (1, 0) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩).2), map_zero] at h2
  exact one_ne_zero (congrFun h2 0)

end Torus

/-! ### Genus zero -/

section GenusZero

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (a b : Fin 0 → Set S) (z : S)
  (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))

/-- Value. On the zero-fold symmetric product, one point, every family counts one strip at
multiplicity zero and none elsewhere. -/
theorem continuationCount_point (x y : SymmetricProductSpace S 0) (n : ℤ) :
    continuationCount a b z K x y n = if n = 0 then 1 else 0 := by
  unfold continuationCount
  split_ifs with hn
  · subst hn
    have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
      ⟨fun v w => by
        obtain ⟨p, v⟩ := v
        obtain ⟨p', w⟩ := w
        obtain rfl : p = p' := Subsingleton.elim _ _
        exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
    have hset : ∀ u, (∃ φ : WhitneyClass (torus a) (torus b) x y,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin 0 → ℂ) K (torus a) (torus b) x y φ) ↔
        u = PointModel.disk SymmetricProductSpace.mk := fun u =>
      ⟨fun _ => PointModel.disk_eq _ u, fun h => ⟨Quot.mk _ ⟨u, h ▸
        PointModel.isWhitneyDisk_disk _ a b x y⟩, PointModel.hasClassMaslovIndex_iff _ a b _,
        PointModel.hasClassMultiplicity_iff _ a b z _,
        ⟨fun s _ t p v => Subsingleton.elim (α := Fin 0 → ℂ) _ _, contMDiffOn_of_subsingleton⟩,
        _, rfl, contMDiffOn_const.congr fun w _ => Subsingleton.elim _ x,
        fun w _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩⟩
    simp [hset]
  · have h : ∀ φ : WhitneyClass (torus a) (torus b) x y,
        ¬ ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n := fun φ hm =>
      hn ((hm 0).1 ((PointModel.hasClassMultiplicity_iff _ a b z φ 0).2 rfl)).symm
    simp [h]

/-- A function with values in a space of one point converges at both ends. -/
theorem convergesAtEnd_of_subsingleton {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Subsingleton F] (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ) : ConvergesAtEnd f l σ := fun _ =>
  ⟨1, one_pos, 0, 0, fun _ _ _ => by simp [Subsingleton.elim (fun q => f q - l q.1) 0]⟩

/-- Example. On the zero-fold symmetric product every family is regular: the one strip has the
operator between spaces of zero. -/
theorem isRegularStripFamily_point : IsRegularStripFamily a b K := by
  have : Subsingleton ((Fin 0 → ℂ) →L[ℝ] Fin 0 → ℂ) :=
    ⟨fun f g => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => by
      obtain ⟨p, v⟩ := v
      obtain ⟨p', w⟩ := w
      obtain rfl : p = p' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
  refine ⟨fun x hx y hy φ u ⟨_, hW, hq, _⟩ => ?_, fun x _ y _ φ _ => ?_⟩
  · refine ⟨(fun _ => x, fun _ => 0, fun _ => 0, fun _ => 0), ⟨⟨u, hW, hq,
        fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      contMDiffOn_of_subsingleton, contDiffOn_const, fun t => ⟨?_, ?_⟩, ?_, ?_⟩,
      fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _,
      fun f hf => ⟨0, ⟨⟨fun _ _ => rfl, contDiffOn_const, fun n => ⟨1, one_pos, 0, fun p _ => by
        simp⟩⟩, fun _ => ⟨fun k => k.elim0, fun k => k.elim0⟩⟩, Subsingleton.elim _ _⟩⟩
    · exact Subset.antisymm (fun v _ => ⟨fun _ => x, contMDiff_const,
        range_subset_iff.2 fun _ => hx.1, Subsingleton.elim _ _,
        Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩) fun v _ => ⟨0, fun k => k.elim0,
          Subsingleton.elim _ _⟩
    · exact Subset.antisymm (fun v _ => ⟨fun _ => x, contMDiff_const,
        range_subset_iff.2 fun _ => hx.2, Subsingleton.elim _ _,
        Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩) fun v _ => ⟨0, fun k => k.elim0,
          Subsingleton.elim _ _⟩
    iterate 2
      exact ⟨fun _ => 0, fun _ => 0,
        fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
        ⟨0, fun _ _ _ => by
          convert mem_extChartAt_source (I := 𝓘(ℝ, Fin 0 → ℂ)) _
          exact Subsingleton.elim _ _⟩,
        convergesAtEnd_of_subsingleton _ _ _, convergesAtEnd_of_subsingleton _ _ _,
        convergesAtEnd_of_subsingleton _ _ _⟩
  · exact Set.Subsingleton.finite fun u _ u' _ =>
      (PointModel.disk_eq SymmetricProductSpace.mk u).trans
        (PointModel.disk_eq SymmetricProductSpace.mk u').symm

end GenusZero

/-- A matrix that is one at multiplicity zero gives, on at most one generator, the identity. -/
theorem levelMap_eq_id {G : Type*} [Subsingleton G] (c : G → G → ℤ → ZMod 2)
    (hc : ∀ x y n, c x y n = if n = 0 then 1 else 0) (L : Set ℤ) :
    levelMap c L = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ p, hc, if_pos (sub_self _)]
  · simp
  · intro q hq
    rw [hc, if_neg, Finsupp.single_zero]
    exact fun h => hq (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by omega)))

/-- Value. On a diagram with at most one generator of the structure the map of complexes of a
family with one strip at multiplicity zero is the identity, in every flavour. -/
theorem continuationChainMap_eq_id {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) [Subsingleton (D.spinGenerators s)]
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1)))
    (hc : ∀ (x y : D.spinGenerators s) n, continuationCount (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1 n = if n = 0 then 1 else 0) :
    continuationChainMap D f s K = LinearMap.id :=
  levelMap_eq_id _ hc _

/-- Value. The map of complexes of every family of the diagram of genus zero of the sphere is the
identity: each strip keeps the level. -/
theorem continuationChainMap_sphere (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : StripFamily 𝓘(ℝ, Fin (SphereDiagram.analyticDiagram.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace SphereDiagram.analyticDiagram.Surface
        (SphereDiagram.analyticDiagram.genus + 1 - 1))) :
    continuationChainMap SphereDiagram.analyticDiagram f s K = LinearMap.id := by
  have hsub : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  have : Subsingleton (SphereDiagram.analyticDiagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  exact continuationChainMap_eq_id _ f s K fun x y n =>
    continuationCount_point (S := SphereDiagram.analyticDiagram.Surface) _ _ _ K x.1.1 y.1.1 n

/-- Value. On the hat flavour the map of complexes sends `x` to the sum over `y` of the number of
strips from `x` to `y` of multiplicity zero. -/
theorem continuationChainMap_hat_single {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) [Fintype (D.spinGenerators s)]
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))) (x : D.spinGenerators s) :
    continuationChainMap D .hat s K (Finsupp.single (x, ⟨0, rfl⟩) 1) =
      ∑ y : D.spinGenerators s, continuationCount (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint K x.1.1 y.1.1 0 •
          Finsupp.single (y, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ZMod 2) :=
  LevelMapSanity.levelMap_hat_single (fun x y : D.spinGenerators s => continuationCount
    (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1) x

/-- Value. On all levels `[x, i]` goes to the sum over `y` and `n` of the strips from `x` to `y`
of multiplicity `n`, each at the level `i - n`. -/
theorem continuationChainMap_infinity_single {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) [Fintype (D.spinGenerators s)]
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))) (x : D.spinGenerators s) (i : ℤ)
    (F : Finset ℤ) (hF : ∀ (y : D.spinGenerators s) n, continuationCount (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1 n ≠ 0 → n ∈ F) :
    continuationChainMap D .infinity s K (Finsupp.single (x, ⟨i, Set.mem_univ _⟩) 1) =
      ∑ y : D.spinGenerators s, ∑ n ∈ F, continuationCount (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1 n •
          Finsupp.single (y, (⟨i - n, Set.mem_univ _⟩ : (Set.univ : Set ℤ))) (1 : ZMod 2) :=
  LevelMapSanity.levelMap_univ_single (fun x y : D.spinGenerators s => continuationCount
    (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1) x i F hF

/-- A regular family from a path to itself, when every family counts one strip at multiplicity
zero on at most one generator, makes the identity the one continuation map. -/
theorem isContinuationMap_iff_eq_id {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))))
    (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) Y) [Subsingleton (D.spinGenerators s)]
    {J : D.StructurePath}
    (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U)
    (hr : IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) fun r _ => J r)
    (hc : ∀ K (x y : D.spinGenerators s) n, continuationCount (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1 n = if n = 0 then 1 else 0)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J f (D.spinGenerators s)) :
    IsContinuationMap D U f s J J m ↔ m = LinearMap.id := by
  constructor
  · rintro ⟨T, K, -, -, h1⟩
    rw [continuationChainMap_eq_id _ f s K (hc K)] at h1
    exact LevelMapSanity.inducesOnHomology_unique h1 LevelMapSanity.inducesOnHomology_id
  · rintro rfl
    refine ⟨1, fun r _ => J r,
      (isStripFamily_const_iff D.exists_isNearlySymmetric.choose_spec.1).2 hJ, hr, ?_⟩
    rw [continuationChainMap_eq_id _ f s _ (hc _)]
    exact LevelMapSanity.inducesOnHomology_id

/-- Example and values. On the diagram of genus zero of the sphere, whatever the flavour, the
structure and the path, the continuation map from a path to itself is the identity, and the
identity is the only one. -/
theorem isContinuationMap_sphere_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (m : SphereDiagram.analyticDiagram.homology J f (SphereDiagram.analyticDiagram.spinGenerators s)
      →ₗ[(ZMod 2)[X]]
      SphereDiagram.analyticDiagram.homology J f
        (SphereDiagram.analyticDiagram.spinGenerators s)) :
    IsContinuationMap SphereDiagram.analyticDiagram univ f s J J m ↔ m = LinearMap.id := by
  have hsub : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  have : Subsingleton (SphereDiagram.analyticDiagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  refine isContinuationMap_iff_eq_id _ univ f s ⟨?_, fun _ _ => trivial⟩
    (isRegularStripFamily_point (S := SphereDiagram.analyticDiagram.Surface) _ _ _)
    (fun K x y n => ?_) m
  · exact PointOrientation.isNearlySymmetricPathFor_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _ J
  · exact continuationCount_point (S := SphereDiagram.analyticDiagram.Surface) _ _ _ K x.1.1 y.1.1 n

/-- Non-example. Zero is not the continuation map on `HF⁻` of the sphere. -/
theorem not_isContinuationMap_zero (J : SphereDiagram.analyticDiagram.StructurePath) :
    ¬ IsContinuationMap SphereDiagram.analyticDiagram univ .minus (Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single) J J 0 := by
  intro h
  obtain ⟨e⟩ := InvarianceSanity.homology_spinGenerators_sphereDiagram J
  exact one_ne_zero (α := (ZMod 2)[X]) (e.symm.injective
    (((LinearMap.congr_fun ((isContinuationMap_sphere_iff _ _ J 0).1 h) (e.symm 1)).symm).trans
      (map_zero e.symm).symm))

/-- Non-example. In the empty set of structures the sphere has no continuation map. -/
theorem not_isContinuationMap_empty (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (J J' : SphereDiagram.analyticDiagram.StructurePath)
    (m : SphereDiagram.analyticDiagram.homology J f (SphereDiagram.analyticDiagram.spinGenerators s)
      →ₗ[(ZMod 2)[X]]
      SphereDiagram.analyticDiagram.homology J' f
        (SphereDiagram.analyticDiagram.spinGenerators s)) :
    ¬ IsContinuationMap SphereDiagram.analyticDiagram ∅ f s J J' m := by
  rintro ⟨T, K, h, -⟩
  exact (h.2 0 ⟨le_rfl, zero_le_one⟩ 0).1.2

section Positivity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {K K' : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A strip of a family of nearly symmetric structures has no negative multiplicity at a marked
point: the structures are the complex one near the tuples through it. -/
theorem continuationCount_eq_zero_of_neg (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hB : MeetsEveryRegion a b B) {z : S} (hz : z ∈ B) (h : IsStripFamily a b B V g U J J' T K)
    (x y : SymmetricProductSpace S d) {n : ℤ} (hn : n < 0) :
    continuationCount a b z K x y n = 0 :=
  FloerTheory.ContinuationU.continuationCount_eq_zero_of_neg ha hb hB hz h x y hn

/-- The strips of a family depend only on its values for `0 ≤ s ≤ 1`. -/
theorem continuationCount_congr (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = K' s t) (z : S)
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    continuationCount a b z K x y n = continuationCount a b z K' x y n := by
  have hfam : ∀ {L L' : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)},
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, L s t = L' s t) →
        IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) L → IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) L' :=
    fun hL hh => ⟨fun s hs t p v => hL s hs t ▸ hh.1 s hs t p v,
      hh.2.congr fun q hq => by simp only [hL _ hq.1.1]⟩
  have hmod : ∀ φ : WhitneyClass (torus a) (torus b) x y,
      continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ =
        continuationModuli 𝓘(ℝ, Fin d → ℂ) K' (torus a) (torus b) x y φ := fun φ => by
    ext u
    refine and_congr ⟨hfam h, hfam fun s hs t => (h s hs t).symm⟩
      (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun w hw => ?_)
    rw [h _ (MultiplicityPositive.stripCoordinate_mem_Icc hw)]
  simp only [continuationCount, hmod]

end Positivity

section CommutesWithU

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
  (s : Manifold.VectorFieldClass (𝓡 3) Y)
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace D.Surface (D.genus + 1 - 1)))}
  {J J' : D.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}

omit [CompactSpace Y] in
/-- The map of complexes of a family in `U` commutes with `U`, in every flavour. -/
theorem continuationChainMap_comp_lowerLevel (f : Flavour)
    (hK : IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric U J J' T K) :
    continuationChainMap D f s K ∘ₗ lowerLevel (ZMod 2) ↥(D.spinGenerators s) f.levels =
      lowerLevel (ZMod 2) ↥(D.spinGenerators s) f.levels ∘ₗ continuationChainMap D f s K :=
  FloerTheory.ContinuationU.continuationChainMap_comp_lowerLevel D f s hK

omit [CompactSpace Y] in
/-- The map on `CF⁻` is the restriction of that on `CF^∞` and the map on `CF⁺` its quotient. -/
theorem continuationChainMap_minus_and_plus
    (hK : IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric U J J' T K)
    (hfin : ∀ x y : D.spinGenerators s, {n | continuationCount (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1 n ≠ 0}.Finite) :
    (∀ v, continuationChainMap D .infinity s K
        (FloerTheory.LevelMap.levelShift (ZMod 2) _ 0 Flavour.minus.levels
          Flavour.infinity.levels v) =
      FloerTheory.LevelMap.levelShift (ZMod 2) _ 0 Flavour.minus.levels Flavour.infinity.levels
        (continuationChainMap D .minus s K v)) ∧
    ∀ v, continuationChainMap D .plus s K
        (FloerTheory.LevelMap.levelShift (ZMod 2) _ 0 Flavour.infinity.levels
          Flavour.plus.levels v) =
      FloerTheory.LevelMap.levelShift (ZMod 2) _ 0 Flavour.infinity.levels Flavour.plus.levels
        (continuationChainMap D .infinity s K v) :=
  ⟨FloerTheory.ContinuationTests.continuationChainMap_minus_eq_restrict hK hfin,
    FloerTheory.ContinuationTests.continuationChainMap_plus_eq_quotient hK hfin⟩

end CommutesWithU

section GenusOne

open AnalyticDiagramSanity

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)

/-- Value. On the standard diagram of genus one of the sphere the family at the complex structure
counts one strip at the one generator, at multiplicity zero. -/
theorem continuationCount_clifford (x y : (cliffordDiagram hι).Generator) (n : ℤ) :
    continuationCount (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint
      (fun _ _ => complexStructure (cliffordDiagram hι).SymProduct) x.1 y.1 n =
        if n = 0 then 1 else 0 := by
  show continuationCount (range ∘ TorusSphereMaps.lowerCircle)
    (range ∘ TorusSphereMaps.upperCircle) (AngleTorus.mk 1 (Circle.exp (-(π / 2))))
    (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
    (x.1 : SymmetricProductSpace AngleTorus 1) (y.1 : SymmetricProductSpace AngleTorus 1) n = _
  have hgen : ∀ q : (cliffordDiagram hι).Generator,
      (q.1 : SymmetricProductSpace AngleTorus 1) = StabilisedVertex.crossing := fun q => by
    have h : q.1 ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (range ∘ TorusSphereMaps.upperCircle) := q.2
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus] at h
    exact h
  rw [hgen x, hgen y, TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle]
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ StabilisedVertex.crossing with hc
  have hx : StabilisedVertex.crossing ∈ torus (TorusModel.meridian (Circle.exp π)) ∩
      torus (TorusModel.longitude (Circle.exp π)) := by
    rw [TorusModel.torus_inter_torus]; rfl
  have hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) StabilisedVertex.crossing
      StabilisedVertex.crossing c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hev : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension c w = StabilisedVertex.crossing :=
    fun w hw => by simp [c, diskExtension, dif_pos hw]
  have h1 : (1 : Circle) ≠ Circle.exp π := Circle.exp_pi_ne_one.symm
  have h2 : Circle.exp (-(π / 2)) ≠ Circle.exp π := fun h => by
    simpa [Circle.coe_exp] using congrArg (fun u : Circle => (u : ℂ).re) h
  have h0 : HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
      (TorusModel.longitude (Circle.exp π)) (AngleTorus.mk 1 (Circle.exp (-(π / 2))))
      (Quot.mk _ ⟨c, hW⟩) 0 := by
    refine ⟨c, hW, rfl, ∅, 0, fun w hw => ⟨?_, fun h => absurd h (by simp)⟩,
      fun w h => absurd h (by simp), by simp⟩
    rintro ⟨p, hp, k, hk⟩
    rw [hev w hw] at hp
    rw [TorusModel.mk_injective hp] at hk
    exact absurd (congrArg Prod.fst hk) h1.symm
  have huniq : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk
      (TorusModel.meridian (Circle.exp π)) (TorusModel.longitude (Circle.exp π))
      (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (Quot.mk _ ⟨c, hW⟩) m ↔ m = 0 := fun m =>
    ⟨fun h => DiagramClasses.hasClassMultiplicity_unique
      (a := TorusModel.meridian (Circle.exp π)) (b := TorusModel.longitude (Circle.exp π))
      (fun _ h' => h2 h') (fun _ h' => h1 h') h h0, fun h => h ▸ h0⟩
  have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian (Circle.exp π))) (torus (TorusModel.longitude (Circle.exp π)))
      StabilisedVertex.crossing StabilisedVertex.crossing (Quot.mk _ ⟨c, hW⟩) := by
    have hev' : ∀ w ∈ ball (0 : ℂ) 1, diskExtension c w = StabilisedVertex.crossing :=
      fun w hw => hev w (ball_subset_closedBall hw)
    refine ⟨(ContinuationSanity.isAlmostComplexFamily_const_iff _).2
      ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, contMDiffOn_const.congr hev',
      fun w hw => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev').mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  have key : ∀ φ u, u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian (Circle.exp π))) (torus (TorusModel.longitude (Circle.exp π)))
      StabilisedVertex.crossing StabilisedVertex.crossing φ →
        u = c ∧ φ = Quot.mk _ ⟨c, hW⟩ := by
    intro φ u hu
    obtain rfl := (StabilisedVertex.eq_const_of_mem_continuationModuli hu).2
    obtain ⟨-, _, hφ, -⟩ := hu
    exact ⟨rfl, hφ.symm⟩
  unfold continuationCount
  split_ifs with hn
  · subst hn
    have hset : ∀ u, (∃ φ : WhitneyClass (torus (TorusModel.meridian (Circle.exp π)))
        (torus (TorusModel.longitude (Circle.exp π))) StabilisedVertex.crossing
          StabilisedVertex.crossing,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
          (TorusModel.longitude (Circle.exp π)) φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
          (TorusModel.longitude (Circle.exp π)) (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) φ m ↔
            m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
          (torus (TorusModel.meridian (Circle.exp π)))
          (torus (TorusModel.longitude (Circle.exp π))) StabilisedVertex.crossing
          StabilisedVertex.crossing φ) ↔ u = c := fun u =>
      ⟨fun ⟨φ, _, _, hu⟩ => (key φ u hu).1, fun h =>
        ⟨_, TorusModel.isMaslovIndex_iff hx hx _, huniq, h ▸ hmem⟩⟩
    exact (congrArg (fun W : Set _ => (W.ncard : ZMod 2)) (Set.ext hset : _ = {c})).trans (by simp)
  · refine (congrArg (fun W : Set _ => (W.ncard : ZMod 2)) (eq_empty_of_forall_notMem ?_)).trans
      (by simp)
    rintro u ⟨φ, -, hm, hu⟩
    exact hn ((hm 0).1 ((key φ u hu).2 ▸ h0)).symm

/-- Example and values on a diagram of genus one: in the set whose one member is the complex
structure the continuation map from the path at it to itself is the identity, and no other map is
one. -/
theorem isContinuationMap_clifford_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (m : (cliffordDiagram hι).homology (fun _ => complexStructure (cliffordDiagram hι).SymProduct) f
        ((cliffordDiagram hι).spinGenerators s) →ₗ[(ZMod 2)[X]]
      (cliffordDiagram hι).homology (fun _ => complexStructure (cliffordDiagram hι).SymProduct) f
        ((cliffordDiagram hι).spinGenerators s)) :
    IsContinuationMap (cliffordDiagram hι) {complexStructure (cliffordDiagram hι).SymProduct} f s
      (fun _ => complexStructure (cliffordDiagram hι).SymProduct)
      (fun _ => complexStructure (cliffordDiagram hι).SymProduct) m ↔ m = LinearMap.id := by
  obtain ⟨hU⟩ := InvarianceSanity.spinGenerators_cliffordDiagram hι s |>.1
  have : Subsingleton ((cliffordDiagram hι).spinGenerators s) :=
    ⟨fun p q => Subtype.ext ((hU.uniq p.1).trans (hU.uniq q.1).symm)⟩
  constructor
  · rintro ⟨T, K, hK, -, hind⟩
    rw [continuationChainMap_eq_id _ f s K fun x y n =>
      (continuationCount_congr (fun r hr t => (hK.2 r hr t).1.2) _ _ _ _).trans
        (continuationCount_clifford hι x.1 y.1 n)] at hind
    exact LevelMapSanity.inducesOnHomology_unique hind LevelMapSanity.inducesOnHomology_id
  · rintro rfl
    refine ⟨1, fun _ _ => complexStructure (cliffordDiagram hι).SymProduct,
      (isStripFamily_const_iff (cliffordDiagram hι).exists_isNearlySymmetric.choose_spec.1).2
        ⟨ConjugateTorus.isNearlySymmetric_complexPath (cliffordDiagram hι) rfl, fun _ _ => rfl⟩,
      StabilisedVertex.isRegularStripFamily, ?_⟩
    rw [continuationChainMap_eq_id _ f s _ fun x y n => continuationCount_clifford hι x.1 y.1 n]
    exact LevelMapSanity.inducesOnHomology_id

/-- In every larger set, so without a restriction on the set, the identity is still one. -/
theorem isContinuationMap_clifford_univ (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsContinuationMap (cliffordDiagram hι) univ f s
      (fun _ => complexStructure (cliffordDiagram hι).SymProduct)
      (fun _ => complexStructure (cliffordDiagram hι).SymProduct) LinearMap.id :=
  FloerTheory.ContinuationTests.isContinuationMap_mono
    ((isContinuationMap_clifford_iff hι f s _).2 rfl) (subset_univ _)

/-- Value. The map of complexes of the family at the complex structure is the identity. -/
theorem continuationChainMap_clifford (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    continuationChainMap (cliffordDiagram hι) f s
      (fun _ _ => complexStructure (cliffordDiagram hι).SymProduct) = LinearMap.id := by
  obtain ⟨hU⟩ := InvarianceSanity.spinGenerators_cliffordDiagram hι s |>.1
  have : Subsingleton ((cliffordDiagram hι).spinGenerators s) :=
    ⟨fun p q => Subtype.ext ((hU.uniq p.1).trans (hU.uniq q.1).symm)⟩
  exact continuationChainMap_eq_id _ f s _ fun x y n => continuationCount_clifford hι x.1 y.1 n

/-- Non-example on a diagram of genus one: zero is no continuation map on `ĤF`, whose one class
is not zero. -/
theorem not_isContinuationMap_clifford_zero
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsContinuationMap (cliffordDiagram hι) {complexStructure (cliffordDiagram hι).SymProduct}
      .hat s (fun _ => complexStructure (cliffordDiagram hι).SymProduct)
      (fun _ => complexStructure (cliffordDiagram hι).SymProduct) 0 := by
  intro h
  rw [isContinuationMap_clifford_iff] at h
  obtain ⟨⟨hU⟩, hs⟩ := InvarianceSanity.spinGenerators_cliffordDiagram hι s
  have hc : ∀ (x y : (cliffordDiagram hι).spinGenerators s) n,
      levelCount SymmetricProductSpace.mk (range ∘ (cliffordDiagram hι).lower)
        (range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).basepoint
        (fun _ => complexStructure (cliffordDiagram hι).SymProduct) x.1.1 y.1.1 n = 0 := by
    intro x y n
    have hx := x.1.2
    have hy := y.1.2
    change x.1.1 ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle) at hx
    change y.1.1 ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle) at hy
    show levelCount SymmetricProductSpace.mk (range ∘ TorusSphereMaps.lowerCircle)
      (range ∘ TorusSphereMaps.upperCircle) (AngleTorus.mk 1 (Circle.exp (-(π / 2))))
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) x.1.1 y.1.1 n = 0
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle] at hx hy ⊢
    exact FlavourSanity.levelCount_threeSphere _ _ hx hy n
  let g : (cliffordDiagram hι).spinGenerators s := ⟨hU.default, hs ▸ Set.mem_univ _⟩
  let _ : Unique ((cliffordDiagram hι).spinGenerators s) :=
    { default := g, uniq := fun p => Subtype.ext (hU.uniq p.1) }
  obtain ⟨e, -⟩ := FlavourValues.exists_addEquiv (L := Flavour.hat.levels) hc
  have hz : ∀ v, v = (0 : levelHomology _ Flavour.hat.levels) := fun v =>
    (LinearMap.congr_fun h v).symm
  have h1 := congrArg (fun w => e w ⟨0, rfl⟩) (hz (e.symm (Finsupp.single ⟨0, rfl⟩ 1)))
  simp only [AddEquiv.apply_symm_apply, Finsupp.single_eq_same] at h1
  exact one_ne_zero (α := ZMod 2) (h1.trans (DFunLike.congr_fun (map_zero e) _))

end GenusOne

/-! ### Moving families and strips of higher index -/

section Moving

open ShearFamily (shearField shearField_zero shearField_crossing_injective)
open FloerTheory.StripExamples (symFamily shearDiagram shearPath shearMotion)

/-- Example with infinitely many strips. Between the real axis and the unit circle without `-i` of
the plane the complex structure is regular, with the translates of the bigon as infinitely many
strips in a class of index one: only the index zero asks finiteness. -/
theorem isRegularStripFamily_symBigon :
    IsRegularStripFamily (fun _ : Fin 1 => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) symFamily ∧
      ∃ x ∈ torus (fun _ : Fin 1 => {w : ℂ | w.im = 0}) ∩
          torus (fun _ : Fin 1 => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}),
        ∃ y ∈ torus (fun _ : Fin 1 => {w : ℂ | w.im = 0}) ∩
            torus (fun _ : Fin 1 => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}),
          ∃ φ : WhitneyClass (torus fun _ : Fin 1 => {w : ℂ | w.im = 0})
              (torus fun _ : Fin 1 => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) x y,
            HasClassMaslovIndex SymmetricProductSpace.mk (fun _ : Fin 1 => {w : ℂ | w.im = 0})
              (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) φ 1 ∧
            ¬ (continuationModuli 𝓘(ℝ, Fin 1 → ℂ) symFamily
              (torus fun _ : Fin 1 => {w : ℂ | w.im = 0})
              (torus fun _ : Fin 1 => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) x y φ).Finite :=
  ⟨⟨FloerTheory.StripExamples.isTransverseStripFamily_symBigon,
      fun _ hx _ hy φ hφ => FloerTheory.StripExamples.finite_symBigon hx hy φ hφ⟩,
    FloerTheory.StripExamples.exists_infinite_symBigon⟩

/-- Example of a regular family that varies with the time, with a strip. -/
theorem isRegularStripFamily_moving :
    IsRegularStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearMotion ∧
      shearMotion 0 0 ≠ shearMotion 0 1 ∧
      ∃ (x : shearDiagram.Generator) (φ : WhitneyClass (torus (range ∘ shearDiagram.lower))
          (torus (range ∘ shearDiagram.upper)) x.1 x.1),
        (continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearMotion
          (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 x.1
          φ).Nonempty :=
  ⟨FloerTheory.StripExamples.isRegularStripFamily_shear, fun h => zero_ne_one (α := ℝ) (by
      simpa using shearField_crossing_injective (congrFun h TorusShear.crossing)),
    FloerTheory.StripExamples.exists_shear_strip⟩

/-- Example between two different paths: in the set of the sheared structures the moving family
gives a bijective continuation map, in every flavour and structure. -/
theorem exists_bijective_isContinuationMap_moving (f : Flavour)
    (s : StabilisationExample.baseSphere.SpinClass) :
    shearPath 0 ≠ shearPath 1 ∧
      ∃ m : shearDiagram.homology (shearPath 0) f (shearDiagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
          shearDiagram.homology (shearPath 1) f (shearDiagram.spinGenerators s),
        Function.Bijective m ∧
          IsContinuationMap shearDiagram (range shearField) f s (shearPath 0) (shearPath 1) m :=
  ⟨fun h => zero_ne_one (shearField_crossing_injective
      (congrFun (congrFun h 0) TorusShear.crossing)),
    FloerTheory.StripExamples.exists_bijective_isContinuationMap_shear f s⟩

/-- Non-example. In the set of the complex structure alone no map continues the first of these
paths to the second. -/
theorem not_isContinuationMap_moving_singleton (f : Flavour)
    (s : StabilisationExample.baseSphere.SpinClass)
    (m : shearDiagram.homology (shearPath 0) f (shearDiagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
      shearDiagram.homology (shearPath 1) f (shearDiagram.spinGenerators s)) :
    ¬ IsContinuationMap shearDiagram {shearField 0} f s (shearPath 0) (shearPath 1) m := by
  rintro ⟨T, K, hK, -⟩
  have h : shearField 1 = shearField 0 :=
    (mem_of_isStripFamily hK 0 ⟨le_rfl, zero_le_one⟩).2
  exact one_ne_zero (shearField_crossing_injective (congrFun h TorusShear.crossing))

end Moving

end FloerAnalysis.NaturalityContinuationSanity

namespace Supplements.ContinuationSanity

open Complex FloerAnalysis HeegaardFloer Polynomial Set TwoPlanes
open scoped ComplexConjugate Manifold

/-- Value. For a real polynomial `q` let the complex structure on the pairs of a point of each of
two planes be `(v, w) ↦ (i v, i w + 2 i c v̄)`, where `c` is the value of `q` at
`tanh (π (t + i - i s) / 4)`.  Then the strips of index zero from `{-1, 1}` to `{1, -1}` between the
real axes and the circles without `-i` are as many as the roots of `q - 1` between `-1` and `1`, all
with multiplicity one at `i / 2`. -/
theorem continuationCount_strips (q : ℝ[X]) :
    (∀ (s t : ℝ) (p v : Fin 2 → ℂ),
      strips q s t (SymmetricProductSpace.mk ![Sum.inl (p 0), Sum.inr (p 1)])
          (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
            (fun p => SymmetricProductSpace.mk ![Sum.inl (p 0), Sum.inr (p 1)]) p v) =
        mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
          (fun p => SymmetricProductSpace.mk ![Sum.inl (p 0), Sum.inr (p 1)]) p
          ![I * v 0, I * v 1 +
            2 * I * aeval (Complex.tanh (Real.pi / 4 * (t + I * (1 - s)))) q * conj (v 0)]) ∧
      ∀ n : ℤ, continuationCount ![Sum.inl '' {w | w.im = 0}, Sum.inr '' {w | w.im = 0}]
          ![Sum.inl '' {w | ‖w‖ = 1 ∧ w ≠ -I}, Sum.inr '' {w | ‖w‖ = 1 ∧ w ≠ -I}]
          (Sum.inl (I / 2)) (strips q) (SymmetricProductSpace.mk ![Sum.inl (-1), Sum.inr 1])
          (SymmetricProductSpace.mk ![Sum.inl 1, Sum.inr (-1)]) n =
        if n = 1 then ({r : ℝ | r ∈ Ioo (-1 : ℝ) 1 ∧ q.eval r = 1}.ncard : ZMod 2) else 0 := by
  refine ⟨strips_place q, fun n => ?_⟩
  change continuationCount (copies line) (copies arc) (Sum.inl (I / 2)) (strips q) (place ![-1, 1])
    (place ![1, -1]) n = _
  have h : ∀ φ : WhitneyClass (torus (copies line)) (torus (copies arc)) (place ![-1, 1])
      (place ![1, -1]), (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (copies line)
        (copies arc) (Sum.inl (I / 2)) φ m ↔ m = n) ↔ n = 1 := fun φ =>
    ⟨fun h => ((h 1).1 ((hasClassMultiplicity_iff φ).2 rfl)).symm,
      fun h m => h ▸ hasClassMultiplicity_iff φ⟩
  simp only [continuationCount, hasClassMaslovIndex_iff, continuationModuli_strips, h,
    implies_true, true_and]
  split_ifs with hn
  · rw [← ncard_solution]
    congr 2
    ext U
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨Quot.mk _ ⟨_, isWhitneyDisk_bigonPair⟩, hn, h⟩⟩
  · simp [hn]

/-- Value. For `q = 1 + X` there is one strip. -/
theorem continuationCount_one_strip :
    continuationCount ![Sum.inl '' {w | w.im = 0}, Sum.inr '' {w | w.im = 0}]
      ![Sum.inl '' {w | ‖w‖ = 1 ∧ w ≠ -I}, Sum.inr '' {w | ‖w‖ = 1 ∧ w ≠ -I}] (Sum.inl (I / 2))
      (strips (1 + X)) (SymmetricProductSpace.mk ![Sum.inl (-1), Sum.inr 1])
      (SymmetricProductSpace.mk ![Sum.inl 1, Sum.inr (-1)]) 1 = 1 := by
  have h : {r : ℝ | r ∈ Ioo (-1 : ℝ) 1 ∧ (1 + X : ℝ[X]).eval r = 1} = {0} := by
    ext r
    simp +contextual
  rw [(continuationCount_strips _).2, if_pos rfl, h, ncard_singleton, Nat.cast_one]

/-- Value. For `q = 3 / 4 + X ^ 2` there are two strips, in one class, which cancel. -/
theorem continuationCount_two_strips :
    continuationCount ![Sum.inl '' {w | w.im = 0}, Sum.inr '' {w | w.im = 0}]
      ![Sum.inl '' {w | ‖w‖ = 1 ∧ w ≠ -I}, Sum.inr '' {w | ‖w‖ = 1 ∧ w ≠ -I}] (Sum.inl (I / 2))
      (strips (C (3 / 4) + X ^ 2)) (SymmetricProductSpace.mk ![Sum.inl (-1), Sum.inr 1])
      (SymmetricProductSpace.mk ![Sum.inl 1, Sum.inr (-1)]) 1 = 0 := by
  have h : {r : ℝ | r ∈ Ioo (-1 : ℝ) 1 ∧ (C (3 / 4) + X ^ 2 : ℝ[X]).eval r = 1} =
      {1 / 2, -1 / 2} := by
    ext r
    simp only [mem_ofPred_eq, eval_add, eval_C, eval_pow, eval_X, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      have h1 : (r - 1 / 2) * (r - -1 / 2) = 0 := by linarith
      exact (mul_eq_zero.1 h1).imp sub_eq_zero.1 sub_eq_zero.1
    · rintro (rfl | rfl) <;> norm_num
  rw [(continuationCount_strips _).2, if_pos rfl, h, ncard_pair (by norm_num)]
  rfl

/-- Value. No strip runs from `{1, -1}` to `{-1, 1}`. -/
theorem continuationCount_strips_reversed (q : ℝ[X]) (n : ℤ) :
    continuationCount ![Sum.inl '' {w | w.im = 0}, Sum.inr '' {w | w.im = 0}]
      ![Sum.inl '' {w | ‖w‖ = 1 ∧ w ≠ -I}, Sum.inr '' {w | ‖w‖ = 1 ∧ w ≠ -I}] (Sum.inl (I / 2))
      (strips q) (SymmetricProductSpace.mk ![Sum.inl 1, Sum.inr (-1)])
      (SymmetricProductSpace.mk ![Sum.inl (-1), Sum.inr 1]) n = 0 := by
  change continuationCount (copies line) (copies arc) (Sum.inl (I / 2)) (strips q) (place ![1, -1])
    (place ![-1, 1]) n = 0
  simp [continuationCount, continuationModuli_strips_reversed]

end Supplements.ContinuationSanity

end
