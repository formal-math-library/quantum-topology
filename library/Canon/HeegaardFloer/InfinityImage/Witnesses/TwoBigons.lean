/-
The signed counts of discs on a diagram of the product of the sphere and the circle.
-/
import Canon.HeegaardFloer.InfinityImage.Witnesses.OneArrow
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PointTwist
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Models.FurtherTheory.FloerCount.DiskSigns
import Canon.Models.FurtherTheory.SpinClass.FingerGradientCompatible

/-!
# Signed counts on the two bigons

The diagram of genus one of `S² × S¹` with two crossings has two bigons from one to the other off
the basepoint.  For the complex structure each has one holomorphic disc up to translation, so over
the integers the coefficient is the sum of two signs.  Twisting a system of orientations by the
multiplicity at a point of one bigon changes one of the signs.  So one of two systems of
orientations counts zero and the other `2` or `-2`.

## Main results

* `FloerAnalysis.TwoBigons.exists_orientations`: the two systems.
* `FloerAnalysis.TwoBigons.exists_pieces`: the parts of a degree of `HF⁺` and `HF^∞` for each.
* `FloerAnalysis.TwoBigons.exists_spinGenerators`: the two generators have one class.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerTheory.SphereCircleVertex

noncomputable section

namespace FloerAnalysis.TwoBigons

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Two points of the two tori of the curves `a` and `b` and two classes of discs from the first to
the second whose domains are embedded bigons with one value at `p`, all other classes of
non-negative domain being constant; the index of a class is the difference of the heights and its
multiplicity at `z` is zero. -/
structure BigonPair (a b : Fin 1 → Set AngleTorus) (z : AngleTorus) where
  /-- The point where the bigons begin. -/
  start : ↥(torus a ∩ torus b)
  /-- The point where they end. -/
  finish : ↥(torus a ∩ torus b)
  /-- The two classes. -/
  bigon : Bool → WhitneyClass (torus a) (torus b) start.1 finish.1
  /-- Their domains. -/
  domain : Bool → AngleTorus → ℤ
  /-- The height of a point. -/
  height : ↥(torus a ∩ torus b) → ℤ
  /-- A point in the first bigon. -/
  point : AngleTorus
  /-- The heights are one and zero. -/
  height_eq : height start = 1 ∧ height finish = 0
  /-- There are no other points. -/
  eq_or_eq : ∀ x, x = start ∨ x = finish
  /-- The classes have these domains. -/
  isDomain : ∀ k, IsDomain a b (bigon k) (domain k)
  /-- They are known by them. -/
  eq_of_isDomain : ∀ k (ψ : WhitneyClass (torus a) (torus b) start.1 finish.1),
    IsDomain a b ψ (domain k) → ψ = bigon k
  /-- The domains are embedded bigons. -/
  exists_model : ∀ k, ∃ M : NICE.BigonModel a b start.1 finish.1,
    (∀ q ∈ offCurves a b, q ∈ M.chart.param '' ball 0 1 → domain k q = 1) ∧
      ∀ q ∈ offCurves a b, q ∉ M.chart.param '' closedBall 0 1 → domain k q = 0
  /-- The point is in one of them. -/
  domain_point : point ∈ offCurves a b ∧ domain false point = 1 ∧ domain true point = 0
  /-- Only these classes from the first point to the second have a non-negative domain. -/
  eq_or_eq_of_nonneg : ∀ (ψ : WhitneyClass (torus a) (torus b) start.1 finish.1)
    (g : AngleTorus → ℤ), IsDomain a b ψ g → (∀ q ∈ offCurves a b, 0 ≤ g q) →
      ψ = bigon false ∨ ψ = bigon true
  /-- The index of a class. -/
  isMaslovIndex_iff : ∀ (x y : ↥(torus a ∩ torus b))
    (ψ : WhitneyClass (torus a) (torus b) x.1 y.1) (μ : ℤ),
    IsMaslovIndex a b ψ μ ↔ μ = height x - height y
  /-- The multiplicity of a class at the basepoint. -/
  multiplicity_iff : ∀ (x y : ↥(torus a ∩ torus b))
    (ψ : WhitneyClass (torus a) (torus b) x.1 y.1) (n : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk a b z ψ n ↔ n = 0

/-- The basepoint is off the curves. -/
theorem torusBasepoint_mem : SphereCircleFinger.torusBasepoint ∈
    offCurves (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) := by
  have h := SphereCircleFinger.inclusion_torusBasepoint_mem.2
  rintro (h' | h') <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 h'
  · refine h (Or.inl (mem_iUnion_of_mem k ⟨u * SphereCircleFinger.half, ?_⟩))
    rw [← SphereCircleFinger.inclusion_comp_lowerCurve k]
    exact congrArg SphereCircleFinger.inclusion ((congrArg (TorusSlopes.flat k) (by
      rw [mul_assoc, SphereCircleFinger.half_mul_half, mul_one])).trans hu)
  · refine h (Or.inr (mem_iUnion_of_mem k ⟨u * SphereCircleFinger.half, ?_⟩))
    rw [← SphereCircleFinger.inclusion_comp_upperCurve k]
    exact congrArg SphereCircleFinger.inclusion ((congrArg (SineBigon.wave 1 k) (by
      rw [mul_assoc, SphereCircleFinger.half_mul_half, mul_one])).trans hu)

/-- Every domain vanishes at the basepoint. -/
theorem domain_torusBasepoint {x y : SineBigon.Gen}
    {ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ SineBigon.wave 1)) x.1 y.1}
    {f : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) ψ f) :
    f SphereCircleFinger.torusBasepoint = 0 := by
  have hd : bigonDifference SphereCircleFinger.torusBasepoint = 0 := by
    simp [bigonDifference, torusBasepoint_notMem.1, torusBasepoint_notMem.2]
  have hloop : ∀ {x : SineBigon.Gen} {ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ SineBigon.wave 1)) x.1 x.1} {f : AngleTorus → ℤ},
      IsDomain (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) ψ f →
        f SphereCircleFinger.torusBasepoint = 0 := fun hf => by
    obtain ⟨m, hm⟩ := domain_loop hf
    rw [hm _ torusBasepoint_mem, hd, mul_zero]
  obtain ⟨f₁, hf₁, h₁⟩ := exists_domain_upper
  have h0 := (h₁ _ torusBasepoint_mem).2 torusBasepoint_notMem.1
  rcases SineBigon.eq_upperGen_or_eq_lowerGen x with rfl | rfl <;>
    rcases SineBigon.eq_upperGen_or_eq_lowerGen y with rfl | rfl
  · exact hloop hf
  · obtain ⟨m, hm⟩ := domain_upperGen hf
    exact (hm _ torusBasepoint_mem).2.2 torusBasepoint_notMem.1 torusBasepoint_notMem.2
  · have := hloop (isDomain_juxtapose SineBigon.lowerGen.2 SineBigon.upperGen.2
      SineBigon.lowerGen.2 hf hf₁)
    rwa [Pi.add_apply, h0, add_zero] at this
  · exact hloop hf

/-- The meridian and the wave have such a pair. -/
theorem nonempty_bigonPair {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
    (hb : b = range ∘ SineBigon.wave 1) :
    Nonempty (BigonPair a b SphereCircleFinger.torusBasepoint) := by
  classical
  subst ha hb
  obtain ⟨⟨f, M, hf, hfv, hf₁, hf₀⟩, g, N, hg, hgv, hg₁, hg₀⟩ := exists_bigonPair
  obtain ⟨⟨p, hp, hpu⟩, -⟩ := exists_mem_regions
  obtain ⟨f', hf', hv'⟩ := exists_domain_upper
  refine ⟨{
    start := SineBigon.upperGen
    finish := SineBigon.lowerGen
    bigon := fun k => cond k (SineBigon.reflectClass SineBigon.bigonClass) SineBigon.bigonClass
    domain := fun k => cond k g f
    height := SineBigon.crossingHeight
    point := p
    height_eq := ⟨by simp, by simp⟩
    eq_or_eq := SineBigon.eq_upperGen_or_eq_lowerGen
    isDomain := fun k => by cases k; exacts [hf, hg]
    eq_of_isDomain := fun k ψ h => by
      cases k
      exacts [eq_of_domain_eq h hf fun _ _ => rfl, eq_of_domain_eq h hg fun _ _ => rfl]
    exists_model := fun k => by cases k; exacts [⟨M, hf₁, hf₀⟩, ⟨N, hg₁, hg₀⟩]
    domain_point := ⟨hp, (hf.eqOn hf' hp).trans ((hv' p hp).1 hpu), (hgv p hp).2 hpu⟩
    eq_or_eq_of_nonneg := fun ψ g h h0 => eq_or_eq_of_nonneg_domain h h0
    isMaslovIndex_iff := SineBigon.isMaslovIndex_iff_height
    multiplicity_iff := fun x y ψ n => ?_ }⟩
  obtain ⟨h, hh⟩ := FloerAnalysis.exists_isDomain ψ
  exact (hh _ torusBasepoint_mem n).trans (by rw [domain_torusBasepoint hh])

/-- The constant path at the complex structure. -/
def path : torusDiagram.StructurePath :=
  complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1)

/-- The pair of the diagram. -/
theorem nonempty_bigonPair_diagram : Nonempty (BigonPair (range ∘ torusDiagram.lower)
    (range ∘ torusDiagram.upper) torusDiagram.basepoint) :=
  nonempty_bigonPair circles_eq.1 circles_eq.2

variable (P : BigonPair (range ∘ torusDiagram.lower) (range ∘ torusDiagram.upper)
  torusDiagram.basepoint)

/-- Each of the two bigons has one disc for the complex structure, with a sign. -/
theorem exists_disc (k : Bool) : ∃ O, unparametrizedModuli
      𝓘(ℝ, Fin (torusDiagram.genus + 1 - 1) → ℂ) path (torus (range ∘ torusDiagram.lower))
      (torus (range ∘ torusDiagram.upper)) P.start.1 P.finish.1 (P.bigon k) = {O} ∧
    ∀ or : torusDiagram.Orientations, ∃ ε : ℤˣ,
      CoherentOrientation.diskSign or (x := P.start) (y := P.finish) path (P.bigon k) O = ε := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hd : 0 < torusDiagram.genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data torusDiagram hd
  obtain ⟨M, hM₁, hM₀⟩ := P.exists_model k
  obtain ⟨⟨O, hO⟩, hreg⟩ := FurtherTheory.FloerCount.exists_eq_singleton_of_bigonModel A hp
    ENNReal.ofNat_ne_top (x := P.start) (y := P.finish) (P.isDomain k) (P.eq_of_isDomain k) M hM₁
    hM₀
  refine ⟨O, hO, fun or => ?_⟩
  rcases FurtherTheory.FloerCount.diskSign_eq_one_or_of_isRegularDisc A hp ENNReal.ofNat_ne_top
    (fun K hK => hK) or A.isPath_complexStructurePath (x := P.start) (y := P.finish)
    ((P.isMaslovIndex_iff _ _ _ 1).2 (by rw [P.height_eq.1, P.height_eq.2]; rfl)) hreg
    (hO.ge rfl) with h | h
  exacts [⟨1, h⟩, ⟨-1, h⟩]

/-- The two classes differ. -/
theorem bigon_ne : P.bigon false ≠ P.bigon true := fun h => by
  obtain ⟨hp, h1, h0⟩ := P.domain_point
  have := (P.isDomain false).eqOn (h ▸ P.isDomain true) hp
  omega

/-- A class from the first point to the second with a disc is one of the two. -/
theorem eq_or_eq_of_nonempty
    {ψ : WhitneyClass (torus (range ∘ torusDiagram.lower)) (torus (range ∘ torusDiagram.upper))
      P.start.1 P.finish.1}
    (h : (unparametrizedModuli 𝓘(ℝ, Fin (torusDiagram.genus + 1 - 1) → ℂ) path
      (torus (range ∘ torusDiagram.lower)) (torus (range ∘ torusDiagram.upper)) P.start.1
      P.finish.1 ψ).Nonempty) : ψ = P.bigon false ∨ ψ = P.bigon true := by
  have hd : 0 < torusDiagram.genus + 1 - 1 := Nat.one_pos
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed torusDiagram hd)
  obtain ⟨O, v, hv, -⟩ := h
  obtain ⟨g, hg, hg0, -⟩ := (hG (AnalyticBridge.data torusDiagram hd) path
    (AnalyticBridge.data torusDiagram hd).isPath_complexStructurePath P.start P.finish ψ).1 v hv
  exact P.eq_or_eq_of_nonneg ψ g hg hg0

open Classical in
/-- Over the integers the coefficient from the first point to the second at the multiplicity zero
is the sum of the signs of the two discs, and the others vanish. -/
theorem integralCoefficients_eq {O : Bool → Set C(closedBall (0 : ℂ) 1, torusDiagram.SymProduct)}
    (hO : ∀ k, unparametrizedModuli 𝓘(ℝ, Fin (torusDiagram.genus + 1 - 1) → ℂ) path
      (torus (range ∘ torusDiagram.lower)) (torus (range ∘ torusDiagram.upper)) P.start.1
      P.finish.1 (P.bigon k) = {O k})
    (or : torusDiagram.Orientations) (G : Set torusDiagram.Generator) (x y : G) (n : ℤ) :
    integralCoefficients or path G x y n = if x.1 = P.start ∧ y.1 = P.finish ∧ n = 0 then
      CoherentOrientation.diskSign or (x := P.start) (y := P.finish) path (P.bigon false)
          (O false) +
        CoherentOrientation.diskSign or (x := P.start) (y := P.finish) path (P.bigon true)
          (O true) else 0 := by
  have hcount : ∀ φ : WhitneyClass (torus (range ∘ torusDiagram.lower))
      (torus (range ∘ torusDiagram.upper)) x.1.1 y.1.1,
      AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
        (range ∘ torusDiagram.lower) (range ∘ torusDiagram.upper) torusDiagram.basepoint φ n ↔
      P.height x.1 - P.height y.1 = 1 ∧ n = 0 := fun φ =>
    ⟨fun h => ⟨((P.isMaslovIndex_iff _ _ φ 1).1 ((h.1 1).2 rfl)).symm,
      (P.multiplicity_iff _ _ φ n).1 ((h.2 n).2 rfl)⟩,
      fun h => ⟨fun μ => (P.isMaslovIndex_iff _ _ φ μ).trans (by rw [h.1]),
        fun k => (P.multiplicity_iff _ _ φ k).trans (by rw [h.2])⟩⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  by_cases h : x = P.start ∧ y = P.finish ∧ n = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    unfold integralCoefficients integralCoefficients.model AnalyticDiagram.integralHomology.count
    rw [if_neg (lt_irrefl 0)]
    refine (finsum_eq_sum_of_support_subset _ (s := {P.bigon false, P.bigon true})
      fun φ hφ => ?_).trans ((Finset.sum_pair (bigon_ne P)).trans (congrArg₂ (· + ·) ?_ ?_))
    · by_contra hne
      refine hφ (ite_eq_right_iff.2 fun _ => ?_)
      refine (finsum_mem_congr (not_nonempty_iff_eq_empty.1 fun h => hne ?_) fun _ _ =>
        rfl).trans finsum_mem_empty
      exact Finset.mem_insert.2 ((eq_or_eq_of_nonempty P h).imp_right Finset.mem_singleton.2)
    · exact (if_pos ((hcount _).2 ⟨by rw [P.height_eq.1, P.height_eq.2]; rfl, rfl⟩)).trans
        ((finsum_mem_congr (hO _) fun _ _ => rfl).trans finsum_mem_singleton)
    · exact (if_pos ((hcount _).2 ⟨by rw [P.height_eq.1, P.height_eq.2]; rfl, rfl⟩)).trans
        ((finsum_mem_congr (hO _) fun _ _ => rfl).trans finsum_mem_singleton)
  · rw [if_neg h]
    unfold integralCoefficients integralCoefficients.model AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h ?_
    obtain ⟨h1, rfl⟩ := (hcount φ).1 hφ
    have h2 : P.height x = P.height y + 1 := sub_eq_iff_eq_add'.1 h1
    obtain ⟨hs, hf⟩ := P.height_eq
    rcases P.eq_or_eq x with rfl | rfl <;> rcases P.eq_or_eq y with rfl | rfl <;>
      first | exact ⟨rfl, rfl, rfl⟩ | simp [hs, hf] at h2

/-- So over the integers the complex has one arrow, the sum of the signs of the two discs. -/
theorem isOneArrow {O : Bool → Set C(closedBall (0 : ℂ) 1, torusDiagram.SymProduct)}
    (hO : ∀ k, unparametrizedModuli 𝓘(ℝ, Fin (torusDiagram.genus + 1 - 1) → ℂ) path
      (torus (range ∘ torusDiagram.lower)) (torus (range ∘ torusDiagram.upper)) P.start.1
      P.finish.1 (P.bigon k) = {O k})
    {or : torusDiagram.Orientations} {m : ℤ}
    (hm : CoherentOrientation.diskSign or (x := P.start) (y := P.finish) path (P.bigon false)
        (O false) + CoherentOrientation.diskSign or (x := P.start) (y := P.finish) path
          (P.bigon true) (O true) = m)
    {G : Set torusDiagram.Generator} (hG : ∀ x, x ∈ G) :
    OneArrow.IsOneArrow (integralCoefficients or path G) ⟨P.start, hG _⟩ ⟨P.finish, hG _⟩ m where
  ne h := by
    have he : P.start = P.finish := congrArg Subtype.val h
    have := he ▸ P.height_eq
    omega
  eq_or_eq x := (P.eq_or_eq x.1).imp Subtype.ext Subtype.ext
  count_eq := by rw [integralCoefficients_eq P hO, if_pos ⟨rfl, rfl, rfl⟩, hm]
  eq_zero x y n h := by
    rw [integralCoefficients_eq P hO,
      if_neg fun h' => h ⟨Subtype.ext h'.1, Subtype.ext h'.2.1, h'.2.2⟩]

/-- **Two systems of orientations with different counts**: in one the two discs cancel, in the
other they have the same sign. -/
theorem exists_orientations : ∃ (or or' : torusDiagram.Orientations) (ε : ℤˣ),
    ∀ {G : Set torusDiagram.Generator} (hG : ∀ x, x ∈ G),
      OneArrow.IsOneArrow (integralCoefficients or path G) ⟨P.start, hG _⟩ ⟨P.finish, hG _⟩ 0 ∧
        OneArrow.IsOneArrow (integralCoefficients or' path G) ⟨P.start, hG _⟩ ⟨P.finish, hG _⟩
          (2 * (ε : ℤ)) := by
  choose O hO hs using exists_disc P
  obtain ⟨o⟩ := torusDiagram.nonempty_orientations
  obtain ⟨s₀, h₀⟩ := hs false o
  obtain ⟨s₁, h₁⟩ := hs true o
  obtain ⟨hc, he, hce⟩ := DiagramClasses.isCurveFamily_and_crosses torusDiagram.isDiagram
    (a := torusDiagram.lower) (b := torusDiagram.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hp, hp₁, hp₀⟩ := P.domain_point
  have hq : torusDiagram.basepoint ∈ offCurves (range ∘ torusDiagram.lower)
      (range ∘ torusDiagram.upper) :=
    (congrArg₂ (fun a b => SphereCircleFinger.torusBasepoint ∈ offCurves a b) circles_eq.1
      circles_eq.2).mpr torusBasepoint_mem
  have : PreconnectedSpace torusDiagram.Surface := inferInstanceAs (PreconnectedSpace AngleTorus)
  let o' : torusDiagram.Orientations := FloerTheory.PointTwist.twist hc he hce hp hq o
  have hz : ∀ k, P.domain k torusDiagram.basepoint = 0 := fun k =>
    (P.multiplicity_iff _ _ (P.bigon k) _).1 ((P.isDomain k _ hq _).2 rfl)
  have key : ∀ k, CoherentOrientation.diskSign o' (x := P.start) (y := P.finish) path (P.bigon k)
      (O k) = FloerTheory.PointTwist.parity P.point torusDiagram.basepoint (P.bigon k) *
        CoherentOrientation.diskSign o (x := P.start) (y := P.finish) path (P.bigon k) (O k) :=
    fun k => FloerTheory.PointTwist.diskSign_twist hc he hce hp hq (by
      obtain ⟨ε, hε⟩ := hs k o
      rw [hε]
      exact ε.ne_zero)
  have k₀ := key false
  have k₁ := key true
  rw [FloerTheory.PointTwist.parity_eq hp hq (P.isDomain false), hp₁, hz, h₀] at k₀
  rw [FloerTheory.PointTwist.parity_eq hp hq (P.isDomain true), hp₀, hz, h₁] at k₁
  rcases eq_or_ne s₀ s₁ with rfl | h
  · exact ⟨o', o, s₀, fun hG => ⟨isOneArrow P hO (by rw [k₀, k₁]; simp) hG,
      isOneArrow P hO (by rw [h₀, h₁, two_mul]) hG⟩⟩
  · obtain rfl := Int.units_ne_iff_eq_neg.1 h
    exact ⟨o, o', s₁, fun hG => ⟨isOneArrow P hO (by rw [h₀, h₁]; simp) hG,
      isOneArrow P hO (by rw [k₀, k₁]; simp [two_mul]) hG⟩⟩

/-- In a relative grading without indeterminacy the first point is one degree higher. -/
theorem degree_eq {G : Set torusDiagram.Generator} (hG : ∀ x, x ∈ G)
    {M : torusDiagram.Generator → ℤ} (hM : torusDiagram.IsRelativeGrading G M)
    (h0 : torusDiagram.gradingIndeterminacy G = 0) : M P.start = M P.finish + 1 := by
  have h := GradedTower.sub_eq_of_isRelativeGrading hM h0 ⟨P.start, hG _⟩ ⟨P.finish, hG _⟩
    (P.bigon false) ((P.isMaslovIndex_iff _ _ _ 1).2 (by rw [P.height_eq.1, P.height_eq.2]; rfl))
    ((P.multiplicity_iff _ _ _ 0).2 rfl)
  simp only at h
  omega

/-- The least degree of a class of `HF⁺` from `HF^∞` that no integer kills is that of the second
point, if the two discs cancel, and otherwise there is no such class. -/
theorem isLeastFreeDegree_iff {G : Set torusDiagram.Generator} (hG : ∀ x, x ∈ G)
    {or : torusDiagram.Orientations} {m : ℤ} (H : OneArrow.IsOneArrow
      (integralCoefficients or path G) ⟨P.start, hG _⟩ ⟨P.finish, hG _⟩ m)
    (M : {M : torusDiagram.Generator → ℤ //
      torusDiagram.IsRelativeGrading G M ∧ torusDiagram.gradingIndeterminacy G = 0}) (a d : ℚ) :
    IsLeastFreeDegree (plusPiece or path G M) (infinityImage or path G) a d ↔
      m = 0 ∧ d = M.1 P.finish + a := by
  have h := H.isLevelTowerBottom_iff (M := fun x => M.1 x.1) (degree_eq P hG M.2.1 M.2.2) a d
  beta_reduce at h
  exact h

/-- **The two homologies.**  For one system of orientations there is one copy of the integers in
each degree from that of the second point on in `HF⁺`, and in every degree of `HF^∞`.  For another
system every second part is zero and the others have order two. -/
theorem exists_pieces : ∃ (or or' : torusDiagram.Orientations) (y : torusDiagram.Generator),
    ∀ {G : Set torusDiagram.Generator} (_ : ∀ x, x ∈ G) (M : {M : torusDiagram.Generator → ℤ //
        torusDiagram.IsRelativeGrading G M ∧ torusDiagram.gradingIndeterminacy G = 0}),
      ((∀ i : ℕ, Nonempty (plusPiece or path G M (M.1 y + i) ≃+ ℤ)) ∧
        ∀ i : ℤ, Nonempty (infinityPiece or path G M (M.1 y + i) ≃+ ℤ)) ∧
      (∀ i : ℕ, Nonempty (plusPiece or' path G M (M.1 y + 2 * i) ≃+ ZMod 2) ∧
        plusPiece or' path G M (M.1 y + 2 * i + 1) = ⊥) ∧
      ∀ i : ℤ, Nonempty (infinityPiece or' path G M (M.1 y + 2 * i) ≃+ ZMod 2) ∧
        infinityPiece or' path G M (M.1 y + 2 * i + 1) = ⊥ := by
  obtain ⟨P⟩ := nonempty_bigonPair_diagram
  obtain ⟨or, or', ε, h⟩ := exists_orientations P
  refine ⟨or, or', P.finish, fun {G} hG M => ?_⟩
  have hM := degree_eq P hG M.2.1 M.2.2
  obtain ⟨H, H'⟩ := h hG
  have hε : (2 * (ε : ℤ)).natAbs = 2 := by rw [Int.natAbs_mul, Int.units_natAbs]; rfl
  obtain ⟨⟨h₁, -⟩, h₂⟩ := H.pieces (M := fun x => M.1 x.1) hM rfl
  obtain ⟨⟨h₃, -⟩, h₄⟩ := H'.pieces (M := fun x => M.1 x.1) hM hε
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ⟨(h₃ i).1, (h₃ i).2.2 two_ne_zero⟩,
    fun i => ⟨(h₄ i).1, (h₄ i).2.2 two_ne_zero⟩⟩
  · obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
    · exact_mod_cast (h₁ j).1
    · have := (h₁ j).2.1 rfl
      rw [add_assoc] at this
      exact_mod_cast this
  · obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
    · exact (h₂ j).1
    · have := (h₂ j).2.1 rfl
      rwa [add_assoc] at this

/-- Both generators have one class, and no other class has a generator. -/
theorem exists_spinGenerators : ∃ t, (∀ x, x ∈ torusDiagram.spinGenerators t) ∧
    ∀ t' ≠ t, torusDiagram.spinGenerators t' = ∅ := by
  obtain ⟨x₀⟩ := nonempty_generator
  have hw : IsGeneratorSpinClass.IsCompatibleField torusDiagram.lowerBody torusDiagram.upperBody
      (fun i => torusDiagram.inclusion ∘ torusDiagram.lower i)
      (fun i => torusDiagram.inclusion ∘ torusDiagram.upper i)
      FurtherTheory.FingerGradient.field := by
    rw [torusDiagram_data.1, torusDiagram_data.2.1]
    exact FurtherTheory.FingerGradient.isCompatibleField
  obtain ⟨t, ht⟩ := SpinClass.exists_mem_spinGenerators torusDiagram hw x₀
  refine ⟨t, fun x => ?_, fun t' ht' => eq_empty_of_forall_notMem fun x hx =>
    ht' (eq_of_mem_spinGenerators hx ht)⟩
  obtain ⟨t', ht'⟩ := SpinClass.exists_mem_spinGenerators torusDiagram hw x
  exact eq_of_mem_spinGenerators ht' ht ▸ ht'

end FloerAnalysis.TwoBigons

end
