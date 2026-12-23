/-
Tests for Heegaard triples of two-handle cobordisms.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.HeegaardFloer.TwoHandleTriple.Witnesses.ChernSquares
import Canon.Lemmas.FurtherTheory.TwoHandle.Components
import Canon.Lemmas.FurtherTheory.TwoHandle.TangentCurves
import Canon.Lemmas.FurtherTheory.TwoHandle.TorusTranslate
import Canon.Lemmas.FloerTheory.TriangleStepTests.SmallThirdCircle
import Canon.Lemmas.FloerAnalysis.Triangle.ParallelTriple
import Canon.Lemmas.FloerAnalysis.Triangle.RankOneSignature
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.TwoCircles
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Supplements.TwoHandleTriple.Direction
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing
import Canon.Lemmas.FurtherNotions.ChernSquare.EndsRadical
import Canon.Lemmas.FurtherNotions.ChernSquare.LensValue
import Canon.Lemmas.FurtherNotions.ChernSquare.NoSquare
import Canon.Lemmas.FurtherNotions.ChernSquare.TranslateShift
import Canon.Lemmas.FurtherNotions.TriangleChern.ChernPairing
import Canon.Lemmas.Surface.TypeCompact
import Canon.Models.FloerAnalysis.TorusTripleDiagram

/-!
# Tests for two-handle triples

On the torus of two angles the meridian `a`, the longitude `b` and the circle `c` of slope `-1`
are the triple of `-1` surgery on the unknot in the three-sphere; its four-manifold is the
complex projective plane with the opposite orientation, less two balls.

* The triply periodic domains are the multiples `j` of one domain, which is `1`, `0`, `-1` on the
  two triangles and the hexagon; a function constant on the regions that is none of these, or
  that is not zero at the basepoint, is no periodic domain; they are the multi-periodic domains
  of the torus triple as a multi-diagram.
* The intersection form is `(-1)` and the signature is `-1`; the annulus between two parallel
  circles `a`, `b` has square zero, as only the pairing of a `b`-part with a `c`-part counts.
* The surgery on the unknot with the framing `m` is a triple of one component with the signature
  `sign m`, which is zero for the framing zero.  In every genus a diagram and a small translate are
  a triple without components, with the signature zero.  Sums of these give triples with any numbers
  of components and of translates and the signatures of diagonal forms.  A circle that crosses
  another twice in one direction is neither a framing nor a translate.  A pointed triple has exactly
  one signature, that of any finite family of domains that spans.
* The triple has one component and no other number, as every triple has; a circle run twice makes
  none, nor does one that bounds a disc; circles that touch and three circles through one point
  are in no triple; in the plane two crossing circles are a triple without components for a point
  outside both and no triple for a point inside one only.
  Two pairs of circles may be numbered in any order; they are no triple when the circles of
  different pairs meet or when a homotopy has to cross another circle.
* The classes of triangles are numbered by integers `m`; `⟨c₁, H(j)⟩ = -(2 m + 1) j`, so that the
  values are characteristic, and `c₁² = -(2 m + 1)²`, the squares of the odd classes.
* On every pointed triple the intersection numbers are a symmetric bilinear form on the periodic
  domains, and the first Chern class of a class of triangles is a functional on them.  Its values,
  which are defined by the index, are those of the formula with the Euler measure of the domain and
  the dual spider number of a triangle, and every class has a triangle to which it applies.
* On every pointed triple a class has at most one square, `⟨c₁, H⟩² / H²` when `H` spans and
  `l M⁻¹ l` for a negative definite form.  It exists exactly when the class is torsion on the ends,
  which fails for the unknot with the framing zero.  It depends on the `Spin^c` structure only, and
  modulo eight on those of the ends.  For a unimodular form it is an integer and the signature
  modulo four.
* Between lens spaces the squares are `-(2 i + 1 - p - q)² / (p q)`, and for the framing `-p` of the
  unknot `-(2 k + p mod 2)² / p`.
* `(c₁² - 2 χ - 3 σ) / 4` is `-m (m + 1)`: zero for the two extremal structures, and always the
  number `μ - 2 n_z` of the class, so that the map keeps the degree of the generator.  For the
  framing one of the unknot, whose signature is positive, it is `-1`, and for a small translate,
  which has no handle, it is `0`.  For a negative definite form on `n` components it is
  `(l M⁻¹ l + n) / 4`.
* Adding `H` to a class changes `μ - 2 n_z` by `⟨c₁, H⟩ + H²`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix Topology Real
open Set Filter HeegaardFloer

namespace FloerAnalysis

namespace TwoHandleTripleSanity

open ScaledTriangle TorusTriple RankOneSignature
open FramedUnknot (otherCircles_fin_one)

/-- The points off the triple are those off the three circles. -/
theorem offTriple_eq : offTriple curveA curveB curveC = (⋃ l, range (curve l))ᶜ := by
  simp only [offTriple, Manifold3.circleSet, curveA, curveB, curveC, iUnion_const]
  congr 1
  ext p
  simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  tauto

/-- The jumps of a function constant on the regions, as differences between the regions. -/
theorem hasPeriodicBoundary_iff (P : AngleTorus → ℤ) (ja jb jc : Fin 1 → ℤ) :
    HasPeriodicBoundary curveA curveB curveC basepoint P ja jb jc ↔
      (∀ x ∈ (⋃ l, range (curve l))ᶜ, ∀ y ∈ connectedComponentIn (⋃ l, range (curve l))ᶜ x,
        P y = P x) ∧ P basepoint = 0 ∧
      ∀ i k, P (regionPoint (leftRegion i k)) - P (regionPoint (rightRegion i k)) =
        ![jb 0, ja 0, jc 0] i := by
  obtain ⟨ea, eb, ec⟩ := circleSets_eq
  simp only [HasPeriodicBoundary, offTriple_eq, otherCircles_fin_one, ea, eb, ec, HasCircleJump,
    curveA, curveB, curveC, Fin.forall_fin_one]
  refine and_congr_right fun hc => and_congr_right fun _ => ?_
  rw [jump_iff hc 1, jump_iff hc 0, jump_iff hc 2]
  simp only [Fin.forall_fin_succ (n := 2), Fin.forall_fin_succ (n := 1), Fin.forall_fin_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩, h5, h6⟩
  · rintro ⟨⟨h3, h4⟩, ⟨h1, h2⟩, h5, h6⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩

/-- The boundary of a periodic domain of the triple determines it: it is `j` times the domain
with `j`, `-j`, `-j` times the three circles as its boundary. -/
theorem periodicBoundary_eq {P : AngleTorus → ℤ} {ja jb jc : Fin 1 → ℤ}
    (h : HasPeriodicBoundary curveA curveB curveC basepoint P ja jb jc) :
    jb 0 = -ja 0 ∧ jc 0 = -ja 0 ∧
      ∀ p ∈ offTriple curveA curveB curveC, P p = ja 0 * domain p := by
  obtain ⟨hc, hz, hj⟩ := (hasPeriodicBoundary_iff P ja jb jc).1 h
  have hP : ∀ p ∈ (⋃ l, range (curve l))ᶜ, P p = ja 0 * domain p := fun p hp =>
    eq_mul_domain hc hz (fun k => hj 1 k) hp
  have hreg : ∀ r, P (regionPoint r) = ja 0 * ![1, 0, -1] r := fun r => by
    rw [hP _ (regionSet_subset r (regionPoint_mem r)),
      domain_of_mem_regionSet (regionPoint_mem r)]
  refine ⟨?_, ?_, fun p hp => hP p (offTriple_eq ▸ hp)⟩
  · have := hj 0 0
    simp [leftRegion, rightRegion, hreg] at this
    exact this.symm
  · have := hj 2 0
    simp [leftRegion, rightRegion, hreg] at this
    exact this.symm

/-- A function that is off the circles `j` times the domain is a periodic domain with the
boundary `j a - j b - j c`. -/
theorem hasPeriodicBoundary_mul {P : AngleTorus → ℤ} {j : ℤ}
    (hP : ∀ p ∈ offTriple curveA curveB curveC, P p = j * domain p) :
    HasPeriodicBoundary curveA curveB curveC basepoint P (fun _ => j) (fun _ => -j)
      (fun _ => -j) := by
  rw [offTriple_eq] at hP
  refine (hasPeriodicBoundary_iff P _ _ _).2 ⟨fun x hx y hy => ?_, ?_, fun i k => ?_⟩
  · rw [hP x hx, hP y (connectedComponentIn_subset _ _ hy), domain_eq_of_mem_region hy]
  · rw [hP _ (regionSet_subset 1 basepoint_mem), domain_of_mem_regionSet basepoint_mem]
    simp
  · rw [hP _ (regionSet_subset _ (regionPoint_mem _)),
      hP _ (regionSet_subset _ (regionPoint_mem _)), ← mul_sub, domain_jump]
    fin_cases i <;> simp

/-! ### Periodic domains -/

/-- The domain is a periodic domain with boundary `a - b - c`. -/
theorem hasPeriodicBoundary_domain :
    HasPeriodicBoundary curveA curveB curveC basepoint domain (fun _ => 1) (fun _ => -1)
      (fun _ => -1) :=
  hasPeriodicBoundary_mul fun _ _ => (one_mul _).symm

/-- The periodic domains are the integer multiples of the domain, off the circles. -/
theorem isTriplyPeriodicDomain_iff (P : AngleTorus → ℤ) :
    IsTriplyPeriodicDomain curveA curveB curveC basepoint P ↔
      ∃ j : ℤ, ∀ p ∈ offTriple curveA curveB curveC, P p = j * domain p :=
  ⟨fun ⟨_, _, _, h⟩ => ⟨_, (periodicBoundary_eq h).2.2⟩,
    fun ⟨_, hP⟩ => ⟨_, _, _, hasPeriodicBoundary_mul hP⟩⟩

/-- Link with multi-diagrams: on the torus triple the triply periodic domains are the
multi-periodic domains of the triple diagram. -/
theorem isTriplyPeriodicDomain_iff_isMultiPeriodicDomain (P : AngleTorus → ℤ) :
    IsTriplyPeriodicDomain curveA curveB curveC basepoint P ↔
      TorusTriple.diagram.IsMultiPeriodicDomain P := by
  rw [isTriplyPeriodicDomain_iff, offTriple_eq]
  have htriple : TorusTriple.diagram.IsMultiPeriodicDomain P ↔ ∀ i, Manifold3.IsPeriodicDomain univ
      (range (curve i)) (others i) (range fun _ : Fin 1 => basepoint) P := by
    refine forall_congr' fun i => ?_
    change Manifold3.IsPeriodicDomain univ (⋃ _ : Fin 1, range (curve i))
      (⋃ j ∈ {j : Fin 3 | j ≠ i}, ⋃ _ : Fin 1, range (curve j))
      (range fun _ : Fin 1 => basepoint) P ↔ _
    rw [(union_others i).1, (union_others i).2]
  rw [htriple]
  constructor
  · rintro ⟨j, hj⟩ i
    have h := isPeriodicDomain_domain i 0 (b := range fun _ : Fin 1 => basepoint)
      (by rintro _ ⟨_, rfl⟩; simp [domain_of_mem_regionSet basepoint_mem])
    have hS : univ \ (range (curve i) ∪ others i) = (⋃ l, range (curve l))ᶜ := by
      rw [range_union_others, ← compl_eq_univ_sdiff]
    refine ⟨fun x hx y hy => ?_, ?_, fun p hp c hc q hq => ?_⟩
    · rw [hS] at hx hy
      rw [hj x hx, hj y (connectedComponentIn_subset _ _ hy), domain_eq_of_mem_region hy]
    · rintro _ ⟨_, rfl⟩
      rw [hj _ (regionSet_subset 1 basepoint_mem), domain_of_mem_regionSet basepoint_mem]
      simp
    · have hoff : ∀ k, q k ∈ (⋃ l, range (curve l))ᶜ := fun k => by
        obtain ⟨z, hz, hzq⟩ := hq k
        have hne : z.re ≠ 0 ∧ z.im ≠ 0 := by
          fin_cases k
          · obtain ⟨-, a, b⟩ := (Manifold3.mem_sector_zero_iff _).1 hz
            exact ⟨a.ne', b.ne'⟩
          · obtain ⟨-, a, b⟩ := (Manifold3.mem_sector_one_iff _).1 hz
            exact ⟨a.ne, b.ne'⟩
          · obtain ⟨-, a, b⟩ := (Manifold3.mem_sector_two_iff _).1 hz
            exact ⟨a.ne, b.ne⟩
          · obtain ⟨-, a, b⟩ := (Manifold3.mem_sector_three_iff _).1 hz
            exact ⟨a.ne', b.ne⟩
        have hball := hc.2.2 z (mem_ball_zero_iff.2 hz.1)
        rw [← hS, ← hzq]
        exact ⟨mem_univ _, fun hm => hm.elim (fun hA => hne.2 (hball.1.1 hA))
          fun hB => hne.1 (hball.2.1 hB)⟩
      have hsum := h.2.2 p hp c hc q hq
      simp only [add_zero] at hsum
      simp_rw [hj _ (hoff _), mul_left_comm, ← Finset.mul_sum, hsum, mul_zero]
  · intro h
    obtain ⟨p₀, h₀⟩ : ∃ p, p ∈ regionSet 0 := ⟨_, regionPoint_mem 0⟩
    obtain ⟨p₂, h₂⟩ : ∃ p, p ∈ regionSet 2 := ⟨_, regionPoint_mem 2⟩
    have hconst : ∀ x ∈ (⋃ l, range (curve l))ᶜ,
        ∀ y ∈ connectedComponentIn (⋃ l, range (curve l))ᶜ x, P y = P x := fun x hx y hy => by
      refine (h 0).1 x ?_ y ?_ <;> rw [range_union_others, ← compl_eq_univ_sdiff] <;> assumption
    have h1 : P basepoint = 0 := (h 0).2.1 _ ⟨0, rfl⟩
    have hrel := crossing_relation (h 1) h₀ basepoint_mem h₂
    refine ⟨P p₀, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := exists_mem_regionSet hp
    rw [domain_of_mem_regionSet hr]
    fin_cases r
    · rw [eq_of_mem_regionSet hconst h₀ hr]
      simp
    · rw [eq_of_mem_regionSet hconst basepoint_mem hr, h1]
      simp
    · rw [eq_of_mem_regionSet hconst h₂ hr]
      simp
      omega

/-- The first triangle alone is no periodic domain. -/
theorem not_isTriplyPeriodicDomain_triangle :
    ¬ IsTriplyPeriodicDomain curveA curveB curveC basepoint
      ((regionSet 0).indicator fun _ => (1 : ℤ)) := by
  rw [isTriplyPeriodicDomain_iff, offTriple_eq]
  rintro ⟨j, hj⟩
  have h0 := hj _ (regionSet_subset 0 (regionPoint_mem 0))
  have h2 := hj _ (regionSet_subset 2 (regionPoint_mem 2))
  rw [domain_of_mem_regionSet (regionPoint_mem 0), indicator_of_mem (regionPoint_mem 0)] at h0
  rw [domain_of_mem_regionSet (regionPoint_mem 2), indicator_of_notMem fun h => by
    simpa using (domain_of_mem_regionSet h).symm.trans
      (domain_of_mem_regionSet (regionPoint_mem 2))] at h2
  simp at h0 h2
  omega

/-- The whole surface, not zero at the basepoint, is no periodic domain. -/
theorem not_isTriplyPeriodicDomain_one :
    ¬ IsTriplyPeriodicDomain curveA curveB curveC basepoint fun _ => 1 := by
  rintro ⟨_, _, _, -, hz, -⟩
  exact one_ne_zero hz

/-! ### The intersection form -/

/-- The longitude and the third circle cross once, negatively. -/
theorem algebraicIntersection_bc :
    algebraicIntersection (curveB 0) (curveC 0) = -1 := by
  have hset : {p : Circle × Circle | curveB 0 p.1 = curveC 0 p.2} =
      {(Circle.exp π, (1 : Circle))} := by
    ext p
    simp [curveB, curveC, curve_zero_eq_curve_two_iff, Prod.ext_iff]
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign]
  show ((SignType.sign ((starRingEnd ℂ) (velocity (curve 0) _) *
    velocity (curve 2) _).im : SignType) : ℤ) = -1
  simp [velocity_curve]

/-- The intersection number of the `j`-th and the `k`-th periodic domain is `-j k`, so that the
framing `-1` gives the form `(-1)`. -/
theorem hasIntersectionPairing_iff {P P' : AngleTorus → ℤ} {j k : ℤ}
    (hP : ∀ p ∈ offTriple curveA curveB curveC, P p = j * domain p)
    (hP' : ∀ p ∈ offTriple curveA curveB curveC, P' p = k * domain p) (q : ℤ) :
    HasIntersectionPairing curveA curveB curveC basepoint P P' q ↔ q = -(j * k) := by
  have val : ∀ {Q : AngleTorus → ℤ} {l : ℤ} {ja jb jc : Fin 1 → ℤ},
      (∀ p ∈ offTriple curveA curveB curveC, Q p = l * domain p) →
      HasPeriodicBoundary curveA curveB curveC basepoint Q ja jb jc → ja 0 = l := by
    intro Q l ja jb jc hQ h
    have hm : regionPoint 0 ∈ offTriple curveA curveB curveC :=
      offTriple_eq ▸ regionSet_subset 0 (regionPoint_mem 0)
    have := ((periodicBoundary_eq h).2.2 _ hm).symm.trans (hQ _ hm)
    simpa [domain_of_mem_regionSet (regionPoint_mem 0)] using this
  constructor
  · rintro ⟨ja, jb, jc, ja', jb', jc', h, h', rfl⟩
    simp only [Fin.sum_univ_one, algebraicIntersection_bc, (periodicBoundary_eq h).1,
      (periodicBoundary_eq h').2.1, val hP h, val hP' h']
    ring
  · rintro rfl
    exact ⟨_, _, _, _, _, _, hasPeriodicBoundary_mul hP, hasPeriodicBoundary_mul hP', by
      simp [algebraicIntersection_bc]⟩

/-- The generator has square `-1`. -/
theorem hasIntersectionPairing_domain :
    HasIntersectionPairing curveA curveB curveC basepoint domain domain (-1) :=
  (hasIntersectionPairing_iff (fun _ _ => (one_mul _).symm) (fun _ _ => (one_mul _).symm) _).2
    (by norm_num)

/-- The annulus between parallel circles `a` and `b` has square zero, although both circles enter
its boundary and `b` crosses `c`. -/
theorem hasIntersectionPairing_parallel (q : ℤ) :
    HasIntersectionPairing ParallelTriple.curveA ParallelTriple.curveB ParallelTriple.curveC
      ParallelTriple.point ParallelTriple.annulus ParallelTriple.annulus q ↔ q = 0 := by
  have hne : Circle.exp π ≠ 1 := exp_ne_one (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) Real.pi_ne_zero
  have hC : ∀ {ja jb jc : Fin 1 → ℤ}, HasPeriodicBoundary ParallelTriple.curveA
      ParallelTriple.curveB ParallelTriple.curveC ParallelTriple.point ParallelTriple.annulus
      ja jb jc → jc 0 = 0 := by
    rintro ja jb jc ⟨-, -, -, -, hc⟩
    have hmem : ParallelTriple.curveC 0 (Circle.exp (π / 2)) ∉
        otherCircles ParallelTriple.curveC (Manifold3.circleSet ParallelTriple.curveA ∪
          Manifold3.circleSet ParallelTriple.curveB) 0 := by
      have h1 : Circle.exp (π / 2) ≠ 1 := exp_ne_one (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have h2 : Circle.exp (π / 2) ≠ Circle.exp π := fun h => by
        have := congrArg (fun z : Circle => (z : ℂ).im) h
        norm_num [Circle.coe_exp, Complex.exp_im] at this
      rw [otherCircles_fin_one]
      rintro (h | h)
      · exact ParallelTriple.longitude_notMem_other h1 _ h
      · exact ParallelTriple.longitude_notMem_other h2 _ h
    obtain ⟨r, hr⟩ := (hc 0 _ hmem).exists
    exact hr.symm.trans ((ParallelTriple.eventually_jump _).2.2 r)
  constructor
  · rintro ⟨ja, jb, jc, ja', jb', jc', -, h', rfl⟩
    simp [hC h']
  · rintro rfl
    have hb : HasPeriodicBoundary ParallelTriple.curveA ParallelTriple.curveB
        ParallelTriple.curveC ParallelTriple.point ParallelTriple.annulus (fun _ => 1)
        (fun _ => -1) (fun _ => 0) := by
      refine ⟨fun x _ y hy => ParallelTriple.annulus_eq_of_mem_region hy,
        ParallelTriple.annulus_point, fun i s _ => ?_, fun i s _ => ?_, fun i s _ => ?_⟩ <;>
        rw [Subsingleton.elim i 0]
      · exact (ParallelTriple.eventually_jump s).1
      · exact (ParallelTriple.eventually_jump s).2.1
      · exact Eventually.of_forall (ParallelTriple.eventually_jump s).2.2
    exact ⟨_, _, _, _, _, _, hb, hb, by simp⟩

/-- The signature is `-1` and nothing else, whatever domains span. -/
theorem isTripleSignature_iff (σ : ℤ) :
    IsTripleSignature curveA curveB curveC basepoint σ ↔ σ = -1 := by
  constructor
  · rintro ⟨N, P, M, hP, hspan, hM, rfl⟩
    choose j hj using fun i => (isTriplyPeriodicDomain_iff _).1 (hP i)
    have hm : ∀ i k, M i k = -(j i * j k) := fun i k =>
      (hasIntersectionPairing_iff (hj i) (hj k) _).1 (hM i k)
    have hne : (fun i => (j i : ℝ)) ≠ 0 := by
      intro h0
      have hz : ∀ i, j i = 0 := fun i => by simpa using congrFun h0 i
      obtain ⟨m, r, hm0, hr⟩ := hspan domain
        ((isTriplyPeriodicDomain_iff _).2 ⟨1, fun _ _ => (one_mul _).symm⟩)
      have hp : regionPoint 0 ∈ offTriple curveA curveB curveC :=
        offTriple_eq ▸ regionSet_subset 0 (regionPoint_mem 0)
      have := hr _ hp
      simp [hj _ _ hp, hz, domain_of_mem_regionSet (regionPoint_mem 0)] at this
      exact hm0 this
    rw [← signature_neg_vecMulVec hne]
    congr 1
    ext i k
    simp [Matrix.vecMulVec_apply, hm]
  · rintro rfl
    refine ⟨1, fun _ => domain, fun _ _ => -1, fun _ => ⟨_, _, _, hasPeriodicBoundary_domain⟩,
      fun R hR => ?_, fun _ _ => hasIntersectionPairing_domain, ?_⟩
    · obtain ⟨k, hk⟩ := (isTriplyPeriodicDomain_iff R).1 hR
      exact ⟨1, fun _ => k, one_ne_zero, fun p hp => by simp [hk p hp]⟩
    · have h1 : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      refine ((congrArg Matrix.signature ?_).trans (signature_neg_vecMulVec h1)).symm
      ext i k
      show ((-1 : ℤ) : ℝ) = Matrix.vecMulVec (-fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) i k
      simp [Matrix.vecMulVec_apply]

/-- The unknot with the framing `m` has the signature of the form `(m)`: the sign of `m`, and zero
for the framing zero, where the generator pairs to zero with every class. -/
theorem isTripleSignature_framedUnknot (m σ : ℤ) :
    IsTripleSignature FramedUnknot.curveA FramedUnknot.curveB (FramedUnknot.curveC m)
      FramedUnknot.point σ ↔ σ = m.sign :=
  FramedUnknot.isTripleSignature_iff m σ

/-- The cobordism of a small translate has signature zero. -/
theorem isTripleSignature_translate (σ : ℤ) :
    IsTripleSignature TorusTranslate.dual FramedUnknot.curveA TorusTranslate.wave
      FramedUnknot.point σ ↔ σ = 0 :=
  TorusTranslate.isTripleSignature_iff σ

/-- A pointed triple has exactly one signature. -/
theorem existsUnique_isTripleSignature {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} (h : IsPointedTriple a b c z) :
    ∃! σ, IsTripleSignature a b c z σ :=
  h.existsUnique_isTripleSignature

/-- Any finite family of domains that spans rationally computes the signature, with or without
relations among its domains. -/
theorem isTripleSignature_of_spanning {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} (h : IsPointedTriple a b c z)
    {N : ℕ} {P : Fin N → S → ℤ} {M : Matrix (Fin N) (Fin N) ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) (σ : ℤ) :
    IsTripleSignature a b c z σ ↔ σ = (M.map (Int.cast : ℤ → ℝ)).signature :=
  h.isTripleSignature_iff hspan hP hM σ

/-- The circles have no numbers: the intersection numbers stay the same when the circles of the last
family are renumbered. -/
theorem hasIntersectionPairing_comp_perm {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} (σ : Equiv.Perm (Fin d))
    {P P' : S → ℤ} {q : ℤ} (h : HasIntersectionPairing a b c z P P' q) :
    HasIntersectionPairing a b (c ∘ σ) z P P' q :=
  Supplements.TwoHandleTriple.hasIntersectionPairing_comp_perm σ h

/-- Exchanging the last two families exchanges the last two parts of a boundary. -/
theorem hasPeriodicBoundary_swap (P : AngleTorus → ℤ) (ja jb jc : Fin 1 → ℤ) :
    HasPeriodicBoundary curveA curveC curveB basepoint P ja jc jb ↔
      HasPeriodicBoundary curveA curveB curveC basepoint P ja jb jc := by
  simp only [HasPeriodicBoundary, offTriple, union_right_comm _ (Manifold3.circleSet curveC),
    union_comm (Manifold3.circleSet curveC) (Manifold3.circleSet curveB)]
  tauto

/-- With the second and third families exchanged, which reverses the cobordism, the form is `(1)`
and the signature is `1`. -/
theorem isTripleSignature_swap_iff (σ : ℤ) :
    IsTripleSignature curveA curveC curveB basepoint σ ↔ σ = 1 := by
  have hcb : algebraicIntersection (curveC 0) (curveB 0) = 1 := by
    have hset : {p : Circle × Circle | curveC 0 p.1 = curveB 0 p.2} =
        {((1 : Circle), Circle.exp π)} := by
      ext p
      simp only [mem_ofPred_eq, mem_singleton_iff, eq_comm (a := curveC 0 p.1)]
      simp [curveB, curveC, curve_zero_eq_curve_two_iff, Prod.ext_iff, and_comm]
    rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign]
    show ((SignType.sign ((starRingEnd ℂ) (velocity (curve 2) _) *
      velocity (curve 0) _).im : SignType) : ℤ) = 1
    simp [velocity_curve]
  have hoff : offTriple curveA curveC curveB = offTriple curveA curveB curveC := by
    simp only [offTriple, union_right_comm _ (Manifold3.circleSet curveC)]
  have hper : ∀ P, IsTriplyPeriodicDomain curveA curveC curveB basepoint P ↔
      ∃ j : ℤ, ∀ p ∈ offTriple curveA curveB curveC, P p = j * domain p := fun P =>
    (Iff.intro (fun ⟨ja, jc, jb, h⟩ => ⟨ja, jb, jc, (hasPeriodicBoundary_swap P ja jb jc).1 h⟩)
      fun ⟨ja, jb, jc, h⟩ => ⟨ja, jc, jb, (hasPeriodicBoundary_swap P ja jb jc).2 h⟩).trans
      (isTriplyPeriodicDomain_iff P)
  have hm : regionPoint 0 ∈ offTriple curveA curveB curveC :=
    offTriple_eq ▸ regionSet_subset 0 (regionPoint_mem 0)
  have hval : ∀ {Q : AngleTorus → ℤ} {l : ℤ} {ja jb jc : Fin 1 → ℤ},
      (∀ p ∈ offTriple curveA curveB curveC, Q p = l * domain p) →
      HasPeriodicBoundary curveA curveC curveB basepoint Q ja jc jb →
      jb 0 = -l ∧ jc 0 = -l := by
    intro Q l ja jb jc hQ h
    have h' := periodicBoundary_eq ((hasPeriodicBoundary_swap Q ja jb jc).1 h)
    have := (h'.2.2 _ hm).symm.trans (hQ _ hm)
    simp [domain_of_mem_regionSet (regionPoint_mem 0)] at this
    exact ⟨this ▸ h'.1, this ▸ h'.2.1⟩
  constructor
  · rintro ⟨N, P, M, hP, hspan, hM, rfl⟩
    choose j hj using fun i => (hper _).1 (hP i)
    have hM' : ∀ i k, M i k = j i * j k := fun i k => by
      obtain ⟨ja, jc, jb, ja', jc', jb', h, h', e⟩ := hM i k
      simp [e, hcb, (hval (hj i) h).2, (hval (hj k) h').1]
    have hne : (fun i => (j i : ℝ)) ≠ 0 := by
      intro h0
      have hz : ∀ i, j i = 0 := fun i => by simpa using congrFun h0 i
      obtain ⟨m, r, hm0, hr⟩ := hspan domain ((hper _).2 ⟨1, fun _ _ => (one_mul _).symm⟩)
      have := hr _ (hoff ▸ hm)
      simp [hj _ _ hm, hz, domain_of_mem_regionSet (regionPoint_mem 0)] at this
      exact hm0 this
    rw [← neg_neg (M.map (Int.cast : ℤ → ℝ)), Matrix.signature_neg,
      show -(M.map (Int.cast : ℤ → ℝ)) = Matrix.vecMulVec (-fun i => (j i : ℝ)) (fun i => j i) by
        ext i k; simp [Matrix.vecMulVec_apply, hM'], signature_neg_vecMulVec hne, neg_neg]
  · rintro rfl
    refine ⟨1, fun _ => domain, fun _ _ => 1,
      fun _ => (hper _).2 ⟨1, fun _ _ => (one_mul _).symm⟩, fun R hR => ?_, fun _ _ => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := (hper R).1 hR
      exact ⟨1, fun _ => k, one_ne_zero, fun p hp => by simp [hk p (hoff ▸ hp)]⟩
    · have h := (hasPeriodicBoundary_swap _ _ _ _).2 hasPeriodicBoundary_domain
      exact ⟨_, _, _, _, _, _, h, h, by simp [hcb]⟩
    · have h1 : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      refine (neg_injective ?_).symm
      rw [← Matrix.signature_neg, ← signature_neg_vecMulVec h1]
      congr 1
      ext i k
      show -((1 : ℤ) : ℝ) = Matrix.vecMulVec (-fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) i k
      simp [Matrix.vecMulVec_apply]

/-! ### The triple -/

/-- The circles of a pointed triple diagram with one basepoint are a pointed triple. -/
theorem isPointedTriple_multiDiagram (D : MultiDiagram 3) (hk : D.k = 1) (m : Fin D.k)
    (ρ : Equiv.Perm (Fin 3)) :
    IsPointedTriple (D.curve (ρ 0)) (D.curve (ρ 1)) (D.curve (ρ 2)) (D.w m) := by
  have hd : D.genus = D.d := by have := D.d_add_one; omega
  have hfam : ∀ i, IsAttachingFamily (D.curve i) (D.w m) := fun i => by
    refine ⟨D.curve_isSmoothEmbedding i, D.curve_disjoint i, ?_, D.w_notMem m i⟩
    have hm : ∀ m' : Fin D.k, m' = m := fun m' => Fin.ext (by have := m'.2; have := m.2; omega)
    refine isPreconnected_of_forall (D.w m) fun p hp => ?_
    obtain ⟨m', hm', -⟩ := D.component i p hp
    exact ⟨_, connectedComponentIn_subset _ _, hm m' ▸ hm', mem_connectedComponentIn hp,
      isPreconnected_connectedComponentIn⟩
  have htr : ∀ i j, i ≠ j → IsTransversePair (D.curve i) (D.curve j) := fun i j h k l s t e => by
    rcases lt_or_gt_of_ne (D.transverse i j h k l s t e) with h' | h'
    · simp only [crossingSign, sign_neg h']
      decide
    · simp only [crossingSign, sign_pos h']
      decide
  have hne : ∀ {i j : Fin 3}, i ≠ j → ρ i ≠ ρ j := fun h e => h (ρ.injective e)
  refine ⟨hd ▸ D.isOfType, hfam _, hfam _, hfam _, htr _ _ (hne (by decide)),
    htr _ _ (hne (by decide)), htr _ _ (hne (by decide)), eq_empty_iff_forall_notMem.2 ?_⟩
  rintro p ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h0
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  obtain ⟨l, hl⟩ := mem_iUnion.1 h2
  exact (D.no_triple_point _ _ _ (hne (by decide)) (hne (by decide)) (hne (by decide)) i j l).le
    ⟨⟨hi, hj⟩, hl⟩

/-- The triple is one of surgery on one component and on no other number of components. -/
theorem isTwoHandleTriple_iff (n : ℕ) :
    IsTwoHandleTriple curveA curveB curveC basepoint n ↔ n = 1 := by
  have hset : range (curve 0) ∩ range (curve 2) = {curve 0 (Circle.exp π)} := by
    ext p
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      rw [((curve_zero_eq_curve_two_iff s t).1 ht.symm).1]
      rfl
    · rintro rfl
      exact ⟨⟨_, rfl⟩, 1, ((curve_zero_eq_curve_two_iff _ _).2 ⟨rfl, rfl⟩).symm⟩
  have hcard : (range (curve 0) ∩ range (curve 2)).ncard = 1 := by rw [hset, ncard_singleton]
  constructor
  · rintro ⟨-, σ, L, rfl, -, -, hnot⟩
    have h0 : (0 : Fin 1) ∈ L := by
      by_contra h
      have := (hnot 0 h).1
      simp only [curveB, curveC, hcard] at this
      omega
    rw [show L = Finset.univ from Finset.eq_univ_of_forall fun i => Subsingleton.elim 0 i ▸ h0]
    rfl
  · rintro rfl
    refine ⟨?_, 1, Finset.univ, rfl, fun i j hj => absurd (Subsingleton.elim _ _) hj,
      fun _ _ => hcard, fun i hi => absurd (Finset.mem_univ i) hi⟩
    exact isPointedTriple_multiDiagram TorusTriple.diagram rfl 0 (Equiv.swap 0 1)

/-- Two crossing circles and a point outside both are a triple without components. -/
theorem hasSubordinatePosition_translates :
    HasSubordinatePosition (TwoCircles.family 0) (TwoCircles.family 1) 3 0 := by
  refine ⟨1, ∅, rfl,
    fun i j hj => absurd (Subsingleton.elim _ _) hj,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => ⟨TwoCircles.ncard_inter,
      fun p => TwoCircles.circle ((p.1 : ℝ) : ℂ) p.2, ?_, fun u => by simp [TwoCircles.family], ?_,
      ?_,
      fun p => ?_⟩⟩
  · unfold TwoCircles.circle
    fun_prop
  · intro u v h
    exact Subtype.ext (by simpa [TwoCircles.circle] using h)
  · simp [TwoCircles.family]
  · simp only [otherCircles_fin_one, union_self, mem_insert_iff, mem_empty_iff_false, or_false]
    intro h
    have hr := congrArg Complex.re h
    simp [TwoCircles.circle] at hr
    have := (Complex.re_le_norm (p.2 : ℂ)).trans (Circle.norm_coe p.2).le
    linarith [unitInterval.le_one p.1]

/-- With the point inside the second circle only they are no triple, as no homotopy avoids it. -/
theorem not_hasSubordinatePosition_separated (n : ℕ) :
    ¬ HasSubordinatePosition (TwoCircles.family 0) (TwoCircles.family 1) (3 / 2) n := by
  rintro ⟨σ, L, -, -, hL, hnot⟩
  by_cases h0 : (0 : Fin 1) ∈ L
  · have h := hL 0 h0
    simp only [TwoCircles.family, TwoCircles.ncard_inter] at h
    omega
  · obtain ⟨-, F, hF, hF0, hinj, hrange, hoff⟩ := hnot 0 h0
    obtain ⟨p, hp⟩ := TwoCircles.not_exists_homotopy hF hF0 hinj hrange
    exact hoff p (by simp [hp])

/-- A longitude and its opposite against a meridian and its opposite: circles of different pairs
meet, so this is no triple although every pair crosses once. -/
theorem not_hasSubordinatePosition_grid (z : AngleTorus) (n : ℕ) :
    ¬ HasSubordinatePosition (fun (i : Fin 2) u => AngleTorus.mk (![1, Circle.exp π] i) u)
      (fun (i : Fin 2) (u : Circle) => AngleTorus.mk u (![1, Circle.exp π] i)) z n := by
  rintro ⟨σ, L, -, hdisj, -⟩
  exact Set.disjoint_left.1 (hdisj 0 (σ 1) fun h => one_ne_zero (σ.injective h))
    ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The partners may be listed in another order. -/
theorem hasSubordinatePosition_swap :
    HasSubordinatePosition ![TwoCircles.circle 0, TwoCircles.circle 10]
      ![TwoCircles.circle 11, TwoCircles.circle 1] 30 0 := by
  have far : ∀ {c c' : ℂ} (u v : Circle), 2 < |c.re - c'.re| →
      TwoCircles.circle c u ≠ TwoCircles.circle c' v := by
    intro c c' u v h e
    have e' := congrArg Complex.re e
    simp [TwoCircles.circle] at e'
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (v : ℂ)).trans (Circle.norm_coe v).le)
    rcases lt_abs.1 h with h' | h' <;> linarith
  have shift : ∀ (c : ℂ) (u : Circle), TwoCircles.circle (c + 1) u = c + TwoCircles.circle 1 u :=
    fun c u => by simp [TwoCircles.circle]; ring
  have hinter : (range (TwoCircles.circle 10) ∩ range (TwoCircles.circle 11)).ncard = 2 := by
    have h10 : range (TwoCircles.circle 10) = (fun w => 10 + w) '' range (TwoCircles.circle 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun u => by simp [TwoCircles.circle])
    have h11 : range (TwoCircles.circle 11) = (fun w => 10 + w) '' range (TwoCircles.circle 1) := by
      rw [← range_comp]
      exact congrArg range (funext fun u => by simp [TwoCircles.circle]; ring)
    rw [h10, h11, ← image_inter (add_right_injective 10),
      ncard_image_of_injective _ (add_right_injective 10), TwoCircles.ncard_inter]
  refine ⟨Equiv.swap 0 1, ∅, rfl, fun i j hj => ?_,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => ⟨?_,
      fun p => TwoCircles.circle (![0, 10] i + ((p.1 : ℝ) : ℂ)) p.2, ?_, fun u => ?_, ?_, ?_,
      fun p => ?_⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hj
      | exact far u v (by norm_num) hv.symm
  · fin_cases i
    · simpa using TwoCircles.ncard_inter
    · simpa using hinter
  · unfold TwoCircles.circle
    fun_prop
  · fin_cases i <;> simp
  · intro u v h
    exact Subtype.ext (by simpa [TwoCircles.circle] using h)
  · fin_cases i <;> norm_num
  · simp only [otherCircles, Set.empty_union, mem_insert_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_ofPred_eq]
    have hp := p.1.2
    refine ⟨fun h => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have hr := congrArg Complex.re h
      have hu := abs_le.1 ((Complex.abs_re_le_norm (p.2 : ℂ)).trans (Circle.norm_coe p.2).le)
      fin_cases i <;> simp [TwoCircles.circle] at hr <;> linarith [hp.1, hp.2]
    · rintro ⟨v, hv⟩
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hj
        | exact far p.2 v (by simp [lt_abs]; first | (left; linarith [hp.1, hp.2]) |
            (right; linarith [hp.1, hp.2])) hv.symm
    · rintro ⟨v, hv⟩
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hj
        | exact far p.2 v (by simp [lt_abs]; first | (left; linarith [hp.1, hp.2]) |
            (right; linarith [hp.1, hp.2])) hv.symm

/-- A homotopy may not cross another circle: with a small circle through `3 / 2`, inside the
second circle only, there is no triple, whatever its partner. -/
theorem not_hasSubordinatePosition_nested (c₁ : Circle → ℂ) (z : ℂ) (n : ℕ) :
    ¬ HasSubordinatePosition ![TwoCircles.circle 0, fun u : Circle => 8 / 5 + (u : ℂ) / 10]
      ![TwoCircles.circle 1, c₁] z n := by
  rintro ⟨σ, L, -, hdisj, hL, hnot⟩
  obtain ⟨w, hw⟩ : (range (TwoCircles.circle 0) ∩ range (TwoCircles.circle 1)).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [TwoCircles.ncard_inter]; norm_num)
  have hσ : σ 0 = 0 := by
    by_contra h
    exact Set.disjoint_left.1 (hdisj 0 0 (Ne.symm h)) hw.1 hw.2
  by_cases h0 : (0 : Fin 2) ∈ L
  · have h := hL 0 h0
    rw [hσ] at h
    simp [TwoCircles.ncard_inter] at h
  · obtain ⟨-, F, hF, hF0, hinj, hrange, hoff⟩ := hnot 0 h0
    rw [hσ] at hrange
    obtain ⟨p, hp⟩ := TwoCircles.not_exists_homotopy hF (fun u => by simpa using hF0 u) hinj
      (by simpa using hrange)
    refine hoff p (Or.inr (Or.inl ?_))
    simp only [otherCircles, Set.empty_union, mem_iUnion]
    refine ⟨1, by simp, Circle.exp π, ?_⟩
    rw [hp]
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- A meridian run twice is no embedded circle, so this is no triple although its range meets the
framing once. -/
theorem not_isTwoHandleTriple_twice (a : Fin 1 → Circle → AngleTorus) (z : AngleTorus) (n : ℕ) :
    ¬ IsTwoHandleTriple a (fun (_ : Fin 1) (u : Circle) => AngleTorus.mk 1 (u * u)) curveC z n := by
  rintro ⟨⟨-, -, ⟨hb, -⟩, -⟩, -⟩
  have h : Circle.exp π = 1 := (hb 0).isEmbedding.injective (show
    AngleTorus.mk 1 (Circle.exp π * Circle.exp π) = AngleTorus.mk 1 (1 * 1) by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_mul])
  exact exp_ne_one (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) Real.pi_ne_zero h

/-- A small circle bounds a disc, so it is no meridian, whatever the other two circles. -/
theorem not_isTwoHandleTriple_small (a c : Fin 1 → Circle → AngleTorus) (h : ℝ) (z : AngleTorus)
    (n : ℕ) :
    ¬ IsTwoHandleTriple a (fun _ => FloerTheory.TorusSmallCircles.dotCircle h) c z n := by
  rintro ⟨⟨-, -, ⟨-, -, hb, -⟩, -⟩, -⟩
  exact FloerTheory.TriangleStepTests.not_isPreconnected_compl_iUnion_dotCircle h hb

/-- Three circles through one point are no triple, as the lines `y = 0`, `x = 0` and `y = 2 x`. -/
theorem not_isTwoHandleTriple_concurrent (z : AngleTorus) (n : ℕ) :
    ¬ IsTwoHandleTriple FramedUnknot.curveA FramedUnknot.curveB
      (TorusCircles.graphCurve fun u => u ^ 2) z n := by
  rintro ⟨⟨-, -, -, -, -, -, -, h⟩, -⟩
  refine eq_empty_iff_forall_notMem.1 h (AngleTorus.mk 1 1) ⟨⟨?_, ?_⟩, ?_⟩
  · exact mem_iUnion.2 ⟨0, 1, rfl⟩
  · exact mem_iUnion.2 ⟨0, 1, rfl⟩
  · exact mem_iUnion.2 ⟨0, 1, Prod.ext rfl (one_pow 2)⟩

/-- Circles of different families cross: the circle `y = 0` and the graph `y = 1 - cos x`, which
touches it, are not two circles of a triple, whatever the third. -/
theorem not_isTwoHandleTriple_touching (g : Fin 1 → Circle → AngleTorus) (z : AngleTorus) (n : ℕ) :
    ¬ IsTwoHandleTriple FramedUnknot.curveA TorusTangent.touching g z n ∧
      ¬ IsTwoHandleTriple FramedUnknot.curveA g TorusTangent.touching z n ∧
      ¬ IsTwoHandleTriple g FramedUnknot.curveA TorusTangent.touching z n := by
  have key : ¬ IsTransversePair FramedUnknot.curveA TorusTangent.touching := fun h => by
    refine h 0 0 1 1 (TorusTangent.curveA_eq_touching_iff.2 ⟨rfl, rfl⟩) ?_
    have hA : velocity (FramedUnknot.curveA 0) 1 = 1 := TorusCircles.velocity_meridianCurve 1 0 1
    have hT := TorusTangent.velocity_touching 0 0
    rw [Circle.exp_zero, Real.sin_zero] at hT
    rw [crossingSign, hA, hT]
    simp
  exact ⟨fun h => key h.1.2.2.2.2.1, fun h => key h.1.2.2.2.2.2.1, fun h => key h.1.2.2.2.2.2.2.1⟩

/-- A circle run twice is no attaching circle of the first or the last family either. -/
theorem not_isTwoHandleTriple_doubled (g g' : Fin 1 → Circle → AngleTorus) (z : AngleTorus)
    (n : ℕ) :
    ¬ IsTwoHandleTriple (fun _ u => AngleTorus.mk (u * u) 1) g g' z n ∧
      ¬ IsTwoHandleTriple g g' (fun _ u => AngleTorus.mk (u * u) 1) z n := by
  have key : ¬ IsAttachingFamily (fun (_ : Fin 1) (u : Circle) => AngleTorus.mk (u * u) 1) z :=
    fun h => FramedUnknot.exp_pi_ne_one ((h.1 0).isEmbedding.injective (show
      AngleTorus.mk (Circle.exp π * Circle.exp π) 1 = AngleTorus.mk (1 * 1) 1 by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_mul]))
  exact ⟨fun h => key h.1.2.1, fun h => key h.1.2.2.2.1⟩

/-- The circles of a family are disjoint: the circle `y = 0` taken twice is no attaching family. -/
theorem not_isAttachingFamily_twice (z : AngleTorus) :
    ¬ IsAttachingFamily (fun _ : Fin 2 => FramedUnknot.curveA 0) z := fun h =>
  disjoint_left.1 (h.2.1 (show (0 : Fin 2) ≠ 1 by decide)) (mem_range_self 1) (mem_range_self 1)

/-- A triple has one number of components: those circles whose partner they meet once. -/
theorem isTwoHandleTriple_unique {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {n m : ℕ}
    (h : IsTwoHandleTriple a b c z n) (h' : IsTwoHandleTriple a b c z m) : n = m := by
  obtain ⟨-, σ, L, rfl, hd, h1, h2⟩ := h
  obtain ⟨-, σ', L', rfl, hd', h1', h2'⟩ := h'
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  have hne : (range (b i) ∩ range (c (σ i))).Nonempty := nonempty_of_ncard_ne_zero (by
    by_cases hi : i ∈ L
    · rw [h1 i hi]; exact one_ne_zero
    · rw [(h2 i hi).1]; exact two_ne_zero)
  have hσ : σ i = σ' i := by
    by_contra hσ
    exact not_disjoint_iff_nonempty_inter.2 hne (hd' i _ hσ)
  constructor <;> intro hi <;> by_contra hn
  · have := h1 i hi
    rw [hσ, (h2' i hn).1] at this
    omega
  · have := h1' i hi
    rw [← hσ, (h2 i hn).1] at this
    omega

/-- The circles have no direction: a triple stays one, with as many components, when the circles of
the last family run backwards. -/
theorem isTwoHandleTriple_comp_inv {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d n : ℕ} {a b c : Fin d → Circle → S} {z : S}
    (h : IsTwoHandleTriple a b c z n) : IsTwoHandleTriple a b (fun i => c i ∘ Inv.inv) z n :=
  Supplements.TwoHandleTriple.isTwoHandleTriple_comp_inv h

/-- The unknot with the framing `m`, whose meridian is `x = 0` and whose framing is the circle
`y = m x + π / 2`, gives a triple of one component for every integer `m`. -/
theorem isTwoHandleTriple_framedUnknot (m : ℤ) (n : ℕ) :
    IsTwoHandleTriple FramedUnknot.curveA FramedUnknot.curveB (FramedUnknot.curveC m)
      FramedUnknot.point n ↔ n = 1 :=
  FramedUnknot.isTwoHandleTriple_iff m n

/-- The circle `y = 0` and its translate `y = sin x`, with the dual circle `x = π / 2`, are a
triple without components: the cobordism has no handle. -/
theorem isTwoHandleTriple_translate (n : ℕ) :
    IsTwoHandleTriple TorusTranslate.dual FramedUnknot.curveA TorusTranslate.wave
      FramedUnknot.point n ↔ n = 0 :=
  TorusTranslate.isTwoHandleTriple_iff n

/-- The circle `y = m x + π / 2` crosses `y = 0` in `|m|` points in one direction: it is a framing
for `m = 1` and `m = -1` and no translate, also when it crosses twice. -/
theorem isTwoHandleTriple_slope (m : ℤ) (n : ℕ) :
    IsTwoHandleTriple FramedUnknot.curveB FramedUnknot.curveA (FramedUnknot.curveC m)
      FramedUnknot.point n ↔ IsUnit m ∧ n = 1 :=
  FramedUnknot.isTwoHandleTriple_swap_iff m n

/-- In every genus each pair of transverse attaching families has a small translate of the second
with which it is a triple without components, of signature zero. -/
theorem exists_isTwoHandleTriple_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b : Fin d → Circle → S} {z : S} (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) :
    ∃ c, IsTwoHandleTriple a b c z 0 ∧ ∀ σ, IsTripleSignature a b c z σ ↔ σ = 0 :=
  FloerAnalysis.exists_isTwoHandleTriple_zero hS ha hb hab

/-- For all numbers `s`, `p`, `q`, not all zero, a surface of genus `s + p + q` has a triple with
`p + q` components and the signature `p - q`, the sum of `p` unknots with the framing `1`, of `q`
with the framing `-1` and of `s` translates. -/
theorem exists_isTwoHandleTriple (s p q : ℕ) (h : 0 < s + p + q) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (a b c : Fin (s + p + q) → Circle → S) (z : S),
      (∀ n, IsTwoHandleTriple a b c z n ↔ n = p + q) ∧
        ∀ σ, IsTripleSignature a b c z σ ↔ σ = p - q := by
  obtain ⟨S, _, _, _, a, b, c, z, hn, hσ⟩ := hasTriple s p q h
  refine ⟨S, _, _, _, a, b, c, z, fun n => ⟨fun h => isTwoHandleTriple_unique h hn, ?_⟩,
    fun σ => ⟨fun h => hn.1.existsUnique_isTripleSignature.unique h hσ, ?_⟩⟩
  · rintro rfl
    exact hn
  · rintro rfl
    exact hσ

/-- The basepoint is off the circles: on a circle it points no triple. -/
theorem not_isTwoHandleTriple_basepoint (s : Circle) (n : ℕ) :
    ¬ IsTwoHandleTriple curveA curveB curveC (curve 0 s) n := by
  rintro ⟨⟨-, -, ⟨-, -, -, hz⟩, -⟩, -⟩
  exact hz (mem_iUnion.2 ⟨0, s, rfl⟩)

/-- The surface is closed: the plane without circles is no triple. -/
theorem not_isTwoHandleTriple_plane (g : Fin 0 → Circle → ℂ) (z : ℂ) (n : ℕ) :
    ¬ IsTwoHandleTriple g g g z n := by
  rintro ⟨⟨hS, -⟩, -⟩
  have := hS.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

/-! ### Classes of triangles -/

/-- The quantity `μ - 2 n_z` of the `m`-th class is `-m (m + 1)`. -/
theorem hasShiftedIndex_iff (m F : ℤ) :
    HasShiftedIndex basepoint (scaledClass m) F ↔ F = -(m * (m + 1)) := by
  have hb : regionCount m 1 * 2 = m * (m + 1) := by
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self m
    simp [regionCount, show m - 1 + 2 = m + 1 by ring, ht, ← two_mul]
    omega
  constructor
  · rintro ⟨μ, n, hμ, hn, rfl⟩
    rw [(isTriangleIndex_iff m μ).1 hμ, (isTriangleMultiplicity_iff m basepoint_mem).1 hn]
    linarith
  · rintro rfl
    exact ⟨0, regionCount m 1, (isTriangleIndex_iff m 0).2 rfl,
      (isTriangleMultiplicity_iff m basepoint_mem).2 rfl, by linarith⟩

/-- The class with the multiplicities of the `m`-th plus `j` times the domain is the
`(m + j)`-th. -/
theorem isTranslatedBy_iff {P : AngleTorus → ℤ} {j : ℤ}
    (hP : ∀ p ∈ offTriple curveA curveB curveC, P p = j * domain p) (m m' : ℤ) :
    IsTranslatedBy (scaledClass m) (scaledClass m') P ↔ m' = m + j := by
  constructor
  · rintro ⟨k, hk⟩
    have key : ∀ r, regionCount m' r = regionCount m r + j * ![1, 0, -1] r + k := by
      intro r
      have hp : regionPoint r ∈ offTriple curveA curveB curveC :=
        offTriple_eq ▸ regionSet_subset r (regionPoint_mem r)
      obtain ⟨n, h1, h2⟩ := hk _ hp
      rw [← (isTriangleMultiplicity_iff m' (regionPoint_mem r)).1 h2,
        (isTriangleMultiplicity_iff m (regionPoint_mem r)).1 h1, hP _ hp,
        domain_of_mem_regionSet (regionPoint_mem r)]
    have h0 := key 0
    have h1 := key 1
    simp at h0 h1
    obtain ⟨a0, a1, -⟩ := two_mul_regionCount m
    obtain ⟨b0, b1, -⟩ := two_mul_regionCount m'
    linarith
  · rintro rfl
    refine ⟨regionCount (m + j) 1 - regionCount m 1, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := exists_mem_regionSet (p := p) (show p ∈ (⋃ l, range (curve l))ᶜ from
      offTriple_eq ▸ hp)
    refine ⟨regionCount m r, isTriangleMultiplicity_regionCount m hr,
      (isTriangleMultiplicity_iff (m + j) hr).2 ?_⟩
    rw [hP p hp, domain_of_mem_regionSet hr]
    obtain ⟨a0, a1, a2⟩ := two_mul_regionCount m
    obtain ⟨b0, b1, b2⟩ := two_mul_regionCount (m + j)
    fin_cases r <;> simp <;> linarith

/-- The value of `c₁` of the `m`-th class on the `j`-th domain is `-(2 m + 1) j`, and no other
number. -/
theorem hasTriangleChernPairing_iff {P : AngleTorus → ℤ} {j : ℤ}
    (hP : ∀ p ∈ offTriple curveA curveB curveC, P p = j * domain p) (m l : ℤ) :
    HasTriangleChernPairing basepoint (scaledClass m) P l ↔ l = -((2 * m + 1) * j) := by
  have hN : ∀ p ∈ offTriple curveA curveB curveC, (-P) p = -j * domain p := fun p hp => by
    simp [hP p hp]
  constructor
  · rintro ⟨ψ₁, ψ₂, F₁, F₂, h₁, h₂, hF₁, hF₂, hl⟩
    obtain ⟨m₁, rfl⟩ := exists_eq_scaledClass ψ₁
    obtain ⟨m₂, rfl⟩ := exists_eq_scaledClass ψ₂
    rw [(isTranslatedBy_iff hP m m₁).1 h₁] at hF₁
    rw [(isTranslatedBy_iff hN m m₂).1 h₂] at hF₂
    rw [(hasShiftedIndex_iff _ _).1 hF₁, (hasShiftedIndex_iff _ _).1 hF₂] at hl
    linarith
  · rintro rfl
    exact ⟨scaledClass (m + j), scaledClass (m + -j), _, _, (isTranslatedBy_iff hP m _).2 rfl,
      (isTranslatedBy_iff hN m _).2 rfl, (hasShiftedIndex_iff _ _).2 rfl,
      (hasShiftedIndex_iff _ _).2 rfl, by ring⟩

/-- The smallest class has `⟨c₁, H⟩ = -1` on the generator, and only this value. -/
theorem hasTriangleChernPairing_domain (l : ℤ) :
    HasTriangleChernPairing basepoint (scaledClass 0) domain l ↔ l = -1 := by
  rw [hasTriangleChernPairing_iff (fun _ _ => (one_mul _).symm)]
  norm_num

/-- Adding `H` to a class changes `μ - 2 n_z` by `⟨c₁, H⟩ + H²`. -/
theorem shiftedIndex_add {P : AngleTorus → ℤ} (hP : IsTriplyPeriodicDomain curveA curveB curveC
    basepoint P) {m m' F F' l q : ℤ} (h : IsTranslatedBy (scaledClass m) (scaledClass m') P)
    (hF : HasShiftedIndex basepoint (scaledClass m) F)
    (hF' : HasShiftedIndex basepoint (scaledClass m') F')
    (hl : HasTriangleChernPairing basepoint (scaledClass m) P l)
    (hq : HasIntersectionPairing curveA curveB curveC basepoint P P q) : F' - F = l + q := by
  obtain ⟨j, hj⟩ := (isTriplyPeriodicDomain_iff P).1 hP
  rw [(hasShiftedIndex_iff _ _).1 hF, (hasShiftedIndex_iff _ _).1 hF',
    (hasTriangleChernPairing_iff hj m l).1 hl, (hasIntersectionPairing_iff hj hj q).1 hq,
    (isTranslatedBy_iff hj m m').1 h]
  ring

/-- The square of the `m`-th class is `-(2 m + 1)²` and no other number. -/
theorem hasTriangleChernSquare_iff (m : ℤ) (q : ℚ) :
    HasTriangleChernSquare basepoint (scaledClass m) q ↔ q = -(2 * m + 1 : ℚ) ^ 2 := by
  have hd : ∀ p ∈ offTriple curveA curveB curveC, domain p = 1 * domain p := fun _ _ =>
    (one_mul _).symm
  constructor
  · rintro ⟨R, d, Q, hd0, hQ, hall, rfl⟩
    have hR : IsTriplyPeriodicDomain curveA curveB curveC basepoint R := by
      obtain ⟨_, _, _, _, _, _, h, -⟩ := hQ
      exact ⟨_, _, _, h⟩
    obtain ⟨r, hr⟩ := (isTriplyPeriodicDomain_iff R).1 hR
    obtain ⟨l, hl, hp⟩ := hall domain ⟨_, _, _, hasPeriodicBoundary_domain⟩
    have e1 := (hasTriangleChernPairing_iff hd m l).1 hl
    have e2 := (hasIntersectionPairing_iff hr hd _).1 hp
    rw [(hasIntersectionPairing_iff hr hr Q).1 hQ]
    have e3 : r = d * (2 * m + 1) := by rw [e1] at e2; linarith
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [e3]
    push_cast
    field_simp
  · rintro rfl
    have hR : ∀ p ∈ offTriple curveA curveB curveC,
        (fun p => (2 * m + 1) * domain p) p = (2 * m + 1) * domain p := fun _ _ => rfl
    refine ⟨_, 1, -((2 * m + 1) * (2 * m + 1)), one_pos,
      (hasIntersectionPairing_iff hR hR _).2 rfl, fun P hP => ?_, by push_cast; ring⟩
    obtain ⟨j, hj⟩ := (isTriplyPeriodicDomain_iff P).1 hP
    exact ⟨_, (hasTriangleChernPairing_iff hj m _).2 rfl,
      (hasIntersectionPairing_iff hR hj _).2 (by ring)⟩

/-! ### The square in general -/

section Square

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x x' y y' v v' : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

/-- On a pointed triple any two periodic domains have exactly one intersection number, and it is
symmetric and additive: the intersection form is a symmetric bilinear form. -/
theorem hasIntersectionPairing_bilinear (h : IsPointedTriple a b c z) {P R R' : S → ℤ}
    (hP : IsTriplyPeriodicDomain a b c z P) (hR : IsTriplyPeriodicDomain a b c z R)
    (hR' : IsTriplyPeriodicDomain a b c z R') :
    ∃ q q' : ℤ, (∀ k, HasIntersectionPairing a b c z P R k ↔ k = q) ∧
      (∀ k, HasIntersectionPairing a b c z R P k ↔ k = q) ∧
      (∀ k, HasIntersectionPairing a b c z P R' k ↔ k = q') ∧
      ∀ k, HasIntersectionPairing a b c z P (R + R') k ↔ k = q + q' := by
  obtain ⟨B, hB, hsymm⟩ := FurtherNotions.ChernSquare.exists_form h
  refine ⟨B ⟨P, hP⟩ ⟨R, hR⟩, B ⟨P, hP⟩ ⟨R', hR'⟩, hB ⟨P, hP⟩ ⟨R, hR⟩, ?_, hB ⟨P, hP⟩ ⟨R', hR'⟩, ?_⟩
  · rw [hsymm]
    exact hB ⟨R, hR⟩ ⟨P, hP⟩
  · rw [← map_add]
    exact hB ⟨P, hP⟩ (⟨R, hR⟩ + ⟨R', hR'⟩)

/-- On a pointed triple the first Chern class of a class of triangles has exactly one value on
every periodic domain, and the values are additive. -/
theorem hasTriangleChernPairing_add (h : IsPointedTriple a b c z) (hd : 0 < d) {P R : S → ℤ}
    (hP : IsTriplyPeriodicDomain a b c z P) (hR : IsTriplyPeriodicDomain a b c z R) :
    ∃ l l' : ℤ, (∀ k, HasTriangleChernPairing z ψ P k ↔ k = l) ∧
      (∀ k, HasTriangleChernPairing z ψ R k ↔ k = l') ∧
      ∀ k, HasTriangleChernPairing z ψ (P + R) k ↔ k = l + l' := by
  obtain ⟨L, hL, -⟩ := FurtherNotions.ChernSquare.exists_functional hd h ψ
  refine ⟨L ⟨P, hP⟩, L ⟨R, hR⟩, hL ⟨P, hP⟩, hL ⟨R, hR⟩, ?_⟩
  rw [← map_add]
  exact hL (⟨P, hP⟩ + ⟨R, hR⟩)

section Spider

open FurtherNotions.TriangleChern

variable {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {P : S → ℤ}
  {ja jb jc : Fin d → ℤ} {D : DualSpider} {σ : ℤ}

/-- **The formula for the first Chern class.**  The value defined by the index is, on the class of a
periodic domain `P`, the Euler measure of `P`, plus the number of the circles in its boundary, less
twice its multiplicity at the basepoint, plus twice the dual spider number of `P` and any triangle
`u` of the class, read from any dual spider. -/
theorem hasTriangleChernPairing_dualSpider (h : IsPointedTriple a b c z)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (hσ : IsDualSpiderNumber a b c u D P ja jb jc σ)
    (l : ℤ) :
    HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l ↔
      (l : ℚ) = tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P +
        (∑ k, ja k + ∑ k, jb k + ∑ k, jc k) - 2 * P z + 2 * σ :=
  FurtherNotions.TriangleChern.hasTriangleChernPairing_iff h hu hP hσ l

/-- The same formula with the Euler measure as the source defines it: the Euler number, relative to
the outward normal, of the tangent bundle pulled back to a surface `F` that represents `P`. -/
theorem hasTriangleChernPairing_eulerNumber {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] {m : ℕ} {F : Set T} {e : Fin m → Circle → T} {Φ : T → S} {n : ℤ}
    (h : IsPointedTriple a b c z)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (hF : IsRepresentative a b c P F e Φ)
    (hn : IsEulerNumber F e Φ n) (hσ : IsDualSpiderNumber a b c u D P ja jb jc σ) (l : ℤ) :
    HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l ↔
      l = n + (∑ k, ja k + ∑ k, jb k + ∑ k, jc k) - 2 * P z + 2 * σ :=
  hasTriangleChernPairing_iff_of_isEulerNumber h hu hP hF hn hσ l

/-- Every class of triangles has a triangle with a dual spider number for the domain, so the formula
gives the value of the first Chern class of every class. -/
theorem exists_isDualSpiderNumber (h : IsPointedTriple a b c z)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
      (σ : ℤ), Quot.mk _ ⟨u, hu⟩ = ψ ∧ IsDualSpiderNumber a b c u straightSpider P ja jb jc σ := by
  obtain ⟨u, hu, σ, hψ, hσ, -⟩ := exists_hasTriangleChernPairing_iff h ψ hP
  exact ⟨u, hu, σ, hψ, hσ⟩

end Spider

/-- On a pointed triple a class of triangles has at most one square: the dual domain and its
multiple do not matter. -/
theorem hasTriangleChernSquare_unique (h : IsPointedTriple a b c z) {q q' : ℚ}
    (hq : HasTriangleChernSquare z ψ q) (hq' : HasTriangleChernSquare z ψ q') : q = q' :=
  hq.unique h hq'

/-- When a domain `P` with `H(P)² = k ≠ 0` spans all domains rationally, a class with
`⟨c₁, H(P)⟩ = l` has the square `l² / k`. -/
theorem hasTriangleChernSquare_rankOne (h : IsPointedTriple a b c z) (hd : 0 < d) {P : S → ℤ}
    {k l : ℤ} (hP : HasIntersectionPairing a b c z P P k) (hk : k ≠ 0)
    (hspan : ∀ T, IsTriplyPeriodicDomain a b c z T →
      ∃ m r : ℤ, m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * T p = r * P p)
    (hl : HasTriangleChernPairing z ψ P l) (q : ℚ) :
    HasTriangleChernSquare z ψ q ↔ q = (l : ℚ) ^ 2 / k :=
  h.hasTriangleChernSquare_iff hd hP hk hspan hl q

/-- The square exists exactly when the class vanishes on every domain that has the intersection
number zero with all domains. -/
theorem exists_hasTriangleChernSquare_iff (h : IsPointedTriple a b c z) (hd : 0 < d) :
    (∃ q, HasTriangleChernSquare z ψ q) ↔ ∀ R, IsTriplyPeriodicDomain a b c z R →
      (∀ P, IsTriplyPeriodicDomain a b c z P → HasIntersectionPairing a b c z R P 0) →
        HasTriangleChernPairing z ψ R 0 :=
  FurtherNotions.ChernSquare.exists_iff_radical hd h ψ

/-- When domains with a negative definite matrix `M` of intersection numbers span all domains
rationally, a class with the values `l` on them has the square `l M⁻¹ l`. -/
theorem hasTriangleChernSquare_negDef (h : IsPointedTriple a b c z) (hd : 0 < d) {N : ℕ}
    {P : Fin N → S → ℤ} {M : Matrix (Fin N) (Fin N) ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j))
    (hneg : (-(M.map (Int.cast : ℤ → ℚ))).PosDef) {l : Fin N → ℤ}
    (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) (q : ℚ) :
    HasTriangleChernSquare z ψ q ↔
      q = (fun i => (l i : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (l i : ℚ) :=
  NegDefTriple.hasTriangleChernSquare_iff
    ⟨FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple h,
      fun i => (hM i i).isTriplyPeriodicDomain.1, hspan, hM, hneg⟩
    (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd h) hl

/-- The square exists exactly when the class is torsion on the ends: zero on the periodic domains
with circles of two families only in their boundary. -/
theorem exists_hasTriangleChernSquare_iff_ends (h : IsPointedTriple a b c z) (hd : 0 < d) :
    (∃ q, HasTriangleChernSquare z ψ q) ↔ ∀ P ja jb jc, HasPeriodicBoundary a b c z P ja jb jc →
      ja = 0 ∨ jb = 0 ∨ jc = 0 → HasTriangleChernPairing z ψ P 0 :=
  (FurtherNotions.ChernSquare.exists_iff_radical hd h ψ).trans
    ⟨fun H P _ _ _ hP h0 => H P ⟨_, _, _, hP⟩ fun _ =>
        FurtherNotions.ChernSquare.hasIntersectionPairing_zero h hP h0,
      fun H _ => FurtherNotions.ChernSquare.hasTriangleChernPairing_zero_of_ends hd h ψ H⟩

/-- No square for a class that is not torsion on the boundary: a periodic domain with circles of
two families only in its boundary comes from an end, and the class must vanish on it. -/
theorem not_hasTriangleChernSquare_of_end (h : IsPointedTriple a b c z) (hd : 0 < d) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (h0 : ja = 0 ∨ jb = 0 ∨ jc = 0) {l : ℤ} (hl : HasTriangleChernPairing z ψ P l) (hl0 : l ≠ 0)
    (q : ℚ) : ¬ HasTriangleChernSquare z ψ q :=
  FurtherNotions.ChernSquare.not_hasTriangleChernSquare hd h hP h0 hl hl0 q

/-- The square depends on the `Spin^c` structure only: splicing discs at the corners keeps it. -/
theorem hasTriangleChernSquare_splice (h : IsPointedTriple a b c z)
    (φ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x' x)
    (φ₂ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y' y)
    (φ₃ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') {q : ℚ}
    (hq : HasTriangleChernSquare z ψ q) :
    HasTriangleChernSquare z (spliceFirst φ₁ (spliceSecond φ₂ (spliceThird ψ φ₃))) q :=
  FurtherNotions.ChernSquare.splice h φ₁ φ₂ φ₃ hq

/-- The `Spin^c` structures of the ends determine `c₁² / 4` up to integers, and even up to even
integers: the squares of classes with corners joined by discs differ by multiples of eight. -/
theorem hasTriangleChernSquare_ends (h : IsPointedTriple a b c z) (hd : 0 < d)
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v'}
    (φ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    (φ₂ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y')
    (φ₃ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v' v) {q q' : ℚ}
    (hq : HasTriangleChernSquare z ψ q) (hq' : HasTriangleChernSquare z ψ' q') :
    ∃ k : ℤ, q' = q + 8 * k :=
  FurtherNotions.ChernSquare.exists_eq_add_of_ends hd h φ₁ φ₂ φ₃ hq hq'

/-- When the ends are homology spheres, so that the intersection form is unimodular, the square is
an integer and `(c₁² - σ) / 4` is one too. -/
theorem hasTriangleChernSquare_unimodular (h : IsPointedTriple a b c z) (hd : 0 < d) {N : ℕ}
    {P : Fin N → S → ℤ} {M : Matrix (Fin N) (Fin N) ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ r : Fin N → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) (hu : IsUnit M.det) :
    ∃ q : ℤ, HasTriangleChernSquare z ψ q ∧ ∀ σ, IsTripleSignature a b c z σ → 4 ∣ q - σ :=
  FurtherNotions.ChernSquare.exists_four_dvd_sub hd h hspan hM hu ψ

end Square

/-- The unknot with the framing `-p`, whose outgoing end is the lens space `L(p, 1)`: the squares of
the classes of its triangles are `-(2 k + p mod 2)² / p`, no integers in general. -/
theorem hasTriangleChernSquare_lens {p : ℕ} (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) (q : ℚ) :
    HasTriangleChernSquare FramedUnknot.point (FramedUnknot.lensTriangle hp k) q ↔
      q = -((2 * k + p % 2 : ℤ) : ℚ) ^ 2 / p := by
  have hb := FramedUnknot.hasPeriodicBoundary_neg_domain (-p)
  rw [(FramedUnknot.isPointedTriple (-p)).hasTriangleChernSquare_iff one_pos
    (k := -p) ⟨_, _, _, _, _, _, hb, hb, by simp [FramedUnknot.algebraicIntersection_curveB_curveC]⟩
    (by omega) (fun T ⟨ja, jb, jc, hT⟩ => ⟨1, -jc 0, one_ne_zero, fun x hx => by
      simp [FramedUnknot.eq_mul_domain hT x hx]⟩)
    (FramedUnknot.hasTriangleChernPairing_lens hp h₁ h₂) q]
  push_cast
  rw [div_neg, neg_div, neg_sq]

/-- The lens spaces in general: for coprime `p` and `q` the triple of the circles `y = 0`, `x = 0`
and `p x + q y = π / 2` has classes `ψᵢ` of triangles, for `0 ≤ i < p + q`, with the squares
`-(2 i + 1 - p - q)² / (p q)`. -/
theorem hasTriangleChernSquare_slope {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) (r : ℚ) :
    HasTriangleChernSquare (FurtherNotions.ChernSquare.slopePoint p q)
        (FurtherNotions.ChernSquare.slopeTriangle hp hq h i) r ↔
      r = -(2 * i + 1 - p - q) ^ 2 / (p * q) :=
  FurtherNotions.ChernSquare.hasTriangleChernSquare_slope_iff hp hq h hi r

/-- The unknot with the framing one has a class with the square `1`: the form may be positive. -/
theorem hasTriangleChernSquare_unit (q : ℚ) :
    HasTriangleChernSquare FramedUnknot.point (FramedUnknot.unitTriangle 0) q ↔ q = 1 :=
  FramedUnknot.hasTriangleChernSquare_unit q

/-- The unknot with the framing zero, given by the circle `y = 0`, its meridian `x = π / 2` and the
wave `y = sin x`, has classes of triangles.  With the basepoint between the circle and the wave
they are not torsion on the outgoing end and have no square; with the basepoint outside a class has
the square zero. -/
theorem hasTriangleChernSquare_zeroFraming :
    IsTwoHandleTriple FramedUnknot.curveA TorusTranslate.dual TorusTranslate.wave
        FurtherNotions.ChernSquare.inside 1 ∧
      ∃ (x θ v : SymmetricProductSpace AngleTorus 1) (ψ : TriangleClass
        (torus (range ∘ FramedUnknot.curveA)) (torus (range ∘ TorusTranslate.dual))
        (torus (range ∘ TorusTranslate.wave)) x θ v),
        (∀ q, ¬ HasTriangleChernSquare FurtherNotions.ChernSquare.inside ψ q) ∧
          ∀ q, HasTriangleChernSquare FramedUnknot.point ψ q ↔ q = 0 :=
  ⟨(FurtherNotions.ChernSquare.isTwoHandleTriple_iff FurtherNotions.ChernSquare.inside_mem_offTriple 1).2
    rfl, _, _, _, FurtherNotions.ChernSquare.nonempty_triangleClass.some,
    FurtherNotions.ChernSquare.not_hasTriangleChernSquare_inside,
    FurtherNotions.ChernSquare.hasTriangleChernSquare_point⟩

/-- The number `(c₁² - 2 χ - 3 σ) / 4` of the `m`-th class is `-m (m + 1)`. -/
theorem hasTriangleShift_iff (m : ℤ) (r : ℚ) :
    HasTriangleShift basepoint 1 (scaledClass m) r ↔ r = -((m : ℚ) * (m + 1)) := by
  constructor
  · rintro ⟨-, q, σ, hq, hσ, rfl⟩
    rw [(hasTriangleChernSquare_iff m q).1 hq, (isTripleSignature_iff σ).1 hσ]
    push_cast
    ring
  · rintro rfl
    exact ⟨(isTwoHandleTriple_iff 1).2 rfl, _, -1, (hasTriangleChernSquare_iff m _).2 rfl,
      (isTripleSignature_iff _).2 rfl,
      by push_cast; ring⟩

/-- The two extremal structures of the blow-up have number zero. -/
theorem hasTriangleShift_extremal :
    HasTriangleShift basepoint 1 (scaledClass 0) 0 ∧
      HasTriangleShift basepoint 1 (scaledClass (-1)) 0 :=
  ⟨(hasTriangleShift_iff 0 0).2 (by norm_num), (hasTriangleShift_iff (-1) 0).2 (by norm_num)⟩

/-- For the framing `1` of the unknot, where the signature is `1`, a class with the square `1` has
the number `-1`. -/
theorem hasTriangleShift_unit (r : ℚ) :
    HasTriangleShift FramedUnknot.point 1 (FramedUnknot.unitTriangle 0) r ↔ r = -1 := by
  constructor
  · rintro ⟨-, q, σ, hq, hσ, rfl⟩
    rw [(hasTriangleChernSquare_unit q).1 hq, (isTripleSignature_framedUnknot 1 σ).1 hσ]
    norm_num
  · rintro rfl
    exact ⟨(isTwoHandleTriple_framedUnknot 1 1).2 rfl, 1, 1, (hasTriangleChernSquare_unit 1).2 rfl,
      (isTripleSignature_framedUnknot 1 1).2 rfl, by norm_num⟩

/-- The circles `x = π / 2` and `y = 0` with the wave `y = sin x`, a small translate of the second,
have the product of the three-sphere with an interval as their four-manifold.  The genus is one, but
there is no handle: all classes of triangles have the number `0`, and there are some. -/
theorem hasTriangleShift_translate :
    ∃ (x θ v : SymmetricProductSpace AngleTorus 1), Nonempty (TriangleClass
        (torus (range ∘ TorusTranslate.dual)) (torus (range ∘ FramedUnknot.curveA))
        (torus (range ∘ TorusTranslate.wave)) x θ v) ∧
      ∀ (ψ : TriangleClass (torus (range ∘ TorusTranslate.dual))
        (torus (range ∘ FramedUnknot.curveA)) (torus (range ∘ TorusTranslate.wave)) x θ v) (n : ℕ)
        (r : ℚ), HasTriangleShift FramedUnknot.point n ψ r ↔ n = 0 ∧ r = 0 :=
  ⟨_, _, _, FurtherNotions.ChernSquare.nonempty_translateTriangle,
    FurtherNotions.ChernSquare.hasTriangleShift_translate_iff⟩

/-- When `n` domains with a negative definite matrix `M` of intersection numbers span all domains
rationally, for a triple of `n` components, a class with the values `l` on them has the number
`(l M⁻¹ l + n) / 4`. -/
theorem hasTriangleShift_negDef {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d n : ℕ} {a b c : Fin d → Circle → S} {z : S}
    {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (h : IsTwoHandleTriple a b c z n) (hd : 0 < d) {P : Fin n → S → ℤ}
    {M : Matrix (Fin n) (Fin n) ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : Fin n → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j))
    (hneg : (-(M.map (Int.cast : ℤ → ℚ))).PosDef) {l : Fin n → ℤ}
    (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) (r : ℚ) :
    HasTriangleShift z n ψ r ↔
      r = ((fun i => (l i : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i => (l i : ℚ)) + n) / 4 :=
  NegDefTriple.hasTriangleShift_iff
    ⟨FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple h.1,
      fun i => (hM i i).isTriplyPeriodicDomain.1, hspan, hM, hneg⟩
    (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd h.1) h hl

/-- The Euler characteristic is that of the one two-handle: for another number of components the
smallest class has no number. -/
theorem hasTriangleShift_components (n : ℕ) (r : ℚ) :
    HasTriangleShift basepoint n (scaledClass 0) r ↔ n = 1 ∧ r = 0 := by
  constructor
  · rintro ⟨hn, q, σ, hq, hσ, rfl⟩
    rw [(hasTriangleChernSquare_iff 0 q).1 hq, (isTripleSignature_iff σ).1 hσ,
      (isTwoHandleTriple_iff n).1 hn]
    norm_num
  · rintro ⟨rfl, rfl⟩
    exact hasTriangleShift_extremal.1

/-- The map of every class keeps the degree: the number of its structure is `μ - 2 n_z`. -/
theorem shift_eq_shiftedIndex
    (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      (TriangleModel.torusPt 0) (TriangleModel.torusPt (π * Complex.I)) (TriangleModel.torusPt π))
    {r : ℚ} {F : ℤ} (hr : HasTriangleShift basepoint 1 ψ r) (hF : HasShiftedIndex basepoint ψ F) :
    r = F := by
  obtain ⟨m, rfl⟩ := exists_eq_scaledClass ψ
  rw [(hasTriangleShift_iff m r).1 hr, (hasShiftedIndex_iff m F).1 hF]
  push_cast
  ring

end TwoHandleTripleSanity

end FloerAnalysis

end
