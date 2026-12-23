/-
The bigon between two great circles in the first and in the second symmetric product.
-/
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity
import Canon.Lemmas.HeegaardFloer.SphereBigons
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleRegions

/-!
# Discs of the bigon in symmetric products of the sphere

The bigon between the real circle and the unit circle gives a Whitney disc in the first symmetric
product of the Riemann sphere, and, with a fixed point added, one in the second symmetric product.
Off the circles and the fixed point the class of either disc has one multiplicity, the indicator
of the upper half of the unit disc.

## Main results

* `FloerAnalysis.GreatCircles.hasClassMultiplicity_bigonOne_iff`,
  `FloerAnalysis.GreatCircles.hasClassMultiplicity_bigonTwo_iff`: the multiplicities.
-/

open Set Topology Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

namespace FloerAnalysis

namespace GreatCircles

open HeegaardFloer HeegaardFloer.SphereMaslov

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- The indicator of the upper half of the unit disc, as a function on the sphere. -/
def bigonWeight : OnePoint ℂ → ℤ := (sphereRegion 0).indicator 1

/-- The corners of the first bigon. -/
theorem corner_zero : corner 0 = -1 := rfl

/-- Off the circles the bigon has the indicator of its region as multiplicity. -/
theorem hasMultiplicity_bigon_zero {x : OnePoint ℂ} (hx : x ∈ offCircles) :
    HasMultiplicity qS x (bigon 0) (bigonWeight x) := by
  induction x using OnePoint.rec with
  | infty => exact absurd hx infty_notMem_offCircles
  | coe v =>
    obtain ⟨hr, hn⟩ := coe_mem_offCircles.1 hx
    have h := hasMultiplicity_bigon 0 hr hn
    by_cases hs : SameRegion (regionPoint 0) v
    · have h1 : (v : OnePoint ℂ) ∈ sphereRegion 0 := ⟨v, ⟨hr, hn, hs⟩, rfl⟩
      rw [bigonWeight, indicator_of_mem h1]
      exact h.1 hs
    · have h0 : (v : OnePoint ℂ) ∉ sphereRegion 0 := by
        rintro ⟨w, hw, hwv⟩
        exact hs (OnePoint.coe_injective hwv ▸ hw.2.2)
      rw [bigonWeight, indicator_of_notMem h0]
      exact h.2 hs

/-! ### The first symmetric product -/

/-- The bigon as a map into the first symmetric product. -/
def bigonOne : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (OnePoint ℂ) 1) :=
  ⟨fun z => SymmetricProductSpace.mk (bigon 0 z),
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp (bigon 0).continuous⟩

/-- The extension of the bigon in the first symmetric product. -/
theorem diskExtension_bigonOne (z : ℂ) :
    diskExtension bigonOne z = SymmetricProductSpace.mk (diskExtension (bigon 0) z) := by
  unfold diskExtension
  split_ifs <;> rfl

/-- The bigon is a Whitney disc in the first symmetric product. -/
theorem isWhitneyDisk_bigonOne :
    IsWhitneyDisk (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)) bigonOne := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigon 0
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
  · change SymmetricProductSpace.mk (bigon 0 z) = _
    rw [h1 z hz, corner_zero]
  · change SymmetricProductSpace.mk (bigon 0 z) = _
    rw [h2 z hz, corner_zero, neg_neg]
  · obtain ⟨q, hq, he⟩ := h3 z hn hre
    exact ⟨q, hq, congrArg SymmetricProductSpace.mk he⟩
  · obtain ⟨q, hq, he⟩ := h4 z hn hre
    exact ⟨q, hq, congrArg SymmetricProductSpace.mk he⟩

/-- The multiplicities of the bigon in the first symmetric product. -/
theorem hasMultiplicity_bigonOne {x : OnePoint ℂ} (hx : x ∈ offCircles) :
    HasMultiplicity SymmetricProductSpace.mk x bigonOne (bigonWeight x) := by
  obtain ⟨Z, ε, h1, h2, h3⟩ := hasMultiplicity_bigon_zero hx
  have hinj := FirstPower.mk_injective (S := OnePoint ℂ)
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, h3⟩
  · simp only [diskExtension_bigonOne, hinj.eq_iff]
    exact h1 z hz
  · obtain ⟨hn, hu, r, L, hr⟩ := h2 z₀ hz₀
    refine ⟨hn, fun p hp => hu p (hinj (hp.trans (diskExtension_bigonOne z₀))), r, L, ?_⟩
    simpa only [diskExtension_bigonOne, hinj.eq_iff] using hr

/-- The class of the bigon in the first symmetric product. -/
def bigonClassOne : WhitneyClass (torus realCircle) (torus unitCircle)
    (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)) :=
  Quot.mk _ ⟨bigonOne, isWhitneyDisk_bigonOne⟩

/-- A point off the circles is on neither family. -/
theorem notMem_of_mem_offCircles {x : OnePoint ℂ} (hx : x ∈ offCircles) (k : Fin 1) :
    x ∉ realCircle k ∧ x ∉ unitCircle k := by
  rw [Subsingleton.elim k 0]
  exact ⟨fun h => hx.2 (Or.inl h), fun h => hx.2 (Or.inr h)⟩

/-- The one multiplicity of the class of the bigon in the first symmetric product. -/
theorem hasClassMultiplicity_bigonOne_iff {x : OnePoint ℂ} (hx : x ∈ offCircles) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x bigonClassOne n ↔
      n = bigonWeight x := by
  have h : HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x bigonClassOne
      (bigonWeight x) := ⟨bigonOne, isWhitneyDisk_bigonOne, rfl, hasMultiplicity_bigonOne hx⟩
  exact ⟨fun hn => ClassMultiplicity.hasClassMultiplicity_unique
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun k => (notMem_of_mem_offCircles hx k).1) (fun k => (notMem_of_mem_offCircles hx k).2) hn h,
    fun hn => hn ▸ h⟩

/-! ### The second symmetric product -/

/-- The real circle and a point, as a family of two sets. -/
def realAndPoint (p : OnePoint ℂ) : Fin 2 → Set (OnePoint ℂ) := ![realCircle 0, {p}]

/-- The unit circle and a point, as a family of two sets. -/
def unitAndPoint (p : OnePoint ℂ) : Fin 2 → Set (OnePoint ℂ) := ![unitCircle 0, {p}]

/-- The union of the real circle and a point. -/
theorem iUnion_realAndPoint (p : OnePoint ℂ) :
    (⋃ i, realAndPoint p i) = realCircle 0 ∪ {p} := by
  ext x
  simp [realAndPoint, Fin.exists_fin_two]
  exact or_comm

/-- The union of the unit circle and a point. -/
theorem iUnion_unitAndPoint (p : OnePoint ℂ) :
    (⋃ i, unitAndPoint p i) = unitCircle 0 ∪ {p} := by
  ext x
  simp [unitAndPoint, Fin.exists_fin_two]
  exact or_comm

/-- The unordered pair of the entry of a point of the first power and the fixed point `p`. -/
def addPoint (p : OnePoint ℂ) (v : Fin 1 → OnePoint ℂ) : SymmetricProductSpace (OnePoint ℂ) 2 :=
  SymmetricProductSpace.mk ![v 0, p]

/-- Adding a point is continuous. -/
theorem continuous_addPoint (p : OnePoint ℂ) : Continuous (addPoint p) := by
  refine SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const

/-- A disc of points with the constant second point `p`. -/
def addPointDisk (p : OnePoint ℂ) (u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace (OnePoint ℂ) 2) :=
  ⟨fun z => addPoint p (u z), (continuous_addPoint p).comp u.continuous⟩

/-- The extension of a disc with a constant second point. -/
theorem diskExtension_addPointDisk (p : OnePoint ℂ)
    (u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)) (z : ℂ) :
    diskExtension (addPointDisk p u) z = addPoint p (diskExtension u z) := by
  unfold diskExtension
  split_ifs <;> rfl

/-- The bigon with the constant second point `p`. -/
def bigonTwo (p : OnePoint ℂ) : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (OnePoint ℂ) 2) :=
  addPointDisk p (bigon 0)

/-- The extension of the bigon with a constant second point. -/
theorem diskExtension_bigonTwo (p : OnePoint ℂ) (z : ℂ) :
    diskExtension (bigonTwo p) z = addPoint p (diskExtension (bigon 0) z) :=
  diskExtension_addPointDisk p (bigon 0) z

/-- The bigon with a constant second point is a Whitney disc. -/
theorem isWhitneyDisk_bigonTwo (p : OnePoint ℂ) :
    IsWhitneyDisk (torus (realAndPoint p)) (torus (unitAndPoint p))
      (addPoint p (pt (-1))) (addPoint p (pt 1)) (bigonTwo p) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigon 0
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ⟨![bigon 0 z 0, p], ?_, rfl⟩,
    fun z hn hre => ⟨![bigon 0 z 0, p], ?_, rfl⟩⟩
  · change addPoint p (bigon 0 z) = _
    rw [h1 z hz, corner_zero]
  · change addPoint p (bigon 0 z) = _
    rw [h2 z hz, corner_zero, neg_neg]
  · intro k
    fin_cases k
    · exact FirstPower.mem_torus_model_iff.1 (h3 z hn hre)
    · rfl
  · intro k
    fin_cases k
    · exact FirstPower.mem_torus_model_iff.1 (h4 z hn hre)
    · rfl

/-- For `x ≠ p` the pair with `p` contains `x` exactly when its other entry is `x`. -/
theorem exists_mem_addPoint_iff {p x : OnePoint ℂ} (hxp : x ≠ p) (v : Fin 1 → OnePoint ℂ) :
    (∃ q, SymmetricProductSpace.mk q = addPoint p v ∧ ∃ k, q k = x) ↔ v 0 = x := by
  refine ⟨?_, fun h => ⟨![v 0, p], rfl, 0, h⟩⟩
  rintro ⟨q, hq, k, hk⟩
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ q).1 hq.symm
  subst hσ
  rw [Function.comp_apply] at hk
  generalize σ k = i at hk
  fin_cases i
  · simpa using hk
  · exact absurd (by simpa using hk) hxp.symm

/-- A constant second point does not change the multiplicity at any other point. -/
theorem hasMultiplicity_addPointDisk {p x : OnePoint ℂ} (hxp : x ≠ p)
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)} {n : ℤ} (h : HasMultiplicity qS x u n) :
    HasMultiplicity SymmetricProductSpace.mk x (addPointDisk p u) n := by
  obtain ⟨Z, ε, h1, h2, h3⟩ := h
  have hone : ∀ v : Fin 1 → OnePoint ℂ, (∃ q, qS q = v ∧ ∃ k, q k = x) ↔ v 0 = x := fun v =>
    ⟨fun ⟨q, hq, k, hk⟩ => by rw [← hq]; rwa [Subsingleton.elim k 0] at hk,
      fun h => ⟨v, rfl, 0, h⟩⟩
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, h3⟩
  · rw [diskExtension_addPointDisk, exists_mem_addPoint_iff hxp, ← hone]
    exact h1 z hz
  · obtain ⟨hn, hu, r, L, hr0, hrc, hre, hrd⟩ := h2 z₀ hz₀
    refine ⟨hn, fun q hq => ?_, r, L, hr0, hrc, hre.mono fun z hz => ?_, hrd⟩
    · rw [diskExtension_addPointDisk] at hq
      have hv : diskExtension u z₀ 0 = x :=
        (hone _).1 ((h1 z₀ (mem_closedBall_zero_iff.2 hn.le)).2 hz₀)
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ q).1 hq.symm
      refine ⟨σ.symm 0, by rw [hσ]; simpa using hv, fun k hk => ?_⟩
      rw [hσ, Function.comp_apply] at hk
      rw [Equiv.eq_symm_apply]
      generalize σ k = i at hk
      fin_cases i
      · rfl
      · exact absurd (by simpa using hk) hxp.symm
    · obtain ⟨q, hq, k, hk⟩ := hz
      refine ⟨![q 0, p], ?_, 0, ?_⟩
      · rw [diskExtension_addPointDisk, ← hq]
        rfl
      · rw [Subsingleton.elim k 0] at hk
        simpa using hk

/-- The multiplicities of the bigon with a constant second point. -/
theorem hasMultiplicity_bigonTwo {p x : OnePoint ℂ} (hx : x ∈ offCircles) (hxp : x ≠ p) :
    HasMultiplicity SymmetricProductSpace.mk x (bigonTwo p) (bigonWeight x) :=
  hasMultiplicity_addPointDisk hxp (hasMultiplicity_bigon_zero hx)

/-- The class of the bigon with a constant second point. -/
def bigonClassTwo (p : OnePoint ℂ) :
    WhitneyClass (torus (realAndPoint p)) (torus (unitAndPoint p))
      (addPoint p (pt (-1))) (addPoint p (pt 1)) :=
  Quot.mk _ ⟨bigonTwo p, isWhitneyDisk_bigonTwo p⟩

/-- The one multiplicity of the class of the bigon with a constant second point. -/
theorem hasClassMultiplicity_bigonTwo_iff {p x : OnePoint ℂ} (hx : x ∈ offCircles) (hxp : x ≠ p)
    (n : ℤ) : HasClassMultiplicity SymmetricProductSpace.mk (realAndPoint p) (unitAndPoint p) x
      (bigonClassTwo p) n ↔ n = bigonWeight x := by
  have h : HasClassMultiplicity SymmetricProductSpace.mk (realAndPoint p) (unitAndPoint p) x
      (bigonClassTwo p) (bigonWeight x) :=
    ⟨bigonTwo p, isWhitneyDisk_bigonTwo p, rfl, hasMultiplicity_bigonTwo hx hxp⟩
  obtain ⟨hxr, hxu⟩ := notMem_of_mem_offCircles hx 0
  refine ⟨fun hn => ClassMultiplicity.hasClassMultiplicity_unique
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun k => ?_) (fun k => ?_) hn h, fun hn => hn ▸ h⟩
  · fin_cases k
    · exact hxr
    · exact fun hk => hxp hk
  · fin_cases k
    · exact hxu
    · exact fun hk => hxp hk

end

end GreatCircles

end FloerAnalysis
