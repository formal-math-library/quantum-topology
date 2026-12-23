/-
Lemmas only: the signed counts of a finger model at the complex structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.AppendedSigns
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.PolygonPath
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.BP.FingerCopy
import Canon.Lemmas.FloerAnalysis.BP.FingerPositive
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# The signed counts of a finger model

At the complex structures the blocked classes with discs of a nice diagram are those of its
polygons off both kinds of points, and on a rigid diagram there is at most one orbit between two
generators.  In a finger model with the new point in the half moon and an old one in the finger
the two new bigons are not blocked, so the signed counts keep the new point of a generator and
are then those of the smaller diagram, up to signs of the generators.

## Main results

* `FarFloer.Signs.isPolygonClass_of_mem_unparametrizedModuli`: blocked discs are polygons.
* `FarFloer.Signs.exists_isBlockedClass_of_isPolygonClass`: blocked polygons have discs.
* `FarFloer.Signs.exists_signs_signedCount_finger`: the counts of a finger model.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- At the complex structure the blocked class of a disc has a polygon as domain, off both kinds
of points. -/
theorem isPolygonClass_of_mem_unparametrizedModuli (A : AnalyticData D) (hnice : IsNiceForW D)
    (hR : IsRigid D z) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (hφ : IsBlockedClass D z x y φ)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y φ) :
    ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ IsPolygonClass D x y f ∧
      ∀ p ∈ z, f p = 0 := by
  obtain ⟨f, hf, hp⟩ :=
    exists_polygon_of_isBlockedClass A hnice hφ A.isPath_complexStructurePath hO
  exact ⟨f, hf, ⟨⟨φ, hf, hφ.isWFree_and_index.2⟩,
    (hf.isWFree_iff fun m => D.w_notMem m).1 hφ.isWFree_and_index.1, hp⟩,
    fun p hp => ((hf _ (hR.vanishes.mem_offCurves hp) 0).1 ((hφ.2.2 p hp 0).2 rfl)).symm⟩

/-- A polygon off both kinds of points is the domain of a blocked class with a disc at the
complex structure. -/
theorem exists_isBlockedClass_of_isPolygonClass (A : AnalyticData D) (hnice : IsNiceForW D)
    (hR : IsRigid D z) {x y : D.Generator} {f : D.Surface → ℤ} (hf : IsPolygonClass D x y f)
    (hfz : ∀ p ∈ z, f p = 0) :
    ∃ φ O, IsBlockedClass D z x y φ ∧ IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y φ := by
  obtain ⟨⟨φ₀, hφ₀, hμ⟩, hw, hp⟩ := hf
  have hiff := fun ψ => isBlockedClass_iff_isDomain (ψ := ψ) hR hφ₀ hw hfz hμ
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨φ, hφ, -, hone, -, -⟩ := exists_unique_class_of_polygon A hR hnice (p := 4)
    Orientation.two_lt_four Orientation.four_ne_top ((hiff φ₀).2 hφ₀) hφ₀ hp
  obtain ⟨O, hO⟩ := nonempty_of_ncard_ne_zero (hone.trans_ne one_ne_zero)
  exact ⟨φ, O, hφ, (hiff φ).1 hφ, hO⟩

/-- On a nice rigid diagram at the complex structure there is at most one blocked orbit between
two generators. -/
theorem subsingleton_blockedOrbits (A : AnalyticData D) (hnice : IsNiceForW D) (hR : IsRigid D z)
    (x y : D.Generator) :
    Subsingleton (Σ φ : {φ // IsBlockedClass D z x y φ}, ↥(unparametrizedModuli
      𝓘(ℝ, Fin D.d → ℂ) (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y φ.1)) := by
  refine ⟨?_⟩
  rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩
  obtain ⟨f, hf, hp⟩ :=
    exists_polygon_of_isBlockedClass A hnice hφ A.isPath_complexStructurePath hO
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨φ₀, -, -, hone, hnone, -⟩ := exists_unique_class_of_polygon A hR hnice (p := 4)
    Orientation.two_lt_four Orientation.four_ne_top hφ hf hp
  obtain rfl : φ = φ₀ := by_contra fun hne => Set.notMem_empty _ (hnone φ hφ hne ▸ hO)
  obtain rfl : φ' = φ := by_contra fun hne => Set.notMem_empty _ (hnone φ' hφ' hne ▸ hO')
  obtain ⟨O₁, hO₁⟩ := ncard_eq_one.1 hone
  obtain rfl : O = O₁ := hO₁.le hO
  obtain rfl : O' = O := hO₁.le hO'
  rfl

/-- A blocked orbit at the complex structure of a nice rigid diagram has the sign that is its
count. -/
theorem exists_hasDiskSign_eq_signedCount (A : AnalyticData D) (hnice : IsNiceForW D)
    (hR : IsRigid D z)
    (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (hφ : IsBlockedClass D z x y φ)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y φ) :
    o.HasDiskSign (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) φ O
      (o.signedCount (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) x y
        (IsBlockedClass D z x y)) := by
  have := subsingleton_blockedOrbits A hnice hR x y
  rw [signedCount_eq_finsum o inferInstance,
    finsum_eq_single _ ⟨⟨φ, hφ⟩, O, hO⟩ fun t ht => absurd (Subsingleton.elim _ _) ht]
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hsg : ∀ ε : ℤ, o.diskSign (complexStructurePath (d := D.d)
      (SymmetricProductSpace D.Surface D.d)) φ O = ε → (ε = 1 ∨ ε = -1) →
      o.HasDiskSign (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        φ O ε := by
    rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
      split_ifs at hd with h1 h2 <;> first | assumption | norm_num at hd
  exact hsg _ rfl (diskSign_eq_one_or_of_isRegularDisc A (p := 4) Orientation.two_lt_four
    Orientation.four_ne_top (fun _ hK => hK) o A.isPath_complexStructurePath
    hφ.isWFree_and_index.2
    (fun _ hu => isRegularDisc_complexStructurePath A hR hnice Orientation.two_lt_four
      Orientation.four_ne_top hφ hu) hO)

variable {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k} {x₀ y₀ zn q : D.Surface}

open Classical in
/-- A disc of a blocked class of a finger model keeps the new point and is then a polygon of the
smaller diagram off both kinds of points. -/
theorem exists_smaller_polygon (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) (hnice : IsNiceForW D)
    (hnice' : IsNiceForW P.addPair) (hR' : IsRigid P.addPair (insert zn z))
    (A' : AnalyticData P.addPair) {t t' : D.Generator} {u v : ↥(range P.a ∩ range P.b)}
    {φ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (P.generatorEquiv (t, u) : SymmetricProductSpace P.addPair.Surface P.addPair.d)
      (P.generatorEquiv (t', v))}
    (hφ : IsBlockedClass P.addPair (insert zn z) (P.generatorEquiv (t, u))
      (P.generatorEquiv (t', v)) φ)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace P.addPair.Surface P.addPair.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.addPair.d → ℂ)
      (complexStructurePath (d := P.addPair.d)
        (SymmetricProductSpace P.addPair.Surface P.addPair.d))
      (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (P.generatorEquiv (t, u) : SymmetricProductSpace P.addPair.Surface P.addPair.d)
      (P.generatorEquiv (t', v)) φ) :
    u = v ∧ ∃ g, IsPolygonClass D t t' g ∧ ∀ p ∈ z, g p = 0 := by
  obtain ⟨f, -, hf, hfz⟩ := isPolygonClass_of_mem_unparametrizedModuli (D := P.addPair)
    (z := insert zn z) A' hnice'
    hR' hφ hO
  rcases h.polygonClass_cases hd2 (hasIndexFormula D) (hasIndexFormula P.addPair) hnice hf with
    ⟨huv, g, hg, he⟩ | ⟨-, he | he⟩
  · exact ⟨huv, g, hg, fun p hp => (he (hz.off p hp)).symm.trans
      (hfz p (Finset.mem_insert_of_mem hp))⟩
  · have := (he hz.new_off).symm.trans (hfz zn (Finset.mem_insert_self _ _))
    simp [hz.new_mem] at this
  · have := (he (hz.off q hz.q_mem.1)).symm.trans (hfz q (Finset.mem_insert_of_mem hz.q_mem.1))
    simp [hz.q_mem.2] at this

open Classical in
/-- **Where the signs agree** the count between two generators with one new point is that between
the old ones. -/
theorem signedCount_finger_eq (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) (hnice : IsNiceForW D)
    (hnice' : IsNiceForW P.addPair) (hR : IsRigid D z) (hR' : IsRigid P.addPair (insert zn z))
    {A : AnalyticData D} {A' : AnalyticData P.addPair} {u : ↥(range P.a ∩ range P.b)}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (o' : CoherentOrientation {J | A'.IsPath J} (torus (range ∘ P.addPair.lower))
      (torus (range ∘ P.addPair.upper)))
    (hsign : ∀ (t t' : D.Generator) (g : D.Surface → ℤ), IsPolygonClass D t t' g →
      ∀ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (t : SymmetricProductSpace D.Surface D.d) t')
        (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ε : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g →
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (t : SymmetricProductSpace D.Surface D.d) t' ψ →
      o.HasDiskSign (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        ψ O ε →
      ∀ (ψ' : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
          (P.generatorEquiv (t, u) : SymmetricProductSpace P.addPair.Surface P.addPair.d)
          (P.generatorEquiv (t', u)))
        (O' : Set C(Metric.closedBall (0 : ℂ) 1,
          SymmetricProductSpace P.addPair.Surface P.addPair.d)),
      IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ' g →
      O' ∈ unparametrizedModuli 𝓘(ℝ, Fin P.addPair.d → ℂ)
        (complexStructurePath (d := P.addPair.d)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d))
        (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
        (P.generatorEquiv (t, u) : SymmetricProductSpace P.addPair.Surface P.addPair.d)
        (P.generatorEquiv (t', u)) ψ' →
      o'.HasDiskSign (x := P.generatorEquiv (t, u)) (y := P.generatorEquiv (t', u))
        (complexStructurePath (d := P.addPair.d)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d)) ψ' O' ε)
    (t t' : D.Generator) :
    o'.signedCount (complexStructurePath (d := P.addPair.d)
        (SymmetricProductSpace P.addPair.Surface P.addPair.d)) (P.generatorEquiv (t, u))
        (P.generatorEquiv (t', u))
        (IsBlockedClass P.addPair (insert zn z) (P.generatorEquiv (t, u))
          (P.generatorEquiv (t', u))) =
      o.signedCount (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) t t'
        (IsBlockedClass D z t t') := by
  have := subsingleton_blockedOrbits A hnice hR t t'
  have := subsingleton_blockedOrbits (D := P.addPair) (z := insert zn z) A' hnice' hR'
      (P.generatorEquiv (t, u))
    (P.generatorEquiv (t', u))
  by_cases hex : ∃ g, IsPolygonClass D t t' g ∧ ∀ p ∈ z, g p = 0
  · obtain ⟨g, hg, hgz⟩ := hex
    obtain ⟨φ, O, hφ, hdom, hO⟩ := exists_isBlockedClass_of_isPolygonClass A hnice hR hg hgz
    have hgc := eventually_domain_eq D hdom
    have hgn : g zn = 0 := by
      rw [h.apply_half u.2 hgc hz.new_mem, ← (h.toIsFinger.apply_eq u.2 hgc).2]
      exact hg.2.1 j
    obtain ⟨φ', O', hφ', hdom', hO'⟩ := exists_isBlockedClass_of_isPolygonClass
      (D := P.addPair) (z := insert zn z) A' hnice' hR' (h.isPolygonClass_append u hg)
      fun p hp => by
        rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [hgn, hgz p hp]
    exact Orientation.hasDiskSign_unique o'
      (exists_hasDiskSign_eq_signedCount (D := P.addPair) (z := insert zn z) A' hnice' hR' o'
        hφ' hO')
      (hsign t t' g hg φ O _ hdom hO (exists_hasDiskSign_eq_signedCount A hnice hR o hφ hO) φ' O'
        hdom' hO')
  · rw [signedCount_eq_finsum o' inferInstance, signedCount_eq_finsum o inferInstance,
      finsum_eq_zero_of_forall_eq_zero fun s => (hex ?_).elim,
      finsum_eq_zero_of_forall_eq_zero fun s => (hex ?_).elim]
    · obtain ⟨f, -, hf⟩ := isPolygonClass_of_mem_unparametrizedModuli A hnice hR s.1.2 s.2.2
      exact ⟨f, hf⟩
    · exact (exists_smaller_polygon h hz hd2 hnice hnice' hR' A' s.1.2 s.2.2).2

open Classical in
/-- **The signed counts of a finger model** vanish between generators with different new points
and are those of the smaller diagram otherwise, up to signs of the generators, when appending each
new point keeps the signs. -/
theorem exists_signs_signedCount_finger (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) (hnice : IsNiceForW D)
    (hnice' : IsNiceForW P.addPair) (hR : IsRigid D z) (hR' : IsRigid P.addPair (insert zn z))
    (hsign : ∀ u, HasAppendedSigns P u) {A : AnalyticData D} (A' : AnalyticData P.addPair)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (o' : CoherentOrientation {J | A'.IsPath J} (torus (range ∘ P.addPair.lower))
      (torus (range ∘ P.addPair.upper))) :
    ∃ s : D.Generator → ↥(range P.a ∩ range P.b) → ℤˣ, ∀ t t' u v,
      o'.signedCount (complexStructurePath (d := P.addPair.d)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d)) (P.generatorEquiv (t, u))
          (P.generatorEquiv (t', v))
          (IsBlockedClass P.addPair (insert zn z) (P.generatorEquiv (t, u))
            (P.generatorEquiv (t', v))) =
        if u = v then (s t u * s t' u : ℤˣ) * o.signedCount
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) t t'
          (IsBlockedClass D z t t') else 0 := by
  choose o₁ o₁' hsame using fun u => hsign u A A'
  choose s hs using fun u => exists_signs_signedCount_eq o (o₁ u) hR
  choose s' hs' using fun u => exists_signs_signedCount_eq (o₁' u) o' hR'
  refine ⟨fun t u => s' u (P.generatorEquiv (t, u)) * s u t, fun t t' u v => ?_⟩
  split_ifs with huv
  · subst huv
    rw [hs' u, signedCount_finger_eq h hz hd2 hnice hnice' hR hR' (o₁ u) (o₁' u) (hsame u), hs u]
    push_cast
    ring
  · have := subsingleton_blockedOrbits (D := P.addPair) (z := insert zn z) A' hnice' hR'
      (P.generatorEquiv (t, u))
      (P.generatorEquiv (t', v))
    rw [signedCount_eq_finsum o' inferInstance]
    exact finsum_eq_zero_of_forall_eq_zero fun r =>
      absurd (exists_smaller_polygon h hz hd2 hnice hnice' hR' A' r.1.2 r.2.2).1 huv

end FarFloer.Signs

end
