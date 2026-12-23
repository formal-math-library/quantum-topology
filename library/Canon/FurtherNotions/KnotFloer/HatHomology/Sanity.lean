/-
Tests for hat knot Floer homology.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Canon.Knot.ConnectedSum.Witnesses.AlexanderPolynomial
import Canon.Lemmas.Algebra.GradedEulerChar
import Canon.Lemmas.FurtherTheory.KnotFloerTau.Isotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.KnotFloer.AnalyticKnotDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.CyclesModBoundaries
import Canon.Lemmas.FurtherNotions.KnotFloer.EulerSum
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkTransport
import Canon.Lemmas.FurtherNotions.KnotFloer.ModTwo
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing
import Canon.Lemmas.FurtherNotions.KnotFloer.Orientation
import Canon.Lemmas.FurtherNotions.KnotFloer.SignedBigon
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex
import Canon.Models.FurtherNotions.KnotFloer.WaveCounts
import Canon.FurtherNotions.KnotFloer.HatHomology

/-!
# Tests for hat knot Floer homology

* In the plane, with the real axis and the punctured circle, the bigon counts with its sign when
  both basepoints are off it and does not count otherwise.  It cancels two generators.
* Without disks the homology in a bidegree is free on its generators.
* With a coherent system of orientations the count is the signed count of the system.
* On the diagram of the trefoil two disks leave the middle generator.  Each counts `1` or `-1`
  unless a basepoint lies in it, and every pair of signs occurs.
* On a diagram of a knot the coefficients of the differential are the signed counts of the source,
  and it lowers the Maslov grading by one and keeps the Alexander grading.  Over the field with two
  elements differential and homology are those of the hat complexes of links.
* For a generic path the differential squares to zero, by its signs, and the Euler characteristic of
  what is read on the diagram is the Alexander polynomial of the knot.
* Every knot: two such modules are isomorphic in every bidegree, they are finitely generated and
  zero in almost all bidegrees, and isotopic knots have the same.
* The unknot: one generator, in bidegree `(0, 0)`, as read on its diagrams of genus zero.
* The right-handed trefoil: three generators, in the bidegrees `(0, 1)`, `(-1, 0)` and `(-2, -1)`,
  as read on a diagram of genus one.  The modules of the unknot and of the left-handed trefoil are
  others.
-/

namespace FurtherNotions.KnotFloer

open HeegaardFloer

open scoped Manifold ContDiff

/-! ### The differential -/

/-- **The coefficients.**  When there are finitely many generators, the coefficient of `y` in the
differential of `x` is the signed number of disks from `x` to `y`. -/
theorem IsHatHomology.differential_single_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ε : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ) (R : Type*) [CommRing R]
    [Finite ↥(torus.model q a ∩ torus.model q b)] (x y : ↥(torus.model q a ∩ torus.model q b)) :
    IsHatHomology.differential q a b w z J ε R (Finsupp.single x 1) y =
      IsHatHomology.count q a b w z J ε x y :=
  linearCombination_finsum_single_apply _ x y

/-! ### The bigon in the plane -/

section Bigon

open PlaneModel Complex IntegralHomologySanity

/-- The bigon counts with its sign when its multiplicities `m`, `n` at the basepoints are zero. -/
theorem IsHatHomology.count_bigon {w z : ℂ} {m n : ℤ}
    (hw : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily w bigonClass k
      ↔ k = m)
    (hz : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass k
      ↔ k = n) (ε : PlaneSigns) :
    IsHatHomology.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily w z standardStructure ε
        genMinus genPlus =
      if m = 0 ∧ n = 0 then ε genMinus genPlus bigonClass bigonOrbit else 0 := by
  classical
  exact (finsum_bigon (P := fun _ _ φ => AnalyticDiagram.integralHomology.IsCounted _ _ _ w φ 0 ∧
    AnalyticDiagram.integralHomology.IsCounted _ _ _ z φ 0) ε).trans (finsum_eq_if.trans (if_congr
      (and_congr ((isCounted_bigonClass_iff w hw 0).trans eq_comm)
        ((isCounted_bigonClass_iff z hz 0).trans eq_comm)) rfl rfl))

/-- **Both basepoints are avoided.**  Off the disk the bigon counts with its sign, a minus sign
included; with one of the basepoints inside it does not count. -/
theorem IsHatHomology.count_bigon_values :
    IsHatHomology.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I) (3 * I)
        standardStructure (fun _ _ _ _ => -1) genMinus genPlus = -1 ∧
      IsHatHomology.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2) (3 * I)
        standardStructure (fun _ _ _ _ => -1) genMinus genPlus = 0 ∧
      IsHatHomology.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I) (I / 2)
        standardStructure (fun _ _ _ _ => -1) genMinus genPlus = 0 := by
  have h : ∀ z : ℂ, 1 < ‖z‖ ∧ z.im ≠ 0 → ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p)
      axisFamily circleFamily z bigonClass k ↔ k = 0 :=
    fun _ hz _ => hasClassMultiplicity_bigonClass_iff_of_off (Or.inr hz)
  have h₁ : ∀ k, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
      bigonClass k ↔ k = 1 :=
    fun _ => hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num)
  exact ⟨(count_bigon (h _ (by norm_num)) (h _ (by norm_num)) _).trans (if_pos ⟨rfl, rfl⟩),
    (count_bigon h₁ (h _ (by norm_num)) _).trans (if_neg fun h => one_ne_zero h.1),
    (count_bigon (h _ (by norm_num)) h₁ _).trans (if_neg fun h => one_ne_zero h.2)⟩

/-- Only the count from `-1` to `1` can be nonzero. -/
theorem IsHatHomology.count_eq_zero (w z : ℂ) (ε : PlaneSigns) {x y : PlaneGen}
    (h : ¬ (x = genMinus ∧ y = genPlus)) :
    IsHatHomology.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily w z standardStructure ε
      x y = 0 :=
  finsum_eq_zero (P := fun _ _ φ => AnalyticDiagram.integralHomology.IsCounted _ _ _ w φ 0 ∧
    AnalyticDiagram.integralHomology.IsCounted _ _ _ z φ 0) ε (fun _ _ _ h => (h.1.1 1).2 rfl) h

/-- The differential of the bigon with the sign `-1`, over any ring and with both basepoints off it:
`-1` goes to `-1` times `1`, which is a cycle. -/
theorem IsHatHomology.differential_bigon (R : Type) [CommRing R] :
    IsHatHomology.differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I) (3 * I)
        standardStructure (fun _ _ _ _ => -1) R (Finsupp.single genMinus 1) =
      Finsupp.single genPlus (-1) ∧
    IsHatHomology.differential (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I) (3 * I)
        standardStructure (fun _ _ _ _ => -1) R (Finsupp.single genPlus 1) = 0 := by
  have h : ∀ z : ℂ, 1 < ‖z‖ ∧ z.im ≠ 0 → AnalyticDiagram.integralHomology.IsCounted
      (fun p : Fin 1 → ℂ => p) axisFamily circleFamily z bigonClass 0 := fun z hz =>
    (isCounted_bigonClass_iff z
      (fun _ => hasClassMultiplicity_bigonClass_iff_of_off (Or.inr hz)) 0).2 rfl
  exact ⟨(linearCombination_genMinus (fun _ _ _ _ => -1) R (fun _ _ _ h => (h.1.1 1).2 rfl)
      ⟨h _ (by norm_num), h _ (by norm_num)⟩).trans (by rw [Int.cast_neg, Int.cast_one]),
    linearCombination_genPlus (fun _ _ _ _ => -1) R fun _ _ _ h => (h.1.1 1).2 rfl⟩

open Classical in
/-- **A disk cancels two generators.**  Off the basepoints the bigon leaves no homology, when its
start is one higher in the Maslov grading and the Alexander gradings agree. -/
theorem IsHatHomology.subsingleton_piece_bigon (m s : ℤ) :
    Subsingleton (IsHatHomology.piece (IsHatHomology.differential (fun p : Fin 1 → ℂ => p)
      axisFamily circleFamily (2 * I) (3 * I) standardStructure (fun _ _ _ _ => -1) ℤ)
      (fun x => if x = genMinus then 1 else 0) (fun _ => 5) m s) := by
  obtain ⟨h₁, h₂⟩ := differential_bigon ℤ
  have h₃ : ∀ n : ℤ, Finsupp.single genMinus n = n • Finsupp.single genMinus 1 := by simp
  have h₄ : ∀ n : ℤ, Finsupp.single genPlus n = n • Finsupp.single genPlus 1 := by simp
  refine subsingleton_cyclesModBoundaries fun c hc hdc => ?_
  have hc' : c = Finsupp.single genMinus (c genMinus) + Finsupp.single genPlus (c genPlus) :=
    Finsupp.ext fun x => by
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;> simp [genMinus_ne_genPlus.symm]
  rw [hc', map_add, h₃, h₄, map_smul, map_smul, h₁, h₂, smul_zero, add_zero, Finsupp.smul_single,
    Finsupp.single_eq_zero, smul_eq_mul, mul_neg, mul_one, neg_eq_zero] at hdc
  refine ⟨Finsupp.single genMinus (-c genPlus), ?_, ?_⟩
  · by_cases h : c genPlus = 0
    · simp [h]
    · refine Finsupp.single_mem_supported ℤ _ ?_
      simpa [genMinus_ne_genPlus.symm, eq_comm (b := m)] using hc (Finsupp.mem_support_iff.2 h)
  · rw [h₃, map_smul, h₁, Finsupp.smul_single]
    conv_rhs => rw [hc', hdc]
    simp

end Bigon

/-- **No disks.**  For the zero differential the homology in a bidegree is free on its generators.
-/
theorem IsHatHomology.nonempty_piece_zero {R G : Type*} [CommRing R] (M A : G → ℤ) (m s : ℤ) :
    Nonempty (IsHatHomology.piece (0 : Module.End R (G →₀ R)) M A m s ≃ₗ[R]
      ({x | M x = m ∧ A x = s} →₀ R)) :=
  nonempty_cyclesModBoundaries_equiv (fun _ _ => rfl) fun _ _ => rfl

/-! ### Coherent orientations -/

section Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (o : CoherentOrientation 𝒥 (torus a) (torus b))
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- **The signed count.**  For the signs of a coherent system of orientations the count is the
signed count of disks of the system, in the classes of index one that avoid both basepoints. -/
theorem IsHatHomology.count_eq_signedCount (x y : ↥(torus a ∩ torus b)) :
    IsHatHomology.count SymmetricProductSpace.mk a b w z J (fun _ _ φ O => o.diskSign J φ O) x y =
      o.signedCount J x y fun φ =>
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b w φ 0 ∧
          AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b z φ 0 := by
  exact finsum_congr fun φ => @finsum_eq_if _ _ _ (Classical.propDecidable _) _

/-- The orientations of the generators `x` and `y` change the sign of the disks between them. -/
theorem IsHatHomology.count_changeAtGenerators (f : ↥(torus a ∩ torus b) → ℤˣ)
    (x y : ↥(torus a ∩ torus b)) :
    IsHatHomology.count SymmetricProductSpace.mk a b w z J
        (fun _ _ φ O => (FloerAnalysis.Orientation.changeAtGenerators o f).diskSign J φ O) x y =
      (f x * f y : ℤˣ) * IsHatHomology.count SymmetricProductSpace.mk a b w z J
        (fun _ _ φ O => o.diskSign J φ O) x y := by
  rw [count_eq_signedCount, count_eq_signedCount, signedCount_changeAtGenerators]

end Signs

/-! ### The waves -/

section Waves

open FurtherTheory.TrefoilDiagram FloerAnalysis

variable (A : AnalyticData diagram)

open Classical in
/-- **Two disks with signs.**  The two waves on the torus cross three times.  For the complex
structure and marked points `p`, `q` there is one disk from the middle crossing to each of the outer
ones, with a sign `ε`, as long as neither point lies in the lens between the two, and no other.
With the first two marked points this is the diagram of the right-handed trefoil, and no disk
counts. -/
theorem IsHatHomology.exists_count_waves
    (o : CoherentOrientation {J | A.IsPath J} (torus (Set.range ∘ lowerCurve))
      (torus (Set.range ∘ upperCurve))) :
    ∃ ε : Fin 3 → ℤˣ, ∀ p ∈ markedPoints, ∀ q ∈ markedPoints, ∀ i j : Fin 3,
      IsHatHomology.count SymmetricProductSpace.mk (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve)
          p q wavePath (fun _ _ φ O => o.diskSign wavePath φ O) (gen i) (gen j) =
        if i = 1 ∧ (j = 0 ∧ p ≠ wPoint ∧ q ≠ wPoint ∨ j = 2 ∧ p ≠ zPoint ∧ q ≠ zPoint) then
          (ε j : ℤ) else 0 := by
  obtain ⟨ε, hε⟩ := exists_signedCount_waves A (fun _ h => h) o
  refine ⟨ε, fun p hp q hq i j => ?_⟩
  refine (IsHatHomology.count_eq_signedCount o _ _ _).trans ((hε i j _ fun φ h => by
    obtain ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := (isCounted_waves_iff hp φ).1 h.1 <;> rfl).trans
      (if_congr ⟨?_, ?_⟩ rfl rfl))
  · rintro ⟨φ, h1, h2⟩
    have h1' := (isCounted_waves_iff hp φ).1 h1
    have h2' := (isCounted_waves_iff hq φ).1 h2
    grind
  · rintro ⟨rfl, h⟩
    obtain ⟨φ⟩ := exists_class_from_middle j
    refine ⟨φ, (isCounted_waves_iff hp φ).2 ?_, (isCounted_waves_iff hq φ).2 ?_⟩ <;> grind

open Classical in
/-- **Every pair of signs occurs**, as the orientations of the generators may be changed. -/
theorem IsHatHomology.exists_count_waves_eq (η : Fin 3 → ℤˣ) :
    ∃ o : CoherentOrientation {J | A.IsPath J} (torus (Set.range ∘ lowerCurve))
        (torus (Set.range ∘ upperCurve)),
      ∀ j, IsHatHomology.count SymmetricProductSpace.mk (Set.range ∘ lowerCurve)
          (Set.range ∘ upperCurve) outerPoint outerPoint wavePath
          (fun _ _ φ O => o.diskSign wavePath φ O) (gen 1) (gen j) =
        if j = 1 then 0 else (η j : ℤ) := by
  obtain ⟨o⟩ := nonempty_orientation_waves A
  obtain ⟨ε, hε⟩ := IsHatHomology.exists_count_waves A o
  set e := Equiv.ofBijective gen gen_bijective
  have he : ∀ i, e.symm (gen i) = i := e.symm_apply_apply
  refine ⟨Orientation.changeAtGenerators o fun x => if e.symm x = 1 then 1 else
    ε (e.symm x) * η (e.symm x), fun j => ?_⟩
  obtain ⟨-, hwo, hzo⟩ := markedPoints_ne
  refine (IsHatHomology.count_changeAtGenerators o _ _ _ _).trans
    ((congrArg _ (hε _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inr rfl)) 1 j)).trans ?_)
  have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  fin_cases j <;> simp [he, hwo.symm, hzo.symm] <;> linear_combination (η _ : ℤ) * hu (ε _)

/-- **The homology of a complex with a disk.**  With the first and the third marked point as
basepoints one lens is left.  The differential joins two of the three generators, in the bidegrees
`(-1, -1)` and `(-2, -1)`, and the homology is free of rank one, in bidegree `(0, 0)`. -/
theorem IsHatHomology.nonempty_piece_waves
    (o : CoherentOrientation {J | A.IsPath J} (torus (Set.range ∘ lowerCurve))
      (torus (Set.range ∘ upperCurve))) (R : Type) [CommRing R]
    {M N : ↥(torus (Set.range ∘ lowerCurve) ∩ torus (Set.range ∘ upperCurve)) → ℤ}
    (hM : ∀ i, M (gen i) = ![0, -1, -2] i) (hN : ∀ i, N (gen i) = ![0, -1, -1] i) :
    Nonempty (IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
        (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) wPoint outerPoint wavePath
        (fun _ _ φ O => o.diskSign wavePath φ O) R) M N 0 0 ≃ₗ[R] R) ∧
      ∀ m s, ¬ (m = 0 ∧ s = 0) → Subsingleton (IsHatHomology.piece (IsHatHomology.differential
        SymmetricProductSpace.mk (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) wPoint outerPoint
        wavePath (fun _ _ φ O => o.diskSign wavePath φ O) R) M N m s) := by
  obtain ⟨ε, hε⟩ := IsHatHomology.exists_count_waves A o
  obtain ⟨hwz, -, hzo⟩ := markedPoints_ne
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ lowerCurve) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ upperCurve)) :=
    Finite.of_surjective _ gen_bijective.2
  refine cyclesModBoundaries_cancel gen_bijective (u := ((ε 2 : ℤ) : R)) ?_ (fun i => ?_) hM hN
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · refine Finsupp.ext fun y => ?_
    obtain ⟨j, rfl⟩ := gen_bijective.2 y
    refine (differential_single_apply _ _ _ _ _ _ _ R _ _).trans
      ((congrArg Int.cast (hε _ (Or.inl rfl) _ (Or.inr (Or.inr rfl)) i j)).trans ?_)
    have hinj : ∀ i j, gen i = gen j ↔ i = j := fun i j => gen_bijective.1.eq_iff
    fin_cases i <;> fin_cases j <;> simp [hwz, hzo.symm, hinj]

end Waves

/-! ### Diagrams of knots -/

section Diagrams

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (o : CoherentOrientation 𝒥 (torus a) (torus b))
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (R : Type*) [CommRing R]
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- On a diagram of a knot the counted classes are those of Maslov index one that avoid both
basepoints. -/
theorem isCounted_iff (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {x y : ↥(torus a ∩ torus b)} (φ : WhitneyClass (torus a) (torus b) x.1 y.1) :
    (AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b w φ 0 ∧
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b z φ 0) ↔
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 := by
  have hμ := KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMaslovIndex h φ
  obtain ⟨hw, hz⟩ := KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMultiplicity h φ
  exact ⟨fun h' => ⟨(h'.1.1 1).2 rfl, (h'.1.2 0).2 rfl, (h'.2.2 0).2 rfl⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨⟨fun μ => ⟨fun h' => hμ.unique h' h1, fun e => e ▸ h1⟩,
      fun k => ⟨fun h' => hw.unique h' h2, fun e => e ▸ h2⟩⟩,
      fun μ => ⟨fun h' => hμ.unique h' h1, fun e => e ▸ h1⟩,
      fun k => ⟨fun h' => hz.unique h' h3, fun e => e ▸ h3⟩⟩⟩

/-- The differential of a diagram with the signs of a coherent system of orientations. -/
noncomputable abbrev diagramDifferential (w z : S) : Module.End R (↥(torus a ∩ torus b) →₀ R) :=
  IsHatHomology.differential SymmetricProductSpace.mk a b w z J (fun _ _ φ O => o.diskSign J φ O) R

/-- **The formula of the source.**  On a diagram of a knot the coefficient of `y` in the
differential of `x` is the signed number of holomorphic disks `φ` from `x` to `y` with `μ(φ) = 1`,
`n_w(φ) = 0` and `n_z(φ) = 0`. -/
theorem IsHatHomology.differential_apply (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    (x y : ↥(torus a ∩ torus b)) : diagramDifferential o J R w z (Finsupp.single x 1) y =
      ((o.signedCount J x y fun φ => HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 : ℤ) : R) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := finite_generators h
  refine (differential_single_apply _ _ _ _ _ _ _ R x y).trans (congrArg _ ?_)
  exact (count_eq_signedCount o J x y).trans
    (congrArg _ (funext fun φ => propext (isCounted_iff h φ)))

/-- A nonzero coefficient comes from a class of index one that avoids both basepoints. -/
theorem IsHatHomology.exists_class_of_differential_apply_ne_zero
    (h : IsKnotFilteredComplex.IsDiagramOf a b w z K) {x y : ↥(torus a ∩ torus b)}
    (hxy : diagramDifferential o J R w z (Finsupp.single x 1) y ≠ 0) :
    ∃ φ : WhitneyClass (torus a) (torus b) x.1 y.1,
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 := by
  by_contra! h0
  refine hxy ?_
  rw [differential_apply o J R h, CoherentOrientation.signedCount,
    finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun ⟨h1, h2, h3⟩ => h0 φ h1 h2 h3,
    Int.cast_zero]

/-- **The bidegree of the differential.**  It lowers the Maslov grading by one and keeps the
Alexander grading. -/
theorem IsHatHomology.differential_mem_supported (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {M A : ↥(torus a ∩ torus b) → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A) {m s : ℤ}
    {c : ↥(torus a ∩ torus b) →₀ R}
    (hc : c ∈ Finsupp.supported R R {x | M x = m + 1 ∧ A x = s}) :
    diagramDifferential o J R w z c ∈ Finsupp.supported R R {x | M x = m ∧ A x = s} := by
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine Submodule.sum_mem _ fun x hx => ?_
  change diagramDifferential o J R w z (Finsupp.single x (c x)) ∈ _
  rw [← mul_one (c x), ← Finsupp.smul_single', map_smul]
  refine Submodule.smul_mem _ _ fun y hy => ?_
  obtain ⟨φ, h1, h2, h3⟩ := exists_class_of_differential_apply_ne_zero o J R h
    (Finsupp.mem_support_iff.1 hy)
  obtain ⟨hM, hA⟩ := hc hx
  have e1 := hMA.1 x y φ 1 0 h1 h2
  have e2 := hMA.2 x y φ 0 0 h2 h3
  exact ⟨by omega, by omega⟩

/-- **Coefficients in the field with two elements.**  When every disk has a sign and finitely many
classes off `w` have disks, the differential over this field counts the disks without signs. -/
theorem IsHatHomology.differential_modTwo (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    (hs : ∀ (x y : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 y.1),
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 →
      ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 φ,
        o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1)
    (hfin : ∀ x y : ↥(torus a ∩ torus b), {φ : WhitneyClass (torus a) (torus b) x.1 y.1 |
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧ (unparametrizedModuli
          𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 φ).Nonempty}.Finite) :
    diagramDifferential o J (ZMod 2) w z =
      hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w) (fun _ => z) J := by
  refine congrArg (Finsupp.linearCombination (ZMod 2))
    (funext fun x => finsum_congr fun y => congrArg (Finsupp.single y) ?_)
  refine (congrArg _ (count_eq_signedCount o J x y)).trans (intCast_signedCount o J (fun φ => ?_)
    (fun φ hφ => hs x y φ ((isCounted_iff h φ).1 hφ).1)
    ((hfin x y).subset fun φ hφ => ⟨((isCounted_iff h φ).1 hφ.1).1,
      ((isCounted_iff h φ).1 hφ.1).2.1, hφ.2⟩))
  exact ⟨fun h => ⟨(h.1.1 1).2 rfl, fun μ => (h.1.1 μ).1, fun _ => ⟨h.1.2, h.2.2⟩⟩, fun h =>
    ⟨⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, (h.2.2 0).1⟩,
      fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, (h.2.2 0).2⟩⟩

end Diagrams

/-- Over the field with two elements the homology in one bidegree is that of the complexes of links.
-/
theorem IsHatHomology.nonempty_piece_equiv_bigradedHomology {G : Type*}
    (δ : Module.End (ZMod 2) (G →₀ ZMod 2)) (M A : G → ℤ) (m s : ℤ) :
    Nonempty (IsHatHomology.piece δ M A m s ≃ₗ[ZMod 2]
      bigradedHomology δ M (fun x (_ : Fin 1) => (A x : ℚ)) m fun _ => (s : ℚ)) := by
  have e : ∀ m, bigradedPiece M (fun x (_ : Fin 1) => (A x : ℚ)) m (fun _ => (s : ℚ)) =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = m ∧ A x = s} := fun m => by
    refine congrArg _ (Set.ext fun x => and_congr_right' ?_)
    exact ⟨fun h => Int.cast_injective (congrFun h 0), fun h => funext fun _ => congrArg _ h⟩
  obtain ⟨f⟩ := LinkComplexSanity.bigradedHomology_equiv_cyclesModBoundaries δ M
    (fun x (_ : Fin 1) => (A x : ℚ)) m fun _ => (s : ℚ)
  rw [e, e] at f
  exact ⟨f.symm⟩

/-! ### The Alexander polynomial -/

section Euler

open FloerAnalysis Set
open scoped ENNReal

variable {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The differential squares to zero** for a generic path, over every ring: the disks that leave
a generator and those that go on from there cancel in pairs, by their signs. -/
theorem IsHatHomology.holdsForGenericPath_comp_self (hD : D.IsAdmissible)
    (hK : IsHatHomology.IsDiagramOf D z K) (or : D.Orientations) (R : Type) [CommRing R] :
    D.HoldsForGenericPath fun J => ∀ M A, IsKnotFilteredComplex.IsRelativeGrading
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint z M A →
      diagramDifferential or J R D.basepoint z ∘ₗ diagramDifferential or J R D.basepoint z = 0 := by
  classical
  have hz := mem_offCurves_of_isKnotDiagram hK
  by_cases hd : 0 < D.genus + 1 - 1
  · have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have : Finite D.Generator := (hatDiagram D hd).finite_generator
    have := Fintype.ofFinite D.Generator
    refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_of_data D hd
      (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
        (SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp')))
      fun J ⟨hr, hJ⟩ M A hMA => ?_
    have hc : diagramDifferential or J R D.basepoint z = countMap R fun x y : D.Generator =>
        if A x = A y then hatCount hd or J x y else 0 :=
      congrArg (Finsupp.linearCombination R) (funext fun x => finsum_congr fun y =>
        congrArg (fun n : ℤ => Finsupp.single y (n : R)) (count_eq_hatCount hd hD hp hp' or hJ hr hz
          hMA x y))
    have hA : ∀ x y, hatCount hd or J x y ≠ 0 → A y ≤ A x := fun x y h =>
      (grading_of_hatCount_ne_zero hd or hJ hz hMA h).2
    rw [hc]
    refine LinearMap.ext (countMap_countMap (countMap_countMap_int fun x v => ?_))
    by_cases hxv : A x = A v
    · refine (Finset.sum_congr rfl fun y _ => ?_).trans
        (sum_hatCount_mul_hatCount hd hD hp hp' or hJ hr x v)
      by_cases hxy : A x = A y
      · rw [if_pos hxy, if_pos (hxy.symm.trans hxv)]
      · rw [if_neg hxy, zero_mul, eq_comm]
        by_contra h
        exact hxy (le_antisymm (hxv.trans_le (hA y v (right_ne_zero_of_mul h)))
          (hA x y (left_ne_zero_of_mul h)))
    · refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : A x = A y
      · rw [if_neg fun h => hxv (hxy.trans h), mul_zero]
      · rw [if_neg hxy, zero_mul]
  · refine ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ M A _ => ?_⟩
    have h0 : diagramDifferential or J.1 R D.basepoint z = 0 :=
      differential_eq_zero_of_index fun _ _ φ => not_hasClassMaslovIndex (by omega) φ
    exact (congrArg _ h0).trans (LinearMap.comp_zero _)

/-- **The Alexander polynomial.**  For a generic path the graded Euler characteristic of what is
read on a diagram of a knot is the symmetrised Alexander polynomial of the knot. -/
theorem IsHatHomology.holdsForGenericPath_gradedEulerChar (hD : D.IsAdmissible)
    (hK : IsHatHomology.IsDiagramOf D z K) (or : D.Orientations) (R : Type) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] :
    D.HoldsForGenericPath fun J => ∀ H, IsHatHomology.IsReadOn R K H D z or J →
      Alexander.IsNormalizedAlexanderPolynomial K.complement
        (Module.gradedEulerChar R fun m s : ℤ => H m s) := by
  refine AnalyticDiagram.holdsForGenericPath_mono
    (IsHatHomology.holdsForGenericPath_comp_self hD hK or R)
    fun J hJ H ⟨⟨M, A, δ, C, F, hC⟩, hH⟩ => ?_
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := finite_generators hC.diagram
  have e := Module.gradedEulerChar_congr (k := R) (fun m s : ℤ => H m s) _ fun m s =>
    (hH M A δ C F hC m s).elim LinearEquiv.finrank_eq
  refine e ▸ ?_
  have := gradedEulerChar_cyclesModBoundaries (hJ M A hC.relative) fun m s c hc =>
    IsHatHomology.differential_mem_supported or J R hC.diagram hC.relative hc
  exact this ▸ hC.euler

end Euler

/-! ### Every knot -/

section Knots

variable {R : Type} [CommRing R]
  {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {H H' : ℤ → ℤ → ModuleCat.{0} R}

/-- Two hat knot Floer homologies of a knot are read on a common path, for each diagram of the knot
and each coherent system of orientations. -/
theorem IsHatHomology.exists_isReadOn (h : IsHatHomology R K H) (h' : IsHatHomology R K H')
    {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
    (hD : IsHatHomology.IsDiagramOf D z K) (or : D.Orientations) :
    ∃ J, IsHatHomology.IsReadOn R K H D z or J ∧ IsHatHomology.IsReadOn R K H' D z or J :=
  FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (h.2 D z hD or) (h'.2 D z hD or))

/-- **Uniqueness.**  Two hat knot Floer homologies of a knot are isomorphic in every bidegree. -/
theorem IsHatHomology.unique (h : IsHatHomology R K H) (h' : IsHatHomology R K H') (m s : ℤ) :
    Nonempty (H m s ≃ₗ[R] H' m s) := by
  obtain ⟨D, z, hD⟩ := h.1
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, ⟨⟨M, A, δ, C, F, hC⟩, hH⟩, -, hH'⟩ := h.exists_isReadOn h' hD or
  exact (hH M A δ C F hC m s).elim fun e => (hH' M A δ C F hC m s).map fun e' => e.trans e'.symm

/-- **The Alexander polynomial** of a knot is the graded Euler characteristic of its hat knot Floer
homology. -/
theorem IsHatHomology.isNormalizedAlexanderPolynomial [IsDomain R] [IsNoetherianRing R]
    (h : IsHatHomology R K H) {D : AnalyticDiagram (Manifold.sphereOrientation 3)}
    (hD : D.IsAdmissible) {z : D.Surface} (hK : IsHatHomology.IsDiagramOf D z K) :
    Alexander.IsNormalizedAlexanderPolynomial K.complement
      (Module.gradedEulerChar R fun m s : ℤ => H m s) := by
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, hJ, hJ'⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (h.2 D z hK or)
      (IsHatHomology.holdsForGenericPath_gradedEulerChar hD hK or R))
  exact hJ' H hJ

/-- Property.  Modules isomorphic in every bidegree to the hat knot Floer homology of a knot are it
too. -/
theorem IsHatHomology.congr (h : IsHatHomology R K H) (e : ∀ m s, Nonempty (H m s ≃ₗ[R] H' m s)) :
    IsHatHomology R K H' := by
  refine ⟨h.1, fun D z hD or => ?_⟩
  obtain ⟨U, hU, hU0, G, hG, hGd, hP⟩ := h.2 D z hD or
  exact ⟨U, hU, hU0, G, hG, hGd, fun J hJ => ⟨(hP J hJ).1, fun M A δ C F hC m s =>
    (e m s).elim fun e => ((hP J hJ).2 M A δ C F hC m s).map e.symm.trans⟩⟩

/-- Every hat knot Floer homology is the homology of a complex with finitely many generators. -/
theorem IsHatHomology.exists_piece (h : IsHatHomology R K H) : ∃ (G : Type) (_ : Finite G)
    (δ : Module.End R (G →₀ R)) (M A : G → ℤ),
    ∀ m s, Nonempty (H m s ≃ₗ[R] IsHatHomology.piece δ M A m s) := by
  obtain ⟨D, z, hD⟩ := h.1
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, ⟨⟨M, A, δ, C, F, hC⟩, hH⟩, -⟩ := h.exists_isReadOn h hD or
  exact ⟨_, finite_generators (isDiagramOf_of_isKnotDiagram hD), _, M, A, hH M A δ C F hC⟩

/-- Property.  Over a Noetherian ring hat knot Floer homology is finitely generated in every
bidegree. -/
theorem IsHatHomology.finite [IsNoetherianRing R] (h : IsHatHomology R K H) (m s : ℤ) :
    Module.Finite R (H m s) := by
  obtain ⟨G, _, δ, M, A, hH⟩ := h.exists_piece
  obtain ⟨e⟩ := hH m s
  exact (Module.Finite.equiv_iff e).2 (inferInstanceAs (Module.Finite R
    (Grid.cyclesModBoundaries δ _ _)))

/-- Property.  Hat knot Floer homology is zero in all but finitely many bidegrees. -/
theorem IsHatHomology.finite_setOf_nontrivial (h : IsHatHomology R K H) :
    {p : ℤ × ℤ | Nontrivial (H p.1 p.2)}.Finite := by
  obtain ⟨G, _, δ, M, A, hH⟩ := h.exists_piece
  refine (Set.finite_range fun x : G => (M x, A x)).subset fun p hp => ?_
  by_contra hx
  obtain ⟨e⟩ := hH p.1 p.2
  refine not_subsingleton_iff_nontrivial.2 hp (e.toEquiv.subsingleton_congr.2 ?_)
  refine subsingleton_cyclesModBoundaries (d := δ) fun c hc _ => ⟨0, zero_mem _, ?_⟩
  rw [map_zero, eq_comm, ← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun x hx' => hx ⟨x, Prod.ext (hc hx').1 (hc hx').2⟩

/-- Non-example.  The module that is the ring in every bidegree belongs to no knot. -/
theorem not_isHatHomology_const [Nontrivial R] : ¬ IsHatHomology R K fun _ _ => ModuleCat.of R R :=
  fun h => Set.infinite_univ (h.finite_setOf_nontrivial.subset fun _ _ => ‹Nontrivial R›)

/-- Isotopic knots have the same diagrams: a diagram is carried along the isotopy. -/
theorem IsHatHomology.IsDiagramOf.exists_preserves (hK : K.IsotopicB K') :
    ∃ Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ,
        ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
          IsHatHomology.IsDiagramOf D z K →
            IsHatHomology.IsDiagramOf (FloerAnalysis.pushforwardDiagram D Φ hΦ) z K' := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  refine ⟨ψ 1, Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1,
    fun D z hD => ?_⟩
  have e : K.mapDiffeo (ψ 1) = K' := Knot.Link.ext fun i t => hψ1 i t
  exact e ▸ isKnotDiagram_image (ψ 1) hD

/-- Isotopic knots have the same knot-filtered complexes. -/
theorem isKnotFilteredComplex_of_isotopicB {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {M A : ↥(torus a ∩ torus b) → ℤ} {δ C F} (hK : K.IsotopicB K')
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) :
    IsKnotFilteredComplex a b w z J K' M A δ C F := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  exact { h with
    diagram := FurtherTheory.isDiagramOf_map_diffeomorph h.diagram (ψ 1)
      (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1) (hψ1 0)
    euler := ⟨(hK.isAlexanderPolynomial_complement_iff _).1 h.euler.1, h.euler.2⟩ }

/-- Property.  Isotopic knots have the same hat knot Floer homology. -/
theorem IsHatHomology.of_isotopicB (hK : K.IsotopicB K') (h : IsHatHomology R K H) :
    IsHatHomology R K' H := by
  obtain ⟨Φ, hΦ, hD⟩ := IsDiagramOf.exists_preserves hK
  obtain ⟨Ψ, hΨ, hD'⟩ := IsDiagramOf.exists_preserves hK.symm
  refine ⟨?_, fun D z hDz or => ?_⟩
  · obtain ⟨D, z, h⟩ := h.1
    exact ⟨FloerAnalysis.pushforwardDiagram D Φ hΦ, z, hD D z h⟩
  obtain ⟨U, hU, hU0, G, hG, hGd, hP⟩ :=
    h.2 (FloerAnalysis.pushforwardDiagram D Ψ hΨ) z (hD' D z hDz) or
  refine ⟨U, hU, hU0, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨⟨M, A, δ, C, F, h1⟩, h2⟩ := hP J hJ
  exact ⟨⟨M, A, δ, C, F, isKnotFilteredComplex_of_isotopicB hK h1⟩,
    fun M A δ C F h3 => h2 M A δ C F (isKnotFilteredComplex_of_isotopicB hK.symm h3)⟩

end Knots

/-- The free module with one generator in each of the bidegrees `D i`. -/
noncomputable abbrev freeOn (R : Type) [CommRing R] {n : ℕ} (D : Fin n → ℤ × ℤ) (m s : ℤ) :
    ModuleCat.{0} R :=
  ModuleCat.of R ({i // D i = (m, s)} →₀ R)

/-- When no disk is counted the homology is free on the generators. -/
theorem nonempty_piece_zero_equiv {R : Type} [CommRing R] {G : Type*} {n : ℕ} {g : Fin n → G}
    (hg : Function.Bijective g) (M A : G → ℤ) (m s : ℤ) :
    Nonempty (IsHatHomology.piece (0 : Module.End R (G →₀ R)) M A m s ≃ₗ[R]
      freeOn R (fun i => (M (g i), A (g i))) m s) :=
  (IsHatHomology.nonempty_piece_zero M A m s).map fun e => e.trans (Finsupp.domLCongr
    ((Equiv.ofBijective g hg).subtypeEquiv fun _ => Prod.ext_iff).symm)

/-! ### The unknot -/

section Unknot

variable {R : Type} [CommRing R] {H : ℤ → ℤ → ModuleCat.{0} R}

/-- On a diagram of the unknot without curves the homology is free with one generator, in bidegree
`(0, 0)`, for every path and every system of orientations. -/
theorem IsHatHomology.piece_of_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) {a b : Fin d → Set S} {w z : S}
    (hD : IsKnotFilteredComplex.IsDiagramOf a b w z Knot.unknot.toSphere)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    (∃ M A δ C F, IsKnotFilteredComplex a b w z J Knot.unknot.toSphere M A δ C F) ∧
      ∀ M A δ C F, IsKnotFilteredComplex a b w z J Knot.unknot.toSphere M A δ C F → ∀ m s,
        Nonempty (IsHatHomology.piece (diagramDifferential o J R w z) M A m s ≃ₗ[R]
          freeOn R ![(0, 0)] m s) := by
  subst hd
  refine ⟨⟨0, 0, 0, _, _, KnotFilteredSanity.isKnotFilteredComplex_zero_unknot_iff.2
    ⟨hD, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩, fun M A δ C F hC m s => ?_⟩
  obtain ⟨rfl, rfl, -⟩ := KnotFilteredSanity.eq_zero_of_isKnotFilteredComplex_zero hC
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  have h0 : diagramDifferential o J R w z = 0 :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => by
      by_contra h
      obtain ⟨φ, h1, -⟩ :=
        IsHatHomology.exists_class_of_differential_apply_ne_zero o J R hD h
      exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h1))
  have h2 : (fun _ : Fin 1 => ((0 : ℤ), (0 : ℤ))) = ![(0, 0)] := by
    funext i
    fin_cases i
    rfl
  rw [h0]
  exact h2 ▸ nonempty_piece_zero_equiv (R := R) (g := fun _ : Fin 1 => hU.default)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, (hU.uniq x).symm⟩⟩ 0 0 m s

/-- The Riemann sphere with the basepoints `0` and `∞` is a diagram of the unknot. -/
theorem isDiagramOf_sphere : IsHatHomology.IsDiagramOf SphereDiagram.analyticDiagram
    (OnePoint.infty : OnePoint ℂ) Knot.unknot.toSphere := by
  have e : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (fun _ : Fin 1 => p) = ![p] :=
    fun p => funext fun i => by rw [Subsingleton.elim i 0]; rfl
  unfold IsHatHomology.IsDiagramOf
  rw [e, e]
  exact SphereDiagram.isKnotDiagram _ _

/-- **The unknot on its diagrams of genus zero.**  Every path and every system of orientations have
the free module with one generator, in bidegree `(0, 0)`, and, up to isomorphism, no other. -/
theorem IsHatHomology.isReadOn_unknot_iff {D : AnalyticDiagram (Manifold.sphereOrientation 3)}
    (h0 : D.genus = 0) {z : D.Surface} (hD : IsHatHomology.IsDiagramOf D z Knot.unknot.toSphere)
    (or : D.Orientations) (J : D.StructurePath) :
    IsHatHomology.IsReadOn R Knot.unknot.toSphere H D z or J ↔
      ∀ m s, Nonempty (H m s ≃ₗ[R] freeOn R ![(0, 0)] m s) := by
  obtain ⟨⟨M, A, δ, C, F, hC⟩, hH⟩ := IsHatHomology.piece_of_eq_zero (R := R)
    (show D.genus + 1 - 1 = 0 by omega) (isDiagramOf_of_isKnotDiagram hD) or J
  exact ⟨fun h m s => (h.2 M A δ C F hC m s).elim fun e => (hH M A δ C F hC m s).map e.trans,
    fun h => ⟨⟨M, A, δ, C, F, hC⟩, fun M A δ C F hC m s => (h m s).elim fun e =>
      (hH M A δ C F hC m s).map fun e' => e.trans e'.symm⟩⟩

/-- **Value: the unknot** has free hat knot Floer homology with one generator, in Maslov and
Alexander grading zero. -/
theorem IsHatHomology.nonempty_equiv_of_unknot (h : IsHatHomology R Knot.unknot.toSphere H)
    (m s : ℤ) : Nonempty (H m s ≃ₗ[R] freeOn R ![(0, 0)] m s) := by
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations SphereDiagram.analyticDiagram
  obtain ⟨J, hJ, -⟩ := h.exists_isReadOn h isDiagramOf_sphere or
  exact (IsHatHomology.isReadOn_unknot_iff rfl isDiagramOf_sphere or J).1 hJ m s

end Unknot

/-! ### The trefoil -/

section Trefoil

open FurtherTheory.TrefoilDiagram Set

section Differential

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)))
  (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))
  (R : Type) [CommRing R]

/-- On the diagram of the right-handed trefoil every class of index one passes over a basepoint, so
the differential is zero. -/
theorem IsHatHomology.differential_trefoil : diagramDifferential o J R wPoint zPoint = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  by_contra h
  obtain ⟨φ, h1, h2, h3⟩ :=
    IsHatHomology.exists_class_of_differential_apply_ne_zero o J R isDiagramOf h
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  have e1 := (isMaslovIndex_iff φ 1).1 h1
  have e2 := (multiplicity_wPoint_iff φ 0).1 h2
  have e3 := (multiplicity_zPoint_iff φ 0).1 h3
  revert e1 e2 e3
  fin_cases i <;> fin_cases j <;> simp [height]

/-- So its homology is free on the three generators. -/
theorem IsHatHomology.nonempty_piece_trefoil (m s : ℤ) :
    Nonempty (IsHatHomology.piece (diagramDifferential o J R wPoint zPoint) maslovGrading
      alexanderGrading m s ≃ₗ[R] freeOn R ![(0, 1), (-1, 0), (-2, -1)] m s) := by
  have hgr : (fun i => (maslovGrading (gen i), alexanderGrading (gen i))) =
      ![(0, 1), (-1, 0), (-2, -1)] := by
    funext i
    fin_cases i <;> simp [maslovGrading, alexanderGrading]
  rw [IsHatHomology.differential_trefoil o J R, ← hgr]
  exact nonempty_piece_zero_equiv gen_bijective _ _ m s

end Differential

variable {R : Type} [CommRing R] {H : ℤ → ℤ → ModuleCat.{0} R}

/-- Two curves on the torus with three crossings are a diagram of the right-handed trefoil. -/
theorem isDiagramOf_trefoil :
    IsHatHomology.IsDiagramOf analyticDiagram zPoint Manifold3.TrefoilDiagram.knot := by
  have e : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (fun _ : Fin 1 => p) = ![p] :=
    fun p => funext fun i => by rw [Subsingleton.elim i 0]; rfl
  unfold IsHatHomology.IsDiagramOf
  rw [e, e]
  exact isKnotDiagram

/-- A regular path on this diagram has the free module with three generators and no other. -/
theorem IsHatHomology.isReadOn_trefoil_iff {J : analyticDiagram.StructurePath}
    (hJ : IsRegularPath J) (or : analyticDiagram.Orientations) :
    IsHatHomology.IsReadOn R Manifold3.TrefoilDiagram.knot H analyticDiagram zPoint or J ↔
      ∀ m s, Nonempty (H m s ≃ₗ[R] freeOn R ![(0, 1), (-1, 0), (-2, -1)] m s) := by
  have hpiece := IsHatHomology.nonempty_piece_trefoil or J R
  have hC := (isKnotFilteredComplex_iff hJ).2 ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun h m s => ?_, fun h => ⟨⟨_, _, _, _, _, hC⟩, fun M A δ C F hC' m s => ?_⟩⟩
  · exact (h.2 _ _ _ _ _ hC m s).elim fun e => (hpiece m s).map e.trans
  · obtain ⟨rfl, rfl, -⟩ := (isKnotFilteredComplex_iff hJ).1 hC'
    exact (h m s).elim fun e => (hpiece m s).map fun e' => e.trans e'.symm

/-- **The right-handed trefoil on its diagram of genus one.**  For every system of orientations a
generic path has the free module with generators in the Maslov gradings `0, -1, -2` and the
Alexander gradings `1, 0, -1` and, up to isomorphism, no other. -/
theorem IsHatHomology.holdsForGenericPath_trefoil_iff (or : analyticDiagram.Orientations) :
    analyticDiagram.HoldsForGenericPath
        (IsHatHomology.IsReadOn R Manifold3.TrefoilDiagram.knot H analyticDiagram zPoint or) ↔
      ∀ m s, Nonempty (H m s ≃ₗ[R] freeOn R ![(0, 1), (-1, 0), (-2, -1)] m s) := by
  have hreg := FurtherTheory.TrefoilDiagram.holdsForGenericPath_isRegularPath
  constructor
  · intro h
    obtain ⟨J, hJ, hJ'⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and h hreg)
    exact (IsHatHomology.isReadOn_trefoil_iff hJ' or).1 hJ
  · obtain ⟨U, hU, hU0, G, hG, hGd, hP⟩ := hreg
    exact fun h => ⟨U, hU, hU0, G, hG, hGd, fun J hJ =>
      (IsHatHomology.isReadOn_trefoil_iff (hP J hJ) or).2 h⟩

/-- **Value: the right-handed trefoil** has free hat knot Floer homology with three generators, in
the Maslov gradings `0, -1, -2` and the Alexander gradings `1, 0, -1`. -/
theorem IsHatHomology.nonempty_equiv_of_rightTrefoil
    (h : IsHatHomology R (Knot.torusKnot 3 2 (by decide)) H) (m s : ℤ) :
    Nonempty (H m s ≃ₗ[R] freeOn R ![(0, 1), (-1, 0), (-2, -1)] m s) := by
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations analyticDiagram
  exact (IsHatHomology.holdsForGenericPath_trefoil_iff or).1
    ((h.of_isotopicB Manifold3.TrefoilDiagram.isotopic_torusKnot_knot).2 _ _ isDiagramOf_trefoil or)
    m s

/-- **Non-examples.**  The modules of the unknot and of the left-handed trefoil are not the hat knot
Floer homology of the right-handed trefoil. -/
theorem not_isHatHomology_rightTrefoil [Nontrivial R] :
    ¬ IsHatHomology R (Knot.torusKnot 3 2 (by decide)) (freeOn R ![(0, 0)]) ∧
      ¬ IsHatHomology R (Knot.torusKnot 3 2 (by decide))
        (freeOn R ![(2, 1), (1, 0), (0, -1)]) := by
  have key : ∀ {n : ℕ} {D : Fin n → ℤ × ℤ}, (∀ i, D i ≠ (0, 1)) →
      ¬ IsHatHomology R (Knot.torusKnot 3 2 (by decide)) (freeOn R D) := fun hD h => by
    obtain ⟨e⟩ := h.nonempty_equiv_of_rightTrefoil 0 1
    have : IsEmpty {i // _ = ((0 : ℤ), (1 : ℤ))} := ⟨fun i => hD i.1 i.2⟩
    have := e.symm.toEquiv.subsingleton
    exact one_ne_zero (Finsupp.single_eq_zero.1 (Subsingleton.elim
      (Finsupp.single (⟨0, rfl⟩ : {i // ![((0 : ℤ), (1 : ℤ)), (-1, 0), (-2, -1)] i = (0, 1)})
        (1 : R)) 0))
  exact ⟨key (by decide), key (by decide)⟩

end Trefoil

end FurtherNotions.KnotFloer
