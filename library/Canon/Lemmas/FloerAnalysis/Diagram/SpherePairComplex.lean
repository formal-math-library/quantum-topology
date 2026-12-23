/-
Gradings, multiplicities and disc counts of the sphere diagram with two basepoints.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairClasses

/-!
# The chain complex of the sphere diagram

On `SpherePair.diagram` a class of discs from `x` to `y` has index minus twice its multiplicities
at the basepoints equal to the difference of the grading `0`, `-1` of the two generators, and
every pair of generators has such a class.  A point in each free bigon has the same difference
when the multiplicity at the basepoints is taken off.  For the complex structure the differential
without the basepoints is zero.

## Main results

* `FloerAnalysis.SpherePair.maslovDifference_eq`, `FloerAnalysis.SpherePair.exists_class`: the
  relative degree.
* `FloerAnalysis.SpherePair.multiplicity_sub_eq`: the multiplicities in the free bigons.
* `FloerAnalysis.SpherePair.exists_class_through_basepoints`: a class with multiplicity one at
  both basepoints.
* `FloerAnalysis.SpherePair.hatFloerDifferential_eq_zero`: the differential.
* `FloerAnalysis.SpherePair.pairComplex`, `FloerAnalysis.SpherePair.arrowComplex`: two small
  filtered complexes on two generators.
-/

open Set Topology OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.SpherePair

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- The Maslov grading `0`, `-1`. -/
def grade (x : diagram.Generator) : ℤ :=
  open Classical in if x = plus then 0 else -1

/-- The grading at `1`. -/
theorem grade_plus : grade plus = 0 := if_pos rfl

/-- The grading at `-1`. -/
theorem grade_minus : grade minus = -1 := if_neg plus_ne_minus.symm

/-- The turns of a class between two of the generators. -/
theorem exists_turns (x y : diagram.Generator)
    (φ : WhitneyClass (torus (Set.range ∘ diagram.lower))
      (torus (Set.range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y) :
    ∃ n : Fin 4 → ℤ, grade x - grade y = n 1 + n 2 - n 0 - n 3 ∧
      (∀ μ, IsMaslovIndex (Set.range ∘ diagram.lower)
        (Set.range ∘ diagram.upper) φ μ ↔ μ = ∑ i, n i) ∧
      ∀ j m, IsClassMultiplicity (Set.range ∘ diagram.lower)
        (Set.range ∘ diagram.upper) (regionMark j) φ m → m = n j := by
  have key : ∀ (a b : ℝ) (n : Fin 4 → ℤ) (g h : ℤ), (a : ℝ) = 2 * g + 1 → (b : ℝ) = 2 * h + 1 →
      b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) → g - h = n 1 + n 2 - n 0 - n 3 := by
    intro a b n g h hg hh heq
    have h1 : ((g - h : ℤ) : ℝ) = ((n 1 + n 2 - n 0 - n 3 : ℤ) : ℝ) := by
      push_cast at heq ⊢
      linarith
    exact Int.cast_inj.1 h1
  rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inl rfl) (Or.inl rfl) (p := pt 1) (q := pt 1) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_plus]) (by simp [grade_plus]) h, hr⟩
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inl rfl) (Or.inr rfl) (p := pt 1) (q := pt (-1)) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_plus]) (by simp [grade_minus]; norm_num) h, hr⟩
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inr rfl) (Or.inl rfl) (p := pt (-1)) (q := pt 1) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_minus]; norm_num) (by simp [grade_plus]) h, hr⟩
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inr rfl) (Or.inr rfl) (p := pt (-1)) (q := pt (-1)) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_minus]; norm_num)
      (by simp [grade_minus]; norm_num) h, hr⟩

/-- The hat complex of the sphere pair as a filtered complex: bidegrees `(0, 0)` and `(-1, -1)`
and no differential. -/
@[reducible] def pairComplex : GridConcordance.FilteredComplex where
  Generator := Fin 2
  finite_generator := inferInstance
  maslov i := -(i : ℤ)
  level i := -(i : ℤ)
  d := 0
  d_comp_d := by simp
  maslov_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy

/-- The two generators as `0`, `1`. -/
def pairEquiv : Fin 2 ≃ diagram.Generator :=
  Equiv.ofBijective ![plus, minus] ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h plus_ne_minus |
      exact absurd h.symm plus_ne_minus, fun x => by
    rcases generator_cases x with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

/-- Two generators in degrees `0` and `-1`, at one level, the first with the second as its
differential. -/
@[reducible] def arrowComplex : GridConcordance.FilteredComplex where
  Generator := Fin 2
  finite_generator := inferInstance
  maslov i := -(i : ℤ)
  level _ := 0
  d := Finsupp.linearCombination (ZMod 2) ![Finsupp.single (1 : Fin 2) 1, 0]
  d_comp_d := Finsupp.lhom_ext' fun i => LinearMap.ext_ring <| by fin_cases i <;> simp
  maslov_of_mem_support x y hy := by fin_cases x <;> fin_cases y <;> simp at hy ⊢
  level_le_of_mem_support _ _ _ := le_rfl

/-- The index less twice the multiplicities at the basepoints is the difference of the
gradings. -/
theorem maslovDifference_eq {x y : diagram.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ diagram.lower)) (torus (Set.range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y} {μ : ℤ} {nw : Fin diagram.k → ℤ}
    (hμ : IsMaslovIndex (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper) φ μ)
    (hw : ∀ i, IsClassMultiplicity (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
      (diagram.w i) φ (nw i)) :
    maslovDifference μ nw = grade x - grade y := by
  obtain ⟨n, hd, hi, hm⟩ := exists_turns x y φ
  have h0 : nw (0 : Fin 2) = n 0 := hm 0 _ (hw (0 : Fin 2))
  have h3 : nw (1 : Fin 2) = n 3 := hm 3 _ (hw (1 : Fin 2))
  have hs : ∑ i, nw i = n 0 + n 3 :=
    (Fin.sum_univ_two (f := fun i : Fin 2 => nw i)).trans (by rw [← h0, ← h3])
  rw [(hi μ).1 hμ, hd, maslovDifference, hs, Fin.sum_univ_four]
  ring

/-- With one multiplicity at both basepoints, the two free bigons exceed it in all by the
difference of the gradings. -/
theorem multiplicity_sub_eq {x y : diagram.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ diagram.lower)) (torus (Set.range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y} {c : ℤ}
    {n : diagram.Surface → ℤ}
    (hw : ∀ i, IsClassMultiplicity (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
      (diagram.w i) φ c)
    (hn : ∀ p ∈ bigonPoints, IsClassMultiplicity (Set.range ∘ diagram.lower)
      (Set.range ∘ diagram.upper) p φ (n p)) :
    ∑ p ∈ bigonPoints, (n p - c) = grade x - grade y := by
  classical
  obtain ⟨t, hd, -, hm⟩ := exists_turns x y φ
  have h0 : c = t 0 := hm 0 _ (hw (0 : Fin 2))
  have h3 : c = t 3 := hm 3 _ (hw (1 : Fin 2))
  have hmem : ∀ p : OnePoint ℂ, p = regionMark 1 ∨ p = regionMark 2 → p ∈ bigonPoints :=
    fun p hp => show p ∈ ({regionMark 1, regionMark 2} : Finset (OnePoint ℂ)) by simpa using hp
  have h1 : n (regionMark 1) = t 1 := hm 1 _ (hn _ (hmem _ (Or.inl rfl)))
  have h2 : n (regionMark 2) = t 2 := hm 2 _ (hn _ (hmem _ (Or.inr rfl)))
  refine (Finset.sum_pair (f := fun p => n p - c) regionMark_one_ne_two).trans ?_
  change n (regionMark 1) - c + (n (regionMark 2) - c) = _
  omega

/-- Every two generators are joined by a class with index and multiplicities at the basepoints. -/
theorem exists_class (x y : diagram.Generator) :
    ∃ (φ : WhitneyClass (torus (Set.range ∘ diagram.lower)) (torus (Set.range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y) (μ : ℤ) (nw : Fin diagram.k → ℤ),
      IsMaslovIndex (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper) φ μ ∧
        ∀ i, IsClassMultiplicity (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
          (diagram.w i) φ (nw i) := by
  have hself : ∀ (p : Fin 1 → OnePoint ℂ) (hp : SymmetricProductSpace.mk p ∈
      torus (Set.range ∘ diagram.lower) ∩ torus (Set.range ∘ diagram.upper))
      (z : diagram.Generator), z = ⟨SymmetricProductSpace.mk p, hp⟩ →
      ∃ (φ : WhitneyClass (torus (Set.range ∘ diagram.lower)) (torus (Set.range ∘ diagram.upper))
        (z : SymmetricProductSpace diagram.Surface diagram.d) z) (μ : ℤ) (nw : Fin diagram.k → ℤ),
        IsMaslovIndex (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper) φ μ ∧
          ∀ i, IsClassMultiplicity (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
            (diagram.w i) φ (nw i) := by
    rintro p hp z rfl
    obtain ⟨φ, hφ⟩ := exists_constant_class curves_eq.1 curves_eq.2 hp
    obtain ⟨n, -, hi, -⟩ := exists_turns ⟨_, hp⟩ ⟨_, hp⟩ φ
    exact ⟨φ, _, fun _ => 0, (hi _).2 rfl, fun i => hφ (![0, 3] i)⟩
  rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl
  · exact hself (pt 1) plus.2 _ rfl
  · obtain ⟨φ, hμ, hn⟩ := exists_bigon_class curves_eq.1 curves_eq.2 1
      (p := pt 1) (q := pt (-1)) (by simp [corner]) (by simp [corner])
    exact ⟨φ, 1, fun i => if (![0, 3] i : Fin 4) = 1 then 1 else 0, hμ, fun i => hn (![0, 3] i)⟩
  · obtain ⟨φ, hμ, hn⟩ := exists_bigon_class curves_eq.1 curves_eq.2 0
      (p := pt (-1)) (q := pt 1) (by simp [corner]) (by simp [corner])
    exact ⟨φ, 1, fun i => if (![0, 3] i : Fin 4) = 0 then 1 else 0, hμ, fun i => hn (![0, 3] i)⟩
  · exact hself (pt (-1)) minus.2 _ rfl

/-- Three bigons in a row give a class from `-1` to `1` with multiplicity one at both basepoints
and at the first filtering point, and zero at the second. -/
theorem exists_class_through_basepoints :
    ∃ φ : WhitneyClass (torus (Set.range ∘ diagram.lower)) (torus (Set.range ∘ diagram.upper))
      (minus : SymmetricProductSpace diagram.Surface diagram.d) plus,
      ∀ j, IsClassMultiplicity (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
        (regionMark j) φ (![1, 1, 0, 1] j) := by
  have key : ∀ {A B : Fin 1 → Set (OnePoint ℂ)}, A = realCircle → B = unitCircle →
      ∃ φ : WhitneyClass (torus A) (torus B) minusPoint plusPoint,
        ∀ j, IsClassMultiplicity A B (regionMark j) φ
          ((if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) + (if j = 3 then 1 else 0)) := by
    intro A B hA hB
    have hp : plusPoint ∈ torus A ∩ torus B ∧ minusPoint ∈ torus A ∩ torus B := by
      rw [hA, hB]
      exact ⟨(congrArg₂ (fun a b => plusPoint ∈ torus a ∩ torus b) curves_eq.1
          curves_eq.2).mp plus.2,
        (congrArg₂ (fun a b => minusPoint ∈ torus a ∩ torus b) curves_eq.1
          curves_eq.2).mp minus.2⟩
    have hoff : ∀ j, regionMark j ∈ offCurves A B := fun j => by
      subst hA hB
      simp [offCurves, curveUnion, regionMark, coe_mem_realCircle, coe_mem_unitCircle,
        im_regionPoint_ne_zero, norm_regionPoint_ne_one]
    obtain ⟨φ₀, -, h₀⟩ := exists_bigon_class hA hB 0
      (p := pt (-1)) (q := pt 1) (by simp [corner]) (by simp [corner])
    obtain ⟨φ₁, -, h₁⟩ := exists_bigon_class hA hB 1
      (p := pt 1) (q := pt (-1)) (by simp [corner]) (by simp [corner])
    obtain ⟨φ₃, -, h₃⟩ := exists_bigon_class hA hB 3
      (p := pt (-1)) (q := pt 1) (by simp [corner]) (by simp [corner])
    exact ⟨juxtapose (juxtapose φ₀ φ₁) φ₃, fun j => isClassMultiplicity_juxtapose (hoff j)
      hp.2 hp.2 hp.1 (isClassMultiplicity_juxtapose (hoff j) hp.2 hp.1 hp.2 (h₀ j) (h₁ j)) (h₃ j)⟩
  obtain ⟨φ, h⟩ := key curves_eq.1 curves_eq.2
  refine ⟨φ, fun j => ?_⟩
  have e : ∀ j : Fin 4, (if j = 0 then (1 : ℤ) else 0) + (if j = 1 then 1 else 0) +
      (if j = 3 then 1 else 0) = ![1, 1, 0, 1] j := by
    intro j; fin_cases j <;> rfl
  exact e j ▸ h j

/-- A class with multiplicities at the reference points has multiplicities at the two filtering
points. -/
theorem exists_multiplicities {x y : diagram.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ diagram.lower)) (torus (Set.range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y} {m : Fin 4 → ℤ}
    (hm : ∀ j, IsClassMultiplicity (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
      (regionMark j) φ (m j)) :
    ∃ n : diagram.Surface → ℤ, (∀ p ∈ bigonPoints, IsClassMultiplicity (Set.range ∘ diagram.lower)
      (Set.range ∘ diagram.upper) p φ (n p)) ∧ ∑ p ∈ bigonPoints, n p = m 1 + m 2 := by
  classical
  let n : OnePoint ℂ → ℤ := fun p => if p = regionMark 1 then m 1 else m 2
  have e1 : n (regionMark 1) = m 1 := if_pos rfl
  have e2 : n (regionMark 2) = m 2 := if_neg regionMark_one_ne_two.symm
  refine ⟨n, fun p hp => ?_, (Finset.sum_pair (f := n) regionMark_one_ne_two).trans
    (by rw [e1, e2])⟩
  obtain rfl | rfl : p = regionMark 1 ∨ p = regionMark 2 :=
    (Finset.mem_insert.1 (show (p : OnePoint ℂ) ∈ ({regionMark 1, regionMark 2} :
      Finset (OnePoint ℂ)) from hp)).imp_right Finset.mem_singleton.1
  · exact e1.symm ▸ hm 1
  · exact e2.symm ▸ hm 2

/-- For the complex structure no disc is counted. -/
theorem hatFloerDifferential_eq_zero :
    hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ diagram.lower)
      (Set.range ∘ diagram.upper) diagram.w diagram.w
      (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d)) = 0 := by
  have key : ∀ x y : ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ diagram.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ diagram.upper)),
      diskCount SymmetricProductSpace.mk (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
        (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d))
        (x : SymmetricProductSpace diagram.Surface diagram.d)
        (y : SymmetricProductSpace diagram.Surface diagram.d) (fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ diagram.lower)
            (Set.range ∘ diagram.upper) φ μ → μ = 1) ∧ ∀ i,
          (∀ n, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ diagram.lower)
            (Set.range ∘ diagram.upper) (diagram.w i) φ n ↔ n = 0) ∧
          ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ diagram.lower)
            (Set.range ∘ diagram.upper) (diagram.w i) φ n ↔ n = 0) = 0 :=
    fun x y => diskCount_sym_eq_zero curves_eq.1 curves_eq.2 x.2 y.2
  unfold hatFloerDifferential
  refine Finsupp.lhom_ext fun x c => ?_
  rw [Finsupp.linearCombination_single]
  simp only [key, Finsupp.single_zero, finsum_zero, smul_zero, LinearMap.zero_apply]

end FloerAnalysis.SpherePair
