/-
Tests for the Batson–Seed deformation of the Khovanov complex.
-/
import Canon.Homology.SpectralSequence
import Canon.Khovanov.BatsonSeed
import Canon.Khovanov.Basic.Sanity
import Canon.Khovanov.QuantumGrading.Sanity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Khovanov.BatsonSeedComplex
import Canon.Lemmas.Khovanov.BatsonSeedDeformed
import Canon.Lemmas.Khovanov.DeformedCrossingChange
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Canon.Lemmas.Khovanov.Incidence
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Tests for the Batson–Seed deformation

The reverse edge maps are the transposes of the edge maps for the self-duality `1 ↔ x` of
Khovanov's algebra, with values computed on the two kinks.  The perturbation sees only differences
of weights at crossings between different components, lowers the height by one and the degree by
two on the Hopf link, squares together with Khovanov's differential to zero for a sign assignment
and not otherwise, and raises the filtration by one step.  The normalised grading is an
integer.  The first page is Khovanov homology, with the ranks `k.choose j` on the unlink with `k`
components.  A change of a crossing whose weight is a unit keeps the deformed complex up to
isomorphism.
-/

namespace KhovanovB

namespace BatsonSeedSanity

open Diagram Diagram.Example BasicSanity
open scoped DirectSum

/-! ### Reverse edge maps -/

/-- The enhanced state with every label changed. -/
def dual {D : PD} (x : EnhancedState D) : EnhancedState D := ⟨x.state, fun C => !x.label C⟩

/-- Exchanging the labels `1` and `x` carries `Δ` read backwards to `m`. -/
theorem comulCoeff_dual : ∀ a b e : Bool, comulCoeff e a b = mulCoeff (!a) (!b) (!e) := by decide

/-- Exchanging the labels `1` and `x` carries `m` read backwards to `Δ`. -/
theorem mulCoeff_dual : ∀ a b e : Bool, mulCoeff b e a = comulCoeff (!a) (!b) (!e) := by decide

/-- The coefficient of `x` in the reverse edge map of the generator of `y` is the coefficient of
the dual of `y` in the edge map of the dual of `x`, with the sign of the edge. -/
theorem reverseEdgeMap_single (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x y : EnhancedState D) :
    reverseEdgeMap R D c (Pi.single y 1) x =
      ((edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c (dual x) (dual y) : ℤ) : R) := by
  rw [reverseEdgeMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  simp only [Matrix.row, Matrix.of_apply, edgeIncidence, dual, Bool.not_inj_iff, ← comulCoeff_dual,
    ← mulCoeff_dual]

/-- Two enhanced states with nothing in common give a zero coefficient: the reverse edge map at
`c` leads from the 1-smoothing at `c` to the 0-smoothing and changes nothing else of the state. -/
theorem reverseEdgeMap_single_eq_zero (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x y : EnhancedState D) (h : ¬ (x.state c = false ∧ y.state = Function.update x.state c true)) :
    reverseEdgeMap R D c (Pi.single y 1) x = 0 := by
  rw [reverseEdgeMap_single, edgeIncidence, if_neg, mul_zero, Int.cast_zero]
  exact fun h' => h ⟨h'.1, h'.2.1⟩

/-- On the kink, whose edge merges two circles, the reverse edge map is `Δ`:
`1 ↦ 1 ⊗ x + x ⊗ 1` and `x ↦ x ⊗ x`. -/
theorem reverseEdgeMap_kink :
    reverseEdgeMap ℤ kink (kd 0).1 (Pi.single (mk kink (kst true) [] []) 1) =
        Pi.single (mk kink (kst false) [kd 0] []) 1 + Pi.single (mk kink (kst false) [kd 2] []) 1 ∧
      reverseEdgeMap ℤ kink (kd 0).1 (Pi.single (mk kink (kst true) [kd 0] []) 1) =
        Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1 := by
  constructor <;> funext x <;>
    simp only [reverseEdgeMap_single, Pi.single_apply, Pi.add_apply, Int.cast_id] <;>
    revert x <;> decide +kernel

/-- On the negative kink, whose edge splits a circle, the reverse edge map is `m`: `1 ⊗ 1 ↦ 1`,
`x ⊗ 1 ↦ x` and `x ⊗ x ↦ 0`. -/
theorem reverseEdgeMap_kinkNeg :
    reverseEdgeMap ℤ kinkNeg (nd 0).1 (Pi.single (mk kinkNeg (nst true) [] []) 1) =
        Pi.single (mk kinkNeg (nst false) [] []) 1 ∧
      reverseEdgeMap ℤ kinkNeg (nd 0).1 (Pi.single (mk kinkNeg (nst true) [nd 0] []) 1) =
        Pi.single (mk kinkNeg (nst false) [nd 0] []) 1 ∧
      reverseEdgeMap ℤ kinkNeg (nd 0).1 (Pi.single (mk kinkNeg (nst true) [nd 0, nd 2] []) 1) =
        0 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext x <;>
    simp only [reverseEdgeMap_single, Pi.single_apply, Pi.zero_apply, Int.cast_id] <;>
    revert x <;> decide +kernel

/-- The sign of the edge: above a first crossing with the 1-smoothing the reverse edge map at the
second crossing of the Hopf link is minus `m`: `1 ⊗ 1 ↦ -1`. -/
theorem reverseEdgeMap_hopf_sign :
    reverseEdgeMap ℤ hopf (hd 1 0).1 (Pi.single (mk hopf (hst true true) [] []) 1) =
      -Pi.single (mk hopf (hst true false) [] []) 1 := by
  funext x
  simp only [reverseEdgeMap_single, Pi.neg_apply, Pi.single_apply, Int.cast_id]
  revert x
  decide +kernel

/-! ### The perturbation -/

/-- The perturbation at a generator is the weighted sum of the reverse edge maps. -/
theorem batsonSeedPerturbation_single (R : Type) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (w : D.Component → R) (x y : EnhancedState D) :
    batsonSeedPerturbation R D s w (Pi.single y 1) x =
      ∑ c, batsonSeedWeight s w c * reverseEdgeMap R D c (Pi.single y 1) x := by
  simp [batsonSeedPerturbation, LinearMap.sum_apply, Finset.sum_apply]

/-- Equal weights give no perturbation. -/
theorem batsonSeedPerturbation_const (R : Type) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (a : R) : batsonSeedPerturbation R D s (fun _ => a) = 0 := by
  simp [batsonSeedPerturbation, batsonSeedWeight]

/-- Adding one element to all weights changes nothing. -/
theorem batsonSeedPerturbation_add_const (R : Type) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (w : D.Component → R) (a : R) :
    batsonSeedPerturbation R D s (fun e => w e + a) = batsonSeedPerturbation R D s w := by
  simp [batsonSeedPerturbation, batsonSeedWeight]

/-- A diagram whose crossings are all crossings of a component with itself has no perturbation. -/
theorem batsonSeedPerturbation_eq_zero (R : Type) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (w : D.Component → R) (h : ∀ c, D.overComponent c = D.underComponent c) :
    batsonSeedPerturbation R D s w = 0 := by
  simp [batsonSeedPerturbation, batsonSeedWeight, h]

/-- A knot diagram has no perturbation: the deformed differential is Khovanov's. -/
theorem batsonSeedDifferential_trefoil (R : Type) [CommRing R] (s : trefoilLeft.Crossing → ℤˣ)
    (w : trefoilLeft.Component → R) :
    batsonSeedDifferential R trefoilLeft s w = differential R trefoilLeft := by
  have h : ∀ c, trefoilLeft.overComponent c = trefoilLeft.underComponent c := by decide
  rw [batsonSeedDifferential, batsonSeedPerturbation_eq_zero R trefoilLeft s w h, add_zero]

/-- For a sign assignment the deformed differential of every diagram squares to zero, over every
ring and for all weights. -/
theorem batsonSeedDifferential_sq (R : Type) [CommRing R] (D : PD) (s : D.Crossing → ℤˣ)
    (hs : D.IsSignAssignment s) (w : D.Component → R) :
    batsonSeedDifferential R D s w ∘ₗ batsonSeedDifferential R D s w = 0 :=
  batsonSeedDifferential_comp_self s w D.isPlanar hs

/-- The deformed differential respects the steps of every diagram, and the perturbation carries
each step into the one below. -/
theorem batsonSeedFiltration_le_comap (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (s : D.Crossing → ℤˣ) (w : D.Component → R) (p : ℤ) :
    ∀ f ∈ batsonSeedFiltration R D o p,
      batsonSeedDifferential R D s w f ∈ batsonSeedFiltration R D o p ∧
        batsonSeedPerturbation R D s w f ∈ batsonSeedFiltration R D o (p - 1) := fun f hf => by
  rw [← neg_neg p] at hf
  have h₁ := batsonSeedDifferential_mem_batsonSeedFiltration o s w D.isPlanar (-p) hf
  have h₂ := batsonSeedPerturbation_mem_batsonSeedFiltration o s w D.isPlanar (-p) hf
  rw [Submodule.mem_comap] at h₁ h₂
  rw [neg_neg] at h₁
  rw [neg_add, neg_neg, ← sub_eq_add_neg] at h₂
  exact ⟨h₁, h₂⟩

/-- Source property: on every diagram the perturbation lowers the homological grading by one and
the quantum grading by two. -/
theorem batsonSeedPerturbation_bidegree (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (s : D.Crossing → ℤˣ) (w : D.Component → R) (i j : ℤ) :
    bigradedCochains R D o i j ≤
      (bigradedCochains R D o (i - 1) (j - 2)).comap (batsonSeedPerturbation R D s w) :=
  batsonSeedPerturbation_mem_bigradedCochains o s w D.isPlanar i j

/-- Over `𝔽₂`, with weights `1` and `0` for the two components, the perturbation is the sum of
the reverse edge maps at the mixed crossings. -/
theorem batsonSeedPerturbation_two (D : PD) (s : D.Crossing → ℤˣ) (a : D.Component)
    (h : ∀ b b' : D.Component, b ≠ a → b' ≠ a → b = b') :
    batsonSeedPerturbation (ZMod 2) D s (fun b => if b = a then 1 else 0) =
      ∑ c ∈ Finset.univ.filter fun c => D.overComponent c ≠ D.underComponent c,
        reverseEdgeMap (ZMod 2) D c := by
  rw [batsonSeedPerturbation_eq_sum_mixed]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hne := (Finset.mem_filter.1 hc).2
  have h1 : batsonSeedWeight s (fun b => if b = a then (1 : ZMod 2) else 0) c = 1 := by
    unfold batsonSeedWeight
    dsimp only
    by_cases ho : D.overComponent c = a
    · rw [if_pos ho, if_neg (fun hu => hne (ho.trans hu.symm))]
      rcases Int.units_eq_one_or (s c) with hs | hs <;> simp [hs]
    · by_cases hu : D.underComponent c = a
      · rw [if_neg ho, if_pos hu]
        rcases Int.units_eq_one_or (s c) with hs | hs <;> simp [hs]
      · exact absurd (h _ _ ho hu) hne
  rw [h1, one_smul]

/-- The weights `1` and `0` of the two components of the Hopf link: `1` on the component through
the dart `1` of the first crossing. -/
def hopfWeights (e : hopf.Component) : ℤ := if e = hopf.componentOf (hd 0 1) then 1 else 0

/-- The entries of the matrix of the deformed differential of the Hopf link. -/
def hopfEntry (s : hopf.Crossing → ℤˣ) (x y : EnhancedState hopf) : ℤ :=
  (∑ c : hopf.Crossing, edgeSign x.state c * edgeIncidence mulCoeff comulCoeff hopf c x y) +
    ∑ c : hopf.Crossing, batsonSeedWeight s hopfWeights c *
      (edgeSign y.state c * edgeIncidence mulCoeff comulCoeff hopf c (dual y) (dual x))

/-- The deformed differential of the Hopf link has these entries. -/
theorem batsonSeedDifferential_hopf_single (s : hopf.Crossing → ℤˣ) (x y : EnhancedState hopf) :
    batsonSeedDifferential ℤ hopf s hopfWeights (Pi.single x 1) y = hopfEntry s x y := by
  rw [batsonSeedDifferential, LinearMap.add_apply, Pi.add_apply, batsonSeedPerturbation_single]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun c _ => ?_)
  · rw [differential, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    simp [Matrix.row]
  · rw [reverseEdgeMap_single]
    simp

/-- The perturbation really occurs on the Hopf link: for equal signs its coefficient is `1` at the
crossing where the weighted component passes over and `-1` at the other. -/
theorem batsonSeedWeight_hopf :
    batsonSeedWeight (fun _ => 1) hopfWeights (hd 0 0).1 = 1 ∧
      batsonSeedWeight (fun _ => 1) hopfWeights (hd 1 0).1 = -1 := by
  constructor <;> decide

/-- On the Hopf link the deformed differential is not Khovanov's. -/
theorem batsonSeedDifferential_ne_differential_hopf :
    batsonSeedDifferential ℤ hopf (fun _ => 1) hopfWeights ≠ differential ℤ hopf := by
  intro h
  have key : ∀ x y : EnhancedState hopf, (∑ c : hopf.Crossing,
      batsonSeedWeight (fun _ => 1) hopfWeights c *
        (edgeSign y.state c * edgeIncidence mulCoeff comulCoeff hopf c (dual y) (dual x))) = 0 := by
    intro x y
    have h1 := congrFun (congrArg (fun f : (EnhancedState hopf → ℤ) →ₗ[ℤ]
      (EnhancedState hopf → ℤ) => f (Pi.single x 1)) h) y
    rw [batsonSeedDifferential_hopf_single, hopfEntry, differential, Matrix.vecMulLinear_apply,
      Matrix.single_one_vecMul] at h1
    simpa [Matrix.row] using h1
  revert key
  decide +kernel

/-- For a sign assignment the deformed differential of the Hopf link squares to zero: the squares
of its matrix vanish. -/
theorem batsonSeedDifferential_sq_hopf :
    ∀ x y : EnhancedState hopf, ∑ z, hopfEntry (fun _ => 1) x z * hopfEntry (fun _ => 1) z y = 0 := by
  decide +kernel

/-- Opposite signs at the two crossings of the Hopf link, which are not a sign assignment. -/
def oppositeSigns : hopf.Crossing → ℤˣ := fun c => if c = (hd 0 0).1 then 1 else -1

/-- For signs that are not an assignment the square of the deformed differential of the Hopf link
is not zero. -/
theorem not_batsonSeedDifferential_sq_hopf :
    ∃ x y : EnhancedState hopf, ∑ z, hopfEntry oppositeSigns x z * hopfEntry oppositeSigns z y ≠ 0 := by
  decide +kernel

/-- Source property: the signs matter.  For opposite signs at the crossings of the Hopf link the
deformed differential does not square to zero, though its weights are those that square to zero
for equal signs. -/
theorem batsonSeedDifferential_comp_self_ne_zero_hopf :
    batsonSeedDifferential ℤ hopf oppositeSigns hopfWeights ∘ₗ
      batsonSeedDifferential ℤ hopf oppositeSigns hopfWeights ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := not_batsonSeedDifferential_sq_hopf
  refine hxy ?_
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single x 1)) y
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (fun j => if z = j then (1 : ℤ) else 0) = Pi.single z 1 :=
    funext fun j => by rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl
  rw [Pi.smul_apply, smul_eq_mul, hz, batsonSeedDifferential_hopf_single,
    batsonSeedDifferential_hopf_single]

/-- The computed values fix the sign of the perturbation in the deformed differential: on the
Hopf link the generator `1` over the smoothing with two 1-smoothings goes to `1` over the
smoothing with the first of them with coefficient `1` for the sign assignment, and with `-1` when
the sign at the second crossing is changed. -/
theorem batsonSeedDifferential_hopf_value :
    batsonSeedDifferential ℤ hopf (fun _ => 1) hopfWeights
        (Pi.single (mk hopf (hst true true) [] []) 1) (mk hopf (hst true false) [] []) = 1 ∧
      batsonSeedDifferential ℤ hopf oppositeSigns hopfWeights
        (Pi.single (mk hopf (hst true true) [] []) 1) (mk hopf (hst true false) [] []) = -1 := by
  rw [batsonSeedDifferential_hopf_single, batsonSeedDifferential_hopf_single]
  decide +kernel

/-- The parity of the normalised quantum grading of a generator, as a scalar. -/
def gradeSign (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (x : EnhancedState D) : R :=
  ((((-1 : ℤˣ) ^ ((x.quantumDegree o - (Fintype.card D.Component : ℤ)) / 2) : ℤˣ) : ℤ) : R)

/-- The isomorphism `φ` of Batson and Seed: a generator is multiplied by the parity of its
normalised quantum grading. -/
def gradeParity (R : Type) [CommRing R] (D : PD) (o : D.Orientation) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  LinearMap.pi fun x => gradeSign R D o x • LinearMap.proj x

/-- Source property: the complexes of a family of signs and of its negative are isomorphic, by
the map that multiplies a generator by the parity of its grading, which is its own inverse. -/
theorem batsonSeedDifferential_neg_conj (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (s : D.Crossing → ℤˣ) (w : D.Component → R) :
    gradeParity R D o ∘ₗ batsonSeedDifferential R D s w =
        batsonSeedDifferential R D (fun c => -s c) w ∘ₗ gradeParity R D o ∧
      gradeParity R D o ∘ₗ gradeParity R D o = LinearMap.id := by
  have hval : ∀ f x, gradeParity R D o f x = gradeSign R D o x * f x := fun f x => rfl
  have hneg : batsonSeedPerturbation R D (fun c => -s c) w = -batsonSeedPerturbation R D s w := by
    simp [batsonSeedPerturbation, batsonSeedWeight, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => LinearMap.ext fun f => by simp
  constructor
  · refine (Pi.basisFun R (EnhancedState D)).ext fun y => funext fun x => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply]
    have hy : gradeParity R D o (Pi.single y 1) = gradeSign R D o y • Pi.single y (1 : R) := by
      funext i
      by_cases h : i = y
      · subst h; simp [hval]
      · simp [hval, h]
    rw [hval, hy, map_smul]
    simp only [batsonSeedDifferential, LinearMap.add_apply, hneg, LinearMap.neg_apply, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_add, mul_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : differential R D (Pi.single y 1) x = 0
      · simp [h]
      · obtain ⟨z, hz, -, hq⟩ := exists_of_differential_ne_zero D.isPlanar o h
        obtain rfl : z = y := by_contra fun hzy => hz (Pi.single_eq_of_ne hzy _)
        rw [gradeSign, gradeSign, hq]
    · by_cases h : batsonSeedPerturbation R D s w (Pi.single y 1) x = 0
      · simp [h]
      · obtain ⟨z, hz, -, hq⟩ := exists_of_batsonSeedPerturbation_ne_zero o s w D.isPlanar h
        obtain rfl : z = y := by_contra fun hzy => hz (Pi.single_eq_of_ne hzy _)
        have e : ∀ a m : ℤ, (a - 2 - m) / 2 = (a - m) / 2 - 1 := fun a m => by omega
        rw [gradeSign, gradeSign, hq, e, zpow_sub_one]
        simp
  · refine LinearMap.ext fun f => funext fun x => ?_
    rw [LinearMap.comp_apply, hval, hval, ← mul_assoc, gradeSign, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one, one_mul, LinearMap.id_apply]

/-- On the Hopf link the deformed differential raises the homological grading minus the quantum
grading by one, and lowers the quantum grading by `0` or by `2`; both cases occur. -/
theorem batsonSeedDifferential_hopf_degree :
    (∀ x y : EnhancedState hopf, hopfEntry (fun _ => 1) x y ≠ 0 →
        y.homologicalDegree hopfOrientation - y.quantumDegree hopfOrientation =
          x.homologicalDegree hopfOrientation - x.quantumDegree hopfOrientation + 1 ∧
        (y.quantumDegree hopfOrientation = x.quantumDegree hopfOrientation ∨
          y.quantumDegree hopfOrientation = x.quantumDegree hopfOrientation - 2)) ∧
      ∃ x y : EnhancedState hopf, hopfEntry (fun _ => 1) x y ≠ 0 ∧
        y.quantumDegree hopfOrientation = x.quantumDegree hopfOrientation - 2 := by
  decide +kernel

/-- Source property: a crossing change keeps the deformed complex.  Where the weight of a crossing
is a unit, reversing the crossing and its sign gives an isomorphic complex, whatever the gradings;
on a mixed crossing with weights in a field this is every crossing change. -/
theorem batsonSeedDifferential_crossingChange (R : Type) [CommRing R] (D : PD) (i : D.Crossing)
    (s : D.Crossing → ℤˣ) (w : D.Component → R) (h : IsUnit (batsonSeedWeight s w i)) :
    ∃ φ : (EnhancedState D → R) ≃ₗ[R] (EnhancedState (D.crossingChange i) → R),
      ∀ v, φ (batsonSeedDifferential R D s w v) =
        batsonSeedDifferential R (D.crossingChange i) (Function.update s i (-s i)) w (φ v) := by
  refine ⟨changeChains D i h, fun v => ?_⟩
  have hw : batsonSeedWeight (D := D.crossingChange i) (Function.update s i (-s i)) w =
      batsonSeedWeight s w := funext fun c => PD.weight_crossingChange D i s w c
  rw [batsonSeedDifferential_eq_deformedMatrix D.isPlanar]
  refine (changeChains_vecMul D i h v).trans ?_
  have e := LinearMap.congr_fun (batsonSeedDifferential_eq_deformedMatrix
    (D.crossingChange i).isPlanar (Function.update s i (-s i)) w) (changeChains D i h v)
  rw [hw] at e
  exact e.symm

/-! ### The filtration -/

/-- A chain lies in the step `p` exactly when its generators have `g ≤ p`, that is `q - m ≤ 2p`,
where `m` is the number of components. -/
theorem mem_batsonSeedFiltration_iff (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (p : ℤ)
    (f : EnhancedState D → R) :
    f ∈ batsonSeedFiltration R D o p ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ 2 * p := by
  have h := KhovanovB.mem_batsonSeedFiltration_iff (R := R) o (p := -p) (f := f)
  rwa [neg_neg, neg_mul_neg] at h

/-- The steps increase, as the source's `F^p`. -/
theorem batsonSeedFiltration_monotone (R : Type) [CommRing R] (D : PD) (o : D.Orientation) :
    Monotone (batsonSeedFiltration R D o) := fun p q h => by
  simpa using KhovanovB.batsonSeedFiltration_antitone (R := R) o (neg_le_neg h)

/-- The round circle: its generator `1` has `g = 0` and its generator `x` has `g = -1`, so both
lie in the step `0`, the generator `x` alone in the step `-1`, and no chain but zero in the
step `-2`. -/
theorem batsonSeedFiltration_unknot (o : unknot.Orientation) :
    Pi.single (mk unknot (st0 1) [] []) 1 ∈ batsonSeedFiltration ℤ unknot o 0 ∧
      Pi.single (mk unknot (st0 1) [] []) 1 ∉ batsonSeedFiltration ℤ unknot o (-1) ∧
      Pi.single (mk unknot (st0 1) [] [loop]) 1 ∈ batsonSeedFiltration ℤ unknot o (-1) ∧
      Pi.single (mk unknot (st0 1) [] [loop]) 1 ∉ batsonSeedFiltration ℤ unknot o (-2) := by
  have key : ∀ (p : ℤ) (y : EnhancedState unknot),
      Pi.single y 1 ∈ batsonSeedFiltration ℤ unknot o p ↔
        y.quantumDegree o - (Fintype.card unknot.Component : ℤ) ≤ 2 * p := fun p y => by
    rw [mem_batsonSeedFiltration_iff]
    constructor
    · exact fun h => h y (by simp)
    · intro h x hx
      obtain rfl : x = y := by
        by_contra hxy
        exact hx (Pi.single_eq_of_ne hxy _)
      exact h
  have hs : ∀ a : ℤ, (Finset.univ.filter fun c : unknot.Crossing => unknot.sign o c = a).card = 0 :=
    fun a => Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  have hq : ∀ y : EnhancedState unknot, y.quantumDegree o = y.qDegree := fun y => by
    have hy : (Finset.univ.filter fun c => y.state c = true).card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
    simp [EnhancedState.quantumDegree, EnhancedState.homologicalDegree, EnhancedState.pDegree,
      EnhancedState.qDegree, EnhancedState.height, hs, hy]
  simp only [key, hq]
  decide

/-- On the Hopf link with either orientation every non-zero entry of the perturbation lowers the
normalised grading by exactly one: it carries the step `p` into the step `p - 1`. -/
theorem batsonSeedPerturbation_hopf_filtration :
    ∀ (c : hopf.Crossing) (x y : EnhancedState hopf),
      edgeIncidence mulCoeff comulCoeff hopf c (dual x) (dual y) ≠ 0 →
        x.quantumDegree hopfOrientation = y.quantumDegree hopfOrientation - 2 ∧
          x.quantumDegree hopfOrientationNeg = y.quantumDegree hopfOrientationNeg - 2 := by
  decide +kernel

/-- The filtration of every diagram exhausts the chains and reaches zero. -/
theorem batsonSeedFiltration_bounds (R : Type) [CommRing R] (D : PD) (o : D.Orientation) :
    ∃ p₀ p₁ : ℤ, (∀ p ≤ p₀, batsonSeedFiltration R D o p = ⊥) ∧
      ∀ p ≥ p₁, batsonSeedFiltration R D o p = ⊤ := by
  obtain ⟨a, b, ha, hb⟩ := exists_batsonSeedFiltration_bounds (R := R) o
  exact ⟨-b, -a, fun p h => by simpa using hb (-p) (by omega),
    fun p h => by simpa using ha (-p) (by omega)⟩

/-- Source property: the normalised grading `g = (q - m)/2` of every generator of every diagram is
an integer, so the steps of integer index see every value of `g`: a generator enters exactly at
the step `g`. -/
theorem batsonSeedFiltration_integral (R : Type) [CommRing R] [Nontrivial R] (D : PD)
    (o : D.Orientation) (x : EnhancedState D) :
    ∃ g : ℤ, x.quantumDegree o - (Fintype.card D.Component : ℤ) = 2 * g ∧
      ∀ p : ℤ, Pi.single x 1 ∈ batsonSeedFiltration R D o p ↔ g ≤ p := by
  obtain ⟨g, hg⟩ := even_quantumDegree_sub_card D.isPlanar o x
  refine ⟨g, hg.trans (two_mul g).symm, fun p => ?_⟩
  rw [mem_batsonSeedFiltration_iff]
  constructor
  · intro h
    have := h x (by simp)
    omega
  · intro h y hy
    obtain rfl : y = x := by
      by_contra hyx
      exact hy (Pi.single_eq_of_ne hyx _)
    omega

/-- A generator of the complex of a crossingless diagram is a labelling of its circles. -/
def unlinkLabels (k : ℕ) : EnhancedState (unlink k) ≃ (Fin k → Bool) where
  toFun x l := x.label ((unlink k).loopCircle x.state l)
  invFun v := ⟨st0 k, Sum.elim (fun d => d.1.1.elim0) v⟩
  left_inv x := by
    obtain ⟨s, f⟩ := x
    obtain rfl : s = st0 k := funext fun c => c.elim0
    refine congrArg (EnhancedState.mk _) (funext fun C => ?_)
    rcases C with d | l
    · exact d.1.1.elim0
    · rfl
  right_inv _ := rfl

/-- On a crossingless diagram `q - m` is minus twice the number of labels `x`. -/
theorem quantumDegree_sub_card_unlink (k : ℕ) (o : (unlink k).Orientation)
    (x : EnhancedState (unlink k)) :
    x.quantumDegree o - (Fintype.card (unlink k).Component : ℤ) =
      -2 * ((Finset.univ.filter fun l => unlinkLabels k x l = true).card : ℤ) := by
  obtain ⟨v, rfl⟩ := (unlinkLabels k).symm.surjective x
  have he : ∀ p : (unlink k).Crossing → Prop, ∀ [DecidablePred p],
      (Finset.univ.filter p).card = 0 :=
    fun p _ => Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  let e : Fin k ≃ (unlink k).Circle ((unlinkLabels k).symm v).state :=
    Equiv.ofBijective (fun l => (unlink k).loopCircle _ l)
      ⟨(unlink k).loopCircle_injective _, fun C => by
        rcases C with d | l
        · exact d.1.1.elim0
        · exact ⟨l, rfl⟩⟩
  have hc : ∀ b, (Finset.univ.filter fun C => ((unlinkLabels k).symm v).label C = b).card =
      (Finset.univ.filter fun l => v l = b).card := fun b => by
    rw [← Finset.card_map e.toEmbedding]
    refine congrArg Finset.card (Finset.ext fun C => ?_)
    obtain ⟨l, rfl⟩ := e.surjective C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    rfl
  have hsum : (Finset.univ.filter fun l => v l = false).card +
      (Finset.univ.filter fun l => v l = true).card = k := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun l _ h => by simp [h]),
      ← Finset.filter_or, Finset.filter_true_of_mem fun l _ => by cases v l <;> simp,
      Finset.card_univ, Fintype.card_fin]
  simp only [EnhancedState.quantumDegree, EnhancedState.pDegree, EnhancedState.homologicalDegree,
    he, hc, Equiv.apply_symm_apply, PD.card_component]
  have hm : (unlink k).numComponentsB = k :=
    PD.numComponents_of_numCrossings_eq_zero _ rfl
  rw [hm]
  omega

/-- A crossingless diagram has the differential zero, whatever the signs and weights. -/
theorem batsonSeedDifferential_unlink (R : Type) [CommRing R] (k : ℕ)
    (s : (unlink k).Crossing → ℤˣ) (w : (unlink k).Component → R) :
    batsonSeedDifferential R (unlink k) s w = 0 := by
  have : IsEmpty (unlink k).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  refine LinearMap.ext fun f => funext fun y => ?_
  simp [batsonSeedDifferential, batsonSeedPerturbation, differential_apply, incidence,
    cubeIncidence]

/-- Source value: for the unlink with `k` components the term `E₁` at `g = -j` has rank
`k.choose j`, spanned by the products of `j` of the circles, and the terms at `g > 0` vanish.
With two components the ranks at `g = 0, -1, -2` are `1, 2, 1`. -/
theorem finrank_page_one_unlink (k : ℕ) (o : (unlink k).Orientation)
    (s : (unlink k).Crossing → ℤˣ) (w : (unlink k).Component → ℚ) :
    let d := batsonSeedDifferential ℚ (unlink k) s w
    let G := fun p => batsonSeedFiltration ℚ (unlink k) o (-p)
    (∀ j : ℕ, Module.finrank ℚ (FilteredComplex.page d d G G G 1 (j : ℤ)) = k.choose j) ∧
      ∀ p : ℤ, p < 0 → Subsingleton (FilteredComplex.page d d G G G 1 p) := by
  intro d G
  let n : EnhancedState (unlink k) → ℤ := fun x =>
    ((Finset.univ.filter fun l => unlinkLabels k x l = true).card : ℤ)
  have hG : ∀ p f, f ∈ G p ↔ ∀ x, f x ≠ 0 → p ≤ n x := fun p f => by
    refine (mem_batsonSeedFiltration_iff _ _ _ _ _).trans (forall₂_congr fun x _ => ?_)
    rw [quantumDegree_sub_card_unlink]
    constructor <;> intro h <;> simp only [n] at * <;> omega
  have hd : d = 0 := batsonSeedDifferential_unlink ℚ k s w
  have hanti : ∀ p, G (p + 1) ≤ G p := fun p f hf =>
    (hG p f).2 fun x hx => le_trans (by omega) ((hG _ f).1 hf x hx)
  have hrank : ∀ p, Module.finrank ℚ (G p) =
      (Finset.univ.filter fun x => p ≤ n x).card := fun p => by
    let e : G p ≃ₗ[ℚ] ({x // p ≤ n x} → ℚ) :=
      { toFun := fun f x => f.1 x.1
        map_add' := fun f g => rfl
        map_smul' := fun a f => rfl
        invFun := fun f => ⟨fun x => if h : p ≤ n x then f ⟨x, h⟩ else 0,
          (hG p _).2 fun x hx => by
            by_contra h
            exact hx (dif_neg h)⟩
        left_inv := fun f => Subtype.ext (funext fun x => by
          dsimp only
          split_ifs with h
          · rfl
          · by_contra hx
            exact h ((hG p f.1).1 f.2 x (Ne.symm hx)))
        right_inv := fun f => funext fun x => dif_pos x.2 }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have hpage : ∀ p, Module.finrank ℚ (FilteredComplex.page d d G G G 1 p) =
      (Finset.univ.filter fun x => n x = p).card := fun p => by
    have hz : FilteredComplex.cycles d G G 1 p = G p := by
      rw [FilteredComplex.cycles, hd, Submodule.comap_zero, inf_top_eq]
    have hb : FilteredComplex.boundaries d d G G G 1 p = G (p + 1) := by
      simp [FilteredComplex.boundaries, FilteredComplex.cycles, hd]
    have h := Submodule.finrank_quotient_add_finrank
      ((FilteredComplex.boundaries d d G G G 1 p).submoduleOf (FilteredComplex.cycles d G G 1 p))
    have h1 : Module.finrank ℚ (FilteredComplex.cycles d G G 1 p) =
        (Finset.univ.filter fun x => p ≤ n x).card := by rw [hz, hrank]
    have h2 : Module.finrank ℚ (FilteredComplex.boundaries d d G G G 1 p) =
        (Finset.univ.filter fun x => p + 1 ≤ n x).card := by rw [hb, hrank]
    rw [(Submodule.submoduleOfEquivOfLe
      (show FilteredComplex.boundaries d d G G G 1 p ≤ FilteredComplex.cycles d G G 1 p by
        rw [hz, hb]; exact hanti p)).finrank_eq, h1, h2] at h
    have hu : (Finset.univ.filter fun x => p ≤ n x).card =
        (Finset.univ.filter fun x => n x = p).card +
          (Finset.univ.filter fun x => p + 1 ≤ n x).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h => by omega),
        ← Finset.filter_or]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => by omega)
    change Module.finrank ℚ (↥(FilteredComplex.cycles d G G 1 p) ⧸ _) = _
    omega
  refine ⟨fun j => ?_, fun p hp => ?_⟩
  · rw [hpage]
    let e : EnhancedState (unlink k) ≃ Finset (Fin k) := (unlinkLabels k).trans
      { toFun := fun v => Finset.univ.filter fun l => v l = true
        invFun := fun S l => decide (l ∈ S)
        left_inv := fun v => funext fun l => by simp
        right_inv := fun S => by ext l; simp }
    rw [← Finset.card_map e.toEmbedding]
    have hmap : (Finset.univ.filter fun x => n x = (j : ℤ)).map e.toEmbedding =
        Finset.univ.powersetCard j := by
      ext S
      obtain ⟨x, rfl⟩ := e.surjective S
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
        Finset.mem_powersetCard_univ]
      simp [n, e]
    rw [hmap, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · refine Module.finrank_zero_iff (R := ℚ).1 ?_
    rw [hpage, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ hx => by simp only [n] at hx; omega

/-- **The first page is Khovanov homology**, for every diagram, all signs and all weights: the term
at `g = -p` is the homology of quantum degree `m - 2p`, and all terms together are the homology in
all bidegrees. -/
theorem page_one_equiv_homology (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (s : D.Crossing → ℤˣ) (w : D.Component → R) :
    let d := batsonSeedDifferential R D s w
    let G := fun p => batsonSeedFiltration R D o (-p)
    (∀ p : ℤ, Nonempty (FilteredComplex.page d d G G G 1 p ≃ₗ[R]
      ⨁ i : ℤ, homology R D o i ((Fintype.card D.Component : ℤ) - 2 * p))) ∧
      Nonempty ((⨁ p : ℤ, FilteredComplex.page d d G G G 1 p) ≃ₗ[R]
        ⨁ b : ℤ × ℤ, homology R D o b.1 b.2) := by
  intro d G
  have hG : ∀ p f, f ∈ G p ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p := fun p f =>
    (mem_batsonSeedFiltration_iff R D o (-p) f).trans
      (forall₂_congr fun x _ => by rw [mul_neg, neg_mul])
  have hd : ∀ p, ∀ f ∈ G p, batsonSeedPerturbation R D s w f ∈ G (p + 1) := fun p _ hf =>
    batsonSeedPerturbation_mem_batsonSeedFiltration o s w D.isPlanar p hf
  exact ⟨nonempty_page_one_equiv_homology D.isPlanar o hG hd,
    nonempty_directSum_page_one_equiv_homology D.isPlanar o hG hd⟩

/-- Two circles without crossings, where `m = 2`: the generator `1` has `g = 0`, so it lies in
the step `0` though its quantum grading less one is positive, and it is outside the step `-1`,
which holds the generators with one circle labelled `x`. -/
theorem batsonSeedFiltration_unlink_two (o : (unlink 2).Orientation) :
    Pi.single (mk (unlink 2) (st0 2) [] []) 1 ∈ batsonSeedFiltration ℤ (unlink 2) o 0 ∧
      Pi.single (mk (unlink 2) (st0 2) [] []) 1 ∉ batsonSeedFiltration ℤ (unlink 2) o (-1) ∧
      Pi.single (mk (unlink 2) (st0 2) [] [(0 : Fin 2)]) 1 ∈
        batsonSeedFiltration ℤ (unlink 2) o (-1) := by
  have key : ∀ x p, Pi.single x 1 ∈ batsonSeedFiltration ℤ (unlink 2) o p ↔
      -((Finset.univ.filter fun l => unlinkLabels 2 x l = true).card : ℤ) ≤ p := fun x p => by
    obtain ⟨g, hg, hp⟩ := batsonSeedFiltration_integral ℤ (unlink 2) o x
    rw [quantumDegree_sub_card_unlink] at hg
    rw [hp]
    omega
  simp only [key]
  decide

end BatsonSeedSanity

end KhovanovB
