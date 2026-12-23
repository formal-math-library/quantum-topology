/-
Homogeneous formal functionals and series of changes of gauge.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.GaugeChange

/-!
# Degrees and supports of products

A product of functionals which are homogeneous, resp. supported on lists of given lengths, is
homogeneous, resp. supported on lists of the sum of these lengths.  The series of a change of
gauge is a formal functional and keeps the degree.

## Main results

* `BVBFV.HasDegree.mul`, `BVBFV.HasDegree.exp`: products and exponentials.
* `BVBFV.mul_eq_zero_of_length`, `BVBFV.derivation_eq_zero_of_length`: supports by length.
* `BVBFV.expSeries_mem`, `BVBFV.hasDegree_expSeries`: the series of a change of gauge.
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- Homogeneous functionals of one degree add to one. -/
theorem HasDegree.add {m : ℤ} {f g : List W.Point → R} (hf : HasDegree m f) (hg : HasDegree m g) :
    HasDegree m (f + g) := fun l hl => by rw [Pi.add_apply, hf l hl, hg l hl, add_zero]

/-- A multiple of a homogeneous functional is homogeneous. -/
theorem HasDegree.smul {m : ℤ} {f : List W.Point → R} (hf : HasDegree m f) (c : R) :
    HasDegree m (c • f) := fun l hl => by rw [Pi.smul_apply, hf l hl, smul_zero]

/-- The degrees of a product add. -/
theorem HasDegree.mul {a c : ℤ} {f g : List W.Point → R} (hf : HasDegree a f) (hg : HasDegree c g) :
    HasDegree (a + c) (mul f g) := fun l hl => List.sum_eq_zero fun r hr => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have h := (length_and_degree_of_mem_splits hs).2
  by_cases h1 : W.listDegree s.1 = a
  · rw [hg s.2.1 fun h2 => hl (by omega)]
    simp
  · rw [hf s.1 h1]
    simp

/-- A product of functionals supported on lists of given lengths. -/
theorem mul_eq_zero_of_length {i j : ℕ} {f g : List W.Point → R}
    (hf : ∀ l, l.length ≠ i → f l = 0) (hg : ∀ l, l.length ≠ j → g l = 0) (l : List W.Point)
    (hl : l.length ≠ i + j) : mul f g l = 0 := List.sum_eq_zero fun r hr => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have h := (length_and_degree_of_mem_splits hs).1
  by_cases h1 : s.1.length = i
  · rw [hg s.2.1 fun h2 => hl (by omega)]
    simp
  · rw [hf s.1 h1]
    simp

/-- A derivation keeps the length of the lists on which a functional is supported. -/
theorem derivation_eq_zero_of_length {s : ℤ} (L : GradedMap W W s) {k : ℕ} {f : List W.Point → R}
    (hf : ∀ l, l.length ≠ k → f l = 0) (l : List W.Point) (hl : l.length ≠ k) :
    derivation L f l = 0 := by
  induction l generalizing f k with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, List.sum_eq_zero (fun r hr => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr
      exact hf _ (by simpa using hl)), zero_add]
    rcases l with _ | ⟨y, l⟩
    · simp
    rcases k with _ | k
    · rw [ih (k := 0) (f := insertion x f) (fun m _ => hf (x :: m) (by simp)) (by simp), mul_zero]
    · rw [ih (k := k) (f := insertion x f) (fun m hm => hf (x :: m) (by simpa using hm))
        (by simpa using hl), mul_zero]

/-- The constant one has degree zero. -/
theorem hasDegree_one : HasDegree 0 (one : List W.Point → R) := fun l hl => by
  rcases l with _ | ⟨x, l⟩
  · simp [GradedSpace.listDegree] at hl
  · simp [one]

/-- The powers of a functional of degree zero have degree zero. -/
theorem HasDegree.pow {f : List W.Point → R} (hf : HasDegree 0 f) (k : ℕ) :
    HasDegree 0 (pow f k) := by
  induction k with
  | zero => exact hasDegree_one
  | succ k ih => simpa [BVBFV.pow] using hf.mul ih

variable [Algebra ℝ R]

/-- The exponential of a functional of degree zero has degree zero. -/
theorem HasDegree.exp {f : List W.Point → R} (hf : HasDegree 0 f) : HasDegree 0 (exp f) := by
  intro l hl
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : HasDegree 0 fun k : List W.Point => if k.length = 0 then 0 else f k := fun k hk => by
    simp [hf k hk]
  rw [h0.pow m l hl, smul_zero]

section Series

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] {B : GradedSpace.{u}}
  {U G : List ((GradedSpace.ofDegrees V).prod B).Point → R}

/-- The series of a change of gauge is a formal functional. -/
theorem expSeries_mem (hU : U ∈ formalFunctionals _ R) (hG : G ∈ formalFunctionals _ R) :
    expSeries U G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := by
  have hF : ∀ N, (∑ m ∈ Finset.range N,
      algebraMap ℝ R ((m + 1).factorial : ℝ)⁻¹ • mul (pow U m) G) ∈
        formalFunctionals ((GradedSpace.ofDegrees V).prod B) R :=
    fun N => Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (mul_mem (pow_mem hU m) hG)
  have he : ∀ l, expSeries U G l = (∑ m ∈ Finset.range (l.length + 1),
      algebraMap ℝ R ((m + 1).factorial : ℝ)⁻¹ • mul (pow U m) G) l := fun l => by
    simp [expSeries, Finset.sum_apply, Algebra.smul_def]
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [he, List.length_append, List.length_cons]
    exact (hF _).1 pre post i v v'
  · simp only [he, List.length_append, List.length_cons]
    exact (hF _).2.1 pre post i c v
  · simp only [he, List.length_append, List.length_cons]
    exact (hF _).2.2 pre post x y

/-- The series of a change of gauge keeps the degree. -/
theorem hasDegree_expSeries {m : ℤ} (hU : HasDegree 0 U) (hG : HasDegree m G) :
    HasDegree m (expSeries U G) := fun l hl => Finset.sum_eq_zero fun k _ => by
  have h := (hU.pow k).mul hG
  rw [zero_add] at h
  rw [h l hl, smul_zero]

end Series

end BVBFV
