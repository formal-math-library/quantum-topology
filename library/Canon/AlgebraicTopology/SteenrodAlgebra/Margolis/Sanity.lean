import Canon.AlgebraicTopology.SteenrodAlgebra.Margolis
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

namespace SteenrodAlgebra

open AOneGenerators

section Helpers

variable {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M]

/-- A contracting homotopy `q p + p q = 1` kills the Margolis homology. -/
theorem margolisHomology_subsingleton_of_homotopy (q : A) (p : M →+ M)
    (hp : ∀ x, q • p x + p (q • x) = x) : Subsingleton (margolisHomology q M) := by
  have h : (DistribSMul.toAddMonoidHom M q).ker ≤ (DistribSMul.toAddMonoidHom M q).range := by
    intro x hx
    have hx' : q • x = 0 := by simpa using hx
    exact AddMonoidHom.mem_range.mpr ⟨p x, by simpa [hx'] using hp x⟩
  unfold margolisHomology
  rw [AddSubgroup.addSubgroupOf_eq_top.mpr h]
  exact QuotientAddGroup.subsingleton_quotient_top

/-- Graded form: a contracting homotopy of degree `-d` kills `H_n(M; q)`. -/
theorem gradedMargolisHomology_subsingleton_of_homotopy (q : A) (d : ℤ)
    (𝓜 : ℤ → AddSubgroup M) (n : ℤ) (p : M →+ M) (hp : ∀ x, q • p x + p (q • x) = x)
    (hdeg : ∀ x ∈ 𝓜 n, q • x = 0 → p x ∈ 𝓜 (n - d)) :
    Subsingleton (gradedMargolisHomology q d 𝓜 n) := by
  have h : (DistribSMul.toAddMonoidHom M q).ker ⊓ 𝓜 n ≤
      (𝓜 (n - d)).map (DistribSMul.toAddMonoidHom M q) := by
    intro x hx
    obtain ⟨hx0, hxn⟩ := AddSubgroup.mem_inf.mp hx
    have hx' : q • x = 0 := by simpa using hx0
    exact AddSubgroup.mem_map.mpr ⟨p x, hdeg x hxn hx', by simpa [hx'] using hp x⟩
  unfold gradedMargolisHomology
  rw [AddSubgroup.addSubgroupOf_eq_top.mpr h]
  exact QuotientAddGroup.subsingleton_quotient_top

/-- If `q` acts by zero, `H(M; q) = M`, which is nonzero when `M` is. -/
theorem margolisHomology_nontrivial_of_smul_eq_zero (q : A) (hq : ∀ x : M, q • x = 0)
    (x : M) (hx : x ≠ 0) : Nontrivial (margolisHomology q M) := by
  refine ⟨⟨QuotientAddGroup.mk ⟨x, by simp [hq]⟩, 0, ?_⟩⟩
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  rintro ⟨y, hy⟩
  exact hx (by simpa [hq] using hy.symm)

end Helpers

/-- `Qᵢ² = 0` for `i = 0, 1`: Margolis homology is the homology of a differential. -/
theorem AOneGenerators.milnorQ_mul_self {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : AOneGenerators A) (i : Fin 2) : g.milnorQ i * g.milnorQ i = 0 := by
  have h2 : (2 : A) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) A) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide,
      map_zero]
  fin_cases i
  · exact g.sq1_mul_sq1
  · show (g.sq1 * g.sq2 + g.sq2 * g.sq1) * (g.sq1 * g.sq2 + g.sq2 * g.sq1) = 0
    calc (g.sq1 * g.sq2 + g.sq2 * g.sq1) * (g.sq1 * g.sq2 + g.sq2 * g.sq1)
        = g.sq1 * g.sq2 * g.sq1 * g.sq2 + g.sq1 * (g.sq2 * g.sq2) * g.sq1
          + g.sq2 * (g.sq1 * g.sq1) * g.sq2 + g.sq2 * g.sq1 * g.sq2 * g.sq1 := by noncomm_ring
      _ = (2 : A) * (g.sq1 * g.sq2 * g.sq1 * g.sq2) + (g.sq1 * g.sq1) * (g.sq2 * g.sq1 * g.sq1)
          + g.sq2 * (g.sq1 * g.sq1) * g.sq2 := by
        rw [g.sq2_mul_sq2, ← g.sq1_sq2_sq1_sq2]; noncomm_ring
      _ = 0 := by rw [g.sq1_mul_sq1, h2]; noncomm_ring

/-- `b = Sq²Sq²Sq² = Sq¹Sq²Sq¹Sq²`: the two words for the top element of `A(1)` agree. -/
theorem AOneGenerators.topElement_eq {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : AOneGenerators A) : g.topElement = g.sq1 * g.sq2 * g.sq1 * g.sq2 := by
  rw [topElement, mul_assoc, g.sq2_mul_sq2, g.sq1_sq2_sq1_sq2]
  simp only [mul_assoc]

/-- The top element is killed by `Sq¹` and `Sq²` on both sides. -/
theorem AOneGenerators.topElement_annihilated {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : AOneGenerators A) :
    g.sq1 * g.topElement = 0 ∧ g.sq2 * g.topElement = 0 ∧
      g.topElement * g.sq1 = 0 ∧ g.topElement * g.sq2 = 0 := by
  have h4 : g.sq2 * g.sq2 * (g.sq2 * g.sq2) = 0 := by
    rw [g.sq2_mul_sq2]
    calc g.sq1 * g.sq2 * g.sq1 * (g.sq1 * g.sq2 * g.sq1)
        = g.sq1 * g.sq2 * (g.sq1 * g.sq1) * g.sq2 * g.sq1 := by noncomm_ring
      _ = 0 := by rw [g.sq1_mul_sq1]; noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc g.sq1 * g.topElement = (g.sq1 * g.sq1) * g.sq2 * g.sq1 * g.sq2 := by
          rw [topElement_eq]; noncomm_ring
      _ = 0 := by rw [g.sq1_mul_sq1]; noncomm_ring
  · calc g.sq2 * g.topElement = g.sq2 * g.sq2 * (g.sq2 * g.sq2) := by
          rw [topElement]; noncomm_ring
      _ = 0 := h4
  · calc g.topElement * g.sq1 = g.sq2 * g.sq1 * g.sq2 * (g.sq1 * g.sq1) := by
          rw [topElement_eq, g.sq1_sq2_sq1_sq2]; noncomm_ring
      _ = 0 := by rw [g.sq1_mul_sq1]; noncomm_ring
  · calc g.topElement * g.sq2 = g.sq2 * g.sq2 * (g.sq2 * g.sq2) := by
          rw [topElement]; noncomm_ring
      _ = 0 := h4

namespace MargolisSanity

/-- The underlying `𝔽₂`-vector space of `A(1)`. -/
abbrev V := Fin 8 → ZMod 2

/-- Coordinate `k` of `V`. -/
def c (k : Fin 8) : V →ₗ[ZMod 2] ZMod 2 := LinearMap.proj k

/-- Left multiplication by `Sq¹` on `A(1)`. -/
def l1 : Module.End (ZMod 2) V := LinearMap.pi ![0, c 0, 0, c 2, 0, c 4, 0, c 6]

/-- Left multiplication by `Sq²` on `A(1)`. -/
def l2 : Module.End (ZMod 2) V := LinearMap.pi ![0, 0, c 0, 0, c 1, c 2, c 3, c 5]

/-- A contracting homotopy for `Q₀` on `A(1)`. -/
def p0 : Module.End (ZMod 2) V := LinearMap.pi ![c 1, 0, c 3, 0, c 5, 0, c 7, 0]

/-- A contracting homotopy for `Q₁` on `A(1)`. -/
def p1 : Module.End (ZMod 2) V := LinearMap.pi ![c 4, c 5, c 6, c 7, 0, 0, 0, 0]

/-- The internal degrees of the basis of `A(1)`. -/
def deg : Fin 8 → ℤ := ![0, 1, 2, 3, 3, 4, 5, 6]

/-- The grading of `A(1)`: `𝓜 n` is spanned by the basis vectors of degree `n`. -/
def grading (n : ℤ) : AddSubgroup V where
  carrier := {v | ∀ j, deg j ≠ n → v j = 0}
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun _ _ => rfl
  neg_mem' := fun ha j hj => by simp [ha j hj]

/-- `A(1)` as an algebra of endomorphisms of itself (left regular representation). -/
def freeModel : AOneGenerators (Module.End (ZMod 2) V) where
  sq1 := l1
  sq2 := l2
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;> simp [l1, c]
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;> simp [l1, l2, c]
  sq1_sq2_sq1_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;> simp [l1, l2, c]

theorem zmod2_cancel (a b : ZMod 2) : b + (a + b) = a := by revert a b; decide

theorem freeModel_homotopy (i : Fin 2) :
    ∀ x : V, freeModel.milnorQ i • (![p0, p1] i) x + (![p0, p1] i) (freeModel.milnorQ i • x) =
      x := by
  intro x
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [milnorQ, freeModel, l1, l2, p0, p1, c, Module.End.smul_def, zmod2_cancel]

end MargolisSanity

open MargolisSanity

/-- The free `A(1)`-module of rank one has zero Margolis homology for `Q₀` and `Q₁`. -/
theorem margolisHomology_free_subsingleton (i : Fin 2) :
    Subsingleton (freeModel.margolisHomology i V) :=
  margolisHomology_subsingleton_of_homotopy _ (![p0, p1] i).toAddMonoidHom
    (freeModel_homotopy i)

/-- Test, graded: `H₃(A(1); Q₁) = 0`. The class `Sq¹Sq² + Sq²Sq¹` is `Q₁ · 1`, with `1` in
degree `3 - |Q₁| = 0`. -/
theorem gradedMargolisHomology_free_three_subsingleton :
    Subsingleton (freeModel.gradedMargolisHomology 1 grading 3) := by
  refine gradedMargolisHomology_subsingleton_of_homotopy _ _ _ _ p1.toAddMonoidHom
    (freeModel_homotopy 1) ?_
  intro x hx _
  have hd : (3 : ℤ) - milnorDegree 1 = 0 := by decide
  rw [hd]
  intro j hj
  fin_cases j <;> simp [deg, p1, c] at hj ⊢ <;> exact hx _ (by simp [deg])

/-- `b(x) = x₀ · Sq¹Sq²Sq¹Sq²` on the free module: `b` sends the bottom class to the top class
and kills everything of positive degree. -/
theorem bOperator_free (v : V) : freeModel.bOperator V v = Pi.single 7 (v 0) := by
  funext j
  fin_cases j <;> simp [bOperator, topElement, freeModel, l2, c, Module.End.smul_def]

namespace MargolisSanity

/-- `H̃^*(S/2; 𝔽₂) = 𝔽₂{a, Sq¹a}` with `Sq² = 0`. -/
def mooreModel : AOneGenerators (Module.End (ZMod 2) (Fin 2 → ZMod 2)) where
  sq1 := LinearMap.pi ![0, LinearMap.proj 0]
  sq2 := 0
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp
  sq2_mul_sq2 := by simp
  sq1_sq2_sq1_sq2 := by simp

/-- The trivial `A(1)`-module `𝔽₂` (augmentation). -/
def trivialModel : AOneGenerators (Module.End (ZMod 2) (ZMod 2)) where
  sq1 := 0
  sq2 := 0
  sq1_mul_sq1 := by simp
  sq2_mul_sq2 := by simp
  sq1_sq2_sq1_sq2 := by simp

end MargolisSanity

/-- The mod 2 Moore spectrum is `Q₀`-acyclic but not `Q₁`-acyclic. This separates
`H(-; Q₀)` from `H(-; Q₁)`. -/
theorem margolisHomology_moore :
    Subsingleton (mooreModel.margolisHomology 0 (Fin 2 → ZMod 2)) ∧
      Nontrivial (mooreModel.margolisHomology 1 (Fin 2 → ZMod 2)) := by
  refine ⟨margolisHomology_subsingleton_of_homotopy _
    (LinearMap.pi ![LinearMap.proj 1, 0] : Module.End (ZMod 2) (Fin 2 → ZMod 2)).toAddMonoidHom
    ?_, margolisHomology_nontrivial_of_smul_eq_zero _ ?_ (Pi.single 0 1) ?_⟩
  · intro x
    funext j
    fin_cases j <;> simp [milnorQ, mooreModel, Module.End.smul_def]
  · intro x
    simp [milnorQ, mooreModel]
  · intro h
    simpa using congrFun h 0

/-- Degenerate case: the trivial module `𝔽₂` has `H(𝔽₂; Qᵢ) = 𝔽₂ ≠ 0` for `i = 0, 1`. -/
theorem margolisHomology_trivial_nontrivial (i : Fin 2) :
    Nontrivial (trivialModel.margolisHomology i (ZMod 2)) := by
  refine margolisHomology_nontrivial_of_smul_eq_zero _ ?_ 1 one_ne_zero
  intro x
  fin_cases i <;> simp [milnorQ, trivialModel]

namespace MargolisSanity

/-- `H̃^*(ℂP²; 𝔽₂) = 𝔽₂{x, x²}` with `Sq² x = x²` and `Sq¹ = 0`: an `A(1)`-module on which `Sq²`
acts nontrivially and `Sq¹` by zero, the mirror image of `mooreModel`. -/
def cpTwoModel : AOneGenerators (Module.End (ZMod 2) (Fin 2 → ZMod 2)) where
  sq1 := 0
  sq2 := LinearMap.pi ![0, LinearMap.proj 0]
  sq1_mul_sq1 := by simp
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp
  sq1_sq2_sq1_sq2 := by simp

end MargolisSanity

/-- `Sq¹ ≠ 0` on the Moore module: `mooreModel` is not the trivial structure. -/
theorem mooreModel_sq1_ne_zero : mooreModel.sq1 ≠ 0 := fun h => by
  simpa [mooreModel] using congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 1

/-- `Sq² ≠ 0` on `H̃^*(ℂP²; 𝔽₂)`: `cpTwoModel` is not the trivial structure. -/
theorem cpTwoModel_sq2_ne_zero : cpTwoModel.sq2 ≠ 0 := fun h => by
  simpa [cpTwoModel] using congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 1

/-- `Q₀ = Sq¹` and `Q₁ = [Sq², Sq¹]` both vanish on `H̃^*(ℂP²; 𝔽₂)`, so both Margolis
homologies are nonzero; by Theorem D.3 it is not a free `A(1)`-module. -/
theorem margolisHomology_cpTwo_nontrivial (i : Fin 2) :
    Nontrivial (cpTwoModel.margolisHomology i (Fin 2 → ZMod 2)) := by
  refine margolisHomology_nontrivial_of_smul_eq_zero _ ?_ (Pi.single 0 1) ?_
  · intro x
    fin_cases i <;> simp [milnorQ, cpTwoModel]
  · intro h
    simpa using congrFun h 0

/-- Graded form of `margolisHomology_nontrivial_of_smul_eq_zero`: if `q` acts by zero, a nonzero
element of degree `n` survives in `H_n(M; q)`. -/
theorem gradedMargolisHomology_nontrivial_of_smul_eq_zero {A : Type*} [Ring A] {M : Type*}
    [AddCommGroup M] [Module A M] (q : A) (d : ℤ) (𝓜 : ℤ → AddSubgroup M) (n : ℤ)
    (hq : ∀ x : M, q • x = 0) (x : M) (hxn : x ∈ 𝓜 n) (hx : x ≠ 0) :
    Nontrivial (SteenrodAlgebra.gradedMargolisHomology q d 𝓜 n) := by
  refine ⟨⟨QuotientAddGroup.mk ⟨x, AddSubgroup.mem_inf.mpr ⟨by simp [hq], hxn⟩⟩, 0, ?_⟩⟩
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]
  rintro ⟨y, _, hy⟩
  exact hx (by simpa [hq] using hy.symm)

namespace MargolisSanity

/-- The internal degrees of the basis `a, Sq¹a` of the Moore module. -/
def mooreDeg : Fin 2 → ℤ := ![0, 1]

/-- The grading of the Moore module: `a` in degree `0`, `Sq¹a` in degree `1`. -/
def mooreGrading (n : ℤ) : AddSubgroup (Fin 2 → ZMod 2) where
  carrier := {v | ∀ j, mooreDeg j ≠ n → v j = 0}
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun _ _ => rfl
  neg_mem' := fun ha j hj => by simp [ha j hj]

/-- The contracting homotopy `Sq¹a ↦ a` for `Q₀ = Sq¹` on the Moore module. -/
def mooreHomotopy : Module.End (ZMod 2) (Fin 2 → ZMod 2) := LinearMap.pi ![LinearMap.proj 1, 0]

theorem mooreHomotopy_spec (x : Fin 2 → ZMod 2) :
    mooreModel.milnorQ 0 • mooreHomotopy x + mooreHomotopy (mooreModel.milnorQ 0 • x) = x := by
  funext j
  fin_cases j <;> simp [milnorQ, mooreModel, mooreHomotopy, Module.End.smul_def]

theorem mooreModel_milnorQ_one_smul (x : Fin 2 → ZMod 2) : mooreModel.milnorQ 1 • x = 0 := by
  simp [milnorQ, mooreModel]

end MargolisSanity

/-- Test for the general graded Margolis homology on the graded Moore module
`𝔽₂{a, Sq¹a}` (degrees `0, 1`): `H₁(M; Q₁) ≠ 0` (the class `Sq¹a`, as `Q₁ = 0` there), which
rules out the one-point fallback, while `H₁(M; Q₀) = 0` because `Sq¹a = Q₀ a` with `a` in degree
`1 - |Q₀| = 0`, which rules out the unquotiented kernel.
Catalogue: qt-def-margolis-homology. -/
theorem gradedMargolisHomology_moore_degree_one :
    Nontrivial (SteenrodAlgebra.gradedMargolisHomology (mooreModel.milnorQ 1) 3 mooreGrading 1) ∧
      Subsingleton
        (SteenrodAlgebra.gradedMargolisHomology (mooreModel.milnorQ 0) 1 mooreGrading 1) := by
  refine ⟨gradedMargolisHomology_nontrivial_of_smul_eq_zero _ _ _ _ mooreModel_milnorQ_one_smul
    (Pi.single 1 1) ?_ ?_, gradedMargolisHomology_subsingleton_of_homotopy _ _ _ _
    mooreHomotopy.toAddMonoidHom mooreHomotopy_spec ?_⟩
  · intro j hj
    fin_cases j <;> simp [mooreDeg] at hj ⊢
  · intro h
    simpa using congrFun h 1
  · intro x hx _ j hj
    fin_cases j <;> simp [mooreDeg, mooreHomotopy] at hj ⊢

/-- Test for the `A(1)` graded Margolis homology on the graded Moore module: the bottom class
`a` gives `H₀(M; Q₁) ≠ 0`, ruling out the one-point fallback, while `H₀(M; Q₀) = 0` since
`Sq¹a ≠ 0`. Catalogue: qt-def-margolis-homology. -/
theorem gradedMargolisHomology_moore_degree_zero :
    Nontrivial (mooreModel.gradedMargolisHomology 1 mooreGrading 0) ∧
      Subsingleton (mooreModel.gradedMargolisHomology 0 mooreGrading 0) := by
  refine ⟨gradedMargolisHomology_nontrivial_of_smul_eq_zero _ _ _ _ mooreModel_milnorQ_one_smul
    (Pi.single 0 1) ?_ ?_, gradedMargolisHomology_subsingleton_of_homotopy _ _ _ _
    mooreHomotopy.toAddMonoidHom mooreHomotopy_spec ?_⟩
  · intro j hj
    fin_cases j <;> simp [mooreDeg] at hj ⊢
  · intro h
    simpa using congrFun h 0
  · intro x hx _ j _
    fin_cases j <;> simp [mooreHomotopy]
    exact hx 1 (by simp [mooreDeg])

end SteenrodAlgebra

namespace SteenrodAlgebra.MargolisSanity

/-- The joker `J = A(1)/A(1)Sq³`: `𝔽₂{x₀, x₁, x₂, x₃, x₄}` with `xₖ` in degree `k`, `Sq¹x₀ = x₁`,
`Sq¹x₃ = x₄`, `Sq²x₀ = x₂`, `Sq²x₁ = x₃` and `Sq²x₂ = x₄`. -/
def jokerModel : SteenrodAlgebra.AOneGenerators (Module.End (ZMod 2) (Fin 5 → ZMod 2)) where
  sq1 := LinearMap.pi ![0, LinearMap.proj 0, 0, 0, LinearMap.proj 3]
  sq2 := LinearMap.pi ![0, 0, LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2]
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp
  sq1_sq2_sq1_sq2 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp

/-- The two differentials of the joker written out: `x₀ ↦ x₁`, `x₃ ↦ x₄` (index `0`) and
`x₀ ↦ x₃`, `x₁ ↦ x₄` (index `1`). The test `margolisHomology_joker_card` checks that these are
`Q₀` and `Q₁`. -/
def jokerQ : Fin 2 → Module.End (ZMod 2) (Fin 5 → ZMod 2)
  | 0 => LinearMap.pi ![0, LinearMap.proj 0, 0, 0, LinearMap.proj 3]
  | 1 => LinearMap.pi ![0, 0, 0, LinearMap.proj 0, LinearMap.proj 1]

/-- Preimages under `jokerQ 0` (`x₁ ↦ x₀`, `x₄ ↦ x₃`) and under `jokerQ 1` (`x₃ ↦ x₀`,
`x₄ ↦ x₁`). -/
def jokerLift : Fin 2 → (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2)
  | 0, x => ![x 1, 0, 0, x 4, 0]
  | 1, x => ![x 3, x 4, 0, 0, 0]

/-- `x₂` is a cycle for both differentials of the joker. -/
lemma jokerQ_smul_single_two (i : Fin 2) : jokerQ i • (Pi.single 2 1 : Fin 5 → ZMod 2) = 0 := by
  funext j
  match i with
  | 0 => fin_cases j <;> simp [jokerQ, Module.End.smul_def]
  | 1 => fin_cases j <;> simp [jokerQ, Module.End.smul_def]

/-- No boundary of the joker involves `x₂`. -/
lemma jokerQ_smul_apply_two (i : Fin 2) (y : Fin 5 → ZMod 2) : (jokerQ i • y) 2 = 0 := by
  match i with
  | 0 => simp [jokerQ, Module.End.smul_def]
  | 1 => simp [jokerQ, Module.End.smul_def]

/-- A cycle of the joker that does not involve `x₂` is the boundary of its lift. -/
lemma jokerQ_smul_jokerLift (i : Fin 2) (x : Fin 5 → ZMod 2) (hx : jokerQ i • x = 0)
    (h2 : x 2 = 0) : jokerQ i • jokerLift i x = x := by
  match i, hx with
  | 0, hx =>
    have h0 : x 0 = 0 := by simpa [jokerQ, Module.End.smul_def] using congrFun hx 1
    have h3 : x 3 = 0 := by simpa [jokerQ, Module.End.smul_def] using congrFun hx 4
    funext j
    fin_cases j <;> simp [jokerQ, jokerLift, Module.End.smul_def, h0, h2, h3]
  | 1, hx =>
    have h0 : x 0 = 0 := by simpa [jokerQ, Module.End.smul_def] using congrFun hx 3
    have h1 : x 1 = 0 := by simpa [jokerQ, Module.End.smul_def] using congrFun hx 4
    funext j
    fin_cases j <;> simp [jokerQ, jokerLift, Module.End.smul_def, h0, h1, h2]

/-- A quotient `K ⧸ (N ∩ K)` has exactly two elements as soon as an additive functional `φ` with
values in `𝔽₂` vanishes on `N`, takes the value `1` somewhere on `K`, and cuts `N` out of `K`. -/
lemma card_quotient_addSubgroupOf_eq_two {M : Type*} [AddCommGroup M] (K N : AddSubgroup M)
    (φ : M →+ ZMod 2) (e : M) (heK : e ∈ K) (hφe : φ e = 1) (hN : ∀ x ∈ N, φ x = 0)
    (hex : ∀ x ∈ K, φ x = 0 → x ∈ N) : Nat.card (K ⧸ N.addSubgroupOf K) = 2 := by
  have hker : N.addSubgroupOf K = (φ.comp K.subtype).ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    exact ⟨fun h => hN _ h, fun h => hex _ x.2 h⟩
  have hsurj : Function.Surjective (φ.comp K.subtype) := by
    intro z
    fin_cases z
    · exact ⟨0, map_zero _⟩
    · exact ⟨⟨e, heK⟩, hφe⟩
  rw [hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
    Nat.card_zmod]

/-- On the free module `A(1)`, graded by degree, `Qᵢ` sends degree `n` into degree `n + d` for
every `n` exactly when `d = milnorDegree i` (so `|Q₀| = 1` and `|Q₁| = 3`): this tests
`milnorDegree` against `milnorQ`. Catalogue: qt-def-margolis-homology. -/
theorem milnorQ_free_homogeneous_iff_milnorDegree (i : Fin 2) (d : ℤ) :
    (∀ (n : ℤ) (x : V), x ∈ grading n → freeModel.milnorQ i • x ∈ grading (n + d)) ↔
      d = SteenrodAlgebra.AOneGenerators.milnorDegree i := by
  have hQ0 : ∀ x : V, freeModel.milnorQ 0 • x = ![0, x 0, 0, x 2, 0, x 4, 0, x 6] := by
    intro x
    funext j
    fin_cases j <;>
      simp [SteenrodAlgebra.AOneGenerators.milnorQ, freeModel, l1, c, Module.End.smul_def]
  have hQ1 : ∀ x : V, freeModel.milnorQ 1 • x = ![0, 0, 0, x 0, x 0, x 1, x 2, x 3 + x 4] := by
    intro x
    funext j
    fin_cases j <;>
      simp [SteenrodAlgebra.AOneGenerators.milnorQ, freeModel, l1, l2, c, Module.End.smul_def]
  constructor
  ·
    intro h
    have h0 : (Pi.single 0 1 : V) ∈ grading 0 := by
      intro j hj
      fin_cases j <;> simp [deg] at hj ⊢
    have h1 := h 0 _ h0
    by_contra hd
    match i, hd, h1 with
    | 0, hd, h1 =>
      have h2 := h1 1
        (by simpa [deg, SteenrodAlgebra.AOneGenerators.milnorDegree] using Ne.symm hd)
      rw [hQ0] at h2
      simp at h2
    | 1, hd, h1 =>
      have h2 := h1 3
        (by simpa [deg, SteenrodAlgebra.AOneGenerators.milnorDegree] using Ne.symm hd)
      rw [hQ1] at h2
      simp at h2
  · rintro rfl n x hx j hj
    have hx' : ∀ k : Fin 8, deg k ≠ n → x k = 0 := hx
    match i, hj with
    | 0, hj =>
      rw [hQ0]
      fin_cases j <;> simp [deg, SteenrodAlgebra.AOneGenerators.milnorDegree] at hj ⊢ <;>
        exact hx' _ (by simp [deg]; omega)
    | 1, hj =>
      rw [hQ1]
      fin_cases j <;> simp [deg, SteenrodAlgebra.AOneGenerators.milnorDegree] at hj ⊢ <;>
        first
        | exact hx' _ (by simp [deg]; omega)
        | rw [hx' 3 (by simp [deg]; omega), hx' 4 (by simp [deg]; omega), add_zero]

/-- `Q₁` is central in `A(1)` (it commutes with `Sq¹ = Q₀` and with `Sq²`) and `Q₀Q₁ = Sq²Sq²`:
with `Qᵢ² = 0` these are the relations of the exterior algebra `E[Q₀, Q₁]`; this tests
`milnorQ`. Catalogue: qt-def-margolis-homology. -/
theorem milnorQ_one_central {A : Type} [Ring A] [Algebra (ZMod 2) A]
    (g : SteenrodAlgebra.AOneGenerators A) :
    g.milnorQ 1 * g.sq1 = g.sq1 * g.milnorQ 1 ∧ g.milnorQ 1 * g.sq2 = g.sq2 * g.milnorQ 1 ∧
      g.milnorQ 0 * g.milnorQ 1 = g.sq2 * g.sq2 := by
  have h1 : g.sq1 * g.sq1 = 0 := g.sq1_mul_sq1
  have h2 : g.sq2 * g.sq2 = g.sq1 * g.sq2 * g.sq1 := g.sq2_mul_sq2
  refine ⟨?_, ?_, ?_⟩
  ·
    show (g.sq1 * g.sq2 + g.sq2 * g.sq1) * g.sq1 = g.sq1 * (g.sq1 * g.sq2 + g.sq2 * g.sq1)
    rw [add_mul, mul_add, mul_assoc g.sq2, h1, mul_zero, add_zero, ← mul_assoc g.sq1 g.sq1, h1,
      zero_mul, zero_add, mul_assoc]
  ·
    show (g.sq1 * g.sq2 + g.sq2 * g.sq1) * g.sq2 = g.sq2 * (g.sq1 * g.sq2 + g.sq2 * g.sq1)
    rw [add_mul, mul_add, mul_assoc g.sq1, h2, ← mul_assoc g.sq2 g.sq2, h2, ← mul_assoc g.sq1,
      ← mul_assoc g.sq1, h1, zero_mul, zero_mul, zero_add, mul_assoc (g.sq1 * g.sq2), h1, mul_zero,
      add_zero, mul_assoc]
  · show g.sq1 * (g.sq1 * g.sq2 + g.sq2 * g.sq1) = g.sq2 * g.sq2
    rw [mul_add, ← mul_assoc, h1, zero_mul, zero_add, h2, mul_assoc]

/-- The joker `J = A(1)/A(1)Sq³` has `H(J; Q₀) ≅ H(J; Q₁) ≅ 𝔽₂` (two elements, the class of
`x₂`), a value with `Qᵢ ≠ 0` that is neither zero nor the whole kernel: this tests
`AOneGenerators.margolisHomology` (and `milnorQ`). Catalogue: qt-def-margolis-homology. -/
theorem margolisHomology_joker_card (i : Fin 2) :
    Nat.card (jokerModel.margolisHomology i (Fin 5 → ZMod 2)) = 2 := by
  have hQ : jokerModel.milnorQ i = jokerQ i := by
    match i with
    | 0 => rfl
    | 1 =>
      refine LinearMap.ext fun v => funext fun j => ?_
      fin_cases j <;> simp [SteenrodAlgebra.AOneGenerators.milnorQ, jokerModel, jokerQ]
  show Nat.card (SteenrodAlgebra.margolisHomology (jokerModel.milnorQ i) (Fin 5 → ZMod 2)) = 2
  rw [hQ]
  refine card_quotient_addSubgroupOf_eq_two _ _ (Pi.evalAddMonoidHom _ 2) (Pi.single 2 1)
    (jokerQ_smul_single_two i) (by simp) ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact jokerQ_smul_apply_two i y
  · intro x hx h2
    exact ⟨jokerLift i x, jokerQ_smul_jokerLift i x hx h2⟩

/-- Euler characteristic of a differential: if `q² = 0` (as for `q = Qᵢ`) and `M` is finite then
`|M| = |H(M; q)| · |im q|²`, that is `dim M = dim H(M; q) + 2 rank q`, which fails if either the
kernel or the quotient by the image is dropped; this tests `SteenrodAlgebra.margolisHomology`.
Catalogue: qt-def-margolis-homology. -/
theorem card_eq_card_margolisHomology_mul_card_range_sq {A : Type} [Ring A] {M : Type}
    [AddCommGroup M] [Module A M] [Finite M] (q : A) (hq : q * q = 0) :
    Nat.card M = Nat.card (SteenrodAlgebra.margolisHomology q M) *
      Nat.card (DistribSMul.toAddMonoidHom M q).range ^ 2 := by
  have hle : (DistribSMul.toAddMonoidHom M q).range ≤ (DistribSMul.toAddMonoidHom M q).ker := by
    rintro _ ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker]
    show q • q • y = 0
    rw [← mul_smul, hq, zero_smul]
  have h1 : Nat.card M = Nat.card (DistribSMul.toAddMonoidHom M q).ker *
      Nat.card (DistribSMul.toAddMonoidHom M q).range := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have h2 : Nat.card (DistribSMul.toAddMonoidHom M q).ker =
      Nat.card (SteenrodAlgebra.margolisHomology q M) *
        Nat.card (DistribSMul.toAddMonoidHom M q).range := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      ((DistribSMul.toAddMonoidHom M q).range.addSubgroupOf (DistribSMul.toAddMonoidHom M q).ker),
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv]
  rw [h1, h2, pow_two, mul_assoc]

end SteenrodAlgebra.MargolisSanity
