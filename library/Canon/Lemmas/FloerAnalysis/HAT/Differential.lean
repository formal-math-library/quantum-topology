/-
The coefficients of the hat differential, its square and its behaviour on levels.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount

/-!
# The hat differential

With the basepoints `w` alone, the differential `HeegaardFloer.hatFloerDifferential q a b w w J`
counts the holomorphic disks in the classes whose only Maslov index is one and whose only
multiplicity at every `w i` is zero, and its homology is `HeegaardFloer.hatFloerHomology`.  When
these disks are finite in number, a coefficient of the differential is the number of the disks
between two generators, the square is zero if the pairs of composable disks are even in number
over every juxtaposed class, and a level is respected if no disk raises it.

## Main results

* `FloerAnalysis.HatDifferential.hatFloerHomology_eq`: the homology of the differential.
* `FloerAnalysis.HatDifferential.single_apply`: its coefficients.
* `FloerAnalysis.HatDifferential.comp_self_eq_zero`: its square vanishes.
* `FloerAnalysis.HatDifferential.map_supported_le`: it respects a level.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

namespace HatDifferential

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {w : Fin k → S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The count of disks depends only on the truth of the predicate at the classes of index one. -/
theorem diskCount_congr {x y : X}
    {P P' : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop}
    (h : ∀ φ, HasClassMaslovIndex q a b φ 1 → (P φ ↔ P' φ)) :
    diskCount q a b J x y P = diskCount q a b J x y P' := by
  classical
  unfold diskCount
  exact finsum_congr fun φ => if_congr (and_congr_right (h φ)) rfl rfl

/-- The count of disks is the number of the pairs of an admitted class and a disk of it modulo
translation, when there are finitely many of these. -/
theorem diskCount_eq_natCard {x y : X}
    {P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop}
    (hfin : Finite (Σ φ : {φ // HasClassMaslovIndex q a b φ 1 ∧ P φ},
      unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ.1)) :
    diskCount q a b J x y P = (Nat.card (Σ φ : {φ // HasClassMaslovIndex q a b φ 1 ∧ P φ},
      unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ.1) :
        ZMod 2) := by
  classical
  unfold diskCount
  exact BrokenCount.finsum_ite_ncard hfin

/-- A count of disks that is not zero has a class with a disk. -/
theorem exists_class_of_diskCount_ne_zero {x y : X}
    {P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop}
    (h : diskCount q a b J x y P ≠ 0) :
    ∃ φ, HasClassMaslovIndex q a b φ 1 ∧ P φ ∧
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ).Nonempty
    := by
  by_contra hne
  refine h (finsum_eq_zero_of_forall_eq_zero fun φ => ?_)
  split_ifs with hφ
  · have h0 := Set.not_nonempty_iff_eq_empty.1 fun hn => hne ⟨φ, hφ.1, hφ.2, hn⟩
    rw [h0, Set.ncard_empty, Nat.cast_zero]
  · rfl

variable (q a b w J)

/-- With the basepoints `w` alone, the differential admits the classes whose only index is one and
whose only multiplicity at every `w i` is zero. -/
theorem hatFloerDifferential_eq :
    hatFloerDifferential q a b w w J =
      Finsupp.linearCombination (ZMod 2) fun x : ↥(torus.model q a ∩ torus.model q b) =>
        ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
          (diskCount q a b J (x : X) (y : X) fun φ =>
            (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
              ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) := by
  simp only [hatFloerDifferential, and_self]

/-- The hat homology is the homology of the differential of the basepoints `w` alone. -/
theorem hatFloerHomology_model_eq :
    hatFloerHomology.model q a b w J =
      differentialHomology (hatFloerDifferential q a b w w J) := by
  rw [hatFloerDifferential_eq, hatFloerHomology.model]
  simp only [Set.forall_mem_range]

/-- The hat homology of a Riemann surface is the homology of the differential of the basepoints
`w` alone. -/
theorem hatFloerHomology_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    hatFloerHomology a b w J =
      differentialHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) :=
  hatFloerHomology_model_eq SymmetricProductSpace.mk a b w J

variable {q a b w J}

/-- The coefficient of `y` in the differential of `x`. -/
theorem single_apply [Finite ↥(torus.model q a ∩ torus.model q b)]
    (x y : ↥(torus.model q a ∩ torus.model q b)) :
    hatFloerDifferential q a b w w J (Finsupp.single x 1) y =
      diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0 := by
  rw [hatFloerDifferential_eq, BrokenCount.linearCombination_single_apply]

/-- The square of the differential vanishes when the disks are finite in number and, for a map
on the composable pairs of disks such as the juxtaposition of their classes, every fibre is
even. -/
theorem comp_self_eq_zero [Finite ↥(torus.model q a ∩ torus.model q b)]
    {M : ↥(torus.model q a ∩ torus.model q b) → ↥(torus.model q a ∩ torus.model q b) → Type*}
    [∀ x y, Finite (M x y)]
    (hM : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      (diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) = (Nat.card (M x y) : ZMod 2))
    {C : ↥(torus.model q a ∩ torus.model q b) → ↥(torus.model q a ∩ torus.model q b) → Type*}
    (f : ∀ x z, (Σ y, M x y × M y z) → C x z)
    (h : ∀ x z φ, (Nat.card {t // f x z t = φ} : ZMod 2) = 0) :
    hatFloerDifferential q a b w w J ∘ₗ hatFloerDifferential q a b w w J = 0 := by
  rw [hatFloerDifferential_eq]
  exact BrokenCount.comp_eq_zero hM hM f h

/-- The differential respects a level that no disk raises: it maps the chains at levels at most
`n` to such chains. -/
theorem map_supported_le [Finite ↥(torus.model q a ∩ torus.model q b)] {L : Type*} [Preorder L]
    {A : ↥(torus.model q a ∩ torus.model q b) → L}
    (hA : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      HasClassMaslovIndex q a b φ 1 →
      (∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) →
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X) (y : X)
        φ).Nonempty → A y ≤ A x) (n : L) :
    (Finsupp.supported (ZMod 2) (ZMod 2) {x | A x ≤ n}).map (hatFloerDifferential q a b w w J) ≤
      Finsupp.supported (ZMod 2) (ZMod 2) {x | A x ≤ n} := by
  rw [Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [← Finsupp.supported_eq_span_single, Finsupp.mem_supported]
  intro y hy
  rw [Finset.mem_coe, Finsupp.mem_support_iff, single_apply] at hy
  obtain ⟨φ, h1, ⟨_, hw⟩, hne⟩ := exists_class_of_diskCount_ne_zero hy
  exact (hA x y φ h1 hw hne).trans hx

end HatDifferential

end FloerAnalysis
