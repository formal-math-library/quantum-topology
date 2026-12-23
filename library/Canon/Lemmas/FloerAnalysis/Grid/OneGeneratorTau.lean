/-
A diagram with one generator gives the value zero.
-/
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.Grid.LeastLevel

/-!
# Diagrams with one generator

On a doubly pointed diagram with at most one generator, in particular one of genus zero, a class
of Whitney disks from the generator to itself has Maslov index twice its multiplicity at `w`, so
it is never counted.  The symmetry of the hat homology then puts the generator at Alexander level
zero, and `τ` is zero.

## Main results

* `FloerAnalysis.Grid.ofPath_eq_zero_of_subsingleton`: the value of such a diagram.
* `FloerAnalysis.Grid.subsingleton_torus_inter_zero`: a diagram without circles is one.
-/

noncomputable section

namespace FloerAnalysis.Grid

open HeegaardFloer KnotFloer Module
open scoped Manifold

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Without circles the two tori meet in at most one point, the empty tuple. -/
theorem subsingleton_torus_inter_zero (a b : Fin 0 → Set S) :
    Subsingleton ↥(torus a ∩ torus b) := by
  refine ⟨fun s t => Subtype.ext ?_⟩
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (s : SymmetricProductSpace S 0)
  obtain ⟨Q, hQ⟩ := SymmetricProductSpace.mk_surjective (t : SymmetricProductSpace S 0)
  rw [← hP, ← hQ, Subsingleton.elim P Q]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- On a diagram with at most one generator the value of every path is zero. -/
theorem ofPath_eq_zero_of_subsingleton [Subsingleton ↥(torus a ∩ torus b)] {n : ℤ}
    (h : IsTau.OfPath a b w z J n) : n = 0 := by
  classical
  obtain ⟨M, A, hMA, hn⟩ := h
  change IsGrading.model SymmetricProductSpace.mk a b _ _ J id M A at hMA
  -- a class of index one has no multiplicity at `w`
  have hno : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (m : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 →
        ¬ HasClassMultiplicity SymmetricProductSpace.mk a b w φ m := by
    intro x y φ m h1 hm
    have h := hMA.1 x y φ 1 (fun _ => m) h1 fun _ => hm
    rw [Subsingleton.elim x y, sub_self] at h
    simp only [maslovDifference, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
      one_smul] at h
    omega
  have hdisk : ∀ (x y : ↥(torus a ∩ torus b))
      (P : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → Prop),
      (∀ φ, P φ → ∃ m, HasClassMultiplicity SymmetricProductSpace.mk a b w φ m) →
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y P = 0 := by
    intro x y P hP
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun ⟨h1, hφ⟩ => ?_
    obtain ⟨m, hm⟩ := hP φ hφ
    exact hno x y φ m h1 hm
  have hminus : minusDifferential a b (fun _ : Fin 1 => w) J = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    refine (congrArg (Finsupp.single y) (finsum_eq_zero_of_forall_eq_zero fun k => ?_)).trans
      (Finsupp.single_zero y)
    exact (congrArg (MvPolynomial.monomial k)
      (hdisk x y _ fun φ hφ => ⟨k 0, (hφ.2 0 _).2 rfl⟩)).trans (map_zero _)
  have hhat : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => z) J = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    exact (congrArg (Finsupp.single y)
      (hdisk x y _ fun φ hφ => ⟨0, ((hφ.2 0).1 0).2 rfl⟩)).trans (Finsupp.single_zero y)
  obtain ⟨-, -, ⟨c, -, -, hc⟩, -, hsym⟩ := hMA
  replace hc : c ≠ 0 := fun h => hc (h ▸ Submodule.zero_mem _)
  obtain ⟨x⟩ : Nonempty ↥(torus a ∩ torus b) := ⟨(Finsupp.ne_iff.1 hc).choose⟩
  have : Unique ↥(torus a ∩ torus b) := uniqueOfSubsingleton x
  -- the level of the generator
  have hA : A x 0 = 0 := by
    by_contra hne
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set δ : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) := 0
    have h0 : ∀ e (t : Fin 1 → ℚ), (∀ y, ¬ (M y = e ∧ A y = t)) →
        finrank (ZMod 2) (bigradedHomology δ M A e t) = 0 := fun e t h => by
      have : Subsingleton (bigradedHomology δ M A e t) := by
        refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
        have hv : (v : ↥(torus a ∩ torus b) →₀ ZMod 2) = 0 := Finsupp.ext fun y => by
          by_contra hy
          exact h y ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hy))
        rw [show v = 0 from Subtype.ext hv]
        exact zero_mem _
      exact finrank_zero_of_subsingleton
    have h1 : Nontrivial (bigradedHomology δ M A (M x) (A x)) := by
      refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
      have h : (⟨Finsupp.single x 1, Finsupp.single_mem_supported _ _ ⟨rfl, rfl⟩, rfl⟩ :
          ↥(bigradedPiece M A (M x) (A x) ⊓ LinearMap.ker δ)) ∈ (⊤ : Submodule (ZMod 2) _) :=
        Submodule.mem_top
      rw [← htop] at h
      obtain ⟨u, -, hu⟩ := h
      exact (Finsupp.single_ne_zero.2 one_ne_zero) (show Finsupp.single x (1 : ZMod 2) = 0 from
        hu.symm.trans (LinearMap.zero_apply u))
    have : Module.Finite (ZMod 2) (bigradedHomology δ M A (M x) (A x)) :=
      Module.Finite.of_surjective (R := ZMod 2)
        (Submodule.mkQ _ : ↥(bigradedPiece M A (M x) (A x) ⊓ LinearMap.ker δ) →ₗ[ZMod 2]
          bigradedHomology δ M A (M x) (A x)) (Submodule.mkQ_surjective _)
    have hL : ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e (A x)) =
        finrank (ZMod 2) (bigradedHomology δ M A (M x) (A x)) :=
      finsum_eq_single _ (M x) fun e he => h0 e (A x) fun y hy =>
        he (by rw [← hy.1, Subsingleton.elim y x])
    have hR : ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => -A x 0) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun e => h0 e _ fun y hy => hne (by
        have h2 := congrFun hy.2 0
        rw [Subsingleton.elim y x] at h2
        linarith)
    have h3 := hsym (A x)
    rw [hhat, alexanderReflection_id] at h3
    exact (finrank_pos (R := ZMod 2) (M := bigradedHomology δ M A (M x) (A x))).ne'
      (hL.symm.trans (h3.trans hR))
  rw [hminus] at hn
  have hpart : constantPart (0 : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))
      →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))) = 0 :=
    Finsupp.lhom_ext' fun y => LinearMap.ext_ring (by simp [constantPart_single])
  refine (isLeastLevel_iff_eq_of_cycle (c := Finsupp.single x 1) (n := 0) (fun y hy => ?_) ?_ ?_
    (fun e he _ => ?_) n).1 hn
  · rw [Subsingleton.elim y x, hA] at hy
    simp at hy
  · rw [hpart, LinearMap.zero_apply]
  · rw [hpart, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
    exact one_ne_zero
  · have h0 : e = 0 := Finsupp.ext fun y => he y (by
      rw [Subsingleton.elim y x, hA]
      norm_num)
    rw [h0]
    exact Submodule.zero_mem _

end FloerAnalysis.Grid
