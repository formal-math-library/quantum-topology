/-
The normalised gradings of a link Floer complex are unique.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.FurtherNotions.LinkGrading
import Mathlib.GroupTheory.OrderOfElement

/-!
# Uniqueness of the normalised gradings of a link

Let any two generators of a link Floer complex be joined by a class of Whitney disks with a Maslov
index and with multiplicities at the basepoints.  Two pairs `(M, A)` of gradings with the
differences given by the classes differ by constants.  The top class of the homology of `CF⁻` fixes
the constant of `M`.  If both multi-gradings are normalised by the symmetry of the hat homology, its
totals over the Maslov gradings are symmetric about two centres, so they are periodic with twice the
difference of the centres; since they are not zero at finitely many multi-gradings only, and at one
at least, the centres agree.

## Main results

* `ComparisonTheorems.LinkGrading.exists_eq_add`: relative gradings differ by constants.
* `ComparisonTheorems.LinkGrading.eq_of_isGrading`: the normalised gradings are unique.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold

noncomputable section

namespace ComparisonTheorems.LinkGrading

/-- A finite set that is not empty is preserved by no translation but the trivial one. -/
theorem eq_zero_of_forall_add_mem {E : Type*} [AddCommGroup E] [IsAddTorsionFree E] {F : Set E}
    (hF : F.Finite) (hne : F.Nonempty) {v : E} (h : ∀ s ∈ F, s + v ∈ F) : v = 0 := by
  obtain ⟨s, hs⟩ := hne
  by_contra hv
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => s + n • v)
    ((add_right_injective s).comp (injective_nsmul_iff_not_isOfFinAddOrder.2
      (not_isOfFinAddOrder_of_isAddTorsionFree hv))) (fun n => ?_) hF
  induction n with
  | zero => simpa using hs
  | succ n ih => simpa only [succ_nsmul, ← add_assoc] using h _ ih

section Algebra

variable {G : Type*} {r : ℕ} (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ)
  (A : G → Fin r → ℚ)

/-- Shifting the multi-grading shifts the bigraded homology. -/
theorem bigradedHomology_add (v : Fin r → ℚ) (e : ℤ) (s : Fin r → ℚ) :
    ModuleCat.of (ZMod 2) (bigradedHomology δ M (fun x => A x + v) e s) =
      ModuleCat.of (ZMod 2) (bigradedHomology δ M A e (s - v)) := by
  have hpiece : ∀ e, bigradedPiece M (fun x => A x + v) e s = bigradedPiece M A e (s - v) :=
    fun e => by simp only [bigradedPiece, eq_sub_iff_add_eq]
  have key : ∀ {P P' Q Q' : Submodule (ZMod 2) (G →₀ ZMod 2)}, P = P' → Q = Q' →
      ModuleCat.of (ZMod 2) (↥P ⧸ (Q.comap P.subtype : Submodule (ZMod 2) ↥P)) =
        ModuleCat.of (ZMod 2) (↥P' ⧸ (Q'.comap P'.subtype : Submodule (ZMod 2) ↥P')) := by
    rintro P P' Q Q' rfl rfl
    rfl
  exact key (by rw [hpiece]) (by rw [hpiece])

/-- Finitely many generators have bigraded homology in finitely many bidegrees only. -/
theorem finite_setOf_finrank_bigradedHomology [Finite G] :
    {p : ℤ × (Fin r → ℚ) |
      Module.finrank (ZMod 2) (bigradedHomology δ M A p.1 p.2) ≠ 0}.Finite := by
  refine (Set.finite_range fun x => (M x, A x)).subset fun p hp => ?_
  by_contra hne
  refine hp ?_
  have : Subsingleton (bigradedHomology δ M A p.1 p.2) := by
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun c _ => ?_)
    have hc : (c : G →₀ ZMod 2) = 0 := Finsupp.ext fun x => by
      by_contra hx
      have h1 := (Finsupp.mem_supported _ _).1 c.2.1 (Finsupp.mem_support_iff.2 hx)
      exact hne ⟨x, Prod.ext h1.1 h1.2⟩
    rw [show c = 0 from Subtype.ext hc]
    exact zero_mem _
  exact Module.finrank_zero_of_subsingleton

variable {δ M A} in
/-- **Two centres of symmetry agree**: if the totals over the gradings `M` of the bigraded homology
are the same at `s` and at its reflection, for the multi-grading `A` and for its shift by `v`, the
shift is trivial, unless the homology vanishes. -/
theorem eq_zero_of_forall_finsum_finrank_eq [Finite G] {k : ℕ} {comp : Fin k → Fin r}
    {v : Fin r → ℚ}
    (h : ∀ s, ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology δ M A e s) =
      ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology δ M A e (alexanderReflection comp s)))
    (h' : ∀ s, ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology δ M (fun x => A x + v) e s) =
      ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
        (bigradedHomology δ M (fun x => A x + v) e (alexanderReflection comp s)))
    (hne : ∃ e s, Module.finrank (ZMod 2) (bigradedHomology δ M A e s) ≠ 0) : v = 0 := by
  set T : (Fin r → ℚ) → ℕ := fun s =>
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology δ M A e s) with hT
  have hfin := finite_setOf_finrank_bigradedHomology δ M A
  have hshift : ∀ s, ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
      (bigradedHomology δ M (fun x => A x + v) e s) = T (s - v) := fun s =>
    finsum_congr fun e => congrArg (fun V : ModuleCat (ZMod 2) => Module.finrank (ZMod 2) V)
      (bigradedHomology_add δ M A v e s)
  have hper : ∀ s, T (s + (v + v)) = T s := fun s => by
    have h1 := h' (s + v)
    rw [hshift, hshift, add_sub_cancel_right] at h1
    rw [h1]
    refine (h (s + (v + v))).trans (congrArg T (funext fun j => ?_))
    simp only [alexanderReflection, Pi.add_apply, Pi.sub_apply]
    ring
  have h0 : v + v = 0 := by
    refine eq_zero_of_forall_add_mem (F := Function.support T)
      ((hfin.image Prod.snd).subset fun s hs => ?_) ?_ fun s hs => ?_
    · by_contra hes
      refine hs (finsum_eq_zero_of_forall_eq_zero fun e => ?_)
      by_contra he
      exact hes ⟨(e, s), he, rfl⟩
    · obtain ⟨e, s, hes⟩ := hne
      have h1 := single_le_finsum (f := fun e : ℤ =>
        Module.finrank (ZMod 2) (bigradedHomology δ M A e s)) e
        (hfin.preimage (f := fun e : ℤ => (e, s)) fun _ _ _ _ h => congrArg Prod.fst h)
        fun _ => Nat.zero_le _
      exact ⟨s, (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hes) h1).ne'⟩
    · rwa [Function.mem_support, hper]
  exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h0)

variable {M} in
/-- **The top class fixes the grading**: if the homology of `δ` has its top class in grading `0`,
with the grading `M` and with its shift by `m`, the shift is trivial. -/
theorem eq_zero_of_top_class {k : ℕ} {m : ℤ}
    {δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G →₀ MvPolynomial (Fin k) (ZMod 2))}
    (h : IsGreatest {e | ∃ c ∈ maslovPiece M e, δ c = 0 ∧ c ∉ LinearMap.range δ} 0)
    (h' : IsGreatest {e | ∃ c ∈ maslovPiece (fun x => M x + m) e,
      δ c = 0 ∧ c ∉ LinearMap.range δ} 0) : m = 0 := by
  have hshift : ∀ (e : ℤ) (c : G →₀ MvPolynomial (Fin k) (ZMod 2)),
      c ∈ maslovPiece (fun x => M x + m) e ↔ c ∈ maslovPiece M (e - m) := fun e c => by
    simp only [MinusLaws.mem_maslovPiece_iff]
    exact forall₃_congr fun x u _ => by omega
  simp only [hshift] at h'
  obtain ⟨c, hc, hn⟩ := h.1
  have h1 : 0 - m ≤ 0 := h.2 h'.1
  have h2 : m ≤ 0 := h'.2 ⟨c, by rwa [sub_self], hn⟩
  omega

end Algebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M M' : ↥(torus a ∩ torus b) → ℤ} {A A' : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- Normalised gradings have the differences of the classes of Whitney disks. -/
theorem isRelativeGrading_of_isGrading (h : IsGrading a b w z J comp M A) :
    IsRelativeGrading a b w z comp M A := fun x y φ μ nw nz hμ hw hz =>
  ⟨h.1 x y φ μ nw hμ hw, fun j => h.2.1 x y φ j nw nz (fun i _ => hw i) fun i _ => hz i⟩

/-- For normalised gradings the homology of `CF⁻` has its top class in grading `0`. -/
theorem isGreatest_of_isGrading (h : IsGrading a b w z J comp M A) :
    IsGreatest {e | ∃ c ∈ maslovPiece M e, minusDifferential a b w J c = 0 ∧
      c ∉ LinearMap.range (minusDifferential a b w J)} 0 :=
  ⟨h.2.2.1, fun e ⟨c, hc, h0, hn⟩ => not_lt.1 fun he => hn (h.2.2.2.1 e he c hc h0)⟩

variable (hjoin : ∀ x y : ↥(torus a ∩ torus b),
  ∃ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
    (nw nz : Fin k → ℤ), IsMaslovIndex a b φ μ ∧ (∀ i, IsClassMultiplicity a b (w i) φ (nw i)) ∧
      ∀ i, IsClassMultiplicity a b (z i) φ (nz i))

include hjoin in
/-- **Relative gradings differ by constants** when any two generators are joined by a class. -/
theorem exists_eq_add (h : IsRelativeGrading a b w z comp M A)
    (h' : IsRelativeGrading a b w z comp M' A') :
    ∃ (m : ℤ) (v : Fin r → ℚ), (M' = fun x => M x + m) ∧ A' = fun x => A x + v := by
  rcases isEmpty_or_nonempty ↥(torus a ∩ torus b) with hG | ⟨⟨y⟩⟩
  · exact ⟨0, 0, funext fun x => hG.elim x, funext fun x => hG.elim x⟩
  · refine ⟨M' y - M y, A' y - A y, funext fun x => ?_, funext fun x => funext fun j => ?_⟩ <;>
      obtain ⟨φ, μ, nw, nz, hμ, hw, hz⟩ := hjoin x y
    · have h1 := (h x y φ μ nw nz hμ hw hz).1
      have h2 := (h' x y φ μ nw nz hμ hw hz).1
      omega
    · have h1 := (h x y φ μ nw nz hμ hw hz).2 j
      have h2 := (h' x y φ μ nw nz hμ hw hz).2 j
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith

include hjoin in
/-- **The normalised gradings are unique** when any two generators are joined by a class and the hat
homology is not zero. -/
theorem eq_of_isGrading [Finite ↥(torus a ∩ torus b)] (h : IsGrading a b w z J comp M A)
    (h' : IsGrading a b w z J comp M' A')
    (hne : ∃ e s, Module.finrank (ZMod 2)
      (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e s) ≠ 0) :
    M' = M ∧ A' = A := by
  obtain ⟨m, v, rfl, rfl⟩ := exists_eq_add hjoin (isRelativeGrading_of_isGrading h)
    (isRelativeGrading_of_isGrading h')
  obtain rfl := eq_zero_of_top_class (isGreatest_of_isGrading h) (isGreatest_of_isGrading h')
  simp only [add_zero] at h'
  obtain rfl := eq_zero_of_forall_finsum_finrank_eq (G := ↥(torus a ∩ torus b)) h.2.2.2.2
    h'.2.2.2.2 hne
  exact ⟨funext fun x => add_zero _, funext fun x => add_zero _⟩

end ComparisonTheorems.LinkGrading
