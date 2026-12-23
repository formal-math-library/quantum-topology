import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Charts of the projective toric variety of a graded semigroup

Let `S` be a semigroup of lattice points `(m, n)` of heights `n`.  The projective spectrum of its
semigroup algebra has one open chart for every point `(e, 1)` of `S`.

## Main results

* `exists_away_ringEquiv_of_addMonoidHom`: the functions on the chart of an element `e` of degree
  one are the semigroup algebra of the quotient of `S` by `e`.
-/

namespace ComplementaryLemmas.Toric

open AddMonoidAlgebra HomogeneousLocalization

variable {k : Type*} [CommRing k]

/-- **The chart of an element of degree one**: let `σ` be a homomorphism from `S` onto `N` that
kills `e` and is injective on the elements of every degree.  Then the functions on the chart of `e`
are the semigroup algebra of `N`. -/
theorem exists_away_ringEquiv_of_addMonoidHom {S N : Type*} [AddCommMonoid S] [AddCommMonoid N]
    (deg : S →+ ℕ) (σ : S →+ N) {e : S} (he : single e (1 : k) ∈ gradeBy k deg 1) (hσe : σ e = 0)
    (hinj : ∀ s t, deg s = deg t → σ s = σ t → s = t) (hsurj : Function.Surjective σ) :
    ∃ φ : Away (gradeBy k deg) (single e (1 : k)) ≃+* AddMonoidAlgebra k N,
      ∀ n a (ha : a ∈ gradeBy k deg (n • 1)),
        φ (Away.mk _ he n a ha) = mapDomainRingHom k σ a := by
  have hΨ : mapDomainRingHom k σ (single e (1 : k)) = 1 := by
    rw [one_def, ← hσe]
    exact mapDomain_single
  let Θ : Away (gradeBy k deg) (single e (1 : k)) →+* AddMonoidAlgebra k N :=
    (IsLocalization.Away.lift (single e (1 : k)) (g := mapDomainRingHom k σ)
      (by rw [hΨ]; exact isUnit_one)).comp (algebraMap _ (Localization.Away (single e (1 : k))))
  have hΘ : ∀ n a (ha : a ∈ gradeBy k deg (n • 1)),
      Θ (Away.mk _ he n a ha) = mapDomainRingHom k σ a := fun n a ha => by
    change IsLocalization.lift _ (Localization.mk a _) = _
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, map_pow, hΨ, one_pow, one_mul]
  refine ⟨RingEquiv.ofBijective Θ ⟨?_, fun b => ?_⟩, hΘ⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ he z
    rw [hΘ] at hz
    have ha0 : a = 0 := by
      ext s
      by_contra hs
      have hsupp : ∀ t ∈ a.coeff.support, deg t = n • 1 := ha
      have h1 := Finsupp.mapDomain_apply' (a.coeff.support : Set S) (f := σ) a.coeff subset_rfl
        (fun t ht t' ht' h => hinj t t' ((hsupp t ht).trans (hsupp t' ht').symm) h)
        (Finsupp.mem_support_iff.2 hs)
      exact hs (h1.symm.trans (congrArg (fun b => b.coeff (σ s)) hz))
    subst ha0
    exact mk_eq_zero_of_num _ rfl
  · induction b using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
    | single u c =>
      obtain ⟨s, rfl⟩ := hsurj u
      exact ⟨_, (hΘ (deg s) (single s c) (by
        rw [smul_eq_mul, mul_one]
        exact single_mem_gradeBy deg s c)).trans mapDomain_single⟩

end ComplementaryLemmas.Toric
