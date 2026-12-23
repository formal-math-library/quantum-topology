/-
Signed counts of intersections as intersection numbers.
-/
import Canon.Lemmas.EmbeddedContact.ComplexOrientation
import Canon.Lemmas.EmbeddedContact.Intersection.Pushed
import Canon.Lemmas.EmbeddedContact.Intersection.Sign

/-!
# Signed counts of intersections

The signed count of transverse intersections of two punctured surfaces in the symplectisation is
the intersection number of two oriented surfaces in an oriented four-manifold.

## Main definitions

* `EmbeddedContact.IsCount α f g q`: the surfaces `f` and `g` have `q` intersections.

## Main results

* `EmbeddedContact.IsCount.transverse`: the surfaces are transverse.
* `EmbeddedContact.IsCount.eq_intersectionNumber`: the count is the intersection number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The surfaces `f` and `g` meet in finitely many points, all transverse, and the signs add up to
`q`. -/
def IsCount (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {u v : Parametrisation M}
    (f : u.Domain → ℝ × M) (g : v.Domain → ℝ × M) (q : ℤ) : Prop :=
  ∃ S : Finset (u.Domain × v.Domain),
    (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | f r.1 = g r.2} ∧
    (∀ r ∈ S, intersectionSign α f g r.1 r.2 ≠ 0) ∧ ∑ r ∈ S, intersectionSign α f g r.1 r.2 = q

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {u v : Parametrisation M} [T2Space u.Domain] [T2Space v.Domain]
  {f : u.Domain → ℝ × M} {g : v.Domain → ℝ × M} {q : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- On the punctured surface the differential is that on the closed one. -/
theorem pairDeriv_restrict (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (z : u.surface) (h : ℂ) :
    pairDeriv (fun z : u.surface => f z) z h = pairDeriv f (z : u.Domain) h := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z :=
    (hf.contMDiffAt (u.surface.isOpen.mem_nhds z.2)).mdifferentiableAt (by simp)
  rw [pairDeriv_eq_mfderiv ((contMDiff_restrict hf).mdifferentiableAt (by simp)),
    pairDeriv_eq_mfderiv h1]
  have h2 := mfderiv_comp z h1 ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : u.surface → u.Domain) z)
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  exact DFunLike.congr_fun h2 h

variable [IsManifold 𝓘(ℂ) ω u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

/-- The sign of an intersection as one of oriented surfaces in an oriented four-manifold. -/
theorem intersectionSign_restrict (hα : Manifold3.IsContactForm o α)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior) {z : u.surface} {w : v.surface}
    (h : f z = g w) : intersectionSign α f g z w =
      Manifold.intersectionSign (complexOrientation u.surface) (complexOrientation v.surface)
        (productOrientation o) (fun z => f z) (fun w => g w) z w := by
  rw [← intersectionSign_eq hα (complexOrientation_toFun z) (complexOrientation_toFun w)
    ((contMDiff_restrict hf).mdifferentiableAt (by simp))
    ((contMDiff_restrict hg).mdifferentiableAt (by simp)) h]
  simp only [intersectionSign, pairDeriv_restrict hf, pairDeriv_restrict hg]

/-- Surfaces whose intersections are all transverse. -/
theorem IsCount.transverse (h : IsCount α f g q) (hα : Manifold3.IsContactForm o α)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior) :
    Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w : v.surface => g w)
      fun z : u.surface => f z := by
  obtain ⟨S, hS, hS0, -⟩ := h
  intro w z he
  refine (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero
    (complexOrientation v.surface) (complexOrientation u.surface) (productOrientation o)
    (by simp) he).2 ?_
  rw [Manifold.intersectionSign_swap]
  have hzw : ((z : u.Domain), (w : v.Domain)) ∈ S := by
    rw [← Finset.mem_coe, hS]
    exact ⟨⟨z.2, w.2⟩, he.symm⟩
  have h := hS0 _ hzw
  rw [intersectionSign_restrict hα hf hg he.symm] at h
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h

/-- The count of intersections is the intersection number. -/
theorem IsCount.eq_intersectionNumber (h : IsCount α f g q) (hα : Manifold3.IsContactForm o α)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior) :
    q = Manifold.intersectionNumber (complexOrientation v.surface) (complexOrientation u.surface)
      (productOrientation o) (fun w : v.surface => g w) fun z : u.surface => f z := by
  obtain ⟨S, hS, hS0, rfl⟩ := h
  have hinj : Function.Injective (Prod.map Subtype.val Subtype.val :
      u.surface × v.surface → u.Domain × v.Domain) :=
    Subtype.val_injective.prodMap Subtype.val_injective
  have hmem : ∀ r, r ∈ S ↔ r ∈ u.interior ×ˢ v.interior ∧ f r.1 = g r.2 := fun r => by
    rw [← Finset.mem_coe, hS]
    rfl
  rw [Manifold.intersectionNumber_swap (complexOrientation u.surface),
    show (-1 : ℤ) ^ (finrank ℝ ℂ * finrank ℝ ℂ) = 1 by simp, one_mul,
    Manifold.intersectionNumber_eq_sum _ _ _ _ _ (S.preimage _ hinj.injOn)]
  · rw [← Finset.sum_preimage _ S hinj.injOn fun r => intersectionSign α f g r.1 r.2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      exact intersectionSign_restrict hα hf hg ((hmem _).1 (Finset.mem_preimage.1 hp)).2
    · rintro ⟨a, b⟩ hr hn
      exact absurd ⟨(⟨a, ((hmem _).1 hr).1.1⟩, ⟨b, ((hmem _).1 hr).1.2⟩), rfl⟩ hn
  · intro p hp
    refine Manifold.intersectionSign_of_ne fun he => hp (Finset.mem_preimage.2 ((hmem _).2 ?_))
    exact ⟨⟨p.1.2, p.2.2⟩, he⟩

end EmbeddedContact
