/-
The curves in affine space are its irreducible closed subsets of dimension one.
-/
import Canon.AlgebraicSet.Curve
import Canon.Lemmas.AlgebraicSet.Line

/-!
# Curves in affine space

A curve in an algebraic set is closed, irreducible and of dimension one, and its coordinate ring
makes it an affine variety.  In an affine space with the polynomial functions the last condition
holds for every closed subset.

## Main results

* `AlgebraicSet.exists_curve_affineSpace_iff`
-/

open MvPolynomial Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {σ : Type*}

/-- The value of a polynomial function. -/
theorem aeval_coordinates_apply (p : MvPolynomial σ k) (x : σ → k) :
    aeval (R := k) (fun i (x : σ → k) => x i) p x = eval x p :=
  DFunLike.congr_fun (comp_aeval (fun i (x : σ → k) => x i) (Pi.evalAlgHom k (fun _ => k) x)) p

/-- For the polynomial functions the topology is the Zariski topology of affine space. -/
theorem zariskiTopology_range_aeval :
    zariskiTopology (aeval (R := k) fun i (x : σ → k) => x i).range =
      AffineVariety.zariskiTopology k σ := by
  refine TopologicalSpace.ext_iff_isClosed.2 fun Z => ?_
  rw [isClosed_iff, AffineVariety.isClosed_iff_isAlgebraicSet]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨{p | ∃ f ∈ S, aeval (fun i (x : σ → k) => x i) p = (f : (σ → k) → k)}, ?_⟩
    ext x
    refine ⟨fun h p ⟨f, hf, hp⟩ => ?_, fun h f hf => ?_⟩
    · rw [← aeval_coordinates_apply, hp]
      exact h f hf
    · obtain ⟨p, hp⟩ := f.2
      rw [← hp]
      exact (aeval_coordinates_apply p x).trans (h p ⟨f, hf, hp⟩)
  · rintro ⟨S, rfl⟩
    refine ⟨{f | ∃ p ∈ S, aeval (fun i (x : σ → k) => x i) p = (f : (σ → k) → k)}, ?_⟩
    ext x
    refine ⟨fun h f ⟨p, hp, hf⟩ => ?_, fun h p hp => ?_⟩
    · rw [← hf, aeval_coordinates_apply]
      exact h p hp
    · rw [← aeval_coordinates_apply]
      exact h ⟨_, p, rfl⟩ ⟨p, hp, rfl⟩

attribute [local instance] AffineVariety.zariskiTopology in
/-- **The curves in affine space** over an algebraically closed field, with the polynomial
functions, are the irreducible Zariski closed subsets of dimension one. -/
theorem exists_curve_affineSpace_iff [IsAlgClosed k] [Finite σ] (Z : Set (σ → k)) :
    (∃ C : Curve (@aeval k _ σ _ _ _ fun i (x : σ → k) => x i).range, C.carrier = Z) ↔
      IsClosed Z ∧ IsIrreducible Z ∧ topologicalKrullDim Z = 1 := by
  set f := aeval (R := k) fun i (x : σ → k) => x i with hf
  have : Algebra.FiniteType k f.range :=
    .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  rw [← zariskiTopology_range_aeval]
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.isClosed, C.isIrreducible, C.dim_eq_one⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨Z, h1, h3, h2, finiteType_quotient _ _, existsUnique_eval_of_isClosed _
      (fun x y h => funext fun i => ?_) (fun φ => ?_) h1⟩, rfl⟩
    · simpa [hf] using h (f.rangeRestrict (X i))
    · refine ⟨fun i => φ (f.rangeRestrict (X i)), fun g => ?_⟩
      obtain ⟨p, rfl⟩ := f.rangeRestrict_surjective g
      have h4 : φ.comp f.rangeRestrict = aeval fun i => φ (f.rangeRestrict (X i)) :=
        algHom_ext fun i => by simp
      exact (DFunLike.congr_fun h4 p).trans (aeval_coordinates_apply p _).symm

end AlgebraicSet
