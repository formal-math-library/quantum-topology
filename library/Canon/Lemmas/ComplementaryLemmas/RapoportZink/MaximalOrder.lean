import Mathlib.Algebra.Algebra.Subalgebra.Prod
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Commutative maximal orders

An integrally closed domain `O` is a maximal order of its field of fractions `K`, and `O × O` is one
of `K × K`.
-/

namespace ComplementaryLemmas.MaximalOrder

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K]

/-- The image of `O` in `K` is an `O`-lattice. -/
theorem isLattice_bot : (Subalgebra.toSubmodule (⊥ : Subalgebra O K)).IsLattice K where
  fg := by
    rw [Algebra.toSubmodule_bot, Submodule.one_eq_span]
    exact Submodule.fg_span_singleton 1
  span_eq_top := eq_top_iff.2 fun x _ => by
    rw [← mul_one x, ← smul_eq_mul]
    exact Submodule.smul_mem _ x (Submodule.subset_span (one_mem (⊥ : Subalgebra O K)))

/-- If `O` is integrally closed with field of fractions `K`, its image is a maximal order of `K`. -/
theorem maximal_bot [IsIntegrallyClosed O] [IsFractionRing O K] :
    Maximal (fun O' : Subalgebra O K => (Subalgebra.toSubmodule O').IsLattice K) ⊥ :=
  ⟨isLattice_bot, fun O' h _ x hx => Algebra.mem_bot.2
    (IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.of_mem_of_fg O' h.fg x hx))⟩

/-- The image of `O × O` in `K × K` is an `O`-lattice. -/
theorem isLattice_prod_bot :
    (Subalgebra.toSubmodule ((⊥ : Subalgebra O K).prod (⊥ : Subalgebra O K))).IsLattice K where
  fg := Submodule.FG.prod (isLattice_bot (K := K)).fg (isLattice_bot (K := K)).fg
  span_eq_top := eq_top_iff.2 fun x _ => by
    have h1 : ((1, 0) : K × K) ∈ (⊥ : Subalgebra O K).prod (⊥ : Subalgebra O K) :=
      ⟨one_mem _, zero_mem _⟩
    have h2 : ((0, 1) : K × K) ∈ (⊥ : Subalgebra O K).prod (⊥ : Subalgebra O K) :=
      ⟨zero_mem _, one_mem _⟩
    rw [show x = x.1 • ((1, 0) : K × K) + x.2 • ((0, 1) : K × K) from
      Prod.ext (by simp) (by simp)]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- If `O` is integrally closed with field of fractions `K`, then `O × O` is a maximal order of
`K × K`. -/
theorem maximal_prod_bot [IsIntegrallyClosed O] [IsFractionRing O K] :
    Maximal (fun O' : Subalgebra O (K × K) => (Subalgebra.toSubmodule O').IsLattice K)
      ((⊥ : Subalgebra O K).prod (⊥ : Subalgebra O K)) := by
  refine ⟨isLattice_prod_bot, fun O' h _ x hx => ?_⟩
  have hi : IsIntegral O x := IsIntegral.of_mem_of_fg O' h.fg x hx
  exact ⟨Algebra.mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 (hi.map (AlgHom.fst O K K))),
    Algebra.mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 (hi.map (AlgHom.snd O K K)))⟩

end ComplementaryLemmas.MaximalOrder
