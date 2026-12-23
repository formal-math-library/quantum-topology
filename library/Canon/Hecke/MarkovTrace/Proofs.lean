import Canon.Hecke.MarkovTrace.Statements
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.OcneanuTrace

/-!
# Existence and uniqueness of Markov traces on the tower of Hecke algebras: proof

The Markov trace with the value `η` on the first idempotent generator is the limit of Ocneanu's
family of traces on the stages of the tower, taken with the parameter `z = q - η * (1 + q)` for
the generators; it is unique because that family is.
-/

namespace HeckeAlgebraB

/-- Proof of `HeckeAlgebraB.existsUnique_isMarkovTrace`.

Route: the source cites Jones (Ann. of Math. 126, 1987), Theorem 5.1 (Ocneanu's trace on the
tower) and the argument for uniqueness given there: these are
`HeckeAlgebraB.exists_ocneanu_family` and `HeckeAlgebraB.ocneanu_family_unique`, used with
`z = q - η * (1 + q)`; both rest on the spanning half of the structure theorem for one step of the
tower (Jones 4.1 there): the coordinate map `HeckeAlgebraB.Induced.psi` of a stage into families
of elements of the previous stage, with `HeckeAlgebraB.Induced.Phi_psi`, which recovers every
element from its coordinates; existence also rests on the conditional expectation
`HeckeAlgebraB.Induced.eps`. Departure: these are proved over any commutative ring and for all
parameters through the action on `n + 2` copies of the previous stage rather than through reduced
words of the symmetric group. The passage from the generators `T i` to the idempotents `idem q i`
and to the inductive limit is `HeckeAlgebraB.exists_isMarkovTrace_of_family` for existence and
`HeckeAlgebraB.IsMarkovTrace.unique` for uniqueness. -/
theorem existsUnique_isMarkovTrace_proved (q : ℂ) (hq : 1 + q ≠ 0) (η : ℂ) :
    ∃! Tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTrace q Tr ∧
        Tr (DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) 2
          (idem q 0)) = η := by
  obtain ⟨tr, h1, hincl, htr, hM⟩ := exists_ocneanu_family (q - 1) q (q - η * (1 + q))
  obtain ⟨Tr, hTr, hval⟩ := exists_isMarkovTrace_of_family q η hq tr h1 hincl htr fun n x => by
    have h := hM n x 1
    rwa [map_one, mul_one, mul_one] at h
  exact ⟨Tr, ⟨hTr, hval⟩, fun Tr' h' => h'.1.unique hq hTr (h'.2.trans hval.symm)⟩

end HeckeAlgebraB
