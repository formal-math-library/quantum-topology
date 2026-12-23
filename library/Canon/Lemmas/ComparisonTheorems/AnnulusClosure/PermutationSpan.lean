import Canon.Homfly.AnnulusClosure.PermutationBraid
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.PermutationWord
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.SkeinOfHecke
import Canon.Lemmas.StandardForms.JimboHecke.StandardBasis

/-!
# Closures of positive permutation braids

The Hecke algebra is spanned by the products of generators along reduced words, so the closures of
the positive permutation braids span the closures of all braids.

## Main results

* `ComparisonTheorems.AnnulusClosure.closureSpan_eq_span_permutationBraid`: the statement above.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Homfly Homfly.Annulus Garside.Perm

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The map of the Hecke algebra to the skein algebra takes the products along reduced words to the
classes of the positive permutation braids. -/
theorem ofHecke_permBraid {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    SkeinAlgebra.ofHecke x z (m + 1) (permBraid (m := m)
        (fun i => (HeckeAlgebraB.T ((x : R) * z) ((x : R) ^ 2) i :
          HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) (m + 1))) π) =
      SkeinAlgebra.ofBraid _ z (Hecke.positivePermBraid π) := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm (StandardForms.JimboHecke.braidRel_T _ _) hw, Hecke.positivePermBraid,
    permBraid_wordPerm (Braid.braidRel_σ m) hw, map_list_prod, map_list_prod, List.map_map,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ =>
    SkeinAlgebra.ofHecke_T (n := m + 1) x z i)

/-- **Positive permutation braids span.**  The closures of all braids on `n` strands are
combinations of closures of positive permutation braids. -/
theorem closureSpan_eq_span_permutationBraid (n : ℕ) :
    closureSpan x v z n = Submodule.span R (Set.range fun π : Equiv.Perm (Fin n) =>
      braidClosure x v z (positivePermutationBraid π)) := by
  have hperm : (Set.range fun π : Equiv.Perm (Fin n) =>
      braidClosure x v z (positivePermutationBraid π)) =
      Set.range fun π : Equiv.Perm (Fin n) => braidClosure x v z (Hecke.positivePermBraid π) := by
    rw [← (Equiv.inv (Equiv.Perm (Fin n))).surjective.range_comp fun π =>
      braidClosure x v z (Hecke.positivePermBraid π)]
    exact congrArg Set.range (funext fun π =>
      congrArg (braidClosure x v z) (artinEquiv_permBraid π))
  rw [hperm]
  rcases n with _ | m
  · have h0 := Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    refine congrArg (Submodule.span R) (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨β, rfl⟩
      exact ⟨1, congrArg _ (Subsingleton.elim _ _)⟩
    · rintro _ ⟨π, rfl⟩
      exact ⟨_, rfl⟩
  · rw [← range_closure, LinearMap.range_eq_map, ← LinearMap.range_eq_top
        (f := (SkeinAlgebra.ofHecke x z (m + 1)).toLinearMap) |>.2
        (SkeinAlgebra.ofHecke_surjective x z (m + 1)), LinearMap.range_eq_map,
      ← StandardForms.JimboHecke.span_permBraid_T, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    refine congrArg (fun s => Submodule.span R (Set.range s)) (funext fun π => ?_)
    exact (congrArg _ (ofHecke_permBraid x z π)).trans (closure_ofBraid x v z _ _)

end ComparisonTheorems.AnnulusClosure
