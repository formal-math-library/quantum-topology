/-
The automorphisms of the nilpotent quotients given by a homology cylinder.
-/
import Canon.HomologyCylinder.Johnson
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# The action of a homology cylinder on the nilpotent quotients

Both embeddings of a homology cylinder induce isomorphisms of the nilpotent quotients of the
fundamental groups (Stallings), so the cylinder gives an automorphism of each quotient of
`π = π₁(Σ, *)`.

## Main definitions

* `HomologyCylinder.nilpotentAut M n`: the automorphism `σ_n(M)` of `π ⧸ Γ_n π`.
-/

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The automorphism `σ_n(M) = (i₋)_n⁻¹ ∘ (i₊)_n` of `π ⧸ Γ_n π`, where `Γ_1 π = π` and `(i±)_n`
are the maps to `π₁(M, i₊(*)) ⧸ Γ_n` induced by the embeddings, both bijective by Stallings'
theorem.

See more: garoufalidis-levine-tree-level-invariants p.7
Convention: the indexing is the printed one, so Γ_n is Mathlib's index n - 1; meant for n ≥ 1, and at n = 0 the group is trivial too. -/
def nilpotentAut (n : ℕ) : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
    (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n - 1)) :=
  (MulEquiv.ofBijective (QuotientGroup.map _ _ M.piPlus
      (Group.lowerCentralSeries_le_comap _ (n - 1)))
      (M.bijective_piPlus_piMinus S.nonempty_freeGroupBasis.some.repr.symm
        S.subsingleton_homology_two (n - 1)).1).trans
    (MulEquiv.ofBijective (QuotientGroup.map _ _ M.piMinus
        (Group.lowerCentralSeries_le_comap _ (n - 1)))
      (M.bijective_piPlus_piMinus S.nonempty_freeGroupBasis.some.repr.symm
        S.subsingleton_homology_two (n - 1)).2).symm

/-- `(i₋)_n ∘ σ_n = (i₊)_n`. -/
theorem piMinus_nilpotentAut (n : ℕ) (x : FundamentalGroup S.carrier S.basepoint ⧸
    (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n - 1)) :
    (QuotientGroup.map _ _ M.piMinus
        (Group.lowerCentralSeries_le_comap _ (n - 1))) (M.nilpotentAut n x) =
      QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ (n - 1)) x :=
  (MulEquiv.ofBijective _ (M.bijective_piPlus_piMinus S.nonempty_freeGroupBasis.some.repr.symm
    S.subsingleton_homology_two (n - 1)).2).apply_symm_apply _

/-- `(i₊)_n ∘ σ_n⁻¹ = (i₋)_n`. -/
theorem piPlus_nilpotentAut_inv (n : ℕ) (x : FundamentalGroup S.carrier S.basepoint ⧸
    (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n - 1)) :
    (QuotientGroup.map _ _ M.piPlus
        (Group.lowerCentralSeries_le_comap _ (n - 1))) ((M.nilpotentAut n)⁻¹ x) =
      QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ (n - 1)) x := by
  rw [← M.piMinus_nilpotentAut n, MulAut.apply_inv_self]

/-- The equation determines the automorphism. -/
theorem nilpotentAut_eq {n : ℕ} {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n - 1))}
    (h : ∀ x, QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ (n - 1)) (σ x) =
      QuotientGroup.map _ _ M.piPlus
          (Group.lowerCentralSeries_le_comap _ (n - 1)) x) : M.nilpotentAut n = σ :=
  MulEquiv.ext fun x => (M.bijective_piPlus_piMinus S.nonempty_freeGroupBasis.some.repr.symm
    S.subsingleton_homology_two (n - 1)).2.1 ((M.piMinus_nilpotentAut n x).trans (h x).symm)

end HomologyCylinder

end
