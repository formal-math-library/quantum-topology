/-
The Frobenius–Perron dimension of a weakly group-theoretical fusion category.
-/
import Canon.Lemmas.GaloisPresentation.VectorSpaces
import Canon.Lemmas.FurtherNotions.UpperCentral.Chain
import Canon.Lemmas.TensorCat.MoritaEquivalence

/-!
# Weakly group-theoretical fusion categories have integral dimension

A weakly group-theoretical fusion category is Morita equivalent to a nilpotent one. Over an
algebraically closed field its Frobenius–Perron dimension is therefore a natural number
(`exists_natCast_FPdimCat`), as Remark 9.8.2 in the book of Etingof, Gelaki, Nikshych and Ostrik
says: a faithful grading multiplies the dimension by the order of the group, and the categories of
bimodules over an algebra have the dimension of the category.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.WeaklyGroupTheoretical

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The Frobenius–Perron dimension of a nilpotent fusion category is a natural number. -/
theorem exists_natCast_FPdimCat_of_isNilpotent {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [hF : IsFusion k D] (hD : IsNilpotent k D) :
    ∃ n : ℕ, FPdimCat k D = n := by
  have := hF.toIsSemisimple
  revert hF
  refine IsNilpotent.induction_of_isSemisimple (motive := fun D _ _ _ _ =>
    ∀ [IsFusion k D], ∃ n : ℕ, FPdimCat k D = n) ?_ ?_ hD
  · intro D _ _ _ _ hD _
    have : IsFusion k (FGModuleCat.{w} k) := hD.isFusion
    refine ⟨1, ?_⟩
    rw [FPdimCat_eq_of_isTensorEquivalent k hD, FrobeniusPerron.FPdimCat_fgModuleCat, Nat.cast_one]
  · intro D _ _ _ _ _ _ G _ γ hγ _ _ ih _
    have hfin : Finite G := γ.finite_of_isFusion k hγ
    let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
    have : Finite (Shrink.{0} G) := Finite.of_equiv G e.toEquiv
    have : IsFusion k (γ.component 1).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
    have : IsFusion k ((γ.relabel e).component 1).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k ((γ.relabel e).component 1)
    obtain ⟨n, hn⟩ := ih
    refine ⟨Nat.card (Shrink.{0} G) * n, ?_⟩
    rw [← (γ.relabel e).card_mul_FPdimCat_component_one k (γ.relabel_isFaithful e hγ),
      ← FPdimCat_eq_of_isTensorEquivalent k
        (γ.isTensorEquivalent_component_one_of_eq _ (γ.relabel_component_one e)), hn, Nat.cast_mul]

/-- The Frobenius–Perron dimension of a weakly group-theoretical fusion category over an
algebraically closed field is a natural number. -/
theorem exists_natCast_FPdimCat {C : Type (max u v)} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : IsWeaklyGroupTheoretical k C) :
    ∃ n : ℕ, FPdimCat k C = n := by
  obtain ⟨-, D, _, _, _, _, _, hD, hCD⟩ := h
  obtain ⟨n, hn⟩ := exists_natCast_FPdimCat_of_isNilpotent hD
  obtain ⟨_, _, _, _, _, B, -, -, _, hB⟩ :=
    isAlgebraDual_of_isMoritaEquivalent k (IsTensorEquivalent.refl k D) hCD.symm
  exact ⟨n, by rw [FPdimCat_eq_of_isTensorEquivalent k hB, BimodCatB.FPdimCat_eq, hn]⟩

end Checks.WeaklyGroupTheoretical
