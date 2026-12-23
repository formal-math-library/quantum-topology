import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.Lemmas.StatementNotions.EtaleCohomology.DirectImageExt

/-!
# Vanishing of derived functors from extensions

Let `L ⊣ F` be an adjunction of abelian categories, such as inverse and direct image. The derived
functors of `F` vanish at `M` in the degrees after `d` if the extensions of `M` by the objects `L T`
vanish there locally.
-/

open CategoryTheory Limits DerivedCategory ComplementaryLemmas.CohomologicalFunctor

namespace StatementNotions.EtaleCohomology

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [HasExt D] [EnoughInjectives D] {L : C ⥤ D} {F : D ⥤ C} [F.Additive]
  [PreservesFiniteLimits F] {G : ObjectProperty C} {d n : ℕ} {M : D}

/-- The derived functors of a right adjoint vanish in the degrees after `d` if the extensions by the
values of the left adjoint vanish there locally. -/
theorem IsPushAcyclic.isZero_derivedFunctor (h : IsPushAcyclic L G d M) (adj : L ⊣ F)
    (hG : G.IsSeparating) (hn : d < n) : IsZero ((derivedFunctor F n).obj M) := by
  induction n generalizing M d with
  | zero => exact absurd hn (Nat.not_lt_zero d)
  | succ n ih =>
    let I : InjectivePresentation M := Classical.arbitrary _
    have : Injective I.J := I.injective
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have hT := derivedTriangle_distinguished F hS
    have h₁ := HomologySequence.exact₁ _ hT n (n + 1 : ℕ) rfl
    refine h₁.isZero_of_both_zeros ?_ ((F.isZero_homology_of_injective S.X₂
      (j := (n + 1 : ℕ)) (by omega)).eq_of_tgt _ _)
    obtain rfl | hn' := Nat.eq_zero_or_pos n
    · obtain rfl : d = 0 := by omega
      have : Epi (F.map S.g) := h.epi_map adj hG hS
      have : Epi ((derivedFunctor F 0).map S.g) := by
        rw [← NatIso.naturality_2 (derivedFunctorZeroIso F) S.g]
        infer_instance
      exact (HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 (0 + 1 : ℕ) rfl).1 this
    · exact (ih (h.of_shortExact hS (e := d - 1) (by omega)) (by omega)).eq_of_src _ _

end StatementNotions.EtaleCohomology
