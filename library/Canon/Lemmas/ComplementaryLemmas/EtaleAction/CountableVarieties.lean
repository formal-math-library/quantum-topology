import Canon.Lemmas.ComplementaryLemmas.EtaleAction.ProjectiveVarieties
import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# Projective varieties over a countable field

Over a countable field there are only countably many projective varieties up to isomorphism: a
closed subscheme of `ℙ^N` is given by its ideals on the standard charts, and these are ideals of
countable noetherian rings.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

universe u

noncomputable section

namespace ComplementaryLemmas.CountableVarieties

/-- A countable noetherian ring has only countably many ideals. -/
theorem countable_ideal (R : Type*) [CommRing R] [Countable R] [IsNoetherianRing R] :
    Countable (Ideal R) :=
  Function.Surjective.countable (f := fun s : Finset R => Ideal.span (s : Set R)) fun I =>
    IsNoetherian.noetherian I

variable (K : Type u) [Field K] (N : ℕ)

attribute [local instance] gradedAlgebra

/-- The constants of the polynomial ring are a noetherian ring. -/
theorem isNoetherianRing_zero : IsNoetherianRing (homogeneousSubmodule (Fin (N + 1)) K 0) :=
  isNoetherianRing_of_surjective K _ (algebraMap K _) (algebraMap_zero_surjective K N)

/-- The coordinate ring of a standard chart of `ℙ^N` is noetherian. -/
theorem isNoetherianRing_away (i : Fin (N + 1)) :
    IsNoetherianRing (Away (homogeneousSubmodule (Fin (N + 1)) K) (X i)) := by
  have := finiteType_zero K N
  have := isNoetherianRing_zero K N
  have := Away.finiteType (𝒜 := homogeneousSubmodule (Fin (N + 1)) K) (X i) 1 (isHomogeneous_X K i)
  exact Algebra.FiniteType.isNoetherianRing (homogeneousSubmodule (Fin (N + 1)) K 0) _

/-- The coordinate ring of a standard chart of `ℙ^N` over a countable field is countable. -/
theorem countable_away [Countable K] (i : Fin (N + 1)) :
    Countable (Away (homogeneousSubmodule (Fin (N + 1)) K) (X i)) := by
  have : Countable (MvPolynomial (Fin (N + 1)) K) :=
    Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max_lift.trans (by simp))
  have : Countable (Localization (Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) K))) :=
    (Localization.mkHom_surjective (S := Submonoid.powers (X i))).countable
  exact (HomogeneousLocalization.val_injective _).countable

/-- The variables generate the polynomial ring over the constants. -/
theorem adjoin_range_X_eq_top : Algebra.adjoin (homogeneousSubmodule (Fin (N + 1)) K 0)
    (Set.range (X (R := K) (σ := Fin (N + 1)))) = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨C a, isHomogeneous_C _ a⟩ : homogeneousSubmodule (Fin (N + 1)) K 0)
  | add p q hp hq => exact add_mem (hp Algebra.mem_top) (hq Algebra.mem_top)
  | mul_X p i hp => exact mul_mem (hp Algebra.mem_top) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The standard chart of `ℙ^N` where the `i`-th coordinate does not vanish. -/
def chart (i : Fin (N + 1)) : (Proj (homogeneousSubmodule (Fin (N + 1)) K)).affineOpens :=
  ⟨Proj.basicOpen _ (X i), Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X K i) one_pos⟩

/-- Over a countable field the coordinate ring of a standard chart of `ℙ^N` has only countably many
ideals. -/
theorem countable_ideal_chart [Countable K] (i : Fin (N + 1)) :
    Countable (Ideal Γ(Proj (homogeneousSubmodule (Fin (N + 1)) K), (chart K N i).1)) := by
  have := isNoetherianRing_away K N i
  have := countable_away K N i
  let e := (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (N + 1)) K) (X i)
    (isHomogeneous_X K i) one_pos).commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Proj (homogeneousSubmodule (Fin (N + 1)) K), (chart K N i).1) :=
    isNoetherianRing_of_ringEquiv _ e
  have : Countable Γ(Proj (homogeneousSubmodule (Fin (N + 1)) K), (chart K N i).1) :=
    e.toEquiv.countable_iff.1 inferInstance
  exact countable_ideal _

/-- Over a countable field `ℙ^N` has only countably many closed subschemes. -/
theorem countable_idealSheafData [Countable K] :
    Countable (Proj (homogeneousSubmodule (Fin (N + 1)) K)).IdealSheafData := by
  have hU : ⨆ i, (chart K N i).1 = ⊤ := Proj.iSup_basicOpen_eq_top' _ X
    (fun i => ⟨1, isHomogeneous_X K i⟩) (adjoin_range_X_eq_top K N)
  have := countable_ideal_chart K N
  exact Function.Injective.countable (f := fun I i => I.ideal (chart K N i)) fun I J h =>
    Scheme.IdealSheafData.ext_of_iSup_eq_top _ hU (congrFun h)

/-- Over a countable field there are only countably many projective varieties up to isomorphism. -/
theorem exists_countable_projectiveVarieties [Countable K] :
    ∃ (X : ℕ → Scheme.{u}) (f : ∀ n, X n ⟶ Spec (.of K)), ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of K)),
      g.IsProjectiveVariety → ∃ (n : ℕ) (e : Y ≅ X n), e.hom ≫ f n = g := by
  have := countable_idealSheafData K
  obtain ⟨s, hs⟩ := exists_surjective_nat
    (Σ N : ℕ, (Proj (homogeneousSubmodule (Fin (N + 1)) K)).IdealSheafData)
  refine ⟨fun n => (s n).2.subscheme, fun n => (s n).2.subschemeι ≫ projectiveSpaceHom K (s n).1,
    fun Y g hg => ?_⟩
  obtain ⟨N, i, hi, rfl⟩ := hg.exists_isClosedImmersion
  obtain ⟨n, hn⟩ := hs ⟨N, i.ker⟩
  refine ⟨n, ?_⟩
  beta_reduce
  rw [hn]
  exact ⟨asIso i.toImage, i.toImage_imageι_assoc _⟩

end ComplementaryLemmas.CountableVarieties
