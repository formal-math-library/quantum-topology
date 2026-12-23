import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleIndependent
import Canon.QuantumGroup.HernandezLeclerc.MonoidalCategorification
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Positivity from a monoidal categorification

A cluster algebra with a monoidal categorification by modules of a quantum affine algebra has
linearly independent cluster monomials, and the coefficients of the expansions of its cluster
variables in a cluster are not negative: both are read off the composition factors of modules.

## Main statements

* `Checks.MonoidalCategorification.linearIndependent_clusterMonomials`: independence.
* `Checks.MonoidalCategorification.coeff_nonneg`: positivity.
-/

noncomputable section

namespace Checks.MonoidalCategorification

open QuantumGroup QuantumGroup.QuantumAffine Cluster SkewSymmetrizableSeed Module

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The classes of the simple modules. -/
def simpleClasses : Set (RepGroup C q) :=
  {x | ∃ S : TypeOneModule C q, IsSimpleModule (QuantumAffine C q) S ∧ RepGroup.of C q S = x}

/-- The class of a module is a sum of classes of simple modules, its composition factors. -/
theorem of_mem_closure (hq : ¬ IsOfFinOrder q) (M : TypeOneModule C q) :
    RepGroup.of C q M ∈ AddSubmonoid.closure (simpleClasses C q) := by
  induction hn : finrank ℂ M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    rcases subsingleton_or_nontrivial M with h | h
    · rw [RepGroup.of_eq_zero M]
      exact zero_mem _
    have : IsArtinian (QuantumAffine C q) M := isArtinian_of_tower ℂ inferInstance
    obtain ⟨W, hW⟩ := IsAtomic.exists_atom (Submodule (QuantumAffine C q) M)
    rw [RepGroup.of_eq_add (N := M.ofSubmodule hq W) (P := M.ofQuotient W) W.subtype W.mkQ
      W.subtype_injective W.mkQ_surjective (LinearMap.exact_subtype_mkQ W)]
    refine add_mem (AddSubmonoid.subset_closure
      ⟨M.ofSubmodule hq W, isSimpleModule_iff_isAtom.2 hW, rfl⟩) (ih _ ?_ _ rfl)
    have h1 : 0 < finrank ℂ (W.restrictScalars ℂ) := Nat.pos_of_ne_zero fun h0 =>
      hW.1 ((Submodule.restrictScalars_eq_bot_iff ℂ _ _).1 (Submodule.finrank_eq_zero.1 h0))
    have h2 := Submodule.finrank_quotient_add_finrank (W.restrictScalars ℂ)
    have h3 := (Submodule.Quotient.restrictScalarsEquiv ℂ W).finrank_eq
    change finrank ℂ (M ⧸ W) < n
    omega

variable [Fintype I] [DecidableEq I] {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}
  {p : TypeOneModule C q → Prop} {S : (Fin m → F) × Matrix (Fin m) ex ℤ}
  {Φ : clusterSubring S →+ RepGroup C q}

/-- The classes of the simple modules are linearly independent. -/
theorem linearIndependent_simpleClasses (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    LinearIndependent ℤ ((↑) : simpleClasses C q → RepGroup C q) := by
  choose V hV hV' using fun x : simpleClasses C q => x.2
  simpa only [hV'] using linearIndependent_of_simple hC hq V hV fun x y h =>
    Subtype.ext ((hV' x).symm.trans (h.trans (hV' y)))

/-- A cluster monomial lies in the cluster algebra. -/
theorem mem_clusterSubring {z : F} (hz : z ∈ clusterMonomials S) : z ∈ clusterSubring S := by
  obtain ⟨T, hT, a, rfl⟩ := hz
  exact prod_mem fun i _ =>
    pow_mem (Subring.subset_closure (s := clusterVariables S) ⟨T, hT, i, rfl⟩) _

/-- A monoidal categorification takes a cluster monomial to the class of a simple module of the
category. -/
theorem exists_of_eq (h : IsMonoidalCategorification C q p S Φ) {z : F}
    (hz : z ∈ clusterMonomials S) :
    ∃ V, p V ∧ IsSimpleModule (QuantumAffine C q) V ∧
      RepGroup.of C q V = Φ ⟨z, mem_clusterSubring hz⟩ := by
  obtain ⟨V, hV, e⟩ := h.2.1.le ⟨⟨z, mem_clusterSubring hz⟩, hz, rfl⟩
  exact ⟨V, hV.1, hV.2.1, e⟩

/-- **The cluster monomials are linearly independent** if the cluster algebra has a monoidal
categorification. -/
theorem linearIndependent_clusterMonomials (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : IsMonoidalCategorification C q p S Φ) :
    LinearIndependent ℤ ((↑) : clusterMonomials S → F) := by
  let j (z : clusterMonomials S) : clusterSubring S := ⟨z, mem_clusterSubring z.2⟩
  have hj : Function.Injective j := fun z w e => Subtype.ext (Subtype.mk.inj e)
  have := (linearIndependent_simpleClasses hC hq).comp (fun z : clusterMonomials S =>
    ⟨Φ (j z), let ⟨V, _, hV, e⟩ := exists_of_eq h z.2; ⟨V, hV, e⟩⟩)
    fun z w e => hj (h.1.1 (congrArg Subtype.val e))
  exact (LinearIndependent.of_comp Φ.toIntLinearMap this).map'
    (clusterSubring S).subtype.toAddMonoidHom.toIntLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)

/-- **Positivity.**  Let a cluster algebra have a monoidal categorification.  If a cluster variable
`z` is expanded in a cluster `x` as `N (x₁, …, xₘ) / (x₁ ^ d₁ ⋯ xₘ ^ dₘ)` with a polynomial `N`,
then no coefficient of `N` is negative. -/
theorem coeff_nonneg (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : IsMonoidalCategorification C q p S Φ) {T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (hT : LabelledReachable S T) (hx : AlgebraicIndependent ℤ T.1) {z : F}
    (hz : z ∈ clusterVariables S) (N : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ)
    (e : z * ∏ i, T.1 i ^ d i = MvPolynomial.aeval T.1 N) (a : Fin m →₀ ℕ) :
    0 ≤ N.coeff a := by
  -- the monomials in the cluster and the simple modules that they stand for
  let u (b : Fin m →₀ ℕ) : clusterSubring S :=
    ⟨∏ i, T.1 i ^ b i, mem_clusterSubring ⟨T, hT, b, rfl⟩⟩
  let s (b : Fin m →₀ ℕ) : simpleClasses C q :=
    ⟨Φ (u b), let ⟨V, _, hV, e⟩ := exists_of_eq h ⟨T, hT, b, rfl⟩; ⟨V, hV, e⟩⟩
  have hs : Function.Injective s := by
    intro b c hbc
    have h1 : ∏ i, T.1 i ^ b i = ∏ i, T.1 i ^ c i :=
      Subtype.mk.inj (h.1.1 (congrArg Subtype.val hbc))
    refine MvPolynomial.monomial_left_injective (one_ne_zero (α := ℤ)) (hx ?_)
    simpa [MvPolynomial.aeval_monomial, Finsupp.prod_fintype] using h1
  -- the left-hand side stands for a module
  obtain ⟨V, hV, eV⟩ := h.2.2.le ⟨⟨z, Subring.subset_closure hz⟩, hz, rfl⟩
  obtain ⟨W, hW, -, eW⟩ := exists_of_eq h ⟨T, hT, d, rfl⟩
  obtain ⟨P, hP, -⟩ := h.1.2.2.2.1 V W hV.1 hW
  have eP := h.1.2.2.2.2 _ _ V W P hV.1 hW hP eV.symm eW.symm
  have eN : (⟨z, Subring.subset_closure hz⟩ * u (Finsupp.equivFunOnFinite.symm d) :
      clusterSubring S) = ∑ b ∈ N.support, N.coeff b • u b := by
    refine Subtype.ext (e.trans ?_)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [u]
  -- the coefficients count its composition factors
  obtain ⟨g, hg, eg⟩ : ∃ g : simpleClasses C q →₀ ℤ, 0 ≤ g ∧
      Finsupp.linearCombination ℤ (↑) g = RepGroup.of C q P := by
    refine AddSubmonoid.closure_induction
      (fun x hx => ⟨Finsupp.single ⟨x, hx⟩ 1, by simp, by simp⟩) ⟨0, le_rfl, map_zero _⟩ ?_
      (of_mem_closure hq P)
    rintro x y - - ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_nonneg hf hg, map_add _ _ _⟩
  have hfg : ∑ b ∈ N.support, Finsupp.single (s b) (N.coeff b) = g := by
    refine linearIndependent_simpleClasses hC hq ?_
    rw [eg, ← eP]
    refine Eq.trans ?_ (congrArg Φ eN).symm
    simp [s, -zsmul_eq_mul]
  have := hg (s a)
  simp_rw [← hfg, Finsupp.finsetSum_apply, Finsupp.single_apply_left hs] at this
  by_cases h0 : N.coeff a = 0
  · exact h0.ge
  · simpa [Finsupp.single_apply, h0] using this

end Checks.MonoidalCategorification
