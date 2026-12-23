import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.TopForm.DualityGenerator

/-!
# A linear map of forms into functions that is no differential operator

A linear functional on the functions of an open, read as a map into the constants, has no finite
order when a function is transcendental over the scalars. On an integral scheme such functionals
may be taken on all opens at once from one functional at the generic point, and in a chart they
give compatible linear maps from top forms to functions that are no differential operators.

## Main results

* `DerivedGeometry.not_isDifferentialOperatorLE_algebraMap_comp`
* `ClassicalLanglands.exists_formHom_not_mem`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Polynomial

namespace DerivedGeometry

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A map whose values are polynomials of degree at most `d` in an element transcendental over
the scalars, of degree exactly `d` at one, has no finite order. -/
theorem not_isDifferentialOperatorLE_of_aeval {x : A} (hx : Function.Injective (aeval (R := k) x))
    {n d : ℕ} (P : A →ₗ[k] A) (p : A → k[X]) (hP : ∀ b, P b = aeval x (p b))
    (hd : ∀ b, (p b).natDegree ≤ d) (h1 : (p 1).coeff d ≠ 0) :
    ¬ IsDifferentialOperatorLE A n P := by
  induction n generalizing d P p with
  | zero =>
    intro h
    have e : p x = X * p 1 := hx <| by
      rw [map_mul, aeval_X, ← hP, ← hP]
      simpa using h x 1
    refine h1 ?_
    rw [← coeff_X_mul, ← e]
    exact coeff_eq_zero_of_natDegree_lt ((hd x).trans_lt (Nat.lt_succ_self d))
  | succ n ih =>
    intro h
    refine ih (scalarCommutator P x) (fun b => p (x * b) - X * p b) (d := d + 1) (fun b => ?_)
      (fun b => ?_) ?_ (h x)
    · simp [hP]
    · refine (natDegree_sub_le _ _).trans (max_le ((hd _).trans (Nat.le_succ d)) ?_)
      exact natDegree_mul_le.trans ((add_le_add natDegree_X_le (hd b)).trans (add_comm 1 d).le)
    · rw [coeff_sub, coeff_X_mul, mul_one,
        coeff_eq_zero_of_natDegree_lt ((hd x).trans_lt (Nat.lt_succ_self d)), zero_sub, neg_ne_zero]
      exact h1

/-- A functional with value one on one, as a map into the constants, has no finite order if some
element is transcendental over the scalars. -/
theorem not_isDifferentialOperatorLE_algebraMap_comp [Nontrivial k] {x : A}
    (hx : Function.Injective (aeval (R := k) x)) (μ : A →ₗ[k] k) (hμ : μ 1 = 1) (n : ℕ) :
    ¬ IsDifferentialOperatorLE A n ((Algebra.linearMap k A).comp μ) := by
  exact not_isDifferentialOperatorLE_of_aeval hx _ (fun b => C (μ b)) (d := 0)
      (fun b => by simp) (fun b => (natDegree_C _).le) (by simp [hμ])

end DerivedGeometry

namespace DerivedGeometry.CoordinateSystem

variable {k A ι : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Nontrivial A]

/-- A coordinate is transcendental over a field of characteristic zero. -/
theorem aeval_coord_injective (c : CoordinateSystem k A ι) (i : ι) :
    Function.Injective (aeval (R := k) (c.coord i)) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst hn
    by_cases h0 : p.natDegree = 0
    · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 h0
      rw [aeval_C] at hp
      rw [(algebraMap k A).injective (hp.trans (map_zero _).symm), C_0]
    · have hd : derivative p = 0 :=
        ih _ (natDegree_derivative_lt h0) _ (by
          simpa [hp] using (Derivation.comp_aeval_eq (c.coord i) (c.deriv i) p).symm) rfl
      exact absurd (derivative_eq_zero.1 hd) h0

end DerivedGeometry.CoordinateSystem

namespace ClassicalLanglands

open DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- On an integral scheme with coordinates some family of linear maps from top forms to functions
commutes with restriction and is no differential operator. -/
theorem exists_formHom_not_mem [Smooth X.hom] [IsIntegral X.left] {n : ℕ} (hX : IsAffineOpen (⊤ : X.left.Opens))
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n)) (hn : ⊤ ≤ dimensionLocus X n) (i : Fin n) :
    ∃ F : FormHom X ⊤,
      (∀ (V V' : {V : X.left.Opens // V ≤ ⊤}) (h : V'.1 ≤ V.1) (η : TopForm X V.1),
        restrictSections X h (F V η) = F V' (TopForm.restrict h η)) ∧
      F ∉ formHomsOn X ⊤ := by
  classical
  let ξ : X.left := genericPoint X.left
  let K := X.left.presheaf.stalk ξ
  let : Algebra k K := ((X.left.presheaf.germ ⊤ ξ trivial).hom.comp
    (algebraMap k Γ(X.left, ⊤))).toAlgebra
  let g : ∀ (V : X.left.Opens), ξ ∈ V → Γ(X.left, V) →ₐ[k] K := fun V hV =>
    { (X.left.presheaf.germ V ξ hV).hom with
      commutes' := fun a =>
        (congrArg (X.left.presheaf.germ V ξ hV)
          ((restrictSections X (le_top : V ≤ ⊤)).commutes a).symm).trans
          (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top) ξ hV _) }
  obtain ⟨l, hl⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  let φ : ∀ V : X.left.Opens, Module.End k Γ(X.left, V) := fun V =>
    if h : ξ ∈ V then (Algebra.linearMap k Γ(X.left, V)).comp (l.comp (g V h).toLinearMap) else 0
  have hφ : ∀ {V V' : X.left.Opens} (h : V' ≤ V) (a : Γ(X.left, V)),
      restrictSections X h (φ V a) = φ V' (restrictSections X h a) := fun {V V'} h a => by
    by_cases hξ : ξ ∈ V'
    · simp only [φ, dif_pos hξ, dif_pos (h hξ)]
      refine ((restrictSections X h).commutes _).trans ?_
      exact congrArg (fun z => algebraMap k Γ(X.left, V') (l z))
        (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE h) ξ hξ a).symm
    · have e : V' = ⊥ := by
        refine Opens.ext (Set.not_nonempty_iff_eq_empty.1 fun hne => hξ ?_)
        exact ((genericPoint_spec X.left).mem_open_set_iff V'.2).2 (by simpa using hne)
      subst e
      exact Subsingleton.elim _ _
  let C : ∀ V : {V : X.left.Opens // V ≤ ⊤}, TopForm X V.1 →ₗ[k] Γ(X.left, V.1) := fun V =>
    (formCoordEquiv hX c hn V.2).toLinearMap.restrictScalars k
  refine ⟨fun V => (φ V.1).comp (C V), fun V V' h η =>
    (hφ h _).trans (congrArg (φ V'.1) (formCoordEquiv_restrict hX c hn V.2 h η).symm), fun hF => ?_⟩
  obtain ⟨-, hord⟩ := hF.2 ⟨⊤, le_rfl⟩ ((formCoordEquiv hX c hn le_rfl).symm 1)
  obtain ⟨T, hξT, m, hm⟩ := hord ξ trivial
  have : Nonempty T := ⟨⟨ξ, hξT⟩⟩
  have e : formHomEval (fun V => (φ V.1).comp (C V)) ⟨⊤, le_rfl⟩
      ((formCoordEquiv hX c hn le_rfl).symm 1) ⟨T, le_top⟩ =
      (Algebra.linearMap k Γ(X.left, T)).comp (l.comp (g T hξT).toLinearMap) := by
    refine LinearMap.ext fun a => ?_
    have h : formCoordEquiv hX c hn (le_top : T ≤ ⊤)
        (a • TopForm.restrict le_top ((formCoordEquiv hX c hn le_rfl).symm 1)) = a := by
      rw [map_smul, formCoordEquiv_restrict hX c hn le_rfl le_top, LinearEquiv.apply_symm_apply,
        map_one, smul_eq_mul, mul_one]
    refine (congrArg (φ T) h).trans ?_
    simp only [φ, dif_pos hξT]
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨ξ, trivial⟩⟩
  have hinj : Function.Injective (restrictSections X (le_top : T ≤ ⊤)) :=
    map_injective_of_isIntegral X.left (homOfLE le_top)
  have hx : Function.Injective (aeval (R := k) (restrictSections X (le_top : T ≤ ⊤) (c.coord i))) := by
    rw [aeval_algHom]
    exact hinj.comp (c.aeval_coord_injective i)
  refine not_isDifferentialOperatorLE_algebraMap_comp hx (l.comp (g T hξT).toLinearMap) ?_ m
    (e ▸ hm ⟨T, le_top⟩ le_rfl)
  refine (congrArg l (map_one (g T hξT))).trans ?_
  have := LinearMap.congr_fun hl 1
  simpa using this

end ClassicalLanglands
