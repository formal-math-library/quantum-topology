/-
The morphisms of Moore and Tachikawa are the symplectic Hamiltonian algebras of semisimple groups.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ProductGroup
import Canon.Lemmas.Hamiltonian.SemisimpleMoment
import Canon.Lemmas.Hamiltonian.Underlying

/-!
# The morphisms of Moore and Tachikawa

A morphism between two semisimple groups is a holomorphic symplectic variety with an action of `ℂ^×`
that scales the form with weight `-2` and with a Hamiltonian action of the product of the groups
that commutes with it.  Two are identified by isomorphisms that respect the form and both actions.
For affine varieties these are the symplectic Hamiltonian algebras of the two groups and their
isomorphisms.

## Main results

* `HamiltonianAlgebra.bijective_morphism`: the morphisms as Hamiltonian algebras.
* `HamiltonianAlgebra.isomorphic_iff_morphism`: the identification of morphisms.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup
open LaurentPolynomial (T)
open FurtherTheorems.MooreTachikawa

namespace HamiltonianAlgebra

variable {G₁ G₂ : ComplexAlgebraicGroup}

/-- The action of `ℂ^×` commutes with the action of the product of the groups. -/
theorem scaling_productAction
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂) True)
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (p : (prodGroup G₁ G₂).Point) (x : X.carrier) :
    (X.scaling ⟨⟩).act t (X.underlying.productAction.act p x) =
      X.underlying.productAction.act p ((X.scaling ⟨⟩).act t x) := by
  rw [productAction_act, productAction_act]
  exact (X.scale_act ⟨⟩ (.inl ()) t _ _).trans
    (congrArg ((X.action (.inl ())).act (pointFst p)) (X.scale_act ⟨⟩ (.inr ()) t _ x))

/-- **The morphisms of Moore and Tachikawa.** For semisimple groups `G₁` and `G₂` a symplectic
Hamiltonian algebra is the same as the coordinate ring of an affine holomorphic symplectic variety
with an action of `ℂ^×` that scales the form with weight `-2` and with a Hamiltonian action of
`G₁ × G₂` that commutes with it. -/
theorem bijective_morphism [LieAlgebra.IsSemisimple ℂ G₁.LieAlg]
    [LieAlgebra.IsSemisimple ℂ G₂.LieAlg] : Function.Bijective
    fun X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂) True ↦
      (⟨X.carrier, X.commRing, X.algebra, X.poisson, X.isSymplectic ⟨⟩, X.scaling ⟨⟩,
          X.underlying.productAction, X.scaling_productAction⟩ :
        Σ' (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (P : PoissonAlgebra ℂ A)
          (_ : P.IsHolomorphicSymplecticVariety) (s : Scaling P)
          (c : HamiltonianAction P (prodGroup G₁ G₂)),
          ∀ t p x, s.act t (c.act p x) = c.act p (s.act t x)) := by
  constructor
  · intro X Y h
    have hXl := X.underlying.pullAction_inl_productAction
    have hXr := X.underlying.pullAction_inr_productAction
    have hYl := Y.underlying.pullAction_inl_productAction
    have hYr := Y.underlying.pullAction_inr_productAction
    obtain ⟨A, P, α, _, _, _, σ, _, _⟩ := X
    obtain ⟨A', P', α', _, _, _, σ', _, _⟩ := Y
    simp only [PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq, true_and] at h
    obtain ⟨hσ, h⟩ := h
    obtain rfl : σ = σ' := funext fun ⟨⟩ ↦ hσ
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    replace h := h.1
    obtain rfl : α = α' := funext fun
      | .inl () => hXl.symm.trans ((congrArg (pullAction (inl G₁ G₂)) h).trans hYl)
      | .inr () => hXr.symm.trans ((congrArg (pullAction (inr G₁ G₂)) h).trans hYr)
    rfl
  · rintro ⟨A, i, j, P, hP, s, c, hs⟩
    have hc := commutingActions_pullAction c
    have key {K : ComplexAlgebraicGroup} (φ : (prodGroup G₁ G₂).functions →ₐc[ℂ] K.functions)
        (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (g : K.Point) (x : A) :
        s.act t ((pullAction φ c).act g x) = (pullAction φ c).act g (s.act t x) := by
      rw [pullAction_act, hs]
    have key' {K : ComplexAlgebraicGroup} [LieAlgebra.IsSemisimple ℂ K.LieAlg]
        (φ : (prodGroup G₁ G₂).functions →ₐc[ℂ] K.functions) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
        (ξ : K.LieAlg) :
        s.act t ((pullAction φ c).comoment ξ) = t (T 2) • (pullAction φ c).comoment ξ :=
      HamiltonianAction.map_comoment_eq_smul (L := (s.act t).toLinearMap) (s.surjective_act t)
        ((LaurentPolynomial.isUnit_T 2).map t).ne_zero (s.act_bracket t) (key φ t) ξ
    refine ⟨⟨A, P, fun
      | .inl () => pullAction (inl G₁ G₂) c
      | .inr () => pullAction (inr G₁ G₂) c, ?_, ?_, fun _ ↦ hP, fun _ ↦ s, ?_, ?_⟩, ?_⟩
    · rintro (_ | _) (_ | _) h g g' x
      exacts [(h rfl).elim, hc.act g g' x, (hc.act g' g x).symm, (h rfl).elim]
    · rintro (_ | _) (_ | _) h g ξ
      exacts [(h rfl).elim, hc.act_comoment g ξ, hc.comoment_act g ξ, (h rfl).elim]
    · rintro - (_ | _) t g x
      exacts [key (inl G₁ G₂) t g x, key (inr G₁ G₂) t g x]
    · rintro - (_ | _) t ξ
      exacts [key' (inl G₁ G₂) t ξ, key' (inr G₁ G₂) t ξ]
    · simp only [PSigma.mk.injEq, heq_eq_eq, true_and]
      exact ⟨prodAction_pullAction c, proof_irrel_heq _ _⟩

/-- **The identification of morphisms.** For semisimple groups two symplectic Hamiltonian algebras
are isomorphic when an isomorphism respects the symplectic forms and commutes with the product of
the groups and with `ℂ^×`. -/
theorem isomorphic_iff_morphism [LieAlgebra.IsSemisimple ℂ G₁.LieAlg]
    [LieAlgebra.IsSemisimple ℂ G₂.LieAlg]
    {X Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂) True} :
    X.Isomorphic Y ↔ ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ p a, e (X.underlying.productAction.act p a) =
        Y.underlying.productAction.act p (e a)) ∧
      ∀ t a, e ((X.scaling ⟨⟩).act t a) = (Y.scaling ⟨⟩).act t (e a) := by
  refine exists_congr fun e ↦ and_congr_right fun hb ↦
    ⟨fun ⟨h, _, hs⟩ ↦ ⟨fun p a ↦ ?_, hs ⟨⟩⟩, fun ⟨h, hs⟩ ↦ ?_⟩
  · rw [productAction_act, productAction_act]
    exact (h (.inl ()) _ _).trans (congrArg _ (h (.inr ()) _ _))
  · have hl (g : G₁.Point) (a : X.carrier) :
        e ((X.action (.inl ())).act g a) = (Y.action (.inl ())).act g (e a) :=
      (congrArg e (X.underlying.act_inl g a)).trans ((h _ a).trans (Y.underlying.act_inl g _).symm)
    have hr (g : G₂.Point) (a : X.carrier) :
        e ((X.action (.inr ())).act g a) = (Y.action (.inr ())).act g (e a) :=
      (congrArg e (X.underlying.act_inr g a)).trans ((h _ a).trans (Y.underlying.act_inr g _).symm)
    have hb' (a b : X.carrier) : (1 : ℂ) • e (X.poisson.bracket a b) =
        Y.poisson.bracket (e a) (e b) := (one_smul _ _).trans (hb a b)
    refine ⟨fun | .inl () => hl | .inr () => hr,
      fun | .inl () => fun ξ ↦ ?_ | .inr () => fun ξ ↦ ?_, fun _ ↦ hs⟩
    · exact (HamiltonianAction.map_comoment_eq_smul (G := G₁) (L := e.toLinearMap) e.surjective
        one_ne_zero hb' hl ξ).trans (one_smul _ _)
    · exact (HamiltonianAction.map_comoment_eq_smul (G := G₂) (L := e.toLinearMap) e.surjective
        one_ne_zero hb' hr ξ).trans (one_smul _ _)

end HamiltonianAlgebra

end
