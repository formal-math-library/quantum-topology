import Canon.CobordismGeneral.Algebras.Proofs.Components

/-!
# Components of two-dimensional field theories and labels of objects

For a symmetric monoidal complete 2-fold Segal space `C` whose objects are labelled up to
equivalence, and in which full dualizability is decided by the labels, evaluation at the point is
a bijection from the components of the space of framed theories onto the classes of those labels.

## Main results

* `CobordismGeneral.Algebras.exists_theoryClassEquiv`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismGeneral.Algebras

universe w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Evaluation at the point identifies the components of the space of framed theories in `C` with
the classes of the labels satisfying `P`, when the relation `R` on labels is equivalence of their
objects and the fully dualizable objects are those equivalent to a label satisfying `P`. -/
theorem exists_theoryClassEquiv (hC : IsSymmetricMonoidalComplete C) {ι : Type w}
    (obj : ι → (C.obj (1 : ℕ)).Obj) (P : ι → Prop) (R : {a // P a} → {a // P a} → Prop)
    (hR : ∀ a b, IsEquivalentObj (C.obj (1 : ℕ)) (obj a.1) (obj b.1) ↔ R a b)
    (hfd : ∀ x, IsFullyDualizable C x ↔
      ∃ a : {a // P a}, IsEquivalentObj (C.obj (1 : ℕ)) x (obj a.1)) :
    ∃ e : SSet.π₀ (symmMonoidalFun (PBordFrGamma 2 2) C).core ≃ Quot R,
      ∀ Z a, e (SSet.π₀.mk Z) = Quot.mk _ a ↔
        IsEquivalentObj (C.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z)
          (obj a.1) := by
  obtain ⟨b, hb, hmk⟩ := bijective_evalPointClass C hC
  have eqv := equivalence_isEquivalentObj (hC.1.1 (1 : ℕ))
  let toClass : Quot R → Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
      IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1 :=
    Quot.lift (fun a => Quot.mk _ ⟨obj a.1, (hfd _).2 ⟨a, eqv.refl _⟩⟩)
      fun a a' h => Quot.sound ((hR a a').2 h)
  have hto : Function.Bijective toClass := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨a'⟩ h
      have h' := ((eqv.comap Subtype.val).quot_mk_eq_iff
        (⟨obj a.1, (hfd _).2 ⟨a, eqv.refl _⟩⟩ : {x // IsFullyDualizable C x})
        ⟨obj a'.1, (hfd _).2 ⟨a', eqv.refl _⟩⟩).1 h
      exact Quot.sound ((hR a a').1 h')
    · rintro ⟨⟨x, hx⟩⟩
      obtain ⟨a, ha⟩ := (hfd x).1 hx
      exact ⟨Quot.mk _ a, Quot.sound (eqv.symm ha)⟩
  refine ⟨(Equiv.ofBijective b hb).trans (Equiv.ofBijective _ hto).symm, fun Z a => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, Equiv.ofBijective_apply, Equiv.ofBijective_apply,
    hmk]
  exact (eqv.comap Subtype.val).quot_mk_eq_iff _ _

end CobordismGeneral.Algebras
