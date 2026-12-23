/-
Negligible combinations of diagrams as combinations of planar matchings.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Negligible
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Assoc

/-!
# Negligible combinations of diagrams

The closure of a diagram and that of its planar matching have the same number of circles, as both
count the colourings of the strands that are constant along the arcs.  So the two traces agree
and negligible combinations of diagrams are negligible combinations of matchings.

## Main results

* `Export.closureCount_toMatching`
* `Export.isNegligible_toMatching`
-/

noncomputable section

open Function Sum CategoryTheory TemperleyLiebB
open Canon (PlanarMatching)

namespace Export

universe u

/-- The closure of a diagram and of its matching have the same number of circles. -/
theorem closureCount_toMatching {n : ℕ} (a : Diagram n n) :
    (Diagram.toMatching a).closureCount = a.closureLoops := by
  classical
  set D := Diagram.toMatching a
  have hsum := sum_colMatrix_diag (C := Bool) (Diagram.isPairing a)
  rw [Fintype.card_bool] at hsum
  have hfil : ∑ c : Fin n → Bool, colMatrix Bool a.1 c c =
      Nat.card {c : Fin n → Bool // Compat a.1 (Sum.elim c c)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rfl
  let e : {c : Fin n → Bool // Compat a.1 (Sum.elim c c)} ≃
      (Quotient (PlanarMatching.closureSetoid D) → Bool) :=
    { toFun := fun c => Quotient.lift (Sum.elim c.1 c.1) (by
        intro x y h
        induction h with
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        | rel x y h =>
          rcases h with rfl | rfl
          · exact (c.2 x).symm
          · rcases x with i | i <;> rfl)
      invFun := fun g => ⟨fun i => g (Quotient.mk _ (inl i)), fun w => by
        have hsw : ∀ w : Fin n ⊕ Fin n,
            Sum.elim (fun i => g (Quotient.mk _ (inl i))) (fun i => g (Quotient.mk _ (inl i))) w =
              g (Quotient.mk _ w) := by
          rintro (i | i)
          · rfl
          · exact congrArg g (Quotient.sound (.rel _ _ (.inr rfl)))
        rw [hsw, hsw]
        exact congrArg g (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl))))⟩
      left_inv := fun c => rfl
      right_inv := fun g => funext fun q => Quotient.inductionOn q fun w => by
        rcases w with i | i
        · rfl
        · exact congrArg g (Quotient.sound (.rel _ _ (.inr rfl))) }
  rw [hfil, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card] at hsum
  rw [PlanarMatching.closureCount, Nat.card_eq_fintype_card]
  exact Nat.pow_right_injective le_rfl hsum

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- A combination of diagrams whose traces with all diagrams vanish gives a negligible
combination of matchings. -/
theorem isNegligible_sum_diagram (z : Diagram n n →₀ k)
    (hz : ∀ b : Diagram n n,
      markovTrace k δ n (compose δ (Finsupp.single b 1) z) = 0) :
    Canon.TL.IsNegligible (∑ D, z D • Canon.TL.diagram δ (Diagram.toMatching D)) := by
  classical
  intro g
  induction g using Canon.TL.hom_induction with
  | h0 => simp
  | hadd f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
  | hsingle E r =>
    obtain ⟨b, rfl⟩ := Diagram.toMatching.surjective E
    rw [Linear.smul_comp, map_smul]
    refine (congrArg (r • ·) ?_).trans (smul_zero r)
    let T : (Diagram n n →₀ k) →ₗ[k] k :=
      (markovTrace k δ n : (Diagram n n →₀ k) →ₗ[k] k) ∘ₗ compose δ (Finsupp.single b 1)
    have hterm : ∀ a : Diagram n n,
        Canon.TL.closureTrace (Canon.TL.diagram δ (Diagram.toMatching b) ≫
          Canon.TL.diagram δ (Diagram.toMatching a)) = T (Finsupp.single a 1) := fun a => by
      have h1 : T (Finsupp.single a 1) = δ ^ b.loops a * δ ^ (b.comp a).closureLoops := by
        show markovTrace k δ n (compose δ (Finsupp.single b 1) (Finsupp.single a 1)) = _
        erw [compose_single_single, markovTrace_single]
        simp
        rfl
      rw [h1, Canon.TL.diagram_comp, map_smul, Diagram.loopCount_toMatching,
        ← Diagram.toMatching_comp, Canon.TL.closureTrace, ← Canon.TL.basis_apply,
        Module.Basis.constr_basis, closureCount_toMatching, smul_eq_mul]
    have h0 : T z = 0 := hz b
    rw [← Finsupp.univ_sum_single z, map_sum] at h0
    rw [Preadditive.comp_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
    rw [Linear.comp_smul, map_smul, hterm, ← Finsupp.smul_single_one a (z a), map_smul]

/-- A negligible element of the Temperley–Lieb algebra gives a negligible combination of planar
matchings with the same coefficients. -/
theorem isNegligible_toMatching (z : TLCat.obj k δ n ⟶ TLCat.obj k δ n)
    (hz : TemperleyLiebB.IsNegligible k δ z) :
    Canon.TL.IsNegligible (∑ D, (TL.basis k δ n).repr z D •
      Canon.TL.diagram δ (Diagram.toMatching D)) :=
  isNegligible_sum_diagram _ fun b => hz (Finsupp.single b (1 : k))

end Export

end
