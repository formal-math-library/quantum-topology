/-
Proof of Brundan's isomorphism between the 2-Kac–Moody algebra of Rouquier and the 2-category of
Khovanov and Lauda.
-/
import Canon.KacMoody.TwoCategory.Statements
import Canon.Lemmas.KacMoody.Brundan.Isomorphism

/-!
# The two definitions of the Kac–Moody 2-category agree: proof

Both 2-categories are presented by generating 2-morphisms and relations over the same objects
and 1-morphisms, so a strict 2-functor between them that fixes the objects and the 1-morphisms
is an assignment of spans of diagrams to the generators that sends relations to relations
(`PresentedBicategory.substFunctor`). The assignment `KacMoody.imgAU` sends the generators
`ψ`, `φ`, `χ` of Rouquier's 2-category `A`, the entries of the inverses of its maps `ρ`, to the
leftward crossing and to the cups and caps of the second duality of the 2-category `U` of
Khovanov and Lauda, decorated with dots and bubbles; the assignment `KacMoody.imgUA` sends the
cups and caps of the second duality of `U` to the leftward cups and caps that Brundan defines in
`A`. The theorem follows from four checks (`KacMoody.exists_strictPseudofunctor_bijective_of`):
the inversion relations of `A` hold in `U`, the relations of Khovanov and Lauda hold in `A`,
and the two round trips fix the generators up to relations.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents
  CategoryTheory.Limits PresentedBicategory

namespace KacMoody

/-- Route: Brundan's proof by generators and relations, in both directions. The two
2-categories are presented on the same objects and words, so the 2-functor and its inverse are
the substitution functors along `KacMoody.imgAU` and `KacMoody.imgUA`
(`PresentedBicategory.substFunctor`, `PresentedBicategory.substFunctor_isIsomorphism`), and
`KacMoody.exists_strictPseudofunctor_bijective_of` reduces the whole statement, with linearity,
degrees, the values on generators and the second adjunction in `A`, to four checks on
generators and relations, which `KacMoody.exists_strictPseudofunctor_bijective_of_scalars`
puts together. The results that the published proof cites or proves on the way, and
the lemmas that stand for them here:
the inversion relations in the 2-category of Khovanov and Lauda, which the published proof
takes from Lauda, Khovanov–Lauda and Cautis–Lauda, are
`KacMoody.U.subst_imgAU_mem_rel_of_mem_invRel`, proved here from the relations
`KacMoody.extendedRel`, and with them the round trip on the cups and caps of the second duality,
`KacMoody.U.subst_imgAU_imgUA_sub_mem_rel`;
the second adjunction in Rouquier's 2-category, `KacMoody.ZlunitA_ZlcounitA` and
`KacMoody.ZlunitA_ZlcounitA'`, with the pitchforks `KacMoody.ZlunitA_Zpsi` and
`KacMoody.Zpsi_ZlcounitA` and, for two colours, `KacMoody.ZlunitA_Zcross_Zsigma`;
the bubble relations `KacMoody.subst_imgUA_bubbleCW_mem_rel_of_lt`,
`KacMoody.subst_imgUA_bubbleCW_sub_mem_rel` and their counterclockwise versions, and the
infinite Grassmannian relation in the form of the round trip on `φ` and `χ`,
`KacMoody.A.subst_imgUA_imgAU_phi_sub_mem_rel`, `KacMoody.A.subst_imgUA_imgAU_chi_sub_mem_rel`;
the leftward crossing as the inverse of the rightward one up to sign,
`KacMoody.subst_imgUA_imgAU_psi_sub_mem_rel`, from which the mixed relations and the
decompositions of the identities of `E_i F_i` and `F_i E_i` follow
(`KacMoody.subst_imgUA_sigma_mul_sigma'_sub_mem_rel`, `KacMoody.subst_imgUA_rel_EF_mem_rel`,
`KacMoody.subst_imgUA_rel_FE_mem_rel`);
the curl relations `KacMoody.A.subst_imgUA_rightCurl_mem_rel` and
`KacMoody.A.subst_imgUA_leftCurl_mem_rel`;
and the cyclicity of the dot and of the crossing,
`KacMoody.subst_imgUA_cyclic_dot_mem_rel_of` and `KacMoody.subst_imgUA_cyclic_cross_mem_rel`.
Departures: identities between 2-morphisms of `A` are proved as identities between operators
on families of functionals (`PresentedBicategory.rep`, `KacMoody.Zgen`) and brought back by
`KacMoody.A.mem_rel_of_P_rep`, in place of string diagrams; the published proof halves the
work with the Chevalley involution, here each relation and its mirror image are proved
separately; the 2-categories carry no formal direct sums or shifts, so that `F_i` is left
adjoint to `E_i` up to a shift becomes an adjunction whose unit and counit are homogeneous of
opposite degrees (`KacMoody.exists_adjunction_F_E_of`). -/
theorem exists_strictPseudofunctor_bijective_proved
    {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (k : Type w) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ)
    (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i) :
    haveI : Fact (IsBubbleCompatible α h Q c) := ⟨isBubbleCompatible_of_scalars hα ht ht₁ hc⟩
    ∃ Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c),
      Φ.IsIsomorphism ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ) ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
        η ∈ (A.grading k α h Q C hα hQ₀ hQ).deg f g n ↔
          Φ.map₂ η ∈ (U.grading k α h Q c C hα hQ₀ hQ).deg (Φ.map f) (Φ.map g) n) ∧
      (∀ lam : X, Φ.obj (A.obj k α h Q lam) = U.obj k α h Q c lam) ∧
      (∀ (i : I) (lam : X),
        HEq (Φ.map (A.E k α h Q i lam (lam + α i) rfl)) (U.E k α h Q c i lam (lam + α i) rfl) ∧
        HEq (Φ.map (A.F k α h Q i lam (lam - α i) rfl)) (U.F k α h Q c i lam (lam - α i) rfl) ∧
        HEq (Φ.map₂ (A.dot k α h Q i lam)) (U.dot k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.unit k α h Q i lam)) (U.unit k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.counit k α h Q i lam)) (U.counit k α h Q c i lam)) ∧
      (∀ (i j : I) (lam : X),
        HEq (Φ.map₂ (A.cross k α h Q i j lam)) (U.cross k α h Q c i j lam)) ∧
      ∀ (i : I) (lam : X),
        ∃ (adj : Bicategory.Adjunction
            (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
            (A.E k α h Q i lam (lam + α i) rfl)) (n : ℤ),
          adj.unit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ n ∧
          adj.counit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ (-n) :=
  exists_strictPseudofunctor_bijective_of_scalars C α h hα k Q hQ₀ hQsymm hQ t ht ht₁ c hc

end KacMoody
