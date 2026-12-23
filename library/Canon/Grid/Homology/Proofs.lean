import Canon.Grid.Homology.Statements
import Canon.Lemmas.Grid.CountOpHomotopy

/-!
# Proof that the tilde version of grid homology is determined by the hat version

The statement is `Grid.Diagram.gridHomology_univ_equiv_tensorV_gridHomology_image`
(Proposition 2.15 of Manolescu, Ozsváth, Szabó and Thurston, coefficients in the field with two
elements).
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

open MonomialGenerators SubquotientHomology

/-- The tilde version of grid homology is determined by the hat version, over the field with two
elements.

Route: the published proof cites Lemma 2.14, applied component by component, whose hypothesis
(the variables of two `O`s of one component act by chain homotopic maps) is Lemma 2.11.
Lemma 2.11 is proved on the associated graded complex as `Grid.Diagram.countOp_homotopy`, the
homotopy counting the empty rectangles through an `X`; it rests on the decomposition of
juxtaposed pairs of empty rectangles `Grid.sum_juxt_of_add_self` (the argument of
Proposition 2.10) and on the rectangle formulas `Grid.Diagram.maslov_src` (Lemma 2.5) and
`Grid.Diagram.alexander_src_sub_tgt` (Proposition 2.9) for the bidegrees;
`Grid.Diagram.exists_nullHomotopy` is the resulting null-homotopy of a variable of a component
one of whose variables is already set to zero.  Lemma 2.14 is
`MonomialGenerators.nonempty_linearEquiv_pi_subsets`.  Departure: in place of the mapping cones
and the five lemma of the source, Lemma 2.14 is proved by setting one variable to zero at a time
and splitting the homology of the quotient by an injective null-homotopic chain map explicitly,
`SubquotientHomology.splitEquiv`; this gives a direct sum over the sets of columns that are not
chosen (`Grid.Diagram.nonempty_gridHomology_univ_equiv_pi_subsets`), which is the one defining
`Grid.Diagram.hatTensorV` (through `Grid.Diagram.tensorV`) once the columns of a component `c`
that are not chosen are numbered from `0` to `n_c - 2`
(`Grid.Diagram.exists_equiv_sigma_fin_of_comp`).  The equality of dimensions is read off from the
isomorphism. -/
theorem gridHomology_univ_equiv_tensorV_gridHomology_image_proved (G : Diagram n)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
        G.hatTensorV (ZMod 2) (fun _ => 1) u hu d s) ∧
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) =
        Module.finrank (ZMod 2) (G.hatTensorV (ZMod 2) (fun _ => 1) u hu d s) := by
  suffices h : Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
      G.tensorV (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u))
        (fun c => G.numO c - 1) d s) from ⟨h, LinearEquiv.finrank_eq h.some⟩
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets (ZMod 2) u hu d s
  obtain ⟨φ, hφ⟩ := G.exists_equiv_sigma_fin_of_comp u hu
  obtain ⟨e₃⟩ := nonempty_pi_subsets_equiv_pi_finset (ZMod 2) (Finset.univ.image u)ᶜ φ
    (fun T => G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + T.card)
      (s + ∑ i ∈ T, Pi.single (G.comp i) 1))
    (fun T => G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + T.card)
      (s + ∑ x ∈ T, Pi.single x.1 1))
    (fun T => by
      have hd : d + ((T.map (Function.Embedding.subtype _)).card : ℤ) =
          d + ((T.map φ.toEmbedding).card : ℤ) := by
        rw [Finset.card_map, Finset.card_map]
      have hs : s + ∑ i ∈ T.map (Function.Embedding.subtype _), Pi.single (G.comp i) (1 : ℚ) =
          s + ∑ x ∈ T.map φ.toEmbedding, Pi.single x.1 1 := by
        rw [Finset.sum_map, Finset.sum_map]
        simp only [Equiv.coe_toEmbedding, hφ, Function.Embedding.coe_subtype]
      rw [hd, hs]
      exact ⟨LinearEquiv.refl _ _⟩)
  exact ⟨e.trans e₃⟩

end Diagram

end Grid
