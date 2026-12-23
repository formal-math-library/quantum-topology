/-
The Lie algebra of homology cylinders: the theorem.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Statements
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.OfRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Decomposition
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameLinking
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.Rename
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.RingExchange
import Canon.Lemmas.FurtherTheorems.CylinderLieRing.Existence

/-!
# The Lie algebra of homology cylinders

The statement `CylinderLie.exists_rationalGr_equiv_connected` from the rows of the calculus: the
decomposition of forms, renamed leaves, the linking of leaves and the exchange of a clasped pair.
-/

open FurtherTheorems StrandChord
open scoped TensorProduct
open Braid ChordDiagram.DrinfeldKohnoLieAlgebra FiniteTypeFoundations.LinkedRings

namespace FiniteTypeFoundations.CylinderLie

/-- **The rational graded Lie algebra of homology cylinders is that of connected symplectic Jacobi
diagrams.**

Route: the plan of Cheptea, Habiro and Massuyeau, a surgery map from connected diagrams that is onto
and is undone by the lowest terms of the LMO values. The theorem is
`exists_rationalGr_equiv_connected_of_rows`, from `exists_rationalGr_equiv_connected_of_inputs`.
The values of cylinders exist, are unique and turn stacking into composition (`lmoValueLaws`,
`values_of_cylinders`), so their transports multiply by `⋆`. Every cylinder is `Y₁`-equivalent to
the product by the linking matrices (`mem_yTerm_one_of_calculus`), the cylinders of `C[k]` have the
values of the product below degree `k` (`sub_mem_iFilter_of_calculus`), and the lowest term of a
group-like value is connected (`connected_component_of_group_like`). The surgery map of each
degree is `exists_surgeryMap_of_rows`: a single surgery on the product is read as an upper class
under the slot cap of a deep pure braid (`Slots.exists_leg`), that class is decomposed into frames
of standard leaves (`exists_decomposition`), the classes of the frame forms are linear maps of
Drinfeld–Kohno elements (`exists_formMaps`), and a coloured graph is realised by cutting it into a
tree, independently of the cut (`CylinderLie.cutValue_eq`). The isomorphism on the sum of the
rational pieces is `CylinderLie.exists_equiv_of_pieces`; that sum is the rational form of the
integral Lie ring of classes (`isCylinderLieRing_gradedClass`) by
`RationalPiece.exists_bracketEquiv`. Departures: where the source appeals to clasper calculus and to
the quotient groups of Goussarov and Habiro, the calculus is carried out on forms of pure braids on
frames (`exists_yFiltration_of_rows`, `forms_rename`, `exchange_of_rename`); the bracket is compared
through the multiplicativity of the values (`component_eq_bracket_of_rel`), not through the monoid
algebra of cylinders, and universality of the invariant is not used. -/
theorem exists_rationalGr_equiv_connected_proved (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (hΦ : IsAssociator ℚ Φ) (hgrp : IsGroupLike Φ) (g : ℕ) :
    (∀ x : Cylinder g, x ∈ yTerm g 1) ∧
    ∃ (T : CongruenceFiltration (Cylinder g)) (L : Type 1) (_ : LieRing L)
      (cl : ∀ k : ℕ+, yTerm g k → L)
      (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
      (Z : Cylinder g → SymplecticJacobi.Series (RationalHomology g)),
      IsYFiltration T ∧ IsCylinderLieRing cl ∧
      IsIntersectionForm ω ∧ (∀ ω', IsIntersectionForm ω' → ω' = ω) ∧
      (∀ (x : Cylinder g) (s : SymplecticJacobi.Series (RationalHomology g)),
        IsYValueImage
            (SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel) Φ x s ↔
          s = Z x) ∧
      (∀ (a m b m' : ℕ) (D : Jacobi.Diagram (Fin a) (Fin m)) (c : Fin m → RationalHomology g)
          (E : Jacobi.Diagram (Fin b) (Fin m')) (d : Fin m' → RationalHomology g),
        SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.ofFin D c)
            (SymplecticJacobi.Space.ofFin E d) =
          ∑ n ∈ Finset.range (m + 1) with Odd n,
            ((2 : ℚ) / 2 ^ n) • SymplecticJacobi.Space.matchingSum ω n D c E d) ∧
      (∀ (a b : ℕ) (D : Jacobi.Diagram (Fin a) (Fin (a + 2)))
          (c : Fin (a + 2) → RationalHomology g) (E : Jacobi.Diagram (Fin b) (Fin (b + 2)))
          (d : Fin (b + 2) → RationalHomology g), D.Connected → E.Connected →
        SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.ofFin D c)
              (SymplecticJacobi.Space.ofFin E d) -
            SymplecticJacobi.Space.matchingSum ω 1 D c E d ∈
          SymplecticJacobi.Space.loopPart (RationalHomology g) (a + b)) ∧
      (∀ (k : ℕ+) (x : Cylinder g), x ∈ yTerm g k →
        (((Z x).component 0 = SymplecticJacobi.Space.emptyDiagram (RationalHomology g)) ∧
          ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0) ∧
        (Z x).component k ∈ SymplecticJacobi.Space.connectedPart (RationalHomology g) k ∧
        ∀ y ∈ yTerm g k, YEquivalent ((k : ℕ) + 1) x y →
          (Z x).component k = (Z y).component k) ∧
      ∃ e : ℚ ⊗[ℤ] L ≃ₗ[ℚ] SymplecticJacobi.Space.connected (RationalHomology g),
        (∀ (k : ℕ+) (x : yTerm g k),
          (e (1 ⊗ₜ cl k x) : SymplecticJacobi.Space (RationalHomology g)) = (Z x).component k) ∧
        ∀ a b : ℚ ⊗[ℤ] L, (e ⁅a, b⁆ : SymplecticJacobi.Space (RationalHomology g)) =
          SymplecticJacobi.Space.bracket ω (e a : SymplecticJacobi.Space (RationalHomology g))
            (e b : SymplecticJacobi.Space (RationalHomology g)) := by
  obtain ⟨h, T, ω, Z, hT, hω, hω', hZ, hbr, htree, hk, e, he, hlie⟩ :=
    exists_rationalGr_equiv_connected_of_rows
      (fun S h₁ h₂ h₃ => exists_decomposition S h₁ h₂ h₃) hΦ hgrp
      (fun T hT k {n m} col hcol f hf h β hβ c hc u v hu hv =>
        forms_rename k frameBands_length (fun n c x y t hc hxy =>
          slotEq_plug_framedPlat_linking _ _ _ hc t hxy) hT col hcol f hf h β hβ c hc u v hu hv)
      (fun k n c x y t hc hxy => slotEq_plug_framedPlat_linking _ _ _ hc t hxy)
      (fun T hT k φ hφ _ _ col hcol a b hab S X Y ha hb hX hY =>
        exchange_of_rename hT k φ hφ
          (fun col hcol f hf θ hθ => hasLeafMap_rename k frameBands_length (fun n c x y t hc hxy =>
            slotEq_plug_framedPlat_linking _ _ _ hc t hxy) hT col hcol f hf θ hθ)
          col hcol a b hab S X Y ha hb hX hY)
  obtain ⟨r, hr, hrlie⟩ := RationalPiece.exists_bracketEquiv hT.2
  refine ⟨h, T, T.AssociatedGraded, inferInstance, fun k x => gradedClass hT k x x.2, ω, Z, hT,
    isCylinderLieRing_gradedClass hT, hω, hω', hZ, hbr, htree, hk, r.symm.trans e,
    fun k x => ?_, fun a b => ?_⟩
  · rw [← he k x x.2]
    exact congrArg (fun u => (e u).1) ((LinearEquiv.symm_apply_eq r).2 (hr k x x.2).symm)
  · refine Eq.trans (congrArg (fun u => (e u).1) ((LinearEquiv.symm_apply_eq r).2 ?_))
      (hlie (r.symm a) (r.symm b))
    exact (congrArg₂ (fun u v => ⁅u, v⁆) (r.apply_symm_apply a) (r.apply_symm_apply b)).symm.trans
      (hrlie (r.symm a) (r.symm b)).symm

end FiniteTypeFoundations.CylinderLie
