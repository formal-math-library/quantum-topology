/-
Ribbon concordances and Khovanov homology: proofs.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Bridge.Proofs.LevineZemke.Pruning
import Canon.Bridge.Proofs.LevineZemke.RibbonAssembly
import Canon.Bridge.Proofs.LevineZemke.SaddleStep
import Canon.Bridge.Proofs.LevineZemke.Uniqueness
import Canon.Khovanov.RibbonConcordance.Statements

/-!
# Ribbon concordances and Khovanov homology: proofs

A ribbon concordance has a movie of births, saddles and isotopies between diagrams of its ends, so
the graph of its births and saddles is rooted and the reversed cobordism, applied after it, is the
identity.

## Main results

* `KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved`.

Injectivity is deduced in `Canon.Khovanov.RibbonConcordance.Proofs.Injective`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold TensorProduct

-- the instance that the statements find, ahead of one that the lemmas import
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace KhovanovB

/-- The reversed ribbon concordance gives a left inverse on Khovanov homology.

Route: the source cites the functoriality of Khovanov homology, Bar-Natan's local relations of
dotted cobordisms, from which it takes the values of spheres and handles, and Zemke's description
of the composite of the concordance and its reverse as the identity with spheres tubed on.
Functoriality with no sign is that of the maps of Clark, Morrison and Walker,
`Canon.LinkCobordism.IsDisorientedValue.eq`, read on drawn diagrams through
`Canon.ClarkMorrisonWalker.exists_drawnComparison`; the bidegree is that of the functor up to sign,
`BarNatan.khovanovHomology_functorial_up_to_sign_proved`.  The relations are used for a birth, a
dot and a death (`Canon.LinkHomology.deathChains_comp_pointDot_comp_birthChains`) and for a saddle
and back (`Canon.LinkHomology.saddleChains_roundTrip`).  With them every isotopy, birth and saddle
pulls polynomials in dots back along the graph of births and saddles
(`Knot.isMovieClosed_isPruned`), and for a concordance this graph is rooted, so it pulls one back
to one.  The sign over the integers comes from the agreement of disoriented homology with
Khovanov's tensored with the Gaussian integers
(`ClarkMorrisonWalker.exists_sign_recordHomologyEquiv`).  Departure from the source: Zemke's
description is not used; the pull-back along the composite is computed step by step. -/
theorem reverse_leftInverse_of_isRibbonConcordance_proved
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    (C : Knot.LinkCobordism L₀ L₁)
    (hC : ∃ C' : Knot.LinkCobordism L₀ L₁, C.IsotopicB C' ∧ C'.IsRibbonConcordance) :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
    let part := fun (X : OrientedTangleDiagram []) (i j : ℤ) =>
      khovanovHomologyPart X Fin.instLinearOrder (so X) i j
    let disC := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1
    let shift := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).2
    let K := fun X : OrientedTangleDiagram [] => (HomotopyCategory.quotient _ _).obj (disC X)
    let P := ClarkMorrisonWalker.khHomologyFunctor GaussianInt ClarkMorrisonWalker.gaussianI
    (∀ {k k' : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
      {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'} (S : Knot.LinkCobordism A B)
      (DA : ClarkMorrisonWalker.DiagramChoice A) (DB : ClarkMorrisonWalker.DiagramChoice B)
      (m₁ m₂ : Movie DA.diagram DB.diagram), ClarkMorrisonWalker.IsPresentedBy DA DB S m₁ →
      ClarkMorrisonWalker.IsPresentedBy DA DB S m₂ →
      ((∀ i : ℤ, Kh m₁ i = Kh m₂ i) ∨ ∀ i : ℤ, Kh m₁ i = -Kh m₂ i) ∧
        (S.IsConcordance → ∀ i j : ℤ,
          (part DA.diagram i j).map (Kh m₁ i).hom ≤ part DB.diagram i j)) ∧
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₀) ∧
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₁) ∧
    ∀ (D₀ : ClarkMorrisonWalker.DiagramChoice L₀) (D₁ : ClarkMorrisonWalker.DiagramChoice L₁),
    let X₀ := D₀.diagram
    let X₁ := D₁.diagram
    (∃ m, ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m) ∧
    (∃ m', ClarkMorrisonWalker.IsPresentedBy D₁ D₀ C.reverse m') ∧
    ∃ (E₀ : ∀ r, (P r).obj (K X₀) ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ]
        (khovanovHomology X₀ Fin.instLinearOrder (so X₀) r).carrier)
      (E₁ : ∀ r, (P r).obj (K X₁) ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ]
        (khovanovHomology X₁ Fin.instLinearOrder (so X₁) r).carrier),
    (∀ r j : ℤ, (ClarkMorrisonWalker.homologyPart (disC X₀) (shift X₀) r j).map
        (E₀ r).toLinearMap = (part X₀ r j).baseChange GaussianInt) ∧
    (∀ r j : ℤ, (ClarkMorrisonWalker.homologyPart (disC X₁) (shift X₁) r j).map
        (E₁ r).toLinearMap = (part X₁ r j).baseChange GaussianInt) ∧
    ∀ (m : Movie X₀ X₁) (m' : Movie X₁ X₀), ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m →
      ClarkMorrisonWalker.IsPresentedBy D₁ D₀ C.reverse m' →
      (∀ i j : ℤ, (part X₀ i j).map (Kh m i).hom ≤ part X₁ i j ∧
        (part X₁ i j).map (Kh m' i).hom ≤ part X₀ i j) ∧
      ((∀ i : ℤ, Kh m i ≫ Kh m' i = 𝟙 _) ∨ ∀ i : ℤ, Kh m i ≫ Kh m' i = -𝟙 _) ∧
      (∀ i : ℤ, Function.Injective (Kh m i).hom) ∧
      (∀ i j : ℤ, ∃ W,
        Disjoint ((part X₀ i j).map (Kh m i).hom) W ∧
          (part X₀ i j).map (Kh m i).hom ⊔ W = part X₁ i j) ∧
      (∃ Φ : K X₀ ⟶ K X₁, ClarkMorrisonWalker.IsMovieValue m Φ) ∧
      (∃ Φ' : K X₁ ⟶ K X₀, ClarkMorrisonWalker.IsMovieValue m' Φ') ∧
      ∀ (Φ : K X₀ ⟶ K X₁) (Φ' : K X₁ ⟶ K X₀),
        ClarkMorrisonWalker.IsMovieValue m Φ → ClarkMorrisonWalker.IsMovieValue m' Φ' →
        (∃ ε : ℤˣ, ∀ r x, E₁ r (((P r).map Φ).hom x) =
          (ε : ℤ) • ((Kh m r).hom.baseChange GaussianInt) (E₀ r x)) ∧
        (∃ ε : ℤˣ, ∀ r x, E₀ r (((P r).map Φ').hom x) =
          (ε : ℤ) • ((Kh m' r).hom.baseChange GaussianInt) (E₁ r x)) ∧
        ∀ r : ℤ, (P r).map Φ ≫ (P r).map Φ' = 𝟙 _ := by
  intro Kh part disC shift K P
  obtain ⟨κ, hκ⟩ := Canon.ClarkMorrisonWalker.exists_drawnComparison
  have hP := Knot.isMovieClosed_isPruned hκ (fun hk h => Knot.IsSaddleStep.isPruned hκ hk h)
  obtain ⟨C', hCC', hC'⟩ := hC
  refine ⟨fun _ _ _ _ _ h₁ h₂ =>
      ⟨h₁.homologyMap_eq_or_neg so h₂, fun hS => h₁.map_part_le so hS⟩,
    ClarkMorrisonWalker.nonempty_diagramChoice L₀,
    ClarkMorrisonWalker.nonempty_diagramChoice L₁, fun D₀ D₁ => ?_⟩
  obtain ⟨hex, hex', E₀, E₁, hE₀, hE₁, hall⟩ :=
    Knot.LinkCobordism.IsRibbonConcordance.leftInverse_of_isMovieClosed so hκ hP hCC' hC' D₀ D₁
  refine ⟨hex, hex', E₀, E₁, hE₀, hE₁, fun m m' hm hm' => ?_⟩
  obtain ⟨hdeg, hid, hinj, hval⟩ := hall m m' hm hm'
  refine ⟨hdeg, hid, hinj, fun i j => ?_, hval⟩
  refine Submodule.exists_disjoint_sup_map_eq_of_comp (hdeg i j).1 (hdeg i j).2 ?_
  rcases hid with h | h
  · exact Or.inl fun a => congr($(h i).hom a)
  · exact Or.inr fun a => congr($(h i).hom a)

end KhovanovB
