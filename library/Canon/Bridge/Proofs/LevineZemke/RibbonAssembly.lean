/-
Ribbon concordances: a left inverse on Khovanov homology, given that pruning is closed.
-/
import Canon.Bridge.Proofs.LevineZemke.Assembly
import Canon.Bridge.Proofs.LevineZemke.Concordance.Euler

/-!
# Ribbon concordances and the left inverse

When being pruned by a graph of births and saddles is closed under isotopy, elementary cobordisms
without deaths and stacks, a ribbon concordance carried to the frames of chosen diagrams is pruned,
and its graph is rooted, of Euler characteristic zero.  So the reverse is a left inverse on
Khovanov homology.

## Main results

* `Knot.LinkCobordism.IsRibbonConcordance.leftInverse_of_isMovieClosed`;
* `ClarkMorrisonWalker.IsPresentedBy.of_isotopicB`: presentations pass along isotopies.
-/

noncomputable section

open CategoryTheory
open scoped Manifold TensorProduct
open BarNatan (OrientedTangleDiagram khovanovTQFT GradedModuleCatB)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI)
open ClarkMorrisonWalker (DiagramChoice IsPresentedBy IsMovieValue recordClass gaussianI
  homologyPart khHomologyFunctor map_recordHomologyEquiv_homologyPart recordComplex
  recordHomologyEquiv recordShifts)

/-- A movie that presents a cobordism presents every one isotopic to it. -/
theorem ClarkMorrisonWalker.IsPresentedBy.of_isotopicB {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {D : DiagramChoice L}
    {D' : DiagramChoice L'} {C C' : Knot.LinkCobordism L L'}
    {m : BarNatan.Movie D.diagram D'.diagram} (h : IsPresentedBy D D' C m)
    (hC : C.IsotopicB C') : IsPresentedBy D D' C' m := by
  obtain ⟨J, S, hp, hm, hiso⟩ := h
  exact ⟨J, S, hp, hm, hiso.comp (hC.stack_left _)⟩

namespace Knot.LinkCobordism

/-- **A ribbon concordance has its reverse as left inverse on Khovanov homology**, and so has
every cobordism isotopic to it, given that pruning is closed under movies without deaths. -/
theorem IsRibbonConcordance.leftInverse_of_isMovieClosed
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {κ : ∀ D : Canon.DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) D.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ D : Canon.DrawnDiagram,
      (∀ B, (κ D).IsColouredAt (Canon.LinkHomology.windingColour D) B) ∧
        (κ D).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram D.diagram).orientedLayer.1
          (Canon.LinkHomology.windingCycle D).colour)
    (hP : IsMovieClosed (fun F G S => IsPruned κ F G S) False)
    {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {C : LinkCobordism L₀ L₁}
    {C' : LinkCobordism L₀ L₁} (hCC' : C.IsotopicB C') (hC : C'.IsRibbonConcordance)
    (D₀ : DiagramChoice L₀) (D₁ : DiagramChoice L₁) :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : BarNatan.Movie X Y) (i : ℤ) =>
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
    let P := khHomologyFunctor GaussianInt gaussianI
    (∃ m, IsPresentedBy D₀ D₁ C m) ∧ (∃ m', IsPresentedBy D₁ D₀ C.reverse m') ∧
    ∃ (E₀ : ∀ r, (P r).obj (recordClass D₀.diagram) ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ]
        (BarNatan.khovanovHomology D₀.diagram Fin.instLinearOrder (so D₀.diagram) r).carrier)
      (E₁ : ∀ r, (P r).obj (recordClass D₁.diagram) ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ]
        (BarNatan.khovanovHomology D₁.diagram Fin.instLinearOrder (so D₁.diagram) r).carrier),
    (∀ r j : ℤ, (homologyPart (recordComplex GaussianInt gaussianI D₀.diagram)
          (recordShifts GaussianInt gaussianI D₀.diagram) r j).map (E₀ r).toLinearMap =
       (BarNatan.khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) r j).baseChange
          GaussianInt) ∧
    (∀ r j : ℤ, (homologyPart (recordComplex GaussianInt gaussianI D₁.diagram)
          (recordShifts GaussianInt gaussianI D₁.diagram) r j).map (E₁ r).toLinearMap =
       (BarNatan.khovanovHomologyPart D₁.diagram Fin.instLinearOrder (so D₁.diagram) r j).baseChange
          GaussianInt) ∧
    ∀ m m', IsPresentedBy D₀ D₁ C m → IsPresentedBy D₁ D₀ C.reverse m' →
      (∀ i j : ℤ,
        (BarNatan.khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j).map
            (Kh m i).hom ≤
          BarNatan.khovanovHomologyPart D₁.diagram Fin.instLinearOrder (so D₁.diagram) i j ∧
        (BarNatan.khovanovHomologyPart D₁.diagram Fin.instLinearOrder (so D₁.diagram) i j).map
            (Kh m' i).hom ≤
          BarNatan.khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j) ∧
      ((∀ i : ℤ, Kh m i ≫ Kh m' i = 𝟙 _) ∨ ∀ i : ℤ, Kh m i ≫ Kh m' i = -𝟙 _) ∧
      (∀ i : ℤ, Function.Injective (Kh m i).hom) ∧
      (∃ Φ : recordClass D₀.diagram ⟶ recordClass D₁.diagram, IsMovieValue m Φ) ∧
      (∃ Φ' : recordClass D₁.diagram ⟶ recordClass D₀.diagram, IsMovieValue m' Φ') ∧
      ∀ (Φ : recordClass D₀.diagram ⟶ recordClass D₁.diagram)
        (Φ' : recordClass D₁.diagram ⟶ recordClass D₀.diagram),
        IsMovieValue m Φ → IsMovieValue m' Φ' →
        (∃ ε : ℤˣ, ∀ r x, E₁ r (((P r).map Φ).hom x) =
          (ε : ℤ) • ((Kh m r).hom.baseChange GaussianInt) (E₀ r x)) ∧
        (∃ ε : ℤˣ, ∀ r x, E₀ r (((P r).map Φ').hom x) =
          (ε : ℤ) • ((Kh m' r).hom.baseChange GaussianInt) (E₁ r x)) ∧
        ∀ r, (P r).map Φ ≫ (P r).map Φ' = 𝟙 _ := by
  intro Kh P
  refine ⟨D₀.exists_isPresentedBy D₁ C, D₁.exists_isPresentedBy D₀ C.reverse,
    fun r => recordHomologyEquiv so κ D₀.diagram D₀.frame r,
    fun r => recordHomologyEquiv so κ D₁.diagram D₁.frame r,
    fun r j => map_recordHomologyEquiv_homologyPart so κ D₀.diagram D₀.frame r j,
    fun r j => map_recordHomologyEquiv_homologyPart so κ D₁.diagram D₁.frame r j,
    fun m m' hm hm' => ?_⟩
  replace hm := hm.of_isotopicB hCC'
  replace hm' := hm'.of_isotopicB hCC'.reverse
  obtain ⟨g, hlab, heuler, hpull⟩ := hC.of_isMovieClosed hP D₀ D₁
  have h₀ := Link.Isotopy.isTrackOf_track D₀.isotopy D₀.components fun _ _ => rfl
  have h₁ := Link.Isotopy.isTrackOf_track D₁.isotopy D₁.components fun _ _ => rfl
  exact ClarkMorrisonWalker.leftInverse_of_hasPullback so hκ hpull
    (hC.1.pullback_one_tracks h₀ h₁ hlab heuler) (hC.1.eulerCharacteristic_tracks h₀ h₁) hm hm'

end Knot.LinkCobordism

end
