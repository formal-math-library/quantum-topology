/-
Functoriality of disoriented Khovanov homology: the proof.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Agreement
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AllReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AssemblyOne
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AssemblySphere
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DiagramHomology
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.ClarkMorrisonWalker.Functoriality.Statements

/-!
# Functoriality of disoriented Khovanov homology

Every step of a movie has a reading by steps between the codes with fixed slots, so the value of a
presenting movie is that of its cobordism, and the clauses of the theorem follow.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold TensorProduct
open Metric

namespace ClarkMorrisonWalker

attribute [local instance 10000] CategoryStruct.toQuiver

/-- **Disoriented Khovanov homology is functorial.**

Route: every step of a movie has the maps of a step of the codes with fixed slots
(`hasStepReading_of_thirdMove`): births, deaths, saddles and relabellings directly, the first and
second moves by `hasMoveStepReading_r1Inv` and `hasMoveStepReading_r2Inv`, the third moves by
`hasMoveStepReading_r3`, the moves backwards by reading them in reverse.  So a movie has the value
of the cobordism that it presents (`stepValues_of_hasStepReading`), and from this follow the
functor on cobordisms (`exists_linkKh`), the maps of isotopies in the 3-sphere
(`exists_sphereFunctor`) and the agreement with Khovanov homology
(`exists_equiv_khovanovHomology_of_values`); the grading and the Euler characteristic are
`recordHomology_bigraded`.  Departure: the sign is not checked movie move by movie move as in the
paper's Section 3, so neither the theorem of Carter and Saito, that movie moves suffice, nor the
duality of tangles and the count of maps between them are used.  In their place a cobordism
between drawn links has one value, isotopic cobordisms the same
(`Canon.LinkCobordism.IsDisorientedValue.eq`): an isotopy is cut into changes in one window each
(`Canon.LinkHomology.normalised_eq_windingCycle`); the maps of steps are compared with the formal
maps of Bar-Natan's complex, whose functoriality up to sign
(`Canon.LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary`) fixes them up to a unit, and
their values at the oriented resolutions fix that unit. -/
theorem disorientedKhovanov_functorial_proved :
    ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
    let C := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt gaussianI).1
    let s := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt gaussianI).2
    let K := fun X => (HomotopyCategory.quotient _ _).obj (C X)
    let P := khHomologyFunctor GaussianInt gaussianI
    (∀ L : Knot.LinkCob, Nonempty (DiagramChoice L.2)) ∧
    (∀ D : ∀ L : Knot.LinkCob, DiagramChoice L.2,
      let X := fun L => (D L).diagram
      ∃ Kh : ∀ L M : Knot.LinkCob, (L ⟶ M) → (K (X L) ⟶ K (X M)),
        (∀ L, Kh L L (𝟙 L) = 𝟙 _) ∧
        (∀ L M N f g, Kh L N (f ≫ g) = Kh L M f ≫ Kh M N g) ∧
        ∀ L M (S : Knot.LinkCobordism L.2 M.2),
          let F := Kh L M (Quot.mk _ S : L ⟶ M)
          let χ := AlgebraicTopology.eulerCharacteristic S.surface
          (∃ m, IsPresentedBy (D L) (D M) S m) ∧
          (∀ m, IsPresentedBy (D L) (D M) S m → IsMovieValue m F) ∧
          IsHomogeneousClass F (s (X L)) (s (X M)) χ ∧
          (∀ r j, (homologyPart (C (X L)) (s (X L)) r j).map ((P r).map F).hom ≤
            homologyPart (C (X M)) (s (X M)) r (j + χ)) ∧
          (S.IsTrack → IsIso F ∧ IsHomogeneousClass F (s (X L)) (s (X M)) 0)) ∧
    (∀ n (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Nonempty (SphereDiagramChoice L)) ∧
    (∀ n, let Lk := Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n
      ∀ D : ∀ L : Lk, SphereDiagramChoice L,
      let X := fun L : Lk => (D L).diagram
      ∃ Kh : ∀ L M : Lk, Knot.Link.Isotopy L M → (K (X L) ⟶ K (X M)),
        (∀ (L M : Lk) f g, Knot.Link.Isotopy.IsIsotopic f g → Kh L M f = Kh L M g) ∧
        (∀ L : Lk, Kh L L (.refl L) = 𝟙 _) ∧
        (∀ (L M N : Lk) f g, Kh L N (f.trans g) = Kh L M f ≫ Kh M N g) ∧
        ∀ (L M : Lk) f,
          (∃ m, IsSpherePresentedBy (D L) (D M) f m) ∧
          (∀ m, IsSpherePresentedBy (D L) (D M) f m → IsMovieValue m (Kh L M f)) ∧
          IsIso (Kh L M f) ∧ IsHomogeneousClass (Kh L M f) (s (X L)) (s (X M)) 0) ∧
    (∀ X, Knot.Frame (OrientedTangleDiagram.toCode X) →
      (∀ r, DirectSum.IsInternal fun j => homologyPart (C X) (s X) r j) ∧
      {p : ℤ × ℤ | homologyPart (C X) (s X) p.1 p.2 ≠ ⊥}.Finite ∧
      (∀ r j, Module.Finite GaussianInt (homologyPart (C X) (s X) r j)) ∧
      Module.gradedEulerChar GaussianInt (fun r j => homologyPart (C X) (s X) r j) =
        LinkPoly.unnormalizedJones X.toCode.1 X.toCode.2) ∧
    ∃ E : ∀ X, Knot.Frame (OrientedTangleDiagram.toCode X) → ∀ r, (P r).obj (K X) ≃ₗ[GaussianInt]
        GaussianInt ⊗[ℤ] (khovanovHomology X Fin.instLinearOrder (so X) r).carrier,
      (∀ X F r j, (homologyPart (C X) (s X) r j).map (E X F r).toLinearMap =
        (khovanovHomologyPart X Fin.instLinearOrder (so X) r j).baseChange GaussianInt) ∧
      ∀ X Y F G (m : Movie X Y) J (S : Knot.LinkCobordism F.link G.link),
        m.toKnot.Represents F J G S → S.IsTrack → ∀ Φ : K X ⟶ K Y, IsMovieValue m Φ →
          ∃ ε : ℤˣ, ∀ r (x : (P r).obj (K X)), E Y G r (((P r).map Φ).hom x) =
            (ε : ℤ) • ((m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
              r).hom.baseChange GaussianInt) (E X F r x) := by
  intro so C t K P
  have hread : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y), HasStepReading σ :=
    hasStepReading_of_thirdMove hasMoveStepReading_r3
  refine ⟨fun L => nonempty_diagramChoice L.2, fun D => exists_linkKh hread D,
    fun n L => nonempty_sphereDiagramChoice L, fun n => exists_sphereFunctor hread n,
    fun X F => recordHomology_bigraded X F,
    exists_equiv_khovanovHomology_of_values so fun m F J G S hm φ hφ => ?_⟩
  exact ((stepValues_of_hasStepReading hread).movie m F J G S hm).2 φ hφ

end ClarkMorrisonWalker

end
