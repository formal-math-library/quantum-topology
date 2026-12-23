import Canon.LanglandsStatement.HeckeFunctorsAct.Statements
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsTheory.Hecke.DetLineExists
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.IdentifiesFibre
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.TrivialColour
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Iteration
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.TargetAdjointable
import Canon.Lemmas.SatakeTheory.HeckeAction.Proofs.SatakeFamily
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ScalarEdges

/-!
# Hecke functors compose: the proof

The statement follows from the laws of relative determinants of runs, the automorphic family of a
reductive group, the action of unit colours and the comparison of Hecke operations over the locus
where the points are disjoint.

See more: Gaitsgory's outline for GL(2), 4.4.

## Main results

* `LanglandsStatement.hecke_functors_act_proved`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite Limits ClassicalLanglands DerivedGeometry SSet InfinityCat

namespace LanglandsStatement

open SymmetricMonoidalInfinityCategory HeckeActionOperad SatakeTheory
open scoped TensorProduct

/-- **Hecke functors compose**, proved.

Route: Gaitsgory's outline, 4.4.2, asserts the action and cites no proof of it.  The determinant
line is `LanglandsTheory.exists_detLine` and its ratio along modifications is
`LanglandsTheory.exists_isDetRatio`, from the laws of relative determinants of runs.  Push-forward
along `h'` is `SatakeTheory.Hecke.heckePushforward_clauses`.  The automorphic family is coCartesian by
`LanglandsTheory.Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive`, so the operations
act (`SatakeTheory.isHeckeAction_satakeFamily`) and their squares have canonical equivalences
(`SatakeTheory.nonempty_canonicalEquivalence_under`).  Restriction to the disjoint locus keeps
transports (`SatakeTheory.isCoCartesianEdge_restrict`), and there a colour in two clusters has the
modifications of the two colours, so the comparison of iterated functors is that of the exterior
products (`SatakeTheory.exists_isPullPushOf_disjointRestriction`).  A colour of a trivial
representation is that of the unit section (`LanglandsTheory.exists_equiv_unitColour_of_trivial`), so
units act as the projection for every number of points once they do for one
(`LanglandsTheory.isUnitalAt_satakeFamily_of_actsAsProjection`).  For one point that colour is acyclic
off trivial modifications and idempotent of class one on them, so it acts as the projection
(`SatakeTheory.HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap`).
Departures: the functors are transports in one coCartesian family over an operad of colours, so
their composites are compared by universality, not by composing correspondences; the unit's
colour is identified from the values of the Satake functor at rational points and idempotence,
not assumed to be the delta crystal. -/
theorem hecke_functors_act_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : CanonicalSquareRoot X.hom)
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd) :
    let G := hopfGroup k H
    (∃ L : StackLine (bunStack X G), IsDetLine L) ∧
    ∀ (L : StackLine (bunStack X G)), IsDetLine L →
      (∃ χ : RatioFamily.{u, u + 1} L, IsDetRatio @χ) ∧
      (∀ n : ℕ, let ι := ULift.{u} (Fin n)
          ∀ (Hl : ClassicalPrestack k) (ρ : StackLine Hl)
          (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ Hl.toBasedCategory)
          (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
            (L.pullback (heckeModified X G ι)))
          (T : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T.hom)
          (g : (pointsStack T PUnit.{u+1}).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory),
          let T₀ := pointsStack T PUnit.{u+1}
          let target := heckeGerbeTarget L ρ r g φ
          let pull {Y Z : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :=
            Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)
          HasLinearLeftAdjoint (Prestack.qcohProj _) (Prestack.qcohProj _)
              (Prestack.pullback (ClassicalPrestack.deRhamMap target)) ∧
            LeftAdjointRestricts (pull target)
              (heckeTwisted L ρ r g) (halfTwistedProd L T₀) ∧
            ∀ (T' : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T'.hom)
              (t : (pointsStack T' PUnit.{u+1}).toBasedCategory ⥤ᵇ T₀.toBasedCategory),
              LeftAdjointsCommute (pull target)
                (pull (heckeGerbeTarget L ρ r (t.comp g) φ))
                (pull (heckeGerbeBaseChange L ρ r g t))
                (pull (rootGerbeBaseChange L t))) ∧
      ∀ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ)
        (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
        ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
          IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
          let colours := globalAutomorphicFamily.keepColours @χ hχ
          let p := pullback.fst colours S ≫ globalAutomorphicFamily.proj @χ hχ
          let canonical {a b b' c : HeckeActionOperad.{u + 1}} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b')
              (g' : b' ⟶ c) :=
            let e {x y : Under a} (h : x ⟶ y) := nerve.edgeMk h
            (w : f' ≫ g' = f ≫ g) ×' (d : Edge _ _) ×
              (σ : Edge.CompStruct (e (Under.homMk f : Under.mk (𝟙 a) ⟶ Under.mk f))
                (e (Under.homMk g : Under.mk f ⟶ Under.mk (f ≫ g))) d) ×
              (σ' : Edge.CompStruct (e (Under.homMk f' : Under.mk (𝟙 a) ⟶ Under.mk f'))
                (e (Under.homMk g' w : Under.mk f' ⟶ Under.mk (f ≫ g))) d) ×
              CanonicalEquivalence (@pullback.snd _ _ _ _ _ p (nerveMap (Under.forget a))
                (functorCategoryHasLimit _)) σ σ'
          IsHeckeAction p (representationFamily.proj X BG) (pullback.snd colours S)
            (fun n v => ∃ V : PowerRepresentation k Hd (n + 1), Module.finrank k V.carrier = 1 ∧
              (∀ i x, V.coact i x = x ⊗ₜ[k] 1) ∧ IsGivenByRepresentation X η n V v) ∧
          (∀ (n m : ℕ) (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q),
            Nonempty (canonical (heckeMap n) (moduleDiagonal q) (colourDiagonal q hq)
              (heckeMap m))) ∧
          ∀ n m : ℕ,
            ∃ (E : canonical (convolveMap n m) (heckeMap (n + m + 1)) (actFirstMap n m)
                (actSecondMap n m))
              (D : canonical (convolveMap n m) (disjointMap n m) (exteriorMap n m) (𝟙 _)),
              E.2.2.2.2.IsPullPushOf D.2.2.2.2
                (disjointRestriction @χ hχ (pairObject n m) (pullback.fst colours S)) := by
  refine ⟨LanglandsTheory.exists_detLine H X, fun L hL => ⟨LanglandsTheory.exists_isDetRatio hG hL,
    fun n Hl ρ r φ T hT g => SatakeTheory.Hecke.heckePushforward_clauses hG L ρ r g φ, ?_⟩⟩
  intro χ hχ BG η hη S hS colours p canonical
  obtain ⟨hD, hC⟩ := LanglandsTheory.leftFibrations_chains (X := X) hG
  have hA := LanglandsTheory.Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have h := isHeckeAction_satakeFamily hχ hS.1 (hC L χ hχ) hD hA
    (fun _ => isCoCartesianEdge_keepScalars hG χ hχ)
    (fun n v ⟨_, _, _, hv, _⟩ => hv.trans (ComposableArrows.ext₀ rfl))
    (LanglandsTheory.isUnitalAt_satakeFamily_of_actsAsProjection hχ (hC L χ hχ) hD hA hS.1
      (fun n v hv => LanglandsTheory.exists_equiv_unitColour_of_trivial hη n v hv)
      (SatakeTheory.HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ
        (hC L χ hχ) hD hA))
  exact ⟨h, fun n m q hq => nonempty_canonicalEquivalence_under h.isCoCartesianFibration
    (LanglandsSpectral.heckeMap_comp_moduleDiagonal q hq).symm,
    exists_isPullPushOf_disjointRestriction hG h.isCoCartesianFibration
      fun e he => (isUniversalGlobalEdge_fst_of_reductive hG χ hχ hS.1 he).2⟩

end LanglandsStatement
