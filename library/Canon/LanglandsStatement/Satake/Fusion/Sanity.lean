import Canon.LanglandsStatement.Satake.Fusion
import Canon.LanglandsSatake.Torus.Convolve.Sanity
import Canon.LanglandsStatement.Satake.Fusion.Product.Sanity
import Canon.Lemmas.StatementNotions.SatakeTorus.FusionUnique
import Canon.Lemmas.LanglandsSatake.Torus.FusionDetermined

/-!
# Tests for the commutativity constraint of fusion for a torus

On cohomology the constraint is the exchange of the factors, without a sign.  It is the limit of the
exchange over pairs of different points of the curve and does not depend on the curve.  It is the
braiding of a symmetric monoidal category, so natural and compatible with the associativity of the
convolution.  Exactly one family of isomorphisms is given by fusion, and minus it is not.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DirectSum Limits

namespace LanglandsStatement.Satake.FusionConstraintTests

open LanglandsSatake LanglandsSatake.Torus FusionTests
open scoped Classical

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] {A B : TorusSatakeCat k M}

section Curve

variable (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [ConnectedSpace X.left]

/-- **On cohomology the constraint is `v ⊗ w ↦ w ⊗ v`**, with no sign. -/
theorem deRhamCohomology_map_tmul {a b : TorusGrassmannianPoints k M} (v : (stalks k M).obj A a)
    (w : (stalks k M).obj B b) :
    (TorusSatakeCat.deRhamCohomology.map (fusionConstraint X A B).hom).hom
        (pairToConvolution A B (lof k _ _ (a, b) (v ⊗ₜ[k] w))) =
      pairToConvolution B A (lof k _ _ (b, a) (w ⊗ₜ[k] v)) :=
  (LinearMap.congr_fun (deRhamCohomology_map_fusionConstraint X A B) _).trans
    (congrArg (pairToConvolution B A) (exchangeFactors_tmul v w))

/-- **It is the only isomorphism with this effect on cohomology.** -/
theorem eq_fusionConstraint {c : convolve A B ≅ convolve B A}
    (hc : ∀ (a b : TorusGrassmannianPoints k M) (v : (stalks k M).obj A a)
      (w : (stalks k M).obj B b), (TorusSatakeCat.deRhamCohomology.map c.hom).hom
        (pairToConvolution A B (lof k _ _ (a, b) (v ⊗ₜ[k] w))) =
          pairToConvolution B A (lof k _ _ (b, a) (w ⊗ₜ[k] v))) :
    c = fusionConstraint X A B := by
  refine LanglandsStatement.eq_fusionConstraint X (DirectSum.linearMap_ext k fun p => ?_)
  refine TensorProduct.ext' fun v w => (hc p.1 p.2 v w).trans ?_
  exact congrArg (pairToConvolution B A) (exchangeFactors_tmul v w).symm

attribute [local instance] zariskiTopologyPoints in
variable {X} in
/-- **The constraint is the limit of the exchange over different points**: if over those the section
`g` of the fusion product of `B` and `A` is the exchange of the section `f` of that of `A` and `B`,
then over two equal points it is the image of `f` under the constraint. -/
theorem deRhamCohomology_map_of_eq_exchange {f : PairPoint M X → pairCohomology A B}
    {g : PairPoint M X → pairCohomology B A} (hf : IsFusionProductSection A B f Set.univ)
    (hg : IsFusionProductSection B A g Set.univ) (h : ∀ y : PairPoint M X,
      y.coordinate false ≠ y.coordinate true → g y = exchangeFactors A B (f y.exchange))
    (y : PairPoint M X) : (TorusSatakeCat.deRhamCohomology.map (fusionConstraint X A B).hom).hom
      (pairToConvolution A B (f y.exchange)) = pairToConvolution B A (g y) :=
  (LinearMap.congr_fun (deRhamCohomology_map_fusionConstraint X A B) _).trans
    (congrArg (pairToConvolution B A)
      (eqOn_exchangeFactors isOpen_univ hf hg (fun y _ => h y) (Set.mem_univ y)).symm)

/-- **The constraint is the braiding of a symmetric monoidal category.** -/
theorem exists_symmetricCategory :
    letI := convolutionMonoidal k M
    ∃ _ : SymmetricCategory (TorusSatakeCat k M),
      ∀ A B : TorusSatakeCat k M, β_ A B = fusionConstraint X A B :=
  letI := convolutionMonoidal k M
  ⟨plainConvolutionSymmetric k M, fun A B => LanglandsStatement.eq_fusionConstraint X
    (pairToConvolution_comp_exchangeFactors A B).symm⟩

/-- Exchanging twice changes nothing. -/
theorem fusionConstraint_trans :
    fusionConstraint X A B ≪≫ fusionConstraint X B A = Iso.refl (convolve A B) := by
  let := convolutionMonoidal k M
  obtain ⟨_, h⟩ := exists_symmetricCategory (M := M) X
  rw [← h, ← h]
  exact Iso.ext (SymmetricCategory.symmetry A B)

/-- The constraint does not depend on the curve. -/
theorem fusionConstraint_eq (Y : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 Y.hom]
    [IsSeparated Y.hom] [ConnectedSpace Y.left] :
    fusionConstraint X A B = fusionConstraint Y A B :=
  LanglandsStatement.eq_fusionConstraint Y (deRhamCohomology_map_fusionConstraint X A B)

/-- The constraint of one curve is given by fusion. -/
theorem isTorusFusion_fusionConstraint :
    IsTorusFusion fun A B : TorusSatakeCat k M => fusionConstraint X A B :=
  isTorusFusion_iff_map_comp.2 (deRhamCohomology_map_fusionConstraint X)

attribute [local instance] zariskiTopologyPoints in
/-- **One curve determines the isomorphism**: if the exchange over the pairs of different points
extends over the diagonal as `c`, then `c` is the constraint. -/
theorem eq_fusionConstraint_of_extends {c : convolve A B ≅ convolve B A}
    (hc : ∀ f : PairPoint M X → pairCohomology A B, IsFusionProductSection A B f Set.univ →
      ∃ g, IsFusionProductSection B A g Set.univ ∧ ∀ y,
        (y.coordinate false ≠ y.coordinate true → g y = exchangeFactors A B (f y.exchange)) ∧
        (y.coordinate false = y.coordinate true → pairToConvolution B A (g y) =
          (TorusSatakeCat.deRhamCohomology.map c.hom).hom
            (pairToConvolution A B (f y.exchange)))) :
    c = fusionConstraint X A B :=
  eq_of_map_eq_exchangeFactors X fun v y hy => by
    obtain ⟨g, hg, h⟩ := hc _ (isFusionProductSection_filter v Set.univ)
    have hy' : y.exchange.coordinate false = y.exchange.coordinate true := by
      rw [(coordinate_exchange y).1, (coordinate_exchange y).2, hy]
    have e := deRhamCohomology_map_of_eq_exchange (isFusionProductSection_filter v Set.univ) hg
      (fun y => (h y).1) y.exchange
    rw [(h y.exchange).2 hy', PairPoint.exchange_exchange] at e
    exact e.symm

end Curve

variable {c : ∀ A B : TorusSatakeCat k M, convolve A B ≅ convolve B A}

/-- **A family is given by fusion exactly if every curve gives it.** -/
theorem isTorusFusion_iff : IsTorusFusion c ↔ ∀ (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    (A B : TorusSatakeCat k M), c A B = fusionConstraint X A B := by
  refine ⟨fun h X _ _ _ A B => LanglandsStatement.eq_fusionConstraint X (h A B).2, fun h => ?_⟩
  have := connectedSpace_affineLine k
  have := isSeparated_affineLine k
  have : SmoothOfRelativeDimension 1 (affineLine k).hom :=
    AffineLine.smoothOfRelativeDimension_toBase k
  rw [show c = fun A B => fusionConstraint (affineLine k) A B from funext₂ (h (affineLine k))]
  exact isTorusFusion_fusionConstraint (affineLine k)

/-- **Exactly one constraint is given by fusion.** -/
theorem existsUnique_isTorusFusion :
    ∃! c : ∀ A B : TorusSatakeCat k M, convolve A B ≅ convolve B A, IsTorusFusion c :=
  have h := isTorusFusion_plainConvolutionSymmetric k M
  ⟨_, h, fun _ hc => funext₂ fun A B => StatementNotions.SatakeTorus.eq_of_isTorusFusion hc h A B⟩

/-- Minus the identity of an object. -/
def negIso (A : TorusSatakeCat k M) : A ≅ A :=
  (stalksFullyFaithful (k := k) (M := M)).preimageIso
    (GradedObject.isoMk _ _ fun _ => ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩)

/-- **The exchange with a sign is not given by fusion.** -/
theorem not_isTorusFusion_neg [CharZero k] (hc : IsTorusFusion c) :
    ¬ IsTorusFusion fun A B : TorusSatakeCat k M => c A B ≪≫ negIso _ := by
  intro h
  let D := convolve (TorusSatakeCat.delta (k := k) (M := M) 0) (TorusSatakeCat.delta 0)
  have h₁ : (negIso D).hom = 𝟙 D := by
    have := congrArg Iso.hom (StatementNotions.SatakeTorus.eq_of_isTorusFusion h hc
      (TorusSatakeCat.delta 0) (TorusSatakeCat.delta 0))
    rwa [Iso.trans_hom, ← cancel_epi (c _ _).inv, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at this
  obtain ⟨e⟩ := ConvolveTests.nonempty_stalks_convolve_delta (k := k) (M := M) 0 0
  have h₂ : -𝟙 ((stalks k M).obj D (0 + 0)) = 𝟙 _ := by
    have := congrArg (fun i : D ⟶ D => (stalks k M).map i (0 + 0)) h₁
    rw [negIso, Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
      CategoryTheory.Functor.map_id] at this
    exact this
  have h₃ : (2 : k) • 𝟙 ((stalks k M).obj D (0 + 0)) = 0 := by
    rw [two_smul]
    nth_rw 1 [← h₂]
    exact neg_add_cancel _
  have hz := ((IsZero.iff_id_eq_zero _).2
    ((smul_eq_zero.1 h₃).resolve_left two_ne_zero)).of_iso e.symm
  have := ModuleCat.subsingleton_of_isZero hz
  exact one_ne_zero (α := k) (Subsingleton.elim _ _)

end LanglandsStatement.Satake.FusionConstraintTests

end
