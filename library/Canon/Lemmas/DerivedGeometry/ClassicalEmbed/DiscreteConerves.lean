import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.InfinityCat.CoCartesianConerve
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NervePowerFunctor
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ConerveComponents

/-!
# Conerves of étale coverings of discrete animated algebras

The Čech conerve of an étale covering of commutative algebras is, read on discrete animated
algebras, an augmented Čech conerve: its terms are étale over the augmentation, so their edges are
coCartesian for `π₀` and maps out of them are read on components.

## Main results

* `DerivedGeometry.IsEtaleConerve.etale_term`: the terms are étale.
* `DerivedGeometry.isEtale_ofAlgebra`, `DerivedGeometry.isFaithfullyFlat_ofAlgebra`: edges of
  discrete animated algebras.
* `DerivedGeometry.IsEtaleConerve.isAugmentedCechConerve_ofAlgebra`: the discrete conerve.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace IsEtaleConerve

variable {F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k}

/-- Adding a vertex to a term of a conerve is a pushout over the augmentation. -/
theorem isPushout_succ (hF : IsEtaleConerve F) (n : ℕ) :
    IsPushout (F.map (WithInitial.starInitial.to (WithInitial.of ⦋n⦌))) (conerveAugmentation F)
      (F.map (WithInitial.incl.map (SimplexCategory.δ (Fin.last (n + 1)))))
      (F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))) := by
  have hv : ∀ i : Fin (n + 1),
      SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ SimplexCategory.δ (Fin.last (n + 1)) =
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.castSucc := fun i =>
    (SimplexCategory.const_comp _ _ _).trans (congrArg (SimplexCategory.const _ _)
      (Fin.succAbove_last_apply i))
  have haug : ∀ {m : AugmentedSimplexCategory} (v : WithInitial.of ⦋0⦌ ⟶ m),
      conerveAugmentation F ≫ F.map v = F.map (WithInitial.starInitial.to m) := fun v =>
    (F.map_comp _ _).symm.trans (congrArg F.map (WithInitial.starInitial.hom_ext _ _))
  refine ⟨⟨?_⟩, ⟨PushoutCocone.isColimitAux' _ fun c => ?_⟩⟩
  · exact ((F.map_comp _ _).symm.trans
      (congrArg F.map (WithInitial.starInitial.hom_ext _ _))).trans (haug _).symm
  · let g : Fin (n + 2) → (F.obj (WithInitial.of ⦋0⦌) ⟶ c.pt) :=
      Fin.lastCases c.inr fun i =>
        F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ c.inl
    have hg : ∀ i, conerveAugmentation F ≫ g i =
        F.map (WithInitial.starInitial.to (WithInitial.of ⦋n⦌)) ≫ c.inl := fun i => by
      induction i using Fin.lastCases with
      | last => simp only [g, Fin.lastCases_last]; exact c.condition.symm
      | cast i =>
        simp only [g, Fin.lastCases_castSucc]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.inl) (haug _))
    let H := hF.existsUnique_desc (n + 1) c.pt g fun i j => (hg i).trans (hg j).symm
    let h := H.choose
    have hh := H.choose_spec.1
    have hu := H.choose_spec.2
    have hvF : ∀ (i : Fin (n + 1)) {T : CommAlgCat.{u} k}
        (m : F.obj (WithInitial.of ⦋n + 1⦌) ⟶ T),
        F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫
            F.map (WithInitial.incl.map (SimplexCategory.δ (Fin.last (n + 1)))) ≫ m =
          F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.castSucc)) ≫ m :=
      fun i T m => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) ((F.map_comp _ _).symm.trans
        (congrArg F.map ((WithInitial.incl.map_comp _ _).symm.trans
          (congrArg WithInitial.incl.map (hv i))))))
    have hl : F.map (WithInitial.incl.map (SimplexCategory.δ (Fin.last (n + 1)))) ≫ h = c.inl := by
      obtain ⟨u, -, huu⟩ := hF.existsUnique_desc n c.pt
        (fun i => F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ c.inl)
        fun i j => (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ c.inl) ((haug _).trans (haug _).symm)).trans (Category.assoc _ _ _))
      exact (huu _ fun i => ((hvF i h).trans (hh i.castSucc)).trans
        (Fin.lastCases_castSucc i)).trans (huu c.inl fun i => rfl).symm
    refine ⟨h, hl, (hh (Fin.last (n + 1))).trans Fin.lastCases_last,
      fun {m} hm₁ hm₂ => hu m fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [g, Fin.lastCases_last]
      exact hm₂
    | cast i =>
      simp only [g, Fin.lastCases_castSucc]
      exact (hvF i m).symm.trans (congrArg (_ ≫ ·) hm₁)

/-- **The terms of the conerve of an étale covering are étale over the augmentation.** -/
theorem etale_term (hF : IsEtaleConerve F) (x : AugmentedSimplexCategory) :
    (F.map (WithInitial.starInitial.to x)).hom.toRingHom.Etale := by
  rcases x with ⟨⟨n⟩⟩ | _
  · induction n with
    | zero => exact hF.etale
    | succ n ih =>
      have hs := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
        RingHom.Etale.isStableUnderBaseChange
      have hb : (F.map (WithInitial.incl.map
          (SimplexCategory.δ (Fin.last (n + 1))))).hom.toRingHom.Etale :=
        MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Etale)
          ((hF.isPushout_succ n).map (underlyingRing (k := k))) hF.etale
      have e : WithInitial.starInitial.to (WithInitial.of ⦋n + 1⦌) =
          WithInitial.starInitial.to (WithInitial.of ⦋n⦌) ≫
            WithInitial.incl.map (SimplexCategory.δ (Fin.last (n + 1))) :=
        WithInitial.starInitial.hom_ext _ _
      rw [e]
      have hc : (F.map (WithInitial.starInitial.to (WithInitial.of ⦋n⦌)) ≫
          F.map (WithInitial.incl.map
            (SimplexCategory.δ (Fin.last (n + 1))))).hom.toRingHom.Etale :=
        RingHom.Etale.stableUnderComposition _ _ ih hb
      refine Eq.mp ?_ hc
      exact congrArg (fun f : F.obj WithInitial.star ⟶ F.obj (WithInitial.of ⦋n + 1⦌) =>
        f.hom.toRingHom.Etale) (F.map_comp _ _).symm
  · rw [show F.map (WithInitial.starInitial.to WithInitial.star) = 𝟙 _ from
      (congrArg F.map (WithInitial.starInitial.hom_ext _ _)).trans (F.map_id _)]
    exact RingHom.Etale.of_bijective Function.bijective_id

end IsEtaleConerve

/-- An étale map of algebras gives an étale edge of discrete animated algebras. -/
theorem isEtale_ofAlgebra {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (hφ : φ.hom.toRingHom.Etale) :
    animatedAlgebras.IsEtale
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  refine ⟨⟨?_, DiscreteValues.isSemilinearBaseChange_discreteEdge φ⟩, ?_⟩
  · exact (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Flat.respectsIso).2
      (RingHom.Etale.iff_flat_and_formallyUnramified.1 hφ).1
  · exact (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Etale.respectsIso).2 hφ

/-- A faithfully flat map of algebras gives a faithfully flat edge of discrete animated
algebras. -/
theorem isFaithfullyFlat_ofAlgebra {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    animatedAlgebras.IsFaithfullyFlat
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  refine ⟨⟨?_, DiscreteValues.isSemilinearBaseChange_discreteEdge φ⟩, ?_⟩
  · exact (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Flat.respectsIso).2 hφ.flat
  · exact (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.FaithfullyFlat.respectsIso).2 hφ

variable [Algebra ℚ k]

/-- The edge of the augmentation of a discrete conerve. -/
abbrev discreteAugmentation (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) :
    SSet.Edge (X := (animatedAlgebras k : SSet.{u + 1}))
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (F.obj WithInitial.star)))
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (F.obj (WithInitial.of ⦋0⦌)))) :=
  (nerve.edgeMk (conerveAugmentation F)).map (animatedAlgebras.ofAlgebraFunctor k)

/-- **The conerve of an étale covering of algebras, read on discrete animated algebras, is an
augmented Čech conerve of an étale faithfully flat edge.** -/
theorem IsEtaleConerve.isAugmentedCechConerve_ofAlgebra
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k} (hF : IsEtaleConerve F) :
    animatedAlgebras.IsEtale (discreteAugmentation F).edge ∧
      animatedAlgebras.IsFaithfullyFlat (discreteAugmentation F).edge ∧
      IsAugmentedCechConerve (discreteAugmentation F)
        (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k) := by
  refine ⟨isEtale_ofAlgebra _ hF.etale, isFaithfullyFlat_ofAlgebra _ hF.faithfullyFlat, ?_⟩
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (animatedAlgebras.piZero k) :=
    innerFibration_of_quasicategory_nerve (animatedAlgebras.piZero k)
  let up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) := AsSmall.up
  let i := nerveOfAsSmall (CommAlgCat.{u} k) ≫ animatedAlgebras.ofAlgebraFunctor k
  have hiπ : InfinityCat.IsEquivalence (i ≫ animatedAlgebras.piZero k) := by
    obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_ofAlgebraFunctor_piZero (k := k)
    have hid : InfinityCat.IsEquivalence
        (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k) :=
      (isEquivalence_of_isIso
        (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))).of_areNaturallyEquivalent
        (AreNaturallyEquivalent.symm ⟨H, h₀, h₁, hH⟩)
    have : IsIso (nerveOfAsSmall (CommAlgCat.{u} k)) := ⟨nerveToAsSmall _, rfl, rfl⟩
    rw [Category.assoc]
    exact (isEquivalence_of_isIso _).comp hid
  obtain ⟨P, hP, hnat, hedge⟩ := exists_powerFunctor_nerve (Φ := F ⋙ up) fun n T g hg => by
    obtain ⟨h, hh, hu⟩ := hF.existsUnique_desc n (AsSmall.down.obj T) (fun j => (g j).down)
      fun j l => congrArg ULift.down (hg j l)
    exact ⟨⟨h⟩, fun j => ULift.ext _ _ (hh j), fun h' hh' =>
      ULift.ext _ _ (hu h'.down fun j => congrArg ULift.down (hh' j))⟩
  have h := isAugmentedCechConerve_comp_of_isCoCartesianEdge (i := i) hiπ hP hnat
    fun n y e he => by
      rw [hedge n y e he]
      have e' : (nerveOfAsSmall (CommAlgCat.{u} k)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (up.map (F.map (WithInitial.starInitial.to (conerveTerm n))))) =
            ComposableArrows.mk₁ (F.map (WithInitial.starInitial.to (conerveTerm n))) :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      have h := animatedAlgebras.isCoCartesianEdge_of_isEtale hT
        (e := (nerve.edgeMk (F.map (WithInitial.starInitial.to (conerveTerm n)))).map
          (animatedAlgebras.ofAlgebraFunctor k)) (isEtale_ofAlgebra _ (hF.etale_term _))
      exact Eq.mpr (congrArg (fun z => IsCoCartesianEdge (animatedAlgebras.piZero k)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) z)) e') h
  exact isAugmentedCechConerve_of_edge_eq
    (f := (nerve.edgeMk (up.map (conerveAugmentation F))).map i) (f' := discreteAugmentation F)
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
    (X := conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k) h

end DerivedGeometry

end
