import Canon.Bridge.Proofs.DerivedGeometry.LinearColimit.Colimit
import Canon.Bridge.Proofs.DerivedGeometry.LinearColimit.Values
import Canon.Bridge.Proofs.InfinityCat.Sifted.FiniteStages
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramVectors

/-!
# Maps out of a finite free module preserve sifted colimits of modules

For a diagram of modules of sifted shape, the simplices of the shape with a family of elements at
their first vertex map by a weak equivalence to the families of chains, as finite families of
vectors are a finitary functor. So the maps out of a module with a finite basis take the complex
of the diagram, which is its colimit, to a colimit of spaces.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Corollary 3.3.4.6.

## Main results

* `DerivedGeometry.isWeakEquivalence_elementsToChains`
* `DerivedGeometry.isColimitCocone_mapsOut_diagramComplexCocone`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CoherentNerve InfinityCat

noncomputable section

namespace InfinityCat.DiscretePoints

variable {A : Type} [Category.{u} A] {H : A ⥤ Type u}
  {G : A ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y} {L : SSet.{u}}
  {T : ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y}
  (Q : PointsLabelling G T L)

/-- A simplex with elements over its chain is a simplex with an element at its first vertex. -/
theorem bijective_elementAt (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun z : (Q.elements H).obj d =>
      (⟨z.1.1, elementAt Q z 0⟩ : Σ σ : L.obj d, H.obj ((Q.chain σ).obj 0)) := by
  refine ⟨fun z z' h => ?_, fun ⟨σ, u⟩ => ?_⟩
  · obtain ⟨hσ, hu⟩ := Sigma.mk.inj_iff.1 h
    have key : ∀ (el el' : H.Elements) (B B' : A) (e : el.1 = B) (e' : el'.1 = B'), B = B' →
        HEq (H.map (eqToHom e) el.2) (H.map (eqToHom e') el'.2) → el = el' := by
      rintro ⟨_, x⟩ ⟨_, x'⟩ B B' rfl rfl rfl hx
      simp only [eqToHom_refl, Functor.map_id_apply, heq_eq_eq] at hx
      rw [hx]
    exact Subtype.ext (Prod.ext hσ (PointsLabelling.elementsChain_ext _ _
      (z.2.trans ((congrArg Q.chain hσ).trans z'.2.symm))
      (key _ _ _ _ _ _ (congrArg (fun s => (Q.chain s).obj 0) hσ) hu)))
  · let s : ComposableArrows H.Elements d.unop.len :=
      { obj := fun i => ⟨(Q.chain σ).obj i,
          H.map ((Q.chain σ).map (homOfLE (Fin.zero_le i))) u⟩
        map := fun {i j} f => ⟨(Q.chain σ).map f,
          (Functor.map_comp_apply H _ _ u).symm.trans (congrArg (fun g => H.map g u)
            ((Q.chain σ).map_comp _ _).symm)⟩
        map_id := fun i => Subtype.ext ((Q.chain σ).map_id i)
        map_comp := fun f g => Subtype.ext ((Q.chain σ).map_comp f g) }
    refine ⟨⟨(σ, s), rfl⟩, congrArg (Sigma.mk σ) ?_⟩
    exact (Functor.map_id_apply H _ _).trans
      ((congrArg (fun g => H.map g u) ((Q.chain σ).map_id 0)).trans (Functor.map_id_apply H _ u))

end InfinityCat.DiscretePoints

namespace DerivedGeometry

variable {k : Type u} [Field k] {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}}
  (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k) {U : ModuleCat.{u} k} (ι : Type)

/-- The vectors at one member are the vectors of its module. -/
theorem bijective_formalIncl_single (X : Limits.FormalCoproduct.{u} 𝔄) (i : X.I) :
    Function.Bijective (formalIncl W (FiniteStages.single X i) PUnit.unit) := by
  have h : Function.Bijective (Sigma.mk (β := fun j : PUnit.{u + 1} =>
      Module.Free.ChooseBasisIndex k (W.obj ((FiniteStages.single X i).obj j))) PUnit.unit) :=
    ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun ⟨⟨⟩, b⟩ => ⟨b, rfl⟩⟩
  exact (Finsupp.mapDomain.linearEquiv (M := k) (R := k) (Equiv.ofBijective _ h)).bijective.comp
    (Module.Free.chooseBasis k (W.obj ((FiniteStages.single X i).obj PUnit.unit))).repr.bijective

/-- The simplices with elements over their chains, as the values at the members. -/
def elementsToSingles : (valuesLabelling p W (U := U)).elements (W ⋙ moduleFamilies ι) ⟶
    FiniteStages.singleValues (vectorsFunctor W ι) (diagramFormal p) where
  app d := ↾fun z => ⟨z.1.1, fun i =>
    formalIncl W (FiniteStages.single ((diagramFormal p).obj d) z.1.1) PUnit.unit
      (DiscretePoints.elementAt (valuesLabelling p W) z 0 i)⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => congrArg (Sigma.mk (K.map θ z.1.1)) ?_
    refine funext fun i => ?_
    refine Eq.trans ?_ (formalPush_incl W (FiniteStages.restrictHom ((diagramFormal p).map θ)
      fun _ : PUnit.{u + 1} => z.1.1) PUnit.unit _).symm
    refine congrArg (formalIncl W
      (FiniteStages.single ((diagramFormal p).obj d') (K.map θ z.1.1)) PUnit.unit) ?_
    exact (congrFun (DiscretePoints.elementAt_map (valuesLabelling p W) θ z) i).symm

theorem isIso_elementsToSingles : IsIso (elementsToSingles p W (U := U) ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  exact (Equiv.sigmaCongrRight fun σ => Equiv.piCongrRight fun _ : ι =>
    Equiv.ofBijective _ (bijective_formalIncl_single W ((diagramFormal p).obj d) σ)).bijective.comp
      (DiscretePoints.bijective_elementAt (H := W ⋙ moduleFamilies ι) (valuesLabelling p W) d)

/-- The values at the members map to the families of chains. -/
theorem elementsToSingles_ι :
    elementsToSingles p W (U := U) ι ≫
        FiniteStages.singleValuesι (vectorsFunctor W ι) (diagramFormal p) =
      elementsToChains p W := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => funext fun i => ?_
  refine (formalPush_incl W (FiniteStages.restrictι ((diagramFormal p).obj d)
    fun _ : PUnit.{u + 1} => z.1.1) PUnit.unit _).trans ?_
  exact congrArg (formalIncl W ((diagramFormal p).obj d) z.1.1)
    (ConcreteCategory.congr_hom (W.map_id _) _)

variable {ι} [Finite ι]

/-- For a sifted shape the simplices with families of elements give the families of chains. -/
theorem isWeakEquivalence_elementsToChains (hK : IsSifted K) :
    Canon.IsWeakEquivalence (elementsToChains p W (U := U) (ι := ι)) := by
  have hK' : IsSifted (FiniteStages.indexSet (diagramFormal p)) :=
    (indexSet_diagramFormal p).symm ▸ hK
  have := isIso_elementsToSingles p W (U := U) ι
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← elementsToSingles_ι]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (FiniteStages.isWeakEquivalence_singleValuesι (isFinitary_vectorsFunctor W ι)
      (preservesStart_diagramFormal p) hK')

/-- **The maps out of a module with a finite basis carry the colimit of a sifted diagram of
modules to a colimit of spaces.** -/
theorem isColimitCocone_mapsOut_diagramComplexCocone [Algebra ℚ k] (hK : IsSifted K)
    (e : Module.Free.ChooseBasisIndex k U ≃ ι) :
    InfinityCat.IsColimitCocone
      ((diagramComplexCocone p W).cylinder ≫ mapOfEnriched (mapsOutFunctor (moduleSource U)))
      ((mapOfEnriched (mapsOutFunctor (moduleSource U))).app (op ⦋0⦌)
        (CoherentNerve.vertexOf
          (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W))) :=
  isColimitCocone_mapsOut_of_elementsToChains p W e (isWeakEquivalence_elementsToChains p W hK)

end DerivedGeometry
