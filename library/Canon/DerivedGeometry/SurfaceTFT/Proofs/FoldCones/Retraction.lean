import Canon.Bridge.Proofs.InfinityCat.CatLimits.SectionsComparison
import Canon.DerivedGeometry.SurfaceTFT.Proofs.BarModel
import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.Proofs.ConeFaces

/-!
# Retractions of the elements of two cones on a bar construction

Two cones on the bar construction in the operad of presentable infinity-categories, with an edge
between their apices, have one diagram of infinity-categories on the bar construction.  The
retractions of the two cones onto their apices differ there by the functor of the edge.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_apexRetraction_coneDiagram`: the retraction of one cone.
* `FieldTheoryResults.SurfaceTFT.areNaturallyEquivalent_barPull_comp`: the comparison of two retractions.
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.NerveCone

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- The last vertex of the join with a finite chain is terminal. -/
def isTerminalRightLast (K : Type u) [Category.{v} K] (n : ℕ) :
    IsTerminal (Join.right (Fin.last n) : Join K (Fin (n + 1))) :=
  IsTerminal.ofUniqueHom
    (fun z => match z with
      | .left a => Join.edge a (Fin.last n)
      | .right b => (Join.inclRight K (Fin (n + 1))).map (homOfLE (Fin.le_last b)))
    fun z g => by rcases z with a | b <;> cases g <;> rfl

/-! ### Elements of restricted diagrams -/

section Pull

variable {L K' K : SSet.{u}} (r : K' ⟶ K) {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {q : SSet.uliftFunctor.{u + 1, u}.obj K' ⟶ CatInfty.{u}}
  (hq : q = SSet.uliftFunctor.{u + 1, u}.map r ≫ p)

/-- The map of the elements of a diagram that is a restriction. -/
abbrev pullAlong : catElements q ⟶ catElements p :=
  eqToHom (congrArg catElements hq) ≫ elementsPull CatObj.forget r p

/-- Elements of a restriction of a restriction. -/
theorem elementsPull_comp_pullAlong (s : L ⟶ K') :
    elementsPull CatObj.forget s q ≫ pullAlong r hq =
      pullAlong (s ≫ r) (q := SSet.uliftFunctor.{u + 1, u}.map s ≫ q) (p := p)
        (by rw [hq, CategoryTheory.Functor.map_comp, Category.assoc]) := by
  subst hq
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [pullAlong, eqToHom_refl]
  rfl

/-- Restriction keeps inverting transport. -/
theorem invertsTransport_pullAlong {T : SSet.{u}} {R : catElements p ⟶ T}
    (hR : InvertsTransport p R) : InvertsTransport q (pullAlong r hq ≫ R) := by
  subst hq
  intro c hc
  simp only [pullAlong, eqToHom_refl]
  exact hR _ ((isTransportEdge_elementsPull CatObj.forget r p c).2 hc)

/-- Restriction at a vertex. -/
theorem inclusion_pullAlong (k : K' _⦋0⦌) :
    catElements.inclusion q k ≫ pullAlong r hq =
      eqToHom (by rw [hq]; rfl) ≫ catElements.inclusion p (r.app _ k) := by
  subst hq
  simp only [pullAlong, eqToHom_refl]
  exact (CatLimits.inclusion_elementsPull p r k).trans (Category.id_comp _).symm

end Pull

/-! ### Two cones -/

variable (C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u})

/-- The value of a cone of infinity-categories at its apex. -/
abbrev apexCategory : SSet.{u} := (CatInfty.obj ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)).obj

instance : Quasicategory (apexCategory C) :=
  (CatInfty.obj ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)).property

/-- A cone retracts onto its apex. -/
theorem exists_apexRetraction_coneDiagram :
    ∃ R : catElements (coneDiagram C) ⟶ apexCategory C, InvertsTransport (coneDiagram C) R ∧
      AreNaturallyEquivalent (catElements.inclusion (coneDiagram C) apexVertex.{u} ≫ R) (𝟙 _) :=
  exists_apexRetraction_of_isTerminal (isTerminalRightLast _ 0)

variable (P : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 2)) ⟶ PrLTensor.{w, u})

/-- The diagram of infinity-categories of two cones. -/
abbrev doubleDiagram :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 2))) ⟶ CatInfty.{u} :=
  liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 2))) ≫ P ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- Each cone is a restriction of the diagram of both. -/
theorem coneDiagram_endCone (j : Fin 2) : coneDiagram (endCone j ≫ P) =
    SSet.uliftFunctor.{u + 1, u}.map (endCone (K := (DeltaN.{u} 1)ᵒᵖ) j) ≫ doubleDiagram P := by
  have key : Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) (𝟭 (Fin 1)) ⋙
      mapVertices _ (endVertex j).toOrderHom = mapVertices _ (endVertex j).toOrderHom ⋙
        Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) (𝟭 (Fin 2)) :=
    CategoryTheory.Functor.hext (fun z => by rcases z with a | b <;> rfl)
      fun a b g => by cases g <;> rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg ((P ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app d)
    (congrArg (fun F => (x.down : ComposableArrows _ _) ⋙ F) key)

/-- The edge between the apices, in the shape. -/
abbrev apexShapeEdge : Edge (X := nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 2)))
    (nerveEquiv.symm (Join.right (0 : Fin 2))) (nerveEquiv.symm (Join.right (1 : Fin 2))) :=
  nerve.edgeMk ((Join.inclRight (DeltaN.{u} 1)ᵒᵖ (Fin 2)).map (homOfLE (Fin.zero_le (1 : Fin 2))))

/-- The functor between the apices. -/
abbrev apexFunctor : apexCategory (endCone 0 ≫ P) ⟶ apexCategory (endCone 1 ≫ P) :=
  (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj
    (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 2)))) (ULift.up apexShapeEdge.{u}.edge)
    (congrArg ULift.up apexShapeEdge.src_eq) (congrArg ULift.up apexShapeEdge.tgt_eq)).map
      (doubleDiagram P))).hom

variable {P}

/-- **On the bar construction the retraction of the second cone is that of the first followed by
the functor of the edge.** -/
theorem areNaturallyEquivalent_barPull_comp
    {R₀ : catElements (coneDiagram (endCone 0 ≫ P)) ⟶ apexCategory (endCone 0 ≫ P)}
    (hR₀ : InvertsTransport _ R₀)
    (h₀ : AreNaturallyEquivalent (catElements.inclusion _ apexVertex.{u} ≫ R₀) (𝟙 _))
    {R₁ : catElements (coneDiagram (endCone 1 ≫ P)) ⟶ apexCategory (endCone 1 ≫ P)}
    (hR₁ : InvertsTransport _ R₁)
    (h₁ : AreNaturallyEquivalent (catElements.inclusion _ apexVertex.{u} ≫ R₁) (𝟙 _)) :
    AreNaturallyEquivalent (barPull (endCone 1 ≫ P) ≫ R₁)
      (barPull (endCone 0 ≫ P) ≫ R₀ ≫ apexFunctor P) := by
  obtain ⟨R, hR, hRi⟩ :
      ∃ R : catElements (doubleDiagram P) ⟶ apexCategory (endCone 1 ≫ P),
        InvertsTransport (doubleDiagram P) R ∧ AreNaturallyEquivalent
          (catElements.inclusion (doubleDiagram P) ((endCone 1).app _ apexVertex.{u}) ≫ R)
          (𝟙 (apexCategory (endCone 1 ≫ P))) :=
    exists_apexRetraction_of_isTerminal (p := doubleDiagram P)
      (isTerminalRightLast (DeltaN.{u} 1)ᵒᵖ 1)
  have ht : IsTerminal (Join.right (0 : Fin 1) : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) :=
    isTerminalRightLast _ 0
  have hincl : ∀ (j : Fin 2) (U : SSet.{u}) (g : catElements (doubleDiagram P) ⟶ U),
      catElements.inclusion _ apexVertex.{u} ≫ pullAlong _ (coneDiagram_endCone P j) ≫ g =
        eqToHom (by rw [coneDiagram_endCone P j]; rfl) ≫
          catElements.inclusion (doubleDiagram P) ((endCone j).app _ apexVertex.{u}) ≫ g :=
    fun j U g => ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) (inclusion_pullAlong _ (coneDiagram_endCone P j) apexVertex.{u}))).trans
        (Category.assoc _ _ _)
  -- the second cone
  have e₁ : AreNaturallyEquivalent R₁ (pullAlong _ (coneDiagram_endCone P 1) ≫ R) := by
    refine InvertsTransport.areNaturallyEquivalent_of_isTerminal ht hR₁
      (invertsTransport_pullAlong _ _ hR) (h₁.trans ?_)
    exact cast (congrArg (AreNaturallyEquivalent _)
      (((hincl 1 _ R).trans (Category.id_comp _)).symm)) hRi.symm
  -- the first cone
  have e₀ : AreNaturallyEquivalent (R₀ ≫ apexFunctor P)
      (pullAlong _ (coneDiagram_endCone P 0) ≫ R) := by
    refine InvertsTransport.areNaturallyEquivalent_of_isTerminal ht
      (fun c hc => LocalizationExistence.isInvertibleEdge_app (apexFunctor P) (hR₀ c hc))
      (invertsTransport_pullAlong _ _ hR) ?_
    have a₀ := h₀.comp_right (apexFunctor P)
    have a₁ := hRi.comp_left (apexFunctor P)
    have a₂ := areNaturallyEquivalent_inclusion_comp_of_edge hR apexShapeEdge.{u}
    refine (cast (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _)
      (Category.id_comp _)) a₀).trans ?_
    refine (cast (congrArg (fun z => AreNaturallyEquivalent z _) (Category.comp_id _))
      a₁.symm).trans ?_
    exact cast (congrArg (AreNaturallyEquivalent _)
      (((hincl 0 _ R).trans (Category.id_comp _)).symm)) a₂.symm
  have agree : barPull (endCone 1 ≫ P) ≫ pullAlong _ (coneDiagram_endCone P 1) =
      barPull (endCone 0 ≫ P) ≫ pullAlong _ (coneDiagram_endCone P 0) :=
    (elementsPull_comp_pullAlong _ (coneDiagram_endCone P 1) barInclusion.{u}).trans
      (Eq.trans rfl (elementsPull_comp_pullAlong _ (coneDiagram_endCone P 0) barInclusion.{u}).symm)
  have agreeR : barPull (endCone 1 ≫ P) ≫ pullAlong _ (coneDiagram_endCone P 1) ≫ R =
      barPull (endCone 0 ≫ P) ≫ pullAlong _ (coneDiagram_endCone P 0) ≫ R :=
    (Category.assoc (barPull (endCone 1 ≫ P)) _ R).symm.trans
      ((congrArg (fun z => z ≫ R) agree).trans
        (Category.assoc (barPull (endCone 0 ≫ P)) _ R))
  have e₁' := e₁.comp_left (barPull (endCone 1 ≫ P))
  have e₀' := (e₀.comp_left (barPull (endCone 0 ≫ P))).symm
  exact e₁'.trans (agreeR.symm ▸ e₀')

end FieldTheoryResults.SurfaceTFT

end
