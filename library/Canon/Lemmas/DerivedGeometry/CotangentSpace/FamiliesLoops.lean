import Canon.Lemmas.DerivedGeometry.CotangentSpace.DiagramNerves
import Canon.Lemmas.DerivedGeometry.CotangentSpace.Precomposition
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareLocality
import Canon.Lemmas.FurtherNotions.AffineLine.RelativeArrows

/-!
# Loops in families of morphisms

The morphisms from a complex to the values of a functor form a diagram of simplicial sets.  A
degreewise split exact sequence of complexes whose middle term is contractible makes the diagram
of its last term that of the loops at zero in the diagram of its first term.

## Main definitions and results

* `MainEquivalence.familiesDiagramMap`: precomposition with a cycle of degree zero.
* `MainEquivalence.zeroFamilies`: the zero morphisms.
* `MainEquivalence.exists_familiesDiagram_loops`: the loops.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat EnrichedDGCategory LanglandsSpectral
open FurtherNotions (familiesDiagram)
open scoped SSet.modelCategoryQuillen ZeroObject

noncomputable section

namespace MainEquivalence

variable {C : Type (u + 1)} [EnrichedDGCategory.{u} ℤ C] {A : Type (u + 1)} [Category.{u} A]
  (H : A ⥤ ZeroCycles ℤ C)

/-- Precomposition on the families of chains. -/
def familiesDiagramMap {X Y : ZeroCycles ℤ C} (f : X ⟶ Y) :
    familiesDiagram Y.as H ⟶ familiesDiagram X.as H :=
  Functor.whiskerLeft (ULiftHom.down.{u, u + 1} ⋙ H) (Functor.whiskerRight (homFunctorMap f)
    (chainFamilies ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
      (AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙ forget AddCommGrpCat.{u + 1})))

/-- The vertex of the family of zeros. -/
def zeroVertex (a : C) (i : ULiftHom.{u + 1} A) : ((familiesDiagram a H).obj i) _⦋0⦌ :=
  ULift.up 0

/-- The families of zeros. -/
def zeroFamilies (a : C) : pointDiagram A ⟶ familiesDiagram a H where
  app i := SSet.const (zeroVertex H a i)
  naturality i j f := by
    have h : ((familiesDiagram a H).map f).app _ (zeroVertex H a i) = zeroVertex H a j :=
      ULift.ext _ _ (map_zero (mapFamily (postCycle a (H.map (ULiftHom.down.map f))) ⦋0⦌))
    rw [SSet.comp_const, SSet.const_comp, h]

/-- Precomposition takes zeros to zeros. -/
theorem zeroFamilies_comp {X Y : ZeroCycles ℤ C} (f : X ⟶ Y) :
    zeroFamilies H Y.as ≫ familiesDiagramMap H f = zeroFamilies H X.as := by
  ext i : 2
  have h : ((familiesDiagramMap H f).app i).app _ (zeroVertex H Y.as i) = zeroVertex H X.as i :=
    ULift.ext _ _ (map_zero (mapFamily (preCycle f (H.obj (ULiftHom.down.obj i)).as) ⦋0⦌))
  exact (SSet.const_comp _ _).trans (congrArg SSet.const h)

/-- The families of an object that is strongly initial are contractible. -/
theorem isWeakEquivalence_zeroFamilies {a : C} (ha : IsStronglyInitial (dgVertex a))
    (i : ULiftHom.{u + 1} A) : HigherCat.IsWeakEquivalence ((zeroFamilies H a).app i) := by
  let X := H.obj (ULiftHom.down.obj i)
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd (underVertex.forget (dgVertex a)) (SSet.const (X := Δ[0]) (cycleVertex X))) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_hasPullback _ _) (underVertex.rlp_monomorphisms_forget ha)
  have hF := (@HigherCat.isWeakEquivalence_of_isIso _ _ _ (isIso_fibreArrows a X)).comp
    (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hr)
  refine HigherCat.IsWeakEquivalence.of_comp_right hF ?_
  rw [show (zeroFamilies H a).app i ≫ _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact HigherCat.isWeakEquivalence_of_isIso _

section

variable {R : Type u} [CommRing R] (G : A ⥤ ZeroCycles ℤ (ChainComplex (ModuleCat.{u} R) ℤ))
  {L D L₁ : ChainComplex (ModuleCat.{u} R) ℤ} (i : L ⟶ D) (p : D ⟶ L₁)

/-- A degreewise split injection gives fibrations of families. -/
theorem fibration_familiesDiagramMap (r : ∀ n, D.X n ⟶ L.X n) (hr : ∀ n, i.f n ≫ r n = 𝟙 _)
    (j : ULiftHom.{u + 1} A) : HomotopicalAlgebra.Fibration
      ((familiesDiagramMap G ((chainMapCycles (ModuleCat.{u} R)).map i)).app j) := by
  let E := (G.obj (ULiftHom.down.obj j)).as
  let φ := preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E
  refine DerivedGeometry.fibration_addCommGrp (Functor.whiskerRight (chainFamilies.map φ)
    AddCommGrpCat.uliftFunctor.{u + 1, u}) fun n v b hb => ?_
  obtain ⟨Y, hY⟩ := surjective_preCycle i r hr E ((n + 1 : ℕ) : ℤ) (b.down.1 (n + 1) (𝟙 _))
  refine ⟨ULift.up (chainFamilies.topFamily v Y),
    fun j hj => ULift.ext _ _ (chainFamilies.δ_topFamily v Y hj), ULift.ext _ _ ?_⟩
  exact chainFamilies.map_topFamily v φ hY fun j hj => congrArg ULift.down (hb j hj)

/-- Precomposition with two maps whose composite is zero. -/
theorem preCycle_comp_preCycle (hip : i ≫ p = 0) (E : ChainComplex (ModuleCat.{u} R) ℤ) :
    preCycle ((chainMapCycles (ModuleCat.{u} R)).map p) E ≫
      preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext
    fun x => CochainComplex.HomComplex.Cochain.ext _ _ fun a b hab => ?_)
  refine (preCycle_chainMapCycles_v i E m _ a b hab).trans
    ((congrArg (i.f (-a) ≫ ·) (preCycle_chainMapCycles_v p E m x a b hab)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (asCochain x).v a b hab)
    (HomologicalComplex.congr_hom hip (-a))).trans zero_comp)

/-- The families that vanish on a subcomplex are those of the quotient. -/
theorem existsUnique_mapFamily (hip : i ≫ p = 0)
    (h : ∀ n (T : ModuleCat.{u} R) (y : D.X n ⟶ T), i.f n ≫ y = 0 →
      ∃! z : L₁.X n ⟶ T, p.f n ≫ z = y)
    (E : ChainComplex (ModuleCat.{u} R) ℤ) {n : SimplexCategory}
    (x : familySubgroup (hom (k := ℤ) D E) n)
    (hx : mapFamily (preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E) n x = 0) :
    ∃! z, mapFamily (preCycle ((chainMapCycles (ModuleCat.{u} R)).map p) E) n z = x := by
  let Z : ChainComplex (ModuleCat.{u} ℤ) ℤ := 0
  let φ := preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E
  let ψ := preCycle ((chainMapCycles (ModuleCat.{u} R)).map p) E
  have hZ : ∀ m, Subsingleton (Z.X m) := fun m => ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.eval _ _ m).map_isZero (isZero_zero _))
  have hw : ψ ≫ φ = (0 : _ ⟶ Z) ≫ 0 := (preCycle_comp_preCycle i p hip E).trans comp_zero.symm
  have he : ∀ (m : ℤ) (x : (hom (k := ℤ) D E).X m) (y : Z.X m), (φ.f m).hom x = 0 →
      ∃! z, (ψ.f m).hom z = x ∧ ((0 : _ ⟶ Z).f m).hom z = y := fun m x y hx => by
    obtain ⟨z, hz, hu⟩ := existsUnique_preCycle i p h E m x hx
    exact ⟨z, ⟨hz, (hZ m).elim _ _⟩, fun z' hz' => hu z' hz'.1⟩
  obtain ⟨z, ⟨hz, -⟩, hu⟩ := chainFamilies.existsUnique_of_pullback ψ (0 : _ ⟶ Z) φ 0 hw he x 0
    (hx.trans (map_zero _).symm)
  exact ⟨z, hz, fun z' hz' => hu z' ⟨hz', Subtype.ext (funext fun m => funext fun k =>
    (hZ m).elim _ _)⟩⟩

/-- The families of the quotient are those that vanish on the subcomplex. -/
theorem isPullback_familiesDiagramMap (hip : i ≫ p = 0)
    (h : ∀ n (T : ModuleCat.{u} R) (y : D.X n ⟶ T), i.f n ≫ y = 0 →
      ∃! z : L₁.X n ⟶ T, p.f n ≫ z = y) (j : ULiftHom.{u + 1} A) :
    IsPullback ((familiesDiagramMap G ((chainMapCycles (ModuleCat.{u} R)).map p)).app j)
      ((toPointDiagram (familiesDiagram L₁ G)).app j)
      ((familiesDiagramMap G ((chainMapCycles (ModuleCat.{u} R)).map i)).app j)
      ((zeroFamilies G L).app j) := by
  let E := (G.obj (ULiftHom.down.obj j)).as
  have h₀ : ∀ {n : SimplexCategory} (x : familySubgroup (hom (k := ℤ) L₁ E) n),
      mapFamily (preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E) n
        (mapFamily (preCycle ((chainMapCycles (ModuleCat.{u} R)).map p) E) n x) = 0 := fun x =>
    Subtype.ext (funext fun m => funext fun g => ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (preCycle_comp_preCycle i p hip E) m) (x.1 m g))
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y ⟨h₁, _⟩ => ?_, fun x y hxy => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ULift.ext _ _ (h₀ x.down)
  · obtain ⟨z, -, hu⟩ := existsUnique_mapFamily i p hip h E _ (h₀ x.down)
    exact ULift.ext _ _ ((hu x.down rfl).trans (hu y.down (congrArg ULift.down h₁).symm).symm)
  · obtain ⟨z, hz, -⟩ := existsUnique_mapFamily i p hip h E x.down (congrArg ULift.down hxy)
    exact ⟨ULift.up z, ULift.ext _ _ hz, (SSet.stdSimplex.objEquiv (m := n)).injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- **The loops in the families.** In a degreewise split exact sequence with contractible middle
term the families of the quotient are the loops in those of the subcomplex. -/
theorem exists_familiesDiagram_loops (hip : i ≫ p = 0)
    (h : ∀ n (T : ModuleCat.{u} R) (y : D.X n ⟶ T), i.f n ≫ y = 0 →
      ∃! z : L₁.X n ⟶ T, p.f n ≫ z = y)
    (r : ∀ n, D.X n ⟶ L.X n) (hr : ∀ n, i.f n ≫ r n = 𝟙 _) (hD : IsStronglyInitial (dgVertex D)) :
    ∃ e : diagramNerve (familiesDiagram L₁ G) ⟶ pathFibreProduct
        (diagramNerveMap (zeroFamilies G L)) (diagramNerveMap (zeroFamilies G L)),
      ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b) :=
  exists_diagramNerve_loops (fun _ => kanComplex_familiesSpace D _)
    (fun _ => kanComplex_familiesSpace L _) _ _ (zeroFamilies G D) (zeroFamilies G L)
    (zeroFamilies_comp G ((chainMapCycles (ModuleCat.{u} R)).map i))
    (isPullback_familiesDiagramMap G i p hip h) (fibration_familiesDiagramMap G i r hr)
    (isWeakEquivalence_zeroFamilies G hD)

end

end MainEquivalence
end
