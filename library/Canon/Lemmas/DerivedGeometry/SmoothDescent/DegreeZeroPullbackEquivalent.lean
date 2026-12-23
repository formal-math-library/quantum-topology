import Canon.DerivedGeometry.AtlasAmplitude
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackUnique
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses

/-!
# The degree-zero pullback of equivalent sheaves

An equivalence of quasi-coherent sheaves gives at each dg point an isomorphism of the homology of
their modules, compatible with maps of dg points.  So equivalent sheaves have the same degree-zero
pullbacks.

## Main results

* `DerivedGeometry.Prestack.IsDegreeZeroPullback.of_iso`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace SemifreePair

omit [Algebra ℚ k] in
/-- The map of pairs of an edge of single modules, between pairs that are those of its ends. -/
theorem exists_map_of_edge {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b)
    {X Z : SemifreePair k} (hX : X = ofVertex a) (hZ : Z = ofVertex b) :
    ∃ f : X ⟶ Z, edge f = e.edge.1 := by
  subst hX hZ
  exact exists_edgeMap_of_edge e

/-- Maps of pairs along the sides of a triangle of single modules compose on homology. -/
theorem ringHomologyMap_comp_of_compStruct {n : ℤ} {a b c : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    {X Z W : SemifreePair k} {f : X ⟶ Z} {g : Z ⟶ W} {j : X ⟶ W} (hf : edge f = e₀₁.edge.1)
    (hg : edge g = e₁₂.edge.1) (hj : edge j = e₀₂.edge.1) :
    ringHomologyMapIn n f ≫ ringHomologyMapIn n g = ringHomologyMapIn n j := by
  have h₁ := arrowMk_edgeMap e₀₁ f hf
  have h₂ := arrowMk_edgeMap e₁₂ g hg
  have h₃ := arrowMk_edgeMap e₀₂ j hj
  obtain rfl : ofVertex a = X := congrArg (fun a : Arrow (SemifreePair k) => a.left) h₁
  obtain rfl : ofVertex b = Z := congrArg (fun a : Arrow (SemifreePair k) => a.right) h₁
  obtain rfl : ofVertex c = W := congrArg (fun a : Arrow (SemifreePair k) => a.right) h₂
  rw [← Arrow.mk_injective _ _ h₁, ← Arrow.mk_injective _ _ h₂, ← Arrow.mk_injective _ _ h₃]
  exact ringHomologyMap_edgeMap_comp h

omit [Algebra ℚ k] in
/-- A map of pairs along a degenerate edge of single modules is the identity on homology. -/
theorem ringHomologyMap_of_edge_id {n : ℤ} {a : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    {X : SemifreePair k} {f : X ⟶ X} (hf : edge f = (Edge.id a).edge.1) :
    ringHomologyMapIn n f = 𝟙 _ := by
  have h := arrowMk_edgeMap (Edge.id a) f hf
  obtain rfl : ofVertex a = X := congrArg (fun a : Arrow (SemifreePair k) => a.left) h
  rw [← Arrow.mk_injective _ _ h]
  exact ringHomologyMap_edgeMap_id a

end SemifreePair

namespace Prestack

variable {Y : Prestack k}

variable (Y) in
/-- The modules of all sheaves at all dg points. -/
def singleSheafFamily : (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶
    (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (qcohFamily Y) (range_le_fibre _ _ _ (by
    have := qcohFamily_comp_proj Y =≫ snd _ _
    rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd,
      SSet.comp_const] at this))

variable {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The map of modules that belongs to a map of dg points and a map of sheaves. -/
abbrev singleSheafEdge {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : Edge w w') (a : Edge F F') :
    Edge ((singleSheafFamily Y).app _ (w, F)) ((singleSheafFamily Y).app _ (w', F')) :=
  (LocalizationExistence.pairEdge E a).map (singleSheafFamily Y)

/-- At a map of dg points the family of all modules is the section of the sheaf. -/
theorem singleSheafFamily_edge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : Edge w w') :
    (singleSheafEdge E (Edge.id F)).edge.1 = (sectionMap Y F).app _ E.edge := by
  rw [sectionMap_eq_qcohFamily]
  exact congrArg ((qcohFamily Y).app _) (Prod.ext rfl (InfinityCat.const_app_one F E.edge).symm)

/-- A module that represents a sheaf at a dg point is that of the family of all modules. -/
theorem pair_eq_ofVertex {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj}
    (hM : ((underlyingEvaluation Y w).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ w)) M).1.1) :
    (⟨algebraOf ((dgPoints.algebra Y).app _ w), M⟩ : SemifreePair k) =
      SemifreePair.ofVertex ((singleSheafFamily Y).app _ (w, F)) := by
  refine (sheafPair_eq F hM).trans (congrArg SemifreePair.ofVertex (Subtype.ext ?_))
  change (sectionMap Y F).app _ w = (qcohFamily Y).app _ (w, F)
  rw [sectionMap_eq_qcohFamily]
  exact congrArg ((qcohFamily Y).app _) (Prod.ext rfl (InfinityCat.const_app_zero F w))

/-- An equivalence of sheaves gives linear bijections of the homology of their modules at a dg
point, along a map of pairs. -/
theorem exists_map_of_equivalence {a : Edge F F'} (ha : IsInvertibleEdge a)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {M M' : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj}
    (hM : ((underlyingEvaluation Y w).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ w)) M).1.1)
    (hM' : ((underlyingEvaluation Y w).app _ F').1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ w)) M').1.1) :
    ∃ g : (⟨algebraOf ((dgPoints.algebra Y).app _ w), M⟩ : SemifreePair k) ⟶
        ⟨algebraOf ((dgPoints.algebra Y).app _ w), M'⟩,
      SemifreePair.edge g = (singleSheafEdge (Edge.id w) a).edge.1 ∧
      SemifreePair.algMap g = 𝟙 _ ∧ Function.Bijective
        (DGModule.homologyMapAlong (SemifreePair.algMap g) (DGModuleOver.Hom.map g) 0) := by
  obtain ⟨g, hg⟩ := SemifreePair.exists_map_of_edge (singleSheafEdge (Edge.id w) a)
    (pair_eq_ofVertex hM) (pair_eq_ofVertex hM')
  have hid : ∀ (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      (singleSheafEdge (Edge.id w) (Edge.id G)).edge =
        (Edge.id ((singleSheafFamily Y).app _ (w, G))).edge := fun G =>
    SSet.σ_naturality_apply (singleSheafFamily Y) 0 (w, G)
  have inv : ∀ {G G' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {b : Edge G G'} {c : Edge G' G}
      (s : Edge.CompStruct b c (Edge.id G)) {X Z : SemifreePair k} {f : X ⟶ Z} {f' : Z ⟶ X}
      (hf : SemifreePair.edge f = (singleSheafEdge (Edge.id w) b).edge.1)
      (hf' : SemifreePair.edge f' = (singleSheafEdge (Edge.id w) c).edge.1),
      SemifreePair.ringHomologyMap f ≫ SemifreePair.ringHomologyMap f' = 𝟙 _ := by
    intro G G' b c s X Z f f' hf hf'
    have hX : X = SemifreePair.ofVertex ((singleSheafFamily Y).app _ (w, G)) :=
      (congrArg (fun a : Arrow (SemifreePair k) => a.left)
        (SemifreePair.arrowMk_edgeMap _ f hf)).symm
    obtain ⟨j, hj⟩ := SemifreePair.exists_map_of_edge
      (singleSheafEdge (Edge.id w) (Edge.id G)) hX hX
    exact (SemifreePair.ringHomologyMap_comp_of_compStruct
      ((LocalizationExistence.pairCompStruct (Edge.CompStruct.idCompId w) s).map
        (singleSheafFamily Y)) hf hf' hj).trans
          (SemifreePair.ringHomologyMap_of_edge_id (hj.trans (congrArg Subtype.val (hid G))))
  obtain ⟨b, c, ⟨s⟩, ⟨t⟩⟩ := ha
  obtain ⟨h, hh⟩ := SemifreePair.exists_map_of_edge (singleSheafEdge (Edge.id w) b)
    (pair_eq_ofVertex hM') (pair_eq_ofVertex hM)
  obtain ⟨l, hl⟩ := SemifreePair.exists_map_of_edge (singleSheafEdge (Edge.id w) c)
    (pair_eq_ofVertex hM') (pair_eq_ofVertex hM)
  have h₁ := inv s hg hh
  have h₂ := inv t hl hg
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · have e : (algebraEdge (SemifreePair.algMap g)).edge =
        (algebraEdge (𝟙 (algebraOf ((dgPoints.algebra Y).app _ w)).1)).edge := by
      refine (moduleFamilyToAlgebra_edge g).symm.trans ((congrArg _ hg).trans ?_)
      have h₃ := qcohFamily_comp_proj Y =≫ fst _ _
      rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at h₃
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋1⦌)) _).trans
        (Eq.trans ?_ (algebraEdge_id_edge_eq _).symm)
      exact (SSet.σ_naturality_apply (dgPoints.algebra Y) 0 w).trans
        (congrArg ((DGAlgebra k).σ 0) (algebraVertex_algebraOf _).symm)
    rw [← simplexMap_algebraEdge (𝟙 _), ← simplexMap_algebraEdge (SemifreePair.algMap g)]
    congr 1
  · exact Function.LeftInverse.injective (g := (SemifreePair.ringHomologyMap h).map) fun x =>
      congrArg (fun f : RingModule.Hom _ _ => f.map x) h₁
  · exact Function.RightInverse.surjective (g := (SemifreePair.ringHomologyMap l).map) fun x =>
      congrArg (fun f : RingModule.Hom _ _ => f.map x) h₂

variable {ι : Type (u + 1)} {u : ι → Y.points _⦋0⦌}
  {D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj u}

/-- **Equivalent sheaves have the same degree-zero pullbacks.** -/
theorem IsDegreeZeroPullback.of_iso (e : hoObj F ≅ hoObj F') (h : IsDegreeZeroPullback Y u F D) :
    IsDegreeZeroPullback Y u F' D := by
  have := quasicategory_qcoh Y
  obtain ⟨a, ha⟩ : ∃ a : Edge F F', IsInvertibleEdge a := by
    obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq e.hom
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk a (ha ▸ e.isIso_hom)
    exact ⟨a, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  obtain ⟨M, f, φ, hM, hf, hs, hg, hn⟩ := h
  choose M' hM' using exists_module_eq F'
  choose f' hf' using fun w w' E => exists_isMapAlong E (hM' w) (hM' w')
  choose g hg₁ hg₂ hg₃ using fun w => exists_map_of_equivalence ha w (hM w) (hM' w)
  let θ w : (M w).toDGModule.homology 0 ≃+ (M' w).toDGModule.homology 0 := AddEquiv.ofBijective
    (DGModule.homologyMapAlong (SemifreePair.algMap (g w)) (DGModuleOver.Hom.map (g w)) 0) (hg₃ w)
  refine ⟨M', f', fun i w x => (φ i w x).trans (θ w), hM', hf', fun i w x c m => ?_,
    fun i j w x y m => (hg i j w x y m).trans ?_, fun i w w' E x x' ω hω m => ?_⟩
  · refine (congrArg (θ w) (hs i w x c m)).trans (((DGModule.homologyMapAlong
      (SemifreePair.algMap (g w)) (DGModuleOver.Hom.map (g w)) 0).map_smulₛₗ _ _).trans
        (congrArg (· • θ w (φ i w x m)) ?_))
    change CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (g w)) _ = _
    rw [hg₂]
    exact congrArg (fun f : _ →ₐ[k] _ => f (CommDGAlgCat.toZeroHomology _ c))
      CommDGAlgCat.zeroHomologyMap_id
  · exact (AddEquiv.eq_symm_apply _).2 (congrArg (θ w) ((φ j w y).apply_symm_apply _))
  · obtain ⟨j, hj⟩ := SemifreePair.exists_map_of_edge (singleSheafEdge E a)
      (pair_eq_ofVertex (hM w)) (pair_eq_ofVertex (hM' w'))
    have h₁ := SemifreePair.ringHomologyMap_comp_of_compStruct (n := 0)
      ((LocalizationExistence.pairCompStruct (Edge.CompStruct.compId E)
        (Edge.CompStruct.idComp a)).map (singleSheafFamily Y))
          ((hf w w' E).trans (singleSheafFamily_edge F E).symm) (hg₁ w') hj
    have h₂ := SemifreePair.ringHomologyMap_comp_of_compStruct (n := 0)
      ((LocalizationExistence.pairCompStruct (Edge.CompStruct.idComp E)
        (Edge.CompStruct.compId a)).map (singleSheafFamily Y)) (hg₁ w)
          ((hf' w w' E).trans (singleSheafFamily_edge F' E).symm) hj
    exact (congrArg (θ w') (hn i w w' E x x' ω hω m)).trans (congrArg
      (fun f : RingModule.Hom _ _ => f.map (φ i w x (ModuleCat.oneTmul _ (D.obj i) m)))
        (h₁.trans h₂.symm))

end Prestack

end DerivedGeometry
