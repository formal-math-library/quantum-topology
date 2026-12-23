/-
The reading of loops at an object of the leg of a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CircleReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LegChange
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowsTheta

/-!
# The reading of loops at the empty leg

Let the resolution of a target go by weak equivalences to a model whose arrows at the units are a
fibrant hub.  An object of a marked space over the hub whose image lies on the empty leg is read
at the regular bimodule category of vector spaces.  In this reading the loops of a family of
pinned edges, which goes in the hub to a family of arrows, are the values in the inverse of the
looped target of the closed cells of those arrows, naturally in the paths of the parameters.

## Main results

* `FusionFieldTheory.Handles.exists_hubLeg`: **the empty leg of a model of the resolution.**
* `FusionFieldTheory.Handles.exists_loopsReading`: **the reading.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins twoPt)
open CartesianMonoidalCategory (toUnit)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e : (A.obj (0 : ℕ)).Obj} (P : TCPresentation k A)

/-- A reading through a map equal to a composite, up to equalities of its ends. -/
theorem comp_hoCat_map_comp_eq_of_heq {C : Type*} [Category* C]
    {V V' W W' W'' : NUpleSimplicialSpace.{0} 1} (T : C ⥤ hoCat V) (t : V ⟶ W'') (g : V' ⟶ W)
    (g' : W ⟶ W') (q : V = V') (p : W' = W'') (h : HEq t (g ≫ g')) :
    T ⋙ hoCat.map t =
      ((T ⋙ hoCat.map (eqToHom q ≫ g)) ⋙ hoCat.map g') ⋙ hoCat.map (eqToHom p) := by
  subst q p
  cases h
  simp [hoCat.map_id, hoCat.map_comp, Functor.comp_id, Functor.assoc]

/-- The inverse of a composite equivalence, between an equivalence and a functor. -/
theorem nonempty_comp_inv_iso {C₀ C₁ C₂ C₃ C₄ C₅ D : Type*} [Category C₀] [Category C₁]
    [Category C₂] [Category C₃] [Category C₄] [Category C₅] [Category D]
    (a : C₅ ⥤ C₄) [a.IsEquivalence] (f : C₁ ⥤ C₀) (a₀ : C₀ ⥤ C₂) (g : C₂ ⥤ C₃) (j : C₃ ⥤ C₄)
    (R : C₁ ⥤ C₄) [R.IsEquivalence] (T : C₅ ⥤ D) (T' : C₀ ⥤ D)
    (hR : ((f ⋙ a₀) ⋙ g) ⋙ j = R) (hj : a₀ ⋙ g ⋙ j ⋙ a.inv ⋙ T ≅ T') :
    Nonempty (a ⋙ R.inv ⋙ f ⋙ T' ≅ T) := by
  subst hR
  have s : (((f ⋙ a₀) ⋙ g) ⋙ j) ⋙ a.inv ⋙ T ≅ f ⋙ T' :=
    Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft f hj
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ s.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (((f ⋙ a₀) ⋙ g) ⋙ j).asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight a.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _⟩

/-- The hub of a model. -/
abbrev modelHub (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : NUpleSimplicialSpace.{0} 2 :=
  relHom (F.map (SegalGamma.unitHom (1 : ℕ)))

/-- The empty leg of a model. -/
abbrev surfaceEmptyLeg (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌ ⟶
      (relHom (F.map (SegalGamma.unitHom (1 : ℕ)))).curry _⦋0⦌ :=
  (curryMap (relUnit (F.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)

/-- **The empty leg of a model of the resolution.**  The 1-morphisms of vector spaces go to the
hub of the model by a weak equivalence carrying the regular bimodule category to the empty leg,
and the bimodule functors read on that leg are the looped target carried to the model. -/
theorem exists_hubLeg (hP : P.IsStrictAtUnit e) {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K)) (α : symmMonoidalFun.resolution A ⟶ F)
    (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K)) :
    ∃ (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
        relHom (F.map (SegalGamma.unitHom (1 : ℕ))))
      (c : (Functor.const _).obj Δ[0] ⟶ ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)
      (hc : c ≫ surfaceEmptyLeg F = (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
          (P.obj (FinTensorCat.vect k))).objPoint
            (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
      (p : closedCells 2 (n := 1) F = legsHom (surfaceEmptyLeg F) (surfaceEmptyLeg F)),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧
        legsLabel P Φ hc hc =
          (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)) ⋙
            hoCat.map (eqToHom p) := by
  obtain ⟨Φ, c, hc, hΦ, -, h, -⟩ := exists_emptyLeg_of_eq (n := 1)
    (A.map (SegalGamma.unitHom (1 : ℕ))) (F.map (SegalGamma.unitHom (1 : ℕ)))
    ((symmMonoidalFun.resolutionUnit A ≫ α).app (0 : ℕ))
    ((symmMonoidalFun.resolutionUnit A ≫ α).app (1 : ℕ))
    ((symmMonoidalFun.resolutionUnit A ≫ α).naturality _) e hP.1 hP.2.1
    (fun M => (P.monoidal.1.1 _).1.kanComplex_obj 0 M.unop)
    (fun M => (P.monoidal.1.1 _).1.kanComplex_obj 0 M.unop)
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero (kF _) (kF _)
    (fun _ => (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _).comp (hα _ _))
    (fun _ => (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _).comp (hα _ _))
  refine ⟨Φ, c, hc, relLooping_two (n := 1) (F.map (SegalGamma.unitHom (1 : ℕ))), hΦ, ?_⟩
  have hg : closedCells.ofLoop 2 (n := 1) A e ≫
      closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit A ≫ α) =
        loopToResolution A e ≫ closedCellsMap 2 (n := 1) α := by
    rw [closedCellsMap_comp, ← Category.assoc]
    rfl
  have h' : HEq (toLegsHom Φ hc hc) (closedCells.ofLoop 2 (n := 1) A e ≫
      closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit A ≫ α)) := h
  have h'' : HEq (toLegsHom Φ hc hc) (loopToResolution A e ≫ closedCellsMap 2 (n := 1) α) := by
    rw [← hg]
    exact h'
  unfold legsLabel loopedTarget
  exact comp_hoCat_map_comp_eq_of_heq _ _ (loopToResolution A e) _ (twoHom_unit P hP) _ h''

/-- Moved along the leg, a map of a complete space carries an object to a given point of the
leg, and reads the arrows there as before. -/
theorem exists_movedLoops {X H : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    (hH : IsCompleteNFoldSegal H) (hHf : Canon.IsInjectivelyFibrant H)
    {U : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (kU : ∀ K, SSet.KanComplex (U.obj K))
    (cU : ∀ K, IsWeakEquivalence (toUnit (U.obj K))) {l : U ⟶ H.curry _⦋0⦌}
    {c₀ c : (Functor.const _).obj Δ[0] ⟶ U} (Φ : X ⟶ H) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
    {M : X.Obj} (hc₀ : c₀ ≫ l = X.objPoint M ≫ (curryMap Φ).app (op ⦋0⦌)) {x : H.Obj}
    (hx : c ≫ l = H.objPoint x ≫ (curryMap (𝟙 H)).app (op ⦋0⦌)) :
    ∃ (Φ' : X ⟶ H) (_ : ∀ K, IsWeakEquivalence (Φ'.app K))
      (e : Equivalence (pt hH x)
        ((pinnedMarkMap (HigherCat.Bridge.cellsMap 1 Φ')
          (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
          (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)).pseudofunctor.obj
            (pt hX M))),
      Nonempty (arrFunctor hX M M ⋙
          (pinnedMarkMap (HigherCat.Bridge.cellsMap 1 Φ')
            (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
            (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
            (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
            (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)
            ).pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX M) (pt hX M) ⋙
          HomReading.conjFunctor e e ⋙ legsLoops hH hx ≅
        hoCat.map (toLegsHom Φ hc₀ hc₀)) := by
  obtain ⟨Φ', hΦ', hx', hc', ⟨t⟩⟩ := exists_legChange (l := l) hX hHf Φ hΦ kU cU hc₀ hx
  obtain ⟨e', ⟨j⟩⟩ := exists_conj_legsLoops_iso hX hH hx Φ' M hx' hc'
  exact ⟨Φ', hΦ', e', ⟨j ≪≫ t⟩⟩

section Leg

variable {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (hHf : Canon.IsInjectivelyFibrant H) {U : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (kU : ∀ K, SSet.KanComplex (U.obj K)) (cU : ∀ K, IsWeakEquivalence (toUnit (U.obj K)))
  {l : U ⟶ H.curry _⦋0⦌} {c₀ c : (Functor.const _).obj Δ[0] ⟶ U}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶ H)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (hc₀ : c₀ ≫ l = (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
    (P.obj (FinTensorCat.vect k))).objPoint
      (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
  {x : H.Obj} (hx : c ≫ l = H.objPoint x ≫ (curryMap (𝟙 H)).app (op ⦋0⦌))

include hH hHf kU cU hΦ hc₀ in
set_option maxHeartbeats 400000 in
/-- The reading of the arrows at a point of a leg in bimodule functors. -/
theorem exists_legReading :
    ∃ E : HomReading (fun _ : Unit => pt hH x)
        (fun _ => FinBimodCat.regular (FinTensorCat.vect k)),
      Nonempty (arrFunctor hH x x ⋙ E.hom () () ⋙ legsLabel P Φ hc₀ hc₀ ≅
        hoCat.map (toLegsHom (𝟙 H) hx hx)) := by
  have hX := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  obtain ⟨Φ', hΦ', e', ⟨j⟩⟩ := exists_movedLoops hX hH hHf kU cU Φ hΦ hc₀ hx
  let R : HomReading (fun _ : Unit => FinBimodCat.regular (FinTensorCat.vect k))
      (fun _ => pt hH x) :=
    ((twoReading P fun _ => FinBimodCat.regular (FinTensorCat.vect k)).trans
      (HomReading.ofPseudofunctor (hubMap P hH Φ').pseudofunctor fun _ =>
        twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))).conj fun _ => e'
  have : ∀ i j, (R.hom i j).IsEquivalence := fun i j => by
    have h₁ := isEquivalence_hubMap P hH Φ' hΦ'
      (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))
      (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance h₁)
      (HomReading.isEquivalence_conjFunctor e' e')
  exact ⟨R.inverse, nonempty_comp_inv_iso (arrFunctor hH x x)
    (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
      (FinBimodCat.regular (FinTensorCat.vect k)))
    (arrFunctor hX _ _) ((hubMap P hH Φ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
    (HomReading.conjFunctor e' e') (R.hom () ()) (hoCat.map (toLegsHom (𝟙 H) hx hx))
    (hoCat.map (toLegsHom Φ hc₀ hc₀)) rfl j⟩

/-- A reading `E` of the loops at an object `a` over a hub reads the loops of families: when a
family of pinned edges goes to a family of arrows of the hub at `x`, and these on the leg to
objects `g`, it is read as the values at `g` of the inverse of `L`, naturally in paths. -/
def ReadsLoops {Y : NUpleSimplicialSpace.{0} 1}
    (L : (FinBimodCat.regular (FinTensorCat.vect k) ⟶
      FinBimodCat.regular (FinTensorCat.vect k)) ⥤ hoCat Y) [L.IsEquivalence]
    (p : Y = legsHom l l)
    {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
    {h : IsMarked τ} (F : MarkMap h (isMarked_cells hH)) {a : MarkedBicat h}
    (E : HomReading (fun _ : Unit => a)
      (fun _ => FinBimodCat.regular (FinTensorCat.vect k))) : Prop :=
  ∀ {K : SSet.{0}} (Q : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (σ : K ⟶ (H.homSpace x x).obj (op (zeroIndex 1))),
    HomotopyClass.mk (Q ≫ (F.space.app (op ⦋1⦌)).app (op ⦋0⦌)) =
      HomotopyClass.mk (σ ≫ objLevel _ ≫ (pairPins H x x).app (op ⦋0⦌)) →
    ∀ (g : K ⟶ Y.obj (op (zeroIndex 1))) [SSet.KanComplex (Y.obj (op (zeroIndex 1)))],
    HomotopyClass.mk (σ ≫ (toLegsHom (𝟙 H) hx hx).app (op (zeroIndex 1))) =
      HomotopyClass.mk (g ≫ (eqToHom p).app (op (zeroIndex 1))) →
    ∀ (f : K _⦋0⦌ → (a ⟶ a)), (∀ c, (f c).edge = Q.app (op ⦋0⦌) c) →
    ∃ θ : ∀ c, (E.hom () ()).obj (f c) ≅ L.inv.obj (hoCat.mk (g.app (op ⦋0⦌) c)),
      ∀ (c c' : K _⦋0⦌) (δ : Δ[1] ⟶ K), intervalVertex 0 ≫ δ = SSet.const c →
        intervalVertex 1 ≫ δ = SSet.const c' → ∀ η : f c ⟶ f c',
        HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow (δ ≫ Q)).map (constMap _) →
        ∀ (e₀ : intervalVertex 0 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) c))
          (e₁ : intervalVertex 1 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) c')),
          (E.hom () ()).map η ≫ (θ c').hom = (θ c).hom ≫ L.inv.map (pathHom (δ ≫ g) e₀ e₁)

include hHf kU cU hΦ in
set_option maxHeartbeats 400000 in
/-- The reading, and its values at families. -/
theorem exists_loopsReading_of_leg {Y : NUpleSimplicialSpace.{0} 1}
    (L : (FinBimodCat.regular (FinTensorCat.vect k) ⟶
      FinBimodCat.regular (FinTensorCat.vect k)) ⥤ hoCat Y) [L.IsEquivalence]
    (p : Y = legsHom l l)
    (hL : Nonempty (legsLabel P Φ hc₀ hc₀ ≅ L ⋙ hoCat.map (eqToHom p)))
    {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
    {h : IsMarked τ} (F : MarkMap h (isMarked_cells hH)) {a : MarkedBicat h}
    (ha : F.pseudofunctor.obj a = pt hH x) :
    ∃ E : HomReading (fun _ : Unit => a) (fun _ => FinBimodCat.regular (FinTensorCat.vect k)),
      ReadsLoops hH hx L p F E := by
  subst p
  obtain ⟨E₂, ⟨t₂⟩⟩ := exists_legReading P hH hHf kU cU Φ hΦ hc₀ hx
  obtain ⟨t⟩ := hL
  let G : MarkMap (isMarked_cells hH) (isMarked_cells hH) :=
    pinnedMarkMap (HigherCat.Bridge.cellsMap 1 (𝟙 H))
      (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)
  have hG : (G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hH x) (pt hH x)).IsEquivalence :=
    isEquivalence_homFunctor_of_isWeakEquivalence
      (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (fun _ _ => isWeakEquivalence_id _) _ _
  have hG₀ : G.pseudofunctor.obj (pt hH x) = F.pseudofunctor.obj a :=
    (congrArg MarkedBicat.mk ((Dualizable.mapPoint_objMark (𝟙 H) x).trans rfl)).trans ha.symm
  obtain ⟨E₁, ⟨t₁⟩⟩ := exists_reading_of_eq hH hH G F (a := a) hG₀
  obtain ⟨tG⟩ := nonempty_edgeFunctor_map hH hH (𝟙 H) (x := x) (y := x) (x' := x) (y' := x) rfl rfl
  refine ⟨E₁.trans E₂, fun {K} Q σ hQ g _ hg f hf => ?_⟩
  have hσ : HomotopyClass.mk (σ ≫ (homSpaceMapOfEq (𝟙 H) (x := x) (y := x) (x' := x) (y' := x)
      rfl rfl).app (op (zeroIndex 1))) = HomotopyClass.mk σ :=
    congrArg HomotopyClass.mk ((congrArg (fun s : H.homSpace x x ⟶ H.homSpace x x =>
      σ ≫ s.app (op (zeroIndex 1))) (homSpaceMapOfEq_id x x rfl rfl)).trans (Category.comp_id σ))
  have hg' : HomotopyClass.mk (σ ≫ (toLegsHom (𝟙 H) hx hx).app (op (zeroIndex 1))) =
      HomotopyClass.mk g := hg
  have t' : arrFunctor hH x x ⋙ E₂.hom () () ⋙ L ≅ hoCat.map (toLegsHom (𝟙 H) hx hx) :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (t ≪≫ Functor.isoWhiskerLeft L (eqToIso (hoCat.map_id _)) ≪≫
        Functor.rightUnitor L).symm) ≪≫ t₂
  exact exists_rowsTheta hH hH G (T₁ := homSpaceMapOfEq (𝟙 H) rfl rfl) tG F
    (E₁.hom () ()) t₁ L (toLegsHom (𝟙 H) hx hx) t' Q hQ σ hσ g hg' f hf

end Leg

variable (hP : P.IsStrictAtUnit e) {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K)) (α : symmMonoidalFun.resolution A ⟶ F)
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))

include hP kF hα in
/-- The hub of the model is complete, and the looped target carried to the model is an
equivalence. -/
theorem isCompleteNFoldSegal_hub :
    IsCompleteNFoldSegal (n := 2) (relHom (F.map (SegalGamma.unitHom (1 : ℕ)))) ∧
      (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)).IsEquivalence := by
  obtain ⟨Φ, c, hc, p, hΦ, -⟩ := exists_hubLeg P hP kF α hα
  have hone := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  refine ⟨(isCompleteNFoldSegal_iff_of_levelwise Φ (fun K => hone.2.1 K.unop)
    (kanComplex_relHom_obj _ (kF _) (kF _)) hΦ).1 hone, ?_⟩
  obtain ⟨hS, hE⟩ := isEquivalence_hoCat_map_of_levelwise (closedCellsMap 2 (n := 1) α)
    (kanComplex_closedCells_obj 2 (n := 1) _ fun _ _ => inferInstance)
    (kanComplex_closedCells_obj 2 (n := 1) _ kF)
    (isWeakEquivalence_closedCellsMap_app 2 (n := 1) α (fun _ _ => inferInstance) kF hα)
  have h₁ := isEquivalence_loopedTarget P hP
  have h₂ := hE (hS.1 (isSegalSpace_and_isEquivalence_loopToResolution P hP).1)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

include hP kF hα in
set_option maxHeartbeats 1000000 in
/-- **The reading of loops at the empty leg.**  An object over the hub whose image lies on the
empty leg is read at the regular bimodule category, and the loops of a family which goes in the
hub to arrows are read as the closed cells of these arrows, naturally in paths. -/
theorem exists_loopsReading
    (hFf : Canon.IsInjectivelyFibrant (modelHub F)) {hH : IsCompleteNFoldSegal (modelHub F)}
    {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
    {h : IsMarked τ} (M : MarkMap h (isMarked_cells hH)) {a : MarkedBicat h}
    {x : (modelHub F).Obj} (ha : M.pseudofunctor.obj a = pt hH x)
    {c : (Functor.const _).obj Δ[0] ⟶ ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌}
    (hx : c ≫ surfaceEmptyLeg F = (modelHub F).objPoint x ≫
      (curryMap (𝟙 (modelHub F))).app (op ⦋0⦌))
    (p : closedCells 2 (n := 1) F = legsHom (surfaceEmptyLeg F) (surfaceEmptyLeg F)) :
    haveI := (isCompleteNFoldSegal_hub P hP kF α hα).2
    ∃ E : HomReading (fun _ : Unit => a) (fun _ => FinBimodCat.regular (FinTensorCat.vect k)),
      ReadsLoops hH hx (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)) p M E := by
  obtain ⟨Φ, c₀, hc₀, p', hΦ, hL⟩ := exists_hubLeg P hP kF α hα
  have := (isCompleteNFoldSegal_hub P hP kF α hα).2
  have cF : ∀ K, IsWeakEquivalence (toUnit ((F.obj (0 : ℕ)).obj K)) := fun K =>
    IsWeakEquivalence.of_comp_left
      ((symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ K).comp (hα _ K))
      ((congrArg IsWeakEquivalence (CartesianMonoidalCategory.comp_toUnit _)).mpr
        (P.monoidal.1.isWeakEquivalence_toUnit_obj_zero K))
  have kU : ∀ K, SSet.KanComplex ((((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌).obj K) :=
    fun _ => kF _ _
  have cU : ∀ K, IsWeakEquivalence (toUnit ((((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌).obj K)) :=
    fun _ => cF _
  exact exists_loopsReading_of_leg (H := modelHub F) (l := surfaceEmptyLeg F) (c₀ := c₀) (c := c) (x := x)
    P hH hFf kU cU Φ hΦ hc₀ hx
    (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)) p ⟨eqToIso hL⟩ M ha

end FusionFieldTheory.Handles
