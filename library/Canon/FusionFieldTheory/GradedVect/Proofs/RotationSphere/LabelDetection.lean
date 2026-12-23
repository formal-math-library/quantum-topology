/-
Detection of the loop of one turn by labelled 2-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CellDetection
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.LoopNull

/-!
# Labels detect the loop of one turn

A 2-morphism whose endomorphisms are zero or invertible and a second one whose composite with it
is non-zero detect the loop of one turn: composition with the second sends only the trivial
automorphism of the first to the identity. This is read in the space of arrows between two objects
and, along the inclusion of arrows as pinned edges, in the homotopy bicategory of the cells of
degree one.

## Main results

* `FusionFieldTheory.RotationSphere.compositionDetectsTurn_zeroSlice`: detection from the
  composition functor of a complete 2-fold Segal space.
* `FusionFieldTheory.RotationSphere.detectsTurnAt_reading_two`: detection at labels.
* `FusionFieldTheory.RotationSphere.exists_two_of_isIso_comp`: a 2-cell that composes to an
  isomorphism with one conjugate to a label is conjugate to a label with non-zero composite.
-/

open CategoryTheory Bicategory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherCat.Bridge HigherBord Matrix TensorCat
  CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The objects of a 1-uple simplicial space as the points of level zero of its simplicial
space. -/
def objectsLevel (W : NUpleSimplicialSpace.{0} 1) :
    W.obj (op (zeroIndex 1)) ⟶ W.zeroSlice _⦋0⦌ :=
  W.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- The identification of objects is natural. -/
theorem objectsLevel_objectsMap {V W : NUpleSimplicialSpace.{0} 1} (F : V ⟶ W) :
    objectsLevel V ≫ objectsMap F = F.app (op (zeroIndex 1)) ≫ objectsLevel W :=
  F.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- The identification of objects is invertible. -/
theorem isIso_objectsLevel (W : NUpleSimplicialSpace.{0} 1) : IsIso (objectsLevel W) := by
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 _) (fun j => j.elim0) i
  have : IsIso (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :=
    ⟨g, funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) fun j => j.elim0),
      hom_zeroIndex_ext _ _⟩
  exact Functor.map_isIso W _

/-- **Composition detects the turn** at two arrows when composition with the second sends only
the trivial automorphism of the first to the identity. -/
theorem compositionDetectsTurn_zeroSlice {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {p q r : Y.Obj} (a : (Y.homSpace p q).Obj)
    (b : (Y.homSpace q r).Obj)
    (hdet : ∀ θ : hoCat.mk a ⟶ hoCat.mk a,
      (Core.compositionFunctor p q r hY).map (Prod.mkHom θ (𝟙 (hoCat.mk b))) = 𝟙 _ → θ = 𝟙 _) :
    CompositionDetectsTurn (X := Y.zeroSlice) (x := Y.objZero p) (y := Y.objZero q)
      (z := Y.objZero r) a b := by
  intro w c ha hb hc
  let a' : (Y.homSpace p q).Obj :=
    (w ≫ compSpace.first Y.zeroSlice _ _ _).app _ (oneApp ((ContinuousMap.yonedaPresheaf
        extSimplexTop (rotationGroup 2))) _)
  have : IsIso (objectsLevel (Y.homSpace p q)) := isIso_objectsLevel _
  have kY : ∀ M, SSet.KanComplex (Y.obj M) := fun M => hY.2.1 M.unop
  have : SSet.KanComplex ((Y.homSpace p q).zeroSlice _⦋0⦌) := kanComplex_homSpace_obj kY p q _
  obtain ⟨α, -⟩ := exists_conjugate_of_mk_eq (X := Y.homSpace p q)
    (f := SSet.const ((Y.homSpace p q).objZero a')) (f' := SSet.const ((Y.homSpace p q).objZero a))
    (mk_const_eq_of_π₀_eq ((π₀_mk_objZero_eq_iff _ a' a).2 ha))
    (k₀ := oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _)
        (const_app_vertex _ _) (const_app_vertex _ _) turnPath
    (intervalVertex_turnPath 0) (intervalVertex_turnPath 1)
    (by simp [SSet.comp_const]) (by simp [SSet.comp_const])
    (by simp [SSet.comp_const]) (by simp [SSet.comp_const])
  have side : ∀ {P : Y.Obj} {P' : Y.Obj} (F : Y.compSpace p q r ⟶ Y.homSpace P P')
      {g : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ (Y.homSpace P P').obj
          (op (zeroIndex 1))},
      HomotopyClass.mk (w ≫ F.app (op (zeroIndex 1))) = HomotopyClass.mk g →
      HomotopyClass.mk ((w ≫ objectsLevel (Y.compSpace p q r)) ≫ objectsMap F) =
        HomotopyClass.mk (g ≫ objectsLevel _) := fun F g h => by
    refine (congrArg HomotopyClass.mk (((Category.assoc _ _ _).trans
      (congrArg (w ≫ ·) (objectsLevel_objectsMap F))).trans (Category.assoc _ _ _).symm)).trans ?_
    exact HomotopyClass.mk_comp_congr_left h _
  obtain ⟨s, hs⟩ := exists_triangle_rotationLoop_of_composition hY
    (φ := (w ≫ compSpace.first Y.zeroSlice _ _ _) ≫ objectsLevel (Y.homSpace p q))
    (a := a') (b := b) (c := c) (w ≫ objectsLevel (Y.compSpace p q r))
    (side (Y.compFirst p q r) rfl)
    ((side (Y.compSecond p q r) hb).trans (congrArg _ (SSet.const_comp _ _)))
    ((side (Y.compComposite p q r) hc).trans (congrArg _ (SSet.const_comp _ _)))
    rfl (eq_id_of_map_mkHom_of_iso _ α (Iso.refl _) hdet)
  obtain ⟨t, ht⟩ := (isNullTurn_iff _).2 ⟨s, hs⟩
  have e := asIso (objectsLevel (Y.homSpace p q)) |>.hom_inv_id
  exact ⟨t ≫ (asIso (objectsLevel (Y.homSpace p q))).inv, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ (asIso (objectsLevel (Y.homSpace p q))).inv) ht).trans
      ((Category.assoc _ _ _).trans (congrArg (turnBoundary 1 ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.comp_id _))))))⟩

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k} {M N Q : FinBimodCat k C D}

open Dualizable

/-- Labels detect the turn in the space of arrows between two labelled objects. -/
theorem detectsTurnAt_zeroFunctor_twoClass (s : M ⟶ N) (t : N ⟶ Q)
    (hs : ∀ a : s ⟶ s, a = 0 ∨ IsIso a) (hst : 𝟙 (s ≫ t) ≠ 0) :
    DetectsTurnAt ((zeroFunctor (isCompleteNFoldSegal_oneHom P C D)).map (twoClass P s))
      ((zeroFunctor (isCompleteNFoldSegal_oneHom P C D)).map (twoClass P t)) := by
  have e : ∀ {M N : FinBimodCat k C D} (f : M ⟶ N),
      (zeroFunctor (isCompleteNFoldSegal_oneHom P C D)).map (twoClass P f) =
        SSet.π₀.mk (P.two f) := fun f => hoCat.lift_map_homMk _ _ _ _ _
  rw [e, e]
  exact (detectsTurnAt_mk_iff _ _).2 (compositionDetectsTurn_zeroSlice _ _ _ fun θ h =>
    eq_id_of_compositionFunctor_map_eq_id_of_iso P hs hst (Iso.refl _) (Iso.refl _) θ h)

/-- **Labels detect the turn** as 2-cells of the homotopy bicategory of the cells. -/
theorem detectsTurnAt_reading_two (s : M ⟶ N) (t : N ⟶ Q)
    (hs : ∀ a : s ⟶ s, a = 0 ∨ IsIso a) (hst : 𝟙 (s ≫ t) ≠ 0) :
    CellsDetectTurn ((reading P).two s) ((reading P).two t) :=
  (detectsTurnAt_pairPins_iff P.complete _ _).2 (detectsTurnAt_zeroFunctor_twoClass P s t hs hst)

omit [PerfectField k] in
/-- A 2-cell that composes to an isomorphism with one conjugate to a label is conjugate to a
label whose composite with that label is not zero. -/
theorem exists_two_of_isIso_comp {B : Type*} [Bicategory B] (R : TCReading k B)
    {f f' f'' : R.pt C ⟶ R.pt D} {φ : f ⟶ f'} {ψ : f' ⟶ f''} [IsIso (φ ≫ ψ)] {s : M ⟶ N}
    (hM : 𝟙 (𝟙 M) ≠ (0 : 𝟙 M ⟶ 𝟙 M)) {i : f ≅ R.one M} {j : f' ≅ R.one N}
    (hφ : φ = i.hom ≫ R.two s ≫ j.inv) :
    ∃ (t : N ⟶ M) (l : f'' ≅ R.one M), 𝟙 (s ≫ t) ≠ 0 ∧ ψ = j.hom ≫ R.two t ≫ l.inv := by
  let l := (asIso (φ ≫ ψ)).symm ≪≫ i
  obtain ⟨t, ht⟩ := R.exists_two (j.inv ≫ ψ ≫ l.hom)
  refine ⟨t, l, fun h0 => ?_, by simp [ht]⟩
  have e : R.two (s ≫ t) = R.two (𝟙 M) := by
    have hs : R.two s = i.inv ≫ φ ≫ j.hom := by simp [hφ]
    rw [R.two_comp, R.two_id, ht, hs]
    simp only [l, Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_hom, Iso.symm_hom, asIso_inv]
    rw [← Category.assoc φ ψ, IsIso.hom_inv_id_assoc, Iso.inv_hom_id]
  obtain ⟨g⟩ := R.two_eq_iff.1 e
  exact hM ((cancel_epi g.hom).1 (by
    rw [Limits.comp_zero, Category.comp_id, ← Category.id_comp g.hom, h0, Limits.zero_comp]))

end FusionFieldTheory.RotationSphere
