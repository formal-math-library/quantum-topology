/-
The endomorphisms of an inserted object are those of the induced module.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.InducedObject
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMap
import Canon.FactorizationHomology.MarkedPointModule.InducedModule
import Canon.Lemmas.FurtherNotions.AnnulusCategory.CoendMaps

/-!
# Endomorphisms of an inserted object as those of an induced module

For every object `N` of a braided module category, the object inserted at `N` is the module
`B ⊗_F N` over the algebra `B` of internal endomorphisms of the distinguished object, induced from
`N` along the moment map of `B`.  So its endomorphisms are those of this module.

* `FactorizationHomology.Bridge.existsUnique_insertedModule_hom`: the universal property.
* `FactorizationHomology.Bridge.isInducedEnd_of_algEquiv`: the endomorphisms.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open MonoidalRightAction (internalEnd internalHomEv)
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u u' uE

attribute [local instance] endofunctorMonoidalCategory leftActionOfRight

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- A map is linear over an algebra exactly when it is over an isomorphic one. -/
theorem whiskerRight_act_comp_iff {B' B : A} (p : B ⟶ B') [IsIso p] {X Y : M} (a : B' ⊙ₗ X ⟶ X)
    (b : B' ⊙ₗ Y ⟶ Y) (g : X ⟶ Y) :
    (p ⊵ₗ X ≫ a) ≫ g = B ⊴ₗ g ≫ p ⊵ₗ Y ≫ b ↔ B' ⊴ₗ g ≫ b = a ≫ g := by
  rw [action_exchange_assoc, Category.assoc, cancel_epi, eq_comm]

variable (F : BraidedCategory.CoendAlgebra A) (EM : TensorCat.BraidedModuleCategory A M)
  [I : Canon.BraidedModuleCategory A M] (hI : I = loopsOfRight EM) (N : M)
  [(MonoidalRightAction.actionLeft A N).IsLeftAdjoint]
  (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N))
  (hρ : MonoidalRightAction.IsMomentMap F N EM.aut ρ.hom) {B : Mon A}

include hI hρ in
/-- A map from `N` to a module is linear over the coend algebra exactly when every pair acts at it
by its loop on `N`. -/
theorem smul_moduleOverEnd_comp_iff (φ : F.toMon ⟶ B) (Q : Mod M B.X) (v : N ⟶ Q.X) :
    ((Mod.comap ρ.hom).obj (moduleOverEnd N)).mod.smul ≫ v =
        F.toMon.X ⊴ₗ v ≫ ((Mod.comap φ.hom).obj Q).mod.smul ↔
      ∀ (V : A) [HasRightDual V], loopContraction N V ≫ v =
        ((Vᘁ : A) ⊗ V) ⊴ₗ v ≫ (F.ι V ≫ φ.hom) ⊵ₗ Q.X ≫ ModObj.smul := by
  subst hI
  let := loopsOfRight EM
  have h := (isMomentMap_iff EM N F ρ).1 hρ
  let i (V : A) [HasRightDual V] : (Vᘁ : A) ⊗ V ⟶ F.toMon.X := F.ι V
  let ev : (Mon.braidedOpposite (internalEnd (A := A) N)).X ⊙ₗ N ⟶ N := internalHomEv N N
  have h₁ (V : A) [HasRightDual V] : i V ⊵ₗ N ≫ (ρ.hom ⊵ₗ N ≫ ev) ≫ v =
      loopContraction N V ≫ v := by
    rw [← show (i V ≫ ρ.hom) ⊵ₗ N ≫ ev = loopContraction N V from h V, comp_actionHomLeft]
    simp only [Category.assoc]
  have h₂ (V : A) [HasRightDual V] :
      i V ⊵ₗ N ≫ F.toMon.X ⊴ₗ v ≫ φ.hom ⊵ₗ Q.X ≫ ModObj.smul =
        ((Vᘁ : A) ⊗ V) ⊴ₗ v ≫ (i V ≫ φ.hom) ⊵ₗ Q.X ≫ ModObj.smul := by
    rw [← action_exchange_assoc, ← comp_actionHomLeft_assoc]
  constructor
  · intro e V _
    exact (h₁ V).symm.trans ((congrArg (i V ⊵ₗ N ≫ ·) e).trans (h₂ V))
  · exact fun e => FurtherNotions.AnnulusCategory.action_hom_ext (P := N) F fun V _ =>
      (h₁ V).trans ((e V).trans (h₂ V).symm)

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] {E : Type uE} [Category.{v} E]
  {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  (L : LoopedAction act) (μB : (coendToOther F).toMon ⟶ algebra adj) (hA : RightDualFamily.{v} A)
  (hμ : ∀ (V : A) [HasRightDual V],
    (coendToOther F).ι V ≫ μB.hom = transpose adj (L.contraction O V))
  (ψ : algebra adj ≅ B)

/-- The object inserted at `N` as a module over `B`. -/
def insertedModule (N : M) : Mod M B.X :=
  let Y := (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N).obj
  (Mod.comap ψ.inv.hom).obj
    { X := Y.A
      mod :=
        { smul := moduleAct Y
          one_smul := moduleAct_one Y
          mul_smul := moduleAct_mul Y } }

omit [(MonoidalRightAction.actionLeft A N).IsLeftAdjoint] in
include hμ in
/-- The universal property of the inserted object as a module over `B`. -/
theorem existsUnique_insertedModule_hom {Q : Mod M B.X} (v : N ⟶ Q.X)
    (hv : ∀ (V : A) [HasRightDual V], loopContraction N V ≫ v =
      ((Vᘁ : A) ⊗ V) ⊴ₗ v ≫ (F.ι V ≫ (μB ≫ ψ.hom).hom) ⊵ₗ Q.X ≫ ModObj.smul) :
    ∃! f : insertedModule F adj μB hA ψ N ⟶ Q,
      insertedGenerator adj (coendToOther F).toCoendCowedge μB.hom hA N ≫ f.hom = v := by
  let Y := (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N).obj
  let Q' := (Mod.comap ψ.hom.hom).obj Q
  let Q₀ : (actionMonad (algebra adj) M).Algebra :=
    { A := Q.X
      a := Q'.mod.smul
      unit := by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) Q'.mod.one_smul).trans ?_)
        exact Iso.inv_hom_id _
      assoc := by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) Q'.mod.mul_smul).trans ?_)
        exact Iso.inv_hom_id_assoc _ _ }
  let p : B.X ⟶ (algebra adj).X := ψ.inv.hom
  let q : (algebra adj).X ⟶ B.X := ψ.hom.hom
  have : IsIso p := inferInstanceAs (IsIso ((Mon.forget A).map ψ.inv))
  let a : (algebra adj).X ⊙ₗ Y.A ⟶ Y.A := moduleAct Y
  let b : B.X ⊙ₗ Q.X ⟶ Q.X := ModObj.smul
  have key (g : Y.A ⟶ Q.X) : (p ⊵ₗ Y.A ≫ a) ≫ g = B.X ⊴ₗ g ≫ b ↔
      (algebra adj).X ⊴ₗ g ≫ q ⊵ₗ Q.X ≫ b = a ≫ g := by
    rw [← whiskerRight_act_comp_iff p, ← comp_actionHomLeft_assoc p q,
      show p ≫ q = 𝟙 _ from congrArg Mon.Hom.hom ψ.inv_hom_id, id_actionHomLeft, Category.id_comp]
  obtain ⟨f, hf, hf'⟩ := existsUnique_hom_insertedGenerator adj (X := Q₀) v L
    (coendToOther F).toCoendCowedge μB.hom hμ hA fun V _ => by
      refine (hv V).trans (congrArg (_ ≫ ·) ?_)
      let i : (Vᘁ : A) ⊗ V ⟶ (algebra adj).X := F.ι V ≫ μB.hom
      change (F.ι V ≫ μB.hom ≫ q) ⊵ₗ Q.X ≫ b = i ⊵ₗ Q.X ≫ q ⊵ₗ Q.X ≫ b
      rw [← comp_actionHomLeft_assoc]
      exact congrArg (· ⊵ₗ Q.X ≫ b) (Category.assoc (F.ι V) μB.hom q).symm
  refine ⟨Mod.Hom.mk' f.f ((key f.f).2 f.h), hf, fun g hg => Mod.hom_ext _ _ ?_⟩
  exact congrArg Monad.Algebra.Hom.f (hf' ⟨g.hom, (key g.hom).1 g.isModHom.smul_hom⟩ hg)

/-- The endomorphisms of the inserted object in the category at the marked point are those of the
module. -/
def endInsertedModule (N : M) :
    End (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N) ≃*
      End (insertedModule F adj μB hA ψ N) :=
  have : IsIso ψ.inv.hom := inferInstanceAs (IsIso ((Mon.forget A).map ψ.inv))
  { toFun f := Mod.Hom.mk' f.hom.f ((whiskerRight_act_comp_iff ψ.inv.hom _ _ _).2 f.hom.h)
    invFun g := ⟨⟨g.hom, (whiskerRight_act_comp_iff ψ.inv.hom _ _ _).1 g.isModHom.smul_hom⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }

variable {k : Type w} [CommRing k] [Preadditive M] [Linear k M]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]

include hμ hI hρ in
/-- An algebra that is the endomorphisms of the inserted object is that of the endomorphisms of the
module induced from `N` along the moment map. -/
theorem isInducedEnd_of_algEquiv {D : Type*} [Category* D] [Preadditive D] [Linear k D] {X : D}
    (e : End (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N) ≃ₐ[k]
      End X) :
    IsInducedEnd k (End X)ᵐᵒᵖ (show F.toMon ⟶ B from μB ≫ ψ.hom) ρ := by
  let φ : F.toMon ⟶ B := μB ≫ ψ.hom
  let P := insertedModule F adj μB hA ψ N
  let g : N ⟶ P.X := insertedGenerator adj (coendToOther F).toCoendCowedge μB.hom hA N
  let u : (Mod.comap ρ.hom).obj (moduleOverEnd N) ⟶ (Mod.comap φ.hom).obj P :=
    Mod.Hom.mk' g ((smul_moduleOverEnd_comp_iff F EM hI N ρ hρ φ P g).2 fun V _ => by
      refine (loopContraction_insertedGenerator adj (coendToOther F).toCoendCowedge μB.hom hA
        N V).trans (congrArg (_ ≫ ·) ?_)
      let i : (Vᘁ : A) ⊗ V ⟶ (coendToOther F).toMon.X := F.ι V
      have h : (i ≫ μB.hom ≫ ψ.hom.hom) ≫ ψ.inv.hom = i ≫ μB.hom := by
        rw [Category.assoc, Category.assoc, ← Mon.comp_hom', ψ.hom_inv_id]
        exact congrArg (i ≫ ·) (Category.comp_id _)
      let a : (algebra adj).X ⊙ₗ P.X ⟶ P.X := endAct adj
        (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N).obj
      exact ((comp_actionHomLeft_assoc (i ≫ μB.hom ≫ ψ.hom.hom) ψ.inv.hom P.X a).symm.trans
        (congrArg (· ⊵ₗ P.X ≫ a) h)).symm)
  refine ⟨P,
    { homEquiv := Equiv.ofBijective (fun f => u ≫ (Mod.comap φ.hom).map f)
        ((Function.bijective_iff_existsUnique _).2 fun v => ?_)
      homEquiv_comp := fun f g => by
        change u ≫ (Mod.comap φ.hom).map (g ≫ f) =
          (u ≫ (Mod.comap φ.hom).map g) ≫ (Mod.comap φ.hom).map f
        rw [Functor.map_comp, Category.assoc] },
    (e.symm.toMulEquiv.trans (endInsertedModule F adj μB hA ψ N)).op,
    ⟨fun a b => congrArg (fun t => t.hom.f) (map_add e.symm a.unop b.unop),
      fun r a => congrArg (fun t => t.hom.f) (map_smul e.symm r a.unop)⟩⟩
  obtain ⟨f, hf, hf'⟩ := existsUnique_insertedModule_hom F N adj L μB hA hμ ψ v.hom
    ((smul_moduleOverEnd_comp_iff F EM hI N ρ hρ φ _ v.hom).1 v.isModHom.smul_hom)
  exact ⟨f, Mod.hom_ext _ _ hf, fun f' h => hf' f' (congrArg Mod.Hom.hom h)⟩

end FactorizationHomology.Bridge

end
