/-
The action given by the attachment of discs is unique up to equivalence.
-/
import Canon.Lemmas.FactorizationHomology.AttachmentGauge
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.PrOperad.CellMap.TransfSquares

/-!
# Uniqueness of the action of the discs

* `FactorizationHomology.SendsAttachmentsTo.exists_equivalence`: naturally equivalent maps that
  send the attachments along one collar to two actions give equivalences of the module categories
  and of the algebras that carry one action to the other.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open CategoryTheory.MonoidalCategory.MonoidalRightAction (curriedAction)

noncomputable section

namespace PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A M A' M' : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] [MonoidalCategory A'.carrier]
  [MonoidalRightAction A'.carrier M'.carrier]

/-- Morphisms that commute up to isomorphism with the actions, with forgetting the module and
with inserting the unit object intertwine the actions: the one on the pair is the product of
those on the module and on the algebra, the latter not discarding its argument. -/
theorem nonempty_action_iso_of_squares
    (hM : IsCocontinuousMultilinear k (uncurry₂ (curriedAction A.carrier M.carrier).flip))
    (hM' : IsCocontinuousMultilinear k (uncurry₂ (curriedAction A'.carrier M'.carrier).flip))
    {U : pair M A ⟶ pair M' A'} {V : single M ⟶ single M'} {R : single A ⟶ single A'}
    {g : single A' ⟶ single A} (hR : R ≫ g ⟶ 𝟙 _)
    (sAct : U ≫ actionHom A' M' hM' ⟶ actionHom A M hM ≫ V)
    (sProj : U ≫ Hom.proj (pair M' A') 1 ⟶ Hom.proj (pair M A) 1 ≫ R)
    (sUnit : V ≫ actionUnitHom A' M' ⟶ actionUnitHom A M ≫ U) :
    Nonempty (Functor.uncurry.obj (curriedAction A.carrier M.carrier).flip ⋙ Hom.toFunctor V ≅
      (Hom.toFunctor V).prod (Hom.toFunctor R) ⋙
        Functor.uncurry.obj (curriedAction A'.carrier M'.carrier).flip) := by
  let inM : M.carrier ⥤ (single M).total := Functor.pi' fun _ : Fin 1 => 𝟭 M.carrier
  -- the component of the module does not depend on the algebra
  have hU₁ : U.1.1 (some 1) ≠ some 0 := fun h => by
    have e₁ : (Hom.proj (pair M' A') 1).1.1 (U.1.1 (some 1)) =
        R.1.1 ((Hom.proj (pair M A) 1).1.1 (some 1)) := congrFun sProj.2 (some 1)
    have e₂ : (Hom.proj (pair M A) 1).1.1 (some 1) = some 0 := Hom.index_proj _ _ _
    rw [h, e₂] at e₁
    have e₃ : R.1.1 (some 0) = none := e₁.symm.trans (Hom.index_proj (pair M' A') 1 0)
    have e₄ : g.1.1 (R.1.1 (some 0)) = some 0 := congrFun hR.2 (some 0)
    rw [e₃, g.2.1] at e₄
    exact absurd e₄ (Option.some_ne_none _).symm
  have hG : Hom.functor U ⋙ pairFst M' A' =
      (pairFst M A ⋙ inM ⋙ pairInlFunctor (𝟙_ A.carrier)) ⋙ Hom.functor U ⋙ pairFst M' A' := by
    obtain ⟨G, -, hG⟩ := U.2.2 0
    have hG' : Hom.functor U ⋙ pairFst M' A' =
        Pi.comap (fun i => (pair M A).cat i) Subtype.val ⋙ G := hG
    rw [hG']
    have key : Pi.comap (fun i => (pair M A).cat i)
        (Subtype.val : {i : Fin 2 // U.1.1 (some i) = some 0} → Fin 2) =
        (pairFst M A ⋙ inM ⋙ pairInlFunctor (𝟙_ A.carrier)) ⋙
          Pi.comap (fun i => (pair M A).cat i) Subtype.val := Functor.pi_ext _ _ fun j => by
      obtain ⟨i, hi⟩ := j
      fin_cases i
      · rfl
      · exact absurd hi hU₁
    exact congrArg (fun F => F ⋙ G) key
  let e₀ : Hom.functor U ⋙ pairFst M' A' ≅ pairFst M A ⋙ Hom.toFunctor V :=
    eqToIso hG ≪≫ Functor.isoWhiskerLeft (pairFst M A ⋙ inM)
      (Functor.isoWhiskerRight sUnit.1.symm (pairFst M' A'))
  let e₁ : Hom.functor U ⋙ pairSnd M' A' ≅ pairSnd M A ⋙ Hom.toFunctor R :=
    Functor.isoWhiskerRight sProj.1 (singleVal A') ≪≫
      Functor.isoWhiskerRight (NatIso.pi' (G := pairSnd M A ⋙ Functor.pi' fun _ : Fin 1 =>
        𝟭 A.carrier) fun j => eqToIso (by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))
        (Hom.multi R)
  let P : (pair M A).total ⥤ (pair M' A').total :=
    Functor.prod' (pairFst M A) (pairSnd M A) ⋙ (Hom.toFunctor V).prod (Hom.toFunctor R) ⋙
      pairFunctor M' A'
  let eU : Hom.functor U ≅ P := NatIso.pi' (Fin.cases e₀ (Fin.cases e₁ fun j => j.elim0))
  let eV : Hom.functor (actionHom A M hM) ⋙ Hom.functor V ⋙ singleVal M' ≅
      uncurry₂ (curriedAction A.carrier M.carrier).flip ⋙ Hom.toFunctor V :=
    Iso.refl _
  let e : uncurry₂ (curriedAction A.carrier M.carrier).flip ⋙ Hom.toFunctor V ≅
      P ⋙ uncurry₂ (curriedAction A'.carrier M'.carrier).flip :=
    eV.symm ≪≫ Functor.isoWhiskerRight sAct.1.symm (singleVal M') ≪≫
      Functor.isoWhiskerRight eU (uncurry₂ (curriedAction A'.carrier M'.carrier).flip)
  exact ⟨Functor.isoWhiskerLeft (pairFunctor M A) e⟩

end PrTensor.PrOp.Fam

namespace FactorizationHomology

open PrTensor PrTensor.PrOp.Fam Bridge

variable {k : Type w} [CommRing k]

/-- The edges of a map that sends attachments to an action: the attachment goes to the action,
the unit attachment to the insertion of the unit object, and forgetting the surface to the
projection. -/
theorem SendsAttachmentsTo.app_edges {𝔽 : (Mfld2Op.{w+1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w+1} false} {c : Surface.plane.{w+1} false ⟶ S} {A M : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (h : SendsAttachmentsTo 𝔽 c A M) :
    ∃ (hc : Surface.IsProperAtEnd c) (act : IsCocontinuousMultilinear k
      (uncurry₂ (curriedAction A.carrier M.carrier).flip)),
      𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachHom c hc)) = PrOp.edge (actionHom A M act) ∧
      𝔽.app _ (OperadicNerve.edge (Mfld2Op.besideDiskHom S)) = PrOp.edge (actionUnitHom A M) ∧
      𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) =
        PrOp.edge (Hom.proj (pair M A) 1) := by
  obtain ⟨hc, ⟨tensor, act, ⟨_, _, hT, -⟩, _, _, _, hU, -⟩, _, hB, -⟩ := h
  refine ⟨hc, act, ?_, ?_, ?_⟩
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 0 _)).trans
        ((congrArg ((PrOp.{w} k).δ 0) hT).trans (PrOp.δ_zero_triangle _ _ _))
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_two_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 2 _)).trans
        ((congrArg ((PrOp.{w} k).δ 2) hU).trans (PrOp.δ_two_triangle _ _ _))
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 0 _)).trans
        ((congrArg ((PrOp.{w} k).δ 0) hB).trans (PrOp.δ_zero_triangle _ _ _))

/-- **The action is unique up to equivalence.**  If naturally equivalent maps send the
attachments along one collar to actions of `A` on `M` and of `A'` on `M'`, there are equivalences
`Φ : M ≌ M'` and `Ψ : A ≌ A'` and a natural isomorphism `Φ (m ⊙ a) ≅ Φ m ⊙ Ψ a`. -/
theorem SendsAttachmentsTo.exists_equivalence {𝔽 𝔽' : (Mfld2Op.{w+1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w+1} false} {c : Surface.plane.{w+1} false ⟶ S} {A M A' M' : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    [MonoidalCategory A'.carrier] [MonoidalRightAction A'.carrier M'.carrier]
    (h : SendsAttachmentsTo 𝔽 c A M) (h' : SendsAttachmentsTo 𝔽' c A' M')
    (e : AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽') :
    ∃ (Φ : M.carrier ≌ M'.carrier) (Ψ : A.carrier ≌ A'.carrier),
      Nonempty (Functor.uncurry.obj (curriedAction A.carrier M.carrier).flip ⋙ Φ.functor ≅
        Φ.functor.prod Ψ.functor ⋙
          Functor.uncurry.obj (curriedAction A'.carrier M'.carrier).flip) := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := e.exists_invertibleTransformation
  obtain ⟨hc, act, hAct, hUnit, hProj⟩ := h.app_edges
  obtain ⟨hc', act', hAct', hUnit', hProj'⟩ := h'.app_edges
  obtain rfl : 𝔽 = endAt _ 0 ≫ H := h₀.symm
  obtain rfl : 𝔽' = endAt _ 1 ≫ H := h₁.symm
  obtain ⟨hW, hS⟩ := CellMap.obj_eq_of_app_edge H 0
    (Mfld2Op.edgeOf (Mfld2Op.attachHom c hc)) hAct
  obtain ⟨hW', hS'⟩ := CellMap.obj_eq_of_app_edge H 1
    (Mfld2Op.edgeOf (Mfld2Op.attachHom c hc)) hAct'
  obtain ⟨-, hP⟩ := CellMap.obj_eq_of_app_edge H 0
    (Mfld2Op.edgeOf (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) hProj
  obtain ⟨-, hP'⟩ := CellMap.obj_eq_of_app_edge H 1
    (Mfld2Op.edgeOf (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) hProj'
  obtain ⟨gV, lV, ⟨aV⟩, ⟨bV⟩⟩ := CellMap.exists_component_inverses H hH _ hS hS'
  obtain ⟨gR, lR, ⟨aR⟩, ⟨bR⟩⟩ := CellMap.exists_component_inverses H hH _ hP hP'
  obtain ⟨sAct⟩ := CellMap.nonempty_transf_square H
    (Mfld2Op.edgeOf (Mfld2Op.attachHom c hc)) hW hW' hS hS' hAct hAct'
  obtain ⟨sProj⟩ := CellMap.nonempty_transf_square H
    (Mfld2Op.edgeOf (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) hW hW' hP hP' hProj
      hProj'
  obtain ⟨sUnit⟩ := CellMap.nonempty_transf_square H
    (Mfld2Op.edgeOf (Mfld2Op.besideDiskHom S)) hS hS' hW hW' hUnit hUnit'
  obtain ⟨Φ, ⟨eΦ⟩⟩ := exists_equivalence_of_inverses _ aV bV
  obtain ⟨Ψ, ⟨eΨ⟩⟩ := exists_equivalence_of_inverses _ aR bR
  obtain ⟨i⟩ := nonempty_action_iso_of_squares act act' aR sAct sProj sUnit
  exact ⟨Φ, Ψ, ⟨Functor.isoWhiskerLeft _ eΦ ≪≫ i ≪≫
    Functor.isoWhiskerRight (NatIso.prod eΦ.symm eΨ.symm) _⟩⟩

end FactorizationHomology

end
