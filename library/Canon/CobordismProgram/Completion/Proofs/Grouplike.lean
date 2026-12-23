import Canon.CobordismProgram.Completion.Proofs.TheoryValues
import Canon.CobordismProgram.Excision.Proofs.BordismSide
import Canon.CobordismProgram.Excision.Proofs.RealisedBordisms
import Canon.CobordismProgram.Realisation.Proofs.Evaluation

/-!
# Realisations of bordisms with structure are grouplike

If every theory on a diagram in a special `Γ`-space takes invertible values, the realisation of
the diagram is grouplike as soon as it is special: the vertices of the realisation are values of
the universal theory. So the realised bordisms with fields over a CW complex are grouplike, and
so are those over a finite subcomplex of the base.

## Main results

* `CobordismProgram.isGrouplikeSpecial_realise`
* `CobordismProgram.isGrouplikeSpecial_realisedSub_cellUnion`,
  `CobordismProgram.isGrouplikeSpecial_realise_fieldBord`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow Canon.Bordism
open Set Topology
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismProgram

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ}

/-- If all theories on a diagram in special `Γ`-spaces take invertible values, its realisation is
grouplike special as soon as the Kan replacement of that is a target. -/
theorem isGrouplikeSpecial_realise {F : Local.Diagram (n + 1)}
    (hT : Local.IsTarget (Excision.kanModel ((Excision.realise (n + 1)).obj F)))
    (hval : ∀ {D : SegalGamma ⥤ SSet.{0}}, IsSegalSpecial D →
      ∀ (Z : (coherentNat F (Functor.uncurry.obj (constantTarget (n + 1) D))) _⦋0⦌)
        (p : (F.obj (objectIndex (n + 1))) _⦋0⦌),
        IsInvertibleObj (constantTarget (n + 1) D)
          ((coherentNat.evalAt (objectIndex (n + 1)) p).app (op ⦋0⦌) Z)) :
    Excision.IsGrouplikeSpecial ((Excision.realise (n + 1)).obj F) where
  target := hT
  invertible x := by
    let R := Functor.curry.obj F ⋙ realisation (n + 1)
    let G := R ⋙ kanReplacement
    have hG : IsSegalSpecial G :=
      ⟨fun _ => kanComplex_kanReplacement_obj _, fun m => hT.special m (op fun i => i.elim0)⟩
    let η : R ⟶ G :=
      { app := fun m => kanReplacementUnit.app (R.obj m)
        naturality := fun _ _ f => kanReplacementUnit.naturality (R.map f) }
    obtain ⟨c, hc⟩ := (isWeakEquivalence_kanReplacementUnit_app
      (R.obj (1 : ℕ))).bijective_mapπ₀.2 (.mk x)
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    let c₀ : F ⟶ Functor.uncurry.obj (Functor.curry.obj F) :=
      (Functor.currying.counitIso.app F).inv
    let Z₀ := (constantComparison (Functor.curry.obj F) G).app (op ⦋0⦌) (coherentNat.ofNatTrans η)
    let T := Functor.uncurry.obj (constantTarget (n + 1) G)
    have hv : (coherentNat.evalAt (G := T) (objectIndex (n + 1)) p).app (op ⦋0⦌)
        ((coherentNat.precomp c₀ T).app (op ⦋0⦌) Z₀) = (η.app (1 : ℕ)).app (op ⦋0⦌) p := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentNat.precomp_evalAt (G := T) c₀ (objectIndex (n + 1)) p) (op ⦋0⦌)) Z₀
      refine h.trans ?_
      refine Eq.trans ?_ (coherentNat.evalAt_ofNatTrans η (1 : ℕ) p)
      exact congrArg (fun f => f.app (op ⦋0⦌) (coherentNat.ofNatTrans η))
        (constantComparison_evalAt (Functor.curry.obj F) G (1 : ℕ) p)
    obtain ⟨y, q, e, h₀, h₁, h₂⟩ := hv ▸ hval hG _ p
    have key : ∀ {a b : (G.obj (1 : ℕ)) _⦋0⦌},
        IsEquivalentObj ((constantTarget (n + 1) G).obj (1 : ℕ)) a b →
          SSet.π₀.mk a = SSet.π₀.mk b := fun h =>
      (isEquivalentObj_iff_of_isCompleteNFoldSegal
        ((isSymmetricMonoidalComplete_constantTarget hG (n + 1)).2 _) _ _).1 h
    exact ⟨y, q, e, (key h₀).trans hc, key h₁, key h₂⟩

section Principal

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [MulAction (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) P] {π : C(P, X)}

/-- A framed point at a point of the bundle over `S`, with values in the orbits over `S`. -/
def orbitAtPointOver (S : Set X) {p₀ : P} (hp₀ : π p₀ ∈ S) :
    Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)) ⟶
      (pointOrbitsOver (n := n + 1) π (extSub S)).toDiagram :=
  Local.Sub.lift (orbitAtPoint p₀) _ fun _ => ⟨_, _, rfl, fun _ => hp₀⟩

/-- **The realised bordisms with fields over a finite subcomplex are grouplike.** -/
theorem isGrouplikeSpecial_realisedSub_cellUnion
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) π)
    {S : Finset (Σ m, cell (univ : Set X) m)} (hS : IsClosedCells S) :
    Excision.IsGrouplikeSpecial
      (Excision.realisedSub (valuesOver (n := n + 1) π h.map_smul (cellUnion S))).toDiagram := by
  let W := valuesOver (n := n + 1) π h.map_smul (cellUnion S)
  have hT := Excision.isTarget_kanModel_realisedSub_valuesOver π h.map_smul (cellUnion S)
  refine isGrouplikeSpecial_realise (F := W.toDiagram) hT fun {D} hD Z p => ?_
  refine isInvertibleObj_evalAt_of_isLocal hD (overMap π h.map_smul (cellUnion S))
    (isLocal_overMap_cellUnion h
      (fun T U V hU hV hT => Excision.isLocal_valuesOver_cover h.map_smul hU hV hT) hS)
    (fun y => ?_) Z p
  obtain ⟨y, x, u, rfl, hu⟩ := y
  let u' : C(ExtSimplex 0, P) := u
  refine ⟨orbitAtPointOver (cellUnion S) (p₀ := u' ⟨fun _ => 1, Fin.sum_univ_one _⟩) (hu _), x,
    Subtype.ext (congrArg (fun w => Quot.mk _ (x, w)) ?_)⟩
  exact ContinuousMap.ext fun (s : ExtSimplex 0) => congrArg u' (Subsingleton.elim _ s)

/-- **The realised bordisms with fields of classes of a principal bundle over a CW complex are
grouplike.** -/
theorem isGrouplikeSpecial_realise_fieldBord
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) π) :
    Excision.IsGrouplikeSpecial
      ((Excision.realise (n + 1)).obj (Opens.fieldBord (structureClassType (n + 1) P))) := by
  refine isGrouplikeSpecial_realise (Excision.isTarget_kanModel_realise_fieldBord _)
    fun {D} hD Z p => isInvertibleObj_evalAt_of_isLocal hD (frameFieldMap (n := n + 1) P)
      (isLocal_frameFieldMap_of_excision h
        fun T U V hU hV hT => Excision.isLocal_valuesOver_cover h.map_smul hU hV hT)
      (fun y => ?_) Z p
  obtain ⟨p₀, σ, hσ⟩ := exists_orbitAtPoint_eq (P := P) y
  exact ⟨orbitAtPoint p₀, σ, hσ⟩

end Principal

end CobordismProgram
