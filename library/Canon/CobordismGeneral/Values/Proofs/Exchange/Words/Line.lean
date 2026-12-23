import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread
import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# The line of the first direction

The points of the first direction of a diagram on three directions, over the objects of the other
two, form a simplicial space. It is discretely fibrant and Segal when the diagram is injectively
fibrant and Segal, so two simplices, the last face of one being the first face of the other,
are the outer faces of a simplex, exactly.

## Main definitions and results

* `CobordismGeneral.Exchange.lineIndex`, `line`: the line of the first direction.
* `CobordismGeneral.Exchange.exists_outer_faces`: simplices with two given outer faces.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open CartesianMonoidalCategory (lift)
open Limits (pullback)
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Exchange

/-- A simplex of the first direction, over the objects of the other two. -/
abbrev lineIndex : SimplexCategory ⥤ (Fin 3 → SimplexCategory) :=
  Prod.sectL SimplexCategory ((cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌)) ⋙ DualPart.replaceFunctor 0 3

/-- The first coordinate is left adjoint to the index of the line. -/
def lineAdjunction : Pi.eval (fun _ : Fin 3 => SimplexCategory) 0 ⊣ lineIndex :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b _ =>
        { toFun := fun f m => match m with
            | 0 => f
            | 1 => SimplexCategory.isTerminalZero.from (b 1)
            | 2 => SimplexCategory.isTerminalZero.from (b 2)
          invFun := fun g => g 0
          left_inv := fun _ => rfl
          right_inv := fun _ => funext fun m => match m with
            | 0 => rfl
            | 1 => SimplexCategory.isTerminalZero.hom_ext _ _
            | 2 => SimplexCategory.isTerminalZero.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => funext fun m => match m with
        | 0 => rfl
        | 1 => SimplexCategory.isTerminalZero.hom_ext _ _
        | 2 => SimplexCategory.isTerminalZero.hom_ext _ _ }

/-- The line of the first direction of a diagram. -/
abbrev line (X : NUpleSimplicialSpace.{0} 3) : Canon.SimplicialSpace.{0} :=
  lineIndex.op ⋙ X

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The line of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_line (hF : Canon.IsInjectivelyFibrant X) :
    Canon.IsInjectivelyFibrant (line X) :=
  Canon.IsInjectivelyFibrant.of_adjunction (lineAdjunction.op.whiskerLeft SSet.{0})
    hF

/-- The line of an injectively fibrant diagram is discretely fibrant. -/
theorem isDiscretelyFibrant_line (hF : Canon.IsInjectivelyFibrant X) :
    Canon.SimplicialSpace.IsDiscretelyFibrant (line X) := fun K L c hc => by
  have : Mono (Canon.discreteSpaceMap c) := by
    have : ∀ a, Mono ((Canon.discreteSpaceMap c).app a) := fun a =>
      (NatTrans.mono_iff_mono_app _).2 fun _ => (NatTrans.mono_iff_mono_app c).1 hc a
    exact NatTrans.mono_of_mono_app _
  exact mapSpace.fibration_precomp _ (isInjectivelyFibrant_line hF)

/-- The line of a Segal diagram is Segal. -/
theorem isSegalSpace_line (hS : IsNUpleSegal X) : IsSegalSpace (line X) := by
  have e : lineIndex = sliceFunctor (0 : Fin 3) ((cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌)) :=
    DualPart.sectL_comp_replaceFunctor (0 : Fin 3) _
  change IsSegalSpace (lineIndex.op ⋙ X)
  rw [e]
  exact hS 0 _

/-- The outer facets of a simplex agree after deleting the first vertex of one and the last of
the other. -/
theorem δ_zero_comp_δ_last (n : ℕ) :
    SimplexCategory.δ (n := n) 0 ≫ SimplexCategory.δ (n := n + 1) (Fin.last (n + 2)) =
      SimplexCategory.δ (n := n) (Fin.last (n + 1)) ≫ SimplexCategory.δ (n := n + 1) 0 :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    apply Fin.ext
    change (((Fin.last (n + 2)).succAbove ((0 : Fin (n + 2)).succAbove i)).val : ℕ) =
      ((0 : Fin (n + 3)).succAbove ((Fin.last (n + 1)).succAbove i)).val
    simp))

/-- A vertex common to the two outer facets is a vertex of their common facet. -/
theorem exists_vertex_of_outer {n : ℕ} (i j : Fin (n + 2))
    (e : (SimplexCategory.δ (n := n + 1) (Fin.last (n + 2))).toOrderHom i =
      (SimplexCategory.δ (n := n + 1) 0).toOrderHom j) :
    ∃ k, (SimplexCategory.δ (n := n) 0).toOrderHom k = i ∧
      (SimplexCategory.δ (n := n) (Fin.last (n + 1))).toOrderHom k = j := by
  have e' : (i : ℕ) = (j : ℕ) + 1 := by
    have := congrArg Fin.val e
    change ((Fin.last (n + 2)).succAbove i).val = ((0 : Fin (n + 3)).succAbove j).val at this
    simpa using this
  have hi : (i : ℕ) < n + 2 := i.isLt
  let k : Fin (n + 1) := ⟨(j : ℕ), by omega⟩
  refine ⟨k, Fin.ext ?_, Fin.ext ?_⟩
  · change ((0 : Fin (n + 2)).succAbove k).val = (i : ℕ)
    simp [k, e']
  · change ((Fin.last (n + 1)).succAbove k).val = (j : ℕ)
    simp [k]

/-- The pair of the outer facets is the union of the faces opposite the first and last
vertices. -/
theorem pairShape_outer (n : ℕ) :
    Canon.SimplicialSpace.pairShape (SimplexCategory.δ (n := n + 1) (Fin.last (n + 2)))
        (SimplexCategory.δ (n := n + 1) 0) =
      (({0, Fin.last (n + 2)} : Finset (Fin (n + 3))).sup fun j =>
        SSet.stdSimplex.face (Finset.univ.erase j) : (Δ[n + 2] : SSet.{0}).Subcomplex) := by
  rw [Finset.sup_insert, Finset.sup_singleton, sup_comm, Canon.SimplicialSpace.pairShape]
  refine congrArg₂ (· ⊔ ·) ((Canon.SimplicialSpace.range_stdSimplexMap _).trans (congrArg _ ?_))
    ((Canon.SimplicialSpace.range_stdSimplexMap _).trans (congrArg _ ?_))
  · rw [← Finset.compl_singleton]
    exact Fin.image_succAbove_univ _
  · rw [← Finset.compl_singleton]
    exact Fin.image_succAbove_univ (0 : Fin (n + 1 + 1 + 1))

/-- In the line of a Segal injectively fibrant diagram a simplex restricts by an equivalence
to the pair of its outer facets. -/
theorem restrictionEquivalences_outer (hF : Canon.IsInjectivelyFibrant X)
    (hS : IsNUpleSegal X) (n : ℕ) :
    (line X).restrictionEquivalences (Canon.SimplicialSpace.pairShape
      (SimplexCategory.δ (n := n + 1) (Fin.last (n + 2)))
      (SimplexCategory.δ (n := n + 1) 0)).ι := by
  obtain ⟨hle, hh⟩ := Canon.SimplicialSpace.restrictsEquivalently_facets
    (isDiscretelyFibrant_line hF) (canon_isSegalSpace (isSegalSpace_line hS)) (n + 3) Finset.univ
    {0, Fin.last (n + 2)} (by simp)
    (Finset.ssubset_univ_iff.2 fun e => by
      have := congrArg Finset.card e
      have := Finset.card_le_two (a := (0 : Fin (n + 3))) (b := Fin.last (n + 2))
      simp only [Finset.card_univ, Fintype.card_fin] at *
      omega)
    ⟨by simp, fun _ _ => Fin.zero_le _⟩ ⟨by simp, fun _ _ => Fin.le_last _⟩ (by simp) (by simp)
  have : IsIso (SSet.stdSimplex.face Finset.univ : (Δ[n + 2] : SSet.{0}).Subcomplex).ι := by
    have htop : (SSet.stdSimplex.face Finset.univ : (Δ[n + 2] : SSet.{0}).Subcomplex) = ⊤ :=
      SSet.stdSimplex.face_univ _
    rw [htop]
    infer_instance
  have := Canon.SimplicialSpace.restrictionEquivalences_comp hh
    (Canon.SimplicialSpace.restrictionEquivalences_of_isIso _
      (SSet.stdSimplex.face Finset.univ : (Δ[n + 2] : SSet.{0}).Subcomplex).ι)
  rw [SSet.Subcomplex.homOfLE_ι] at this
  exact (pairShape_outer n) ▸ this

/-- **Outer faces.** Two simplices of the line, the last face of one being the first face of the
other, are the outer faces of a simplex. -/
theorem exists_outer_faces (hF : Canon.IsInjectivelyFibrant X)
    (hS : IsNUpleSegal X) {n : ℕ}
    (σ τ : ((line X).obj (op ⦋n + 1⦌)) _⦋0⦌)
    (h : ((line X).map (SimplexCategory.δ 0).op).app _ σ =
      ((line X).map (SimplexCategory.δ (Fin.last (n + 1))).op).app _ τ) :
    ∃ ρ : ((line X).obj (op ⦋n + 2⦌)) _⦋0⦌,
      ((line X).map (SimplexCategory.δ (Fin.last (n + 2))).op).app _ ρ = σ ∧
        ((line X).map (SimplexCategory.δ 0).op).app _ ρ = τ := by
  let u := SimplexCategory.δ (n := n + 1) (Fin.last (n + 2))
  let v := SimplexCategory.δ (n := n + 1) 0
  let a := SimplexCategory.δ (n := n) 0
  let b := SimplexCategory.δ (n := n) (Fin.last (n + 1))
  have w : a ≫ u = b ≫ v := δ_zero_comp_δ_last n
  have hab : ∀ i j, u.toOrderHom i = v.toOrderHom j →
      ∃ k, a.toOrderHom k = i ∧ b.toOrderHom k = j := exists_vertex_of_outer
  have key := restrictionEquivalences_outer hF hS n
  obtain ⟨e⟩ := Canon.SimplicialSpace.nonempty_arrowIso_pairMap (line X) w hab
  have := ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff e).1 key
    (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (inferInstanceAs (Mono _))
  let t : Δ[0] ⟶ pullback ((line X).map a.op) ((line X).map b.op) :=
    Limits.pullback.lift (SSet.yonedaEquiv.symm σ) (SSet.yonedaEquiv.symm τ)
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact h))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to ((line X).obj (op ⦋n + 2⦌)))
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
      (Canon.SimplicialSpace.pairMap (line X) w) t :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ σ)
    change sq.lift ≫ (line X).map u.op = _
    rw [← Limits.pullback.lift_fst ((line X).map u.op) ((line X).map v.op)
      (by rw [← (line X).map_comp, ← (line X).map_comp, ← op_comp, ← op_comp, w]),
      ← Category.assoc]
    exact (congrArg (· ≫ _) sq.fac_right).trans (Limits.pullback.lift_fst _ _ _)
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ τ)
    change sq.lift ≫ (line X).map v.op = _
    rw [← Limits.pullback.lift_snd ((line X).map u.op) ((line X).map v.op)
      (by rw [← (line X).map_comp, ← (line X).map_comp, ← op_comp, ← op_comp, w]),
      ← Category.assoc]
    exact (congrArg (· ≫ _) sq.fac_right).trans (Limits.pullback.lift_snd _ _ _)

end CobordismGeneral.Exchange
