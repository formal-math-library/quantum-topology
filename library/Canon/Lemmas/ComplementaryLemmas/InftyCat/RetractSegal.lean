import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Retracts of n-fold Segal spaces, and constant diagrams

A retract of an n-fold Segal space is an n-fold Segal space, and so is an n-uple simplicial space
of Kan complexes whose degeneracy maps from the level `(0, …, 0)` are isomorphisms.

## Main results

* `ComplementaryLemmas.InftyCat.isNFoldSegal_of_retract`
* `ComplementaryLemmas.InftyCat.isNFoldSegal_of_isIso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace ComplementaryLemmas.InftyCat

/-- A retract of a Kan complex is a Kan complex. -/
theorem kanComplex_of_retract {A B : SSet.{u}} (h : Retract A B) (hB : SSet.KanComplex B) :
    SSet.KanComplex A := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff] at hB ⊢
  exact MorphismProperty.of_retract (P := J.rlp)
    { i := Arrow.homMk h.i (𝟙 _) (Limits.terminal.hom_ext _ _)
      r := Arrow.homMk h.r (𝟙 _) (Limits.terminal.hom_ext _ _) } hB

/-- A retract of a Segal space is a Segal space: its comparison maps are retracts. -/
theorem isSegalSpace_of_retract {X Y : SimplicialObject SSet.{u}} (h : Retract X Y)
    (hY : IsSegalSpace Y) : IsSegalSpace X := by
  have hKX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌) := fun m =>
    kanComplex_of_retract (h.map ((evaluation _ _).obj (op ⦋m⦌))) (hY.1 m)
  have hKY := hY.1
  refine ⟨hKX, fun m n => ?_⟩
  have w := map_subinterval_comp_map_const X m n
  have w' := (hY.2 m n).w
  refine .of_isWeakEquivalence_lift w (.of_retractArrow
    { i := Arrow.homMk (h.i.app _) (hoPullback.map (h.i.app _) (h.i.app _) (h.i.app _)
        (h.i.naturality _) (h.i.naturality _)) ?_
      r := Arrow.homMk (h.r.app _) (hoPullback.map (h.r.app _) (h.r.app _) (h.r.app _)
        (h.r.naturality _) (h.r.naturality _)) ?_
      retract := ?_ } (hY.2 m n).isWeakEquivalence_lift)
  · exact (hoPullback.comp_lift w' _).trans ((hoPullback.lift_congr _ (h.i.naturality _).symm
      (h.i.naturality _).symm).trans (hoPullback.lift_map w _ _ _ _ _).symm)
  · exact (hoPullback.comp_lift w _).trans ((hoPullback.lift_congr _ (h.r.naturality _).symm
      (h.r.naturality _).symm).trans (hoPullback.lift_map w' _ _ _ _ _).symm)
  · have e : ∀ a, h.i.app a ≫ h.r.app a = 𝟙 _ := fun a => by
      rw [← NatTrans.comp_app, h.retract, NatTrans.id_app]
    refine Arrow.hom_ext _ _ (e _) ?_
    change hoPullback.map _ _ _ (h.i.naturality _) (h.i.naturality _) ≫
      hoPullback.map _ _ _ (h.r.naturality _) (h.r.naturality _) = 𝟙 _
    apply hoPullback.hom_ext <;> simp [← Functor.map_comp, e]

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- A retract of an n-fold Segal space is an n-fold Segal space. -/
theorem isNFoldSegal_of_retract (h : Retract X Y) (hY : IsNFoldSegal Y) : IsNFoldSegal X :=
  ⟨fun i k => isSegalSpace_of_retract
      (h.map ((Functor.whiskeringLeft _ _ _).obj (sliceFunctor i k).op)) (hY.1 i k),
    fun i k l => .of_retractArrow
      { i := Arrow.homMk (h.i.app _) (h.i.app _) (h.i.naturality _).symm
        r := Arrow.homMk (h.r.app _) (h.r.app _) (h.r.naturality _).symm
        retract := Arrow.hom_ext _ _ (h.map ((evaluation _ _).obj _)).retract
          (h.map ((evaluation _ _).obj _)).retract } (hY.2 i k l)⟩

/-- The constant diagram on a Kan complex is an n-fold Segal space. -/
theorem isNFoldSegal_const (K : SSet.{u}) [SSet.KanComplex K] :
    IsNFoldSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) :=
  ⟨fun _ _ => isSegalSpace_const K, fun _ _ _ => isWeakEquivalence_id K⟩

/-- An n-uple simplicial space of Kan complexes whose degeneracy maps from the level `(0, …, 0)`
are isomorphisms is an n-fold Segal space. -/
theorem isNFoldSegal_of_isIso [SSet.KanComplex (X.obj (op (zeroIndex n)))]
    (h : ∀ k : Fin n → SimplexCategory, IsIso (X.map (toZero k).op)) : IsNFoldSegal X := by
  let e : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (X.obj (op (zeroIndex n))) ≅ X :=
    NatIso.ofComponents (fun k => asIso (X.map (toZero k.unop).op)) fun {k l} f => by
      have e : (toZero k.unop).op ≫ f = (toZero l.unop).op :=
        congrArg Quiver.Hom.op (hom_zeroIndex_ext (f.unop ≫ toZero k.unop) (toZero l.unop))
      simp [← e]
  exact (isNFoldSegal_const _).of_iso e

end ComplementaryLemmas.InftyCat
