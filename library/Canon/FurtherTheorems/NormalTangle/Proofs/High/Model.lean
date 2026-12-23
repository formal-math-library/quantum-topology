/-
The category of framed curves in high dimensions.
-/
import Canon.Lemmas.Tangle.Symmetric.CountExt
import Canon.Lemmas.Tangle.Symmetric.CountSchemes
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Completeness
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Morphisms
import Canon.Lemmas.FurtherTheorems.NormalTangle.Diagrams
import Canon.FurtherTheorems.NormalTangle.Representatives
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Model

/-!
# The category of framed curves in high dimensions

In a cube of dimension at least four, isotopy classes of framed curves are the morphisms of the
presented symmetric category.

## Main definitions

* `FieldTheoryResults.FramedCurves.highModel`
-/

open Set CategoryTheory MonoidalCategory TangleB
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

/-- The circles of a scheme have colours of two kinds. -/
theorem exists_schemeCount_eq {Z : Type*} {m n : ℕ} (e : Fin m × Bool ≃ Z)
    (ω : Fin m ⊕ Fin n → ℤˣ) : ∃ p q : ℕ, ∀ {S : Type} [MulAction ℤˣ S] (z : Z → S),
      schemeCount e ω z = open Classical in
        if ∀ i, z (e (i, true)) = ω (.inl i) • z (e (i, false)) then
          Nat.card S ^ p * Nat.card (MulAction.fixedPoints ℤˣ S) ^ q else 0 := by
  classical
  refine ⟨(Finset.univ.filter fun j => ω (.inr j) = 1).card,
    (Finset.univ.filter fun j => ¬ω (.inr j) = 1).card, fun {S} _ z => ?_⟩
  rw [schemeCount]
  refine if_congr Iff.rfl ?_ rfl
  rw [← Finset.prod_filter_mul_prod_filter_not _ fun j => ω (.inr j) = 1]
  congr 1 <;> refine Finset.prod_eq_pow_card fun j hj => ?_
  · rw [(Finset.mem_filter.1 hj).2]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun s => one_smul _ s)
  · rw [(Int.units_eq_one_or _).resolve_left (Finset.mem_filter.1 hj).2]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ⟨fun h ε => ?_, fun h => h _⟩)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact one_smul _ s
    · exact h

variable (n : ℕ) {a b : List Bool}

theorem obj_eq : ∀ u : List Bool, SymCat.strands.obj u = SymCat.ofList u
  | [] => rfl
  | s :: u => congrArg (SymCat.pt s ⊗ ·) (obj_eq u)

/-- **A framed tangle has the numbers of colourings of exactly one morphism.** -/
theorem existsUnique_symCount (M : FramedCurves (n + 1) a b) :
    ∃! f : SymCat.ofList a ⟶ SymCat.ofList b, ∀ (S : Type) [Finite S] [MulAction ℤˣ S]
      (x y : List S), symCount n f x y = numColourings M x y := by
  rw [← obj_eq a, ← obj_eq b]
  obtain ⟨P, p, q, e, ω, hP, hs⟩ := exists_isScheme M
  obtain ⟨p', q', h⟩ := exists_schemeCount_eq e ω
  obtain ⟨f, hf⟩ := SymCat.exists_count_eq (fun S _ _ => counts n) e (fun i => ω (.inl i))
    (upSign (n + 1)) (isFramedSystem_curve hs.hasPositions hP hs.arc_eq).sign_eq p' q'
  have h1 : ∀ (S : Type) [Finite S] [MulAction ℤˣ S] (x y : List S),
      symCount n f x y = numColourings M x y := fun S _ _ x y => by
    by_cases hxy : x.length = a.length ∧ y.length = b.length
    · obtain ⟨x, rfl⟩ := exists_ofFn_eq hxy.1
      obtain ⟨y, rfl⟩ := exists_ofFn_eq hxy.2
      exact (hf S x y).trans ((hs.numColourings_eq x y).trans (h _)).symm
    · rw [of_not_not fun h => hxy (length_eq_of_numColourings_ne_zero h)]
      exact (counts n).count_eq_zero f hxy
  exact ⟨f, h1, fun g hg => SymCat.hom_ext_of_count (fun S _ _ => counts n) fun S _ _ x y =>
    (hg S x y).trans (h1 S x y).symm⟩

/-- The morphism of the presented symmetric category that a framed tangle stands for. -/
def highHom (M : FramedCurves (n + 1) a b) : SymCat.ofList a ⟶ SymCat.ofList b :=
  (existsUnique_symCount n M).choose

variable {n}

theorem symCount_highHom (M : FramedCurves (n + 1) a b) {S : Type} [Finite S] [MulAction ℤˣ S]
    (x y : List S) : symCount n (highHom n M) x y = numColourings M x y :=
  (existsUnique_symCount n M).choose_spec.1 S x y

/-- A framed tangle of dimension three stands for the same morphism with more depths. -/
theorem highHom_suspends {v w : RibbonCat} (M : FramedCurves 1 v w) :
    highHom n (suspends n M) = SymCat.proj.map M.toHom :=
  ((existsUnique_symCount n (suspends n M)).choose_spec.2 (SymCat.proj.map M.toHom)
    fun _ _ _ x y => ribbonCount_toHom n M x y).symm

theorem highHom_eq_iff (hn : 1 ≤ n) {M N : FramedCurves (n + 1) a b} :
    highHom n M = highHom n N ↔ M.IsIsotopic N := by
  refine ⟨fun h => isIsotopic_of_numColourings_eq (by omega) fun S _ _ x y => ?_, fun h => ?_⟩
  · rw [← symCount_highHom, ← symCount_highHom, h]
  · exact (existsUnique_symCount n N).choose_spec.2 _ fun S _ _ x y => by
      rw [← numColourings_eq_of_isIsotopic h]
      exact symCount_highHom M x y

/-- The morphism that a tangle in space stands for becomes that of the tangle with more depths. -/
private theorem highHom_suspends_spaceModel {X Y : space}
    (M : FramedCurves 1 (spaceModel.signs X) (spaceModel.signs Y)) :
    highHom n (suspends n M) = SymCat.proj.map (spaceModel.homOf M) :=
  (highHom_suspends M).trans (congrArg SymCat.proj.map (spaceModel_homOf M).symm)

/-- **The category of framed curves in high dimensions.** -/
def highModel (n : ℕ) : TangleModel (high (n + 2)) :=
  Supplements.TangleModel.ofHoms (Equiv.refl (List Bool)) (fun M => highHom (n + 1) M)
    (homOf_eq_iff := fun _ _ => highHom_eq_iff (by omega))
    (exists_isStack := fun f g => by
      induction f using MonoidalQuotient.hom_induction with | h f =>
      induction g using MonoidalQuotient.hom_induction with | h g =>
      obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := spaceModel.exists_isStack f g
      exact ⟨suspends _ L, suspends _ M, suspends _ N, highHom_suspends_spaceModel M,
        highHom_suspends_spaceModel N,
        (highHom_suspends_spaceModel L).trans (congrArg SymCat.proj.map hL), isStack_suspends h _⟩)
    (signs_tensorUnit := rfl)
    (signs_tensorObj := fun _ _ => rfl)
    (signs_dual := fun _ => spaceModel.signs_dual _)
    (exists_isBeside := fun f g => by
      induction f using MonoidalQuotient.hom_induction with | h f =>
      induction g using MonoidalQuotient.hom_induction with | h g =>
      obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := spaceModel.exists_isBeside f g
      exact ⟨suspends _ L, suspends _ M, suspends _ N, highHom_suspends_spaceModel M,
        highHom_suspends_spaceModel N,
        (highHom_suspends_spaceModel L).trans ((congrArg SymCat.proj.map hL).trans
          (MonoidalQuotient.functor_map_tensorHom SymCat.Flip _ _)), isBeside_suspends h _⟩)
    (exists_isMirror := fun f => by
      induction f using MonoidalQuotient.hom_induction with | h f =>
      obtain ⟨M, N, rfl, hM, h⟩ := spaceModel.exists_isMirror f
      exact ⟨suspends _ M, suspends _ N, highHom_suspends_spaceModel N,
        (highHom_suspends_spaceModel M).trans (congrArg SymCat.proj.map hM),
        isMirror_suspends h _⟩)
    (exists_associator := fun X Y Z => by
      obtain ⟨M, hM, h⟩ := spaceModel.exists_associator X Y Z
      exact ⟨suspends _ M, (highHom_suspends_spaceModel M).trans (congrArg SymCat.proj.map hM),
        isUpright_suspends h _⟩)
    (exists_leftUnitor := fun X => by
      obtain ⟨M, hM, h⟩ := spaceModel.exists_leftUnitor X
      exact ⟨suspends _ M, (highHom_suspends_spaceModel M).trans (congrArg SymCat.proj.map hM),
        isUpright_suspends h _⟩)
    (exists_rightUnitor := fun X => by
      obtain ⟨M, hM, h⟩ := spaceModel.exists_rightUnitor X
      exact ⟨suspends _ M, (highHom_suspends_spaceModel M).trans (congrArg SymCat.proj.map hM),
        isUpright_suspends h _⟩)
    (exists_isCup := fun X hX => by
      obtain ⟨M, hM, h⟩ := spaceModel.exists_isCup X hX
      exact ⟨suspends _ M, (highHom_suspends_spaceModel M).trans (congrArg SymCat.proj.map hM),
        isCup_suspends h _⟩)
    (exists_isCrossing := fun _ X Y hX hY => by
      obtain ⟨M, hM, h⟩ := spaceModel.exists_isCrossing one_pos X Y hX hY
      exact ⟨suspends _ M, (highHom_suspends_spaceModel M).trans (congrArg SymCat.proj.map hM),
        isCrossing_suspends h _⟩)

end FieldTheoryResults.FramedCurves
