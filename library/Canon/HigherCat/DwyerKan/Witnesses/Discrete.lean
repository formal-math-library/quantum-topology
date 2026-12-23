import Canon.HigherCat.DwyerKan.Sanity
import Canon.Lemmas.HigherCat.UnderlyingSegalDiscrete

/-!
# Dwyer–Kan equivalences of multi-simplicial sets

A map of multi-simplicial sets, read as uple simplicial spaces with discrete levels, is a Dwyer–Kan
equivalence as soon as it is surjective on objects and bijective between the elements that join two
objects.

## Main results

* `HigherCat.isDwyerKanEquivalence_whiskerRight_discrete`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} {S T : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u} (φ : S ⟶ T)

/-- An end in the first direction of a simplex of shape `(1, K)`. -/
abbrev firstEnd (K : Fin n → SimplexCategory) (v : Fin 2) :
    (consFunctor n).obj (⦋0⦌, K) ⟶ (consFunctor n).obj (⦋1⦌, K) :=
  (consFunctor n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 K))

/-- An element at `(1, K)` joins the degenerate images of two objects. -/
def JoinsObjects (x x' : S.obj (op (zeroIndex (n + 1)))) (K : Fin n → SimplexCategory)
    (e : S.obj (op ((consFunctor n).obj (⦋1⦌, K)))) : Prop :=
  S.map (firstEnd K 0).op e = S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op x ∧
    S.map (firstEnd K 1).op e = S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op x'

/-- A map of multi-simplicial sets that is surjective on objects and bijective between the elements
that join two objects is a Dwyer–Kan equivalence of the associated uple simplicial spaces. -/
theorem isDwyerKanEquivalence_whiskerRight_discrete
    (h₀ : Function.Surjective (φ.app (op (zeroIndex (n + 1)))))
    (h₁ : ∀ x x' K (e' : T.obj (op ((consFunctor n).obj (⦋1⦌, K)))),
      JoinsObjects (φ.app _ x) (φ.app _ x') K e' →
        ∃! e, JoinsObjects x x' K e ∧ φ.app _ e = e') :
    IsDwyerKanEquivalence (n := n + 1) (Functor.whiskerRight φ discrete) := by
  refine ⟨fun y => ?_, fun x x' => isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (fun _ => discrete_kanComplex _) x x')
    (kanComplex_homSpace_obj (fun _ => discrete_kanComplex _) _ _) fun K => ?_⟩
  · obtain ⟨x, hx⟩ := h₀ y
    refine ⟨x, ?_⟩
    rw [show objMap (Functor.whiskerRight φ discrete) x = y from hx]
    exact IsEquivalentObj.refl _ y
  · dsimp only [homSpaceMap, hoPullbackFunctor.map]
    refine (isWeakEquivalence_hoPullback_map_discrete_iff
      (A := S.obj (op ((consFunctor n).obj (⦋1⦌, K.unop))))
      (A' := T.obj (op ((consFunctor n).obj (⦋1⦌, K.unop))))
      (discreteSpace.hasConstantPaths₂ _ _) (discreteSpace.hasConstantPaths₂ _ _)
      (fun e => φ.app _ e) _ _ _).2 ⟨fun a b hab => ?_, fun b => ?_⟩
    · have ha : JoinsObjects x x' K.unop a.1 := Prod.ext_iff.1 a.2
      have hb : JoinsObjects x x' K.unop b.1 := Prod.ext_iff.1 b.2
      have hab' : φ.app _ a.1 = φ.app _ b.1 := congrArg Subtype.val hab
      have he : JoinsObjects (φ.app _ x) (φ.app _ x') K.unop (φ.app _ a.1) := by
        constructor
        · refine (NatTrans.naturality_apply φ _ _).symm.trans
            ((congrArg (φ.app _) ha.1).trans ?_)
          exact NatTrans.naturality_apply φ _ _
        · refine (NatTrans.naturality_apply φ _ _).symm.trans
            ((congrArg (φ.app _) ha.2).trans ?_)
          exact NatTrans.naturality_apply φ _ _
      obtain ⟨e, -, huniq⟩ := h₁ x x' K.unop _ he
      exact Subtype.ext ((huniq a.1 ⟨ha, rfl⟩).trans (huniq b.1 ⟨hb, hab'.symm⟩).symm)
    · obtain ⟨e, ⟨he, hφ⟩, -⟩ := h₁ x x' K.unop b.1 (Prod.ext_iff.1 b.2)
      exact ⟨⟨e, Prod.ext_iff.2 he⟩, Subtype.ext hφ⟩

end HigherCat
