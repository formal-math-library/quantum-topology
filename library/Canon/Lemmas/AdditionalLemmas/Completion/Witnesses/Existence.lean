import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows

/-!
# Completions of n-fold Segal spaces exist

To complete an (n+1)-fold Segal space, one completes first its columns, which are n-fold Segal
spaces, and then its rows, which are Segal spaces.

## Main results

* `AdditionalLemmas.Completion.exists_functor_isCompletion_succ`
* `AdditionalLemmas.Completion.exists_functor_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas.Completion

variable {n : ℕ}

/-- A functor on simplicial objects in n-uple simplicial spaces with a natural map from the identity
gives one on (n+1)-uple simplicial spaces. -/
theorem exists_functor_curry {T : SimplicialObject (NUpleSimplicialSpace.{u} n) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : 𝟭 _ ⟶ T) :
    ∃ (F : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1)) (η : 𝟭 _ ⟶ F),
      ∀ X, ∃ e : (F.obj X).curry ≅ T.obj X.curry, curryMap (η.app X) ≫ e.hom = τ.app X.curry := by
  have i : ∀ (X : NUpleSimplicialSpace.{u} (n + 1)) k, IsIso (((splitJoin n).app X).app k) :=
    fun X k => inferInstanceAs (IsIso (X.map (relabelFirst n k.unop).op))
  have : ∀ X, IsIso ((splitJoin.{u} n).app X) := fun X =>
    have := i X
    NatIso.isIso_of_isIso_app _
  have : IsIso (splitJoin.{u} n) := NatIso.isIso_of_isIso_app _
  refine ⟨splitFirst n ⋙ T ⋙ joinFirst n, inv (splitJoin n) ≫
    Functor.whiskerLeft (splitFirst n) (Functor.whiskerRight τ (joinFirst n)), fun X =>
      ⟨joinSplitIso (T.obj X.curry), ?_⟩⟩
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun κ => ?_))
  let k : Fin (n + 1) → SimplexCategory := (consFunctor n).obj (a.unop, κ.unop)
  have hr : relabelFirst n k = 𝟙 k := funext fun j => by induction j using Fin.cases <;> rfl
  have h₂ : X.map (relabelFirst n k).op ≫ ((inv (splitJoin n)).app X).app (op k) = 𝟙 _ :=
    congrArg (fun t => (t.app X).app (op k)) (IsIso.hom_inv_id (splitJoin n))
  have h₁ : X.map (relabelFirst n k).op = 𝟙 (X.obj (op k)) :=
    (congrArg (fun r : k ⟶ k => X.map r.op) hr).trans (X.map_id (op k))
  have h : ((inv (splitJoin n)).app X).app (op k) = 𝟙 (X.obj (op k)) :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans h₂)
  show (((inv (splitJoin n)).app X).app (op k) ≫ ((τ.app X.curry).app a).app κ) ≫ 𝟙 _ =
    ((τ.app X.curry).app a).app κ
  rw [h]
  exact (Category.comp_id _).trans (Category.id_comp _)

/-- A map that an isomorphism of its target turns into a completion is one. -/
theorem isCompletion_of_comp_iso {X Y Y' : NUpleSimplicialSpace.{u} n} {c : X ⟶ Y} (e : Y ≅ Y')
    (h : IsCompletion (c ≫ e.hom)) : IsCompletion c := by
  have h' := h.2.2.comp_isIso e.inv
  rw [Category.assoc, e.hom_inv_id, Category.comp_id] at h'
  exact ⟨h.1, h.2.1.of_iso e.symm, h'⟩

/-- The natural maps from the columns of simplicial objects to their values under a functor. -/
def columnsUnit {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} (η : 𝟭 _ ⟶ L) :
    𝟭 (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⟶ (Functor.whiskeringRight _ _ _).obj L :=
  (Functor.whiskeringRight _ _ _).map η

/-- The natural maps from the rows of simplicial objects to their values under a functor. -/
def rowsUnit {L : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}} (η : 𝟭 _ ⟶ L) :
    𝟭 (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⟶
      flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ flipFunctor _ _ _ :=
  Functor.whiskerLeft (flipFunctor _ _ _)
    (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map η) (flipFunctor _ _ _))

/-- **The step of the completion.** Functorial completions of Segal spaces and of n-fold Segal
spaces give functorial completions of (n+1)-fold Segal spaces. -/
theorem exists_functor_isCompletion_succ
    {L₁ : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}} {η₁ : 𝟭 _ ⟶ L₁}
    (h₁ : ∀ Z, IsSegalSpace Z → IsCompleteSegalSpace (L₁.obj Z) ∧
      (∀ x y, IsWeakEquivalence (mapSpace.map (η₁.app Z) x y)) ∧
        Function.Surjective (SSet.mapπ₀ ((η₁.app Z).app (op ⦋0⦌))))
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X)) :
    ∃ (L' : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1)) (η' : 𝟭 _ ⟶ L'),
      ∀ X, IsNFoldSegal X → IsCompletion (η'.app X) := by
  obtain ⟨A, α, hα⟩ := exists_functor_curry (columnsUnit η)
  obtain ⟨B, β, hβ⟩ := exists_functor_curry (n := n) (rowsUnit η₁)
  refine ⟨A ⋙ B, α ≫ Functor.whiskerLeft A β, fun X hX => ?_⟩
  -- the columns
  obtain ⟨e, he⟩ := hα X
  have hc : ∀ a : SimplexCategory, IsCompletion ((curryMap (α.app X)).app (op a)) := fun a => by
    have h : (curryMap (α.app X)).app (op a) ≫ (e.app (op a)).hom = η.app (X.curry.obj (op a)) :=
      NatTrans.congr_app he (op a)
    exact isCompletion_of_comp_iso (e.app (op a)) (h ▸ hη _ (hX.curry_obj a))
  have hV := isNFoldSegal_of_isCompletion hX hc
  -- the rows
  obtain ⟨e', he'⟩ := hβ (A.obj X)
  have r := fun κ : Fin n → SimplexCategory => h₁ _ (hV.1.isSegalSpace_curry_comp_evaluation κ)
  have hY : IsCompletion (β.app (A.obj X)) := by
    refine isCompletion_of_isFullyFaithful hη hV (hc ⦋1⦌).2.1 (fun κ =>
      (r κ).1.of_iso (Functor.isoWhiskerRight e'.symm ((evaluation _ _).obj (op κ)))) (fun κ => ?_)
      fun κ => ?_
    · have hr := hV.1.isSegalSpace_curry_comp_evaluation κ.unop
      have h : Functor.whiskerRight (curryMap (β.app (A.obj X))) ((evaluation _ _).obj κ) ≫
          Functor.whiskerRight e'.hom ((evaluation _ _).obj κ) =
            η₁.app ((A.obj X).curry ⋙ (evaluation _ _).obj κ) := by
        rw [← Functor.whiskerRight_comp, he']
        rfl
      have h' : IsFullyFaithful (Functor.whiskerRight e'.hom ((evaluation _ _).obj κ)) :=
        isFullyFaithful_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
          (isWeakEquivalence_of_isIso _)
      rw [← h'.comp_iff, h]
      exact (isFullyFaithful_iff_forall_mapSpace (hr.1 0) (hr.1 1) ((r κ.unop).1.1.1 0)
        ((r κ.unop).1.1.1 1)).2 (r κ.unop).2.1
    · have h : ((curryMap (β.app (A.obj X))).app (op ⦋0⦌)).app κ ≫ (e'.hom.app (op ⦋0⦌)).app κ =
          (η₁.app ((A.obj X).curry ⋙ (evaluation _ _).obj κ)).app (op ⦋0⦌) :=
        NatTrans.congr_app (NatTrans.congr_app he' (op ⦋0⦌)) κ
      exact surjective_mapπ₀_of_comp_eq (h.trans (Category.id_comp _).symm)
        (isWeakEquivalence_of_isIso _).bijective_mapπ₀.1 (isWeakEquivalence_id _).bijective_mapπ₀.2
        (r κ.unop).2.2
  exact ⟨hX, hY.2.1, (isDwyerKanEquivalence_of_isCompletion hX hc).comp_of_isNFoldSegal hY.2.2
    hY.2.1.1⟩

/-- **Completions exist.** With functorial completions of Segal spaces, n-fold Segal spaces have
functorial completions for every `n`. -/
theorem exists_functor_isCompletion
    {L₁ : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}} {η₁ : 𝟭 _ ⟶ L₁}
    (h₁ : ∀ Z, IsSegalSpace Z → IsCompleteSegalSpace (L₁.obj Z) ∧
      (∀ x y, IsWeakEquivalence (mapSpace.map (η₁.app Z) x y)) ∧
        Function.Surjective (SSet.mapπ₀ ((η₁.app Z).app (op ⦋0⦌)))) :
    ∀ n : ℕ, ∃ (L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n) (η : 𝟭 _ ⟶ L),
      ∀ X, IsNFoldSegal X → IsCompletion (η.app X)
  | 0 => by
    obtain ⟨L, η, hL, hη⟩ := exists_kanReplacement_functor.{u} 0
    exact ⟨L, η, fun X hX => ⟨hX, (isCompleteNFoldSegal_zero_iff _).2 (hL X _), hη X _⟩⟩
  | n + 1 => by
    obtain ⟨L, η, hη⟩ := exists_functor_isCompletion h₁ n
    exact exists_functor_isCompletion_succ h₁ hη

end AdditionalLemmas.Completion
