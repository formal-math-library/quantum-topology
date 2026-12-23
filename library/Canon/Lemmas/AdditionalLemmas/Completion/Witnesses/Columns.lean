import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Exact
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.TensorComplete

/-!
# Completion of the columns of an (n+1)-fold Segal space

An (n+1)-fold Segal space is a simplicial object in n-fold Segal spaces, its columns. When a map of
(n+1)-uple simplicial spaces is a completion on every column, its target is an (n+1)-fold Segal
space with complete columns, and the map is a Dwyer–Kan equivalence.

## Main results

* `AdditionalLemmas.Completion.isNFoldSegal_of_isCompletion`
* `AdditionalLemmas.Completion.isDwyerKanEquivalence_of_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas.Completion

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The two forms of the level of an (n+1)-uple simplicial space at the first index `a` agree. -/
theorem atFirstIndex_eq_curry_obj (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory) :
    atFirstIndex X a = X.curry.obj (op a) :=
  congrArg (fun F => Functor.op F ⋙ X)
    (Functor.pi_ext _ _ fun i => Fin.cases rfl (fun _ => rfl) i : frontIndex a = consAt n a)

/-- An (n+1)-uple simplicial space is an (n+1)-fold Segal space when its rows are Segal spaces, its
columns n-fold Segal spaces, and its first column is essentially constant. -/
theorem isNFoldSegal_of_curry
    (hr : ∀ K : Fin n → SimplexCategory, IsSegalSpace (X.curry ⋙ (evaluation _ _).obj (op K)))
    (hc : ∀ a : SimplexCategory, IsNFoldSegal (X.curry.obj (op a)))
    (h₀ : IsEssentiallyConstant (X.curry.obj (op ⦋0⦌))) : IsNFoldSegal X := by
  simp only [← atFirstIndex_eq_curry_obj] at hc h₀
  refine (isNFoldSegal_succ_iff X).2 ⟨fun K => ?_, hc, h₀⟩
  have h := hr fun j => K j.succ
  rwa [NUpleSimplicialSpace.curry_comp_evaluation X _ (K 0), consAt_obj_succ] at h

/-- An (n+1)-fold Segal space is complete when its columns and its first row are. -/
theorem isCompleteNFoldSegal_of_curry (hX : IsNFoldSegal X)
    (hc : ∀ a : SimplexCategory, IsCompleteNFoldSegal (X.curry.obj (op a)))
    (hr : IsCompleteSegalSpace (X.curry ⋙ (evaluation _ _).obj (op (zeroIndex n)))) :
    IsCompleteNFoldSegal X := by
  simp only [← atFirstIndex_eq_curry_obj] at hc
  refine (isCompleteNFoldSegal_succ_iff_atFirstIndex X).2 ⟨hX, hc, ?_⟩
  rwa [NUpleSimplicialSpace.curry_comp_evaluation X _ ⦋0⦌, consAt_zeroIndex] at hr

/-- A map of (n+1)-uple simplicial spaces that meets every path component of objects and induces
Dwyer–Kan equivalences of the spaces of arrows is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_surjective {φ : X ⟶ Y} (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hs : Function.Surjective
      (SSet.mapπ₀ (((curryMap φ).app (op ⦋0⦌)).app (op (zeroIndex n)))))
    (h : ∀ x x', IsDwyerKanEquivalence (homSpaceMap φ x x')) : IsDwyerKanEquivalence φ := by
  refine ⟨fun y => ?_, h⟩
  have hs : Function.Surjective
    (SSet.mapπ₀ (φ.app (op ((consAt n ⦋0⦌).obj (zeroIndex n))))) := hs
  rw [consAt_zeroIndex] at hs
  obtain ⟨c, hc⟩ := hs (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have := kY (op (zeroIndex (n + 1)))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  exact ⟨x, isEquivalentObj_of_edge Y e⟩

/-- A map of (n+1)-uple simplicial spaces whose columns are Dwyer–Kan equivalences is one. -/
theorem isDwyerKanEquivalence_of_curryMap {φ : X ⟶ Y} (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (h₁ : IsCompletion ((curryMap φ).app (op ⦋1⦌)))
    (h₀ : ∀ K, IsWeakEquivalence (((curryMap φ).app (op ⦋0⦌)).app K)) :
    IsDwyerKanEquivalence φ := by
  have kX := hX.kanComplex_level
  have kY := hY.kanComplex_level
  have cX : IsCompleteNFoldSegal (X.curry.obj (op ⦋0⦌)) :=
    hX.isEssentiallyConstant_curry_zero.isCompleteNFoldSegal fun K => kX _
  have cY : IsCompleteNFoldSegal (Y.curry.obj (op ⦋0⦌)) :=
    hY.isEssentiallyConstant_curry_zero.isCompleteNFoldSegal fun K => kY _
  have := kanComplex_stdSimplex_zero.{u}
  have cP : IsCompleteNFoldSegal (const n (Δ[0] : SSet.{u})) :=
    isCompleteNFoldSegal_const_of_kanComplex n Δ[0]
  refine isDwyerKanEquivalence_of_surjective kY (h₀ _).bijective_mapπ₀.2 fun x x' => ?_
  exact isDwyerKanEquivalence_hoPullbackFunctor_map _ _ h₁.1 (isNFoldSegal_tensor cX.1 cX.1)
    (fun K => kX _) (fun K => (cX.tensor cX).2.1 K.unop) (fun K => cP.2.1 K.unop) h₁.2.1
    (cY.tensor cY) cP (fun K => isWeakEquivalence_tensorHom (h₀ K) (h₀ K)) h₁.2.2
    (isDwyerKanEquivalence_id _)

/-- **Completion of the columns.** When the columns of an (n+1)-fold Segal space map to those of an
(n+1)-uple simplicial space by completions, that one is an (n+1)-fold Segal space. -/
theorem isNFoldSegal_of_isCompletion {φ : X ⟶ Y} (hX : IsNFoldSegal X)
    (hφ : ∀ a : SimplexCategory, IsCompletion ((curryMap φ).app (op a))) : IsNFoldSegal Y := by
  have kX := hX.kanComplex_level
  have c₀ : IsCompleteNFoldSegal (X.curry.obj (op ⦋0⦌)) :=
    hX.isEssentiallyConstant_curry_zero.isCompleteNFoldSegal fun K => kX _
  have nat : ∀ {a b : SimplexCategory} (f : a ⟶ b), X.curry.map f.op ≫ (curryMap φ).app (op a) =
      (curryMap φ).app (op b) ≫ Y.curry.map f.op := fun f => (curryMap φ).naturality f.op
  refine isNFoldSegal_of_curry (fun K => ⟨fun m => (hφ ⦋m⦌).2.1.2.1 K, fun m l => ?_⟩)
    (fun a => (hφ a).2.1.1) ?_
  · exact isHomotopyPullback_app_of_isCompletion
      (fun K => (hX.1.isSegalSpace_curry_comp_evaluation K.unop).2 m l)
      (map_subinterval_comp_map_const Y.curry m l) (nat _) (nat _) (nat _) (nat _)
      (fun K => kX _) (fun K => kX _) (fun K => kX _) c₀ (hφ _) (hφ _) (hφ _) (hφ _) (op K)
  · exact (isEssentiallyConstant_iff_of_levelwise _
      ((hφ ⦋0⦌).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal c₀ (hφ ⦋0⦌).2.1)).1
      hX.isEssentiallyConstant_curry_zero

/-- A map of (n+1)-fold Segal spaces whose columns are completions is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_isCompletion {φ : X ⟶ Y} (hX : IsNFoldSegal X)
    (hφ : ∀ a : SimplexCategory, IsCompletion ((curryMap φ).app (op a))) :
    IsDwyerKanEquivalence φ :=
  isDwyerKanEquivalence_of_curryMap hX (isNFoldSegal_of_isCompletion hX hφ) (hφ _)
    ((hφ ⦋0⦌).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal
      (hX.isEssentiallyConstant_curry_zero.isCompleteNFoldSegal fun _ => hX.kanComplex_level _)
      (hφ ⦋0⦌).2.1)

end AdditionalLemmas.Completion
