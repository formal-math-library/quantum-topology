import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Columns
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Descent
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.RestrictObjects
import Canon.Lemmas.Checks.FunctorSpace.AllDirections

/-!
# Completion of the rows of an (n+1)-fold Segal space

Let an (n+1)-fold Segal space have complete n-fold Segal spaces as columns, and complete each of its
rows, a Segal space, for itself. The result is a complete (n+1)-fold Segal space. To see this, one
restricts its objects to the degenerate ones. The columns of the restriction are complete by
descent, so it is a complete (n+1)-fold Segal space; hence all its rows are complete, and they agree
with those of the result.

## Main results

* `AdditionalLemmas.Completion.isCompletion_of_isFullyFaithful`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas.Completion

/-- A fully faithful map of complete Segal spaces that meets every path component of objects is a
weak homotopy equivalence at every level. -/
theorem IsFullyFaithful.isWeakEquivalence_app {Z Z' : SimplicialObject SSet.{u}} {φ : Z ⟶ Z'}
    (h : IsFullyFaithful φ) (hZ : IsCompleteSegalSpace Z) (hZ' : IsCompleteSegalSpace Z')
    (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) (m : ℕ) :
    IsWeakEquivalence (φ.app (op ⦋m⦌)) := by
  have h₀ := isWeakEquivalence_app_zero_of_isCompleteSegalSpace hZ hZ' φ
    ((isFullyFaithful_iff_forall_mapSpace (hZ.1.1 0) (hZ.1.1 1) (hZ'.1.1 0) (hZ'.1.1 1)).1 h) hs
  exact isWeakEquivalence_app_of_isSegalSpace hZ.1 hZ'.1 φ h₀
    ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
      (isWeakEquivalence_tensorHom h₀ h₀)).1 h).2 m

/-- A product of two maps that meet every path component meets every path component. -/
theorem surjective_mapπ₀_tensorHom {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (hf : Function.Surjective (SSet.mapπ₀ f)) (hg : Function.Surjective (SSet.mapπ₀ g)) :
    Function.Surjective (SSet.mapπ₀ (f ⊗ₘ g)) := by
  intro c
  obtain ⟨⟨b, b'⟩, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, ha⟩ := hf (SSet.π₀.mk b)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨a', ha'⟩ := hg (SSet.π₀.mk b')
  obtain ⟨a', rfl⟩ := SSet.π₀.mk_surjective a'
  exact ⟨SSet.π₀.mk (a, a'), π₀_mk_prod_eq ha ha'⟩

/-- In a square whose second side is injective on path components, the first side meets every path
component when the other two do. -/
theorem surjective_mapπ₀_of_comp_eq {A B A' B' : SSet.{u}} {f : A ⟶ B} {β : B ⟶ B'} {α : A ⟶ A'}
    {g : A' ⟶ B'} (w : f ≫ β = α ≫ g) (hβ : Function.Injective (SSet.mapπ₀ β))
    (hα : Function.Surjective (SSet.mapπ₀ α)) (hg : Function.Surjective (SSet.mapπ₀ g)) :
    Function.Surjective (SSet.mapπ₀ f) := by
  intro b
  obtain ⟨a', ha'⟩ := hg (SSet.mapπ₀ β b)
  obtain ⟨a, rfl⟩ := hα a'
  exact ⟨a, hβ (by rw [← SSet.mapπ₀_comp_apply, w, SSet.mapπ₀_comp_apply, ha'])⟩

section Simplicial

variable {n : ℕ} {T : SimplicialObject (NUpleSimplicialSpace.{u} n)}

/-- The columns of a simplicial object with Segal spaces as rows are complete n-fold Segal spaces
when the first two are. -/
theorem isCompleteNFoldSegal_obj_of_isSegalSpace
    (hT : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (T ⋙ (evaluation _ _).obj (op κ)))
    (h₀ : IsCompleteNFoldSegal (T.obj (op ⦋0⦌))) (h₁ : IsCompleteNFoldSegal (T.obj (op ⦋1⦌))) :
    ∀ m : ℕ, IsCompleteNFoldSegal (T.obj (op ⦋m⦌))
  | 0 => h₀
  | m + 1 => by
    have hm := isCompleteNFoldSegal_obj_of_isSegalSpace hT h₀ h₁ m
    have k : ∀ K, SSet.KanComplex ((T.obj (op ⦋m + 1⦌)).obj K) := fun K => (hT K.unop).1 (m + 1)
    have w := map_subinterval_comp_map_const T m 1
    have c := isCompleteNFoldSegal_hoPullbackFunctor
      (T.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) hm h₀ h₁
    refine (isCompleteNFoldSegal_iff_of_levelwise (hoPullbackFunctor.lift w) k
      (fun K => c.2.1 K.unop) fun K => ?_).2 c
    have := (hT K.unop).1 m
    have := (hT K.unop).1 0
    have := (hT K.unop).1 1
    exact ((hT K.unop).2 m 1).isWeakEquivalence_lift

/-- In a simplicial object with Segal spaces as rows, complete n-fold Segal spaces as columns, an
essentially constant first column and a complete first row, every row is complete. -/
theorem isCompleteSegalSpace_comp_evaluation
    (hT : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (T ⋙ (evaluation _ _).obj (op κ)))
    (hc : ∀ a : SimplexCategory, IsCompleteNFoldSegal (T.obj (op a)))
    (h₀ : IsEssentiallyConstant (T.obj (op ⦋0⦌)))
    (hr : IsCompleteSegalSpace (T ⋙ (evaluation _ _).obj (op (zeroIndex n))))
    (κ : Fin n → SimplexCategory) : IsCompleteSegalSpace (T ⋙ (evaluation _ _).obj (op κ)) := by
  let e : ((joinFirst n).obj T).curry ≅ T := joinSplitIso T
  have hQ : IsCompleteNFoldSegal ((joinFirst n).obj T) := isCompleteNFoldSegal_of_curry
    (isNFoldSegal_of_curry (fun κ => (hT κ).of_iso (Functor.isoWhiskerRight e.symm _))
      (fun a => ((hc a).of_iso (e.symm.app (op a))).1) (h₀.of_iso (e.symm.app (op ⦋0⦌))))
    (fun a => (hc a).of_iso (e.symm.app (op a))) (hr.of_iso (Functor.isoWhiskerRight e.symm _))
  have h := Checks.FunctorSpace.isCompleteSegalSpace_slice hQ 0 ((consAt n ⦋0⦌).obj κ)
  rw [← NUpleSimplicialSpace.curry_comp_evaluation] at h
  exact h.of_iso (Functor.isoWhiskerRight e _)

section Restrict

variable {V S : SimplicialObject (NUpleSimplicialSpace.{u} n)} {σ : V ⟶ S}
  (kV : ∀ a K, SSet.KanComplex ((V.obj a).obj K)) (kS : ∀ a K, SSet.KanComplex ((S.obj a).obj K))

include kV kS

/-- The restriction of the objects keeps fully faithful maps. -/
theorem isFullyFaithful_restrictObjects_map {κ : (Fin n → SimplexCategory)ᵒᵖ}
    (h : IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ))) : IsFullyFaithful
      (Functor.whiskerRight ((restrictObjects n).map σ) ((evaluation _ _).obj κ)) := by
  have h := h.comp_iff.2 (isFullyFaithful_restrictObjectsι V kV κ)
  rw [← Functor.whiskerRight_comp] at h
  refine (isFullyFaithful_restrictObjectsι S kS κ).comp_iff.1 ?_
  rw [← Functor.whiskerRight_comp]
  exact (restrictObjectsι n).naturality σ ▸ h

/-- The objects of the restriction meet every path component. -/
theorem surjective_mapπ₀_restrictObjects_map
    (hs : Function.Surjective (SSet.mapπ₀ ((σ.app (op ⦋0⦌)).app (op (zeroIndex n)))))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Surjective (SSet.mapπ₀ ((((restrictObjects n).map σ).app (op ⦋0⦌)).app K)) := by
  have hι : ∀ W : SimplicialObject (NUpleSimplicialSpace.{u} n),
      (∀ a K, SSet.KanComplex ((W.obj a).obj K)) → IsWeakEquivalence
        ((((restrictObjectsι n).app W).app (op ⦋0⦌)).app (op (zeroIndex n))) := fun W kW => by
    refine isWeakEquivalence_restrictObjectsι_app_app_app W kW _ _ ?_
    rw [toZero_zeroIndex]
    exact isWeakEquivalence_of_isIso _
  have h := surjective_mapπ₀_of_comp_eq
    (NatTrans.congr_app (NatTrans.congr_app ((restrictObjectsι n).naturality σ) (op ⦋0⦌))
      (op (zeroIndex n))) (hι S kS).bijective_mapπ₀.1 (hι V kV).bijective_mapπ₀.2 hs
  intro c
  obtain ⟨b, rfl⟩ := (isEssentiallyConstant_restrictObjects_obj_zero S K.unop).bijective_mapπ₀.2 c
  obtain ⟨a, rfl⟩ := h b
  refine ⟨SSet.mapπ₀ ((((restrictObjects n).obj V).obj (op ⦋0⦌)).map (toZero K.unop).op) a, ?_⟩
  have e := (((restrictObjects n).map σ).app (op ⦋0⦌)).naturality (toZero K.unop).op
  exact ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun f => SSet.mapπ₀ f a) e)).trans
    (SSet.mapπ₀_comp_apply _ _ _)

/-- The arrows of the restriction of the objects form a complete n-fold Segal space when those of
a source with the same spaces of arrows do. -/
theorem isCompleteNFoldSegal_restrictObjects_obj_one
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X))
    (h₀ : IsEssentiallyConstant (V.obj (op ⦋0⦌))) (h₁ : IsCompleteNFoldSegal (V.obj (op ⦋1⦌)))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ)))
    (hs : Function.Surjective (SSet.mapπ₀ ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))) :
    IsCompleteNFoldSegal (((restrictObjects n).obj S).obj (op ⦋1⦌)) := by
  have c : ∀ W : SimplicialObject (NUpleSimplicialSpace.{u} n),
      (∀ a K, SSet.KanComplex ((W.obj a).obj K)) →
        IsCompleteNFoldSegal (((restrictObjects n).obj W).obj (op ⦋0⦌)) := fun W kW =>
    (isEssentiallyConstant_restrictObjects_obj_zero W).isCompleteNFoldSegal
      (kanComplex_restrictObjects_obj_obj W kW _)
  have hs' := surjective_mapπ₀_restrictObjects_map kV kS hs
  refine isCompleteNFoldSegal_of_cover (p := ((restrictObjects n).map σ).app (op ⦋1⦌))
    (q := ends ((restrictObjects n).obj V)) (r := ends ((restrictObjects n).obj S))
    (s := ((restrictObjects n).map σ).app (op ⦋0⦌) ⊗ₘ ((restrictObjects n).map σ).app (op ⦋0⦌))
    (fun K => isFullyFaithful_restrictObjects_map kV kS (h K))
    (fun K => surjective_mapπ₀_tensorHom (hs' K) (hs' K))
    (kanComplex_restrictObjects_obj_obj S kS _) hη ?_ ((c V kV).tensor (c V kV))
    ((c S kS).tensor (c S kS))
  exact (isCompleteNFoldSegal_iff_of_levelwise _ (kanComplex_restrictObjects_obj_obj V kV _) (kV _)
    (isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant V kV h₀ _)).2 h₁

/-- When complete Segal spaces are the completions of the rows of a simplicial object with complete
n-fold Segal spaces as columns and an essentially constant first column, the simplicial object that
they form has these properties too. -/
theorem isCompleteNFoldSegal_obj_of_isFullyFaithful
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X))
    (h₀ : IsEssentiallyConstant (V.obj (op ⦋0⦌))) (h₁ : IsCompleteNFoldSegal (V.obj (op ⦋1⦌)))
    (hS : ∀ κ : Fin n → SimplexCategory, IsCompleteSegalSpace (S ⋙ (evaluation _ _).obj (op κ)))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ)))
    (hs : ∀ κ, Function.Surjective (SSet.mapπ₀ ((σ.app (op ⦋0⦌)).app κ))) :
    IsEssentiallyConstant (S.obj (op ⦋0⦌)) ∧
      ∀ a : SimplexCategory, IsCompleteNFoldSegal (S.obj (op a)) := by
  have kP := kanComplex_restrictObjects_obj_obj S kS
  have e₀ := isEssentiallyConstant_restrictObjects_obj_zero S
  have sP : ∀ κ, IsSegalSpace ((restrictObjects n).obj S ⋙ (evaluation _ _).obj (op κ)) :=
    fun κ => isSegalSpace_restrictObjects_comp_evaluation S κ (kS _ _) (hS κ).1
  have cP := isCompleteNFoldSegal_obj_of_isSegalSpace sP (e₀.isCompleteNFoldSegal (kP _))
    (isCompleteNFoldSegal_restrictObjects_obj_one kV kS hη h₀ h₁ h (hs _))
  have hP := isCompleteSegalSpace_comp_evaluation sP (fun a => by
    induction a using SimplexCategory.rec with
    | _ m => exact cP m) e₀ ((isCompleteSegalSpace_iff_of_levelwise
      (Functor.whiskerRight ((restrictObjectsι n).app S) ((evaluation _ _).obj _)) (sP _).1
      (hS _).1.1 fun m => isWeakEquivalence_restrictObjectsι_app_app_app S kS _ _ (by
        rw [toZero_zeroIndex]
        exact isWeakEquivalence_of_isIso _)).2 (hS (zeroIndex n)))
  have w : ∀ (m : ℕ) κ, IsWeakEquivalence ((((restrictObjectsι n).app S).app (op ⦋m⦌)).app κ) := by
    refine fun m κ => (isFullyFaithful_restrictObjectsι S kS κ).isWeakEquivalence_app (hP κ.unop)
      (hS κ.unop) (fun c => ?_) m
    obtain ⟨b, rfl⟩ := hs κ c
    obtain ⟨a, rfl⟩ := (isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant V kV
      h₀ (op ⦋0⦌) κ).bijective_mapπ₀.2 b
    have e := NatTrans.congr_app (NatTrans.congr_app ((restrictObjectsι n).naturality σ) (op ⦋0⦌)) κ
    exact ⟨SSet.mapπ₀ ((((restrictObjects n).map σ).app (op ⦋0⦌)).app κ) a,
      ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun f => SSet.mapπ₀ f a) e)).trans
        (SSet.mapπ₀_comp_apply _ _ _)⟩
  refine ⟨(isEssentiallyConstant_iff_of_levelwise _ (w 0)).1 e₀, fun a => ?_⟩
  induction a using SimplexCategory.rec with
  | _ m => exact (isCompleteNFoldSegal_iff_of_levelwise _ (kP _) (kS _) (w m)).1 (cP m)

end Restrict

end Simplicial

/-- **Completion of the rows.** Let the columns of an (n+1)-fold Segal space be complete. A map to
an (n+1)-uple simplicial space with complete Segal spaces as rows that is fully faithful and meets
every path component of objects in every row is a completion. -/
theorem isCompletion_of_isFullyFaithful {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {φ : X ⟶ Y}
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X)) (hX : IsNFoldSegal X)
    (h₁ : IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)))
    (hY : ∀ κ : Fin n → SimplexCategory,
      IsCompleteSegalSpace (Y.curry ⋙ (evaluation _ _).obj (op κ)))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight (curryMap φ) ((evaluation _ _).obj κ)))
    (hs : ∀ κ, Function.Surjective (SSet.mapπ₀ (((curryMap φ).app (op ⦋0⦌)).app κ))) :
    IsCompletion φ := by
  have kX := hX.kanComplex_level
  have kY : ∀ a K, SSet.KanComplex ((Y.curry.obj a).obj K) := fun a K => by
    induction a using Opposite.rec with
    | _ a =>
      induction a using SimplexCategory.rec with
      | _ m => exact (hY K.unop).1.1 m
  obtain ⟨e₀, c⟩ := isCompleteNFoldSegal_obj_of_isFullyFaithful (σ := curryMap φ) (fun _ _ => kX _)
    kY hη hX.isEssentiallyConstant_curry_zero h₁ hY h hs
  have cY : IsCompleteNFoldSegal Y := isCompleteNFoldSegal_of_curry
    (isNFoldSegal_of_curry (fun κ => (hY κ).1) (fun a => (c a).1) e₀) c (hY _)
  have kY := cY.1.kanComplex_level
  have := kanComplex_stdSimplex_zero.{u}
  refine ⟨hX, cY, isDwyerKanEquivalence_of_surjective kY (hs _) fun x x' => ?_⟩
  have e : lift (X.objPoint x) (X.objPoint x') ≫
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint (objMap φ x)) (Y.objPoint (objMap φ x')) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kanComplex_homSpace_obj kX x x')
    (kanComplex_homSpace_obj kY _ _) fun K => (h K).isWeakEquivalence_hoPullback_map (I := Δ[0])
      (kX _) (kX _) (kY _) (kY _) (NatTrans.congr_app e K)

end AdditionalLemmas.Completion
