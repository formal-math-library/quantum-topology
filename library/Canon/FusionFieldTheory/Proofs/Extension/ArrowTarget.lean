/-
The target of arrows of the top cells of a target.
-/
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections

/-!
# The target of arrows of a symmetric monoidal complete Segal space

Fixing the last index of a symmetric monoidal complete `(n + 1)`-fold Segal space at any simplex
gives a symmetric monoidal complete `n`-fold one, since a complete Segal space is complete in
every direction at every index. At the simplex `⦋1⦌` this is the target of arrows between the
`n`-morphisms: it maps to the truncation by the source and by the target, and the truncation maps
back by the identities. Two parallel `n`-morphisms have two different classes of arrows between
them exactly when two cells of the target of arrows lie over them.

## Main definitions and results

* `FusionFieldTheory.isCompleteSegalSpace_slice`: complete in every direction at every index.
* `FusionFieldTheory.fixLast q`, `isSymmetricMonoidalComplete_fixLast`.
* `FusionFieldTheory.arrowSource`, `arrowTarget`, `identityArrow`: the maps with the truncation.
* `FusionFieldTheory.HasTwoArrows`: two different arrows over a pair of morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FusionFieldTheory

variable {n : ℕ}

/-- A complete n-fold Segal space is complete in every direction at every index. -/
theorem isCompleteSegalSpace_slice {X : NUpleSimplicialSpace.{u} n} (hX : IsCompleteNFoldSegal X)
    (i : Fin n) (k : Fin n → SimplexCategory) : IsCompleteSegalSpace (X.slice i k) := by
  obtain ⟨Z, η, -, hZ, hη⟩ :=
    Canon.InjectiveReplacement.exists_replacement (Y := X) fun j ↦ hX.2.1 j.unop
  have hw : ∀ j, IsWeakEquivalence (η.app j) := fun j ↦ (Bridge.isWeakEquivalence_iff _).1 (hη j)
  have hK : ∀ j, SSet.KanComplex (Z.obj j) := fun j ↦ hZ.kanComplex_obj j
  have hZc := (isCompleteNFoldSegal_iff_of_isWeakEquivalence η hw (fun j ↦ hX.2.1 j.unop) hK).1 hX
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i k).op η) (fun _ ↦ hw _) (fun _ ↦ hX.2.1 _)
      fun _ ↦ hK _).2 (Bridge.isCompleteSegalSpace_of_canon
        ((Bridge.canon_isCompleteNFoldSegalSpace hZc).isCompleteSegalSpace_direction hZ i k))

/-- The entries of a multi-index with the simplex `q` put after it. -/
def appendEntry (q : SimplexCategory) :
    Fin (n + 1) → ((Fin n → SimplexCategory) ⥤ SimplexCategory) :=
  Fin.lastCases ((Functor.const _).obj q) fun j ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) j

@[simp]
theorem appendEntry_last (q : SimplexCategory) :
    appendEntry q (Fin.last n) = (Functor.const _).obj q :=
  Fin.lastCases_last

@[simp]
theorem appendEntry_castSucc (q : SimplexCategory) (j : Fin n) :
    appendEntry q j.castSucc = Pi.eval (fun _ : Fin n ↦ SimplexCategory) j :=
  Fin.lastCases_castSucc j

/-- The functor putting the simplex `q` after a multi-index. -/
def appendIndex (q : SimplexCategory) :
    (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Functor.pi' (appendEntry q)

/-- A change of the last simplex as a map of the functors. -/
def appendIndexMap {q q' : SimplexCategory} (φ : q ⟶ q') :
    appendIndex (n := n) q ⟶ appendIndex q' :=
  NatTrans.pi' fun j ↦ Fin.lastCases (motive := fun j ↦ appendEntry q j ⟶ appendEntry q' j)
    (eqToHom (appendEntry_last q) ≫ (Functor.const _).map φ ≫ eqToHom (appendEntry_last q').symm)
    (fun j ↦ eqToHom ((appendEntry_castSucc q j).trans (appendEntry_castSucc q' j).symm)) j

/-- A change of the last simplex is functorial. -/
theorem appendIndexMap_comp {q q' q'' : SimplexCategory} (φ : q ⟶ q') (ψ : q' ⟶ q'') :
    appendIndexMap (n := n) (φ ≫ ψ) = appendIndexMap φ ≫ appendIndexMap ψ := by
  refine NatTrans.ext (funext fun k ↦ funext fun j ↦ ?_)
  rw [NatTrans.comp_app, Pi.comp_apply]
  induction j using Fin.lastCases with
  | last =>
    simp only [appendIndexMap, NatTrans.pi', Fin.lastCases_last, NatTrans.comp_app,
      Functor.const_map_app, eqToHom_app]
    have key : ∀ {a b c : SimplexCategory} (h : a = q) (h' : q' = b) (h'' : q'' = c),
        eqToHom h ≫ φ ≫ ψ ≫ eqToHom h'' =
          (eqToHom h ≫ φ ≫ eqToHom h') ≫ eqToHom h'.symm ≫ ψ ≫ eqToHom h'' := by
      rintro _ _ _ rfl rfl rfl
      simp
    exact key _ _ _
  | cast j =>
    simp only [appendIndexMap, NatTrans.pi', Fin.lastCases_castSucc, eqToHom_app]
    exact (eqToHom_trans _ _).symm

/-- The identity of the last simplex gives the identity. -/
theorem appendIndexMap_id (q : SimplexCategory) :
    appendIndexMap (n := n) (𝟙 q) = 𝟙 _ := by
  refine NatTrans.ext (funext fun k ↦ funext fun j ↦ ?_)
  induction j using Fin.lastCases with
  | last => simp [appendIndexMap, NatTrans.pi', appendIndex, Pi.id_apply]; rfl
  | cast j => simp [appendIndexMap, NatTrans.pi', appendIndex, Pi.id_apply]; rfl

/-- Appending `⦋0⦌` is the functor of the truncation. -/
theorem appendIndex_zero : appendIndex (n := n) ⦋0⦌ = appendZeroFunctor n 1 := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => exact (appendEntry_last _).trans (appendZeroFunctor_comp_eval_last n).symm
  | cast j => exact (appendEntry_castSucc _ j).trans (appendZeroFunctor_comp_eval_castSucc n j).symm

/-- Fixing the last index of a diagram on Segal's category at `q`. -/
abbrev fixLast (q : SimplexCategory) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) ⥤
      (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :=
  (Functor.whiskeringRight SegalGamma _ _).obj
    ((Functor.whiskeringLeft _ _ SSet.{u}).obj (appendIndex q).op)

/-- A slice below the last entry is a slice. -/
theorem sliceFunctor_comp_appendIndex (q : SimplexCategory) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    sliceFunctor i k ⋙ appendIndex q =
      sliceFunctor i.castSucc ((appendIndex q).obj k) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  change sliceFunctor i k ⋙ appendEntry q j = ite (j = i.castSucc) (𝟭 _)
    ((Functor.const _).obj ((appendEntry q j).obj k))
  induction j using Fin.lastCases with
  | last =>
    rw [appendEntry_last, if_neg (Fin.castSucc_lt_last i).ne']
    rfl
  | cast j =>
    rw [appendEntry_castSucc]
    simp only [Fin.castSucc_inj]
    rfl

/-- Fixing the last index keeps completeness and globularity. -/
theorem isCompleteNFoldSegal_appendIndex {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (q : SimplexCategory) :
    IsCompleteNFoldSegal ((appendIndex q).op ⋙ X) := by
  have h : ∀ i k, IsCompleteSegalSpace
      (NUpleSimplicialSpace.slice ((appendIndex q).op ⋙ X) i k) := fun i k ↦ by
    rw [show NUpleSimplicialSpace.slice ((appendIndex q).op ⋙ X) i k =
        X.slice i.castSucc ((appendIndex q).obj k) from
      congrArg (fun F : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) ↦ F.op ⋙ X)
        (sliceFunctor_comp_appendIndex q i k)]
    exact isCompleteSegalSpace_slice hX _ _
  refine ⟨⟨fun i k ↦ (h i k).1, fun i k k' ↦ ?_⟩, fun k ↦ hX.2.1 _, fun i k ↦ h i _⟩
  refine CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := i.castSucc)
    (fun l ↦ hX.1.2 _ l) ((appendIndex q).map ((freezeFunctor i k).map (toZero k')))
    (fun m hm ↦ ?_) ?_ ?_
  · induction m using Fin.lastCases with
    | last => exact absurd hm (not_lt.2 (Fin.castSucc_lt_last i).le)
    | cast j =>
      change IsIso ((appendEntry q j.castSucc).map ((freezeFunctor i k).map (toZero k')))
      rw [appendEntry_castSucc]
      change IsIso ((ite (j < i) _ _ : (Fin n → SimplexCategory) ⥤ SimplexCategory).map _)
      rw [if_pos (Fin.castSucc_lt_castSucc_iff.1 hm)]
      exact IsIso.id _
  all_goals
    change (appendEntry q i.castSucc).obj _ = _
    rw [appendEntry_castSucc]
    simp [freezeFunctor]

/-- **Fixing the last index of a symmetric monoidal complete `(n + 1)`-fold Segal space gives a
symmetric monoidal complete `n`-fold one.** -/
theorem isSymmetricMonoidalComplete_fixLast
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    (q : SimplexCategory) : IsSymmetricMonoidalComplete ((fixLast q).obj C) :=
  have h := fun m : SegalGamma ↦ isCompleteNFoldSegal_appendIndex (hC.2 m) q
  ⟨⟨fun m ↦ (h m).1, fun m k ↦ hC.1.2 m ((appendIndex q).op.obj k)⟩, h⟩

/-- The map of a change of the last simplex. -/
def fixLastMap {q q' : SimplexCategory} (φ : q ⟶ q') :
    fixLast.{u} (n := n) q' ⟶ fixLast q :=
  (Functor.whiskeringRight SegalGamma _ _).map
    ((Functor.whiskeringLeft _ _ SSet.{u}).map (NatTrans.op (appendIndexMap φ)))

/-- The maps of changes of the last simplex compose. -/
theorem fixLastMap_comp {q q' q'' : SimplexCategory} (φ : q ⟶ q') (ψ : q' ⟶ q'') :
    fixLastMap.{u} (n := n) (φ ≫ ψ) = fixLastMap ψ ≫ fixLastMap φ := by
  rw [fixLastMap, appendIndexMap_comp, NatTrans.op_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- The map of the identity of the last simplex. -/
theorem fixLastMap_id (q : SimplexCategory) : fixLastMap.{u} (n := n) (𝟙 q) = 𝟙 _ := by
  rw [fixLastMap, appendIndexMap_id, NatTrans.op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- Fixing the last index at `⦋0⦌` is truncating. -/
theorem fixLast_zero :
    (fixLast ⦋0⦌).obj C = C ⋙ NUpleSimplicialSpace.truncation n 1 := by
  change C ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj (appendIndex (n := n) ⦋0⦌).op = _
  rw [appendIndex_zero]
  rfl

/-- The target of arrows between the top morphisms. -/
abbrev arrows : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (fixLast ⦋1⦌).obj C

/-- The source of arrows. -/
def arrowSource : arrows C ⟶ C ⋙ NUpleSimplicialSpace.truncation n 1 :=
  (fixLastMap (SimplexCategory.δ (1 : Fin 2))).app C ≫ eqToHom (fixLast_zero C)

/-- The target of arrows. -/
def arrowTarget : arrows C ⟶ C ⋙ NUpleSimplicialSpace.truncation n 1 :=
  (fixLastMap (SimplexCategory.δ (0 : Fin 2))).app C ≫ eqToHom (fixLast_zero C)

/-- The identity arrows. -/
def identityArrow : C ⋙ NUpleSimplicialSpace.truncation n 1 ⟶ arrows C :=
  eqToHom (fixLast_zero C).symm ≫ (fixLastMap (SimplexCategory.σ (0 : Fin 1))).app C

/-- The source of an identity arrow. -/
@[reassoc (attr := simp)]
theorem identityArrow_arrowSource : identityArrow C ≫ arrowSource C = 𝟙 _ := by
  rw [identityArrow, arrowSource, Category.assoc, ← NatTrans.comp_app_assoc, ← fixLastMap_comp,
    show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
      SimplexCategory.δ_comp_σ_succ (i := 0), fixLastMap_id]
  simp

/-- The target of an identity arrow. -/
@[reassoc (attr := simp)]
theorem identityArrow_arrowTarget : identityArrow C ≫ arrowTarget C = 𝟙 _ := by
  rw [identityArrow, arrowTarget, Category.assoc, ← NatTrans.comp_app_assoc, ← fixLastMap_comp,
    show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
      SimplexCategory.δ_comp_σ_self (i := 0), fixLastMap_id]
  simp

section TwoArrows

universe v₁ v₂ u₁ u₂

variable {H' : Type u₁} [Category.{v₁} H'] {H : Type u₂} [Category.{v₂} H]
  (s t : H' ⥤ H) {f g : H'}

/-- Two different arrows from a morphism `p` to a morphism `q`: two morphisms of the category of
arrows with source `p` and target `q`. -/
def HasTwoArrows (p : s.obj f ⟶ s.obj g) (q : t.obj f ⟶ t.obj g) : Prop :=
  ∃ θ θ' : f ⟶ g, θ ≠ θ' ∧ s.map θ = p ∧ s.map θ' = p ∧ t.map θ = q ∧ t.map θ' = q

end TwoArrows

end FusionFieldTheory
