/-
Closed cells over the cells under them, along maps which are constant on their faces.
-/
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Closed cells with one end in the source

Let a structure map of the last directions be a weak homotopy equivalence on all faces in the
first `k` directions, of the source and of the space. Then a closed cell of dimension `k ≤ 2`
together with a path from its image to a cell of the source is the same as the cell under it with
such a path: the faces of the cell are determined by those of its image.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_map_fst`: homotopy fibre products of cospans.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_map_fst_relHom`: arrows with ends in the source.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_map_fst_relHom₂`: cells of dimension two.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (relHom relUnit curryMap ends_comp_tensorHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A map of cospans whose base and second component are weak homotopy equivalences induces on
homotopy fibres the homotopy fibres of its first component. -/
theorem isWeakEquivalence_map_fst {X Y Z X' Y' Z' W : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex Z'] [SSet.KanComplex W] {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (α : X ⟶ X') {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') {a : W ⟶ X'} {b : W ⟶ Y'} (w : a ≫ f' = b ≫ g')
    (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ) :
    IsWeakEquivalence (hoPullback.map (f := hoPullback.map α β γ hf hg)
      (g := hoPullback.lift w) (f' := α) (g' := a) (hoPullback.fst f g) (𝟙 W)
      (hoPullback.fst f' g') (hoPullback.map_fst α β γ hf hg)
      ((hoPullback.lift_fst w).trans (Category.id_comp a).symm)) := by
  let c := a ≫ f'
  have hc₁ : 𝟙 W ≫ c = a ≫ f' := Category.id_comp _
  have hc₂ : 𝟙 W ≫ c = b ≫ g' := (Category.id_comp _).trans w
  let R := hoPullback.map (f := 𝟙 W) (g := 𝟙 W) a b c hc₁ hc₂
  let l : W ⟶ hoPullback (𝟙 W) (𝟙 W) :=
    hoPullback.lift (a := 𝟙 W) (b := 𝟙 W) (f := 𝟙 W) (g := 𝟙 W) rfl
  have hl : IsWeakEquivalence l := isWeakEquivalence_hoPullback_lift_id (𝟙 W)
  have hlR : l ≫ R = hoPullback.lift w :=
    (hoPullback.lift_map _ a b c hc₁ hc₂).trans
      (hoPullback.lift_congr _ (Category.id_comp a) (Category.id_comp b))
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f' g'
  have := kanComplex_hoPullback (𝟙 W) (𝟙 W)
  have := kanComplex_hoPullback α a
  have := kanComplex_hoPullback β b
  have := kanComplex_hoPullback γ c
  let m := hoPullback.map (f := hoPullback.map α β γ hf hg) (g := hoPullback.lift w)
    (f' := hoPullback.map α β γ hf hg) (g' := R) (𝟙 _) l (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hlR])
  have hm : IsWeakEquivalence m :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hl
      (isWeakEquivalence_id _) _ _
  let I := hoPullback.interchange hf hg hc₁ hc₂ hf.symm hc₁.symm hg.symm hc₂.symm
  let G := hoPullback.map (f := β) (g := b) (f' := γ) (g' := c) g (𝟙 W) g' hg.symm hc₂.symm
  have hG : IsWeakEquivalence G := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hγ c) ?_
    rw [hoPullback.map_snd, Category.comp_id]
    exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hβ b
  have h := hm.comp ((isWeakEquivalence_of_isIso I).comp
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
      (hoPullback.map (f := α) (g := a) (f' := γ) (g' := c) f (𝟙 W) f' hf.symm hc₁.symm) hG))
  refine (congrArg IsWeakEquivalence ?_).mp h
  rw [hoPullback.interchange_fst, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ (Category.id_comp _) (hoPullback.lift_fst _) (Category.id_comp _)

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X)

/-- The arrow under the unit arrow of an arrow of the source is its image. -/
theorem relUnit_app_fst (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (relUnit u).app L ≫ hoPullback.fst (X.ends.app L)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app L) =
      ((curryMap u).app (op ⦋1⦌)).app L :=
  hoPullback.lift_fst (congrArg (fun t => t.app L) (ends_comp_tensorHom u).symm)

/-- The arrow under an arrow with ends in the source is natural. -/
theorem relHom_map_fst {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L) :
    (relHom u).map φ ≫ hoPullback.fst (X.ends.app L)
        (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app L) =
      hoPullback.fst (X.ends.app K)
          (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app K) ≫
        (X.curry _⦋1⦌).map φ :=
  hoPullback.map_fst _ _ _ (X.ends.naturality φ).symm
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ).symm

variable
  (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
  {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L)

include kU kX in
/-- **Arrows with ends in the source over their cells.** When a structure map is a weak homotopy
equivalence on the objects of the source and of the space, an arrow with ends in the source and a
path from its image to an arrow of the source is the arrow with that path. -/
theorem isWeakEquivalence_map_fst_relHom
    (hU : IsWeakEquivalence ((U.curry _⦋0⦌).map φ))
    (hX : IsWeakEquivalence ((X.curry _⦋0⦌).map φ)) :
    IsWeakEquivalence (hoPullback.map (f := (relHom u).map φ) (g := (relUnit u).app L)
      (f' := (X.curry _⦋1⦌).map φ) (g' := ((curryMap u).app (op ⦋1⦌)).app L)
      (hoPullback.fst _ _) (𝟙 _) (hoPullback.fst _ _)
      (relHom_map_fst u φ) ((relUnit_app_fst u L).trans (Category.id_comp _).symm)) := by
  have : ∀ M, SSet.KanComplex ((U.curry _⦋1⦌).obj M) := fun _ => kU _
  have : ∀ M, SSet.KanComplex ((U.curry _⦋0⦌).obj M) := fun _ => kU _
  have : ∀ M, SSet.KanComplex ((X.curry _⦋1⦌).obj M) := fun _ => kX _
  have : ∀ M, SSet.KanComplex ((X.curry _⦋0⦌).obj M) := fun _ => kX _
  have : ∀ M, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj M) := fun M =>
    kanComplex_tensor ((X.curry _⦋0⦌).obj M) ((X.curry _⦋0⦌).obj M)
  have : ∀ M, SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj M) := fun M =>
    kanComplex_tensor ((U.curry _⦋0⦌).obj M) ((U.curry _⦋0⦌).obj M)
  exact isWeakEquivalence_map_fst _ (X.ends.naturality φ).symm
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ).symm
    (congrArg (fun t => t.app L) (ends_comp_tensorHom u).symm)
    (isWeakEquivalence_tensorHom_of_kanComplex hU hU)
    (isWeakEquivalence_tensorHom_of_kanComplex hX hX)

variable {U₂ X₂ : NUpleSimplicialSpace.{u} (n + 1 + 1)} (v : U₂ ⟶ X₂)
  (kU₂ : ∀ M, SSet.KanComplex (U₂.obj M)) (kX₂ : ∀ M, SSet.KanComplex (X₂.obj M))

include kU₂ kX₂ in
/-- **Closed cells of dimension two over their cells.** When a structure map is a weak homotopy
equivalence on all faces in the first two directions, a closed cell and a path from its image to
a cell of the source is the cell with that path. -/
theorem isWeakEquivalence_map_fst_relHom₂
    (hU₀ : ∀ a, IsWeakEquivalence (((U₂.curry _⦋0⦌).curry.obj a).map φ))
    (hU₁ : IsWeakEquivalence (((U₂.curry _⦋1⦌).curry _⦋0⦌).map φ))
    (hX₀ : ∀ a, IsWeakEquivalence (((X₂.curry _⦋0⦌).curry.obj a).map φ))
    (hX₁ : IsWeakEquivalence (((X₂.curry _⦋1⦌).curry _⦋0⦌).map φ)) :
    IsWeakEquivalence (hoPullback.map (f := (relHom (relUnit v)).map φ)
      (g := (relUnit (relUnit v)).app L) (f' := ((X₂.curry _⦋1⦌).curry _⦋1⦌).map φ)
      (g' := ((curryMap ((curryMap v).app (op ⦋1⦌))).app (op ⦋1⦌)).app L)
      (hoPullback.fst _ _ ≫ hoPullback.fst (X₂.ends.app (op ((consFunctor n).obj (⦋1⦌, K.unop))))
        (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app _))
      (𝟙 _)
      (hoPullback.fst _ _ ≫ hoPullback.fst (X₂.ends.app (op ((consFunctor n).obj (⦋1⦌, L.unop))))
        (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app _))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (relHom_map_fst (relUnit v) φ)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relHom_map_fst v _)).trans
          (Category.assoc _ _ _).symm))))
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (relUnit_app_fst (relUnit v) L)).trans
        (relUnit_app_fst v _))).trans (Category.id_comp _).symm)) := by
  let κ : ∀ a : SimplexCategory,
      (op ((consFunctor n).obj (a, K.unop)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
        op ((consFunctor n).obj (a, L.unop)) := fun a =>
    ((consFunctor n).map ((𝟙 a, φ.unop) :
      ((a, L.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (a, K.unop))).op
  have hrX : IsWeakEquivalence (((relHom v).curry _⦋0⦌).map φ) :=
    have : ∀ a M, SSet.KanComplex (((U₂.curry _⦋0⦌).curry.obj a).obj M) := fun _ _ => kU₂ _
    have : ∀ a M, SSet.KanComplex (((X₂.curry _⦋0⦌).curry.obj a).obj M) := fun _ _ => kX₂ _
    have : ∀ M, SSet.KanComplex (((X₂.curry _⦋1⦌).curry _⦋0⦌).obj M) := fun _ => kX₂ _
    have : ∀ M, SSet.KanComplex (((X₂.curry _⦋0⦌).curry _⦋0⦌ ⊗
        (X₂.curry _⦋0⦌).curry _⦋0⦌).obj M) := fun M =>
      kanComplex_tensor (((X₂.curry _⦋0⦌).curry _⦋0⦌).obj M) (((X₂.curry _⦋0⦌).curry _⦋0⦌).obj M)
    have : ∀ M, SSet.KanComplex (((U₂.curry _⦋0⦌).curry _⦋0⦌ ⊗
        (U₂.curry _⦋0⦌).curry _⦋0⦌).obj M) := fun M =>
      kanComplex_tensor (((U₂.curry _⦋0⦌).curry _⦋0⦌).obj M) (((U₂.curry _⦋0⦌).curry _⦋0⦌).obj M)
    have : ∀ M, SSet.KanComplex (((U₂.curry _⦋0⦌).curry _⦋0⦌).obj M ⊗
        ((U₂.curry _⦋0⦌).curry _⦋0⦌).obj M) := fun M => kanComplex_tensor _ _
    have : ∀ M, SSet.KanComplex (((X₂.curry _⦋0⦌).curry _⦋0⦌).obj M ⊗
        ((X₂.curry _⦋0⦌).curry _⦋0⦌).obj M) := fun M => kanComplex_tensor _ _
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hX₁
      (isWeakEquivalence_tensorHom_of_kanComplex (hU₀ _) (hU₀ _))
      (isWeakEquivalence_tensorHom_of_kanComplex (hX₀ _) (hX₀ _))
      (X₂.ends.naturality (κ ⦋0⦌)).symm
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).naturality (κ ⦋0⦌)).symm
  have h₁ := isWeakEquivalence_map_fst_relHom (relUnit v) (fun _ => kU₂ _)
    (fun M => NUpleSimplicialSpace.kanComplex_relHom_obj v kU₂ kX₂ M) φ hU₁ hrX
  have h₂ := isWeakEquivalence_map_fst_relHom v kU₂ kX₂ (κ ⦋1⦌)
    (hU₀ (op ⦋1⦌)) (hX₀ (op ⦋1⦌))
  refine (congrArg IsWeakEquivalence ?_).mp (h₁.comp h₂)
  exact (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.map_congr _ _ rfl (Category.id_comp _) rfl)

end FusionFieldTheory.CosliceTwo
