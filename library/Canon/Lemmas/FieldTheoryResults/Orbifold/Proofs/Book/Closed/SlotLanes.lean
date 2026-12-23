/-
Crossings of slots as values of layered lanes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid

/-!
# Crossings of slots as values of lanes

The row of labels of a family nested to the right has as object the product at the slots.  A
crossing of two neighbouring slots is the value of lanes layered by every rank that puts the
strand in front which the letter asks for.

## Main definitions

* `FieldTheoryResults.Orbifold.slotRow`: the row of labels of a family.

## Main results

* `FieldTheoryResults.Orbifold.labelObj_slotRow`: its object.
* `FieldTheoryResults.Orbifold.isLaneValue_slotCross`: a crossing of slots is a value of layered lanes.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes
open Braid.BraidGroup (adjSwap)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {ι : Type w}

/-- The row of the labels of a family, nested to the right. -/
def slotRow : ∀ {n : ℕ}, (Fin n → ι) → FreeMonoidalCategory ι
  | 0, _ => .unit
  | _ + 1, f => (FreeMonoidalCategory.of (f 0)).tensor (slotRow fun s => f s.succ)

/-- The labels of the row of a family are its members in their order. -/
theorem labels_slotRow : ∀ {n : ℕ} (f : Fin n → ι), labels (slotRow f) = List.ofFn f
  | 0, _ => rfl
  | _ + 1, f => by
    change f 0 :: labels (slotRow fun s => f s.succ) = _
    rw [labels_slotRow, List.ofFn_succ]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  (pt : ι → V × Bool)

/-- **The object of the row of a family** is the product at the slots. -/
theorem labelObj_slotRow : ∀ {n : ℕ} (f : Fin n → ι),
    labelObj pt (slotRow f) = slotsObj fun s => RibbonDiagramB.signedObj (pt (f s))
  | 0, _ => rfl
  | _ + 1, f => by
    change RibbonDiagramB.signedObj (pt (f 0)) ⊗ labelObj pt (slotRow fun s => f s.succ) = _
    rw [labelObj_slotRow]

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (rank : ι → ℝ)

/-- An identification of equal rows is a value of lanes at rest. -/
theorem isLaneValue_eqToHom {W W' : FreeMonoidalCategory ι} (h : W = W')
    (e : labelObj pt W = labelObj pt W') : IsLaneValue pt hθ rank W W' (eqToHom e) := by
  subst h
  exact isLaneValue_id hθ W

/-- **A crossing of two neighbouring slots is a value of lanes** layered by a rank that puts the
strand from the right at the bottom in front for the inverse letter, behind for the other. -/
theorem isLaneValue_slotCross : ∀ {n : ℕ} (i : Fin (n - 1)) (e : Bool) {f g : Fin n → ι}
    (hg : ∀ s, g s = f (adjSwap n i s))
    (_ : ∀ p q : Fin n, p.val = i.val → q.val = i.val + 1 →
      bif e then rank (f p) < rank (f q) else rank (f q) < rank (f p)),
    IsLaneValue pt hθ rank (slotRow g) (slotRow f) (eqToHom (labelObj_slotRow pt g) ≫
      slotCross i e (a := fun s => RibbonDiagramB.signedObj (pt (f s)))
          (b := fun s => RibbonDiagramB.signedObj (pt (g s)))
          (fun s => congrArg (fun x => RibbonDiagramB.signedObj (pt x)) (hg s)) ≫
        eqToHom (labelObj_slotRow pt f).symm)
  | 0, i, _, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _, _ => i.elim0
  | n + 2, ⟨0, _⟩, e, f, g, hg, hr => by
    let o : ι → V := fun x => RibbonDiagramB.signedObj (pt x)
    let R : Fin n → ι := fun s => f s.succ.succ
    have h₀ : g 0 = f (Fin.succ 0) := (hg 0).trans (congrArg f (Equiv.swap_apply_left _ _))
    have h₁ : g (Fin.succ 0) = f 0 :=
      (hg (Fin.succ 0)).trans (congrArg f (Equiv.swap_apply_right _ _))
    have h₂ : (fun s : Fin n => g s.succ.succ) = R := funext fun s =>
      (hg s.succ.succ).trans (congrArg f
        (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
    have hrow : slotRow g = (FreeMonoidalCategory.of (f (Fin.succ 0))).tensor
        ((FreeMonoidalCategory.of (f 0)).tensor (slotRow R)) := by
      simp only [slotRow]
      rw [h₀, h₁, h₂]
    have hc : IsLaneValue pt hθ rank
        ((FreeMonoidalCategory.of (f (Fin.succ 0))).tensor (.of (f 0)))
        ((FreeMonoidalCategory.of (f 0)).tensor (.of (f (Fin.succ 0))))
        (cross e (o (f (Fin.succ 0))) (o (f 0))) := by
      have h := hr 0 (Fin.succ 0) rfl rfl
      cases e
      · exact isLaneValue_braidingInv_of hθ h
      · exact isLaneValue_braiding_of hθ h
    have hhead := (isLaneValue_associatorInv (pt := pt) (rank := rank) hθ
      (.of (f (Fin.succ 0))) (.of (f 0)) (slotRow R)).comp
        ((hc.whiskerRight (slotRow R)).comp (isLaneValue_associator hθ _ _ (slotRow R)))
    have hv := (isLaneValue_eqToHom pt hθ rank hrow (congrArg (labelObj pt) hrow)).comp hhead
    have key : ∀ {A B Z Z' X X' Y : V} (r : Z = Z') (p₀ : X = X') (p : X' = A ⊗ (B ⊗ Z'))
        (p' : X = A ⊗ (B ⊗ Z)) (q : B ⊗ (A ⊗ Z') = Y) (q' : B ⊗ (A ⊗ Z) = Y),
        eqToHom p' ≫ ((α_ A B Z).inv ≫ cross e A B ▷ Z ≫ (α_ B A Z).hom) ≫ eqToHom q' =
          eqToHom p₀ ≫ (eqToHom p ≫ headCross e A B Z') ≫ eqToHom q := by
      intro A B Z Z' X X' Y r p₀ p p' q q'
      subst r p₀ p
      simp [headCross]
    refine Eq.mp (congrArg (IsLaneValue pt hθ rank _ _) ?_) hv
    have hp : ∀ {A A' B B' : V} (p : A = A') (q : B = B'),
        (eqToHom p ⊗ₘ eqToHom q) = eqToHom (by rw [p, q]) := by
      rintro A _ B _ rfl rfl
      exact id_tensorHom_id _ _
    simp only [slotCross, slotsMap_eqToHom, hp]
    exact ((Category.comp_id _).symm.trans (Category.assoc _ _ _)).trans
      (key (labelObj_slotRow pt R) _ _ _ _ rfl)
  | n + 2, ⟨i + 1, hi⟩, e, f, g, hg, hr => by
    have h₀ : g 0 = f 0 := (hg 0).trans (congrArg f
      (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
    have hg' : ∀ s : Fin (n + 1), g s.succ = f (adjSwap (n + 1) ⟨i, by omega⟩ s).succ :=
      fun s => (hg s.succ).trans (congrArg f (adjSwap_succ_apply i (by omega) s))
    have ih := isLaneValue_slotCross (n := n + 1) ⟨i, by omega⟩ e (f := fun s => f s.succ)
      (g := fun s => g s.succ) hg' fun p q hp hq =>
        hr p.succ q.succ (by simp [hp]) (by simp [hq])
    have h₁ := isLaneValue_eqToHom pt hθ rank (congrArg FreeMonoidalCategory.of h₀)
      (congrArg (fun x => RibbonDiagramB.signedObj (pt x)) h₀)
    have hv := h₁.tensor ih
    have key : ∀ {A B Z Z' S T : V} (p : A = B) (r : Z = S) (r' : T = Z') (φ : S ⟶ T)
        (a : A ⊗ Z = A ⊗ S) (b : B ⊗ T = B ⊗ Z'),
        eqToHom a ≫ (eqToHom p ⊗ₘ φ) ≫ eqToHom b =
          eqToHom p ⊗ₘ (eqToHom r ≫ φ ≫ eqToHom r') := by
      intro A B Z Z' S T p r r' φ a b
      subst p r r'
      simp
    refine Eq.mp (congrArg (IsLaneValue pt hθ rank _ _) ?_) hv
    simp only [slotCross]
    exact (key _ _ _ _ _ _).symm

end FieldTheoryResults.Orbifold

end
