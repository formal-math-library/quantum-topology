import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Strings
import Canon.Lemmas.InfinityCat.DeltaCut
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Composites of strings and functors of several variables

In a bicategory whose categories of 1-cells are linear, with a composition that is right exact and
linear in each variable, the composites of a string over the intervals of a monotone map are
functors of several variables: the composite over an interval depends on the members of the string
in this interval alone, and is right exact and linear in each of them.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.steps`: the functor that sends an ordinal to the pointed set of its
  steps.
* `ComparisonTheorems.TCPresentation.exists_multilinear_restrict`: the composites as functors of several
  variables.
-/

universe w u

open CategoryTheory Bicategory Limits Opposite TensorCat

namespace ComparisonTheorems.TCPresentation

open PrTensor (single single_comp_eval_self single_comp_comap single_comp_comap_of_forall_ne)
open InfinityCat (DeltaN FinPtd)

/-! ### The steps of an ordinal -/

/-- An object of `Δ¹` has as many cells as steps. -/
theorem numCells_one (X : DeltaN.{u} 1) : DeltaN.numCells X.shape = (X.shape 0).len :=
  Fin.prod_univ_one fun k => (X.shape k).len

/-- The functor that sends an ordinal `[n]` over `[N]` to the set of its `n` steps, from each
element to the next, with a base point added.  It is the cut functor: a monotone map from `[m]` to
`[n]` sends a step of `[n]` to the step of `[m]` whose image contains it, and to the base point if
there is none. -/
def steps (I : Fin 1 → SimplexCategory) : (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ FinPtd.{u} :=
  ((Over.forget (DeltaN.of I)).op ⋙ DeltaN.cut 1).copyObj
    (fun X => FinPtd.of (X.unop.left.shape 0).len)
    fun X => eqToIso (congrArg FinPtd.of (numCells_one X.unop.left))

/-- A map of pointed finite sets, with other names for the points. -/
theorem eqToHom_comp_eq_some_iff {m n m' n' : ℕ} (hm : m' = m) (hn : n' = n)
    (f : FinPtd.of.{u} m' ⟶ FinPtd.of n') (i : Fin m) (j : Fin n) :
    (eqToHom (congrArg FinPtd.of hm.symm) ≫ f ≫ eqToHom (congrArg FinPtd.of hn)) i = some j ↔
      f (i.cast hm.symm) = some (j.cast hn.symm) := by
  subst hm hn
  simp

/-- The step `t` goes to the step `s` exactly if it lies in the image of `s`. -/
theorem steps_map_eq_some_iff {I : Fin 1 → SimplexCategory} {X Y : Over (DeltaN.of.{u} I)}
    (f : Y ⟶ X) (t : Fin (X.left.shape 0).len) (s : Fin (Y.left.shape 0).len) :
    (steps I).map f.op t = some s ↔ Fin.val ((f.left 0).toOrderHom s.castSucc) ≤ t ∧
      Fin.val t < (f.left 0).toOrderHom s.succ := by
  refine (eqToHom_comp_eq_some_iff.{u} (numCells_one X.left) (numCells_one Y.left)
    ((DeltaN.cut 1).map f.left.op) t s).trans ?_
  obtain ⟨c, hc⟩ := (DeltaN.cellEquiv _).surjective (t.cast (numCells_one X.left).symm)
  obtain ⟨d, hd⟩ := (DeltaN.cellEquiv _).surjective (s.cast (numCells_one Y.left).symm)
  obtain rfl : c 0 = t := Fin.ext ((DeltaN.cellEquiv_one _ c).symm.trans (congrArg Fin.val hc))
  obtain rfl : d 0 = s := Fin.ext ((DeltaN.cellEquiv_one _ d).symm.trans (congrArg Fin.val hd))
  have h := DeltaN.cut_map_eq_some_iff f.left c d
  rwa [hc, hd, Fin.forall_fin_one, Fin.le_def, Fin.le_def, Fin.val_succ, Nat.succ_le_iff] at h

/-! ### Composites as functors of several variables -/

variable {k : Type w} [CommRing k]

/-- The value at an object of the natural transformation that a 2-cell of identity is. -/
theorem RexOp.eqToHom_natTrans_app {X Y : RexOp.{w} k} {f g : X ⟶ Y} (h : f = g) (x : X.total) :
    (eqToHom h : f ⟶ g).natTrans.app x = eqToHom (by rw [h]) := by
  subst h
  rfl

section Multilinear

variable {I : Type} [DecidableEq I] {C : I → Type (w + 1)} [∀ i, Category.{w} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- The identity, as a functor of the only variable, is right exact. -/
theorem isRightExactMultilinear_eval (i : I) (h : ∀ j, j = i) :
    IsRightExactMultilinear k (Pi.eval C i) := by
  intro j x
  obtain rfl := h j
  rw [single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable {I₁ I₂ : Type} [DecidableEq I₁] [DecidableEq I₂] {D₁ D₂ D : Type (w + 1)} [Category.{w} D₁]
  [Category.{w} D₂] [Category.{w} D] [Preadditive D₁] [Preadditive D₂] [Preadditive D] [Linear k D₁]
  [Linear k D₂] [Linear k D]

/-- Two functors of several variables, right exact in each, without a common variable, substituted
in a functor of two variables that is right exact in each, give one that is right exact in each
variable. -/
theorem isRightExactMultilinear_prod' {ι₁ : I₁ → I} {ι₂ : I₂ → I} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (h : ∀ i₁ i₂, ι₁ i₁ ≠ ι₂ i₂)
    (h' : ∀ i, (∃ i₁, ι₁ i₁ = i) ∨ ∃ i₂, ι₂ i₂ = i) {G₁ : (∀ i, C (ι₁ i)) ⥤ D₁}
    (hG₁ : IsRightExactMultilinear k G₁) {G₂ : (∀ i, C (ι₂ i)) ⥤ D₂}
    (hG₂ : IsRightExactMultilinear k G₂) {T : D₁ ⥤ D₂ ⥤ D} (hT : rexBifunctors k D₁ D₂ D T) :
    IsRightExactMultilinear k
      ((Pi.comap C ι₁ ⋙ G₁).prod' (Pi.comap C ι₂ ⋙ G₂) ⋙ Functor.uncurry.obj T) := by
  refine isRightExactMultilinear_of_forall_iso _ fun i x => ?_
  obtain ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ := h' i
  · refine ⟨(single (fun i => x (ι₁ i)) i₁ ⋙ G₁) ⋙ T.flip.obj (G₂.obj fun i => x (ι₂ i)),
      rexFunctors_comp k _ (hG₁ i₁ _) (hT.2 _), ⟨?_⟩⟩
    refine ?_ ≪≫ eqToIso (congrArg₂ (fun P Q => (P ⋙ G₁).prod' (Q ⋙ G₂) ⋙ Functor.uncurry.obj T)
      (single_comp_comap x h₁ i₁) (single_comp_comap_of_forall_ne x ι₂ (ι₁ i₁) (h i₁))).symm
    exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp
  · refine ⟨(single (fun i => x (ι₂ i)) i₂ ⋙ G₂) ⋙ T.obj (G₁.obj fun i => x (ι₁ i)),
      rexFunctors_comp k _ (hG₂ i₂ _) (hT.1 _), ⟨?_⟩⟩
    refine ?_ ≪≫ eqToIso (congrArg₂ (fun P Q => (P ⋙ G₁).prod' (Q ⋙ G₂) ⋙ Functor.uncurry.obj T)
      (single_comp_comap_of_forall_ne x ι₁ (ι₂ i₂) fun i₁ => (h i₁ i₂).symm)
      (single_comp_comap x h₂ i₂)).symm
    exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp

end Multilinear

variable {E : Type u} [Bicategory.{w, w + 1} E] [∀ x y : E, Preadditive (x ⟶ y)]
  [∀ x y : E, Linear k (x ⟶ y)] {n m : ℕ} {a : Fin (n + 1) → E}

/-- A formal composite from `i` to `j`, as a functor on the strings of `n` 1-cells, is a functor of
the members from the one at `i` to the one before `j` alone, right exact and linear in each of them.
-/
theorem exists_multilinear (ha : ∀ {i j l : Fin (n + 1)}, i ≤ j → j ≤ l →
      rexBifunctors k (a i ⟶ a j) (a j ⟶ a l) (a i ⟶ a l) (precomposing (a i) (a j) (a l)))
    {i j : Chain n} (v : FreeBicategory.Hom i j) :
    Fin.val i ≤ Fin.val j ∧ ∃ G : (∀ t : {t : Fin n // Fin.val i ≤ t ∧ Fin.val t < Fin.val j},
        (a t.1.castSucc ⟶ a t.1.succ)) ⥤ (a i ⟶ a j),
      IsRightExactMultilinear k G ∧ Str.compose a v =
        Pi.comap (fun t : Fin n => (a t.castSucc ⟶ a t.succ)) Subtype.val ⋙ G := by
  induction v with
  | of e =>
    obtain ⟨t, rfl, rfl⟩ := e
    exact ⟨Nat.le_succ _, Pi.eval (fun s : {s : Fin n // Fin.val t ≤ s ∧ Fin.val s < t + 1} =>
      (a s.1.castSucc ⟶ a s.1.succ)) ⟨t, le_rfl, Nat.lt_succ_self _⟩,
        isRightExactMultilinear_eval _ fun s =>
          Subtype.ext (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 s.2.2) s.2.1)), rfl⟩
  | id i =>
    exact ⟨le_rfl, (Functor.const _).obj (𝟙 (a i)), fun s => absurd s.2.1 (not_le.2 s.2.2), rfl⟩
  | @comp i j l v v' ih ih' =>
    obtain ⟨hij, G, hG, e⟩ := ih
    obtain ⟨hjl, G', hG', e'⟩ := ih'
    let ι : {t : Fin n // Fin.val i ≤ t ∧ Fin.val t < Fin.val j} →
        {t : Fin n // Fin.val i ≤ t ∧ Fin.val t < Fin.val l} :=
      fun t => ⟨t.1, t.2.1, t.2.2.trans_le hjl⟩
    let ι' : {t : Fin n // Fin.val j ≤ t ∧ Fin.val t < Fin.val l} →
        {t : Fin n // Fin.val i ≤ t ∧ Fin.val t < Fin.val l} :=
      fun t => ⟨t.1, hij.trans t.2.1, t.2.2⟩
    refine ⟨hij.trans hjl,
      (Pi.comap (fun t : {t : Fin n // Fin.val i ≤ t ∧ Fin.val t < Fin.val l} =>
        (a t.1.castSucc ⟶ a t.1.succ)) ι ⋙ G).prod' (Pi.comap _ ι' ⋙ G') ⋙
          Functor.uncurry.obj (precomposing (a i) (a j) (a l)), ?_, ?_⟩
    · exact isRightExactMultilinear_prod'
        (C := fun t : {t : Fin n // Fin.val i ≤ t ∧ Fin.val t < Fin.val l} =>
          (a t.1.castSucc ⟶ a t.1.succ))
        (fun s t h => Subtype.ext (congrArg (fun t => t.1) h))
        (fun s t h => Subtype.ext (congrArg (fun t => t.1) h))
        (fun s t h => absurd s.2.2 (not_lt.2 ((congrArg (fun t => Fin.val t.1) h) ▸ t.2.1)))
        (fun t => (lt_or_ge (Fin.val t.1) (Fin.val j)).imp (fun h => ⟨⟨t.1, t.2.1, h⟩, rfl⟩)
          fun h => ⟨⟨t.1, h, t.2.2⟩, rfl⟩) hG hG' (ha hij hjl)
    · exact congrArg₂ (fun P Q => P.prod' Q ⋙ Functor.uncurry.obj (precomposing (a i) (a j) (a l)))
        e e'

/-- The composites over the intervals of a monotone map, as functors on the strings of `n` 1-cells:
the `s`-th composite is a functor of the members in the `s`-th interval alone, right exact and
linear in each of them. -/
theorem exists_multilinear_restrict (ha : ∀ {i j l : Fin (n + 1)}, i ≤ j → j ≤ l →
      rexBifunctors k (a i ⟶ a j) (a j ⟶ a l) (a i ⟶ a l) (precomposing (a i) (a j) (a l)))
    {b : Fin (m + 1) → E} {γ : Fin (m + 1) →o Fin (n + 1)} (h : a ∘ γ = b) (s : Fin m)
    {P : Fin n → Prop} (hP : ∀ t, P t ↔ Fin.val (γ s.castSucc) ≤ t ∧ Fin.val t < γ s.succ) :
    ∃ G : (∀ t : {t // P t}, (a t.1.castSucc ⟶ a t.1.succ)) ⥤ (b s.castSucc ⟶ b s.succ),
      IsRightExactMultilinear k G ∧ Str.restrict γ h ⋙ Pi.eval _ s =
        Pi.comap (fun t : Fin n => (a t.castSucc ⟶ a t.succ)) Subtype.val ⋙ G := by
  subst h
  obtain rfl : P = _ := funext fun t => propext (hP t)
  exact (exists_multilinear ha _).2

end ComparisonTheorems.TCPresentation
