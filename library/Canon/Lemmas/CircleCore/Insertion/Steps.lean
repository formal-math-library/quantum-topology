/-
Faces that together with those that do not see a place determine a cell.
-/
import Canon.Lemmas.CircleCore.Insertion.Places
import Canon.Lemmas.CircleCore.PathLifts
import Canon.Lemmas.HigherCat.GammaPartition

/-!
# Faces that show a place

A cell is determined, up to a contractible choice, by the faces that do not see a place and one face
that shows it, if the latter keeps one label, or one column, or one row.

## Main results

* `AdditionalLemmas.CircleCore.rlp_withFree_rows`, `AdditionalLemmas.CircleCore.rlp_withFree_columns`,
  `AdditionalLemmas.CircleCore.rlp_withFree_member`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Splits

variable {b : ℕ} {e : SimplexCategoryᵒᵖ} {i : Fin b} {p : Fin (b + 1)} {s : op ⦋b⦌ ⟶ e}

/-- The face `s` and the faces that do not cross the step `i` are those before or after the vertex
`p`. -/
def Splits (i : Fin b) (p : Fin (b + 1)) (s : op ⦋b⦌ ⟶ e) : Prop :=
  ∀ {x} (f : op ⦋b⦌ ⟶ x), ((∃ g, s ≫ g = f) ∨ ¬ Crosses i f) ↔
    (∀ t, f.unop.toOrderHom t ≤ p) ∨ ∀ t, p ≤ f.unop.toOrderHom t

/-- A face that does not cross a step of a face of `f` does not cross it. -/
theorem Crosses.not_comp {x x' : SimplexCategoryᵒᵖ} {f : op ⦋b⦌ ⟶ x} (g : x ⟶ x')
    (h : ¬ Crosses i f) : ¬ Crosses i (f ≫ g) :=
  fun h' => h h'.left

/-- Simplices can be chosen with such faces. -/
theorem Splits.rlp {E : Type} [SmallCategory E] {Z : SimplexCategoryᵒᵖ ⥤ E ⥤ SSet.{u}}
    (h : Splits i p s) (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z))
    (hS : ∀ e, IsSegalSpace (Z.flip.obj e)) :
    (monomorphisms (E ⥤ SSet.{u})).rlp (toFaces Z (withFree s fun t => ¬ Crosses i t)) :=
  rlp_toFaces hZ fun e => isWeakEquivalence_toFaces e (by
    have : faceShape.{u} (withFree s fun t => ¬ Crosses i t) =
        Checks.FunctorSpace.splitShape p ∅ := by
      ext d x
      refine (exists_withFree_comp_iff s (fun {_} t => ¬ Crosses i t) Crosses.not_comp _).trans
        ((h x.down).trans (or_congr_right ?_))
      exact ⟨.inl, fun h => h.elim id fun ⟨_, h, _⟩ => h.elim⟩
    rw [this]
    exact Checks.FunctorSpace.rlp_res_splitShape_empty
      (hasFibrantRestrictions (isInjectivelyFibrant_flip_obj hZ e)) (hS e) p)

end Splits

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m a b : ℕ}
  {π : Fin m × Fin a × Fin b}

/-- A face of a face that does not see a place. -/
theorem Sees.not_comp {d d' : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {f : gridObj m a b ⟶ d} (g : d ⟶ d') (h : ¬ Sees π f) : ¬ Sees π (f ≫ g) :=
  fun h' => h h'.left

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))

include hR in
/-- **Rows.** -/
theorem rlp_withFree_rows (hS : ∀ m, IsNUpleSegal (R.obj m)) {e : SimplexCategoryᵒᵖ}
    {s : op ⦋b⦌ ⟶ e} {p : Fin (b + 1)} (h : Splits π.2.2 p s) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R)
      (withFree (𝟙 _ ×ₘ 𝟙 _ ×ₘ s : gridObj m a b ⟶ (m, op ⦋a⦌, e)) fun t => ¬ Sees π t)) := by
  refine rlp_toFaces_secondFront (h.rlp (isInjectivelyFibrant_alongFirst
    (isInjectivelyFibrant_uncurry_comp (isInjectivelyFibrant_grids hR) secondFront))
      (isSegalSpace_second hS)) _
    (fun {x} g => ¬ (g.1.hom.toFun π.1.succ ≠ 0 ∧ Crosses π.2.1 g.2)) fun {x} f => ?_
  rw [exists_withFree_comp_iff _ (fun {_} t => ¬ Sees π t) Sees.not_comp,
    exists_withFree_comp_iff _ (fun {_} t => ¬ Crosses π.2.2 t) Crosses.not_comp, or_assoc]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨t, rfl⟩
    exact ⟨t.2.2, rfl⟩
  · rintro ⟨g, h⟩
    exact ⟨f.1 ×ₘ f.2.1 ×ₘ g, Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) h)⟩
  · rw [← not_and_or, not_iff_not, Sees]
    tauto

include hR in
/-- **Columns.** -/
theorem rlp_withFree_columns (hS : ∀ m, IsNUpleSegal (R.obj m)) {e : SimplexCategoryᵒᵖ}
    {s : op ⦋a⦌ ⟶ e} {p : Fin (a + 1)} (h : Splits π.2.1 p s) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R)
      (withFree (𝟙 _ ×ₘ s ×ₘ 𝟙 _ : gridObj m a b ⟶ (m, e, op ⦋b⦌)) fun t => ¬ Sees π t)) := by
  refine rlp_toFaces_firstFront (h.rlp (isInjectivelyFibrant_alongFirst
    (isInjectivelyFibrant_uncurry_comp (isInjectivelyFibrant_grids hR) firstFront))
      (isSegalSpace_first hS)) _
    (fun {x} g => ¬ (g.1.hom.toFun π.1.succ ≠ 0 ∧ Crosses π.2.2 g.2)) fun {x} f => ?_
  rw [exists_withFree_comp_iff _ (fun {_} t => ¬ Sees π t) Sees.not_comp,
    exists_withFree_comp_iff _ (fun {_} t => ¬ Crosses π.2.1 t) Crosses.not_comp, or_assoc]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨t, rfl⟩
    exact ⟨t.2.1, rfl⟩
  · rintro ⟨g, h⟩
    exact ⟨f.1 ×ₘ g ×ₘ f.2.2, Prod.ext (Category.id_comp _) (Prod.ext h (Category.id_comp _))⟩
  · rw [← not_and_or, not_iff_not, Sees]
    tauto

section Members

variable {m : ℕ}

/-- The elements of a finite set other than `i`. -/
def others (i : Fin (m + 1)) : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m :=
  SegalGamma.ofFun fun j => (finSuccEquiv' i j).elim 0 Fin.succ

theorem others_self (i : Fin (m + 1)) : (others i).hom.toFun i.succ = 0 :=
  congrArg (fun o : Option (Fin m) => o.elim (0 : Fin (m + 1)) Fin.succ) (finSuccEquiv'_at i)

theorem others_succAbove (i : Fin (m + 1)) (j : Fin m) :
    (others i).hom.toFun (i.succAbove j).succ = j.succ :=
  congrArg (fun o : Option (Fin m) => o.elim (0 : Fin (m + 1)) Fin.succ)
    (finSuccEquiv'_succAbove i j)

/-- Maps out of a finite set agree if they do so at an element and at the others. -/
theorem gamma_hom_ext (i : Fin (m + 1)) {x : ℕ} {f g : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) x}
    (h : f.hom.toFun i.succ = g.hom.toFun i.succ)
    (h' : ∀ j : Fin m, f.hom.toFun (i.succAbove j).succ = g.hom.toFun (i.succAbove j).succ) :
    f = g :=
  SegalGamma.hom_ext (Fin.cases (f.hom.map_point.trans g.hom.map_point.symm) fun j => by
    obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
    exacts [h, h' j])

/-- A map that forgets an element passes through the others. -/
theorem exists_others_comp_iff {i : Fin (m + 1)} {x : SegalGamma}
    {f : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) x} :
    (∃ t, others i ≫ t = f) ↔ f.hom.toFun i.succ = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact (congrArg t.hom.toFun (others_self i)).trans t.hom.map_point
  · intro h
    let t : @Quiver.Hom SegalGamma _ m x :=
      SegalGamma.ofFun fun j => f.hom.toFun (i.succAbove j).succ
    exact ⟨t, gamma_hom_ext i ((congrArg t.hom.toFun (others_self i)).trans h.symm) fun j =>
      congrArg t.hom.toFun (others_succAbove i j)⟩

theorem segalMorphism_succ (i j : Fin m) :
    (SegalGamma.segalMorphism m i).hom.toFun j.succ = if j = i then (1 : Fin 2) else 0 :=
  if_congr ⟨fun h => Fin.succ_injective _ (Fin.ext h), fun h => by rw [h]⟩ rfl rfl

/-- The parts of a finite set: an element and the others. -/
def elementAndOthers (i : Fin (m + 1)) :
    ∀ j : Bool, @Quiver.Hom SegalGamma _ (m + 1 : ℕ) (bif j then m else 1 : ℕ)
  | false => SegalGamma.segalMorphism (m + 1) i
  | true => others i

/-- A finite set as the union of an element and the others. -/
def sigmaElementAndOthers (i : Fin (m + 1)) :
    (Σ j : Bool, Fin (bif j then m else 1)) ≃ Fin (m + 1) :=
  Equiv.ofBijective (fun | ⟨false, _⟩ => i | ⟨true, j⟩ => i.succAbove j) ⟨by
    rintro ⟨_ | _, j⟩ ⟨_ | _, k⟩ h
    · exact congrArg (Sigma.mk false) (Subsingleton.elim (α := Fin 1) j k)
    · exact (Fin.succAbove_ne i k h.symm).elim
    · exact (Fin.succAbove_ne i j h).elim
    · exact congrArg (Sigma.mk true) (Fin.succAbove_right_injective h), fun j => by
    obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
    · exact ⟨⟨false, (0 : Fin 1)⟩, rfl⟩
    · exact ⟨⟨true, j⟩, rfl⟩⟩

theorem elementAndOthers_comp (i : Fin (m + 1)) : ∀ j γ,
    elementAndOthers i j ≫ SegalGamma.segalMorphism (bif j then m else 1) γ =
      SegalGamma.segalMorphism (m + 1) (sigmaElementAndOthers i ⟨j, γ⟩)
  | false, (0 : Fin 1) => by
    have : SegalGamma.segalMorphism 1 0 = 𝟙 (show SegalGamma from (1 : ℕ)) :=
      SegalGamma.hom_ext (m := 1) (by decide)
    exact (congrArg (SegalGamma.segalMorphism (m + 1) i ≫ ·) this).trans (Category.comp_id _)
  | true, γ => gamma_hom_ext i
      ((congrArg (SegalGamma.segalMorphism m γ).hom.toFun (others_self i)).trans
        ((SegalGamma.segalMorphism m γ).hom.map_point.trans
          ((segalMorphism_succ _ _).trans (if_neg (Fin.succAbove_ne i γ).symm)).symm)) fun j =>
      (congrArg (SegalGamma.segalMorphism m γ).hom.toFun (others_succAbove i j)).trans
        ((segalMorphism_succ _ _).trans (Eq.trans (if_congr Fin.succAbove_right_inj.symm rfl rfl)
          (segalMorphism_succ _ _).symm))

end Members

section Labels

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m a b : ℕ}
  {π : Fin m × Fin a × Fin b}

theorem surjective_elementAndOthers (i : Fin (m + 1)) :
    ∀ j, Function.Surjective (elementAndOthers i j).hom.toFun
  | false => surjective_segalMorphism i
  | true => Fin.cases ⟨0, (others i).hom.map_point⟩ fun j => ⟨_, others_succAbove i j⟩

theorem elementAndOthers_eq_zero (i : Fin (m + 1)) (x) :
    (SegalGamma.segalMorphism (m + 1) i).hom.toFun x = 0 ∨ (others i).hom.toFun x = 0 := by
  refine Fin.cases (.inr (others i).hom.map_point) (fun j => ?_) x
  obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
  · exact .inr (others_self _)
  · exact .inl ((segalMorphism_succ _ _).trans (if_neg (Fin.succAbove_ne i j)))

/-- **Labels.** -/
theorem rlp_withFree_member (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R)
      (withFree (SegalGamma.segalMorphism m π.1 ×ₘ 𝟙 _ : gridObj m a b ⟶ gridObj 1 a b)
        fun t => ¬ Sees π t)) := by
  obtain _ | m := m
  · exact π.1.elim0
  refine rlp_toFaces_grids_parts (φ := elementAndOthers π.1) hR h₀
    (surjective_elementAndOthers π.1) (fun
      | false, false, _, h | true, true, _, h => (h rfl).elim
      | false, true, x, _ => elementAndOthers_eq_zero π.1 x
      | true, false, x, _ => (elementAndOthers_eq_zero π.1 x).symm)
    (hR'.isWeakEquivalence_pi_lift_map_app (fun m K => kanComplex_obj hR (m, K)) _ _
      (sigmaElementAndOthers π.1) (elementAndOthers_comp π.1)) _
    (fun {x} g => ¬ (Crosses π.2.1 g.1 ∧ Crosses π.2.2 g.2)) fun {x} f => ?_
  rw [exists_withFree_comp_iff _ (fun {_} t => ¬ Sees π t) Sees.not_comp, Bool.exists_bool,
    or_assoc]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨t, rfl⟩
    exact ⟨t.1, rfl⟩
  · rintro ⟨g, h⟩
    exact ⟨g ×ₘ f.2, Prod.ext h (Category.id_comp _)⟩
  · refine Iff.trans ?_ (or_congr_left exists_others_comp_iff.symm)
    rw [Sees, not_and_or, not_not]

end Labels

section Intervals

variable {b : ℕ}

theorem exists_subinterval_comp_iff {j l : ℕ} (h : j + l ≤ b) {x : SimplexCategoryᵒᵖ}
    (f : op ⦋b⦌ ⟶ x) : (∃ g, (SimplexCategory.subinterval j l h).op ≫ g = f) ↔
      ∀ t, j ≤ (f.unop.toOrderHom t).val ∧ (f.unop.toOrderHom t).val ≤ j + l := by
  rw [← Checks.FunctorSpace.exists_comp_subinterval_iff h f.unop]
  exact ⟨fun ⟨g, hg⟩ => ⟨g.unop, congrArg Quiver.Hom.unop hg⟩,
    fun ⟨y, hy⟩ => ⟨y.op, Quiver.Hom.unop_inj hy⟩⟩

theorem not_crosses_iff {i : Fin b} {x : SimplexCategoryᵒᵖ} {f : op ⦋b⦌ ⟶ x} : ¬ Crosses i f ↔
    (∀ t, (f.unop.toOrderHom t).val ≤ i.val) ∨ ∀ t, i.val + 1 ≤ (f.unop.toOrderHom t).val := by
  have hf := f.unop.toOrderHom.monotone
  rw [Crosses, not_and_or, not_le, not_le, or_comm]
  refine or_congr ⟨fun h t => ?_, fun h => ?_⟩ ⟨fun h t => ?_, fun h => ?_⟩
  · have := Fin.lt_def.1 h
    have := Fin.le_def.1 (hf (Fin.le_last t))
    simp at *
    omega
  · exact Fin.lt_def.2 (Nat.lt_succ_of_le (h _))
  · have := Fin.lt_def.1 h
    have := Fin.le_def.1 (hf (Fin.zero_le t))
    simp at *
    omega
  · exact Fin.lt_def.2 (h _)

/-- The steps up to a given one. -/
theorem splits_below (i : Fin b) : Splits i i.succ
    (SimplexCategory.subinterval 0 (i.val + 1) (by omega)).op := fun f => by
  rw [exists_subinterval_comp_iff, not_crosses_iff]
  simp only [Fin.le_def, Fin.val_succ]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · exact .inl fun t => by have := h t; omega
    · exact .inl fun t => by have := h t; omega
    · exact .inr h
  · rintro (h | h)
    · exact .inl fun t => by have := h t; omega
    · exact .inr (.inr h)

/-- The last step. -/
theorem splits_last (i : ℕ) : Splits (Fin.last i) (Fin.last i).castSucc
    (SimplexCategory.subinterval i 1 le_rfl).op := fun f => by
  rw [exists_subinterval_comp_iff, not_crosses_iff]
  simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · exact .inr fun t => (h t).1
    · exact .inl h
    · exact .inr fun t => by have := h t; omega
  · rintro (h | h)
    · exact .inr (.inl h)
    · exact .inl fun t => ⟨h t, Fin.is_le _⟩

end Intervals

end AdditionalLemmas.CircleCore

end
