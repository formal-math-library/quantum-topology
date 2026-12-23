import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.MultiplicativeZigzag
import Canon.HigherCat.SpecialGamma

/-!
# Blocks of finite pointed sets

Morphisms of Segal's category that cut a finite pointed set into consecutive blocks, with their
composites with the Segal morphisms and with the fold maps.

## Main definitions

* `HigherCat.SegalGamma.merge k l`: the two blocks of `⟨k + l⟩`.
* `HigherCat.SegalGamma.mergeLeft k l p`, `HigherCat.SegalGamma.mergeRight k l p`: the three
  blocks of `⟨k + l + p⟩` and of `⟨k + (l + p)⟩`.
-/

open CategoryTheory

namespace HigherCat.SegalGamma

variable {m r : ℕ}

/-- Two morphisms are equal when they agree away from the base point. -/
theorem hom_ext_succ {f g : @Quiver.Hom SegalGamma _ m r}
    (h : ∀ i : Fin m, f.hom.toFun i.succ = g.hom.toFun i.succ) : f = g :=
  SegalGamma.hom_ext (Fin.cases (f.hom.map_point.trans g.hom.map_point.symm) h)

/-- The value of a morphism with prescribed values. -/
theorem ofFun_succ (g : Fin m → Fin (r + 1)) (i : Fin m) :
    (SegalGamma.ofFun g).hom.toFun i.succ = g i :=
  rfl

/-- The value of a Segal morphism. -/
theorem segalMorphism_apply (β : Fin m) (i : Fin (m + 1)) :
    ((segalMorphism m β).hom.toFun i : Fin 2) = if (i : ℕ) = β + 1 then 1 else 0 :=
  rfl

/-- The value of a fold map away from the base point. -/
theorem foldMorphism_succ (i : Fin m) : ((foldMorphism m).hom.toFun i.succ : Fin 2) = 1 :=
  show (if (i.succ : Fin (m + 1)) = 0 then (0 : Fin 2) else 1) = 1 from
    if_neg (Fin.succ_ne_zero i)

/-- The first block keeps an element of it. -/
theorem collapseLeft_castAdd (k l : ℕ) (a : Fin k) :
    ((collapseLeft k l).hom.toFun (a.castAdd l).succ : Fin (k + 1)) = a.succ :=
  (dif_pos (show ((a.castAdd l).succ : Fin (k + l + 1)).val ≤ k by simp)).trans
    (Fin.ext (by simp))

/-- The first block forgets the other elements. -/
theorem collapseLeft_natAdd (k l : ℕ) (a : Fin l) :
    ((collapseLeft k l).hom.toFun (a.natAdd k).succ : Fin (k + 1)) = 0 :=
  dif_neg (show ¬ ((a.natAdd k).succ : Fin (k + l + 1)).val ≤ k by simp)

/-- The second block forgets the other elements. -/
theorem collapseRight_castAdd (k l : ℕ) (a : Fin k) :
    ((collapseRight k l).hom.toFun (a.castAdd l).succ : Fin (l + 1)) = 0 :=
  if_neg (show ¬ k < ((a.castAdd l).succ : Fin (k + l + 1)).val by simp)

/-- The second block keeps an element of it. -/
theorem collapseRight_natAdd (k l : ℕ) (a : Fin l) :
    ((collapseRight k l).hom.toFun (a.natAdd k).succ : Fin (l + 1)) = a.succ :=
  (if_pos (show k < ((a.natAdd k).succ : Fin (k + l + 1)).val by simp)).trans
    (Fin.ext (by simp; omega))

/-- A morphism is determined by its composites with the Segal morphisms. -/
theorem hom_ext_segalMorphism {f g : @Quiver.Hom SegalGamma _ m r}
    (h : ∀ a, f ≫ segalMorphism r a = g ≫ segalMorphism r a) : f = g := by
  refine hom_ext_succ fun i => ?_
  have key : ∀ a, (segalMorphism r a).hom.toFun (f.hom.toFun i.succ) =
      (segalMorphism r a).hom.toFun (g.hom.toFun i.succ) := fun a =>
    congrArg (fun t => t.hom.toFun i.succ) (h a)
  simp only [segalMorphism_apply] at key
  generalize (f.hom.toFun i.succ : Fin (r + 1)) = x at key
  generalize (g.hom.toFun i.succ : Fin (r + 1)) = y at key
  refine Fin.cases ?_ ?_ x key
  · refine Fin.cases (fun _ => rfl) (fun b k => absurd (k b) ?_) y
    simp
  · intro a k
    refine Fin.cases (fun k => absurd (k a) ?_) (fun b k => ?_) y k
    · simp
    · have := k a
      simp only [Fin.val_succ, ↓reduceIte] at this
      split at this
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)
      · simp at this

/-- The two blocks of `⟨k + l⟩`. -/
def merge (k l : ℕ) : @Quiver.Hom SegalGamma _ (k + l : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun (Fin.addCases (fun _ => 1) (fun _ => 2))

/-- The first block. -/
theorem merge_comp_segalMorphism_zero (k l : ℕ) :
    merge k l ≫ segalMorphism 2 0 = collapseLeft k l ≫ foldMorphism k := by
  refine hom_ext_succ fun i => ?_
  change (segalMorphism 2 0).hom.toFun ((merge k l).hom.toFun i.succ) =
    (foldMorphism k).hom.toFun ((collapseLeft k l).hom.toFun i.succ)
  rw [merge, ofFun_succ]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [Fin.addCases_left, collapseLeft_castAdd]
    exact Eq.trans rfl (foldMorphism_succ a).symm
  · rw [Fin.addCases_right, collapseLeft_natAdd]
    exact Eq.trans rfl ((foldMorphism k).hom.map_point).symm

/-- The second block. -/
theorem merge_comp_segalMorphism_one (k l : ℕ) :
    merge k l ≫ segalMorphism 2 1 = collapseRight k l ≫ foldMorphism l := by
  refine hom_ext_succ fun i => ?_
  change (segalMorphism 2 1).hom.toFun ((merge k l).hom.toFun i.succ) =
    (foldMorphism l).hom.toFun ((collapseRight k l).hom.toFun i.succ)
  rw [merge, ofFun_succ]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [Fin.addCases_left, collapseRight_castAdd]
    exact Eq.trans rfl ((foldMorphism l).hom.map_point).symm
  · rw [Fin.addCases_right, collapseRight_natAdd]
    exact Eq.trans rfl (foldMorphism_succ a).symm

/-- Folding the two blocks. -/
theorem merge_comp_foldMorphism (k l : ℕ) :
    merge k l ≫ foldMorphism 2 = foldMorphism (k + l) := by
  refine hom_ext_succ fun i => ?_
  change (foldMorphism 2).hom.toFun ((merge k l).hom.toFun i.succ) = _
  rw [merge, ofFun_succ, foldMorphism_succ]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [Fin.addCases_left]; rfl
  · rw [Fin.addCases_right]; rfl

/-- The first block keeps its elements. -/
theorem collapseLeft_comp_segal (k l : ℕ) (a : Fin k) :
    collapseLeft k l ≫ segalMorphism k a = segalMorphism (k + l) (a.castAdd l) := by
  refine hom_ext_succ fun i => ?_
  change (segalMorphism k a).hom.toFun ((collapseLeft k l).hom.toFun i.succ) = _
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · rw [collapseLeft_castAdd, segalMorphism_apply, segalMorphism_apply]
    simp
  · rw [collapseLeft_natAdd, segalMorphism_apply, segalMorphism_apply]
    simp; omega

/-- The second block keeps its elements. -/
theorem collapseRight_comp_segal (k l : ℕ) (a : Fin l) :
    collapseRight k l ≫ segalMorphism l a = segalMorphism (k + l) (a.natAdd k) := by
  refine hom_ext_succ fun i => ?_
  change (segalMorphism l a).hom.toFun ((collapseRight k l).hom.toFun i.succ) = _
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · rw [collapseRight_castAdd, segalMorphism_apply, segalMorphism_apply]
    simp; omega
  · rw [collapseRight_natAdd, segalMorphism_apply, segalMorphism_apply]
    simp

/-- The map out of `⟨1⟩` that forgets the point, folded, is the base point at the first block of
the insertion at the second. -/
theorem ofFun_zero_comp_fold :
    (SegalGamma.ofFun fun _ : Fin 1 => (0 : Fin 1)) ≫ foldMorphism 0 =
        (SegalGamma.ofFun fun _ : Fin 1 => (2 : Fin 3)) ≫ segalMorphism 2 0 ∧
      (SegalGamma.ofFun fun _ : Fin 1 => (0 : Fin 1)) ≫ foldMorphism 0 =
        (SegalGamma.ofFun fun _ : Fin 1 => (1 : Fin 3)) ≫ segalMorphism 2 1 :=
  ⟨SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide)⟩

/-- The insertions of `⟨1⟩` into `⟨2⟩` after the Segal morphisms of their places and the fold. -/
theorem ofFun_insert_comp :
    ((SegalGamma.ofFun fun _ : Fin 1 => (2 : Fin 3)) ≫ segalMorphism 2 1 = 𝟙 _ ∧
      (SegalGamma.ofFun fun _ : Fin 1 => (1 : Fin 3)) ≫ segalMorphism 2 0 = 𝟙 _) ∧
    ((SegalGamma.ofFun fun _ : Fin 1 => (2 : Fin 3)) ≫ foldMorphism 2 = 𝟙 _ ∧
      (SegalGamma.ofFun fun _ : Fin 1 => (1 : Fin 3)) ≫ foldMorphism 2 = 𝟙 _) :=
  ⟨⟨SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide)⟩,
    SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide)⟩

/-- The three blocks of `⟨k + l + p⟩`. -/
def mergeLeft (k l p : ℕ) : @Quiver.Hom SegalGamma _ (k + l + p : ℕ) (3 : ℕ) :=
  SegalGamma.ofFun (Fin.addCases (Fin.addCases (fun _ => 1) (fun _ => 2)) (fun _ => 3))

/-- The three blocks of `⟨k + (l + p)⟩`. -/
def mergeRight (k l p : ℕ) : @Quiver.Hom SegalGamma _ (k + (l + p) : ℕ) (3 : ℕ) :=
  SegalGamma.ofFun (Fin.addCases (fun _ => 1) (Fin.addCases (fun _ => 2) (fun _ => 3)))

/-- The first two of three elements. -/
def firstTwo : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1, 2, 0]

/-- The last two of three elements. -/
def lastTwo : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![0, 1, 2]

/-- Three elements with the first two in one block. -/
def nestLeft : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1, 1, 2]

/-- Three elements with the last two in one block. -/
def nestRight : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1, 2, 2]

/-- The composites of the nestings of three elements. -/
theorem nest_comp :
    (nestLeft ≫ segalMorphism 2 0 = firstTwo ≫ foldMorphism 2 ∧
      nestLeft ≫ segalMorphism 2 1 = segalMorphism 3 2 ∧
      nestLeft ≫ foldMorphism 2 = foldMorphism 3 ∧
      firstTwo ≫ segalMorphism 2 0 = segalMorphism 3 0 ∧
      firstTwo ≫ segalMorphism 2 1 = segalMorphism 3 1) ∧
    (nestRight ≫ segalMorphism 2 0 = segalMorphism 3 0 ∧
      nestRight ≫ segalMorphism 2 1 = lastTwo ≫ foldMorphism 2 ∧
      nestRight ≫ foldMorphism 2 = foldMorphism 3 ∧
      lastTwo ≫ segalMorphism 2 0 = segalMorphism 3 1 ∧
      lastTwo ≫ segalMorphism 2 1 = segalMorphism 3 2) :=
  ⟨⟨SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide)⟩,
    SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
    SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
    SegalGamma.hom_ext (by decide)⟩

/-- The three blocks, nested to the left. -/
theorem mergeLeft_comp (k l p : ℕ) :
    mergeLeft k l p ≫ nestLeft = merge (k + l) p ∧
      mergeLeft k l p ≫ firstTwo = collapseLeft (k + l) p ≫ merge k l := by
  refine ⟨hom_ext_succ fun i => ?_, hom_ext_succ fun i => ?_⟩
  · change nestLeft.hom.toFun ((mergeLeft k l p).hom.toFun i.succ) = _
    rw [mergeLeft, merge, ofFun_succ, ofFun_succ]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.addCases_left, Fin.addCases_left]
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · rw [Fin.addCases_left]; rfl
      · rw [Fin.addCases_right]; rfl
    · rw [Fin.addCases_right, Fin.addCases_right]; rfl
  · change firstTwo.hom.toFun ((mergeLeft k l p).hom.toFun i.succ) =
      (merge k l).hom.toFun ((collapseLeft (k + l) p).hom.toFun i.succ)
    rw [mergeLeft, ofFun_succ]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.addCases_left, collapseLeft_castAdd, merge, ofFun_succ]
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · rw [Fin.addCases_left, Fin.addCases_left]; rfl
      · rw [Fin.addCases_right, Fin.addCases_right]; rfl
    · rw [Fin.addCases_right, collapseLeft_natAdd]; rfl

/-- The three blocks, nested to the right. -/
theorem mergeRight_comp (k l p : ℕ) :
    mergeRight k l p ≫ nestRight = merge k (l + p) ∧
      mergeRight k l p ≫ lastTwo = collapseRight k (l + p) ≫ merge l p := by
  refine ⟨hom_ext_succ fun i => ?_, hom_ext_succ fun i => ?_⟩
  · change nestRight.hom.toFun ((mergeRight k l p).hom.toFun i.succ) = _
    rw [mergeRight, merge, ofFun_succ, ofFun_succ]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.addCases_left, Fin.addCases_left]; rfl
    · rw [Fin.addCases_right, Fin.addCases_right]
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · rw [Fin.addCases_left]; rfl
      · rw [Fin.addCases_right]; rfl
  · change lastTwo.hom.toFun ((mergeRight k l p).hom.toFun i.succ) =
      (merge l p).hom.toFun ((collapseRight k (l + p)).hom.toFun i.succ)
    rw [mergeRight, ofFun_succ]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.addCases_left, collapseRight_castAdd]; rfl
    · rw [Fin.addCases_right, collapseRight_natAdd, merge, ofFun_succ]
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · rw [Fin.addCases_left, Fin.addCases_left]; rfl
      · rw [Fin.addCases_right, Fin.addCases_right]; rfl

/-- The three blocks nested to the left, after the Segal morphisms. -/
theorem mergeLeft_segal (k l p : ℕ) :
    collapseLeft (k + l) p ≫ collapseLeft k l ≫ foldMorphism k =
        mergeLeft k l p ≫ segalMorphism 3 0 ∧
      collapseLeft (k + l) p ≫ collapseRight k l ≫ foldMorphism l =
          mergeLeft k l p ≫ segalMorphism 3 1 ∧
        collapseRight (k + l) p ≫ foldMorphism p = mergeLeft k l p ≫ segalMorphism 3 2 := by
  obtain ⟨h₁, h₂⟩ := mergeLeft_comp k l p
  obtain ⟨⟨-, n₁, -, f₀, f₁⟩, -⟩ := nest_comp
  refine ⟨?_, ?_, ?_⟩
  · rw [← merge_comp_segalMorphism_zero, ← Category.assoc, ← h₂, Category.assoc, f₀]
  · rw [← merge_comp_segalMorphism_one, ← Category.assoc, ← h₂, Category.assoc, f₁]
  · rw [← merge_comp_segalMorphism_one, ← h₁, Category.assoc, n₁]

/-- The three blocks nested to the right, after the Segal morphisms. -/
theorem mergeRight_segal (k l p : ℕ) :
    collapseLeft k (l + p) ≫ foldMorphism k = mergeRight k l p ≫ segalMorphism 3 0 ∧
      collapseRight k (l + p) ≫ collapseLeft l p ≫ foldMorphism l =
          mergeRight k l p ≫ segalMorphism 3 1 ∧
        collapseRight k (l + p) ≫ collapseRight l p ≫ foldMorphism p =
          mergeRight k l p ≫ segalMorphism 3 2 := by
  obtain ⟨h₁, h₂⟩ := mergeRight_comp k l p
  obtain ⟨-, n₀, -, -, f₀, f₁⟩ := nest_comp
  refine ⟨?_, ?_, ?_⟩
  · rw [← merge_comp_segalMorphism_zero, ← h₁, Category.assoc, n₀]
  · rw [← merge_comp_segalMorphism_zero, ← Category.assoc, ← h₂, Category.assoc, f₀]
  · rw [← merge_comp_segalMorphism_one, ← Category.assoc, ← h₂, Category.assoc, f₁]

end HigherCat.SegalGamma
