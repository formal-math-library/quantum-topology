import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RegularMembers
import Canon.CobordismProgram.Chains.Proofs.Corner
import Canon.CobordismProgram.Chains.Proofs.OuterStage

/-!
# The first grades of outer cells are chosen

The pair at each upper level of an outer cell has the corner of the pair of the base, and its
lower left and upper right boxes are straight, so their values are degenerate in the second
direction.  So a universal cap chooses the first grades of all outer cells.

## Main definitions

* `CobordismProgram.Chains.capComponents`: maps of straight walks and caps with a universal cap.

## Main results

* `CobordismProgram.Chains.capComponents_subset_outerClasses`: the first grades are chosen.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (Parent)
open CobordismProgram.Walls (outerIndex levelVertices innerFaceMap innerClasses outerClasses
  pairInner pairCorner_le_inner pairFace_mem_inner)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Chains

variable {n c k : ℕ} (p : Parent n c (c + 1)) (j : Fin c) {d : Local.Index 2}

/-- A map out of the index of a pair, at an upper level of the cell. -/
def atLevel (u : Local.Index.mk 1 Local.pairIndex ⟶ d) : Local.Index.mk 1 (outerIndex c) ⟶ d :=
  Local.faceHom (levelVertices j) (Function.Embedding.refl (Fin 1)) ≫ u

/-- Where a level lies in the cell, numbered from the top. -/
theorem levels_atLevel (u : Local.Index.mk 1 Local.pairIndex ⟶ d) (y) :
    (levels ((atLevel j u).2.unop 1) y : ℕ) =
      c + 1 - (![0, 1, j.succ.succ] ((u.2.unop 1).toOrderHom y.rev) : Fin (c + 2)) := by
  change ((Fin.rev (levelVertices j 1 ((u.2.unop 1).toOrderHom y.rev))) : ℕ) = _
  rw [Fin.val_rev]
  exact Nat.add_sub_add_right (c + 1) 1 _

/-- The corner of the pair at any upper level is the pair of the base. -/
theorem pullSeq_parentCuts {θ : Fin (k + 1) →o Fin 3} {θ' : Fin (k + 1) →o Fin (c + 1 + 1)}
    (hθ : ∀ y, 1 ≤ (θ y : ℕ)) (h : ∀ y, (θ' y : ℕ) + 1 = θ y + c) {a b : Fin 4} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    pullSeq θ' ((parentCuts p).map (homOfLE hab)).1 = pullSeq θ (pairCuts.map (homOfLE hab)).1 ∧
      slabMap θ' ((parentCuts p).obj a).slab = slabMap θ (pairCuts.obj a).slab := by
  have hsame : ∀ s s', (∀ y, (θ' y : ℕ) < s ↔ (θ y : ℕ) < s') → slabMap θ' s = slabMap θ s' :=
    fun s s' hs ↦ congrArg Finset.card (Finset.filter_congr fun y _ ↦ hs y)
  have h₁ : slabMap θ' c = slabMap θ 1 := hsame _ _ fun y ↦ by
    have := hθ y
    have := h y
    omega
  have h₂ : slabMap θ' (c + 1) = slabMap θ 2 := hsame _ _ fun y ↦ by
    have := h y
    omega
  have key : ∀ {l : List (Crossing (c + 1) Unit)} {l' : List (Crossing 2 Unit)} (P P' : List ℕ),
      l = expand (c + 1) P → l' = expand 2 P' → (∀ x ∈ P, x ≤ c + 1 + 1) → (∀ x ∈ P', x ≤ 3) →
      P.map (slabMap θ') = P'.map (slabMap θ) → pullSeq θ' l = pullSeq θ l' := by
    rintro l l' P P' rfl rfl hP hP' e
    rw [pullSeq_expand θ' hP, pullSeq_expand θ hP', e]
  refine ⟨?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> first
      | exact absurd ha (by decide)
      | exact absurd hab (by decide)
      | rfl
      | exact key [c + 1, c] [2, 1] (by change List.map _ _ = _; simp [expand]) rfl
          (by simp; omega) (by decide) (by simp [h₁, h₂])
      | exact key [0, c + 1, c] [0, 2, 1] (by change _ ++ _ = _; simp [expand]) rfl
          (by simp; omega) (by decide) (by simp [h₁, h₂])
      | exact key [0, c + 1] [0, 2] (by change List.map _ _ = _; simp [expand]) rfl
          (by simp) (by decide) (by simp [h₂])
  · fin_cases a
    · exact absurd ha (by decide)
    · exact h₁
    · exact h₂
    · exact (slabMap_zero θ').trans (slabMap_zero θ).symm

/-- The corner of an outer cell at an upper level is that of the base. -/
theorem corner_innerFaceMap :
    Local.Sub.homOfLE (Local.part_mono pairCorner_le_inner) ≫ innerFaceMap j ≫ outerCoreMap p =
      baseCorner ≫ Local.Sub.homOfLE (AtomClass.sub_mono baseClass_le) := by
  ext d l ⟨z, hz⟩
  refine Subtype.ext ?_
  change Local.Index.mk 1 Local.pairIndex ⟶ d at z
  change cutElement (q := outerIndex c) (parentCuts p) (atLevel j z) = cutElement pairCuts z
  have hlab : labelMap (atLevel j z).1 (0 : Fin 1) = labelMap z.1 (0 : Fin 1) :=
    congrArg (finSuccEquiv d.1) (Local.labelMap_faceHom_comp (levelVertices j) _ z (0 : Fin 1))
  have hθ : ∀ y, 1 ≤ (levels (z.2.unop 1) y : ℕ) ∧
      (levels ((atLevel j z).2.unop 1) y : ℕ) + 1 = levels (z.2.unop 1) y + c := fun y ↦ by
    have hv := hz.1.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y.rev))
    rw [levels_atLevel]
    change 1 ≤ ((Fin.rev ((z.2.unop 1).toOrderHom y.rev)) : ℕ) ∧
      _ = ((Fin.rev ((z.2.unop 1).toOrderHom y.rev)) : ℕ) + c
    change (z.2.unop 1).toOrderHom y.rev ∈ ({0, 1} : Finset (Fin 3)) at hv
    rcases Finset.mem_insert.1 hv with e | e
    · rw [e]
      exact ⟨by decide, by simp; omega⟩
    · rw [Finset.mem_singleton.1 e]
      exact ⟨by decide, by simp; omega⟩
  have hφ : ∀ i, (1 : Fin 4) ≤ (z.2.unop 0).toOrderHom i := fun i ↦
    (by decide : ∀ x : Fin 4, x ∈ ({1, 2, 3} : Finset (Fin 4)) → 1 ≤ x) _
      (hz.1.1 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine cutElement_eq_cutElement (q := outerIndex c)
    (outerRegion_le_validFaces p ?_) (pairRegion_le_validFaces ((Local.pairCorner_le_old.trans
      (Local.pairOld_le.trans Local.pairCell_le)) hz)) hlab
    (pullSeq_parentCuts p (fun y ↦ (hθ y).1) (fun y ↦ (hθ y).2) (hφ 0) le_rfl).2
    fun i ↦ (pullSeq_parentCuts p (fun y ↦ (hθ y).1) (fun y ↦ (hθ y).2) (hφ 0)
      ((z.2.unop 0).toOrderHom.monotone (Fin.zero_le i))).1
  exact (Walls.mem_outerFaces.1 (Eq.mpr (congrArg (· ∈ Walls.outerFaces c _)
    (Local.face_faceHom_comp (d := d) (levelVertices j) _ z))
      (Walls.levelFace_mem_core.2 (pairCorner_le_inner hz)))).1

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The maps of straight walks and caps with a universal cap. -/
def capComponents (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (stageClass capStages).sub.toDiagram (Local.model C))) :=
  Local.classesOver (baseCorner ≫ Local.Sub.homOfLE (AtomClass.sub_mono baseClass_le))
    (Local.capClasses hC)

/-- A box of the pair at an upper level with the crossings of one of its levels is invertible. -/
theorem isIso_outerCoreBox (hC : IsSymmetricMonoidalComplete C)
    (o : (mapSpace (stageClass capStages).sub.toDiagram (Local.model C)) _⦋0⦌)
    (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌) (m : Fin 3)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ pairInner)
    (hm : Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ m)) ∈ pairInner)
    (hmap : ∀ (θ θ' : Fin 2 →o Fin (c + 1 + 1)),
      (∀ y, (θ y : ℕ) = c + 1 - (![0, 1, j.succ.succ] (β.toOrderHom y.rev) : Fin (c + 2))) →
      (∀ y, (θ' y : ℕ) = c + 1 - (![0, 1, j.succ.succ] m : Fin (c + 2))) →
      slabMap θ ((parentCuts p).obj (α.toOrderHom 0)).slab =
          slabMap θ' ((parentCuts p).obj (α.toOrderHom 0)).slab ∧
        pullSeq θ ((parentCuts p).map
            (homOfLE (α.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))).1 =
          pullSeq θ' ((parentCuts p).map
            (homOfLE (α.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))).1) :
    (HoArrow.ofEdge (cellValue ((mapSpace.precomp (innerFaceMap j ≫ outerCoreMap p)
      (Local.model C)).app (op ⦋0⦌) o) α β h)).IsIso := by
  let Y := (stageClass capStages).sub.toDiagram
  let d₀ := (CobordismGeneral.Slices.forgetLast 1 ⋙ CobordismGeneral.Slices.appendLast 1).obj
    (Local.Index.mk 1 (cellIndex 1 1))
  let η : d₀.2.unop ⟶ Local.pairIndex := fun i ↦ match i with
    | 0 => α
    | 1 => SimplexCategory.const ⦋0⦌ ⦋2⦌ m
  let u : Local.Index.mk 1 Local.pairIndex ⟶ d₀ := Prod.mkHom (𝟙 _) η.op
  have hu : Local.face (d := d₀) u ∈ pairInner := by
    have e : Local.face (d := d₀) u = Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
        (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ m)) :=
      Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
    exact e ▸ hm
  let a := (CobordismGeneral.Slices.appendLastAdjunction 1).counit.app
    (Local.Index.mk 1 (cellIndex 1 1))
  refine CobordismGeneral.Values.isIso_ofEdge_cellValue_precomp
    (Local.isSymmetricMonoidalComplete_curry_model hC) (innerFaceMap j ≫ outerCoreMap p) o h
    (CobordismGeneral.Values.isConstantLast_forgetLast
      (CobordismGeneral.Slices.appendLast 1 ⋙ Y))
    (CobordismGeneral.Values.degenerateBoxes Y)
    (z := ((innerFaceMap j ≫ outerCoreMap p).app d₀).app (op ⦋0⦌) ⟨u, hu⟩)
    (congrArg SSet.π₀.mk (Subtype.ext ?_))
  change cutElement (q := outerIndex c) (parentCuts p) (atLevel j (pairFace α β)) =
    Element.pull a (cutElement (q := outerIndex c) (parentCuts p) (atLevel j u))
  have hreg : ∀ {d : Local.Index 2} {w : Local.Index.mk 1 Local.pairIndex ⟶ d},
      Local.face (d := d) w ∈ pairInner →
      Local.face (d := d) (atLevel j w) ∈ validFaces (q := outerIndex c) (parentCuts p) :=
    fun {d w} hw ↦ outerRegion_le_validFaces p (Walls.mem_outerFaces.1
      (Eq.mpr (congrArg (· ∈ Walls.outerFaces c _)
        (Local.face_faceHom_comp (d := d) (levelVertices j) _ w))
        (Walls.levelFace_mem_core.2 hw))).1
  rw [← pull_cutElement (q := outerIndex c) (parentCuts p) (atLevel j u) (hreg hu) a,
    show atLevel j u ≫ a = atLevel j (u ≫ a) from Category.assoc _ _ _]
  obtain ⟨h₀, h₁⟩ := hmap (levels ((atLevel j (pairFace α β)).2.unop 1))
    (levels ((atLevel j (u ≫ a)).2.unop 1))
    (fun y ↦ levels_atLevel j (pairFace α β) y) fun y ↦ levels_atLevel j (u ≫ a) y
  refine cutElement_eq_cutElement (q := outerIndex c) (hreg h)
    (hreg (pairInner.lower (Local.face_comp_le u a) hu)) rfl h₀ fun i ↦ ?_
  have hid : ∀ (θ : Fin 2 →o Fin (c + 1 + 1)) (a b : Fin 4) (hab : a ≤ b), a = b →
      pullSeq θ ((parentCuts p).map (homOfLE hab)).1 = [] := by
    rintro θ a b hab rfl
    rw [show homOfLE hab = 𝟙 a from Subsingleton.elim _ _, (parentCuts p).map_id, Cut.val_id]
    rfl
  match (i : Fin 2) with
  | 0 => exact (hid _ _ _ _ rfl).trans (hid _ _ _ _ rfl).symm
  | 1 => exact h₁

/-- **A universal cap chooses the first grade of every outer cell.** -/
theorem capComponents_subset_outerClasses (hC : IsSymmetricMonoidalComplete C) :
    capComponents hC ⊆ Local.classesOver (outerCoreMap p) (outerClasses hC c) := by
  intro z hz
  obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective z
  refine Local.mk_mem_classesOver.2 fun j ↦ Local.mk_mem_classesOver.2 ⟨?_, fun o' ho' ↦ ?_⟩
  · refine Local.mk_mem_classesOver.2 ?_
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, Category.assoc, corner_innerFaceMap]
    exact Local.mk_mem_classesOver.1 hz
  have hbound : ∀ (P : List ℕ) (θ θ' : Fin 2 →o Fin (c + 1 + 1)), (∀ x ∈ P, x ≤ c + 1 + 1) →
      (∀ x ∈ P, ∀ y, (θ y : ℕ) < x ↔ (θ' y : ℕ) < x) →
      pullSeq θ (expand (c + 1) P) = pullSeq θ' (expand (c + 1) P) := fun P θ θ' hP h ↦ by
    rw [pullSeq_expand θ hP, pullSeq_expand θ' hP]
    exact congrArg _ (List.map_congr_left fun x hx ↦
      congrArg Finset.card (Finset.filter_congr fun y _ ↦ h x hx y))
  have hj := j.isLt
  have hconst : ∀ α : ⦋1⦌ ⟶ ⦋3⦌, Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ Local.pairRegion →
      Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
        (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ pairInner := fun α h ↦
    Walls.mem_pairInner_iff.2 ⟨h, fun _ _ _ h₂ ↦ by
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h₂
      exact (by decide : (1 : Fin 3) ≠ 2) hq⟩
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have he : SSet.π₀.mk ((mapSpace.precomp (innerFaceMap j ≫ outerCoreMap p) (Local.model C)).app
      (op ⦋0⦌) o) = SSet.π₀.mk o' := by
    rw [ho', Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]
  refine ⟨isIso_ofEdge_cellValue_congr hZ he (isIso_outerCoreBox p j hC o _ _ 1 _
      (hconst _ (pairFace_mem (by decide) (by decide))) ?_),
    isIso_ofEdge_cellValue_congr hZ he (isIso_outerCoreBox p j hC o _ _ 1 _
      (hconst _ (pairFace_mem (by decide) (by decide))) ?_)⟩
  · intro θ θ' hθ hθ'
    have hmem : ∀ x ∈ c :: p.1.tail ++ [finish (c + 1) true p.1],
        x ≤ c ∨ x = c + 1 + 1 := fun x hx ↦ by
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact Or.inl le_rfl
      · exact Or.inl ((tail_spec p).2.2.2 x hx).2
      · rcases finish_isEnd (c + 1) true p.1 with e | e
        · exact Or.inl (e ▸ Nat.zero_le c)
        · exact Or.inr e
    have hv : ∀ x, (x ≤ c ∨ x = c + 1 + 1) → ∀ y : Fin 2, (θ y : ℕ) < x ↔ (θ' y : ℕ) < x :=
      fun x hx y ↦ by
        have := (θ y).isLt
        have := (θ' y).isLt
        have h₀ := hθ y
        have h₁ := hθ' y
        rcases (by decide : ∀ w : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom w = 0 ∨
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom w = 1) y.rev with e | e <;>
          simp [e] at h₀ h₁ <;> omega
    exact ⟨congrArg Finset.card (Finset.filter_congr fun y _ ↦
        hv (finish (c + 1) true p.1) (hmem _ (by simp)) y),
      hbound (c :: p.1.tail ++ [finish (c + 1) true p.1]) θ θ'
        (fun x hx ↦ (hmem x hx).elim (fun h ↦ h.trans (by omega)) le_of_eq)
        fun x hx ↦ hv x (hmem x hx)⟩
  · intro θ θ' hθ hθ'
    have hv : ∀ x, (x = 0 ∨ x = c + 1) → ∀ y : Fin 2, (θ y : ℕ) < x ↔ (θ' y : ℕ) < x :=
      fun x hx y ↦ by
        have h₀ := hθ y
        have h₁ := hθ' y
        rcases (by decide : ∀ w : Fin 2, (SimplexCategory.δ (0 : Fin 3)).toOrderHom w = 1 ∨
            (SimplexCategory.δ (0 : Fin 3)).toOrderHom w = 2) y.rev with e | e <;>
          simp [e] at h₀ h₁ <;> omega
    refine ⟨congrArg Finset.card (Finset.filter_congr fun y _ ↦ hv (c + 1) (Or.inr rfl) y), ?_⟩
    have e : ((parentCuts p).map (homOfLE (show (2 : Fin 4) ≤ 3 by decide))).1 =
        expand (c + 1) [0, c + 1] := by
      change List.map _ _ = _
      simp [expand]
    exact (congrArg (pullSeq θ) e).trans ((hbound [0, c + 1] θ θ' (by simp)
      fun x hx ↦ hv x (by simpa using hx)).trans (congrArg (pullSeq θ') e).symm)

end CobordismProgram.Chains

end
