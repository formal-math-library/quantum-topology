/-
Linearity of the renormalised invariant in a cube, for an admissible colour anywhere.
-/
import Canon.Lemmas.Export.CGP.CubeSubstitution

/-!
# Substitution in a cube for graphs admissible outside it

Closed diagrams agree outside a cube and show in it parts that deform into expressions none of
which has an admissible row unless an end has. Then the diagrams are admissible together, and
their renormalised values satisfy the relations of the evaluations, wherever the admissible edge
lies: the value of a composite is linear in each factor beside the one that is cut.

## Main results

* `Export.hasAdm_iff_of_parts`: the diagrams are admissible together.
* `Export.sum_mul_eq_zero_of_parts`: their values satisfy the relations of the parts.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

noncomputable section

universe w v u

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {X Y Z : FreeMonoidalCategory (C × Bool)} {n : ℕ}

omit [Preadditive C] [BraidedCategory C] in
/-- A composite through a part without admissible rows of its own is admissible as soon as one
of the surrounding halves is, and conversely. -/
theorem hasAdm_part_iff (A : RibbonDiagramB C FreeMonoidalCategory.unit (Z.tensor X))
    (B : RibbonDiagramB C (Z.tensor Y) FreeMonoidalCategory.unit) {D : RibbonDiagramB C X Y}
    (hD : HasAdm I D → Adm I X ∨ Adm I Y) :
    HasAdm I (A.comp (((RibbonDiagramB.id Z).tensor D).comp B)) ↔ HasAdm I A ∨ HasAdm I B := by
  simp only [hasAdm_comp, hasAdm_tensor, hasAdm_id, or_self]
  constructor
  · rintro (h | (h | h) | h)
    · exact .inl h
    · exact .inl (hasAdm_of_adm_cod A (.inl h))
    · exact (hD h).elim (fun h => .inl (hasAdm_of_adm_cod A (.inr h)))
        fun h => .inr (hasAdm_of_adm_dom B (.inr h))
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inr h)

/-- A renormalised value is the value of the trace on every marked evaluation. -/
theorem eq_val_of_mem_marks (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (hx : IsRenormalizedValue θ I t L x) {φ} (hφ : φ ∈ marks θ ht.2.1 L) :
    x = Fac.val t φ (𝟙 (𝟙_ C)) := by
  obtain ⟨-, V, hV, S, hS, rfl⟩ := hx
  obtain ⟨ψ, hψ, e⟩ := exists_mem_marks_closure ht ⟨V, hV⟩ S
  exact e.symm.trans ((equiv_of_isotopic hθ hS ψ hψ φ hφ).val_eq ht _)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Values of composites are linear in a part, whichever of the surroundings is admissible. -/
theorem sum_mul_eq_zero_of_comp_of_hasAdm (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t)
    (A : RibbonDiagramB C FreeMonoidalCategory.unit (Z.tensor X))
    (B : RibbonDiagramB C (Z.tensor Y) FreeMonoidalCategory.unit)
    (hP : HasAdm I A ∨ HasAdm I B) (D : Fin n → RibbonDiagramB C X Y) (a x : Fin n → k)
    (hx : ∀ i, IsRenormalizedValue θ I t
      (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B)) (x i))
    (hsum : ∑ i, a i • eval θ (D i) = 0) : ∑ i, a i * x i = 0 := by
  have hev : ∀ i, eval θ ((RibbonDiagramB.id Z).tensor (D i)) = obj Z ◁ eval θ (D i) := fun i =>
    (eval_tensor θ _ _).trans (by rw [eval_id]; exact id_tensorHom _ _)
  have hlin : ∀ {P : C} (hP : I P) (f : P ⟶ obj Z ⊗ obj X) (g : obj Z ⊗ obj Y ⟶ P),
      ∑ i, a i * t ⟨P, hP⟩ (f ≫ obj Z ◁ eval θ (D i) ≫ g) = 0 := by
    intro P hP f g
    let ψ : (obj X ⟶ obj Y) →ₗ[k] (P ⟶ P) :=
      { toFun := fun h => f ≫ obj Z ◁ h ≫ g
        map_add' := fun h h' => by simp
        map_smul' := fun c h => by simp }
    let φ : (obj X ⟶ obj Y) →ₗ[k] k := (t ⟨P, hP⟩).comp ψ
    calc ∑ i, a i * t ⟨P, hP⟩ (f ≫ obj Z ◁ eval θ (D i) ≫ g) =
          φ (∑ i, a i • eval θ (D i)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          rfl
      _ = 0 := by rw [hsum, map_zero]
  rcases hP with hA | hB
  · obtain ⟨φ, hφ⟩ := (marks_nonempty_iff (θ := θ) (hI := ht.2.1) A).2 hA
    refine (Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_).trans
      (hlin φ.mem φ.proj (eval θ B ≫ φ.inc))
    rw [eq_val_of_mem_marks hθ ht (hx i) ((mem_marks_comp θ ht.2.1 A _ _).2 (.inl ⟨φ, hφ, rfl⟩))]
    simp only [Fac.val, Fac.postcomp, eval_comp, hev]
    refine congrArg (t ⟨φ.mid, φ.mem⟩) ?_
    erw [Category.id_comp, Category.assoc, Category.assoc]
    rfl
  · obtain ⟨φ, hφ⟩ := (marks_nonempty_iff (θ := θ) (hI := ht.2.1) B).2 hB
    refine (Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_).trans
      (hlin φ.mem (φ.proj ≫ eval θ A) φ.inc)
    rw [eq_val_of_mem_marks hθ ht (hx i) ((mem_marks_comp θ ht.2.1 A _ _).2 (.inr ⟨_,
      (mem_marks_comp θ ht.2.1 _ B _).2 (.inr ⟨φ, hφ, rfl⟩), rfl⟩))]
    simp only [Fac.val, Fac.precomp, hev]
    refine congrArg (t ⟨φ.mid, φ.mem⟩) ?_
    erw [Category.id_comp, Category.assoc]
    rfl

variable {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
  {T : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {D : Fin n → RibbonDiagramB C X Y} {E : Fin n → Diagram (boundary X) (boundary Y)}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Diagrams that differ in a cube by parts without admissible rows of their own are admissible
together. -/
theorem hasAdm_iff_of_parts (hθ : TensorCat.IsRibbon θ)
    (hD : ∀ i, HasAdm I (D i) → Adm I X ∨ Adm I Y)
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    {G : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : ∀ i, (T i).IsPresentedBy (G i)) (i j : Fin n) :
    HasAdm I (G i) ↔ HasAdm I (G j) := by
  classical
  let v : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit → ℤ :=
    fun L => if HasAdm I L then 1 else 0
  have e := sum_mul_eq_zero_of_deformable_parts hθ v
    (fun A B hAB => by simp only [v, hasAdm_iff_of_isotopic hAB]) T D E hE h G hG
    (fun l => (if l = i then 1 else 0) - if l = j then 1 else 0) (fun Z A B => by
      simp [Finset.sum_sub_distrib, v, hasAdm_part_iff A B (hD _)])
  simp only [sub_mul, Finset.sum_sub_distrib, v, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at e
  by_cases h₁ : HasAdm I (G i) <;> by_cases h₂ : HasAdm I (G j) <;>
    simp_all

/-- **Substitution in a cube, wherever the diagrams are admissible.** -/
theorem sum_mul_eq_zero_of_parts (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t) (hD : ∀ i, HasAdm I (D i) → Adm I X ∨ Adm I Y)
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    {G : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : ∀ i, (T i).IsPresentedBy (G i)) (a x : Fin n → k)
    (hx : ∀ i, IsRenormalizedValue θ I t (G i) (x i))
    (hsum : ∑ i, a i • eval θ (D i) = 0) : ∑ i, a i * x i = 0 := by
  classical
  let v : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit → k := fun L =>
    if hL : HasAdm I L then Fac.val t ((marks_nonempty_iff (θ := θ) (hI := ht.2.1) L).2 hL).choose
      (𝟙 (𝟙_ C)) else 0
  have hv : ∀ A B, IsotopicB A B → v A = v B := fun A B hAB => by
    by_cases hA : HasAdm I A
    · have hB := (hasAdm_iff_of_isotopic hAB).1 hA
      simp only [v, dif_pos hA, dif_pos hB]
      exact (equiv_of_isotopic hθ hAB _
        ((marks_nonempty_iff (θ := θ) (hI := ht.2.1) A).2 hA).choose_spec _
        ((marks_nonempty_iff (θ := θ) (hI := ht.2.1) B).2 hB).choose_spec).val_eq ht _
    · simp only [v, dif_neg hA, dif_neg fun hB => hA ((hasAdm_iff_of_isotopic hAB).2 hB)]
  have hval : ∀ {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
      {y : k}, IsRenormalizedValue θ I t L y → y = v L := fun {L y} hy => by
    obtain ⟨-, V, hV, S, hS, -⟩ := id hy
    obtain ⟨ψ, hψ, -⟩ := exists_mem_marks_closure ht ⟨V, hV⟩ S
    have hL : HasAdm I L :=
      (hasAdm_iff_of_isotopic hS).1 ((marks_nonempty_iff _).1 ⟨ψ, hψ⟩)
    simp only [v, dif_pos hL]
    exact eq_val_of_mem_marks hθ ht hy ((marks_nonempty_iff (θ := θ) (hI := ht.2.1) L).2 hL).choose_spec
  simp only [hval (hx _)]
  refine sum_mul_eq_zero_of_deformable_parts hθ v hv T D E hE h G hG a fun Z A B => ?_
  by_cases hAB : HasAdm I A ∨ HasAdm I B
  · refine sum_mul_eq_zero_of_comp_of_hasAdm hθ ht A B hAB D a _ (fun i => ?_) hsum
    obtain ⟨V, hV, S, hS⟩ := exists_closure_isotopic_of_hasAdm (I := I) _
      ((hasAdm_part_iff A B (hD i)).2 hAB)
    have hy : IsRenormalizedValue θ I t _ (t ⟨V, hV⟩ (eval θ S)) := ⟨ht, V, hV, S, hS, rfl⟩
    exact hval hy ▸ hy
  · simp [v, fun i => (hasAdm_part_iff A B (hD i)).not.2 hAB]

end Export

end
