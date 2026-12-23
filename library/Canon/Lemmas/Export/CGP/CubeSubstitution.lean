/-
Linearity of the renormalised invariant in the part of closed diagrams inside a cube.
-/
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonDiagram.ClosureTrace
import Canon.Lemmas.Export.CGP.DeformableCube
import Canon.RibbonDiagram.Renormalized

/-!
# The renormalised invariant is linear in a cube

Let closed diagrams agree outside a cube and have inside it parts that deform into the drawings of
expressions `D i`, and
let an end of these expressions have a colour in the ideal of a trace `t`. Then every expression
that presents one of the diagrams has a renormalised value, and a combination of these values
vanishes as soon as the same combination of the evaluations of the `D i` does.

The surroundings of the part are one row beside it, so the diagram can be cut along that row and
the ends of the part, and the cut value is linear in the part.

## Main results

* `Export.exists_isRenormalizedValue_comp_of_adm`: the value of a composite cut at its middle row.
* `Export.exists_isRenormalizedValue_of_isCubePicture`: presentations have values.
* `Export.sum_mul_eq_zero_of_isRenormalizedValue`: substitution in the cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

noncomputable section

universe w v u

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] in
/-- A row is admissible when one of its entries has a colour in the class. -/
theorem adm_iff_exists_mem_ends :
    ∀ X : FreeMonoidalCategory (C × Bool), Adm I X ↔ ∃ e ∈ ends X, I e.1
  | .of _ => by simp [Adm, ends]
  | .unit => by simp [Adm, ends]
  | .tensor X Y => by
    simp only [Adm, ends, adm_iff_exists_mem_ends X, adm_iff_exists_mem_ends Y, List.mem_append,
      or_and_right, exists_or]

/-- The isotopic expressions have the same renormalised values. -/
theorem isRenormalizedValue_of_isotopic
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsotopicB L L') {x : k} (hx : IsRenormalizedValue θ I t L x) :
    IsRenormalizedValue θ I t L' x := by
  obtain ⟨ht, V, hV, T, hT, e⟩ := hx
  exact ⟨ht, V, hV, T, hT.trans h, e⟩

/-- A composite through an admissible row has a renormalised value, and each of its values is
the trace of the two halves composed the other way round. -/
theorem exists_isRenormalizedValue_comp_of_adm (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t) {W : FreeMonoidalCategory (C × Bool)} (hW : Adm I W)
    (A : RibbonDiagramB C FreeMonoidalCategory.unit W)
    (M : RibbonDiagramB C W FreeMonoidalCategory.unit) :
    (∃ x, IsRenormalizedValue θ I t (A.comp M) x) ∧
      ∀ x, IsRenormalizedValue θ I t (A.comp M) x →
        x = t ⟨obj W, mem_obj_of_adm ht.2.1 hW⟩ (eval θ M ≫ eval θ A) := by
  constructor
  · obtain ⟨V, hV, T, hT⟩ := exists_closure_isotopic_of_hasAdm (I := I) (A.comp M)
      (Or.inl (hasAdm_of_adm_cod A hW))
    exact ⟨_, ht, V, hV, T, hT, rfl⟩
  · rintro x ⟨-, V, hV, T, hT, rfl⟩
    obtain ⟨φ, hφ, e⟩ := exists_mem_marks_closure ht ⟨V, hV⟩ T
    have h₁ : Fac.ofCod (mem_obj_of_adm ht.2.1 hW) (eval θ (RibbonDiagramB.id W)) ∈
        marks θ ht.2.1 (RibbonDiagramB.id W) :=
      Or.inr ⟨hW, _, rfl⟩
    have h₂ : ((Fac.ofCod (mem_obj_of_adm ht.2.1 hW) (eval θ (RibbonDiagramB.id W))).precomp
        (eval θ A)).postcomp (eval θ M) ∈
        marks θ ht.2.1 ((A.comp (RibbonDiagramB.id W)).comp M) :=
      Or.inl ⟨_, Or.inr ⟨_, h₁, rfl⟩, rfl⟩
    have h := equiv_of_isotopic hθ
      (hT.trans (IsotopicB.comp (IsotopicB.comp_id A) (IsotopicB.refl M)).symm) φ hφ _ h₂
    refine e.symm.trans ((h.val_eq ht _).trans
      (congrArg (t ⟨obj W, mem_obj_of_adm ht.2.1 hW⟩) ?_))
    simp only [Fac.postcomp, Fac.precomp, Fac.ofCod, eval_id]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Cut values are linear in a part beside which the surroundings are fixed. -/
theorem sum_mul_eq_zero_of_comp (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t) {X Y Z : FreeMonoidalCategory (C × Bool)}
    (hP : Adm I X ∨ Adm I Y) (A : RibbonDiagramB C FreeMonoidalCategory.unit (Z.tensor X))
    (B : RibbonDiagramB C (Z.tensor Y) FreeMonoidalCategory.unit) {n : ℕ}
    (D : Fin n → RibbonDiagramB C X Y) (a x : Fin n → k)
    (hx : ∀ i, IsRenormalizedValue θ I t
      (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B)) (x i))
    (hsum : ∑ i, a i • eval θ (D i) = 0) : ∑ i, a i * x i = 0 := by
  have hlin : ∀ {P Q : C} (f : P ⟶ obj Z ⊗ obj X) (g : obj Z ⊗ obj Y ⟶ Q),
      ∑ i, a i • (f ≫ obj Z ◁ eval θ (D i) ≫ g) = 0 := by
    intro P Q f g
    let φ : (obj X ⟶ obj Y) →ₗ[k] (P ⟶ Q) :=
      { toFun := fun h => f ≫ obj Z ◁ h ≫ g
        map_add' := fun h h' => by simp
        map_smul' := fun c h => by simp }
    calc ∑ i, a i • (f ≫ obj Z ◁ eval θ (D i) ≫ g) = φ (∑ i, a i • eval θ (D i)) := by
          simp only [map_sum, map_smul]
          rfl
      _ = 0 := by rw [hsum, map_zero]
  have hev : ∀ i, eval θ ((RibbonDiagramB.id Z).tensor (D i)) = obj Z ◁ eval θ (D i) := fun i =>
    (eval_tensor θ _ _).trans (by rw [eval_id]; exact id_tensorHom _ _)
  rcases hP with hX | hY
  · have hW : Adm I (Z.tensor X) := Or.inr hX
    have hval : ∀ i, x i = t ⟨_, mem_obj_of_adm ht.2.1 hW⟩
        (obj Z ◁ eval θ (D i) ≫ eval θ B ≫ eval θ A) := fun i => by
      rw [(exists_isRenormalizedValue_comp_of_adm hθ ht hW A _).2 _ (hx i), eval_comp, hev]
      exact congrArg _ (Category.assoc _ _ _)
    simp only [hval, ← smul_eq_mul, ← map_smul, ← map_sum]
    have e := hlin (𝟙 _) (eval θ B ≫ eval θ A)
    simp only [Category.id_comp] at e
    exact (congrArg _ e).trans (map_zero _)
  · have hW : Adm I (Z.tensor Y) := Or.inr hY
    have hval : ∀ i, x i = t ⟨_, mem_obj_of_adm ht.2.1 hW⟩
        ((eval θ B ≫ eval θ A) ≫ obj Z ◁ eval θ (D i) ≫ 𝟙 _) := fun i => by
      rw [(exists_isRenormalizedValue_comp_of_adm hθ ht hW
        (A.comp ((RibbonDiagramB.id Z).tensor (D i))) B).2 _
        (isRenormalizedValue_of_isotopic (IsotopicB.assoc _ _ _).symm (hx i)), eval_comp, hev]
      refine congrArg _ ?_
      erw [Category.comp_id, Category.assoc]
      rfl
    simp only [hval, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact (congrArg _ (hlin _ _)).trans (map_zero _)

variable {X Y : FreeMonoidalCategory (C × Bool)} {n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
  {T : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {D : Fin n → RibbonDiagramB C X Y} {E : Fin n → Diagram (boundary X) (boundary Y)}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- An expression that presents a diagram with an admissible end in a cube has an admissible
row. -/
theorem hasAdm_of_isCubePicture (hθ : TensorCat.IsRibbon θ) (hP : Adm I X ∨ Adm I Y)
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (i : Fin n) {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : (T i).IsPresentedBy G) : HasAdm I G := by
  classical
  have e := sum_mul_eq_zero_of_deformable_parts hθ (k := ℤ)
    (fun E => if HasAdm I E then 0 else 1)
    (fun A B hAB => by simp only [hasAdm_iff_of_isotopic hAB]) (n := 1) (fun _ => T i)
    (fun _ => D i) (fun _ => E i) (fun _ => hE i)
    ⟨h.cube, fun _ => h.inside_eq i, fun _ _ => rfl⟩ (fun _ => G) (fun _ => hG) (fun _ => 1)
    (fun Z A B => by
      have hadm : HasAdm I (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B)) :=
        hP.elim (fun hX => Or.inl (hasAdm_of_adm_cod A (Or.inr hX)))
          (fun hY => Or.inr (Or.inr (hasAdm_of_adm_dom B (Or.inr hY))))
      simp [hadm])
  by_contra hG'
  simp [hG'] at e

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An expression that presents a diagram with an admissible end in a cube has a renormalised
value. -/
theorem exists_isRenormalizedValue_of_isCubePicture (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t) (hP : Adm I X ∨ Adm I Y)
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (i : Fin n) {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : (T i).IsPresentedBy G) : ∃ x, IsRenormalizedValue θ I t G x := by
  obtain ⟨V, hV, S, hS⟩ :=
    exists_closure_isotopic_of_hasAdm G (hasAdm_of_isCubePicture (I := I) hθ hP hE h i hG)
  exact ⟨_, ht, V, hV, S, hS, rfl⟩

/-- **Substitution in a cube for the renormalised invariant.** -/
theorem sum_mul_eq_zero_of_isRenormalizedValue (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ I t) (hP : Adm I X ∨ Adm I Y)
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    {G : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : ∀ i, (T i).IsPresentedBy (G i)) (a x : Fin n → k)
    (hx : ∀ i, IsRenormalizedValue θ I t (G i) (x i))
    (hsum : ∑ i, a i • eval θ (D i) = 0) : ∑ i, a i * x i = 0 := by
  classical
  let v : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit → k := fun L =>
    if hL : ∃ y, IsRenormalizedValue θ I t L y then hL.choose else 0
  have huniq : ∀ {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
      {y : k}, IsRenormalizedValue θ I t L y → v L = y := fun {L y} hy => by
    have hL : ∃ y, IsRenormalizedValue θ I t L y := ⟨y, hy⟩
    simp only [v, dif_pos hL]
    obtain ⟨-, V, hV, S, hS, e⟩ := hL.choose_spec
    obtain ⟨φ, hφ, e'⟩ := exists_mem_marks_closure ht ⟨V, hV⟩ S
    obtain ⟨-, V', hV', S', hS', e''⟩ := hy
    obtain ⟨ψ, hψ, f⟩ := exists_mem_marks_closure ht ⟨V', hV'⟩ S'
    rw [← e, ← e'', ← e', ← f]
    exact (equiv_of_isotopic hθ (hS.trans hS'.symm) φ hφ ψ hψ).val_eq ht _
  have hv : ∀ A B, IsotopicB A B → v A = v B := fun A B hAB => by
    by_cases hA : ∃ y, IsRenormalizedValue θ I t A y
    · obtain ⟨y, hy⟩ := hA
      rw [huniq hy, huniq (isRenormalizedValue_of_isotopic hAB hy)]
    · have hB : ¬ ∃ y, IsRenormalizedValue θ I t B y :=
        fun ⟨y, hy⟩ => hA ⟨y, isRenormalizedValue_of_isotopic hAB.symm hy⟩
      simp only [v, dif_neg hA, dif_neg hB]
  simp only [← huniq (hx _)]
  refine sum_mul_eq_zero_of_deformable_parts hθ v hv T D E hE h G hG a fun Z A B => ?_
  refine sum_mul_eq_zero_of_comp hθ ht hP A B D a _ (fun i => ?_) hsum
  obtain ⟨V, hV, S, hS⟩ := exists_closure_isotopic_of_hasAdm (I := I)
    (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B))
    (hP.elim (fun hX => Or.inl (hasAdm_of_adm_cod A (Or.inr hX)))
      fun hY => Or.inr (Or.inr (hasAdm_of_adm_dom B (Or.inr hY))))
  have hy : IsRenormalizedValue θ I t _ (t ⟨V, hV⟩ (eval θ S)) := ⟨ht, V, hV, S, hS, rfl⟩
  rw [huniq hy]
  exact hy

end Export

end
