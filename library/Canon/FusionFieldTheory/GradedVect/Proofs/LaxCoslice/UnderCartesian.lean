import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Undercategory

/-!
# The décalage at the unit is cartesian

A simplex of the décalage of bidegree `(a, q)` is, up to homotopy, one of bidegree `(0, q)`
followed by a row of `a` arrows: the rows off the first column are degenerate in the second
direction, and the cells of a target compose in the first one. Hence the décalage is cartesian.

## Main results

* `FusionFieldTheory.Codiagonal.isHomotopyPullback_decalageProj`
* `FusionFieldTheory.Codiagonal.isCartesian_decalage`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget vertexIndex)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- Multiplying with a fixed Kan complex gives a homotopy pullback over the first factor. -/
theorem isHomotopyPullback_tensorHom_fst {A B E E' : SSet.{0}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex E'] (α : A ⟶ B) (γ : E ⟶ E') [IsIso γ] :
    IsHomotopyPullback (α ⊗ₘ γ) (fst A E) (fst B E') α := by
  have := kanComplex_tensor B E'
  have : Fibration (fst B E') := fibration_fst B E'
  refine isHomotopyPullback_of_isPullback_of_fibration_left ⟨⟨tensorHom_fst α γ⟩,
    ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ lift s.snd (s.fst ≫ snd B E' ≫ inv γ)) ?_ ?_ ?_⟩⟩
  · intro s
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc]
      exact s.condition.symm
    · simp
  · exact fun s ↦ lift_fst _ _
  · intro s m h₁ h₂
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [h₂]) ?_
    simp [← h₁]

/-- Maps of homotopy fibre products commute when their three components do. -/
theorem hoPullback_map_square {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₀ Y₀ Z₀ : SSet.{0}} {f : X ⟶ Z}
    {g : Y ⟶ Z} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f₀ : X₀ ⟶ Z₀}
    {g₀ : Y₀ ⟶ Z₀} {p₁ : X ⟶ X₁} {q₁ : Y ⟶ Y₁} {r₁ : Z ⟶ Z₁} {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀}
    {c₁ : Z₁ ⟶ Z₀} {p₂ : X ⟶ X₂} {q₂ : Y ⟶ Y₂} {r₂ : Z ⟶ Z₂} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀}
    {c₂ : Z₂ ⟶ Z₀} (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁) (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀)
    (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀) (hp₂ : f ≫ r₂ = p₂ ≫ f₂) (hq₂ : g ≫ r₂ = q₂ ≫ g₂)
    (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀) (wX : p₁ ≫ a₁ = p₂ ≫ a₂)
    (wY : q₁ ≫ b₁ = q₂ ≫ b₂) (wZ : r₁ ≫ c₁ = r₂ ≫ c₂) :
    hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂ := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ wX wY wZ

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsTarget C) (r : ℕ)

/-- The maps of the cells at moved indices at one label. -/
theorem cellsAt_map_vertexIndex (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    {q q' : Fin 2 → SimplexCategory} (v : q ⟶ q') :
    (cellsAt C K).map (vertexIndex r v) = (C.obj (r : SegalGamma)).map (K.map v).op := by
  change (C.map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

include hC in
/-- A rectangle of cells with a first vertex adjoined is its first column followed by the
rectangle. -/
theorem isHomotopyPullback_shiftLevels (q : Fin 2 → SimplexCategory) :
    IsHomotopyPullback
      ((cellsAt C shiftLevels).map (vertexIndex r (vertexHom (colVertices q))))
      ((cellsMap C shiftTail).app (Index.mk r q))
      ((cellsMap C shiftTail).app (Index.mk r (colIndex q)))
      ((cellsAt C (𝟭 _)).map (vertexIndex r (vertexHom (colVertices q)))) := by
  let X := C.obj (r : SegalGamma)
  let P : SimplexCategory ⥤ (Fin 2 → SimplexCategory) := sliceFunctor 0 q
  let n := (q 0).len
  have h := (hC.segal r 0 q).isHomotopyPullback_segal (m := 1) (n := n) (N := n + 1) (by omega)
  let ιW : P.obj ⦋n + 1⦌ ⟶ shiftLevels.obj q := fun
    | 0 => 𝟙 _
    | 1 => 𝟙 _
  let ιX : P.obj ⦋1⦌ ⟶ shiftLevels.obj (colIndex q) := fun
    | 0 => 𝟙 _
    | 1 => 𝟙 _
  let ιY : P.obj ⦋n⦌ ⟶ q := fun
    | 0 => 𝟙 _
    | 1 => 𝟙 _
  let ιZ : P.obj ⦋0⦌ ⟶ colIndex q := fun
    | 0 => 𝟙 _
    | 1 => 𝟙 _
  have hι : ∀ {a b : Fin 2 → SimplexCategory} (ι : a ⟶ b), IsIso (ι 0) → IsIso (ι 1) →
      IsWeakEquivalence (X.map ι.op) := fun ι h₀ h₁ ↦ by
    have : IsIso ι := (isIso_pi_iff _).2 fun i ↦ by fin_cases i <;> assumption
    exact @isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso X ι.op)
  have comp : ∀ {a b b' c : Fin 2 → SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b')
      (g' : b' ⟶ c), f ≫ g = f' ≫ g' → X.map g.op ≫ X.map f.op = X.map g'.op ≫ X.map f'.op :=
    fun f g f' g' e ↦ by rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, e]
  simp only [cellsAt_map_vertexIndex]
  change IsHomotopyPullback (X.map (shiftLevels.map (vertexHom (colVertices q))).op)
    ((cellsMap C shiftTail).app (Index.mk r q))
    ((cellsMap C shiftTail).app (Index.mk r (colIndex q)))
    (X.map ((𝟭 (Fin 2 → SimplexCategory)).map (vertexHom (colVertices q))).op)
  have htail : ∀ x : Fin 2 → SimplexCategory,
      (cellsMap C shiftTail).app (Index.mk r x) = X.map (shiftTail.app x).op := fun x ↦ by
    change (C.map (𝟙 _)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  simp only [htail]
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (hι ιW (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _))))
    (hι ιX (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _))))
    (hι ιY (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _))))
    (hι ιZ (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _))))
    (comp _ _ _ _ ?_) (comp _ _ _ _ ?_) (comp _ _ _ _ ?_)
    (comp _ _ _ _ ?_) (comp _ _ _ _ ?_) h.w).2 h
  all_goals funext i; fin_cases i
  all_goals refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  all_goals first
    | rfl
    | (obtain ⟨_ | _ | _, hx⟩ := x
       · rfl
       · rfl
       · exact absurd hx (Nat.not_lt.2 (Nat.le_add_left 2 _)))
    | (obtain ⟨_ | _, hx⟩ := x
       · rfl
       · exact absurd hx (Nat.not_lt.2 (Nat.le_add_left 1 _)))

include hC in
/-- The décalage at `(a, q)` is the one at `(0, q)` followed by a row. -/
theorem isHomotopyPullback_decalageProj (q : Fin 2 → SimplexCategory) :
    IsHomotopyPullback
      ((hoPullbackFunctor (decalageLeg C) (unitLeg C)).map
        (vertexIndex r (vertexHom (colVertices q))))
      ((decalageProjDiagram C).app (Index.mk r q))
      ((decalageProjDiagram C).app (Index.mk r (colIndex q)))
      ((cellsAt C rowLevels).map (vertexIndex r (vertexHom (colVertices q)))) := by
  let u := vertexIndex r (vertexHom (colVertices q))
  let d := Index.mk r q
  let d' := Index.mk r (colIndex q)
  have hK := fun K x ↦ kanComplex_cellsAt hC K x
  have := hK shiftLevels d; have := hK (𝟭 _) d; have := hK colLevels d; have := hK rowLevels d
  have := hK shiftLevels d'; have := hK (𝟭 _) d'; have := hK colLevels d'
  have := hK rowLevels d'
  let E := (C.obj (0 : ℕ)).obj (op pointIndex)
  have : SSet.KanComplex E := hC.kan ((0 : ℕ), op pointIndex)
  have := kanComplex_tensor ((cellsAt C rowLevels).obj d) E
  have := kanComplex_tensor ((cellsAt C (𝟭 _)).obj d) ((cellsAt C colLevels).obj d)
  have := kanComplex_tensor ((cellsAt C rowLevels).obj d') E
  have := kanComplex_tensor ((cellsAt C (𝟭 _)).obj d') ((cellsAt C colLevels).obj d')
  have := kanComplex_decalageDiagram hC d
  have := kanComplex_decalageDiagram hC d'
  have hγ : IsIso ((cellsAt C colLevels).map u) := by
    rw [cellsAt_map_vertexIndex]
    have : IsIso (colLevels.map (vertexHom (colVertices q))) := by
      refine (isIso_pi_iff _).2 fun j ↦ ?_
      fin_cases j
      · exact inferInstanceAs (IsIso (𝟙 _))
      · exact inferInstanceAs (IsIso (𝟙 _))
    exact Functor.map_isIso _ _
  have hl : ∀ x, (decalageLeg C).app x ≫ fst ((cellsAt C (𝟭 _)).obj x)
      ((cellsAt C colLevels).obj x) =
        (cellsMap C shiftTail).app x ≫ 𝟙 ((cellsAt C (𝟭 _)).obj x) := fun x ↦
    (lift_fst ((cellsMap C shiftTail).app x) ((cellsMap C shiftHead).app x)).trans
      (Category.comp_id _).symm
  have ht : ∀ x, (unitLeg C).app x ≫ fst ((cellsAt C (𝟭 _)).obj x)
      ((cellsAt C colLevels).obj x) =
        fst ((cellsAt C rowLevels).obj x) E ≫ (cellsMap C rowCollapse).app x := fun x ↦
    tensorHom_fst ((cellsMap C rowCollapse).app x) ((unitColumn C).app x)
  let M₁ := hoPullback.map (f := (decalageLeg C).app d') (g := (unitLeg C).app d')
    (f' := 𝟙 ((cellsAt C (𝟭 _)).obj d')) (g' := (cellsMap C rowCollapse).app d')
    ((cellsMap C shiftTail).app d') (fst ((cellsAt C rowLevels).obj d') E)
    (fst ((cellsAt C (𝟭 _)).obj d') ((cellsAt C colLevels).obj d')) (hl d') (ht d')
  let M₂ := hoPullback.map (f := (decalageLeg C).app d) (g := (unitLeg C).app d)
    (f' := 𝟙 ((cellsAt C (𝟭 _)).obj d)) (g' := (cellsMap C rowCollapse).app d)
    ((cellsMap C shiftTail).app d) (fst ((cellsAt C rowLevels).obj d) E)
    (fst ((cellsAt C (𝟭 _)).obj d) ((cellsAt C colLevels).obj d)) (hl d) (ht d)
  let M₀ := hoPullback.map (f := 𝟙 ((cellsAt C (𝟭 _)).obj d))
    (g := (cellsMap C rowCollapse).app d) (f' := 𝟙 ((cellsAt C (𝟭 _)).obj d'))
    (g' := (cellsMap C rowCollapse).app d') ((cellsAt C (𝟭 _)).map u)
    ((cellsAt C rowLevels).map u) ((cellsAt C (𝟭 _)).map u)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((cellsMap C rowCollapse).naturality u).symm
  have w : (hoPullbackFunctor (decalageLeg C) (unitLeg C)).map u ≫ M₁ = M₂ ≫ M₀ :=
    hoPullback_map_square (p₁ := (cellsAt C shiftLevels).map u)
      (q₁ := (cellsAt C rowLevels).map u ⊗ₘ 𝟙 E)
      (r₁ := (cellsAt C (𝟭 _)).map u ⊗ₘ (cellsAt C colLevels).map u)
      ((decalageLeg C).naturality u).symm ((unitLeg C).naturality u).symm (hl d') (ht d') (hl d)
      (ht d) ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((cellsMap C rowCollapse).naturality u).symm ((cellsMap C shiftTail).naturality u)
      (tensorHom_fst _ _) (tensorHom_fst _ _)
  have hY := isHomotopyPullback_tensorHom_fst (E' := E) ((cellsAt C rowLevels).map u) (𝟙 E)
  have hZ := isHomotopyPullback_tensorHom_fst ((cellsAt C (𝟭 _)).map u)
    ((cellsAt C colLevels).map u)
  have := kanComplex_hoPullback (𝟙 ((cellsAt C (𝟭 _)).obj d))
    ((cellsMap C rowCollapse).app d)
  have := kanComplex_hoPullback (𝟙 ((cellsAt C (𝟭 _)).obj d'))
    ((cellsMap C rowCollapse).app d')
  have hT : ∀ x, SSet.KanComplex ((cellsAt C rowLevels ⊗ (Functor.const (Index 2)).obj E).obj x) :=
    fun x ↦ have := hK rowLevels x; kanComplex_tensor ((cellsAt C rowLevels).obj x) E
  have := hT d; have := hT d'
  have hT' : ∀ x, SSet.KanComplex ((cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj x) := fun x ↦
    have := hK (𝟭 _) x; have := hK colLevels x
    kanComplex_tensor ((cellsAt C (𝟭 _)).obj x) ((cellsAt C colLevels).obj x)
  have := hT' d; have := hT' d'
  have key : IsHomotopyPullback ((hoPullbackFunctor (decalageLeg C) (unitLeg C)).map u) M₂ M₁
      M₀ :=
    .of_isWeakEquivalence_lift w (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map
      ((decalageLeg C).naturality u).symm ((unitLeg C).naturality u).symm (hl d) (ht d) (hl d')
      (ht d') ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((cellsMap C rowCollapse).naturality u).symm
      (isHomotopyPullback_shiftLevels hC r q).isWeakEquivalence_lift
      hY.isWeakEquivalence_lift hZ.isWeakEquivalence_lift w)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 ((cellsAt C (𝟭 _)).obj d))
      ((cellsMap C rowCollapse).app d))
    (isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 ((cellsAt C (𝟭 _)).obj d'))
      ((cellsMap C rowCollapse).app d')) ?_ ?_ ?_ ?_ w ?_).1 key
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (hoPullback.map_snd _ _ _ _ _).trans (Category.id_comp _).symm
  · exact (hoPullback.map_snd _ _ _ _ _).trans (Category.id_comp _).symm
  · exact hoPullback.map_snd _ _ _ _ _
  · exact ((decalageProjDiagram C).naturality u)

include hC in
/-- The décalage at the unit is cartesian. -/
theorem isCartesian_decalage : IsCartesian (decalage C) := by
  intro r q
  simp only [CobordismLow.Local.uncurry_map_vertexIndex]
  have hD : ∀ {a b : Fin 2 → SimplexCategory} (v : a ⟶ b),
      ((decalage C).obj (r : SegalGamma)).map v.op =
        (hoPullbackFunctor (decalageLeg C) (unitLeg C)).map (vertexIndex r v) :=
    fun _ ↦ rfl
  simp only [hD]
  have hrow : IsIso ((cellsAt C rowLevels).map (vertexIndex r (vertexHom (rowVertices q)))) := by
    rw [cellsAt_map_vertexIndex]
    have : IsIso (rowLevels.map (vertexHom (rowVertices q))) := by
      refine (isIso_pi_iff _).2 fun j ↦ ?_
      fin_cases j
      · exact inferInstanceAs (IsIso (𝟙 _))
      · exact inferInstanceAs (IsIso (𝟙 _))
    exact Functor.map_isIso _ _
  have hpt : IsIso
      ((cellsAt C rowLevels).map (vertexIndex r (vertexHom (pointColVertices q)))) := by
    rw [cellsAt_map_vertexIndex]
    have : IsIso (rowLevels.map (vertexHom (pointColVertices q))) := by
      refine (isIso_pi_iff _).2 fun j ↦ ?_
      fin_cases j
      · refine ⟨𝟙 _, ?_, ?_⟩ <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
      · exact inferInstanceAs (IsIso (𝟙 _))
    exact Functor.map_isIso _ _
  let D := hoPullbackFunctor (decalageLeg C) (unitLeg C)
  let ψ : D ⟶ cellsAt C rowLevels := decalageProjDiagram C
  have hK := fun K x ↦ kanComplex_cellsAt hC K x
  have hDK := fun q' ↦ kanComplex_decalageDiagram hC (Index.mk r q')
  have := hDK (colIndex q); have := hDK (rowIndex q); have := hDK pointIndex
  have := hK rowLevels (Index.mk r (rowIndex q)); have := hK rowLevels (Index.mk r pointIndex)
  have hcomm : vertexHom (pointColVertices q) ≫ vertexHom (colVertices q) =
      vertexHom (pointRowVertices q) ≫ vertexHom (rowVertices q) := by
    funext i; fin_cases i <;> rfl
  have w : D.map (vertexIndex r (vertexHom (colVertices q))) ≫
      D.map (vertexIndex r (vertexHom (pointColVertices q))) =
      D.map (vertexIndex r (vertexHom (rowVertices q))) ≫
        D.map (vertexIndex r (vertexHom (pointRowVertices q))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, CobordismLow.Local.vertexIndex_comp,
      CobordismLow.Local.vertexIndex_comp, hcomm]
  have hA := isHomotopyPullback_decalageProj hC r q
  have hB : IsHomotopyPullback (D.map (vertexIndex r (vertexHom (pointRowVertices q))))
      (ψ.app (Index.mk r (rowIndex q))) (ψ.app (Index.mk r pointIndex))
      ((cellsAt C rowLevels).map (vertexIndex r (vertexHom (pointRowVertices q)))) := by
    have e : vertexHom (colVertices (rowIndex q)) = vertexHom (pointRowVertices q) := by
      funext i
      fin_cases i
      · rfl
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
          Subsingleton.elim (α := Fin 1) _ _))
    rw [← e]
    exact isHomotopyPullback_decalageProj hC r (rowIndex q)
  refine (IsHomotopyPullback.paste_iff hB w).1 ?_
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso
      ((cellsAt C rowLevels).map (vertexIndex r (vertexHom (rowVertices q)))))
    (isWeakEquivalence_of_isIso
      ((cellsAt C rowLevels).map (vertexIndex r (vertexHom (pointColVertices q)))))
    ?_ ?_ ?_ ?_ hA.w ?_).1 hA
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (ψ.naturality _).symm.trans (Category.id_comp _).symm
  · exact (ψ.naturality _).symm.trans (Category.id_comp _).symm
  · rw [← Functor.map_comp, ← Functor.map_comp, CobordismLow.Local.vertexIndex_comp,
      CobordismLow.Local.vertexIndex_comp, hcomm]
  · rw [← Category.assoc, w, Category.assoc, Category.assoc]
    exact congrArg (D.map _ ≫ ·) (ψ.naturality _)

end FusionFieldTheory.Codiagonal
