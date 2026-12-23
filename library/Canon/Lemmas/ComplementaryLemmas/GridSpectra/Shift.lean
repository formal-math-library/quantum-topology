import Canon.Lemmas.ComplementaryLemmas.GridSpectra.Loops
import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction

/-!
# The shift of spectrum objects on the grid

The last corners of the squares of spectrum objects are naturally equivalent to restriction along
the transposed translation `(a, b) ↦ (b + 1, a + 1)`, which is invertible.

## Main definitions and results

* `ComplementaryLemmas.translateSpectrum`: the translation, with `ComplementaryLemmas.isIso_translateSpectrum`.
* `ComplementaryLemmas.areNaturallyEquivalent_lastCorner`: the natural equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (pre)
open FoundationalLemmas.Spectrification

noncomputable section

namespace ComplementaryLemmas

variable {X : SSet.{u}} [Quasicategory X]

/-- The transposed translation of the grid. -/
def translatePoint (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2 + c, p.1 + c)

/-- The translation is monotone. -/
theorem translatePoint_mono (c : ℤ) : Monotone (translatePoint c) := fun _ _ h =>
  ⟨add_le_add h.2 le_rfl, add_le_add h.1 le_rfl⟩

/-- The translation of spectrum objects. -/
theorem translate_comp_mem_stabilization (c : ℤ) (F : (stabilization X : SSet.{u}) _⦋0⦌) :
    diagramVertex (gridMap (translatePoint_mono c) ≫ homOfVertex F.1) ∈
      (stabilization X).obj (op ⦋0⦌) :=
  gridMap_comp_mem_stabilization _ (fun p hp h => hp (add_right_cancel h).symm)
    (c := c) (fun k a b => Prod.ext (add_right_comm _ _ _) (add_right_comm _ _ _)) (by
      rw [diagramVertex_homOfVertex_eq]
      exact F.2)

variable (X) in
/-- The translation of spectrum objects. -/
def translateSpectrum (c : ℤ) : (stabilization X : SSet.{u}) ⟶ (stabilization X : SSet.{u}) :=
  Subcomplex.lift ((stabilization X).ι ≫ (pre (gridMap (translatePoint_mono c))).app X)
    (range_le_stabilization _ fun F => by
      have h := translate_comp_mem_stabilization c F
      rw [← SSet.pre_app_diagramVertex, diagramVertex_homOfVertex_eq] at h
      exact h)

/-- The translation is restriction along the translation of the grid. -/
theorem translateSpectrum_ι (c : ℤ) : translateSpectrum X c ≫ (stabilization X).ι =
    (stabilization X).ι ≫ (pre (gridMap.{u} (translatePoint_mono c))).app X :=
  Subcomplex.lift_ι _ _

/-- Opposite translations are inverse. -/
theorem translateSpectrum_comp {c d : ℤ} (h : c + d = 0) :
    translateSpectrum X c ≫ translateSpectrum X d = 𝟙 _ := by
  have e : gridMap.{u} (translatePoint_mono d) ≫ gridMap (translatePoint_mono c) = 𝟙 _ := by
    refine grid_hom_ext fun s l => Prod.ext ?_ ?_
    · show (s.obj l).down.1 + d + c = (s.obj l).down.1
      omega
    · show (s.obj l).down.2 + d + c = (s.obj l).down.2
      omega
  rw [← cancel_mono (stabilization X).ι, Category.assoc, translateSpectrum_ι, ← Category.assoc,
    translateSpectrum_ι, Category.assoc, ← pre_app_comp, e, MonoidalClosed.pre_id, Category.id_comp]
  exact Category.comp_id _

/-- **Translation of spectrum objects is invertible.** -/
theorem isIso_translateSpectrum (c : ℤ) : IsIso (translateSpectrum X c) :=
  ⟨translateSpectrum X (-c), translateSpectrum_comp (add_neg_cancel c),
    translateSpectrum_comp (neg_add_cancel c)⟩

/-- The translated point, then the last corner. -/
def translateCornerPoint (p : ℤ × ℤ) (t : Fin 2) : ℤ × ℤ :=
  if t = 0 then translatePoint 1 p else cornerPoint p 1 1

/-- The translated point lies below the last corner. -/
theorem translateCornerPoint_mono {p q : ℤ × ℤ} (h : p ≤ q) {t t' : Fin 2} (ht : t ≤ t') :
    translateCornerPoint p t ≤ translateCornerPoint q t' := by
  unfold translateCornerPoint
  split_ifs with h₁ h₂ h₂
  · exact translatePoint_mono 1 h
  · exact ⟨(add_le_add h.2 le_rfl).trans (le_max_right _ _),
      (add_le_add h.1 le_rfl).trans (le_max_right _ _)⟩
  · omega
  · exact cornerPoint_mono h le_rfl le_rfl

/-- On the diagonal both points agree. -/
theorem translateCornerPoint_diag {p : ℤ × ℤ} (hp : p.1 = p.2) (t : Fin 2) :
    translateCornerPoint p t = translatePoint 1 p := by
  obtain ⟨a, b⟩ := p
  obtain rfl : a = b := hp
  simp [translateCornerPoint, translatePoint, cornerPoint]

/-- Off the diagonal both points lie off the diagonal. -/
theorem translateCornerPoint_ne {p : ℤ × ℤ} (hp : p.1 ≠ p.2) (t : Fin 2) :
    (translateCornerPoint p t).1 ≠ (translateCornerPoint p t).2 := by
  unfold translateCornerPoint
  split_ifs
  · exact fun h => hp (add_right_cancel h).symm
  · exact cornerPoint_ne (Or.inl hp)

/-- The translation and the last corners. -/
def translateCorner :
    nerve (ULift.{u} (ℤ × ℤ)) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (ULift.{u} (ℤ × ℤ)) where
  app _ := ↾fun p => Monotone.functor
    (f := fun i => ULift.up (translateCornerPoint (p.1.obj i).down (stdSimplex.asOrderHom p.2 i)))
    fun _ _ h => ULift.up_le.2 (translateCornerPoint_mono (p.1.map (homOfLE h)).le
      ((stdSimplex.asOrderHom p.2).monotone h))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => gridChain_ext fun _ => rfl

/-- The family begins with the translation. -/
theorem lift_const_translateCorner_zero :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ translateCorner.{u} =
      gridMap (translatePoint_mono 1) :=
  grid_hom_ext fun _ _ => rfl

/-- The family ends with the last corners. -/
theorem lift_const_translateCorner_one :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ translateCorner.{u} =
      lift (𝟙 _) (const (unitSquareVertex 1 1)) ≫ gridCorners :=
  grid_hom_ext fun _ _ => rfl

/-- On the diagonal the family is constant. -/
theorem lift_const_translateCorner_diag {p : ℤ × ℤ} (hp : p.1 = p.2) :
    lift (const (gridVertex.{u} p)) (𝟙 _) ≫ translateCorner.{u} =
      const (gridVertex (translatePoint 1 p)) :=
  grid_hom_ext fun _ _ => translateCornerPoint_diag hp _

/-- The family consists of spectrum objects. -/
theorem translateCorner_comp_mem_stabilization (h₀ : ∃ z, IsZeroVertex X z)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) (F : (stabilization X : SSet.{u}) _⦋0⦌) :
    diagramVertex ((lift (𝟙 _) (const v) ≫ translateCorner) ≫ homOfVertex F.1) ∈
      (stabilization X).obj (op ⦋0⦌) := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = stdSimplex.obj₀Equiv.symm i :=
    ⟨_, (Equiv.symm_apply_apply _ v).symm⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [lift_const_translateCorner_zero]
    exact translate_comp_mem_stabilization 1 F
  · rw [lift_const_translateCorner_one]
    exact gridCorners_comp_mem_stabilization h₀ _ F

/-- **The last corners are naturally equivalent to the translation.** -/
theorem areNaturallyEquivalent_lastCorner (h₀ : ∃ z, IsZeroVertex X z) :
    AreNaturallyEquivalent (translateSpectrum X 1) (lift (const (unitSquareVertex 1 1)) (𝟙 _) ≫
      stabilizationFamily (gridCorners_comp_mem_stabilization h₀)) := by
  let φ := stabilizationFamily (translateCorner_comp_mem_stabilization (X := X) h₀)
  have hφ : ∀ i, (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ φ) ≫ (stabilization X).ι =
      (stabilization X).ι ≫ (pre (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫
        translateCorner)).app X := fun i => lift_const_stabilizationFamily _ _
  refine ⟨(β_ _ _).hom ≫ φ, ?_, ?_, fun F => ?_⟩
  · rw [← cancel_mono (stabilization X).ι, translateSpectrum_ι, ← lift_const_translateCorner_zero,
      ← hφ 0]
    rfl
  · rw [← cancel_mono (stabilization X).ι, lift_const_stabilizationFamily,
      ← lift_const_translateCorner_one, ← hφ 1]
    rfl
  · refine Generation.isInvertibleEdge_of_isFullInclusion (i := (stabilization X).ι)
      (SSet.isFullInclusion_fullSubcomplex _) _ (isInvertibleEdge_of_evalAt fun p => ?_)
    refine (isInvertibleEdge_iff_edge _).2 ?_
    have h : (((Edge.mk' (SSet.yonedaEquiv (lift (const F) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ φ))).map
        (stabilization X).ι).map (evalAt X p)).edge = SSet.yonedaEquiv
          ((lift (const p) (𝟙 _) ≫ translateCorner) ≫ homOfVertex F.1) := by
      rw [← stabilizationFamily_value (translateCorner_comp_mem_stabilization (X := X) h₀)]
      rfl
    rw [h]
    by_cases hp : ((p : ComposableArrows _ 0).obj 0).down.1 =
        ((p : ComposableArrows _ 0).obj 0).down.2
    · rw [eq_gridVertex p, lift_const_translateCorner_diag hp, const_comp]
      exact isInvertibleEdge_const _
    · have h' : ∀ i : Fin 2, IsZeroVertex X (((lift (const p) (𝟙 _) ≫ translateCorner) ≫
          homOfVertex F.1).app _ (stdSimplex.obj₀Equiv.symm i)) := fun i =>
        (congrArg (fun x => IsZeroVertex X ((homOfVertex F.1).app _ x)) (eq_gridVertex _)).mpr
          (isZeroVertex_value h₀ F (translateCornerPoint_ne hp i))
      exact isInvertibleEdge_of_isZeroVertex _ (h' 0) (h' 1)

end ComplementaryLemmas
