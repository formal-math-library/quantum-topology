/-
Composites of a tensored 2-morphism with a 2-morphism below it, and their traces.
-/
import Canon.Lemmas.DouglasReutter.Pentagon.ShortSide

/-!
# A stage of the long side of the pentagon

For a 1-morphism `r : X ⟶ Y` and 1-morphisms `A : X ⟶ O`, `t : O □ Q ⟶ Z`, `C : Y □ Q ⟶ Z` a
2-morphism `x : A ⟶ r ≫ g`, tensored with `Q`, and a 2-morphism `y : (g □ Q) ≫ t ⟶ C` compose
to a 2-morphism `(A □ Q) ≫ t ⟶ (r □ Q) ≫ C`.  These composites, over the simple 1-morphisms
`g`, span, and they pair with the composites in the opposite direction to the product of the
pairings of their halves divided by the dimension of `g`.

## Main results

* `DouglasReutter.mem_span_stagePos`: the composites span.
* `DouglasReutter.backTrace_stagePos_comp_stageNeg_eq_zero`,
  `DouglasReutter.dim_mul_backTrace_stagePos_comp_stageNeg`: the pairing of the two directions.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {X Y O Q Z : B} {r : X ⟶ Y} {A : X ⟶ O} {t : M.tensorObj O Q ⟶ Z} {C : M.tensorObj Y Q ⟶ Z}

/-- The middle 1-morphism of a stage. -/
theorem stage_eq (M : SemistrictMonoidal B) (r : X ⟶ Y) (g : Y ⟶ O)
    (t : M.tensorObj O Q ⟶ Z) :
    (M.tensorRight Q).obj (r ≫ g) ≫ t =
      (M.tensorRight Q).obj r ≫ (M.tensorRight Q).obj g ≫ t := by
  rw [M.tensorRight_comp, Category.assoc]

/-- The composite of a tensored 2-morphism and a 2-morphism below it. -/
abbrev stagePos {g : Y ⟶ O} (x : A ⟶ r ≫ g) (y : (M.tensorRight Q).obj g ≫ t ⟶ C) :
    (M.tensorRight Q).obj A ≫ t ⟶ (M.tensorRight Q).obj r ≫ C :=
  (M.tensorRight Q).map x ▷ t ≫ eqToHom (stage_eq M r g t) ≫ (M.tensorRight Q).obj r ◁ y

/-- The composite in the opposite direction. -/
abbrev stageNeg {g : Y ⟶ O} (x : r ≫ g ⟶ A) (y : C ⟶ (M.tensorRight Q).obj g ≫ t) :
    (M.tensorRight Q).obj r ≫ C ⟶ (M.tensorRight Q).obj A ≫ t :=
  (M.tensorRight Q).obj r ◁ y ≫ eqToHom (stage_eq M r g t).symm ≫ (M.tensorRight Q).map x ▷ t

/-- A 2-morphism of the middle 1-morphism passes from one half to the other. -/
theorem stagePos_comp_middle {g g' : Y ⟶ O} (x : A ⟶ r ≫ g) (u : g ⟶ g')
    (y : (M.tensorRight Q).obj g' ≫ t ⟶ C) :
    stagePos (x ≫ r ◁ u) y = stagePos x ((M.tensorRight Q).map u ▷ t ≫ y) := by
  simp [stagePos, M.tensorRight_whiskerLeft, Strict.associator_eqToIso]

variable {P : M.PlanarPivotal}

/-- The loop of `r □ Q` around a tensored 2-morphism is the tensored loop of `r`. -/
theorem partialLoop_tensorRight_whiskerRight {g g' : Y ⟶ O} (u : r ≫ g ⟶ r ≫ g') :
    partialLoop (P.unitL ((M.tensorRight Q).obj r)) (P.adj ((M.tensorRight Q).obj r)).counit
        (eqToHom (stage_eq M r g t).symm ≫ (M.tensorRight Q).map u ▷ t ≫
          eqToHom (stage_eq M r g' t)) =
      (M.tensorRight Q).map (partialLoop (P.unitL r) (P.adj r).counit u) ▷ t := by
  have hU : P.unitL ((M.tensorRight Q).obj r) = P.loopUnit r Q ≫
      eqToHom (congrArg (· ≫ (M.tensorRight Q).obj r) (P.dual_tensorRight Q r).symm) := by
    simp [PlanarPivotal.loopUnit, PlanarPivotal.unitL_tensorRight]
  have hC : (P.adj ((M.tensorRight Q).obj r)).counit =
      eqToHom (congrArg (· ≫ (M.tensorRight Q).obj r) (P.dual_tensorRight Q r).symm.symm) ≫
        P.loopCounit r Q := by
    simp [PlanarPivotal.loopCounit, PlanarPivotal.counit_tensorRight']
  rw [hU, hC, partialLoop_congr (P.dual_tensorRight Q r).symm]
  simp [partialLoop, bicategoricalComp, PlanarPivotal.loopUnit, PlanarPivotal.loopCounit,
    M.tensorRight_whiskerLeft, M.tensorRight_whiskerRight, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, eqToHom_map]

/-- The trace of a composite of the two directions is that of the loop of the first half and the
composite of the second. -/
theorem backTrace_stagePos_comp_stageNeg (S : Pivotal P) {g g' : Y ⟶ O} (x : A ⟶ r ≫ g)
    (y : (M.tensorRight Q).obj g ≫ t ⟶ C) (x' : r ≫ g' ⟶ A)
    (y' : C ⟶ (M.tensorRight Q).obj g' ≫ t) :
    S.backTrace (stagePos x y ≫ stageNeg x' y') =
      S.backTrace ((M.tensorRight Q).map
          (partialLoop (P.unitL r) (P.adj r).counit (x' ≫ x)) ▷ t ≫ y ≫ y') := by
  rw [← partialLoop_tensorRight_whiskerRight, ← partialLoop_comp_whiskerLeft,
    ← S.backTrace_rightTrace (partialLoop _ _ _),
    ← P.toPlanarPivotal.rightTrace_eq_rightTrace_partialLoop, S.backTrace_rightTrace,
    S.backTrace_comp_comm]
  simp only [stagePos, stageNeg, Category.assoc]
  rw [S.backTrace_comp_comm]
  simp only [Category.assoc, Functor.map_comp, comp_whiskerRight, whiskerLeft_comp]

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

include h in
/-- The composite of a stage is bilinear. -/
theorem exists_stagePos₂ (g : Y ⟶ O) :
    ∃ L : (A ⟶ r ≫ g) →ₗ[k] ((M.tensorRight Q).obj g ≫ t ⟶ C) →ₗ[k]
        ((M.tensorRight Q).obj A ≫ t ⟶ (M.tensorRight Q).obj r ≫ C),
      ∀ x y, L x y = stagePos x y := by
  have := h.locallyLinear
  refine ⟨LinearMap.mk₂ k stagePos ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;>
    intros <;>
    simp only [stagePos, h.tensorRight_map_add, h.tensorRight_map_smul,
      LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
      LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The composites with every middle 1-morphism from a complete family span. -/
theorem mem_span_stagePos (P : M.PlanarPivotal) {ι : Type*} (G : ι → (Y ⟶ O))
    (hG : ∀ g : Y ⟶ O, Simple g → ∃ i, Nonempty (g ≅ G i))
    (φ : (M.tensorRight Q).obj A ≫ t ⟶ (M.tensorRight Q).obj r ≫ C) :
    φ ∈ Submodule.span k {φ' | ∃ (i : ι) (x : A ⟶ r ≫ G i)
      (y : (M.tensorRight Q).obj (G i) ≫ t ⟶ C), φ' = stagePos x y} := by
  have := h.locallyLinear
  have := (h.isFiniteSemisimpleCategory Y O).toIsSemisimpleCategory
  obtain ⟨adj, hadj⟩ :=
    (P.adj ((M.tensorRight Q).obj r)).exists_congr_right (P.dual_tensorRight Q r)
  rw [P.unit_tensorRight] at hadj
  let m : (M.tensorRight Q).obj (P.dual r ≫ A) ≫ t ⟶ C :=
    eqToHom (stage_eq M (P.dual r) A t) ≫ adj.homEquiv₁ φ
  let x₀ : A ⟶ r ≫ P.dual r ≫ A :=
    (λ_ A).inv ≫ (P.adj r).unit ▷ A ≫ (α_ r (P.dual r) A).hom
  have hφ : φ = stagePos x₀ m := by
    conv_lhs => rw [← adj.homEquiv₁.symm_apply_apply φ, Adjunction.homEquiv₁_symm_apply]
    simp [x₀, m, stagePos, hadj, M.tensorRight_whiskerRight, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, eqToHom_map]
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (P.dual r ≫ A)
  choose j hj using fun l => hG (S l) (hS l)
  have hsum : ∑ l, (e.inv ≫ b.π l ≫ (hj l).some.hom) ≫ (hj l).some.inv ≫ b.ι l ≫ e.hom =
      𝟙 (P.dual r ≫ A) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _)]
    rw [← Preadditive.sum_comp, Limits.IsBilimit.total hb]
    simp
  obtain ⟨L, hL⟩ := exists_stagePos₂ h (r := r) (A := A) (t := t) (C := C) (P.dual r ≫ A)
  let F : (P.dual r ≫ A ⟶ P.dual r ≫ A) →+ (A ⟶ r ≫ P.dual r ≫ A) :=
    AddMonoidHom.mk' (fun u => x₀ ≫ r ◁ u) fun u v => by
      rw [LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
  have hFx : F (𝟙 _) = x₀ := by simp [F]
  rw [hφ, ← hL, ← hFx, ← hsum, map_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun l _ => Submodule.subset_span ?_
  refine ⟨j l, x₀ ≫ r ◁ (e.inv ≫ b.π l ≫ (hj l).some.hom),
    (M.tensorRight Q).map ((hj l).some.inv ≫ b.ι l ≫ e.hom) ▷ t ≫ m, ?_⟩
  rw [hL, ← stagePos_comp_middle]
  simp only [F, AddMonoidHom.mk'_apply, whiskerLeft_comp, Category.assoc]

variable [IsAlgClosed k] (S : Pivotal P)

include h in
/-- Composites through non-isomorphic simple 1-morphisms pair to zero. -/
theorem backTrace_stagePos_comp_stageNeg_eq_zero {g g' : Y ⟶ O} [Simple g] [Simple g']
    (hne : IsEmpty (g ≅ g')) (x : A ⟶ r ≫ g) (y : (M.tensorRight Q).obj g ≫ t ⟶ C)
    (x' : r ≫ g' ⟶ A) (y' : C ⟶ (M.tensorRight Q).obj g' ≫ t) :
    h.endUnitEquiv (S.backTrace (stagePos x y ≫ stageNeg x' y')) = 0 := by
  have := h.locallyLinear
  have := (h.isFiniteSemisimpleCategory Y O).toIsSemisimpleCategory
  rw [backTrace_stagePos_comp_stageNeg]
  have hc : partialLoop (P.unitL r) (P.adj r).counit (x' ≫ x) = (0 : k) • (0 : g' ⟶ g) := by
    by_contra hu
    rw [zero_smul] at hu
    have := IsPresemisimple.isIso_of_simple hu
    exact hne.false (asIso (partialLoop (P.unitL r) (P.adj r).counit (x' ≫ x))).symm
  rw [hc, h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
    h.backTrace_smul, zero_smul, map_zero]

include h in
/-- Composites through one simple 1-morphism pair to the product of the pairings of their
halves, divided by its dimension. -/
theorem dim_mul_backTrace_stagePos_comp_stageNeg {g : Y ⟶ O} [Simple g] (x : A ⟶ r ≫ g)
    (y : (M.tensorRight Q).obj g ≫ t ⟶ C) (x' : r ≫ g ⟶ A)
    (y' : C ⟶ (M.tensorRight Q).obj g ≫ t) :
    h.dim S g * h.endUnitEquiv (S.backTrace (stagePos x y ≫ stageNeg x' y')) =
      h.endUnitEquiv (S.backTrace (x ≫ x')) * h.endUnitEquiv (S.backTrace (y ≫ y')) := by
  have := h.locallyLinear
  rw [backTrace_stagePos_comp_stageNeg, S.backTrace_comp_comm x x',
    ← S.backTrace_rightTrace (x' ≫ x), P.toPlanarPivotal.rightTrace_eq_rightTrace_partialLoop,
    S.backTrace_rightTrace]
  obtain ⟨s, hs⟩ := h.exists_eq_smul_id g (partialLoop (P.unitL r) (P.adj r).counit (x' ≫ x))
  rw [hs, h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
    CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp, h.backTrace_smul,
    h.backTrace_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  change h.dim S g * (s * _) = s * h.dim S g * _
  ring

end DouglasReutter
