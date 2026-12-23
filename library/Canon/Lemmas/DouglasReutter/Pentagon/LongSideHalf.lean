/-
The first half of the long side of the pentagon over a complete family.
-/
import Canon.Lemmas.DouglasReutter.Pentagon.LongSideStage
import Canon.Lemmas.DouglasReutter.Pentagon.ShortFamily

/-!
# The first half of the long side of the pentagon

The composites along the tetrahedra `0123` and `0134`, over a complete family of 1-morphisms on
the triangle `013`, expand every 2-morphism from `[((01)2)34]` to `[0((123)4)]` (the map `a₊` in
the proof of Lemma 4.3.8 of Douglas and Reutter is invertible with inverse `dim [013] • a₋∨`).

## Main results

* `DouglasReutter.Moves.eq_sum_halfLongPos`: the expansion.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄)
  (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The 1-morphism reached by the first two steps of the long side. -/
abbrev longMiddle : M.tensorObj (M.tensorObj O₀₁ (M.tensorObj O₁₂ O₂₃)) O₃₄ ⟶ O₀₄ :=
  (M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ≫
    eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ≫ assocRight M t₁₃₄ t₀₁₄

variable {g : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃}

/-- The composite along `0123` and `0134`. -/
abbrev halfLongPos (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ g)
    (a₂ : assocLeft M g t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶ longMiddle t₁₂₃ t₁₃₄ t₀₁₄ :=
  ((M.tensorRight O₃₄).map a₄ ▷ t₀₃₄) ≫ eqToHom (pentagon_eq₁ M t₁₂₃ g t₀₃₄) ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ a₂))

/-- The composite along `0134` and `0123` in the opposite direction. -/
abbrev halfLongNeg (b₄ : assocRight M t₁₂₃ g ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M g t₀₃₄) :
    longMiddle t₁₂₃ t₁₃₄ t₀₁₄ ⟶ pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ b₂)) ≫
    eqToHom (pentagon_eq₁ M t₁₂₃ g t₀₃₄).symm ≫ ((M.tensorRight O₃₄).map b₄ ▷ t₀₃₄)

/-- The positive composite is a stage. -/
theorem halfLongPos_eq (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ g)
    (a₂ : assocLeft M g t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄) :
    halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ =
      stagePos (r := (M.tensorLeft O₀₁).obj t₁₂₃) a₄
        (eqToHom (assoc_comp_assocLeft g t₀₃₄).symm ≫
          eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ a₂) := by
  simp [halfLongPos, stagePos, assocRight]
  rfl

/-- The negative composite is a stage. -/
theorem halfLongNeg_eq (b₄ : assocRight M t₁₂₃ g ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M g t₀₃₄) :
    halfLongNeg t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ =
      stageNeg (r := (M.tensorLeft O₀₁).obj t₁₂₃) b₄
        (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ b₂ ≫
          eqToHom (assoc_comp_assocLeft g t₀₃₄)) := by
  simp [halfLongNeg, stageNeg, assocRight]
  rfl

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- The first half through non-isomorphic simple 1-morphisms pairs to zero. -/
theorem tracePairing_halfLong_eq_zero {g' : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃} [Simple g] [Simple g']
    (hne : IsEmpty (g ≅ g')) (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ g)
    (a₂ : assocLeft M g t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (b₄ : assocRight M t₁₂₃ g' ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M g' t₀₃₄) :
    h.tracePairing S _ _ (halfLongNeg t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂)
      (halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂) = 0 := by
  change h.endUnitEquiv (S.backTrace (_ ≫ _)) = 0
  rw [halfLongPos_eq, halfLongNeg_eq]
  exact backTrace_stagePos_comp_stageNeg_eq_zero h S hne _ _ _ _

/-- The first half through one simple 1-morphism pairs to the product of the pairings on its
two tetrahedra, divided by its dimension. -/
theorem dim_mul_tracePairing_halfLong [Simple g]
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ g)
    (a₂ : assocLeft M g t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (b₄ : assocRight M t₁₂₃ g ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M g t₀₃₄) :
    h.dim S g * h.tracePairing S _ _ (halfLongNeg t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂)
        (halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂) =
      h.tracePairing S _ _ b₄ a₄ * h.tracePairing S _ _ b₂ a₂ := by
  change _ * h.endUnitEquiv (S.backTrace (_ ≫ _)) =
    h.endUnitEquiv (S.backTrace (_ ≫ _)) * h.endUnitEquiv (S.backTrace (_ ≫ _))
  rw [halfLongPos_eq, halfLongNeg_eq, ← backTrace_conj_assocLeft S g t₁₃₄ t₀₁₄ t₀₃₄ a₂ b₂]
  exact dim_mul_backTrace_stagePos_comp_stageNeg h S _ _ _ _

include h in
omit [IsAlgClosed k] in
/-- The composite along the first half is bilinear. -/
theorem exists_halfLongPos₂ (g : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃) :
    ∃ L : (assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ g) →ₗ[k]
        (assocLeft M g t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄) →ₗ[k]
        (pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶ longMiddle t₁₂₃ t₁₃₄ t₀₁₄),
      ∀ a₄ a₂, L a₄ a₂ = halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ := by
  have := h.locallyLinear
  refine ⟨LinearMap.mk₂ k (halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄) ?_ ?_ ?_ ?_,
    fun _ _ => rfl⟩ <;>
    intros <;>
    simp only [halfLongPos, h.tensorRight_map_add, h.tensorRight_map_smul,
      LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
      LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

/-- The expansion of a composite along the first half. -/
theorem halfLongPos_eq_sum (R : HomFamily (M.tensorObj O₀₁ O₁₃) O₀₃) (m : Fin R.card)
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ (R.hom m))
    (a₂ : assocLeft M (R.hom m) t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄) :
    halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ = ∑ i, h.dim S (R.hom i) • ∑ j, ∑ l,
      h.tracePairing S _ _ (halfLongNeg t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄
          (homDual h S _ _ j) (homDual h S _ _ l))
          (halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂) •
        halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ (g := R.hom i)
          (homBasis h _ _ j) (homBasis h _ _ l) := by
  rw [Finset.sum_eq_single m]
  · have := R.simple m
    obtain ⟨L, hL⟩ := exists_halfLongPos₂ t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ h (R.hom m)
    conv_lhs => rw [← hL, ← (homBasis h _ _).sum_repr a₄, ← (homBasis h _ _).sum_repr a₂]
    simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hL, smul_smul, smul_smul, dim_mul_tracePairing_halfLong, tracePairing_homDual,
      tracePairing_homDual, mul_comm]
  · intro i _ hi
    have := R.simple i
    have := R.simple m
    simp [tracePairing_halfLong_eq_zero _ _ _ _ _ _ h S
      (⟨fun e => hi (R.eq_of_iso i m ⟨e.symm⟩)⟩ : IsEmpty (R.hom m ≅ R.hom i))]
  · simp

/-- **The expansion along the first half of the long side** over a complete family on `013`. -/
theorem eq_sum_halfLongPos (R : HomFamily (M.tensorObj O₀₁ O₁₃) O₀₃)
    (ψ : pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶ longMiddle t₁₂₃ t₁₃₄ t₀₁₄) :
    ψ = ∑ i, h.dim S (R.hom i) • ∑ j, ∑ l,
      h.tracePairing S _ _ (halfLongNeg t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄
          (homDual h S _ _ j) (homDual h S _ _ l)) ψ •
        halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ (g := R.hom i)
          (homBasis h _ _ j) (homBasis h _ _ l) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    (mem_span_stagePos (r := (M.tensorLeft O₀₁).obj t₁₂₃) h P R.hom R.exists_iso ψ)
  · rintro _ ⟨m, a₄, y, rfl⟩
    obtain ⟨a₂, ha₂⟩ := exists_eq_eqToHom_whiskerLeft (M.tensorObj_assoc O₀₁ O₁₃ O₃₄)
      (eqToHom (assoc_comp_assocLeft (R.hom m) t₀₃₄) ≫ y)
    have e : stagePos a₄ y = halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ (g := R.hom m) a₄ a₂ := by
      refine Eq.trans (congrArg (stagePos a₄) ?_)
        (halfLongPos_eq t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ (g := R.hom m) a₄ a₂).symm
      rw [← ha₂]
      simp
    erw [e]
    exact halfLongPos_eq_sum t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ h S R m a₄ a₂
  · simp
  · intro u v _ _ hu hv
    conv_lhs => rw [hu, hv]
    simp [add_smul, Finset.sum_add_distrib]
  · intro r u _ hu
    conv_lhs => rw [hu]
    simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]
    simp only [smul_comm r]

end DouglasReutter.Moves
