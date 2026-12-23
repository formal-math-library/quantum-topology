import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismChains
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SplitBlocks

/-!
# The unit of the adjunction of a morphism

The square over the coevaluations, between the binding squares of the coevaluations at the two
ends, is an arrow from the companion `c₁` of the target into the chain `N`.  Beside `M` and the
companion `e₁` it gives an arrow `U` into the chain of `M` and the adjoint, whose source contracts
to the identity; the long edge is the unit.

## Main definitions and results

* `HigherCat.PointedMorita.MorphismDuals.UnitData`, with
  `HigherCat.PointedMorita.MorphismDuals.nonempty_unitData`.
* `HigherCat.PointedMorita.MorphismDuals.UnitData.unit`: the unit.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

namespace MorphismDuals

open SquareData

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- The vertices of the composite `N`. -/
theorem Chains.res_N (h : MorphismDuals DA DB M σM S T) (K : Chains DA DB M σM) :
    C.res (vtx ![0]) K.N = C.unit 0 ∧ C.res (vtx ![1]) K.N = C.ten DA.σB A ∧
      C.res (vtx ![3]) K.N = C.ten DB.σB B ∧ C.res (vtx ![1, 3]) K.N = C.ten σM M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← C.res_res_eq (vtx ![0]) (vtx ![0, 1]) (by decide), K.N₀₁, DA.res_zero_c₁]
  · rw [← C.res_res_eq (vtx ![1]) (vtx ![0, 1]) (by decide), K.N₀₁, DA.res_one_c₁]
  · rw [← C.res_res_eq (vtx ![2]) (vtx ![1, 2, 3]) (by decide), K.N₁₂₃, C.res_ten,
      C.res_res_eq _ _ (show _ = vtx ![1] by decide), C.res_res_eq _ _ (show _ = vtx ![1] by decide),
      h.σM₁, h.M₁]
  · rw [← C.res_res_eq (vtx ![0, 2]) (vtx ![1, 2, 3]) (by decide), K.N₁₂₃, C.res_ten,
      C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide),
      C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id, C.res_vtx_id]

/-- The arrow from a companion of the coevaluation of the target into the chain of the adjoint
beside `M`, and the contraction of its source. -/
structure UnitData (K : Chains DA DB M σM) (T : C.Mor 1) : Type u where
  /-- The coevaluations beside the square over them. -/
  X : C.Mor 3
  /-- The arrow into the chain. -/
  U : C.Mor 5
  /-- The inverse contraction. -/
  κ : C.Mor 1
  src_X : C.src X = C.res (vtx ![0, 0, 0, 1]) DB.c₁
  tgt_X : C.tgt X = C.res (vtx ![0, 1, 3, 3]) K.N
  X₀₁ : C.resM (vtx ![0, 1]) X = DA.bc'
  X₁₂ : C.resM (vtx ![1, 2]) X = T
  X₂₃ : C.resM (vtx ![2, 3]) X = DB.bc
  tgt_U : C.tgt U = C.res (vtx ![0, 1, 2, 4, 4, 5]) K.WBz
  U_front : C.resM (vtx ![0, 1, 2, 3, 4]) U =
    C.tenM (C.one (C.res (vtx ![0, 1, 1, 1, 1]) M)) (C.resM (vtx ![0, 0, 1, 2, 3]) X)
  U_back : C.resM (vtx ![4, 5]) U = C.one (C.ten DB.e₁ (C.deg 1 B))
  src_κ : C.src κ = C.deg 1 B
  tgt_κ : C.tgt κ = C.res (vtx ![1, 5]) (C.src U)
  isIso_κ : C.IsIso κ
  κ_sides : C.IsOne (C.resM (vtx ![0]) κ) ∧ C.IsOne (C.resM (vtx ![1]) κ)

/-- The unit data exist. -/
theorem nonempty_unitData (h : MorphismDuals DA DB M σM S T) (K : Chains DA DB M σM) :
    Nonempty (UnitData K T) := by
  obtain ⟨N₀, -, N₃, N₁₃⟩ := K.res_N h
  obtain ⟨X₂, Xs, Xt, hX₁, hX₂⟩ := C.exists_lift isCover_two (C.unit 2)
    (C.res (vtx ![0, 1, 3]) K.N) DA.bc' T
    (by rw [C.res_unit, DA.src_bc'])
    (by rw [C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), K.N₀₁, DA.tgt_bc'])
    (by rw [C.res_unit, h.src_T])
    (by rw [C.res_res_eq _ _ (show _ = vtx ![1, 3] by decide), N₁₃, h.tgt_T])
    (by rw [DA.bc'₁, h.T₀])
  obtain ⟨X, src_X, tgt_X, X_front, X₂₃⟩ := C.exists_lift isCover_three_front
    (C.res (vtx ![0, 0, 0, 1]) DB.c₁) (C.res (vtx ![0, 1, 3, 3]) K.N) X₂ DB.bc
    (by
      rw [Xs, C.res_res_eq _ _ (show _ = vtx ![0, 0, 0] by decide),
        C.res_eq_deg (vtx ![0, 0, 0]) (vtx ![0]) (by decide), DB.res_zero_c₁, C.deg_unit])
    (by rw [Xt, C.res_res_eq _ _ (show _ = vtx ![0, 1, 3] by decide)])
    (by rw [DB.src_bc, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id])
    (by
      rw [DB.tgt_bc, C.res_res_eq _ _ (show _ = vtx ![3, 3] by decide),
        C.res_eq_deg (vtx ![3, 3]) (vtx ![3]) (by decide), N₃])
    (by rw [DB.bc₀, ← h.T₁, ← hX₂, C.resM_resM]; exact C.resM_congr (by decide) X₂)
  have X₀₁ : C.resM (vtx ![0, 1]) X = DA.bc' := by
    rw [← hX₁, ← X_front, C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide)]
  have X₁₂ : C.resM (vtx ![1, 2]) X = T := by
    rw [← hX₂, ← X_front, C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide)]
  let Uf := C.tenM (C.one (C.res (vtx ![0, 1, 1, 1, 1]) M)) (C.resM (vtx ![0, 0, 1, 2, 3]) X)
  have Uf₄ : C.resM (vtx ![4]) Uf = C.one (C.ten B (C.ten DB.σB B)) := by
    simp only [Uf, C.resM_tenM, C.resM_one, C.res_res, C.resM_resM, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [h.M₁, ← C.resM_resM_eq (vtx ![1]) (vtx ![2, 3]) (φ := vtx ![3]) (by decide), X₂₃, DB.bc₁,
      C.tenM_one]
  obtain ⟨s, s₁, s₂⟩ := C.exists_glue
    (isCover_interval' (n := 5) (θ := vtx (m := 4) ![0, 1, 2, 3, 4]) (φ := vtx (m := 1) ![4, 5])
      (γ := vtx (m := 0) ![4]) (δ := vtx (m := 0) ![0]) 4 0 1 rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (C.src Uf) (C.ten DB.e₁ (C.deg 1 B))
    (by rw [← C.src_resM, Uf₄, C.src_one, C.res_ten, DB.res_zero_e₁, C.res_deg, C.deg_zero,
      C.ten_assoc])
  obtain ⟨U, Us, tgt_U, U_front, U_back⟩ := C.exists_lift
    (isCover_interval' (n := 5) (θ := vtx (m := 4) ![0, 1, 2, 3, 4]) (φ := vtx (m := 1) ![4, 5])
      (γ := vtx (m := 0) ![4]) (δ := vtx (m := 0) ![0]) 4 0 1 rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    s (C.res (vtx ![0, 1, 2, 4, 4, 5]) K.WBz) Uf (C.one (C.ten DB.e₁ (C.deg 1 B))) s₁.symm
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 2, 4, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide),
        ← C.res_res, K.WBz_front]
      simp only [Uf, C.tgt_tenM, C.tgt_resM, C.tgt_one, tgt_X, C.res_ten, C.res_res,
        vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val])
    (by rw [C.src_one, s₂])
    (by
      rw [C.tgt_one, C.res_res_eq _ _ (show _ = vtx ![2, 3] ≫ vtx ![2, 3, 4, 5] by decide),
        ← C.res_res, K.WBz_back]
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [K.J₁₂, C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), h.M₁])
    (by
      rw [Uf₄, C.resM_one, C.res_ten, DB.res_zero_e₁, C.res_deg, C.deg_zero, C.ten_assoc])
  obtain ⟨κ₀, κs, κt, κiso, κ₀₀, κ₀₁⟩ := DB.hasUnitPath.hasUnitComposite.exists_iso
    (K := C.res (vtx ![1, 4, 5]) (C.src U))
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![1, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide), ← C.res_res,
        ← C.src_resM, U_front]
      simp only [Uf, C.src_tenM, C.src_resM, C.src_one, src_X, C.res_ten, C.res_res, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), h.M₁, C.res_vtx_id])
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![4, 5] by decide), ← C.src_resM, U_back, C.src_one])
  obtain ⟨κ, hκ, κt', κiso', -, -, κone⟩ := κiso.exists_inverse
  exact ⟨⟨X, U, κ, src_X, tgt_X, X₀₁, X₁₂, X₂₃, tgt_U, U_front, U_back, by rw [← hκ, κt],
    by rw [κt', κs, C.res_res_eq _ _ (show _ = vtx ![1, 5] by decide)], κiso',
    κone _ (.of_eq κ₀₀), κone _ (.of_eq κ₀₁)⟩⟩

namespace UnitData

variable {K : Chains DA DB M σM} (U : UnitData K T)

/-- The unit of the adjunction. -/
def unit : C.Mor 1 :=
  C.comp U.κ (C.resM (vtx ![1, 5]) U.U) (U.tgt_κ.trans (C.src_resM _ U.U).symm)

/-- The source of the unit. -/
theorem src_unit : C.src U.unit = C.deg 1 B :=
  (C.src_comp _ _ _).trans U.src_κ

/-- The long edge of the arrow into the chain. -/
theorem tgt_long : C.tgt (C.resM (vtx ![1, 5]) U.U) = C.res (vtx ![1, 5]) K.WB := by
  rw [C.tgt_resM, U.tgt_U, C.res_res_eq _ _ (show _ = vtx ![1, 5] by decide),
    ← C.res_res_eq (vtx ![1, 4]) (vtx ![0, 1, 2, 3, 5]) (φ := vtx ![1, 5]) (by decide) K.WB,
    K.WB_front, C.res_res_eq _ _ (show _ = vtx ![1, 5] by decide)]

/-- The target of the unit. -/
theorem tgt_unit : C.tgt U.unit = C.res (vtx ![1, 5]) K.WB :=
  (C.tgt_comp _ _ _).trans U.tgt_long

/-- The arrow is an identity at the vertices `1` and `5`. -/
theorem U_sides : C.IsOne (C.resM (vtx ![1]) U.U) ∧ C.IsOne (C.resM (vtx ![5]) U.U) := by
  constructor
  · rw [← C.resM_resM_eq (vtx ![1]) (vtx ![0, 1, 2, 3, 4]) (by decide), U.U_front, C.resM_tenM,
      C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![0, 1] by decide), ← C.resM_resM, U.X₀₁,
      DA.bc'₀]
    exact ((isOne_one _).resM _).tenM (isOne_one _)
  · rw [← C.resM_resM_eq (vtx ![1]) (vtx ![4, 5]) (by decide), U.U_back]
    exact (isOne_one _).resM _

/-- The sides of the unit are identities. -/
theorem unit_sides : C.IsOne (C.resM (vtx ![0]) U.unit) ∧ C.IsOne (C.resM (vtx ![1]) U.unit) :=
  ⟨IsOne.resM_comp _ _ U.κ_sides.1 ((C.resM_resM_eq _ _
      (show vtx ![0] ≫ vtx ![1, 5] = vtx ![1] by decide) U.U).symm ▸ U.U_sides.1),
    IsOne.resM_comp _ _ U.κ_sides.2 ((C.resM_resM_eq _ _
      (show vtx ![1] ≫ vtx ![1, 5] = vtx ![5] by decide) U.U).symm ▸ U.U_sides.2)⟩

end UnitData

end MorphismDuals

end HigherCat.PointedMorita
