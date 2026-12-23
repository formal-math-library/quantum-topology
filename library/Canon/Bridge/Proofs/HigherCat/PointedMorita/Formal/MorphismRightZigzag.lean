import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismCounit

/-!
# The first zigzag of a morphism

Whiskered by `M` from the left and from the right, the unit and the counit compose to a pasting
with three blocks: the companions at the source along their unit composite, the snake of the
squares over the evaluations and coevaluations, and the companions at the target.

## Main results

* `HigherCat.PointedMorita.MorphismDuals.exists_right_zigzag`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

namespace MorphismDuals

open SquareData

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- The chain begins and ends with `M`. -/
theorem Chains.res_WB (h : MorphismDuals DA DB M σM S T) (K : Chains DA DB M σM) :
    C.res (vtx ![0, 1]) K.WBz = M ∧ C.res (vtx ![0, 1]) K.WB = M ∧
      C.res (vtx ![4, 5]) K.WB = M ∧
      C.res (vtx ![4, 4, 5]) K.WB = C.res (vtx ![0, 0, 1]) M := by
  obtain ⟨N₀, -, -, -⟩ := K.res_N h
  have J₂ : C.res (vtx ![2]) K.J = C.unit 0 := by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![1, 2]) (by decide), K.J₁₂, DB.res_one_e₁]
  have e : C.res (vtx ![0, 1]) K.WBz = M := by
    rw [← C.res_res_eq (vtx ![0, 1]) (vtx ![0, 1, 2, 3, 4]) (by decide), K.WBz_front, C.res_ten,
      C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide),
      C.res_res_eq _ _ (show _ = vtx ![0, 0] by decide),
      C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide) K.N, N₀, C.deg_unit, C.ten_unit,
      C.res_vtx_id]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← C.res_res_eq (vtx ![0, 1]) (vtx ![0, 1, 2, 3, 5]) (φ := vtx ![0, 1]) (by decide) K.WB,
      K.WB_front, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), e]
  · rw [← C.res_res_eq (vtx ![2, 3]) (vtx ![2, 3, 4, 5]) (φ := vtx ![4, 5]) (by decide) K.WB,
      K.WB_back, C.res_ten, C.res_res_eq _ _ (show _ = vtx ![2, 2] by decide),
      C.res_eq_deg (vtx ![2, 2]) (vtx ![2]) (by decide) K.J, J₂, C.deg_unit, C.unit_ten,
      C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id]
  · rw [← C.res_res_eq (vtx ![2, 2, 3]) (vtx ![2, 3, 4, 5]) (φ := vtx ![4, 4, 5]) (by decide) K.WB,
      K.WB_back, C.res_ten, C.res_res_eq _ _ (show _ = vtx ![2, 2, 2] by decide),
      C.res_eq_deg (vtx ![2, 2, 2]) (vtx ![2]) (by decide) K.J, J₂, C.deg_unit, C.unit_ten,
      C.res_res_eq _ _ (show _ = vtx ![0, 0, 1] by decide)]

/-- The pasting of the first zigzag is invertible. -/
theorem isIso_right_core (h : MorphismDuals DA DB M σM S T) {K : Chains DA DB M σM}
    (U : UnitData K T) (V : CounitData K S)
    (k : C.tgt (C.resM (vtx ![0, 5]) U.U) = C.src (C.resM (vtx ![0, 5]) V.RA)) :
    C.IsIso (C.comp (C.resM (vtx ![0, 5]) U.U) (C.resM (vtx ![0, 5]) V.RA) k) := by
  let g := C.tenM (C.one (C.res (vtx ![0, 0, 1, 1, 1]) M)) (C.resM (vtx ![0, 1, 1, 2, 3]) U.X)
  have hg : C.resM (vtx ![0, 1, 2, 3]) (C.resM (vtx ![0, 2, 3, 4, 5]) U.U) =
      C.resM (vtx ![0, 2, 3, 4]) g := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2, 3, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide),
      ← C.resM_resM, U.U_front]
    simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
  obtain ⟨s, s₁, s₂⟩ := C.exists_glue isCover_five_first
    (C.src (C.resM (vtx ![0, 2, 3, 4, 5]) U.U)) (C.src g)
    (by rw [← C.src_resM, hg, C.src_resM])
  obtain ⟨U', -, tU', hU₁, hU₂⟩ := C.exists_lift isCover_five_first s
    (C.res (vtx ![0, 1, 2, 4, 4, 5]) K.WAz) _ g s₁.symm
    (by
      rw [C.tgt_resM, U.tgt_U, C.res_res_eq _ _
        (show _ = vtx ![0, 2, 4, 4, 5] by decide) K.WAz,
        ← C.res_res_eq (vtx ![0, 1, 3, 3, 4]) (vtx ![0, 2, 3, 4, 5])
          (φ := vtx ![0, 2, 4, 4, 5]) (by decide) K.WAz, K.WAz_back, C.res_res, C.res_res]
      exact C.res_congr (by decide) _)
    s₂.symm
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 2, 4, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide),
        ← C.res_res, K.WAz_front]
      simp only [g, C.tgt_tenM, C.tgt_resM, C.tgt_one, U.tgt_X, C.res_ten, C.res_res,
        vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val])
    hg
  have kQ : C.tgt (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
      C.src (C.resM (vtx ![0, 1, 2, 4, 4, 5]) V.Rz) := by
    simp only [C.tgt_resM, C.src_resM, tU', V.src_Rz, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
  let Q := C.comp _ _ kQ
  have hK : C.HasUnitComposite A (C.ten (C.deg 1 A) DA.c₁) (C.ten DA.e₁ (C.deg 1 A)) :=
    DA.hasUnitPath.hasUnitComposite
  have hKB : C.HasUnitComposite B (C.ten (C.deg 1 B) DB.c₁) (C.ten DB.e₁ (C.deg 1 B)) :=
    DB.hasUnitPath.hasUnitComposite
  have M₀₀ : C.res (vtx ![0, 0]) M = C.deg 1 A := by
    rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), h.M₀]
  have M₁₁ : C.res (vtx ![1, 1]) M = C.deg 1 B := by
    rw [C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), h.M₁]
  have h₀₂ : C.IsIso (C.resM (vtx ![0, 2]) (C.resM (vtx ![0, 1, 2]) Q)) := by
    obtain ⟨k₀, e₀⟩ := resM_comp_eq (vtx ![0, 1]) kQ
      (show C.resM (vtx ![0, 1]) (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
          C.tenM (C.one (C.deg 1 A)) DA.bc' by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2, 3, 4] by decide),
          ← C.resM_resM, hU₂]
        simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₀₀, U.X₀₁])
      ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) V.Rz).trans V.Rz₀₁)
    rw [C.comp_one'] at e₀
    obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![1, 2]) kQ
      (show C.resM (vtx ![1, 2]) (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
          C.degM 1 (C.tenM (C.one A) DA.c) by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 1] ≫ vtx ![0, 1, 2, 3, 4] by decide),
          ← C.resM_resM, hU₂]
        simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₀₀, C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide),
          ← C.resM_resM_eq (vtx ![1]) (vtx ![0, 1]) (φ := vtx ![1]) (by decide) U.X, U.X₀₁,
          DA.bc'₁, C.degM_tenM, C.degM_one])
      ((C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide) V.Rz).trans V.Rz₁₂)
    exact DA.companionPair.isIso_long' hK _ k₁
      ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) Q).trans e₀)
      ((C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide) Q).trans e₁)
  have h₂₃ : C.IsIso (C.resM (vtx ![2, 3]) Q) := by
    obtain ⟨k₂, e₂⟩ := resM_comp_eq (vtx ![2, 3]) kQ
      (show C.resM (vtx ![2, 3]) (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
          C.tenM (C.one M) T by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 3] ≫ vtx ![0, 1, 2, 3, 4] by decide),
          ← C.resM_resM, hU₂]
        simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [C.res_vtx_id, U.X₁₂])
      (show C.resM (vtx ![2, 3]) (C.resM (vtx ![0, 1, 2, 4, 4, 5]) V.Rz) =
          C.tenM S (C.one M) by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![2, 3, 4] by decide), ← C.resM_resM,
          V.Rz_mid]
        simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [C.res_vtx_id, C.resM_vtx_id])
    rw [e₂, h.snake]
    exact C.isIso_one _
  have h₃₅ : C.IsIso (C.resM (vtx ![0, 2]) (C.resM (vtx ![3, 4, 5]) Q)) := by
    obtain ⟨k₀, e₀⟩ := resM_comp_eq (vtx ![3, 4]) kQ
      (show C.resM (vtx ![3, 4]) (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
          C.tenM (C.one (C.deg 1 B)) DB.bc by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![3, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide),
          ← C.resM_resM, hU₂]
        simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₁₁, U.X₂₃])
      (show C.resM (vtx ![3, 4]) (C.resM (vtx ![0, 1, 2, 4, 4, 5]) V.Rz) =
          C.degM 1 (C.tenM DB.e (C.one B)) by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 1] ≫ vtx ![3, 4, 5] by decide), ← C.resM_resM,
          V.Rz_back]
        simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₁₁, C.resM_eq_degM (vtx ![0, 0]) (vtx ![0]) (by decide), DB.b₀, C.degM_tenM,
          C.degM_one])
    obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![4, 5]) kQ
      (show C.resM (vtx ![4, 5]) (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
          C.one (C.ten DB.e₁ (C.deg 1 B)) by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![3, 4] ≫ vtx ![0, 2, 3, 4, 5] by decide),
          ← C.resM_resM, hU₁, C.resM_resM_eq _ _ (show _ = vtx ![4, 5] by decide), U.U_back])
      (show C.resM (vtx ![4, 5]) (C.resM (vtx ![0, 1, 2, 4, 4, 5]) V.Rz) =
          C.tenM DB.b (C.one (C.deg 1 B)) by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![3, 4, 5] by decide), ← C.resM_resM,
          V.Rz_back]
        simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₁₁, C.resM_vtx_id])
    rw [C.one_comp'] at e₁
    have Qt : C.tgt (C.resM (vtx ![3, 4, 5]) Q) = C.deg 2 B := by
      simp only [Q, C.tgt_resM, C.tgt_comp, V.tgt_Rz, C.res_res, vtx_comp_vtx, comp_vecCons,
        comp_vecEmpty, Matrix.cons_val]
      rw [C.res_eq_deg (vtx ![3, 3, 3]) (vtx ![3]) (by decide),
        ← C.res_res_eq (vtx ![1]) (vtx ![2, 3]) (φ := vtx ![3]) (by decide) V.L, V.L₂₃, h.M₁]
    exact DB.companionPair.isIso_long hKB _ Qt k₀
      ((C.resM_resM_eq _ _ (show _ = vtx ![3, 4] by decide) Q).trans e₀)
      ((C.resM_resM_eq _ _ (show _ = vtx ![4, 5] by decide) Q).trans e₁)
  have h₀₅ : C.IsIso (C.resM (vtx ![0, 3]) (C.resM (vtx ![0, 2, 3, 5]) Q)) := by
    refine IsIso.resM _ (C.isIso_of_cover isCover_three_back _ ?_
      (C.isIso_of_cover isCover_two _ ?_ ?_))
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![0, 1, 2] by decide), ← C.resM_resM]
      exact h₀₂
    · simp only [C.resM_resM, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      exact h₂₃
    · simp only [C.resM_resM, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [C.resM_resM] at h₃₅
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at h₃₅
      exact h₃₅
  rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 5] by decide)] at h₀₅
  obtain ⟨k', e⟩ := resM_comp_eq (vtx ![0, 5]) kQ
    (show C.resM (vtx ![0, 5]) (C.resM (vtx ![0, 1, 1, 3, 4, 5]) U') =
        C.resM (vtx ![0, 5]) U.U by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 4] ≫ vtx ![0, 2, 3, 4, 5] by decide),
        ← C.resM_resM, hU₁, C.resM_resM_eq _ _ (show _ = vtx ![0, 5] by decide)])
    (show C.resM (vtx ![0, 5]) (C.resM (vtx ![0, 1, 2, 4, 4, 5]) V.Rz) =
        C.resM (vtx ![0, 5]) V.RA by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 4] ≫ vtx ![0, 1, 2, 3, 5] by decide),
        ← C.resM_resM, ← V.RA_front, C.resM_resM_eq _ _ (show _ = vtx ![0, 5] by decide)])
  exact e ▸ h₀₅

/-- The whiskerings of the unit and the counit of the first zigzag compose to an invertible
arrow. -/
theorem exists_right_zigzag (h : MorphismDuals DA DB M σM S T) {K : Chains DA DB M σM}
    (U : UnitData K T) (V : CounitData K S) : ∃ W W' : C.Mor 2,
      C.src W = C.res (vtx ![0, 1, 1]) K.WB ∧ C.tgt W = C.res (vtx ![0, 1, 5]) K.WB ∧
      C.IsOne (C.resM (vtx ![0, 1]) W) ∧ C.resM (vtx ![1, 2]) W = U.unit ∧
      C.src W' = C.res (vtx ![0, 4, 5]) K.WB ∧ C.tgt W' = C.res (vtx ![4, 4, 5]) K.WB ∧
      C.resM (vtx ![0, 1]) W' = V.counit ∧ C.IsOne (C.resM (vtx ![1, 2]) W') ∧
      ∀ k, C.IsIso (C.comp (C.resM (vtx ![0, 2]) W) (C.resM (vtx ![0, 2]) W') k) := by
  obtain ⟨-, WB₀₁, WB₄₅, WB₄₄₅⟩ := K.res_WB h
  have U₀₁ : C.resM (vtx ![0, 1]) U.U = C.one M := by
    rw [← C.resM_resM_eq (vtx ![0, 1]) (vtx ![0, 1, 2, 3, 4]) (by decide), U.U_front]
    simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.res_vtx_id, C.resM_eq_degM (vtx ![0, 0]) (vtx ![0]) (by decide),
      ← C.resM_resM_eq (vtx ![0]) (vtx ![0, 1]) (φ := vtx ![0]) (by decide) U.X, U.X₀₁, DA.bc'₀,
      C.degM_one, C.deg_unit, C.tenM_unit]
  obtain ⟨a, as, at', a₁, a₂⟩ := C.exists_lift isCover_two (C.res (vtx ![0, 1, 1]) K.WB)
    (C.res (vtx ![0, 1, 5]) (C.src U.U)) (C.one M) U.κ
    (by rw [C.src_one, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), WB₀₁])
    (by
      rw [C.tgt_one, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), ← C.src_resM, U₀₁,
        C.src_one])
    (by
      rw [U.src_κ, C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
        C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide),
        ← C.res_res_eq (vtx ![1]) (vtx ![0, 1]) (φ := vtx ![1]) (by decide) K.WB, WB₀₁, h.M₁])
    (by rw [U.tgt_κ, C.res_res_eq _ _ (show _ = vtx ![1, 5] by decide)])
    (by
      rw [U.κ_sides.1, C.src_resM, U.src_κ, C.res_deg, C.deg_zero, C.resM_one, h.M₁])
  have ka : C.tgt a = C.src (C.resM (vtx ![0, 1, 5]) U.U) := by rw [at', C.src_resM]
  obtain ⟨v, vs, vt, v₁, v₂⟩ := C.exists_lift isCover_two (C.res (vtx ![0, 2, 3]) V.L)
    (C.res (vtx ![0, 0, 1]) M) V.κ (C.one M)
    (by rw [V.src_κ, C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide)])
    (by
      rw [V.tgt_κ, C.res_res_eq _ _ (show _ = vtx ![0, 0] by decide),
        C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), h.M₀])
    (by rw [C.src_one, C.res_res_eq _ _ (show _ = vtx ![2, 3] by decide), V.L₂₃])
    (by rw [C.tgt_one, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id])
    (by
      rw [V.κ_sides.2.eq_one_tgt, C.tgt_resM, V.tgt_κ, C.res_deg, C.deg_zero, C.resM_one, h.M₀])
  have kv : C.tgt (C.resM (vtx ![0, 4, 5]) V.RA) = C.src v := by
    rw [C.tgt_resM, V.tgt_RA, vs, C.res_res_eq _ _ (show _ = vtx ![0, 2, 3] by decide)]
  have aiso : C.IsIso a := C.isIso_of_cover isCover_two a (a₁ ▸ C.isIso_one _) (a₂ ▸ U.isIso_κ)
  have viso : C.IsIso v := C.isIso_of_cover isCover_two v (v₁ ▸ V.isIso_κ) (v₂ ▸ C.isIso_one _)
  refine ⟨C.comp a _ ka, C.comp _ v kv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [C.src_comp, as]
  · rw [C.tgt_comp, C.tgt_resM, U.tgt_U, C.res_res_eq _ _ (show _ = vtx ![0, 1, 5] by decide),
      ← C.res_res_eq (vtx ![0, 1, 4]) (vtx ![0, 1, 2, 3, 5]) (φ := vtx ![0, 1, 5]) (by decide) K.WB,
      K.WB_front, C.res_res_eq _ _ (show _ = vtx ![0, 1, 5] by decide)]
  · refine IsOne.resM_comp _ ka (.of_eq a₁) ?_
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide), U₀₁]
    exact isOne_one _
  · obtain ⟨k', e⟩ := resM_comp_eq (vtx ![1, 2]) ka a₂
      (C.resM_resM_eq _ _ (show _ = vtx ![1, 5] by decide) U.U)
    exact e
  · rw [C.src_comp, C.src_resM, V.src_RA,
      C.res_res_eq _ _ (show _ = vtx ![0, 3, 4] ≫ vtx ![0, 2, 3, 4, 5] by decide), ← C.res_res,
      K.WA_back, C.res_res_eq _ _ (show _ = vtx ![0, 4, 5] by decide)]
  · rw [C.tgt_comp, vt, WB₄₄₅]
  · obtain ⟨k', e⟩ := resM_comp_eq (vtx ![0, 1]) kv
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 4] by decide) V.RA) v₁
    exact e
  · refine IsOne.resM_comp _ kv ?_ (.of_eq v₂)
    rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![3, 4, 5] by decide), ← C.resM_resM,
      V.RA_back, C.resM_tenM, C.resM_one,
      C.resM_resM_eq _ _ (show _ = vtx ![1, 1] by decide),
      C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide), DB.b₁, C.degM_one]
    exact (isOne_one _).tenM (isOne_one _)
  · obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![0, 2]) ka rfl
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 5] by decide) U.U)
    obtain ⟨k₂, e₂⟩ := resM_comp_eq (vtx ![0, 2]) kv
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 5] by decide) V.RA) rfl
    have k₃ : C.tgt (C.resM (vtx ![0, 5]) U.U) = C.src (C.resM (vtx ![0, 5]) V.RA) := by
      have k' := k
      rwa [e₁, e₂, C.tgt_comp, C.src_comp] at k'
    rw [C.comp_congr e₁ e₂ k, C.assoc _ _ _ k₁ (k₃.trans (C.src_comp _ _ k₂).symm),
      C.comp_congr rfl (C.assoc _ _ _ k₃ k₂).symm]
    exact (aiso.resM _).comp ((h.isIso_right_core U V k₃).comp (viso.resM _) _) _

end MorphismDuals

end HigherCat.PointedMorita
