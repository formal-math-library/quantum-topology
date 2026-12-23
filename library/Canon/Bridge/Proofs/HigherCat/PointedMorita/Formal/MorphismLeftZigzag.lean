import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismLeftCore
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismRightZigzag

/-!
# The second zigzag of a morphism

The adjoint, `M` and the adjoint form a chain glued from the chain of `M` and the adjoint beside
`N` and beside `J`.  The unit and the counit whisker into it through the arrows of the pasting of
length seven, so that their composite is split.

## Main results

* `HigherCat.PointedMorita.MorphismDuals.exists_left_zigzag`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

namespace MorphismDuals

open SquareData SquareCalculus

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- The second zigzag, on a chain of `M`, the adjoint, `M` and the adjoint. -/
theorem exists_left_zigzag (h : MorphismDuals DA DB M σM S T) (hT : C.toSquareData.HasTwists)
    {K : Chains DA DB M σM} (U : UnitData K T) (V : CounitData K S) :
    ∃ Ω : C.Ob 4, C.res (vtx ![0, 1, 2, 3]) Ω = C.res (vtx ![0, 1, 4, 5]) K.WB ∧
      C.res (vtx ![2, 3, 4]) Ω = C.res (vtx ![0, 1, 2]) Ω ∧
      ∃ W W' : C.Mor 2,
        C.src W = C.res (vtx ![3, 3, 4]) Ω ∧ C.tgt W = C.res (vtx ![1, 3, 4]) Ω ∧
        C.resM (vtx ![0, 1]) W = U.unit ∧ C.IsOne (C.resM (vtx ![1, 2]) W) ∧
        C.src W' = C.res (vtx ![1, 2, 4]) Ω ∧ C.tgt W' = C.res (vtx ![1, 2, 2]) Ω ∧
        C.IsOne (C.resM (vtx ![0, 1]) W') ∧ C.resM (vtx ![1, 2]) W' = V.counit ∧
        ∀ k, C.IsSplitEpi (C.comp (C.resM (vtx ![0, 2]) W) (C.resM (vtx ![0, 2]) W') k) := by
  obtain ⟨N₀, -, -, -⟩ := K.res_N h
  obtain ⟨-, -, WB₄₅, -⟩ := K.res_WB h
  have WB₄ : C.res (vtx ![4]) K.WB = A := by
    rw [← C.res_res_eq (vtx ![0]) (vtx ![4, 5]) (by decide), WB₄₅, h.M₀]
  have WB₅ : C.res (vtx ![5]) K.WB = B := by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![4, 5]) (by decide), WB₄₅, h.M₁]
  have J₂ : C.res (vtx ![2]) K.J = C.unit 0 := by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![1, 2]) (by decide), K.J₁₂, DB.res_one_e₁]
  -- the chain
  obtain ⟨Φ, Φ₁, Φ₂⟩ := C.exists_glue
    (isCover_interval' (n := 5) (θ := vtx (m := 4) ![0, 1, 2, 3, 4])
      (φ := vtx (m := 4) ![1, 2, 3, 4, 5]) (γ := vtx (m := 3) ![1, 2, 3, 4])
      (δ := vtx (m := 3) ![0, 1, 2, 3]) 1 3 1 rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (C.ten (C.res (vtx ![1, 2, 4, 5, 5]) K.WB) (C.res (vtx ![0, 0, 0, 0, 2]) K.N))
    (C.ten (C.res (vtx ![0, 2, 2, 2, 2]) K.J) (C.res (vtx ![0, 0, 1, 3, 4]) K.WB)) (by
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [← C.res_res_eq (vtx ![0, 2, 3, 3]) (vtx ![2, 3, 4, 5])
          (φ := vtx ![2, 4, 5, 5]) (by decide) K.WB, K.WB_back,
        ← C.res_res_eq (vtx ![0, 0, 1, 3]) (vtx ![0, 1, 2, 3, 5])
          (φ := vtx ![0, 0, 1, 3]) (by decide) K.WB, K.WB_front,
        C.res_res_eq _ _ (show _ = vtx ![0, 0, 1, 3] by decide) K.WBz,
        ← C.res_res_eq (vtx ![0, 0, 1, 3]) (vtx ![0, 1, 2, 3, 4])
          (φ := vtx ![0, 0, 1, 3]) (by decide) K.WBz, K.WBz_front]
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val,
        C.ten_assoc])
  obtain ⟨Ω, Ω₁, Ω₂⟩ := C.exists_glue
    (isCover_interval' (n := 4) (θ := vtx (m := 3) ![0, 1, 2, 3]) (φ := vtx (m := 3) ![1, 2, 3, 4])
      (γ := vtx (m := 2) ![1, 2, 3]) (δ := vtx (m := 2) ![0, 1, 2]) 1 2 1 rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (C.res (vtx ![0, 1, 4, 5]) K.WB) (C.res (vtx ![0, 2, 3, 5]) Φ) (by
      rw [C.res_res_eq _ _ (show _ = vtx ![1, 4, 5] by decide) K.WB,
        C.res_res_eq _ _ (show _ = vtx ![0, 2, 3] ≫ vtx ![0, 1, 2, 3, 4] by decide) Φ,
        ← C.res_res _ _ Φ, Φ₁]
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [C.res_eq_deg (vtx ![0, 0, 0]) (vtx ![0]) (by decide) K.N, N₀, C.deg_unit, C.ten_unit])
  have Ω₂₃₄ : C.res (vtx ![2, 3, 4]) Ω = C.res (vtx ![0, 1, 2]) Ω := by
    rw [C.res_congr (show _ = vtx ![1, 2, 3] ≫ vtx ![1, 2, 3, 4] by decide) Ω, ← C.res_res, Ω₂,
      C.res_res_eq _ _ (show _ = vtx ![1, 2, 4] ≫ vtx ![1, 2, 3, 4, 5] by decide) Φ, ← C.res_res,
      Φ₂, C.res_congr (show _ = vtx ![0, 1, 2] ≫ vtx ![0, 1, 2, 3] by decide) Ω, ← C.res_res, Ω₁]
    simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![2, 2, 2]) (vtx ![2]) (by decide) K.J, J₂, C.deg_unit, C.unit_ten]
  have resΩ : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋3⦌),
      C.res (θ ≫ vtx ![1, 2, 3, 4]) Ω = C.res (θ ≫ vtx ![0, 2, 3, 5]) Φ := fun θ => by
    rw [← C.res_res, Ω₂, C.res_res]
  -- the pasting, and the comparison of the two presentations
  obtain ⟨F, G, k, G₁, G₂, F₀₆, F₆₇, G₀₁, G₁₇, hcore⟩ := h.exists_left_core hT U V
  have e₀₁₂ : C.res (vtx ![0, 1, 2]) (C.res (vtx ![0, 1, 6, 7]) (C.src G)) =
      C.res (vtx ![0, 1, 2]) (C.res (vtx ![0, 1, 4, 5]) Φ) := by
    rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 6] ≫ vtx ![0, 1, 2, 3, 4, 5, 6] by decide),
      ← C.res_res, G₁,
      C.res_res_eq _ _ (show _ = vtx ![0, 1, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide) Φ,
      ← C.res_res _ _ Φ, Φ₁]
    simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [← C.res_res_eq (vtx ![1, 2, 4]) (vtx ![0, 1, 2, 3, 5]) (φ := vtx ![1, 2, 5]) (by decide)
      K.WB, K.WB_front, C.res_res_eq _ _ (show _ = vtx ![1, 2, 5] by decide)]
  have e₁₂₃ : C.res (vtx ![1, 2, 3]) (C.res (vtx ![0, 1, 6, 7]) (C.src G)) =
      C.res (vtx ![1, 2, 3]) (C.res (vtx ![0, 1, 4, 5]) Φ) := by
    rw [C.res_res_eq _ _ (show _ = vtx ![0, 5, 6] ≫ vtx ![1, 2, 3, 4, 5, 6, 7] by decide),
      ← C.res_res, G₂,
      C.res_res_eq _ _ (show _ = vtx ![0, 3, 4] ≫ vtx ![1, 2, 3, 4, 5] by decide) Φ,
      ← C.res_res _ _ Φ, Φ₂]
    simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [← C.res_res_eq (vtx ![0, 2, 3]) (vtx ![0, 2, 3, 4, 5]) (φ := vtx ![0, 3, 4]) (by decide)
      K.WA, K.WA_back, C.res_res_eq _ _ (show _ = vtx ![0, 3, 4] by decide)]
  obtain ⟨ι, ιs, ιt, ι₁, ι₂⟩ := C.exists_lift isCover_three_middle
    (C.res (vtx ![0, 1, 6, 7]) (C.src G)) (C.res (vtx ![0, 1, 4, 5]) Φ)
    (C.one (C.res (vtx ![0, 1, 2]) (C.res (vtx ![0, 1, 6, 7]) (C.src G))))
    (C.one (C.res (vtx ![1, 2, 3]) (C.res (vtx ![0, 1, 6, 7]) (C.src G))))
    (C.src_one _) (by rw [C.tgt_one, e₀₁₂]) (C.src_one _) (by rw [C.tgt_one, e₁₂₃]) (by
      simp only [C.resM_one, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val])
  have ιiso : C.IsIso ι := C.isIso_of_cover isCover_three_middle ι (ι₁ ▸ C.isIso_one _)
    (ι₂ ▸ C.isIso_one _)
  obtain ⟨ι', kι, kι', -, eι, -, ιone⟩ := ιiso.exists_inverse
  have ιsides : C.IsOne (C.resM (vtx ![0, 2]) ι) ∧ C.IsOne (C.resM (vtx ![2, 3]) ι) ∧
      C.IsOne (C.resM (vtx ![0, 1]) ι) ∧ C.IsOne (C.resM (vtx ![1, 3]) ι) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [C.resM_congr (show _ = vtx ![0, 2] ≫ vtx ![0, 1, 2] by decide) ι, ← C.resM_resM, ι₁]
      exact (isOne_one _).resM _
    · rw [C.resM_congr (show _ = vtx ![1, 2] ≫ vtx ![1, 2, 3] by decide) ι, ← C.resM_resM, ι₂]
      exact (isOne_one _).resM _
    · rw [C.resM_congr (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide) ι, ← C.resM_resM, ι₁]
      exact (isOne_one _).resM _
    · rw [C.resM_congr (show _ = vtx ![0, 2] ≫ vtx ![1, 2, 3] by decide) ι, ← C.resM_resM, ι₂]
      exact (isOne_one _).resM _
  -- the whiskering of the unit
  have kF : C.tgt (C.resM (vtx ![0, 6, 7]) F) = C.src (C.resM (vtx ![0, 2, 3]) ι) := by
    rw [C.tgt_resM, k, C.src_resM, ιs, C.res_res_eq _ _ (show _ = vtx ![0, 6, 7] by decide)]
  let g₁ := C.tenM (C.resM (vtx ![1, 5, 5]) U.U) (C.one (C.res (vtx ![0, 0, 2]) K.N))
  have eW : C.resM (vtx ![0, 1]) (C.comp _ _ kF) = C.resM (vtx ![0, 2]) g₁ := by
    obtain ⟨k', e⟩ := resM_comp_eq (vtx ![0, 1]) kF
      ((C.resM_resM_eq _ _ (show _ = vtx ![0, 6] by decide) F).trans F₀₆)
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 2] by decide) ι)
    rw [e, ιsides.1.comp_right]
    simp only [g₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
  obtain ⟨sW, sW₁, sW₂⟩ := C.exists_glue isCover_three_first (C.src (C.comp _ _ kF)) (C.src g₁)
    (by rw [← C.src_resM, eW, C.src_resM])
  obtain ⟨W₃, W₃s, W₃t, W₃₁, W₃₂⟩ := C.exists_lift isCover_three_first sW
    (C.res (vtx ![0, 3, 4, 5]) Φ) (C.comp _ _ kF) g₁ sW₁.symm
    (by
      rw [C.tgt_comp, C.tgt_resM, ιt, C.res_res_eq _ _ (show _ = vtx ![0, 4, 5] by decide),
        C.res_res_eq _ _ (show _ = vtx ![0, 4, 5] by decide)])
    sW₂.symm
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 3, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide) Φ,
        ← C.res_res _ _ Φ, Φ₁]
      simp only [g₁, C.tgt_tenM, C.tgt_resM, C.tgt_one, U.tgt_U, C.res_ten, C.res_res,
        vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [← C.res_res_eq (vtx ![1, 4, 4]) (vtx ![0, 1, 2, 3, 5]) (φ := vtx ![1, 5, 5]) (by decide)
        K.WB, K.WB_front, C.res_res_eq _ _ (show _ = vtx ![1, 5, 5] by decide)])
    eW
  have W₃v : C.IsOne (C.resM (vtx ![1]) W₃) := by
    rw [C.resM_congr (show _ = vtx ![1] ≫ vtx ![0, 1, 2] by decide) W₃, ← C.resM_resM, W₃₂]
    simp only [g₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    exact U.U_sides.2.tenM (isOne_one _)
  have W₃iso : C.IsIso (C.resM (vtx ![1, 3]) W₃) := by
    have : C.IsIso (C.resM (vtx ![1, 2, 3]) W₃) := by
      refine C.isIso_of_cover isCover_two _ ?_ ?_
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![0, 1, 2] by decide), ← C.resM_resM,
          W₃₂]
        simp only [g₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.resM_eq_degM (vtx ![5, 5]) (vtx ![5]) (by decide)]
        exact (U.U_sides.2.resM _).isIso.tenM (C.isIso_one _)
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![0, 2, 3] by decide), ← C.resM_resM,
          W₃₁]
        refine (IsOne.resM_comp _ kF ?_ ?_).isIso
        · rw [C.resM_resM_eq _ _ (show _ = vtx ![6, 7] by decide)]
          exact F₆₇
        · rw [C.resM_resM_eq _ _ (show _ = vtx ![2, 3] by decide)]
          exact ιsides.2.1
    have e := this.resM (vtx ![0, 2])
    rwa [C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide)] at e
  obtain ⟨w', kw, kw', w'iso, -, ew', wone⟩ := W₃iso.exists_inverse
  obtain ⟨α, αs, αt, α₁, α₂⟩ := C.exists_lift isCover_two (C.res (vtx ![3, 3, 5]) Φ)
    (C.res (vtx ![0, 1, 3]) sW) U.κ w'
    (by
      rw [U.src_κ, C.res_res_eq _ _ (show _ = vtx ![3, 3] by decide),
        C.res_eq_deg (vtx ![3, 3]) (vtx ![3]) (by decide),
        ← C.res_res_eq (vtx ![3]) (vtx ![0, 1, 2, 3, 4]) (φ := vtx ![3]) (by decide) Φ, Φ₁,
        C.res_ten, C.res_res_eq _ _ (show _ = vtx ![5] by decide), WB₅,
        C.res_res_eq _ _ (show _ = vtx ![0] by decide), N₀, C.ten_unit])
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide), ← C.res_res, sW₂,
        U.tgt_κ]
      simp only [g₁, C.src_tenM, C.src_resM, C.src_one, C.res_ten, C.res_res, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide) K.N, N₀, C.deg_unit, C.ten_unit])
    (by
      rw [← kw, C.tgt_resM, W₃t, C.res_res_eq _ _ (show _ = vtx ![3, 5] by decide),
        C.res_res_eq _ _ (show _ = vtx ![3, 5] by decide)])
    (by rw [kw', C.src_resM, W₃s, C.res_res_eq _ _ (show _ = vtx ![1, 3] by decide)])
    (by
      refine U.κ_sides.2.eq (wone _ ?_) ?_
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![1] by decide)]
        exact W₃v
      · rw [C.tgt_resM, C.tgt_resM, U.tgt_κ, kw', C.src_resM, W₃s,
          C.res_res_eq _ _ (show _ = vtx ![5] by decide),
          C.res_res_eq _ _ (show _ = vtx ![1] ≫ vtx ![0, 1, 2] by decide), ← C.res_res, sW₂]
        simp only [g₁, C.src_tenM, C.src_resM, C.src_one, C.res_ten, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [N₀, C.ten_unit])
  have αiso : C.IsIso α := C.isIso_of_cover isCover_two α (α₁ ▸ U.isIso_κ) (α₂ ▸ w'iso)
  -- the whiskering of the counit
  have kG : C.tgt (C.resM (vtx ![0, 1, 3]) ι') = C.src (C.resM (vtx ![0, 1, 7]) G) := by
    rw [C.tgt_resM, kι', ιs, C.src_resM, C.res_res_eq _ _ (show _ = vtx ![0, 1, 7] by decide)]
  let g₂ := C.tenM (C.one (C.res (vtx ![0, 2, 2]) K.J)) (C.resM (vtx ![0, 0, 4]) V.RA)
  have eV : C.resM (vtx ![1, 2]) (C.comp _ _ kG) = C.resM (vtx ![0, 2]) g₂ := by
    obtain ⟨k', e⟩ := resM_comp_eq (vtx ![1, 2]) kG
      (C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide) ι')
      ((C.resM_resM_eq _ _ (show _ = vtx ![1, 7] by decide) G).trans G₁₇)
    rw [e, (ιone _ ιsides.2.2.2).comp_left]
    simp only [g₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
  obtain ⟨tV, tV₁, tV₂⟩ := C.exists_glue isCover_three_second (C.tgt (C.comp _ _ kG)) (C.tgt g₂)
    (by rw [← C.tgt_resM, eV, C.tgt_resM])
  obtain ⟨V₃, V₃s, V₃t, V₃₁, V₃₂⟩ := C.exists_lift isCover_three_second
    (C.res (vtx ![0, 1, 2, 5]) Φ) tV (C.comp _ _ kG) g₂
    (by
      rw [C.src_comp, C.src_resM, ← kι, ιt, C.res_res_eq _ _ (show _ = vtx ![0, 1, 5] by decide),
        C.res_res_eq _ _ (show _ = vtx ![0, 1, 5] by decide)])
    tV₁.symm
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 4] ≫ vtx ![1, 2, 3, 4, 5] by decide) Φ,
        ← C.res_res _ _ Φ, Φ₂]
      simp only [g₂, C.src_tenM, C.src_resM, C.src_one, V.src_RA, C.res_ten, C.res_res,
        vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [← C.res_res_eq (vtx ![0, 0, 3]) (vtx ![0, 2, 3, 4, 5]) (φ := vtx ![0, 0, 4]) (by decide)
        K.WA, K.WA_back, C.res_res_eq _ _ (show _ = vtx ![0, 0, 4] by decide)])
    tV₂.symm eV
  have V₃v : C.IsOne (C.resM (vtx ![2]) V₃) := by
    rw [C.resM_congr (show _ = vtx ![1] ≫ vtx ![1, 2, 3] by decide) V₃, ← C.resM_resM, V₃₂]
    simp only [g₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    exact (isOne_one _).tenM V.RA_sides.1
  have V₃iso : C.IsIso (C.resM (vtx ![0, 2]) V₃) := by
    have : C.IsIso (C.resM (vtx ![0, 1, 2]) V₃) := by
      refine C.isIso_of_cover isCover_two _ ?_ ?_
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 3] by decide), ← C.resM_resM,
          V₃₁]
        refine (IsOne.resM_comp _ kG ?_ ?_).isIso
        · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide)]
          exact ιone _ ιsides.2.2.1
        · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide)]
          exact G₀₁
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![1, 2, 3] by decide), ← C.resM_resM,
          V₃₂]
        simp only [g₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.resM_eq_degM (vtx ![0, 0]) (vtx ![0]) (by decide)]
        exact (C.isIso_one _).tenM (V.RA_sides.1.resM _).isIso
    have e := this.resM (vtx ![0, 2])
    rwa [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] by decide)] at e
  obtain ⟨v', kv, kv', v'iso, ev, -, vone⟩ := V₃iso.exists_inverse
  have tV₂₃ : C.res (vtx ![2, 3]) tV = C.res (vtx ![0, 2]) V.L := by
    rw [C.res_congr (show _ = vtx ![1, 2] ≫ vtx ![1, 2, 3] by decide) tV, ← C.res_res, tV₂]
    simp only [g₂, C.tgt_tenM, C.tgt_resM, C.tgt_one, V.tgt_RA, C.res_ten, C.res_res, vtx_comp_vtx,
      comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![2, 2]) (vtx ![2]) (by decide) K.J, J₂, C.deg_unit, C.unit_ten]
  obtain ⟨β, βs, βt, β₁, β₂⟩ := C.exists_lift isCover_two (C.res (vtx ![0, 2, 3]) tV)
    (C.res (vtx ![0, 2, 2]) Φ) v' V.κ
    (by rw [← kv, C.tgt_resM, V₃t, C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide)])
    (by
      rw [kv', C.src_resM, V₃s, C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide),
        C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide)])
    (by rw [V.src_κ, C.res_res_eq _ _ (show _ = vtx ![2, 3] by decide), tV₂₃])
    (by
      rw [V.tgt_κ, C.res_res_eq _ _ (show _ = vtx ![2, 2] by decide),
        C.res_eq_deg (vtx ![2, 2]) (vtx ![2]) (by decide),
        ← C.res_res_eq (vtx ![2]) (vtx ![0, 1, 2, 3, 4]) (φ := vtx ![2]) (by decide) Φ, Φ₁,
        C.res_ten, C.res_res_eq _ _ (show _ = vtx ![4] by decide), WB₄,
        C.res_res_eq _ _ (show _ = vtx ![0] by decide), N₀, C.ten_unit])
    (by
      refine (vone _ ?_).eq ?_ ?_
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![2] by decide)]
        exact V₃v
      · exact V.κ_sides.1
      · rw [C.tgt_resM, C.tgt_resM, kv', V.tgt_κ, C.res_deg, C.deg_zero, C.src_resM, V₃s,
          C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide) Φ,
          C.res_res_eq _ _ (show _ = vtx ![2] by decide) Φ,
          ← C.res_res_eq (vtx ![2]) (vtx ![0, 1, 2, 3, 4]) (φ := vtx ![2]) (by decide) Φ, Φ₁,
          C.res_ten, C.res_res_eq _ _ (show _ = vtx ![4] by decide), WB₄,
          C.res_res_eq _ _ (show _ = vtx ![0] by decide), N₀, C.ten_unit])
  have βiso : C.IsIso β := C.isIso_of_cover isCover_two β (β₁ ▸ v'iso) (β₂ ▸ V.isIso_κ)
  -- the two whiskerings
  have kα : C.tgt α = C.src (C.resM (vtx ![0, 1, 3]) W₃) := by rw [αt, C.src_resM, W₃s]
  have kβ : C.tgt (C.resM (vtx ![0, 2, 3]) V₃) = C.src β := by rw [C.tgt_resM, V₃t, βs]
  refine ⟨Ω, Ω₁, Ω₂₃₄, C.comp α _ kα, C.comp _ β kβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k₀ => ?_⟩
  · rw [C.src_comp, αs, C.res_congr (show _ = vtx ![2, 2, 3] ≫ vtx ![1, 2, 3, 4] by decide) Ω,
      resΩ]
    exact C.res_congr (by decide) Φ
  · rw [C.tgt_comp, C.tgt_resM, W₃t, C.res_res,
      C.res_congr (show _ = vtx ![0, 2, 3] ≫ vtx ![1, 2, 3, 4] by decide) Ω, resΩ]
    exact C.res_congr (by decide) Φ
  · obtain ⟨k', e⟩ := resM_comp_eq (vtx ![0, 1]) kα α₁
      (show C.resM (vtx ![0, 1]) (C.resM (vtx ![0, 1, 3]) W₃) = C.resM (vtx ![1, 5]) U.U by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide), ← C.resM_resM,
          W₃₂]
        simp only [g₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide) K.N, N₀, C.deg_unit, C.tenM_unit])
    exact e
  · obtain ⟨k', e⟩ := resM_comp_eq (vtx ![1, 2]) kα α₂
      (C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide) W₃)
    exact .of_eq (e.trans ew')
  · rw [C.src_comp, C.src_resM, V₃s, C.res_res,
      C.res_congr (show _ = vtx ![0, 1, 3] ≫ vtx ![1, 2, 3, 4] by decide) Ω, resΩ]
    exact C.res_congr (by decide) Φ
  · rw [C.tgt_comp, βt, C.res_congr (show _ = vtx ![0, 1, 1] ≫ vtx ![1, 2, 3, 4] by decide) Ω,
      resΩ]
    exact C.res_congr (by decide) Φ
  · obtain ⟨k', e⟩ := resM_comp_eq (vtx ![0, 1]) kβ
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 2] by decide) V₃) β₁
    exact .of_eq (e.trans ev)
  · obtain ⟨k', e⟩ := resM_comp_eq (vtx ![1, 2]) kβ
      (show C.resM (vtx ![1, 2]) (C.resM (vtx ![0, 2, 3]) V₃) = C.resM (vtx ![0, 4]) V.RA by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![1, 2, 3] by decide), ← C.resM_resM,
          V₃₂]
        simp only [g₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.res_eq_deg (vtx ![2, 2]) (vtx ![2]) (by decide) K.J, J₂, C.deg_unit, C.unit_tenM])
      β₂
    exact e
  · -- the composite
    obtain ⟨a₁, eW₁⟩ := resM_comp_eq (vtx ![0, 2]) kF
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 7] by decide) F)
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 3] by decide) ι)
    obtain ⟨a₂, eV₁⟩ := resM_comp_eq (vtx ![0, 2]) kG
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 3] by decide) ι')
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 7] by decide) G)
    obtain ⟨a₃, eA⟩ := resM_comp_eq (vtx ![0, 2]) kα rfl
      (show C.resM (vtx ![0, 2]) (C.resM (vtx ![0, 1, 3]) W₃) = C.comp _ _ a₁ by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![0, 2, 3] by decide), ← C.resM_resM,
          W₃₁, eW₁])
    obtain ⟨a₄, eB⟩ := resM_comp_eq (vtx ![0, 2]) kβ
      (show C.resM (vtx ![0, 2]) (C.resM (vtx ![0, 2, 3]) V₃) = C.comp _ _ a₂ by
        rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![0, 1, 3] by decide), ← C.resM_resM,
          V₃₁, eV₁]) rfl
    have k₁ := k₀
    rw [eA, eB, C.tgt_comp, C.src_comp] at k₁
    obtain ⟨a₅, ei⟩ := resM_comp_eq (vtx ![0, 3]) kι rfl rfl
    rw [eι, C.resM_one] at ei
    obtain ⟨a₆, ec⟩ := resM_comp_eq (vtx ![0, 7]) k rfl rfl
    have emid : C.comp (C.comp _ _ a₁) (C.comp _ _ a₂) k₁ =
        C.resM (vtx ![0, 7]) (C.comp F G k) := by
      rw [ec, C.assoc _ _ _ a₁ (a₅.trans (C.src_comp _ _ a₂).symm)]
      refine C.comp_congr rfl ?_ _
      rw [← C.assoc _ _ _ a₅ a₂]
      exact (IsOne.of_eq ei.symm).comp_left _
    rw [C.comp_congr eA eB k₀, C.assoc _ _ _ a₃ (k₁.trans (C.src_comp _ _ a₄).symm),
      C.comp_congr rfl (C.assoc _ _ _ k₁ a₄).symm]
    refine IsSplitEpi.comp_of_isIso ?_ (αiso.resM _) _
    exact (emid ▸ hcore : C.IsSplitEpi _).comp_isIso (βiso.resM _) _

end MorphismDuals

end HigherCat.PointedMorita
