import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismCounit

/-!
# The pasting of the second zigzag of a morphism

Tensored with the composites `N` and `J`, the arrows of the unit and of the counit compose to an
arrow between chains of length seven.  Its long edge is split, block by block: the square creating
a composite of companions at the source, the snake of the squares over the evaluations and
coevaluations, and the companions at the target.

## Main results

* `HigherCat.PointedMorita.MorphismDuals.exists_left_core`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

namespace MorphismDuals

open SquareData SquareCalculus

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- An edge and a 6-face of a 7-simplex overlapping in a 5-face. -/
theorem isCover_seven_overlap :
    IsCover (n := 7) (vtx (m := 6) ![0, 1, 2, 3, 4, 5, 6]) (vtx (m := 6) ![1, 2, 3, 4, 5, 6, 7])
      (vtx (m := 5) ![1, 2, 3, 4, 5, 6]) (vtx (m := 5) ![0, 1, 2, 3, 4, 5]) :=
  isCover_interval' 1 5 1 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- A 6-face and the last triangle of a 7-simplex. -/
theorem isCover_seven_back :
    IsCover (n := 7) (vtx (m := 6) ![0, 1, 2, 3, 4, 5, 6]) (vtx (m := 2) ![5, 6, 7])
      (vtx (m := 1) ![5, 6]) (vtx (m := 1) ![0, 1]) :=
  isCover_interval' 5 1 1 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- The first tetrahedron and a 6-face of a 7-simplex. -/
theorem isCover_seven_front :
    IsCover (n := 7) (vtx (m := 3) ![0, 1, 2, 3]) (vtx (m := 6) ![1, 2, 3, 4, 5, 6, 7])
      (vtx (m := 2) ![1, 2, 3]) (vtx (m := 2) ![0, 1, 2]) :=
  isCover_interval' 1 2 4 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- The pasting of the second zigzag has a split long edge. -/
theorem exists_left_core (h : MorphismDuals DA DB M σM S T) (hT : C.toSquareData.HasTwists)
    {K : Chains DA DB M σM} (U : UnitData K T) (V : CounitData K S) :
    ∃ (F G : C.Mor 7) (k : C.tgt F = C.src G),
      C.res (vtx ![0, 1, 2, 3, 4, 5, 6]) (C.src G) = C.ten
        (C.res (vtx ![1, 2, 2, 2, 4, 4, 5]) K.WBz) (C.res (vtx ![0, 0, 1, 1, 2, 2, 2]) K.N) ∧
      C.res (vtx ![1, 2, 3, 4, 5, 6, 7]) (C.src G) = C.ten
        (C.res (vtx ![0, 0, 0, 1, 1, 2, 2]) K.J) (C.res (vtx ![0, 1, 1, 3, 3, 3, 4]) K.WA) ∧
      C.resM (vtx ![0, 6]) F =
        C.tenM (C.resM (vtx ![1, 5]) U.U) (C.one (C.res (vtx ![0, 2]) K.N)) ∧
      C.IsOne (C.resM (vtx ![6, 7]) F) ∧ C.IsOne (C.resM (vtx ![0, 1]) G) ∧
      C.resM (vtx ![1, 7]) G =
        C.tenM (C.one (C.res (vtx ![0, 2]) K.J)) (C.resM (vtx ![0, 4]) V.RA) ∧
      C.IsSplitEpi (C.resM (vtx ![0, 7]) (C.comp F G k)) := by
  -- the restrictions of `M`, `N` and `J` in use
  have M₀₀ : C.res (vtx ![0, 0]) M = C.deg 1 A := by
    rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), h.M₀]
  have M₁₁ : C.res (vtx ![1, 1]) M = C.deg 1 B := by
    rw [C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), h.M₁]
  have N₂ : C.res (vtx ![2]) K.N = C.ten DB.σB A := by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![1, 2, 3]) (by decide), K.N₁₂₃, C.res_ten,
      C.res_res_eq _ _ (show _ = vtx ![1] by decide), C.res_res_eq _ _ (show _ = vtx ![0] by decide),
      h.σM₁, h.M₀]
  have N₁₂ : C.res (vtx ![1, 2]) K.N = C.ten σM (C.deg 1 A) := by
    rw [← C.res_res_eq (vtx ![0, 1]) (vtx ![1, 2, 3]) (φ := vtx ![1, 2]) (by decide), K.N₁₂₃,
      C.res_ten, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide),
      C.res_res_eq _ _ (show _ = vtx ![0, 0] by decide), C.res_vtx_id, M₀₀]
  have J₀ : C.res (vtx ![0]) K.J = C.ten B DA.σB := by
    rw [← C.res_res_eq (vtx ![0]) (vtx ![0, 1]) (by decide), K.J₀₁, C.res_ten, C.res_deg,
      C.deg_zero, h.σM₀]
  have J₁ : C.res (vtx ![1]) K.J = C.ten B DB.σB := by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![0, 1]) (by decide), K.J₀₁, C.res_ten, C.res_deg,
      C.deg_zero, h.σM₁]
  have RA₀₁ : C.resM (vtx ![0, 1]) V.RA = C.one (C.ten (C.deg 1 A) DA.c₁) := by
    rw [C.resM_congr (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2, 3, 5] by decide) V.RA, ← C.resM_resM,
      V.RA_front, C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide), V.Rz₀₁]
  have RA₁₂ : C.resM (vtx ![1, 2]) V.RA = C.tenM DA.b' (C.one (C.deg 1 A)) := by
    rw [C.resM_congr (show _ = vtx ![1, 2] ≫ vtx ![0, 1, 2, 3, 5] by decide) V.RA, ← C.resM_resM,
      V.RA_front, C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide), V.Rz₁₂]
  have RA₂₃ : C.resM (vtx ![2, 3]) V.RA = C.tenM S (C.one (C.deg 1 A)) := by
    rw [C.resM_congr (show _ = vtx ![2, 3] ≫ vtx ![0, 1, 2, 3, 5] by decide) V.RA, ← C.resM_resM,
      V.RA_front, C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![2, 3, 4] by decide),
      ← C.resM_resM, V.Rz_mid]
    simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.resM_vtx_id, M₀₀]
  have RA₃₄ : C.resM (vtx ![3, 4]) V.RA = C.tenM DB.b (C.one (C.deg 1 A)) := by
    rw [C.resM_congr (show _ = vtx ![0, 1] ≫ vtx ![3, 4, 5] by decide) V.RA, ← C.resM_resM,
      V.RA_back]
    simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.resM_vtx_id, M₀₀]
  have Hs : C.src (C.resM (vtx ![0, 1, 2]) V.RA) =
      C.res (vtx ![0, 1, 1]) (C.ten (C.deg 1 A) DA.c₁) := by
    rw [C.src_resM, V.src_RA,
      C.res_res_eq _ _ (show _ = vtx ![0, 1, 1] ≫ vtx ![0, 1, 2, 3, 5] by decide), ← C.res_res,
      K.WA_front, C.res_res_eq _ _ (show _ = vtx ![0, 1, 1] ≫ vtx ![0, 1, 2, 3, 4] by decide),
      ← C.res_res, K.WAz_front]
    simp only [C.res_ten, C.res_res, C.res_deg, vtx_comp_vtx, comp_vecCons, comp_vecEmpty,
      Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![0, 0, 0]) (vtx ![0]) (by decide), h.M₀,
      ← C.res_res_eq (vtx ![0, 1, 1]) (vtx ![0, 1]) (φ := vtx ![0, 1, 1]) (by decide) K.N, K.N₀₁]
  -- the middle chain
  obtain ⟨H, H₁, H₂⟩ := C.exists_glue isCover_seven_overlap
    (C.ten (C.res (vtx ![1, 2, 2, 2, 4, 4, 5]) K.WBz) (C.res (vtx ![0, 0, 1, 1, 2, 2, 2]) K.N))
    (C.ten (C.res (vtx ![0, 0, 0, 1, 1, 2, 2]) K.J) (C.res (vtx ![0, 1, 1, 3, 3, 3, 4]) K.WA)) (by
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [← C.res_res_eq (vtx ![0, 0, 0, 2, 2, 3]) (vtx ![2, 3, 4, 5])
          (φ := vtx ![2, 2, 2, 4, 4, 5]) (by decide) K.WBz, K.WBz_back,
        ← C.res_res_eq (vtx ![0, 1, 1, 3, 3, 3]) (vtx ![0, 1, 2, 3, 5])
          (φ := vtx ![0, 1, 1, 3, 3, 3]) (by decide) K.WA, K.WA_front,
        C.res_res_eq _ _ (show _ = vtx ![0, 1, 1, 3, 3, 3] by decide) K.WAz,
        ← C.res_res_eq (vtx ![0, 1, 1, 3, 3, 3]) (vtx ![0, 1, 2, 3, 4])
          (φ := vtx ![0, 1, 1, 3, 3, 3]) (by decide) K.WAz, K.WAz_front]
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val,
        C.ten_assoc])
  -- the unit beside `N`
  let f := C.tenM (C.resM (vtx ![1, 2, 2, 2, 3, 4, 5]) U.U)
    (C.one (C.res (vtx ![0, 0, 1, 1, 2, 2, 2]) K.N))
  have ft : C.tgt f = C.res (vtx ![0, 1, 2, 3, 4, 5, 6]) H := by
    rw [H₁]
    simp only [f, C.tgt_tenM, C.tgt_resM, C.tgt_one, U.tgt_U, C.res_res, vtx_comp_vtx,
      comp_vecCons, comp_vecEmpty, Matrix.cons_val]
  have fe : C.resM (vtx ![5, 6]) f = C.resM (vtx ![0, 1]) (C.one (C.res (vtx ![5, 6, 7]) H)) := by
    refine IsOne.eq ?_ ((isOne_one _).resM _) ?_
    · simp only [f, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
        comp_vecEmpty, Matrix.cons_val]
      rw [U.U_back, C.tenM_one]
      exact isOne_one _
    · simp only [C.tgt_resM, ft, C.tgt_one, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty,
        Matrix.cons_val]
  obtain ⟨x, x₁, x₂⟩ := C.exists_glue isCover_seven_back (C.src f) (C.res (vtx ![5, 6, 7]) H)
    (by rw [← C.src_resM, fe, C.src_resM, C.src_one])
  obtain ⟨F, -, Ft, F₁, F₂⟩ := C.exists_lift isCover_seven_back x H f
    (C.one (C.res (vtx ![5, 6, 7]) H)) x₁.symm ft (by rw [C.src_one, x₂]) (C.tgt_one _) fe
  -- the block at the source
  let S₁ := C.tenM (C.resM (vtx ![0, 1, 1, 1]) DA.bc')
    (C.one (C.res (vtx ![0, 0, 1, 1]) DA.c₁))
  have x₁₂ : C.res (vtx ![1, 2]) (C.tgt S₁) =
      C.ten (C.deg 1 DA.σB) (C.ten (C.deg 1 A) DA.c₁) := by
    simp only [S₁, C.tgt_tenM, C.tgt_resM, C.tgt_one, DA.tgt_bc', C.res_ten, C.res_res,
      vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), DA.res_one_c₁, C.deg_ten, C.res_vtx_id,
      C.ten_assoc]
  let g₂ := C.tenM (C.one (C.deg 2 DA.σB)) (C.resM (vtx ![0, 1, 2]) V.RA)
  have g₂s : C.src g₂ = C.res (vtx ![1, 2, 3]) (C.tgt S₁) := by
    simp only [g₂, S₁, C.src_tenM, C.src_one, Hs, C.tgt_tenM, C.tgt_resM, C.tgt_one, DA.tgt_bc',
      C.res_ten, C.res_res, C.res_deg, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![1, 1, 1]) (vtx ![1]) (by decide), DA.res_one_c₁, C.deg_ten,
      C.ten_assoc]
  have e₁₂ : C.resM (vtx ![1, 2]) (C.one (C.res (vtx ![0, 1, 2]) (C.tgt S₁))) =
      C.resM (vtx ![0, 1]) g₂ := by
    rw [C.resM_one, C.res_res_eq _ _ (show _ = vtx ![1, 2] by decide), x₁₂, C.resM_tenM,
      C.resM_one, C.res_deg, C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide), RA₀₁, C.tenM_one]
  obtain ⟨y, y₁, y₂⟩ := C.exists_glue isCover_three_middle (C.res (vtx ![0, 1, 2]) (C.tgt S₁))
    (C.tgt g₂) (by rw [← C.tgt_resM (vtx ![0, 1]) g₂, ← e₁₂, C.tgt_resM, C.tgt_one])
  obtain ⟨S₂, S₂s, -, S₂₀, S₂₁⟩ := C.exists_lift isCover_three_middle (C.tgt S₁) y
    (C.one (C.res (vtx ![0, 1, 2]) (C.tgt S₁))) g₂ (C.src_one _) (by rw [C.tgt_one, y₁]) g₂s
    y₂.symm e₁₂
  have hS : C.tgt S₁ = C.src S₂ := S₂s.symm
  have hblock := DA.isSplitEpi_long_block hT Hs
    ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) V.RA).trans RA₀₁)
    ((C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide) V.RA).trans RA₁₂)
    (IsOne.of_eq S₂₀) S₂₁ hS
  -- the counit beside `J`
  let g := C.tenM (C.one (C.res (vtx ![0, 0, 0, 1, 1, 2, 2]) K.J))
    (C.resM (vtx ![0, 1, 2, 3, 3, 3, 4]) V.RA)
  have gs : C.src g = C.res (vtx ![1, 2, 3, 4, 5, 6, 7]) H := by
    rw [H₂]
    simp only [g, C.src_tenM, C.src_resM, C.src_one, V.src_RA, C.res_res, vtx_comp_vtx,
      comp_vecCons, comp_vecEmpty, Matrix.cons_val]
  let f' := C.tenM (C.one (C.deg 3 B)) S₂
  have f's : C.src f' = C.res (vtx ![0, 1, 2, 3]) H := by
    rw [C.res_congr (show _ = vtx ![0, 1, 2, 3] ≫ vtx ![0, 1, 2, 3, 4, 5, 6] by decide) H,
      ← C.res_res, H₁]
    simp only [f', S₁, C.src_tenM, C.src_one, S₂s, C.tgt_tenM, C.tgt_resM, C.tgt_one, DA.tgt_bc',
      C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [← C.res_res_eq (vtx ![1, 2, 2, 2]) (vtx ![0, 1, 2, 3, 4])
        (φ := vtx ![1, 2, 2, 2]) (by decide) K.WBz, K.WBz_front, C.res_ten,
      C.res_res_eq _ _ (show _ = vtx ![1, 1, 1, 1] by decide),
      C.res_eq_deg (vtx ![1, 1, 1, 1]) (vtx ![1]) (by decide), h.M₁,
      C.res_res_eq _ _ (show _ = vtx ![0, 1, 1, 1] by decide),
      ← C.res_res_eq (vtx ![0, 1, 1, 1]) (vtx ![0, 1]) (φ := vtx ![0, 1, 1, 1]) (by decide) K.N,
      ← C.res_res_eq (vtx ![0, 0, 1, 1]) (vtx ![0, 1]) (φ := vtx ![0, 0, 1, 1]) (by decide) K.N,
      K.N₀₁, C.ten_assoc]
  have fg : C.resM (vtx ![1, 2, 3]) f' = C.resM (vtx ![0, 1, 2]) g := by
    rw [C.resM_tenM, C.resM_one, C.res_deg, S₂₁]
    simp only [g, g₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![0, 0, 0]) (vtx ![0]) (by decide) K.J, J₀, C.deg_ten, ← C.tenM_one,
      C.tenM_assoc]
  obtain ⟨z, z₁, z₂⟩ := C.exists_glue isCover_seven_front (C.tgt f') (C.tgt g)
    (by rw [← C.tgt_resM, ← C.tgt_resM, fg])
  obtain ⟨G, Gs, -, G₁, G₂⟩ := C.exists_lift isCover_seven_front H z f' g f's z₁.symm gs z₂.symm fg
  have k : C.tgt F = C.src G := Ft.trans Gs.symm
  refine ⟨F, G, k, by rw [Gs, H₁], by rw [Gs, H₂], ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.resM_congr (show _ = vtx ![0, 6] ≫ vtx ![0, 1, 2, 3, 4, 5, 6] by decide) F,
      ← C.resM_resM, F₁]
    simp only [f, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
  · rw [C.resM_congr (show _ = vtx ![1, 2] ≫ vtx ![5, 6, 7] by decide) F, ← C.resM_resM, F₂]
    exact (isOne_one _).resM _
  · rw [C.resM_congr (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2, 3] by decide) G, ← C.resM_resM, G₁,
      C.resM_tenM, C.resM_congr (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide) S₂,
      ← C.resM_resM, S₂₀]
    exact ((isOne_one _).resM _).tenM ((isOne_one _).resM _)
  · rw [C.resM_congr (show _ = vtx ![0, 6] ≫ vtx ![1, 2, 3, 4, 5, 6, 7] by decide) G,
      ← C.resM_resM, G₂]
    simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
  -- the long edge, block by block
  let W := C.comp F G k
  have h₀₃ : C.IsSplitEpi (C.resM (vtx ![0, 3]) W) := by
    obtain ⟨k', e⟩ := resM_comp_eq (vtx ![0, 1, 2, 3]) k
      (show C.resM (vtx ![0, 1, 2, 3]) F = C.tenM (C.one (C.deg 3 B)) S₁ by
        rw [C.resM_congr (show _ = vtx ![0, 1, 2, 3] ≫ vtx ![0, 1, 2, 3, 4, 5, 6] by decide) F,
          ← C.resM_resM, F₁]
        simp only [f, S₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.resM_congr (show _ = vtx ![1, 2, 2, 2] ≫ vtx ![0, 1, 2, 3, 4] by decide) U.U,
          ← C.resM_resM, U.U_front]
        simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [C.res_eq_deg (vtx ![1, 1, 1, 1]) (vtx ![1]) (by decide), h.M₁,
          C.resM_congr (show _ = vtx ![0, 1, 1, 1] ≫ vtx ![0, 1] by decide) U.X, ← C.resM_resM,
          U.X₀₁, C.res_congr (show _ = vtx ![0, 0, 1, 1] ≫ vtx ![0, 1] by decide) K.N,
          ← C.res_res, K.N₀₁, C.tenM_assoc])
      G₁
    have e' : C.resM (vtx ![0, 3]) W =
        C.tenM (C.one (C.deg 1 B)) (C.resM (vtx ![0, 3]) (C.comp S₁ S₂ hS)) := by
      rw [C.resM_congr (show _ = vtx ![0, 3] ≫ vtx ![0, 1, 2, 3] by decide) W, ← C.resM_resM, e,
        ← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, C.src_one]) hS, C.resM_tenM, C.comp_one',
        C.resM_one, C.res_deg]
    rw [e']
    exact (C.isIso_one _).isSplitEpi.tenM hblock
  have h₃₄ : C.IsOne (C.resM (vtx ![3, 4]) W) := by
    obtain ⟨k', e⟩ := resM_comp_eq (vtx ![3, 4]) k
      (show C.resM (vtx ![3, 4]) F =
          C.tenM (C.tenM (C.one (C.deg 1 B)) (C.tenM T (C.one σM))) (C.one (C.deg 1 A)) by
        rw [C.resM_congr (show _ = vtx ![3, 4] ≫ vtx ![0, 1, 2, 3, 4, 5, 6] by decide) F,
          ← C.resM_resM, F₁]
        simp only [f, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.resM_congr (show _ = vtx ![2, 3] ≫ vtx ![0, 1, 2, 3, 4] by decide) U.U,
          ← C.resM_resM, U.U_front]
        simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₁₁, U.X₁₂, N₁₂, ← C.tenM_one σM, C.tenM_assoc, C.tenM_assoc, C.tenM_assoc])
      (show C.resM (vtx ![3, 4]) G =
          C.tenM (C.tenM (C.one (C.deg 1 B)) (C.tenM (C.one σM) S)) (C.one (C.deg 1 A)) by
        rw [C.resM_congr (show _ = vtx ![2, 3] ≫ vtx ![1, 2, 3, 4, 5, 6, 7] by decide) G,
          ← C.resM_resM, G₂]
        simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [K.J₀₁, RA₂₃, ← C.tenM_one (C.deg 1 B) σM, C.tenM_assoc, C.tenM_assoc, C.tenM_assoc])
    have hs : C.tgt (C.tenM T (C.one σM)) = C.src (C.tenM (C.one σM) S) := by
      rw [C.tgt_tenM, C.src_tenM, h.tgt_T, h.src_S, C.tgt_one, C.src_one, C.ten_assoc]
    obtain ⟨k'', e''⟩ := CompanionPair.whisker_comp hs (C.deg 1 B) (C.deg 1 A)
    rw [e, ← e'', h.snake']
    exact ((isOne_one _).tenM (isOne_one _)).tenM (isOne_one _)
  have h₄₇ : C.IsSplitEpi (C.resM (vtx ![4, 7]) W) := by
    have D := DB.companionPair'.whisker B A
    let T' := C.tenM (C.one (C.res (vtx ![0, 0, 1]) DB.e₁))
      (C.tenM (C.resM (vtx ![0, 1, 1]) DB.b) (C.one (C.deg 2 A)))
    have W₅₇ : C.resM (vtx ![5, 7]) W =
        C.tenM (C.one DB.e₁) (C.tenM DB.b (C.one (C.deg 1 A))) := by
      obtain ⟨k', e⟩ := resM_comp_eq (vtx ![5, 7]) k rfl
        (show C.resM (vtx ![5, 7]) G = C.tenM (C.one DB.e₁) (C.tenM DB.b (C.one (C.deg 1 A))) by
          rw [C.resM_congr (show _ = vtx ![4, 6] ≫ vtx ![1, 2, 3, 4, 5, 6, 7] by decide) G,
            ← C.resM_resM, G₂]
          simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
            comp_vecCons, comp_vecEmpty, Matrix.cons_val]
          rw [K.J₁₂, RA₃₄])
      rw [e]
      refine IsOne.comp_left ?_ _
      rw [C.resM_congr (show _ = vtx ![0, 2] ≫ vtx ![5, 6, 7] by decide) F, ← C.resM_resM, F₂]
      exact (isOne_one _).resM _
    have hZ : C.resM (vtx ![1, 2]) (C.resM (vtx ![4, 5, 7]) W) = C.resM (vtx ![0, 2]) T' := by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![5, 7] by decide), W₅₇]
      simp only [T', C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, C.res_deg, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [C.res_vtx_id, C.resM_vtx_id]
    obtain ⟨p, p₁, p₂⟩ := C.exists_glue isCover_three_second
      (C.src (C.resM (vtx ![4, 5, 7]) W)) (C.src T') (by rw [← C.src_resM, hZ, C.src_resM])
    obtain ⟨q, q₁, q₂⟩ := C.exists_glue isCover_three_second
      (C.tgt (C.resM (vtx ![4, 5, 7]) W)) (C.tgt T') (by rw [← C.tgt_resM, hZ, C.tgt_resM])
    obtain ⟨Z, -, -, Z₁, Z₂⟩ := C.exists_lift isCover_three_second p q _ T' p₁.symm q₁.symm
      p₂.symm q₂.symm hZ
    obtain ⟨k₄, e₄⟩ := resM_comp_eq (vtx ![4, 5]) k
      (show C.resM (vtx ![4, 5]) F = C.tenM (C.tenM (C.one (C.deg 1 B))
          (C.tenM DB.bc (C.one (C.deg 1 DB.σB)))) (C.one (C.deg 1 A)) by
        rw [C.resM_congr (show _ = vtx ![4, 5] ≫ vtx ![0, 1, 2, 3, 4, 5, 6] by decide) F,
          ← C.resM_resM, F₁]
        simp only [f, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.resM_congr (show _ = vtx ![3, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide) U.U,
          ← C.resM_resM, U.U_front]
        simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
          comp_vecEmpty, Matrix.cons_val]
        rw [M₁₁, U.X₂₃, C.res_eq_deg (vtx ![2, 2]) (vtx ![2]) (by decide), N₂, C.deg_ten,
          ← C.tenM_one, C.tenM_assoc, C.tenM_assoc, C.tenM_assoc])
      (show C.resM (vtx ![4, 5]) G = C.degM 1 (C.tenM (C.tenM (C.one B)
          (C.tenM (C.one DB.σB) DB.e)) (C.one A)) by
        rw [C.resM_congr (show _ = vtx ![3, 4] ≫ vtx ![1, 2, 3, 4, 5, 6, 7] by decide) G,
          ← C.resM_resM, G₂]
        simp only [g, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
          comp_vecCons, comp_vecEmpty, Matrix.cons_val]
        rw [C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), J₁,
          C.resM_congr (show _ = vtx ![0, 0] ≫ vtx ![3, 4] by decide) V.RA, ← C.resM_resM, RA₃₄,
          C.resM_tenM, C.resM_one, C.res_deg,
          C.resM_eq_degM (vtx ![0, 0]) (vtx ![0]) (by decide), DB.b₀]
        simp only [C.degM_tenM, C.degM_one, C.deg_ten, ← C.tenM_one, C.tenM_assoc])
    have Z₀₁ : C.resM (vtx ![0, 1]) (C.resM (vtx ![0, 1, 2]) Z) = C.comp _ _ k₄ := by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 3] by decide), ← C.resM_resM, Z₁,
        C.resM_resM_eq _ _ (show _ = vtx ![4, 5] by decide), e₄]
    have Z₁₂ : C.resM (vtx ![1, 2]) (C.resM (vtx ![0, 1, 2]) Z) =
        C.tenM (C.tenM (C.one (C.deg 1 B)) (C.tenM (C.one (C.deg 1 DB.σB)) DB.b))
          (C.one (C.deg 1 A)) := by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![1, 2, 3] by decide), ← C.resM_resM, Z₂]
      simp only [T', C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, C.res_deg, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), DB.res_zero_e₁, C.resM_vtx_id,
        C.deg_ten, ← C.tenM_one, C.tenM_assoc, C.tenM_assoc, C.tenM_assoc]
    have Z₀₂ : C.IsSplitEpi (C.resM (vtx ![0, 1]) (C.resM (vtx ![0, 2, 3]) Z)) := by
      have := D.isSplitEpi_long _ k₄ Z₀₁ Z₁₂
      simp only [C.resM_resM, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at this ⊢
      exact this
    have Z₂₃ : C.IsOne (C.resM (vtx ![1, 2]) (C.resM (vtx ![0, 2, 3]) Z)) := by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![1, 2, 3] by decide), ← C.resM_resM, Z₂]
      simp only [T', C.resM_tenM, C.resM_one, C.resM_resM, vtx_comp_vtx, comp_vecCons,
        comp_vecEmpty, Matrix.cons_val]
      rw [C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide), DB.b₁, C.degM_one]
      exact (isOne_one _).tenM ((isOne_one _).tenM (isOne_one _))
    have hZ' : C.IsSplitEpi (C.resM (vtx ![0, 2, 3]) Z) := by
      refine isSplitEpi_of_cover isCover_two (by decide) Z₀₂ Z₂₃.isIso.isSplitEpi ?_
      rw [C.resM_congr (show _ = vtx ![0] ≫ vtx ![1, 2] by decide), ← C.resM_resM]
      exact Z₂₃.resM _
    have e₀₃ := hZ'.resM (vtx ![0, 2])
    rwa [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![0, 1, 3] by decide), ← C.resM_resM, Z₁,
      C.resM_resM_eq _ _ (show _ = vtx ![4, 7] by decide)] at e₀₃
  have h₀₄ : C.IsSplitEpi (C.resM (vtx ![0, 4]) W) := by
    have : C.IsSplitEpi (C.resM (vtx ![0, 3, 4]) W) := by
      refine isSplitEpi_of_cover isCover_two (by decide) ?_ ?_ ?_
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 3] by decide)]
        exact h₀₃
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![3, 4] by decide)]
        exact h₃₄.isIso.isSplitEpi
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![3, 4] by decide), ← C.resM_resM]
        exact h₃₄.resM _
    have e := this.resM (vtx ![0, 2])
    rwa [C.resM_resM_eq _ _ (show _ = vtx ![0, 4] by decide)] at e
  have h₀₇ : C.IsSplitEpi (C.resM (vtx ![0, 4, 7]) W) := by
    refine isSplitEpi_of_cover isCover_two (by decide) ?_ ?_ ?_
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 4] by decide)]
      exact h₀₄
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![4, 7] by decide)]
      exact h₄₇
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![1] ≫ vtx ![3, 4] by decide), ← C.resM_resM]
      exact h₃₄.resM _
  have e := h₀₇.resM (vtx ![0, 2])
  rwa [C.resM_resM_eq _ _ (show _ = vtx ![0, 7] by decide)] at e

end MorphismDuals

end HigherCat.PointedMorita
