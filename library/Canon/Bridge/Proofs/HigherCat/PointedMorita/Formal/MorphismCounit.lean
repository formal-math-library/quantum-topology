import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismUnit

/-!
# The counit of the adjunction of a morphism

The square over the evaluations, between the binding squares of the evaluations at the two ends,
contracts the chain of `M`, the adjoint and `M` from the start: onto a composite of the companions
at the source followed by `M`, which contracts to the identity.

## Main definitions and results

* `HigherCat.PointedMorita.MorphismDuals.CounitData`, with
  `HigherCat.PointedMorita.MorphismDuals.nonempty_counitData`.
* `HigherCat.PointedMorita.MorphismDuals.CounitData.counit`: the counit.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

namespace MorphismDuals

open SquareData

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- The contractions of the two chains at the evaluations, and of their target. -/
structure CounitData (K : Chains DA DB M σM) (S : C.Mor 1) : Type u where
  /-- A composite of the companions at the source followed by `M`. -/
  L : C.Ob 3
  /-- The contraction with the square on `B ⊗ σB ⊗ M` late. -/
  Rz : C.Mor 5
  /-- The contraction. -/
  RA : C.Mor 5
  /-- The contraction of the companions. -/
  κ : C.Mor 1
  L₂₃ : C.res (vtx ![2, 3]) L = M
  src_Rz : C.src Rz = C.res (vtx ![0, 1, 1, 3, 4, 5]) K.WAz
  tgt_Rz : C.tgt Rz = C.res (vtx ![0, 1, 2, 2, 3, 3]) L
  src_RA : C.src RA = C.res (vtx ![0, 1, 1, 3, 4, 5]) K.WA
  tgt_RA : C.tgt RA = C.res (vtx ![0, 1, 2, 2, 2, 3]) L
  RA_front : C.resM (vtx ![0, 1, 2, 3, 5]) RA = C.resM (vtx ![0, 1, 2, 3, 5]) Rz
  Rz₀₁ : C.resM (vtx ![0, 1]) Rz = C.one (C.ten (C.deg 1 A) DA.c₁)
  Rz₁₂ : C.resM (vtx ![1, 2]) Rz = C.tenM DA.b' (C.one (C.deg 1 A))
  Rz_mid : C.resM (vtx ![2, 3, 4]) Rz =
    C.tenM (C.resM (vtx ![0, 1, 1]) S) (C.one (C.res (vtx ![0, 0, 1]) M))
  Rz_back : C.resM (vtx ![3, 4, 5]) Rz =
    C.tenM (C.resM (vtx ![0, 0, 1]) DB.b) (C.one (C.res (vtx ![0, 1, 1]) M))
  RA_back : C.resM (vtx ![3, 4, 5]) RA =
    C.tenM (C.resM (vtx ![0, 1, 1]) DB.b) (C.one (C.res (vtx ![0, 0, 1]) M))
  src_κ : C.src κ = C.res (vtx ![0, 2]) L
  tgt_κ : C.tgt κ = C.deg 1 A
  isIso_κ : C.IsIso κ
  κ_sides : C.IsOne (C.resM (vtx ![0]) κ) ∧ C.IsOne (C.resM (vtx ![1]) κ)

/-- The counit data exist. -/
theorem nonempty_counitData (h : MorphismDuals DA DB M σM S T) (K : Chains DA DB M σM) :
    Nonempty (CounitData K S) := by
  obtain ⟨KA, A₁, A₂⟩ := C.exists_glue isCover_two (C.ten (C.deg 1 A) DA.c₁)
    (C.ten DA.e₁ (C.deg 1 A)) (by
      rw [C.res_ten, C.res_ten, C.res_deg, C.res_deg, C.deg_zero, DA.res_one_c₁, DA.res_zero_e₁,
        C.ten_assoc])
  obtain ⟨L, L_front, L₂₃⟩ := C.exists_glue isCover_three_front KA M (by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![1, 2]) (φ := vtx ![2]) (by decide) KA, A₂, C.res_ten,
      DA.res_one_e₁, C.res_deg, C.deg_zero, C.unit_ten, h.M₀])
  obtain ⟨H, Hs, Ht, H₁, H₂⟩ := C.exists_lift isCover_two
    (C.res (vtx ![0, 1, 1]) (C.ten (C.deg 1 A) DA.c₁)) KA (C.one (C.ten (C.deg 1 A) DA.c₁))
    (C.tenM DA.b' (C.one (C.deg 1 A)))
    (by rw [C.src_one, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id])
    (by rw [C.tgt_one, A₁])
    (by
      rw [C.src_tenM, C.src_one, DA.src_b', C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
        C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), C.res_ten, C.res_deg, C.deg_zero,
        DA.res_one_c₁, C.deg_ten, C.deg_ten, C.deg_ten, C.ten_assoc])
    (by rw [C.tgt_tenM, C.tgt_one, DA.tgt_b', A₂])
    (by
      simp only [C.resM_one, C.resM_tenM, DA.b'₀, C.tenM_one, C.res_ten, C.res_deg,
        C.deg_zero, DA.res_one_c₁, C.ten_assoc])
  obtain ⟨R₄, R₄s, R₄t, R₄_front, R₄_back⟩ := C.exists_lift
    (isCover_interval' (n := 4) (θ := vtx (m := 2) ![0, 1, 2]) (φ := vtx (m := 2) ![2, 3, 4])
      (γ := vtx (m := 0) ![2]) (δ := vtx (m := 0) ![0]) 2 0 2 rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (C.res (vtx ![0, 1, 1, 3, 4]) K.WAz) (C.res (vtx ![0, 1, 2, 2, 3]) L) H
    (C.tenM (C.resM (vtx ![0, 1, 1]) S) (C.one (C.res (vtx ![0, 0, 1]) M)))
    (by
      rw [Hs, C.res_res_eq _ _ (show _ = vtx ![0, 1, 1] ≫ vtx ![0, 1, 2, 3, 4] by decide),
        ← C.res_res, K.WAz_front]
      simp only [C.res_ten, C.res_res, C.res_deg, vtx_comp_vtx, comp_vecCons, comp_vecEmpty,
        Matrix.cons_val]
      rw [C.res_eq_deg (vtx ![0, 0, 0]) (vtx ![0]) (by decide), h.M₀,
        ← C.res_res_eq (vtx ![0, 1, 1]) (vtx ![0, 1]) (φ := vtx ![0, 1, 1]) (by decide) K.N,
        K.N₀₁])
    (by rw [Ht, C.res_res_eq _ _ (show _ = vtx ![0, 1, 2] by decide), L_front])
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![1, 3, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide),
        ← C.res_res, K.WAz_front]
      simp only [C.src_tenM, C.src_resM, C.src_one, h.src_S, C.res_ten, C.res_res, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val, K.N₁₂₃, C.ten_assoc])
    (by
      rw [C.tgt_tenM, C.tgt_one, C.tgt_resM, h.tgt_S, C.res_unit, C.unit_ten,
        C.res_res_eq _ _ (show _ = vtx ![0, 0, 1] ≫ vtx ![2, 3] by decide), ← C.res_res, L₂₃])
    (by
      rw [← C.resM_resM_eq (vtx ![1]) (vtx ![1, 2]) (φ := vtx ![2]) (by decide) H, H₂]
      simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, C.res_deg, C.deg_zero,
        vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [DA.b'₁, h.S₀, h.M₀])
  obtain ⟨Rz, src_Rz, tgt_Rz, Rz_front, Rz_back⟩ := C.exists_lift
    (isCover_interval' (n := 5) (θ := vtx (m := 4) ![0, 1, 2, 3, 4])
      (φ := vtx (m := 2) ![3, 4, 5]) (γ := vtx (m := 1) ![3, 4]) (δ := vtx (m := 1) ![0, 1])
      3 1 1 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide))
    (C.res (vtx ![0, 1, 1, 3, 4, 5]) K.WAz) (C.res (vtx ![0, 1, 2, 2, 3, 3]) L) R₄
    (C.tenM (C.resM (vtx ![0, 0, 1]) DB.b) (C.one (C.res (vtx ![0, 1, 1]) M)))
    (by rw [R₄s, C.res_res_eq _ _ (show _ = vtx ![0, 1, 1, 3, 4] by decide)])
    (by rw [R₄t, C.res_res_eq _ _ (show _ = vtx ![0, 1, 2, 2, 3] by decide)])
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![2, 3, 4] ≫ vtx ![0, 2, 3, 4, 5] by decide),
        ← C.res_res, K.WAz_back, C.res_res_eq _ _
          (show _ = vtx ![1, 2, 3] ≫ vtx ![2, 3, 4, 5] by decide), ← C.res_res, K.WBz_back]
      simp only [C.src_tenM, C.src_resM, C.src_one, DB.src_b, C.res_ten, C.res_res, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [← C.res_res_eq (vtx ![0, 0, 1]) (vtx ![1, 2]) (φ := vtx ![1, 1, 2]) (by decide) K.J,
        K.J₁₂])
    (by
      rw [C.tgt_tenM, C.tgt_one, C.tgt_resM, DB.tgt_b, C.res_unit, C.unit_ten,
        C.res_res_eq _ _ (show _ = vtx ![0, 1, 1] ≫ vtx ![2, 3] by decide), ← C.res_res, L₂₃])
    (by
      rw [← C.resM_resM_eq (vtx ![1, 2]) (vtx ![2, 3, 4]) (φ := vtx ![3, 4]) (by decide) R₄,
        R₄_back]
      simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
        comp_vecEmpty, Matrix.cons_val]
      rw [C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide), h.S₁,
        C.resM_eq_degM (vtx ![0, 0]) (vtx ![0]) (by decide), DB.b₀])
  obtain ⟨RA, src_RA, tgt_RA, RA_front, RA_back⟩ := C.exists_lift isCover_five_insert
    (C.res (vtx ![0, 1, 1, 3, 4, 5]) K.WA) (C.res (vtx ![0, 1, 2, 2, 2, 3]) L)
    (C.resM (vtx ![0, 1, 2, 3, 5]) Rz)
    (C.tenM (C.resM (vtx ![0, 1, 1]) DB.b) (C.one (C.res (vtx ![0, 0, 1]) M)))
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 1, 3, 4] ≫ vtx ![0, 1, 2, 3, 5] by decide),
        ← C.res_res, K.WA_front]
      simp only [C.src_resM, src_Rz, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty,
        Matrix.cons_val])
    (by
      simp only [C.tgt_resM, tgt_Rz, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty,
        Matrix.cons_val])
    (by
      rw [C.res_res_eq _ _ (show _ = vtx ![2, 3, 4] ≫ vtx ![0, 2, 3, 4, 5] by decide),
        ← C.res_res, K.WA_back, C.res_res_eq _ _
          (show _ = vtx ![1, 2, 3] ≫ vtx ![2, 3, 4, 5] by decide), ← C.res_res, K.WB_back]
      simp only [C.src_tenM, C.src_resM, C.src_one, DB.src_b, C.res_ten, C.res_res, vtx_comp_vtx,
        comp_vecCons, comp_vecEmpty, Matrix.cons_val]
      rw [← C.res_res_eq (vtx ![0, 1, 1]) (vtx ![1, 2]) (φ := vtx ![1, 2, 2]) (by decide) K.J,
        K.J₁₂])
    (by
      rw [C.tgt_tenM, C.tgt_one, C.tgt_resM, DB.tgt_b, C.res_unit, C.unit_ten,
        C.res_res_eq _ _ (show _ = vtx ![0, 0, 1] ≫ vtx ![2, 3] by decide), ← C.res_res, L₂₃])
    (by
      rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![3, 4, 5] by decide), ← C.resM_resM,
        Rz_back]
      simp only [C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
        comp_vecEmpty, Matrix.cons_val])
  obtain ⟨κ, κs, κt, κiso, κ₀, κ₁⟩ := DA.hasUnitPath.hasUnitComposite.exists_iso A₁ A₂
  refine ⟨⟨L, Rz, RA, κ, L₂₃, src_Rz, tgt_Rz, src_RA, tgt_RA, RA_front, ?_, ?_, ?_, Rz_back,
    RA_back, by rw [κs, ← L_front, C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide)], κt, κiso,
    .of_eq κ₀, .of_eq κ₁⟩⟩
  · rw [← H₁, ← R₄_front, ← Rz_front, C.resM_resM, C.resM_resM]
    exact C.resM_congr (by decide) Rz
  · rw [← H₂, ← R₄_front, ← Rz_front, C.resM_resM, C.resM_resM]
    exact C.resM_congr (by decide) Rz
  · rw [← R₄_back, ← Rz_front, C.resM_resM]
    exact C.resM_congr (by decide) Rz

namespace CounitData

variable {K : Chains DA DB M σM} (V : CounitData K S)

/-- The counit of the adjunction. -/
def counit : C.Mor 1 :=
  C.comp (C.resM (vtx ![0, 4]) V.RA) V.κ (by
    rw [C.tgt_resM, V.tgt_RA, V.src_κ, C.res_res_eq _ _ (show _ = vtx ![0, 2] by decide)])

/-- The source of the counit. -/
theorem src_counit : C.src V.counit = C.res (vtx ![0, 4]) K.WB := by
  rw [counit, C.src_comp, C.src_resM, V.src_RA,
    C.res_res_eq _ _ (show _ = vtx ![0, 3] ≫ vtx ![0, 2, 3, 4, 5] by decide), ← C.res_res,
    K.WA_back, C.res_res_eq _ _ (show _ = vtx ![0, 4] by decide)]

/-- The target of the counit. -/
theorem tgt_counit : C.tgt V.counit = C.deg 1 A :=
  (C.tgt_comp _ _ _).trans V.tgt_κ

/-- The contraction is an identity at the vertices `0` and `4`. -/
theorem RA_sides : C.IsOne (C.resM (vtx ![0]) V.RA) ∧ C.IsOne (C.resM (vtx ![4]) V.RA) := by
  constructor
  · rw [← C.resM_resM_eq (vtx ![0]) (vtx ![0, 1, 2, 3, 5]) (by decide), V.RA_front,
      C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![0, 1] by decide), ← C.resM_resM, V.Rz₀₁]
    exact (isOne_one _).resM _
  · rw [← C.resM_resM_eq (vtx ![1]) (vtx ![3, 4, 5]) (by decide), V.RA_back, C.resM_tenM,
      C.resM_resM_eq _ _ (show _ = vtx ![1] by decide), DB.b₁]
    exact (isOne_one _).tenM ((isOne_one _).resM _)

/-- The sides of the counit are identities. -/
theorem counit_sides :
    C.IsOne (C.resM (vtx ![0]) V.counit) ∧ C.IsOne (C.resM (vtx ![1]) V.counit) :=
  ⟨IsOne.resM_comp _ _ ((C.resM_resM_eq _ _
      (show vtx ![0] ≫ vtx ![0, 4] = vtx ![0] by decide) V.RA).symm ▸ V.RA_sides.1) V.κ_sides.1,
    IsOne.resM_comp _ _ ((C.resM_resM_eq _ _
      (show vtx ![1] ≫ vtx ![0, 4] = vtx ![4] by decide) V.RA).symm ▸ V.RA_sides.2) V.κ_sides.2⟩

end CounitData

end MorphismDuals

end HigherCat.PointedMorita
