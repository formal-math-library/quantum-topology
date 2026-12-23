import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CompanionPair
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Twist

/-!
# The block of the companions at the source of a morphism

The left zigzag of a morphism out of `A` has at the end over `A` the square creating a composite
`c₁, e₁` beside a companion `c₁`.  It only has a left inverse by the companion algebra; it is
split epi because, after tensoring with `A`, it is the invertible pasting along the unit
composite, and the composite of `c₁ ⊗ σA` and `σA ⊗ e₁` has the identity as a retract.

## Main results

* `HigherCat.PointedMorita.ObjectDuals.isSplitEpi_long_block`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- Two triangles of a tetrahedron along an edge. -/
theorem isCover_three_middle :
    IsCover (n := 3) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 2) ![1, 2, 3]) (vtx (m := 1) ![1, 2])
      (vtx (m := 1) ![0, 1]) := by
  have h := IsCover.interval 1 1 1
  convert h using 1 <;> decide

/-- A triangle and an edge in a tetrahedron. -/
theorem isCover_three_front :
    IsCover (n := 3) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 1) ![2, 3]) (vtx (m := 0) ![2])
      (vtx (m := 0) ![0]) := by
  have h := IsCover.interval 2 0 1
  convert h using 1 <;> decide

/-- The first inner vertex of a tetrahedron, with the opposite face. -/
theorem isCover_three_first :
    IsCover (n := 3) (vtx (m := 2) ![0, 2, 3]) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 1) ![0, 1])
      (vtx (m := 1) ![0, 2]) := by
  have h := IsCover.insert (0 : Fin 2)
  convert h using 1 <;> decide

namespace ObjectDuals

open SquareData

variable {C : SquareCalculus.{u}} {P : PathClass C} {A : C.Ob 0} (D : ObjectDuals P A)

/-- The first vertex of the companion of the coevaluation. -/
theorem res_zero_c₁ : C.res (vtx ![0]) D.c₁ = C.unit 0 := by
  rw [← D.src_bc, ← C.src_resM, D.bc₀, D.src_c]

/-- The last vertex of the companion of the coevaluation. -/
theorem res_one_c₁ : C.res (vtx ![1]) D.c₁ = C.ten D.σB A := by
  rw [← D.src_bc, ← C.src_resM, D.bc₁, C.src_one]

/-- The first vertex of the companion of the evaluation. -/
theorem res_zero_e₁ : C.res (vtx ![0]) D.e₁ = C.ten A D.σB := by
  rw [← D.src_b, ← C.src_resM, D.b₀, D.src_e]

/-- The last vertex of the companion of the evaluation. -/
theorem res_one_e₁ : C.res (vtx ![1]) D.e₁ = C.unit 0 := by
  rw [← D.src_b, ← C.src_resM, D.b₁, C.src_one]

/-- The square creating a composite `c₁, e₁` beside `c₁` is split. -/
theorem isSplitEpi_long_block (hT : C.toSquareData.HasTwists) {H : C.Mor 2}
    (Hs : C.src H = C.res (vtx ![0, 1, 1]) (C.ten (C.deg 1 A) D.c₁))
    (H₁ : C.resM (vtx ![0, 1]) H = C.one (C.ten (C.deg 1 A) D.c₁))
    (H₂ : C.resM (vtx ![1, 2]) H = C.tenM D.b' (C.one (C.deg 1 A)))
    {S₂ : C.Mor 3} (S₂₀ : C.IsOne (C.resM (vtx ![0, 1, 2]) S₂))
    (S₂₁ : C.resM (vtx ![1, 2, 3]) S₂ = C.tenM (C.one (C.deg 2 D.σB)) H)
    (hS : C.tgt (C.tenM (C.resM (vtx ![0, 1, 1, 1]) D.bc')
      (C.one (C.res (vtx ![0, 0, 1, 1]) D.c₁))) = C.src S₂) :
    C.IsSplitEpi (C.resM (vtx ![0, 3]) (C.comp (C.tenM (C.resM (vtx ![0, 1, 1, 1]) D.bc')
      (C.one (C.res (vtx ![0, 0, 1, 1]) D.c₁))) S₂ hS)) := by
  let sA := C.ten D.σB A
  let S₁ := C.tenM (C.resM (vtx ![0, 1, 1, 1]) D.bc') (C.one (C.res (vtx ![0, 0, 1, 1]) D.c₁))
  let S := C.comp S₁ S₂ hS
  change C.IsSplitEpi (C.resM (vtx ![0, 3]) S)
  have hK : C.HasUnitComposite A (C.ten (C.deg 1 A) D.c₁) (C.ten D.e₁ (C.deg 1 A)) :=
    D.hasUnitPath.hasUnitComposite
  have DP := D.companionPair
  -- the composite of the companions at `A` and its contraction
  have Kt₁ : C.res (vtx ![0, 1]) (C.tgt H) = C.ten (C.deg 1 A) D.c₁ := by
    rw [← C.tgt_resM, H₁, C.tgt_one]
  have Kt₂ : C.res (vtx ![1, 2]) (C.tgt H) = C.ten D.e₁ (C.deg 1 A) := by
    rw [← C.tgt_resM, H₂, C.tgt_tenM, C.tgt_one, D.tgt_b']
  obtain ⟨κ, κs, κt, κiso, κ₀, κ₁⟩ := hK.exists_iso Kt₁ Kt₂
  have hκ : C.tgt (C.resM (vtx ![0, 2]) H) = C.src κ := by rw [C.tgt_resM, κs]
  let h₁ := C.comp (C.resM (vtx ![0, 2]) H) κ hκ
  have Hs₀ : C.src (C.resM (vtx ![0, 2]) H) = C.ten (C.deg 1 A) D.c₁ := by
    rw [C.src_resM, Hs, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id]
  -- the pasting creating the composite is invertible
  have hp' : C.tgt (C.tenM (C.one (C.deg 1 A)) D.bc') = C.src (C.resM (vtx ![0, 2]) H) := by
    rw [Hs₀, C.tgt_tenM, C.tgt_one, D.tgt_bc']
  have hj : C.IsIso (C.comp (C.tenM (C.one (C.deg 1 A)) D.bc') (C.resM (vtx ![0, 2]) H) hp') := by
    have hL : C.tgt (C.resM (vtx ![0, 1, 1]) (C.tenM (C.one (C.deg 1 A)) D.bc')) = C.src H := by
      rw [Hs, C.tgt_resM, C.tgt_tenM, C.tgt_one, D.tgt_bc']
    let L := C.comp (C.resM (vtx ![0, 1, 1]) (C.tenM (C.one (C.deg 1 A)) D.bc')) H hL
    obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![0, 1]) hL
      ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) _).trans (C.resM_vtx_id _)) H₁
    rw [C.comp_one'] at e₁
    obtain ⟨k₂, e₂⟩ := resM_comp_eq (vtx ![1, 2]) hL
      ((C.resM_resM_eq _ _ (show _ = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ vtx ![1] by decide) _).trans
        ((C.resM_resM _ _ _).symm.trans (congrArg (C.resM _) DP.p'₁))) H₂
    obtain ⟨k₃, e₃⟩ := resM_comp_eq (vtx ![0, 2]) hL
      ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) _).trans (C.resM_vtx_id _)) rfl
    have := DP.isIso_long' hK L k₂ e₁ e₂
    exact e₃ ▸ this
  have hj₀ : C.tgt (C.comp (C.tenM (C.one (C.deg 1 A)) D.bc') (C.resM (vtx ![0, 2]) H) hp') =
      C.src κ := (C.tgt_comp _ _ _).trans hκ
  let j := C.comp _ κ hj₀
  have hjiso : C.IsIso j := hj.comp κiso _
  -- the triangle with the new companion first
  have S₂₀₁ : C.IsOne (C.resM (vtx ![0, 1]) S₂) := by
    rw [show vtx (m := 1) (n := 3) ![0, 1] = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide,
      ← C.resM_resM]
    exact S₂₀.resM _
  have St : C.res (vtx ![0, 1]) (C.tgt S) = D.c₁ := by
    rw [C.tgt_comp, ← C.tgt_resM, S₂₀₁, C.tgt_one, C.src_resM, ← hS]
    simp only [C.tgt_tenM, C.tgt_resM, C.tgt_one, D.tgt_bc', C.res_ten, C.res_res, vtx_comp_vtx,
      comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide) D.c₁, D.res_zero_c₁, C.deg_unit,
      C.ten_unit, C.res_vtx_id]
  have S₂₁₃ : C.resM (vtx ![1, 3]) S₂ =
      C.tenM (C.one (C.deg 1 D.σB)) (C.resM (vtx ![0, 2]) H) := by
    rw [show vtx (m := 1) (n := 3) ![1, 3] = vtx ![0, 2] ≫ vtx ![1, 2, 3] by decide,
      ← C.resM_resM, S₂₁, C.resM_tenM, C.resM_one, C.res_deg]
  have hσκ : C.tgt (C.resM (vtx ![1, 3]) S₂) = C.src (C.tenM (C.one (C.deg 1 D.σB)) κ) := by
    rw [S₂₁₃, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, hκ]
  obtain ⟨R, Rs, Rt, R₁, R₂⟩ := C.exists_lift isCover_two (C.res (vtx ![0, 1, 3]) (C.tgt S))
    (C.res (vtx ![0, 1, 1]) D.c₁) (C.one D.c₁) (C.tenM (C.one (C.deg 1 D.σB)) κ)
    (by rw [C.src_one, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), St])
    (by rw [C.tgt_one, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id])
    (by rw [← hσκ, C.tgt_comp, C.tgt_resM, C.res_res_eq _ _ (show _ = vtx ![1, 3] by decide)])
    (by
      rw [C.tgt_tenM, C.tgt_one, κt, C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
        C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), D.res_one_c₁, C.deg_ten])
    (by rw [C.resM_one, D.res_one_c₁, C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, κ₀,
      C.tenM_one])
  have hRiso : C.IsIso R := C.isIso_of_cover isCover_two R (R₁ ▸ C.isIso_one _)
    (R₂ ▸ (C.isIso_one _).tenM κiso)
  have hR : C.tgt (C.resM (vtx ![0, 1, 3]) S) = C.src R := by rw [C.tgt_resM, Rs]
  let T := C.comp (C.resM (vtx ![0, 1, 3]) S) R hR
  -- it suffices that the long side of this triangle is split
  suffices hh : C.IsSplitEpi (C.resM (vtx ![0, 2]) T) by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![0, 2]) hR
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 3] by decide) S) rfl
    exact (e ▸ hh).of_comp_isIso (hRiso.resM _)
  have Ts : C.src T = C.res (vtx ![0, 0, 1]) D.c₁ := by
    simp only [T, S, S₁, C.src_comp, C.src_resM, C.src_tenM, C.src_one, D.src_bc',
      C.res_res, C.res_unit, C.unit_ten, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
  have Tt : C.tgt T = C.res (vtx ![0, 1, 1]) D.c₁ := (C.tgt_comp _ _ _).trans Rt
  have S₁₀₁ : C.resM (vtx ![0, 1]) S₁ = D.bc' := by
    simp only [S₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide) D.c₁, D.res_zero_c₁, C.deg_unit,
      C.tenM_unit, C.resM_vtx_id]
  have T₁ : C.resM (vtx ![0, 1]) T = D.bc' := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![0, 1]) hR
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) S) R₁
    obtain ⟨k', e'⟩ := resM_comp_eq (vtx ![0, 1]) hS S₁₀₁ rfl
    rw [e, C.comp_one', e', S₂₀₁.comp_right]
  let X := C.resM (vtx ![1, 2]) T
  have S₁₁₃ : C.resM (vtx ![1, 3]) S₁ = C.tenM (C.degM 1 D.c) (C.one D.c₁) := by
    simp only [S₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide), D.bc'₁, C.res_vtx_id]
  have hc : C.tgt (C.tenM (C.degM 1 D.c) (C.one D.c₁)) =
      C.src (C.tenM (C.one (C.deg 1 D.σB)) h₁) := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, C.tgt_degM, D.tgt_c, C.src_comp, Hs₀,
      C.deg_ten, C.ten_assoc]
  have hX : X = C.comp _ _ hc := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![1, 2]) hR
      (C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide) S) R₂
    obtain ⟨k', e'⟩ := resM_comp_eq (vtx ![1, 3]) hS S₁₁₃ S₂₁₃
    refine e.trans ((C.comp_congr e' rfl k).trans ?_)
    rw [C.assoc _ _ _ k' (by rw [← hσκ, S₂₁₃])]
    refine C.comp_congr rfl ?_ _
    rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, C.src_one]) hκ, C.comp_one']
  have Xs : C.src X = D.c₁ := by
    rw [C.src_resM, Ts, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id]
  have Xt : C.tgt X = C.deg 1 sA := by
    rw [C.tgt_resM, Tt, C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
      C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), D.res_one_c₁]
  have h₁₀ : C.resM (vtx ![0]) h₁ = C.one A := by
    refine resM_comp_eq_one _ hκ ?_ κ₀
    rw [C.resM_resM, show vtx (m := 0) (n := 1) ![0] ≫ vtx (n := 2) ![0, 2] =
      vtx (m := 0) (n := 1) ![0] ≫ vtx ![0, 1] by decide, ← C.resM_resM, H₁, C.resM_one,
      C.res_ten, C.res_deg, C.deg_zero, D.res_zero_c₁, C.ten_unit]
  have X₀ : C.resM (vtx ![0]) X = D.c := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![0]) hc
      (by rw [C.resM_tenM, C.resM_degM, C.degM_zero, C.resM_one, D.res_zero_c₁, C.tenM_unit] :
        C.resM (vtx ![0]) (C.tenM (C.degM 1 D.c) (C.one D.c₁)) = D.c)
      (by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, h₁₀, C.tenM_one] :
        C.resM (vtx ![0]) (C.tenM (C.one (C.deg 1 D.σB)) h₁) = C.one (C.ten D.σB A))
    rw [hX, e, C.comp_one']
  have h₁₁ : C.resM (vtx ![1]) h₁ = C.tenM D.e (C.one A) := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![1]) hκ rfl κ₁
    refine e.trans ((C.comp_one' _).trans ?_)
    rw [C.resM_resM, show vtx (m := 0) (n := 1) ![1] ≫ vtx (n := 2) ![0, 2] =
      vtx (m := 0) (n := 1) ![1] ≫ vtx ![1, 2] by decide, ← C.resM_resM, H₂]
    exact DP.q'₁
  have X₁ : C.resM (vtx ![1]) X = C.one sA := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![1]) hc
      (by rw [C.resM_tenM, C.resM_degM, C.degM_zero, C.resM_one, D.res_one_c₁, ← C.tenM_one,
          ← C.tenM_assoc] :
        C.resM (vtx ![1]) (C.tenM (C.degM 1 D.c) (C.one D.c₁)) =
          C.tenM (C.tenM D.c (C.one D.σB)) (C.one A))
      (by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, h₁₁, ← C.tenM_assoc] :
        C.resM (vtx ![1]) (C.tenM (C.one (C.deg 1 D.σB)) h₁) =
          C.tenM (C.tenM (C.one D.σB) D.e) (C.one A))
    have k₀ : C.tgt (C.tenM D.c (C.one D.σB)) = C.src (C.tenM (C.one D.σB) D.e) :=
      D.companionPair'.tgt_f_eq
    rw [hX, e, ← C.tenM_comp _ _ _ _ k₀ (by rw [C.tgt_one, C.src_one]), D.yanking', C.comp_one',
      C.tenM_one]
  -- tensored with `A`, the triangle has invertible long side beside `e₁`
  have eT : C.resM (vtx ![2]) (C.tenM (C.one (C.deg 2 A)) T) = C.one (C.ten A sA) := by
    rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero,
      show vtx (m := 0) (n := 2) ![2] = vtx ![1] ≫ vtx ![1, 2] by decide, ← C.resM_resM, X₁,
      C.tenM_one]
  obtain ⟨K₀, K₀₁, K₀₂⟩ := C.exists_glue isCover_two (C.ten (C.deg 1 A) D.c₁)
    (C.ten D.e₁ (C.deg 1 A))
    (by simp only [C.res_ten, C.res_deg, C.deg_zero, D.res_one_c₁, D.res_zero_e₁, C.ten_assoc])
  have hpg : C.tgt (C.tenM (C.one (C.deg 1 A)) D.bc) =
      C.src (C.degM 1 (C.tenM D.e (C.one A))) := by rw [DP.tgt_p, C.src_degM, DP.src_g]
  obtain ⟨Z, Zs, Zt, Z₁, Z₂⟩ := C.exists_lift isCover_two K₀ (C.deg 2 A)
    (C.comp _ _ hpg) (C.tenM D.b (C.one (C.deg 1 A)))
    (by rw [C.src_comp, DP.src_p, K₀₁])
    (by rw [C.tgt_comp, C.tgt_degM, DP.tgt_g, C.res_deg])
    (by rw [DP.src_q, K₀₂]) (by rw [DP.tgt_q, C.res_deg]) (by
      obtain ⟨k, e⟩ := resM_comp_eq (vtx (n := 1) ![1]) hpg DP.p₁
        ((C.resM_degM _ _).trans (C.degM_zero _))
      rw [e, C.one_comp', DP.q₀])
  have hZ : C.IsIso (C.resM (vtx ![0, 2]) Z) := DP.isIso_long hK Z Zt hpg Z₁ Z₂
  obtain ⟨Γs, Γs₁, Γs₂⟩ := C.exists_glue isCover_three_front
    (C.src (C.tenM (C.one (C.deg 2 A)) T)) (C.ten D.e₁ (C.deg 1 A))
    (by rw [← C.src_resM, eT, C.src_one, C.res_ten, C.res_deg, C.deg_zero, D.res_zero_e₁,
      C.ten_assoc])
  obtain ⟨Γ, Γs', Γt, Γ₁, Γ₂⟩ := C.exists_lift isCover_three_front Γs
    (C.res (vtx ![0, 1, 1, 2]) K₀) (C.tenM (C.one (C.deg 2 A)) T)
    (C.one (C.ten D.e₁ (C.deg 1 A))) Γs₁.symm
    (by
      rw [C.tgt_tenM, C.tgt_one, Tt, C.res_res_eq _ _ (show _ = vtx ![0, 1, 1] ≫ vtx ![0, 1] by
        decide), ← C.res_res, K₀₁, C.res_ten, C.res_deg])
    (by rw [C.src_one, Γs₂])
    (by rw [C.tgt_one, C.res_res_eq _ _ (show _ = vtx ![1, 2] by decide), K₀₂])
    (by rw [eT, C.resM_one, C.res_ten, C.res_deg, C.deg_zero, D.res_zero_e₁, C.ten_assoc])
  have hΓZ : C.tgt Γ = C.src (C.resM (vtx ![0, 1, 1, 2]) Z) := by rw [Γt, C.src_resM, Zs]
  have hΓ : C.IsIso (C.resM (vtx ![0, 3]) Γ) := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![0, 3]) hΓZ rfl
      (C.resM_resM_eq _ _ (show _ = vtx ![0, 2] by decide) Z)
    refine IsIso.of_comp_right (h := k) hZ ?_
    rw [← e, ← C.resM_resM_eq (vtx ![0, 2]) (vtx ![0, 1, 3]) (by decide) (C.comp _ _ hΓZ)]
    refine (C.isIso_of_cover isCover_two _ ?_ ?_).resM _
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide)]
      obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![0, 1]) hΓZ
        (show C.resM (vtx ![0, 1]) Γ = C.tenM (C.one (C.deg 1 A)) D.bc' by
          rw [show vtx (m := 1) (n := 3) ![0, 1] = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide,
            ← C.resM_resM, Γ₁, C.resM_tenM, C.resM_one, C.res_deg, T₁])
        ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) Z).trans Z₁)
      rw [e₁, ← C.assoc _ _ _ (by rw [DP.tgt_p', DP.src_p]) hpg]
      exact DP.isIso_paste_p _ _
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![1, 2, 3] by decide), ← C.resM_resM]
      have hpg' : C.tgt (C.tenM (C.one (C.deg 1 A)) X) =
          C.src (C.degM 1 (C.tenM D.e (C.one A))) := by
        rw [C.tgt_tenM, C.tgt_one, Xt, C.src_degM, DP.src_g]
        simp only [sA, C.deg_ten]
      refine C.isIso_long_of_companions DP.tgt_f_eq (DP.comp_eq _)
        (p := C.tenM (C.one (C.deg 1 A)) X) (by rw [C.src_tenM, C.src_one, Xs])
        (by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, X₀]) DP.src_p' DP.tgt_p' DP.p'₀
        DP.p'₁ DP.src_q DP.src_q' DP.tgt_q' DP.q'₀ DP.q'₁ DP.src_f DP.tgt_f ?_ DP.isIso_paste_q hK
        _ ?_ hpg' ?_ ?_
      · intro ha hb
        -- the pasting along `X` is the invertible pasting creating the composite
        have u₁ : C.tgt D.bc' = C.src (C.tenM (C.degM 1 D.c) (C.one D.c₁)) := by
          rw [C.src_tenM, C.src_degM, C.src_one, D.src_c, C.deg_unit, C.unit_ten, D.tgt_bc']
        have v₁ : C.tgt (C.one (C.unit 1)) = C.src (C.degM 1 D.c) := by
          rw [C.tgt_one, C.src_degM, D.src_c, C.deg_unit]
        have v₂ : C.tgt D.bc' = C.src (C.one D.c₁) := by rw [C.src_one, D.tgt_bc']
        have v₃ : C.tgt (C.degM 1 D.c) = C.src (C.one (C.deg 1 sA)) := by
          rw [C.tgt_degM, D.tgt_c, C.src_one]
        have v₄ : C.tgt (C.one (C.unit 1)) = C.src D.bc' := by rw [C.tgt_one, D.src_bc']
        have e₁ : C.comp D.bc' _ u₁ = C.tenM (C.degM 1 D.c) D.bc' := by
          have := C.tenM_comp (C.one (C.unit 1)) (C.degM 1 D.c) D.bc' (C.one D.c₁) v₁ v₂
          rw [C.one_comp', C.comp_one'] at this
          rw [this]
          exact C.comp_congr (C.unit_tenM _).symm rfl _
        have v₅ : C.tgt (C.degM 1 D.c) =
            C.src (C.tenM (C.one (C.deg 1 D.σB)) (C.tenM (C.one (C.deg 1 A)) D.bc')) := by
          rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_bc', C.ten_unit, C.tgt_degM,
            D.tgt_c, C.deg_ten]
        have e₂ : C.tenM (C.degM 1 D.c) D.bc' = C.comp _ _ v₅ := by
          have := C.tenM_comp (C.degM 1 D.c) (C.one (C.deg 1 sA)) (C.one (C.unit 1)) D.bc' v₃ v₄
          rw [C.comp_one', C.one_comp'] at this
          rw [this]
          refine C.comp_congr (C.tenM_unit _) ?_ _
          rw [C.deg_ten, ← C.tenM_one, C.tenM_assoc]
        have v₆ : C.tgt (C.degM 1 D.c) = C.src (C.tenM (C.one (C.deg 1 D.σB)) j) := by
          rw [C.src_tenM, C.src_one, C.src_comp, C.src_comp, C.src_tenM, C.src_one, D.src_bc',
            C.ten_unit, C.tgt_degM, D.tgt_c, C.deg_ten]
        have v₇ : C.tgt D.bc' = C.src X := by rw [Xs, D.tgt_bc']
        have e₃ : C.comp D.bc' X v₇ = C.comp _ _ v₆ := by
          rw [C.comp_congr rfl hX, ← C.assoc _ _ _ u₁ hc, C.comp_congr (e₁.trans e₂) rfl,
            C.assoc _ _ _ v₅ (by
              rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, C.src_comp, hp'])]
          refine C.comp_congr rfl ?_ _
          rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, C.src_one])
            (by rw [C.src_comp, hp'] : C.tgt (C.tenM (C.one (C.deg 1 A)) D.bc') = C.src h₁),
            C.comp_one']
          exact congrArg (C.tenM _) (C.assoc _ _ _ hp' hκ).symm
        have k₁ : C.tgt (C.tenM (C.one (C.deg 1 A)) (C.degM 1 D.c)) =
            C.src (C.tenM (C.one (C.deg 1 A)) (C.tenM (C.one (C.deg 1 D.σB)) j)) := by
          rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, v₆]
        have e₄ : C.comp (C.tenM (C.one (C.deg 1 A)) D.bc') (C.tenM (C.one (C.deg 1 A)) X) ha =
            C.comp _ _ k₁ := by
          rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, C.src_one]) v₇, e₃,
            C.tenM_comp _ _ _ _ (by rw [C.tgt_one, C.src_one]) v₆]
        have w₁ : C.tgt (C.one (C.deg 1 (C.ten A D.σB))) = C.src (C.degM 1 D.e) := by
          rw [C.tgt_one, C.src_degM, D.src_e]
        have w₂ : C.tgt j = C.src (C.one (C.deg 1 A)) := by
          rw [C.tgt_comp, κt, C.src_one]
        have w₃ : C.tgt (C.degM 1 D.e) = C.src (C.one (C.unit 1)) := by
          rw [C.tgt_degM, D.tgt_e, C.src_one, C.deg_unit]
        have w₄ : C.tgt (C.one (C.deg 1 A)) = C.src j := by
          rw [C.tgt_one, C.src_comp, C.src_comp, C.src_tenM, C.src_one, D.src_bc', C.ten_unit]
        have hd : C.tenM (C.degM 1 D.e) (C.one (C.deg 1 A)) =
            C.degM 1 (C.tenM D.e (C.one A)) := by rw [C.degM_tenM, C.degM_one]
        have hg : C.tgt (C.degM 1 (C.tenM D.e (C.one A))) = C.src j := by
          rw [C.tgt_degM, DP.tgt_g, ← w₄, C.tgt_one]
        have k₂ : C.tgt (C.tenM (C.one (C.deg 1 A)) (C.tenM (C.one (C.deg 1 D.σB)) j)) =
            C.src (C.degM 1 (C.tenM D.e (C.one A))) := by
          rw [C.src_degM, DP.src_g, C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, C.tgt_comp, κt,
            C.deg_ten, C.deg_ten]
        have e₅ : C.comp _ _ k₂ = C.comp _ _ hg := by
          have a₁ := C.tenM_comp (C.one (C.deg 1 (C.ten A D.σB))) (C.degM 1 D.e) j
            (C.one (C.deg 1 A)) w₁ w₂
          have a₂ := C.tenM_comp (C.degM 1 D.e) (C.one (C.unit 1)) (C.one (C.deg 1 A)) j w₃ w₄
          rw [C.one_comp', C.comp_one'] at a₁ a₂
          refine Eq.trans (C.comp_congr ?_ hd.symm _) ((a₁.symm.trans a₂).trans
            (C.comp_congr hd (C.unit_tenM j) _))
          rw [C.deg_ten, ← C.tenM_one, C.tenM_assoc]
        have hd' : C.tenM (C.one (C.deg 1 A)) (C.degM 1 D.c) =
            C.degM 1 (C.tenM (C.one A) D.c) := by rw [C.degM_tenM, C.degM_one]
        obtain ⟨kd, ed⟩ := DP.degM_comp 1
        rw [C.comp_congr e₄ rfl hb, C.assoc _ _ _ k₁ k₂, C.comp_congr rfl e₅,
          C.comp_congr hd' rfl, ← C.assoc _ _ _ kd hg, C.comp_congr ed rfl, C.one_comp']
        exact hjiso
      · rw [C.tgt_resM, C.tgt_comp, C.tgt_resM, Zt, C.res_deg, C.res_deg]
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide)]
        obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![1, 2]) hΓZ
          (show C.resM (vtx ![1, 2]) Γ = C.tenM (C.one (C.deg 1 A)) X by
            rw [show vtx (m := 1) (n := 3) ![1, 2] = vtx ![1, 2] ≫ vtx ![0, 1, 2] by decide,
              ← C.resM_resM, Γ₁, C.resM_tenM, C.resM_one, C.res_deg])
          (show C.resM (vtx ![1, 2]) (C.resM (vtx ![0, 1, 1, 2]) Z) =
              C.degM 1 (C.tenM D.e (C.one A)) by
            rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 1] by decide),
              C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide)]
            refine congrArg (C.degM 1) ?_
            rw [show vtx (m := 0) (n := 2) ![1] = vtx ![0] ≫ vtx ![1, 2] by decide,
              ← C.resM_resM, Z₂, DP.q₀])
        exact e₁
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![2, 3] by decide)]
        obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![2, 3]) hΓZ Γ₂
          ((C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide) Z).trans Z₂)
        exact e₁.trans (C.one_comp' _)
  -- the retraction of the composite of `c₁ ⊗ σA` and `σA ⊗ e₁`
  let h := C.resM (vtx ![0, 2]) T
  have hs : C.src h = D.c₁ := by
    rw [C.src_resM, Ts, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id]
  have ht : C.tgt h = D.c₁ := by
    rw [C.tgt_resM, Tt, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id]
  have h₀ : C.resM (vtx ![0]) h = C.one (C.unit 0) := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![0, 1] by decide), ← C.resM_resM, T₁, D.bc'₀]
  have h₂ : C.resM (vtx ![1]) h = C.one sA := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![1] ≫ vtx ![1, 2] by decide), ← C.resM_resM, X₁]
  let L₁ := C.tenM (C.one (C.res (vtx ![0, 1, 1]) D.c₁)) (C.resM (vtx ![0, 0, 1]) h)
  let R₁ := C.tenM (C.one (C.deg 2 D.σB)) (C.resM (vtx ![0, 2, 3]) Γ)
  have eLR : C.resM (vtx ![1, 2]) L₁ = C.resM (vtx ![0, 1]) R₁ := by
    simp only [L₁, R₁, C.resM_tenM, C.resM_one, C.res_deg, C.resM_resM, C.res_res, vtx_comp_vtx,
      comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), D.res_one_c₁, C.resM_vtx_id,
      show vtx (m := 1) (n := 3) ![0, 2] = vtx ![0, 2] ≫ vtx ![0, 1, 2] by decide, ← C.resM_resM,
      Γ₁, C.resM_tenM, C.resM_one, C.res_deg, ← C.tenM_assoc, C.tenM_one, C.deg_ten]
  obtain ⟨P₁s, P₁s₁, P₁s₂⟩ := C.exists_glue isCover_three_middle (C.src L₁) (C.src R₁)
    (by rw [← C.src_resM, ← C.src_resM, eLR])
  obtain ⟨P₁t, P₁t₁, P₁t₂⟩ := C.exists_glue isCover_three_middle (C.tgt L₁) (C.tgt R₁)
    (by rw [← C.tgt_resM, ← C.tgt_resM, eLR])
  obtain ⟨Q₁, Q₁s, Q₁t, Q₁₁, Q₁₂⟩ := C.exists_lift isCover_three_middle P₁s P₁t L₁ R₁
    P₁s₁.symm P₁t₁.symm P₁s₂.symm P₁t₂.symm eLR
  have hQ₁ : C.IsIso (C.resM (vtx ![0, 3]) Q₁) := by
    rw [← C.resM_resM_eq (vtx ![0, 2]) (vtx ![0, 1, 3]) (by decide) Q₁]
    refine (C.isIso_of_cover isCover_two _ ?_ ?_).resM _
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide), ← C.resM_resM,
        Q₁₁]
      simp only [L₁, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
        comp_vecEmpty, Matrix.cons_val]
      rw [C.resM_eq_degM (vtx ![0, 0]) (vtx ![0]) (by decide), h₀, C.degM_one, C.deg_unit,
        C.tenM_unit]
      exact C.isIso_one _
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![1, 2, 3] by decide), ← C.resM_resM,
        Q₁₂, C.resM_tenM, C.resM_one,
        C.resM_resM_eq _ _ (show _ = vtx ![0, 3] by decide)]
      exact (C.isIso_one _).tenM hΓ
  let L₂ := C.tenM (C.one (C.res (vtx ![0, 0, 1]) D.c₁)) (C.resM (vtx ![0, 1, 1]) h)
  have eQ : C.resM (vtx ![0, 1]) (C.resM (vtx ![0, 2, 3]) Q₁) = C.resM (vtx ![0, 2]) L₂ := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![0, 1, 2] by decide), ← C.resM_resM, Q₁₁]
    simp only [L₁, L₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx,
      comp_vecCons, comp_vecEmpty, Matrix.cons_val]
  obtain ⟨P₂s, P₂s₁, P₂s₂⟩ := C.exists_glue isCover_three_first
    (C.src (C.resM (vtx ![0, 2, 3]) Q₁)) (C.src L₂) (by rw [← C.src_resM, ← C.src_resM, eQ])
  obtain ⟨P₂t, P₂t₁, P₂t₂⟩ := C.exists_glue isCover_three_first
    (C.tgt (C.resM (vtx ![0, 2, 3]) Q₁)) (C.tgt L₂) (by rw [← C.tgt_resM, ← C.tgt_resM, eQ])
  obtain ⟨Q₂, Q₂s, Q₂t, Q₂₁, Q₂₂⟩ := C.exists_lift isCover_three_first P₂s P₂t
    (C.resM (vtx ![0, 2, 3]) Q₁) L₂ P₂s₁.symm P₂t₁.symm P₂s₂.symm P₂t₂.symm eQ
  have Q₂₀₁ : C.resM (vtx ![0, 1]) Q₂ = h := by
    rw [show vtx (m := 1) (n := 3) ![0, 1] = vtx ![0, 1] ≫ vtx ![0, 1, 2] by decide,
      ← C.resM_resM, Q₂₂]
    simp only [L₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), D.res_zero_c₁, C.deg_unit,
      C.unit_tenM, C.resM_vtx_id]
  have Q₂₁₂ : C.resM (vtx ![1, 2]) Q₂ = C.one (C.ten D.c₁ (C.deg 1 sA)) := by
    rw [show vtx (m := 1) (n := 3) ![1, 2] = vtx ![1, 2] ≫ vtx ![0, 1, 2] by decide,
      ← C.resM_resM, Q₂₂]
    simp only [L₂, C.resM_tenM, C.resM_one, C.resM_resM, C.res_res, vtx_comp_vtx, comp_vecCons,
      comp_vecEmpty, Matrix.cons_val]
    rw [C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide), h₂, C.degM_one, C.tenM_one,
      C.res_vtx_id]
  have Q₂₂₃ : C.resM (vtx ![2, 3]) Q₂ =
      C.one (C.ten (C.deg 1 D.σB) (C.ten D.e₁ (C.deg 1 A))) := by
    rw [show vtx (m := 1) (n := 3) ![2, 3] = vtx ![1, 2] ≫ vtx ![0, 2, 3] by decide,
      ← C.resM_resM, Q₂₁, C.resM_resM_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![1, 2, 3] by decide),
      ← C.resM_resM, Q₁₂, C.resM_tenM, C.resM_one, C.res_deg,
      C.resM_resM_eq _ _ (show _ = vtx ![2, 3] by decide), Γ₂, C.tenM_one]
  let θ := C.resM (vtx ![1, 3]) Q₂
  let G := C.resM (vtx ![0, 1, 3]) Q₂
  have hθ : C.IsIso θ := by
    change C.IsIso (C.resM (vtx ![1, 3]) Q₂)
    rw [← C.resM_resM_eq (vtx ![0, 2]) (vtx ![1, 2, 3]) (by decide) Q₂]
    refine (C.isIso_of_cover isCover_two _ ?_ ?_).resM _
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 2] by decide), Q₂₁₂]
      exact C.isIso_one _
    · rw [C.resM_resM_eq _ _ (show _ = vtx ![2, 3] by decide), Q₂₂₃]
      exact C.isIso_one _
  have hG : C.IsIso (C.resM (vtx ![0, 2]) G) := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 2] ≫ vtx ![0, 2, 3] by decide), ← C.resM_resM,
      Q₂₁, C.resM_resM_eq _ _ (show _ = vtx ![0, 3] by decide)]
    exact hQ₁
  have DP' := D.companionPair'.whisker (C.unit 0) A
  simp only [C.deg_unit, C.unit_ten, C.unit_tenM] at DP'
  have hpg' : C.tgt (C.tenM (C.tenM D.bc (C.one (C.deg 1 D.σB))) (C.one (C.deg 1 A))) =
      C.src (C.degM 1 (C.tenM (C.tenM (C.one D.σB) D.e) (C.one A))) := by
    rw [DP'.tgt_p, C.src_degM, DP'.src_g]
  have side : ∀ {m : ℕ} (v : ⦋m⦌ ⟶ ⦋3⦌) {x : C.Ob m}, C.resM v Q₂ = C.one x →
      C.res v (C.tgt Q₂) = x := fun v x e => by rw [← C.tgt_resM, e, C.tgt_one]
  obtain ⟨Z', Zs', Zt', Z₁', Z₂'⟩ := C.exists_lift isCover_two
    (C.res (vtx ![1, 2, 3]) (C.tgt Q₂)) (C.deg 2 sA) (C.comp _ _ hpg')
    (C.tenM (C.tenM (C.one (C.deg 1 D.σB)) D.b) (C.one (C.deg 1 A)))
    (by rw [C.res_res_eq _ _ (show _ = vtx ![1, 2] by decide), side _ Q₂₁₂, C.src_comp, DP'.src_p,
      C.deg_ten, C.ten_assoc])
    (by rw [C.tgt_comp, C.tgt_degM, DP'.tgt_g, C.res_deg])
    (by rw [C.res_res_eq _ _ (show _ = vtx ![2, 3] by decide), side _ Q₂₂₃, DP'.src_q,
      C.ten_assoc])
    (by rw [DP'.tgt_q, C.res_deg]) (by
      obtain ⟨k, e⟩ := resM_comp_eq (vtx (n := 1) ![1]) hpg' DP'.p₁
        ((C.resM_degM _ _).trans (C.degM_zero _))
      rw [e, C.one_comp', DP'.q₀])
  obtain ⟨l, hl, ls, l₀, l₁, hlζ⟩ := DP'.exists_isIso_comp_long Z' hpg' Z₁' Z₂'
  let ζ := C.resM (vtx ![0, 2]) Z'
  have Gt₁ : C.res (vtx ![0, 1]) (C.tgt G) = D.c₁ := by
    rw [C.tgt_resM, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), ← C.tgt_resM, Q₂₀₁, ht]
  have Gt₂ : C.res (vtx ![1, 2]) (C.tgt G) = C.src ζ := by
    rw [C.tgt_resM, C.res_res_eq _ _ (show _ = vtx ![1, 3] by decide), C.src_resM, Zs',
      C.res_res_eq _ _ (show _ = vtx ![1, 3] by decide)]
  have ζt : C.tgt ζ = C.deg 1 sA := by rw [C.tgt_resM, Zt', C.res_deg]
  have ζ₀ : C.resM (vtx ![0]) ζ = C.one sA := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![0]) hpg' DP'.p₀ ((C.resM_degM _ _).trans (C.degM_zero _))
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![0, 1] by decide), ← C.resM_resM, Z₁', e,
      DP'.comp_eq]
  have hrx : C.res (vtx ![0, 1]) (C.res (vtx ![0, 1, 1]) D.c₁) = D.c₁ := by
    rw [C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), C.res_vtx_id]
  have hry : C.res (vtx ![1, 2]) (C.res (vtx ![0, 1, 1]) D.c₁) = C.deg 1 sA := by
    rw [C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
      C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), D.res_one_c₁]
  obtain ⟨α, αs, αt, α₁, α₂⟩ := C.exists_lift isCover_two (C.res (vtx ![0, 1, 1]) D.c₁) (C.tgt G)
    (C.one D.c₁) l (by rw [C.src_one, hrx]) (by rw [C.tgt_one, Gt₁]) (by rw [ls, hry])
    (by rw [hl, Gt₂]) (by rw [C.resM_one, D.res_one_c₁, l₀])
  obtain ⟨β, βs, βt, β₁, β₂⟩ := C.exists_lift isCover_two (C.tgt G) (C.res (vtx ![0, 1, 1]) D.c₁)
    (C.one D.c₁) ζ (by rw [C.src_one, Gt₁]) (by rw [C.tgt_one, hrx]) Gt₂.symm
    (by rw [ζt, hry]) (by rw [C.resM_one, D.res_one_c₁, ζ₀])
  have hβ : C.IsSplitEpi (C.resM (vtx ![0, 2]) β) := by
    have k : C.tgt α = C.src β := αt.trans βs.symm
    refine IsIso.isSplitEpi_right (g := C.resM (vtx ![0, 2]) α)
      (h := by rw [C.tgt_resM, C.src_resM, k]) ?_
    rw [← C.resM_comp _ α β k]
    refine (C.isIso_of_cover isCover_two _ ?_ ?_).resM _
    · obtain ⟨k₁, e₁⟩ := resM_comp_eq _ k α₁ β₁
      rw [e₁, C.one_comp']
      exact C.isIso_one _
    · obtain ⟨k₁, e₁⟩ := resM_comp_eq _ k α₂ β₂
      rw [e₁]
      exact hlζ
  have hGβ : C.tgt G = C.src β := βs.symm
  have Gs₁ : C.res (vtx ![0, 1]) (C.src G) = D.c₁ := by
    rw [C.src_resM, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), ← C.src_resM, Q₂₀₁, hs]
  have hθζ : C.tgt θ = C.src ζ := by
    rw [← Gt₂, ← C.tgt_resM, C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide)]
  have θ₀ : C.resM (vtx ![0]) θ = C.one sA := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![1, 2] by decide), ← C.resM_resM, Q₂₁₂,
      C.resM_one, C.res_ten, C.res_deg, C.deg_zero, D.res_zero_c₁, C.unit_ten]
  obtain ⟨β', βs', βt', β₁', β₂'⟩ := C.exists_lift isCover_two (C.src G)
    (C.res (vtx ![0, 1, 1]) D.c₁) (C.one D.c₁) (C.comp θ ζ hθζ)
    (by rw [C.src_one, Gs₁]) (by rw [C.tgt_one, hrx])
    (by
      rw [C.src_comp, ← C.src_resM (vtx ![1, 2]) G,
        C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide)])
    (by rw [C.tgt_comp, ζt, hry]) (by
      rw [C.resM_one, D.res_one_c₁, C.resM_comp_eq_one _ hθζ θ₀ ζ₀])
  have hβh : C.tgt β' = C.src (C.resM (vtx ![0, 1, 1]) h) := by rw [βt', C.src_resM, hs]
  have eh : C.resM (vtx ![1, 2]) (C.resM (vtx ![0, 1, 1]) h) = C.one (C.deg 1 sA) := by
    rw [C.resM_resM_eq _ _ (show _ = vtx ![1, 1] by decide),
      C.resM_eq_degM (vtx ![1, 1]) (vtx ![1]) (by decide), h₂, C.degM_one]
  obtain ⟨u, hu, uiso, ew⟩ := hT (C.comp β' _ hβh) (C.comp G β hGβ) sA
    (by rw [C.src_comp, C.src_comp, βs'])
    (by rw [C.tgt_comp, C.tgt_comp, C.tgt_resM, ht, βt])
    (by
      obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![0, 1]) hβh β₁'
        ((C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide) h).trans (C.resM_vtx_id h))
      obtain ⟨k₂, e₂⟩ := resM_comp_eq (vtx ![0, 1]) hGβ
        (show C.resM (vtx ![0, 1]) G = h by
          rw [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide), Q₂₀₁]) β₁
      rw [e₁, e₂, C.one_comp', C.comp_one'])
    (by
      obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![1, 2]) hβh β₂' eh
      obtain ⟨k₂, e₂⟩ := resM_comp_eq (vtx ![1, 2]) hGβ
        (C.resM_resM_eq _ _ (show _ = vtx ![1, 3] by decide) Q₂) β₂
      rw [e₁, e₂, C.comp_one'])
    (by
      refine resM_comp_eq_one _ hβh ?_ ?_
      · rw [show vtx (m := 0) (n := 2) ![1] = vtx ![1] ≫ vtx ![0, 1] by decide, ← C.resM_resM,
          β₁', C.resM_one, D.res_one_c₁]
      · rw [C.resM_resM_eq _ _ (show _ = vtx ![1] by decide), h₂])
  obtain ⟨k₁, e₁⟩ := resM_comp_eq (vtx ![0, 2]) hu
    (C.resM_comp (vtx ![0, 2]) β' _ hβh) rfl
  have hw : C.IsSplitEpi (C.resM (vtx ![0, 2]) (C.comp G β hGβ)) := by
    rw [C.resM_comp]
    exact hβ.comp_of_isIso hG _
  rw [← ew, e₁] at hw
  have hh := (hw.of_comp_isIso (uiso.resM _)).of_comp
  rwa [C.resM_resM_eq _ _ (show _ = vtx ![0, 1] by decide), C.resM_vtx_id] at hh

end ObjectDuals

end HigherCat.PointedMorita
