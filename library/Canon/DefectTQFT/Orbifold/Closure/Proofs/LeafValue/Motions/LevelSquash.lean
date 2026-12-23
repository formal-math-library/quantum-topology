/-
The squash of the two layers onto their levels in the bands of the runs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SideSquash
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# The two layers pressed onto their levels

The layers run on the two sides of the middle depth, in the same bands of times on the two sheets.
Each is pressed in both bands onto its own level: the lower layer in the nearer part of the band,
the upper one in the farther part, each following its profile across.

## Main definitions

* `FurtherProofs.Orbifold.bandLevel`: the level of a layer in a band.
* `FurtherProofs.Orbifold.layerBox`: the places of a layer.

## Main results

* `FurtherProofs.Orbifold.exists_levelSquash`: the squash.
-/

open Set Filter Function Topology RibbonGraphB FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- The level of a layer in the band `[p, q]`, the lower layer in the nearer half. -/
def bandLevel (p q : ℝ) (i : Fin 2) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  p + (q - p) * (![1 / 4, 3 / 4] i + φ u / 10)

/-- The places of a layer. -/
def layerBox (i : Fin 2) (e : ℝ) : Set (ℝ × ℝ) :=
  {y | layerSide i * (1 / 2 - y.1) ∈ Icc (1 / 100 : ℝ) (1 / 5) ∧ y.2 ∈ Icc e (1 - e)}

/-- The level of a layer keeps off the ends of its band. -/
theorem bandLevel_mem {p q : ℝ} (hpq : p ≤ q) (i : Fin 2) {φ : ℝ → ℝ} {u : ℝ}
    (hφ : φ u ∈ Icc (-1 : ℝ) 1) :
    bandLevel p q i φ u ∈ Icc (p + (q - p) / 10) (q - (q - p) / 10) := by
  obtain ⟨h₁, h₂⟩ := hφ
  fin_cases i <;> simp only [bandLevel, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] <;>
      constructor <;> nlinarith

/-- The places of a layer are a compact convex set on its side of the middle depth. -/
theorem layerBox_eq (i : Fin 2) (e : ℝ) : layerBox i e =
    (if i = 0 then Icc (1 / 2 + 1 / 100 : ℝ) (1 / 2 + 1 / 5)
      else Icc (1 / 2 - 1 / 5) (1 / 2 - 1 / 100)) ×ˢ Icc e (1 - e) := by
  ext ⟨d, u⟩
  fin_cases i <;> simp [layerBox, layerSide] <;> constructor <;>
    rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The squash of both layers onto their levels**: in both bands the time is linear about the
level; it is the same motion at two places of a layer with nothing to climb between them. -/
theorem exists_levelSquash {p q δ ε e : ℝ} (hp : 0 < p - δ) (hδ : 0 < δ) (hpq : p < q)
    (hq : q + δ < 1 / 2) (he : 0 < e) (hε : 0 < ε) (hε1 : 20 * ε * (q - p + 2 * δ) ≤ q - p)
    {φ : Fin 2 → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ1 : ∀ i u, φ i u ∈ Icc (-1 : ℝ) 1) :
    ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Function.Injective (M t)) ∧
      (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
        (fderiv ℝ (M t) y (0, 0, 1))) ∧
      (∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc (p - δ) (q + δ) → M 1 =ᶠ[𝓝 y] id) ∧
      (∀ y : ℝ × ℝ × ℝ, y.1 = 1 / 2 → M 1 =ᶠ[𝓝 y] id) ∧
      ∀ i, ∀ y : ℝ × ℝ × ℝ, (y.1, y.2.1) ∈ layerBox i e →
        (M 1 y).1 = y.1 ∧ (M 1 y).2.1 = y.2.1 ∧ KeepsViewer (fderiv ℝ (M 1) y) ∧
        (∃ D χ : ℝ, 0 < D ∧ ∀ v, fderiv ℝ (M 1) y v =
          (v.1, v.2.1, D * v.2.2 + χ * deriv (φ i) y.2.1 * v.2.1)) ∧
        (∀ c, sheetTime c y.2.2 ∈ Icc p q → sheetTime c (M 1 y).2.2 =
          bandLevel p q i (φ i) y.2.1 + ε * (sheetTime c y.2.2 - (p + q) / 2)) ∧
        (∀ c, sheetTime c y.2.2 ∈ Ioo p q → ∀ v, (fderiv ℝ (M 1) y v).2.2 =
          ε * v.2.2 + outward c * ((q - p) / 10) * deriv (φ i) y.2.1 * v.2.1) ∧
        ∀ y' : ℝ × ℝ × ℝ, (y'.1, y'.2.1) ∈ layerBox i e → y'.2.2 = y.2.2 →
          (∀ v ∈ uIcc y.2.1 y'.2.1, deriv (φ i) v = 0) → (M 1 y').2.2 = (M 1 y).2.2 := by
  set P : Bool → ℝ := fun j => if j then 1 / 2 + p - δ else 1 / 2 - q - δ with hP
  set a : Bool → ℝ := fun j => if j then 1 / 2 + p else 1 / 2 - q with ha
  set b : Bool → ℝ := fun j => if j then 1 / 2 + q else 1 / 2 - p with hb
  set Q : Bool → ℝ := fun j => if j then 1 / 2 + q + δ else 1 / 2 - p + δ with hQ
  set lay : Bool → Fin 2 := fun σ => if σ then 0 else 1 with hlay
  set lev : Bool → Fin 2 → ℝ → ℝ := fun j i u => 1 / 2 + outward j * bandLevel p q i (φ i) u
  have hbox : ∀ σ, layerBox (lay σ) e ⊆ halfSquare σ := fun σ y hy => by
    rw [layerBox_eq] at hy
    cases σ <;> simp [hlay, halfSquare, openSquare] at hy ⊢ <;> constructor <;>
      (try constructor) <;> (try constructor) <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  have hlev : ∀ j i, ContDiff ℝ ∞ (lev j i) := fun j i => by
    have := hφ i
    unfold lev bandLevel
    fun_prop
  have hmem : ∀ j i u, lev j i u ∈ Icc (a j + ε * (Q j - P j)) (b j - ε * (Q j - P j)) := by
    intro j i u
    obtain ⟨h₁, h₂⟩ := bandLevel_mem hpq.le i (hφ1 i u)
    cases j <;> simp [lev, ha, hb, hP, hQ, outward] <;> constructor <;> nlinarith
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hout, hhalf, hview, hin⟩ :=
    exists_sideSquash (Q := fun σ => layerBox (lay σ) e)
      (fun σ => by
        rw [layerBox_eq]
        split_ifs <;> exact isCompact_Icc.prod isCompact_Icc)
      hbox (p := P) (a := a) (b := b) (q := Q)
      (fun j => by cases j <;> simp [hP, ha] <;> linarith)
      (fun j => by cases j <;> simp [ha, hb] <;> linarith)
      (fun j => by cases j <;> simp [hb, hQ] <;> linarith)
      (by simp [hP]; linarith) (by simp [hP, hQ]; linarith) (by simp [hQ]; linarith) hε
      (by nlinarith) (τ := fun j σ => lev j (lay σ)) (fun j σ => hlev j _)
      fun j σ u => hmem j _ u
  refine ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, fun y hy => hout y fun j hj => hy ?_, hhalf,
    fun i y hy => ?_⟩
  · cases j <;> simp [hP, hQ] at hj
    · rw [abs_of_neg (by linarith [hj.2])]
      constructor <;> linarith [hj.1, hj.2]
    · rw [abs_of_pos (by linarith [hj.1])]
      constructor <;> linarith [hj.1, hj.2]
  obtain ⟨σ, rfl⟩ : ∃ σ, lay σ = i := by
    fin_cases i
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have hd : ∀ j u, deriv (lev j (lay σ)) u = outward j * ((q - p) / 10) * deriv (φ (lay σ)) u :=
    fun j u => by
      refine HasDerivAt.deriv ?_
      refine (((((((hφ (lay σ)).differentiable (by simp) u).hasDerivAt.div_const 10).const_add
        (![1 / 4, 3 / 4] (lay σ))).const_mul (q - p)).const_add p).const_mul
          (outward j)).const_add (1 / 2) |>.congr_deriv ?_
      ring
  have hslope : ∀ z : ℝ × ℝ × ℝ, (z.1, z.2.1) ∈ layerBox (lay σ) e → ∃ D χ : ℝ, 0 < D ∧
      (G 1 z).1 = z.1 ∧ (G 1 z).2.1 = z.2.1 ∧ ∀ v, fderiv ℝ (G 1) z v =
        (v.1, v.2.1, D * v.2.2 + χ * deriv (φ (lay σ)) z.2.1 * v.2.1) := by
    intro z hz
    by_cases hj : ∃ j, z.2.2 ∈ Icc (P j) (Q j)
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨e₁, e₂, -, -, ⟨D, hD, hDv⟩, -⟩ := hin j σ z hz hj
      refine ⟨D, bandWeight (P j) (a j) (b j) (Q j) z.2.2 * (outward j * ((q - p) / 10)), hD,
        e₁, e₂, fun v => ?_⟩
      rw [hDv, hd]
      simp only [mul_assoc]
    · have h := hout z fun j h => hj ⟨j, h⟩
      refine ⟨1, 0, one_pos, by simp [h.self_of_nhds], by simp [h.self_of_nhds], fun v => ?_⟩
      simp [h.fderiv_eq]
  have hband : ∀ c T, sheetTime c T ∈ Icc p q → T ∈ Icc (a c) (b c) ∧ T ∈ Icc (P c) (Q c) := by
    intro c T hT
    cases c <;> simp [sheetTime, outward, hP, ha, hb, hQ] at hT ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hT.1, hT.2]
  obtain ⟨D, χ, hD, e₁, e₂, hDv⟩ := hslope y hy
  refine ⟨e₁, e₂, hview y (.inl ⟨σ, hy⟩), ⟨D, χ, hD, hDv⟩, fun c hc => ?_, fun c hc v => ?_,
    fun y' hy' hT hflat => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hband c _ hc
    rw [(hin c σ y hy h₂).2.2.2.1 h₁]
    cases c <;> simp [sheetTime, outward, lev, hP, hQ] <;> ring
  · obtain ⟨-, h₂⟩ := hband c _ (Ioo_subset_Icc_self hc)
    rw [(hin c σ y hy h₂).2.2.2.2.2 ?_ v, hd]
    cases c <;> simp [sheetTime, outward, ha, hb] at hc ⊢ <;> constructor <;>
      linarith [hc.1, hc.2]
  · set γ : ℝ → ℝ × ℝ × ℝ := fun s =>
      (y.1 + s * (y'.1 - y.1), y.2.1 + s * (y'.2.1 - y.2.1), y.2.2)
    have hγ : ∀ s, HasDerivAt γ (y'.1 - y.1, y'.2.1 - y.2.1, 0) s := fun s => by
      refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const s y.2.2))
      · simpa using ((hasDerivAt_id s).mul_const (y'.1 - y.1)).const_add y.1
      · simpa using ((hasDerivAt_id s).mul_const (y'.2.1 - y.2.1)).const_add y.2.1
    have hline : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => (G 1 (γ s)).2.2) 0 s := fun s hs => by
      have hbx : ((γ s).1, (γ s).2.1) ∈ layerBox (lay σ) e := by
        rw [layerBox_eq] at hy hy' ⊢
        have hconv : Convex ℝ ((if lay σ = 0 then Icc (1 / 2 + 1 / 100 : ℝ) (1 / 2 + 1 / 5)
            else Icc (1 / 2 - 1 / 5) (1 / 2 - 1 / 100)) ×ˢ Icc e (1 - e)) := by
          split_ifs <;> exact (convex_Icc _ _).prod (convex_Icc _ _)
        simpa [γ] using hconv.add_smul_sub_mem hy hy' hs
      obtain ⟨D', χ', -, -, -, hv⟩ := hslope (γ s) hbx
      have hu : (γ s).2.1 ∈ uIcc y.2.1 y'.2.1 := by
        rw [← segment_eq_uIcc, segment_eq_image']
        exact ⟨s, hs, by simp [γ]⟩
      have hG₁ : ContDiff ℝ ∞ (G 1) := hG.comp (contDiff_const.prodMk contDiff_id)
      have h := (hG₁.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h)
      refine h₂.congr_deriv ?_
      show (fderiv ℝ (G 1) (γ s) (y'.1 - y.1, y'.2.1 - y.2.1, 0)).2.2 = 0
      simp [hv, hflat _ hu]
    have hconst := constant_of_has_deriv_right_zero
      (fun s hs => (hline s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hline s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    have hy₁ : γ 1 = y' := by simp [γ, ← hT]
    have hy₀ : γ 0 = y := by simp [γ]
    simpa [hy₁, hy₀] using hconst

end FurtherProofs.Orbifold

end
