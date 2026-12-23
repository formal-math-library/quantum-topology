/-
The coordinates of a corner on the star of its vertex and on its triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SheetFrame
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# The coordinates of a corner

A frame gives coordinates on the image of the chart of a vertex, which holds the faces at the
vertex and is affine on each of them.  Every triangle of the shadow at the vertex lies in the
closed sheet of a frame in which a given listing of it turns positively.

## Main definitions

* `Canon.ShadowRow.cornerCoord`: the coordinates.
* `Canon.ShadowRow.sheetTurn`: twice the oriented area of a triangle of the plane.

## Main results

* `Canon.ShadowRow.IsSetting.exists_triangleFrame`: the frame of a listed triangle.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The coordinates of a point in a frame of a chart. -/
def cornerCoord (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (G : (Fin 4 → ℝ) → E) (x : E) : Fin 4 → ℝ :=
  A (LineField.cubeCoord G x)

/-- Twice the oriented area of the triangle `a b c` of the plane. -/
def sheetTurn (a b c : ℂ) : ℝ :=
  (conj (b - a) * (c - a)).im

/-- The plane point as a linear map. -/
def planeLinear : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
  (LinearMap.fst ℝ ℂ ℂ).comp sheetCoord.toLinearMap

/-- The plane point is that of the linear map. -/
theorem planeLinear_apply (q : Fin 4 → ℝ) : planeLinear q = LineField.planeCoord q := rfl

/-- A linear map of the plane without kernel turns the standard frame one way or the other. -/
theorem im_conj_mul_ne_zero {l : ℂ →ₗ[ℝ] ℂ} (hl : Function.Injective l) :
    (conj (l 1) * l Complex.I).im ≠ 0 := fun h0 => by
  have ha : l 1 ≠ 0 := fun e => one_ne_zero (hl (e.trans (map_zero l).symm))
  set r : ℝ := (conj (l 1) * l Complex.I).re / Complex.normSq (l 1)
  have hn : Complex.normSq (l 1) ≠ 0 := Complex.normSq_eq_zero.not.2 ha
  have hb : l Complex.I = (r : ℂ) * l 1 := by
    have e : conj (l 1) * l Complex.I = (((conj (l 1) * l Complex.I).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using h0)
    have e' : conj (l 1) * l Complex.I = conj (l 1) * ((r : ℂ) * l 1) := by
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hn]
      exact e
    exact mul_left_cancel₀ ((map_ne_zero _).2 ha) e'
  rw [← Complex.real_smul, ← map_smul] at hb
  have := congrArg Complex.im (hl hb)
  simp at this

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {s : Finset E}

/-- The faces at a vertex lie in the image of its chart. -/
theorem IsSetting.convexHull_subset_image (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hs : s ∈ K.faces) (hvs : v ∈ convexHull ℝ (s : Set E)) :
    convexHull ℝ (s : Set E) ⊆ g v '' Icc (-1) 1 := by
  obtain ⟨b, hb⟩ := h.exists_half v hv s hs hvs
  refine hb.trans ?_
  rw [← chartHalf_union g v]
  cases b
  exacts [subset_union_right, subset_union_left]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- A point of the image of the chart is the chart at its coordinates. -/
theorem IsSetting.cubeCoord_spec {x : E} (hx : x ∈ g v '' Icc (-1) 1) :
    LineField.cubeCoord (g v) x ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g v (LineField.cubeCoord (g v) x) = x :=
  ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- In the coordinates of a frame the shadow is the model. -/
theorem IsSheetFrame.mem_iff_cornerCoord (hA : IsSheetFrame X (g v) κ A) {x : E}
    (hx : x ∈ g v '' Icc (-1) 1) : x ∈ X ↔ InModel κ (cornerCoord A (g v) x) := by
  obtain ⟨h1, h2⟩ := IsSetting.cubeCoord_spec hx
  have := hA.mem_iff _ h1
  rwa [h2] at this

/-- The coordinates are continuous on the image of the chart. -/
theorem IsSetting.continuousOn_cornerCoord (h : IsSetting oW X T K g) (hv : v ∈ X)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) :
    ContinuousOn (cornerCoord A (g v)) (g v '' Icc (-1) 1) :=
  A.continuous_of_finiteDimensional.comp_continuousOn
    ((h.isPositiveCube v hv).1.continuousOn_invFunOn isCompact_Icc)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The coordinates of a frame are injective on the image of the chart. -/
theorem IsSheetFrame.injOn_cornerCoord (hA : IsSheetFrame X (g v) κ A) :
    InjOn (cornerCoord A (g v)) (g v '' Icc (-1) 1) := fun x hx y hy e => by
  rw [← (IsSetting.cubeCoord_spec hx).2, ← (IsSetting.cubeCoord_spec hy).2, hA.injective e]

/-- The coordinates are affine on the faces inside the chart. -/
theorem IsSetting.exists_affine_cornerCoord (h : IsSetting oW X T K g) (hv : v ∈ X)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (hs : s ∈ K.faces)
    (hsub : convexHull ℝ (s : Set E) ⊆ g v '' Icc (-1) 1) :
    ∃ a : E →ᵃ[ℝ] Fin 4 → ℝ, EqOn (cornerCoord A (g v)) a (convexHull ℝ (s : Set E)) := by
  obtain ⟨a, ha⟩ := h.exists_affine v hv s hs hsub
  exact ⟨A.toAffineMap.comp a, fun x hx => congrArg A (ha hx)⟩

/-- The coordinates take segments of a face inside the chart to segments. -/
theorem IsSetting.cornerCoord_lineMap (h : IsSetting oW X T K g) (hv : v ∈ X)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (hs : s ∈ K.faces)
    (hsub : convexHull ℝ (s : Set E) ⊆ g v '' Icc (-1) 1) {p x : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) (hx : x ∈ convexHull ℝ (s : Set E)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    cornerCoord A (g v) (AffineMap.lineMap p x τ) =
      cornerCoord A (g v) p + τ • (cornerCoord A (g v) x - cornerCoord A (g v) p) := by
  obtain ⟨a, ha⟩ := h.exists_affine_cornerCoord hv A hs hsub
  rw [ha ((convex_convexHull ℝ _).lineMap_mem hp hx hτ), AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_module', ← ha hp, ← ha hx, add_comm]

/-- **The frame of a listed triangle.**  A triangle of the shadow at the vertex lies in the closed
sheet of a frame in which the listing turns positively. -/
theorem IsSetting.exists_triangleFrame (h : IsSetting oW X T K g) {p : Fin 3 → E}
    (hp : (restrict K X).IsOrderedFace p) :
    ∃ (κ : Fin 3) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ), IsSheetFrame X (g (p 0)) κ A ∧
      (∀ x ∈ convexHull ℝ (range p), InSheet κ (cornerCoord A (g (p 0)) x)) ∧
        0 < sheetTurn (LineField.planeCoord (cornerCoord A (g (p 0)) (p 0)))
          (LineField.planeCoord (cornerCoord A (g (p 0)) (p 1)))
          (LineField.planeCoord (cornerCoord A (g (p 0)) (p 2))) := by
  classical
  obtain ⟨hinj, hpf⟩ := hp
  set v := p 0
  have ht : Finset.univ.image p ∈ (restrict K X).faces := by convert hpf
  set t := Finset.univ.image p
  have hcoe : (t : Set E) = range p := by simp [t]
  rw [← hcoe]
  have hv : v ∈ X := ht.2 (by simp [t, v])
  have hsub := h.convexHull_subset_image hv ht.1 (subset_convexHull ℝ _ (by simp [t, v]))
  have hXt : convexHull ℝ (t : Set E) ⊆ X := fun x hx =>
    h.fullSet_eq.subset (mem_biUnion (x := t) ht hx)
  obtain ⟨κ, n, B, hB, hcov⟩ := h.exists_sheetFrames hv
  -- the triangle over the plane
  let lin : ℂ →ₗ[ℝ] E :=
    Complex.reLm.smulRight (p 1 - p 0) + Complex.imLm.smulRight (p 2 - p 0)
  let ψ : ℂ →ᵃ[ℝ] E := lin.toAffineMap + AffineMap.const ℝ ℂ (p 0)
  have hψ : ∀ z : ℂ, ψ z = z.re • (p 1 - p 0) + z.im • (p 2 - p 0) + p 0 := fun z => rfl
  have hind : AffineIndependent ℝ p := by
    refine ((restrict K X).indep ht).comp_embedding
      ⟨fun i => ⟨p i, by simp [t]⟩, fun i j e => hinj (congrArg Subtype.val e)⟩
  have hψinj : Function.Injective ψ := fun z w e => by
    have hl := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 hind
    rw [hψ, hψ] at e
    have h0 : (z.re - w.re) • (p 1 - p 0) + (z.im - w.im) • (p 2 - p 0) = 0 := by
      rw [sub_smul, sub_smul]
      linear_combination (norm := abel) e
    have := Fintype.linearIndependent_iff.1
      (hl.comp (![⟨1, by decide⟩, ⟨2, by decide⟩] : Fin 2 → {i : Fin 3 // i ≠ 0})
        (by intro i j; fin_cases i <;> fin_cases j <;> simp)) ![z.re - w.re, z.im - w.im]
      (by simpa [Fin.sum_univ_two, vsub_eq_sub] using h0)
    exact Complex.ext (sub_eq_zero.1 (this 0)) (sub_eq_zero.1 (this 1))
  let Δ : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}
  have hΔ : ψ '' Δ = convexHull ℝ (t : Set E) := by
    ext x
    constructor
    · rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
      rw [hcoe]
      have := (convex_convexHull ℝ (range p)).sum_mem (t := Finset.univ)
        (w := ![1 - z.re - z.im, z.re, z.im]) (z := p)
        (fun i _ => by fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three]; ring) (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
      convert this using 1
      rw [hψ]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    · intro hx
      rw [hcoe] at hx
      obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_of_mem_convexHull hx
      have h1 := hw.2
      rw [Fin.sum_univ_three] at h1
      refine ⟨⟨w 1, w 2⟩, ⟨hw.1 1, hw.1 2, ?_⟩, ?_⟩
      · show w 1 + w 2 ≤ 1
        linarith [hw.1 0]
      · rw [hψ]
        show _ = ∑ i : Fin 3, w i • p i
        simp only [Fin.sum_univ_three]
        rw [show w 0 = 1 - w 1 - w 2 by linarith]
        module
  -- the sheet with interior in the triangle
  obtain ⟨a, ha⟩ := h.exists_affine v hv t ht.1 hsub
  let b : ℂ →ᵃ[ℝ] Fin 4 → ℝ := a.comp ψ
  have hb : ∀ z ∈ Δ, b z = LineField.cubeCoord (g v) (ψ z) := fun z hz =>
    (ha (hΔ.subset (mem_image_of_mem ψ hz))).symm
  have hbc : Continuous b := b.continuous_of_finiteDimensional
  let C : Option (Fin n) → Set ℂ := fun i =>
    match i with
    | none => (interior Δ)ᶜ
    | some i => {z | InSheet κ (B i (b z))}
  have hCcl : ∀ i, IsClosed (C i) := by
    rintro (_ | i)
    · exact isOpen_interior.isClosed_compl
    · have hc : Continuous fun z => B i (b z) := (B i).continuous_of_finiteDimensional.comp hbc
      exact (isClosed_eq ((continuous_apply (2 : Fin 4)).comp hc) continuous_const).inter
        ((isClosed_eq ((continuous_apply (3 : Fin 4)).comp hc) continuous_const).inter
          (isClosed_eq ((continuous_sideFun κ).comp (continuous_planeCoord.comp hc))
            continuous_const))
  have hCu : ⋃ i, C i = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ interior Δ
    · have hzt := hΔ.subset (mem_image_of_mem ψ (interior_subset hz))
      obtain ⟨hc1, hc2⟩ := IsSetting.cubeCoord_spec (hsub hzt)
      obtain ⟨i, hi⟩ := hcov _ hc1 (hc2.symm ▸ hXt hzt)
      exact mem_iUnion.2 ⟨some i, show InSheet κ (B i (b z)) by
        rw [hb z (interior_subset hz)]; exact hi⟩
    · exact mem_iUnion.2 ⟨none, hz⟩
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hne : (interior Δ).Nonempty :=
    ⟨(⟨1 / 4, 1 / 4⟩ : ℂ), interior_maximal (show {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} ⊆ Δ
      from fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hopen
      (by norm_num)⟩
  obtain ⟨z₁, hz₁, hz₁u⟩ := (dense_iUnion_interior_of_closed hCcl hCu).inter_open_nonempty _
    isOpen_interior hne
  obtain ⟨o, hzo⟩ := mem_iUnion.1 hz₁u
  obtain ⟨i, rfl⟩ : ∃ i, o = some i := by
    cases o with
    | none => exact absurd hz₁ (interior_subset hzo : z₁ ∈ (interior Δ)ᶜ)
    | some i => exact ⟨i, rfl⟩
  let U : Set ℂ := interior Δ ∩ interior (C (some i))
  have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
  have hU : ∀ z ∈ U, z ∈ Δ ∧ InSheet κ (B i (b z)) := fun z hz =>
    ⟨interior_subset hz.1, (interior_subset hz.2 : z ∈ C (some i))⟩
  -- the plane map
  let π : ℂ →ᵃ[ℝ] ℂ := (planeLinear.comp (B i)).toAffineMap.comp b
  have hπ : ∀ z, π z = LineField.planeCoord (B i (b z)) := fun z => rfl
  have hπinj : Function.Injective π.linear := by
    refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
    obtain ⟨τ, hτ, hmem⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ τ • d + z₁ ∈ U := by
      have hc : Continuous fun τ : ℝ => τ • d + z₁ := by fun_prop
      obtain ⟨τ, h1, h2⟩ := ((((hc.tendsto' 0 z₁ (by simp)).eventually
        (hUo.mem_nhds (show z₁ ∈ U from ⟨hz₁, hzo⟩))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
      exact ⟨τ, h2, h1⟩
    obtain ⟨hwΔ, hw⟩ := hU _ hmem
    obtain ⟨hzΔ, hz⟩ := hU z₁ ⟨hz₁, hzo⟩
    have hplane : π (τ • d + z₁) = π z₁ := by
      rw [← vadd_eq_add, π.map_vadd, map_smul, hd, smul_zero, zero_vadd]
    have e : B i (b (τ • d + z₁)) = B i (b z₁) := by
      rw [hw.eq_sheetPoint, hz.eq_sheetPoint]
      exact congrArg sheetPoint hplane
    rw [hb _ hwΔ, hb _ hzΔ] at e
    have hψe := (hB i).injOn_cornerCoord (hsub (hΔ.subset (mem_image_of_mem ψ hwΔ)))
      (hsub (hΔ.subset (mem_image_of_mem ψ hzΔ))) e
    exact (smul_eq_zero.1 (add_eq_right.1 (hψinj hψe))).resolve_left hτ
  have hπopen : IsOpenMap π :=
    (AffineMap.isOpenMap_linear_iff.1 (π.linear.isOpenMap_of_finiteDimensional
      (LinearMap.injective_iff_surjective.1 hπinj)))
  have hcore : ∀ z ∈ U, π z ∈ sheetCore κ := fun z hz => by
    by_contra hn
    obtain ⟨τ, hτ, hτV⟩ : ∃ τ : ℝ, 0 < τ ∧ π z - ⟨τ, τ⟩ ∈ π '' U := by
      have hc : Continuous fun τ : ℝ => π z - ⟨τ, τ⟩ :=
        continuous_const.sub ((Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_id.prodMk continuous_id)).congr fun τ => by apply Complex.ext <;> simp)
      obtain ⟨τ, h1, h2⟩ := ((((hc.tendsto' 0 (π z) (Complex.ext (by simp) (by simp))).eventually
        ((hπopen U hUo).mem_nhds (mem_image_of_mem π hz)))).filter_mono
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
      exact ⟨τ, h2, h1⟩
    obtain ⟨w, hw, e⟩ := hτV
    have := (hU w hw).2.2.2
    rw [← hπ, e] at this
    exact (sideFun_sub_diagonal_neg hn hτ).ne this
  -- every point of the triangle
  have hall : ∀ x ∈ convexHull ℝ (t : Set E), InSheet κ (cornerCoord (B i) (g v) x) := by
    intro x hx
    obtain ⟨z, hzΔ, rfl⟩ := hΔ.symm.subset hx
    show InSheet κ (B i (LineField.cubeCoord (g v) (ψ z)))
    rw [← hb z hzΔ]
    set q := B i (b z) with hq
    have hqm : InModel κ q := by
      rw [hq, hb z hzΔ]
      exact ((hB i).mem_iff_cornerCoord (hsub hx)).1 (hXt hx)
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0]
      exact ⟨rfl, rfl, by
        rw [show LineField.planeCoord (0 : Fin 4 → ℝ) = 0 from rfl]
        exact (sideFun_eq_zero_iff κ 0).2 (by
          rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) κ with e | e | e <;> simp [e])⟩
    -- a point of the sheet from which the segment avoids the vertex
    obtain ⟨z₀, hz₀, havoid⟩ : ∃ z₀ ∈ U, ∀ τ ∈ Ioc (0 : ℝ) 1,
        sheetPoint (π z₀) + τ • (q - sheetPoint (π z₀)) ≠ 0 ∨ κ ≠ 2 := by
      obtain ⟨z₀, hz₀, hu⟩ : ∃ z₀ ∈ U, π z₀ ≠ 0 ∧
          (LineField.planeCoord q ≠ 0 → (conj (LineField.planeCoord q) * π z₀).im ≠ 0) := by
        have hVo := hπopen U hUo
        obtain ⟨u₀, hu₀⟩ : (π '' U).Nonempty := ⟨_, mem_image_of_mem π ⟨hz₁, hzo⟩⟩
        obtain ⟨u, ⟨z₀, hz₀, rfl⟩, hu⟩ : ∃ u ∈ π '' U, u ≠ 0 ∧
            (LineField.planeCoord q ≠ 0 → (conj (LineField.planeCoord q) * u).im ≠ 0) := by
          rcases eq_or_ne (LineField.planeCoord q) 0 with hw | hw
          · obtain ⟨u, hu, hu'⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ hVo
              ⟨u₀, hu₀⟩
            exact ⟨u, hu, hu', fun h => absurd hw h⟩
          · have hc : Continuous fun τ : ℝ => u₀ + (τ : ℂ) * (Complex.I * LineField.planeCoord q) := by
              fun_prop
            have hf : ∀ τ : ℝ, (conj (LineField.planeCoord q) *
                (u₀ + (τ : ℂ) * (Complex.I * LineField.planeCoord q))).im =
                (conj (LineField.planeCoord q) * u₀).im + τ * Complex.normSq (LineField.planeCoord q) := fun τ => by
              simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
              ring
            have hn : Complex.normSq (LineField.planeCoord q) ≠ 0 := Complex.normSq_eq_zero.not.2 hw
            have hne' : ∀ᶠ τ : ℝ in 𝓝[≠] 0, τ ≠ -(conj (LineField.planeCoord q) * u₀).im /
                Complex.normSq (LineField.planeCoord q) := by
              rcases eq_or_ne (-(conj (LineField.planeCoord q) * u₀).im /
                  Complex.normSq (LineField.planeCoord q)) 0 with e | e
              · rw [e]
                exact eventually_nhdsWithin_of_forall fun τ hτ => hτ
              · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds e.symm)
            obtain ⟨τ, h1, h2⟩ := ((((hc.tendsto' 0 u₀ (by simp)).eventually
              (hVo.mem_nhds hu₀)).filter_mono nhdsWithin_le_nhds).and hne').exists
            refine ⟨_, h1, fun e => h2 ?_, fun _ e => h2 ?_⟩ <;>
              rw [eq_div_iff hn]
            · have := congrArg (fun u => (conj (LineField.planeCoord q) * u).im) e
              simp only [hf, mul_zero, Complex.zero_im] at this
              linarith
            · rw [hf] at e
              linarith
        exact ⟨z₀, hz₀, hu⟩
      refine ⟨z₀, hz₀, fun τ hτ => .inl fun e => ?_⟩
      have ep := congrArg planeLinear e
      simp only [map_add, map_smul, map_sub, map_zero, planeLinear_apply,
        LineField.planeCoord_sheetPoint] at ep
      rcases hτ.2.eq_or_lt with rfl | hlt
      · exact h0 (by simpa using e)
      rcases eq_or_ne (LineField.planeCoord q) 0 with hw | hw
      · rw [hw] at ep
        have : (1 - τ) • π z₀ = 0 := by rw [← ep]; module
        rcases smul_eq_zero.1 this with h | h
        · linarith
        · exact hu.1 h
      · have h' := congrArg (fun u => (conj (LineField.planeCoord q) * u).im) ep
        simp only [Complex.real_smul, mul_zero, Complex.zero_im] at h'
        have e2 : (conj (LineField.planeCoord q) * (π z₀ + (τ : ℂ) * (LineField.planeCoord q - π z₀))).im =
            (1 - τ) * (conj (LineField.planeCoord q) * π z₀).im := by
          simp [Complex.mul_im, Complex.mul_re]
          ring
        rw [e2] at h'
        rcases mul_eq_zero.1 h' with h | h
        · linarith
        · exact hu.2 hw h
    obtain ⟨hz₀Δ, hz₀s⟩ := hU z₀ hz₀
    have h0' : B i (b z₀) = sheetPoint (π z₀) := by rw [hπ]; exact hz₀s.eq_sheetPoint
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, sheetPoint (π z₀) + τ • (q - sheetPoint (π z₀)) =
        cornerCoord (B i) (g v) (AffineMap.lineMap (ψ z₀) (ψ z) τ) := fun τ hτ => by
      rw [h.cornerCoord_lineMap hv (B i) ht.1 hsub (hΔ.subset (mem_image_of_mem ψ hz₀Δ)) hx hτ]
      simp only [cornerCoord, ← hb _ hz₀Δ, ← hb _ hzΔ, h0', hq]
    obtain ⟨e2, e3, hφ⟩ := eq_zero_of_ray_core (κ := κ) (d := q - sheetPoint (π z₀)) (hcore z₀ hz₀)
      (fun τ hτ => by
        have hm := (convex_convexHull ℝ (t : Set E)).lineMap_mem
          (hΔ.subset (mem_image_of_mem ψ hz₀Δ)) hx (Ioc_subset_Icc_self hτ)
        rw [hseg τ (Ioc_subset_Icc_self hτ)]
        exact ((hB i).mem_iff_cornerCoord (hsub hm)).1 (hXt hm))
      fun hκ τ hτ => (havoid τ hτ).resolve_right fun h => h hκ
    refine ⟨?_, hqm.1, ?_⟩
    · simpa [sheetPoint] using e2
    · simpa using hφ 1 (by simp)
  -- the orientation
  have h1 : LineField.planeCoord (cornerCoord (B i) (g v) (p 0)) = π 0 ∧
      LineField.planeCoord (cornerCoord (B i) (g v) (p 1)) = π 1 ∧
      LineField.planeCoord (cornerCoord (B i) (g v) (p 2)) = π Complex.I := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hπ, hb _ (by simp [Δ]), cornerCoord] <;> simp [hψ]
  have hturn : sheetTurn (LineField.planeCoord (cornerCoord (B i) (g v) (p 0)))
      (LineField.planeCoord (cornerCoord (B i) (g v) (p 1)))
      (LineField.planeCoord (cornerCoord (B i) (g v) (p 2))) ≠ 0 := by
    rw [h1.1, h1.2.1, h1.2.2, sheetTurn, ← vsub_eq_sub, ← vsub_eq_sub, ← π.linearMap_vsub,
      ← π.linearMap_vsub, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero]
    exact im_conj_mul_ne_zero hπinj
  rcases hturn.lt_or_gt with hneg | hpos
  swap
  · exact ⟨κ, B i, hB i, hall, hpos⟩
  refine ⟨κ, (sheetFlip κ).comp (B i), (hB i).flip, fun x hx => ?_, ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hall x hx
    obtain ⟨-, f1, f2, f3, -⟩ := sheetFlip_spec κ (cornerCoord (B i) (g v) x)
    exact ⟨f2.trans e1, f3.trans (by rw [e2, neg_zero]), f1.trans e3⟩
  · have hflip : ∀ q, LineField.planeCoord (sheetFlip κ q) =
        if κ = 2 then ⟨q 1, q 0⟩ else ⟨q 0, -q 1⟩ := fun q => by
      rw [sheetFlip_apply]; split_ifs <;> rfl
    simp only [sheetTurn, cornerCoord, LinearMap.comp_apply, hflip] at hneg ⊢
    split_ifs <;>
      simp only [LineField.planeCoord, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im] at hneg ⊢ <;> linarith

end Canon.ShadowRow

end
