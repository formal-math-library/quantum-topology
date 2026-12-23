/-
Orientations of decorated spheres under homeomorphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.IsoOfMap
import Canon.Lemmas.DefectTQFT.SmoothSphere.FanAtlas
import Canon.Lemmas.Supplements.RTDefect.Fans
import Canon.Lemmas.OrientedStratified.LocalSign

/-!
# Orientations of decorated spheres under homeomorphisms

A homeomorphism of decorated spheres that keeps the orientation of an edge keeps it also after a map
that keeps the edge, and one that keeps the orientation at a point of a triangle relates the signs
of plane charts of the two spheres.

## Main results

* `DefectTQFT.SmoothSphere.pos_of_isAffineOnHull`: edges.
* `DefectTQFT.SmoothSphere.mul_pos_of_hasLocalDegree`: triangles.
-/

open Set Filter Topology SignedModel ComplementaryLemmas.RTDefect DefectTQFT.RTDefect
open FurtherNotions.RTDefect
open DefectTQFT.StratifiedComplex hiding edgePoint
open scoped OnePoint

universe u

namespace DefectTQFT.SmoothSphere

section Frames

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {s t : Finset ℕ}

theorem support_edgePoint_subset {a b : ℕ} (h : {a, b} ∈ S.faces) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : S.support (edgePoint h r).1 ⊆ {a, b} := fun v hv => by
  rw [← ne_zero_iff_mem_support, edgePoint_apply h hr] at hv
  contrapose! hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [hv]

/-- The points of an open triangle form an open set. -/
theorem isOpen_setOf_support_eq (hs : s.card = 3) : IsOpen {x : S.Space | S.support x.1 = s} :=
  isOpen_iff_eventually.2 fun _ hx => eventually_support_eq hx hs

/-- The open triangles form an open set. -/
theorem isOpen_setOf_card_support : IsOpen {x : S.Space | (S.support x.1).card = 3} :=
  isOpen_iff_eventually.2 fun _ hx => (eventually_support_eq rfl hx).mono
    fun _ hy => (congrArg Finset.card hy).trans hx

/-- The coordinates in a triangle, as a point of the plane. -/
theorem simplexCoords_eq (hs : s.card = 2 + 1) (x : ℕ → ℝ) :
    simplexCoords hs x = ![(triangleCoord hs x).re, (triangleCoord hs x).im] := by
  ext i
  fin_cases i <;> rfl

/-- The determinant of two points of an edge is the difference of their coordinates. -/
theorem frameDet_eq_sub (hs : s.card = 1 + 1) (hsf : s ∈ S.faces) {p : Fin 2 → S.Space}
    (hps : ∀ i, S.support (p i).1 ⊆ s) : frameDet s hs (fun i => (p i).1) =
      simplexCoords hs (p 1).1 0 - simplexCoords hs (p 0).1 0 := by
  have hsum (i) : (p i).1 (s.orderEmbOfFin hs 0) + (p i).1 (s.orderEmbOfFin hs 1) = 1 := by
    have h := sum_eq_one S (p i) (subset_vertexFinset hsf) (hps i)
    rwa [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map, Fin.sum_univ_two] at h
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, simplexCoords, Fin.succ_zero_eq_one]
  linear_combination (p 1).1 (s.orderEmbOfFin hs 1) * hsum 0 -
    (p 0).1 (s.orderEmbOfFin hs 1) * hsum 1

/-- A map that keeps an edge and its ends is increasing on the edge. -/
theorem strictMonoOn_edgePoint {a b : ℕ} (hab : a ≠ b) (h : {a, b} ∈ S.faces)
    {u : S.Space ≃ₜ S.Space}
    (hu : ∀ x, S.support x.1 ⊆ {a, b} → S.support (u x).1 = S.support x.1) :
    StrictMonoOn (fun r => (u (edgePoint h r)).1 b) (Icc 0 1) := by
  have hE {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : S.support (edgePoint h r).1 ⊆ {a, b} :=
    support_edgePoint_subset h hr
  refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ ?_ fun r hr r' hr' e => ?_
  · have h₀ := (hu _ (hE (left_mem_Icc.2 zero_le_one))).trans (support_edgePoint_zero h)
    exact (eq_zero_of_support_subset _ h₀.le (by simpa using hab.symm)).trans_le
      ((u (edgePoint h 1)).2.1 b)
  · exact ((continuous_apply b).comp (continuous_subtype_val.comp
      (u.continuous.comp (continuous_edgePoint h)))).continuousOn
  · have key {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :=
      (eq_edgePoint h hab ((hu _ (hE hr)).trans_subset (hE hr))).2
    exact injOn_edgePoint h hab hr hr' (u.injective ((key hr).symm.trans
      ((congrArg (edgePoint h) e).trans (key hr'))))

/-- A map that keeps the orientation of an edge keeps it also after a map that keeps the edge. -/
theorem pos_of_isAffineOnHull (hs : s.card = 1 + 1) (ht : t.card = 1 + 1) (hsf : s ∈ S.faces)
    (htf : t ∈ S'.faces) {f : S.Space ≃ₜ S'.Space} {u : S.Space ≃ₜ S.Space}
    (hu : ∀ x, S.support x.1 ⊆ s → S.support (u x).1 = S.support x.1) {p : Fin 2 → S.Space}
    (hps : ∀ i, S.support (p i).1 ⊆ s) (hpt : ∀ i, S'.support (f (u (p i))).1 ⊆ t)
    (hf : IsAffineOnHull (fun x => f (u x)) p) (h₀ : frameDet s hs (fun i => (p i).1) ≠ 0)
    (h₀' : frameDet t ht (fun i => (f (u (p i))).1) ≠ 0)
    (ho : ∀ x, S.support x.1 = s → S'.support (f x).1 = t →
      ∃ g, HasLocalDegree (S.orient s * S'.orient t) g (simplexCoords hs x.1) ∧
        ∀ᶠ y in 𝓝 x, S.support y.1 = s → simplexCoords ht (f y).1 = g (simplexCoords hs y.1)) :
    0 < ((S.orient s : ℤ) : ℝ) * frameDet s hs (fun i => (p i).1) *
      (((S'.orient t : ℤ) : ℝ) * frameDet t ht fun i => (f (u (p i))).1) := by
  let a := s.orderEmbOfFin hs 0
  let b := s.orderEmbOfFin hs 1
  have hab : a ≠ b := by simp [a, b]
  have hsab : s = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (hs.trans_le (Finset.card_pair hab).ge)).symm
    simp [Finset.insert_subset_iff, a, b]
  have h : {a, b} ∈ S.faces := hsab ▸ hsf
  let X (i : Fin 2) : ℝ := simplexCoords hs (p i).1 0
  let Z (i : Fin 2) : ℝ := simplexCoords ht (f (u (p i))).1 0
  let y (τ : ℝ) : S.Space := u (edgePoint h (X 0 + τ * (X 1 - X 0)))
  have hyc : Continuous y := u.continuous.comp ((continuous_edgePoint h).comp (by fun_prop))
  have hy {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : X 0 + τ * (X 1 - X 0) ∈ Icc (0 : ℝ) 1 ∧
      S.support (y τ).1 = s ∧ S'.support (f (y τ)).1 = t ∧
        simplexCoords ht (f (y τ)).1 0 = Z 0 + τ * (Z 1 - Z 0) := by
    have hw (i) : 0 < ![1 - τ, τ] i := by fin_cases i <;> simp [hτ.1, hτ.2]
    obtain ⟨x, hx, hfx⟩ := hf ![1 - τ, τ] ⟨fun i => (hw i).le, by simp⟩
    have hxs := support_eq_of_pos hps h₀ hw hx
    have hxt := support_eq_of_pos hpt h₀' hw hfx
    have hxb : simplexCoords hs x.1 0 = X 0 + τ * (X 1 - X 0) := by
      simp only [simplexCoords, hx, Fin.sum_univ_two, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, X]
      ring
    obtain ⟨h₁, h₂⟩ := eq_edgePoint h hab (hxs.trans hsab).le
    have hyx : y τ = u x := congrArg u ((congrArg (edgePoint h) hxb.symm).trans h₂)
    rw [hyx]
    refine ⟨hxb ▸ h₁, (hu x hxs.le).trans hxs, hxt, ?_⟩
    simp only [simplexCoords, hfx, Fin.sum_univ_two, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Z]
    ring
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨g, hg, hgf⟩ := ho (y (1 / 2)) (hy hm).2.1 (hy hm).2.2.1
  have hv : Continuous fun τ => simplexCoords hs (y τ).1 := continuous_pi fun i =>
    (continuous_apply _).comp (continuous_subtype_val.comp hyc)
  obtain ⟨τ, ⟨h₁, h₂⟩, h₃, h₄⟩ := (((((hv.tendsto (1 / 2)).eventually hg.eventually_pos).and
    ((hyc.tendsto (1 / 2)).eventually hgf)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hm.2)).exists
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.trans h₃, h₄⟩
  rw [frameDet_eq_sub hs hsf hps] at h₀ ⊢
  rw [frameDet_eq_sub ht htf hpt]
  -- the map moves the second point in the direction of the edge
  have hmono := strictMonoOn_edgePoint hab h (u := u) (hsab ▸ hu)
  have hδ : 0 < (simplexCoords hs (y τ).1 0 - simplexCoords hs (y (1 / 2)).1 0) * (X 1 - X 0) := by
    have hne : X 1 ≠ X 0 := sub_ne_zero.1 h₀
    rcases hne.lt_or_gt with hX | hX
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hmono (hy hτ).1 (hy hm).1 (by nlinarith)))
        (sub_neg.2 hX)
    · exact mul_pos (sub_pos.2 (hmono (hy hm).1 (hy hτ).1 (by nlinarith))) (sub_pos.2 hX)
  have h₅ := h₁ fun e => hδ.ne' (by rw [e, sub_self, zero_mul])
  rw [← h₂ (hy hτ).2.1, ← hgf.self_of_nhds (hy hm).2.1, (hy hτ).2.2.2, (hy hm).2.2.2,
    SignedModel.sign_mul] at h₅
  refine pos_of_mul_pos_right (a := (τ - 1 / 2) *
    (simplexCoords hs (y τ).1 0 - simplexCoords hs (y (1 / 2)).1 0) ^ 2)
    ((mul_pos h₅ hδ).trans_eq ?_) (mul_nonneg (sub_nonneg.2 h₃.le) (sq_nonneg _))
  simp only [sign, X, Z]
  ring

end Frames

variable {D : DefectTQFT.DefectData.{u} 3} {S S' : StratifiedComplex D.Label 1} {s t : Finset ℕ}

/-- A homeomorphism that keeps the orientation at a point of a triangle relates the signs of plane
charts of the two spheres. -/
theorem mul_pos_of_hasLocalDegree {c : S.Space ≃ₜ OnePoint ℂ} {c' : S'.Space ≃ₜ OnePoint ℂ}
    {ε ε' : ℝ} (h : HasChartSign c ε) (h' : HasChartSign c' ε') {f : S.Space ≃ₜ S'.Space}
    (hf : ∀ x, c' (f x) = c x) (hs : s.card = 2 + 1) (ht : t.card = 2 + 1) {x : S.Space}
    (hx : S.support x.1 = s) (hfx : S'.support (f x).1 = t) (hc : c x ≠ ∞)
    {g : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hg : HasLocalDegree (S.orient s * S'.orient t) g (simplexCoords hs x.1))
    (hgf : ∀ᶠ y in 𝓝 x, S.support y.1 = s →
      simplexCoords ht (f y).1 = g (simplexCoords hs y.1)) : 0 < ε * ε' := by
  have hsf : s ∈ S.faces := hx ▸ x.2.2.2.1
  have htf : t ∈ S'.faces := hfx ▸ (f x).2.2.2.1
  obtain ⟨p, hps, hp, hpz, hpx⟩ := exists_triangleFrame hs hsf
  obtain ⟨q, hqt, hq, -, hqx⟩ := exists_triangleFrame ht htf
  obtain ⟨Y, hY⟩ := exists_hullMap hsf p hps
  obtain ⟨Z, hZ⟩ := exists_hullMap htf q hqt
  obtain ⟨hYc, hYi⟩ := hullMap_spec (hp ▸ one_ne_zero) hY
  obtain ⟨hV, hZc, hZi⟩ := hullMap_read c' (hullMap_spec (hq ▸ one_ne_zero) hZ)
  obtain ⟨hz, hxz⟩ := hpx x hx
  have hYz : Y (triangleCoord hs x.1) = x := Subtype.ext ((hY _ hz).trans hxz.symm)
  -- the map between the triangles
  let κ (w : ℂ) : ℂ := triangleCoord ht (f (Y w)).1
  let U : Set ℂ := openTriangle ∩ Y ⁻¹' (f ⁻¹' {y | S'.support y.1 = t})
  have hU : IsOpen U := hYc.isOpen_inter_preimage isOpen_openTriangle
    ((isOpen_setOf_support_eq ht).preimage f.continuous)
  have hκ {w : ℂ} (hw : w ∈ U) : κ w ∈ openTriangle ∧ Z (κ w) = f (Y w) :=
    ⟨(hqx _ hw.2).1, Subtype.ext ((hZ _ (hqx _ hw.2).1).trans (hqx _ hw.2).2.symm)⟩
  have hκc : ContinuousOn κ U := by
    have h (i : ℕ) : ContinuousOn (fun w => (f (Y w)).1 i) U :=
      ((continuous_apply i).comp (continuous_subtype_val.comp f.continuous)).comp_continuousOn
        (hYc.mono inter_subset_left)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ((h _).prodMk (h _))
  have hκi : InjOn κ U := fun w hw w' hw' e => hYi hw.1 hw'.1 (f.injective
    ((hκ hw).2.symm.trans ((congrArg Z e).trans (hκ hw').2)))
  have hzU : triangleCoord hs x.1 ∈ U := ⟨hz, by
    change S'.support (f (Y _)).1 = t
    rw [hYz, hfx]⟩
  have hsign : Complex.localSign κ (triangleCoord hs x.1) = sign (S.orient s * S'.orient t) := by
    refine HasLocalDegree.localSign_eq (simplexCoords_eq hs x.1 ▸ hg) hU hκc hκi hzU ?_
    have h₁ := (hYc.continuousAt (isOpen_openTriangle.mem_nhds hz)).eventually (hYz.symm ▸ hgf)
    filter_upwards [h₁, isOpen_openTriangle.mem_nhds hz] with w hw hwT
    have h₂ := hw (support_eq_of_pos hps (hp ▸ one_ne_zero) hwT (hY w hwT))
    rw [simplexCoords_eq, simplexCoords_eq, hY w hwT, hpz] at h₂
    exact h₂
  have hcZ {w : ℂ} (hw : w ∈ U) : c' (Z (κ w)) = c (Y w) := by rw [(hκ hw).2, hf]
  have hκV : c' (Z (κ (triangleCoord hs x.1))) ≠ ∞ := by rwa [hcZ hzU, hYz]
  have hcomp := Complex.localSign_comp hU hκc hκi hV hZc hZi hzU ⟨(hκ hzU).1, hκV⟩
  rw [Complex.localSign_congr (g' := fun w => (c (Y w)).elim 0 id) (by
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact congrArg (fun x : OnePoint ℂ => x.elim 0 id) (hcZ hw)), hsign, sign_mul] at hcomp
  have h₁ := h hs hsf hps (hp ▸ one_ne_zero) hY hz (hYz.symm ▸ hc)
  have h₂ := h' ht htf hqt (hq ▸ one_ne_zero) hZ (hκ hzU).1 hκV
  rw [hp, hcomp] at h₁
  rw [hq] at h₂
  refine pos_of_mul_pos_left ((mul_pos h₁ h₂).trans_eq ?_) (sq_nonneg (Complex.localSign
    (fun w => (c' (Z w)).elim 0 id) (κ (triangleCoord hs x.1)) * sign (S.orient s) *
      sign (S'.orient t)))
  simp only [sign]
  ring

/-- The open triangles of a decorated sphere are dense. -/
theorem dense_setOf_card_support (hS : IsDefectSphere D.adjacency (i := 0) S) :
    Dense {x : S.Space | (S.support x.1).card = 3} := fun x => by
  have h : {x : S.Space | (S.support x.1).card = 3} = {x | S.support x.1 ∈ facesOf S 3} := by
    ext x
    exact (mem_facesOf.trans (and_iff_right x.2.2.2.1)).symm
  rw [h, closure_setOf_support fun s hs => (mem_facesOf.1 hs).1]
  exact mem_lowerFaces.2 ⟨nonempty_of_mem_faces x.2.2.2.1,
    Supplements.exists_facesOf_three hS x.2.2.2.1⟩

end DefectTQFT.SmoothSphere
