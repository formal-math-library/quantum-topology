/-
Orbits of the group of an ideal polygon in hyperbolic space: isotropy, distances, thick part.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Orbits
import Canon.Lemmas.ComplementaryLemmas.Pinching.Slab
import Canon.Lemmas.ComplementaryLemmas.Pinching.SpaceQuotient

/-!
# Orbits in hyperbolic space

The group of an ideal polygon acts on the points of hyperbolic space over the convex hull of its
limit set as it acts on the hyperbolic plane: with the same isotropy groups, the same distances and
the same thick part.

## Main results

* `Pinching.isIdealPolygon_triangle`, `Pinching.isIdealPolygon_quadrilateral`.
-/

open Set Topology UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The triangle is an ideal polygon. -/
theorem isIdealPolygon_triangle : triangle.IsIdealPolygon triangleSide where
  refl_eq _ := rfl
  height_eq _ := rfl
  base_eq := rfl
  exists_endHeight_eq_zero x y _ h := by
    have e0 : (triangleSide 0).endHeight x y = 2 * (y * (x + y)) := by
      simp only [triangleSide, Geodesic.endHeight, leftSide, cons_val]
      ring
    have e1 : (triangleSide 1).endHeight x y = (x - y) * (x + y) := by
      simp only [triangleSide, Geodesic.endHeight, bottomSide, cons_val]
      ring
    have e2 : (triangleSide 2).endHeight x y = 2 * (y * (y - x)) := by
      simp only [triangleSide, Geodesic.endHeight, rightSide, cons_val]
      ring
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, 2, by decide, by rw [e0]; ring, by rw [e2]; ring⟩
    · have hy2 := pow_two_pos_of_ne_zero hy
      have h3 : (x - y) * (x + y) = 0 := by
        refine le_antisymm ?_ h1
        have : 0 ≤ y ^ 2 * -((x - y) * (x + y)) := by nlinarith [mul_nonneg h0 h2]
        linarith [nonneg_of_mul_nonneg_right this hy2]
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨1, 2, by decide, by rw [e1, h3], by rw [e2]; linear_combination -2 * y * h4⟩
      · exact ⟨0, 1, by decide, by rw [e0, h4]; ring, by rw [e1, h3]⟩

/-- The quadrilateral is an ideal polygon. -/
theorem isIdealPolygon_quadrilateral {k : ℝ} (hk : 0 < k) :
    (quadrilateral k hk).IsIdealPolygon (quadrilateralSide k) where
  refl_eq _ := rfl
  height_eq _ := rfl
  base_eq := rfl
  exists_endHeight_eq_zero x y _ h := by
    have e0 : (quadrilateralSide k 0).endHeight x y = 2 * (y * (x + y)) := by
      simp only [quadrilateralSide, Geodesic.endHeight, leftSide, cons_val]
      ring
    have e1 : (quadrilateralSide k 1).endHeight x y = (x - y) * (x + y) := by
      simp only [quadrilateralSide, Geodesic.endHeight, bottomSide, cons_val]
      ring
    have e2 : (quadrilateralSide k 2).endHeight x y = (x - y) * (k * x - (k + 2) * y) := by
      simp only [quadrilateralSide, Geodesic.endHeight, rightSide, cons_val]
      ring
    have e3 : (quadrilateralSide k 3).endHeight x y = 2 / k * (y * ((k + 2) * y - k * x)) := by
      simp only [quadrilateralSide, Geodesic.endHeight, topSide, cons_val]
      field_simp
      ring
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    have h3 := nonneg_of_mul_nonneg_right h3 (div_pos two_pos hk)
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, 3, by decide, by rw [e0]; ring, by rw [e3]; ring⟩
    · have hy2 := pow_two_pos_of_ne_zero hy
      obtain ⟨t, rfl⟩ : ∃ t, x = t * y := ⟨x / y, (div_mul_cancel₀ x hy).symm⟩
      have a0 : 0 ≤ t + 1 := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ y ^ 2 * (t + 1)) hy2
      have a1 : 0 ≤ (t + 1) * (t - 1) :=
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ y ^ 2 * ((t + 1) * (t - 1))) hy2
      have a2 : 0 ≤ (t - 1) * (k * t - (k + 2)) :=
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ y ^ 2 * ((t - 1) * (k * t - (k + 2)))) hy2
      have a3 : 0 ≤ k + 2 - k * t :=
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ y ^ 2 * (k + 2 - k * t)) hy2
      rcases a0.eq_or_lt with h4 | h4
      · exact ⟨0, 1, by decide, by rw [e0]; linear_combination -2 * y ^ 2 * h4,
          by rw [e1]; linear_combination -y ^ 2 * (t - 1) * h4⟩
      · have h5 := nonneg_of_mul_nonneg_right a1 h4
        rcases h5.eq_or_lt with h6 | h6
        · exact ⟨1, 2, by decide, by rw [e1]; linear_combination -y ^ 2 * (t + 1) * h6,
            by rw [e2]; linear_combination -y ^ 2 * (k * t - (k + 2)) * h6⟩
        · have h7 : k * t - (k + 2) = 0 :=
            le_antisymm (by linarith) (nonneg_of_mul_nonneg_right a2 h6)
          exact ⟨2, 3, by decide, by rw [e2]; linear_combination y ^ 2 * (t - 1) * h7,
            by rw [e3]; linear_combination -(2 / k * y ^ 2) * h7⟩

/-- A point of hyperbolic space over the hull is a vector of level zero. -/
theorem eq_spaceVec_of_mem_upperSheet {v : Fin (3 + 1) → ℝ} (hv : v ∈ upperSheet 3)
    (h : v 3 = 0) : v = spaceVec (shadow ⟨v, upperSheet_subset_tube hv⟩) 0 := by
  have h1 := scale_smul_spaceVec ⟨v, upperSheet_subset_tube hv⟩
  have h2 : level v = 0 := by rw [level, h, zero_div]
  dsimp only at h1
  rw [h2] at h1
  have h3 := hv
  rw [← h1, smul_spaceVec_mem_upperSheet_iff] at h3
  have h4 : scale v = 1 := by nlinarith
  rw [h4, one_smul] at h1
  exact h1.symm

/-- The vectors of level zero over the plane are points of hyperbolic space. -/
theorem spaceVec_mem_upperSheet (z : ℍ) : spaceVec z 0 ∈ upperSheet 3 := by
  rw [← one_smul ℝ (spaceVec z 0), smul_spaceVec_mem_upperSheet_iff]
  norm_num

/-- The distance of two points over the hull. -/
theorem hyperbolicDist_spaceVec (z u : ℍ) :
    hyperbolicDist (spaceVec z 0) (spaceVec u 0) = dist z u := by
  rw [hyperbolicDist, minkowskiForm_spaceVec, mul_zero, zero_sub, neg_neg,
    Real.arcosh_cosh dist_nonneg]

namespace DisjointMirrors

variable {ι : Type*} {D : DisjointMirrors PGL(2, ℝ) ℍ ι} {w : ι → Geodesic}

/-- **The isotropy groups in space** are those in the plane. -/
theorem AreGeodesics.nonempty_mulEquiv (hD : D.AreGeodesics w) {v : Fin (3 + 1) → ℝ}
    (hv : v ∈ tube) {S : Subgroup D.spaceGroup}
    (hS : ∀ γ : D.spaceGroup, γ ∈ S ↔ ∃ c : ℝ, c ≠ 0 ∧ (γ.1 : Mat4) *ᵥ v = c • v) :
    Nonempty (S ≃* MulAction.stabilizer D.group (shadow ⟨v, hv⟩)) := by
  have h : S = (MulAction.stabilizer D.group (shadow ⟨v, hv⟩)).map hD.spaceEquiv.toMonoidHom := by
    ext γ
    obtain ⟨g, rfl⟩ := hD.spaceEquiv.surjective γ
    rw [hS]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨g, (shadow_eq_and_level_eq hv hv (hD.acts_spaceEquiv g) hc h).1.symm, rfl⟩
    · rintro ⟨k, hk, h⟩
      obtain rfl := hD.spaceEquiv.injective h
      refine ⟨1, one_ne_zero, ?_⟩
      have h1 := scale_smul_spaceVec ⟨v, hv⟩
      have h2 : (k : PGL(2, ℝ)) • shadow ⟨v, hv⟩ = shadow ⟨v, hv⟩ := hk
      dsimp only at h1
      rw [one_smul, ← h1, mulVec_smul, hD.acts_spaceEquiv, h2]
  subst h
  exact ⟨(hD.spaceEquiv.subgroupMap _).symm⟩

/-- **The thick part over the hull** is that of the plane. -/
theorem AreGeodesics.finite_closure_iff [Finite ι] (hD : D.AreGeodesics w) {ε : ℝ} (hε : 0 ≤ ε)
    (z : ℍ) : Finite (Subgroup.closure {γ : D.spaceGroup |
      hyperbolicDist ((γ.1 : Mat4) *ᵥ spaceVec z 0) (spaceVec z 0) < ε}) ↔ ∀ j l, j ≠ l →
        Real.sinh (ε / 2) ≤ D.height j (D.fold z) ∨ Real.sinh (ε / 2) ≤ D.height l (D.fold z) := by
  rw [← D.finite_closure_iff_fold hε, ← finite_closure_image_iff hD.spaceEquiv]
  refine iff_of_eq (congrArg (fun s : Set D.spaceGroup => Finite (Subgroup.closure s))
    (Set.ext fun γ => ?_))
  obtain ⟨g, rfl⟩ := hD.spaceEquiv.surjective γ
  rw [mem_ofPred_eq, hD.acts_spaceEquiv, hyperbolicDist_spaceVec,
    hD.spaceEquiv.injective.mem_set_image]
  rfl

variable {κ : Type} [Finite ι] [Nonempty ι]

/-- **The orbits in copies of space** are the points of the slab outside the nodes. -/
def IsIdealPolygon.spaceHomeo (hD : D.IsIdealPolygon w) {N : Set Square}
    (e : (Σ _ : κ, D.chamber) ≃ₜ (Nᶜ : Set Square)) :
    (Σ _ : κ, D.SpaceOrbits) ≃ₜ ({x : Slab | x.1 ∈ N}ᶜ : Set Slab) where
  toFun a := ⟨(e ⟨a.1, (hD.quotHomeo a.2).1⟩, (hD.quotHomeo a.2).2),
    (e ⟨a.1, (hD.quotHomeo a.2).1⟩).2⟩
  invFun x := ⟨(e.symm ⟨x.1.1, x.2⟩).1, hD.quotHomeo.symm ((e.symm ⟨x.1.1, x.2⟩).2, x.1.2)⟩
  left_inv a := by simp
  right_inv x := by simp
  continuous_toFun := by
    refine continuous_sigma fun i => Continuous.subtype_mk (Continuous.prodMk
      (continuous_subtype_val.comp (e.continuous.comp (continuous_sigmaMk.comp ?_))) ?_) _
    · exact continuous_fst.comp hD.quotHomeo.continuous
    · exact continuous_snd.comp hD.quotHomeo.continuous
  continuous_invFun := by
    have h : Continuous fun b : Σ _ : κ, D.chamber × Icc (-1 : ℝ) 1 =>
        (⟨b.1, hD.quotHomeo.symm b.2⟩ : Σ _ : κ, D.SpaceOrbits) :=
      continuous_sigma fun i => continuous_sigmaMk.comp hD.quotHomeo.symm.continuous
    have h1 : Continuous fun x : ({x : Slab | x.1 ∈ N}ᶜ : Set Slab) =>
        (⟨x.1.1, x.2⟩ : (Nᶜ : Set Square)) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact (h.comp Homeomorph.sigmaProdDistrib.continuous).comp
      ((e.symm.continuous.comp h1).prodMk (continuous_snd.comp continuous_subtype_val))

/-- **The isotropy groups** of the points of the slab. -/
theorem IsIdealPolygon.nonempty_mulEquiv_isotropyGroup (hD : D.IsIdealPolygon w) {N : Set Square}
    (e : (Σ _ : κ, D.chamber) ≃ₜ (Nᶜ : Set Square)) {i : κ}
    (he : ∀ p : D.chamber, (e ⟨i, p⟩).1.1 ∈ Square.openSquare ↔ (p : ℍ) ∈ D.openChamber)
    (v : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3))) {S : Subgroup D.spaceGroup}
    (hS : ∀ γ : D.spaceGroup, γ ∈ S ↔ ∃ c : ℝ, c ≠ 0 ∧ (γ.1 : Mat4) *ᵥ v.1 = c • v.1) :
    Nonempty (S ≃* Slab.orbifold.isotropyGroup (hD.spaceHomeo e ⟨i, Quot.mk _ v⟩).1) := by
  classical
  obtain ⟨f⟩ := hD.nonempty_mulEquiv (hD.mem_kleinianCone_iff.1 v.2).1 hS
  obtain ⟨g⟩ := D.nonempty_stabilizer_mulEquiv_of_card
    (Slab.card_isotropyGroup (hD.spaceHomeo e ⟨i, Quot.mk _ v⟩).1)
    (he (D.fold (shadow ⟨v, (hD.mem_kleinianCone_iff.1 v.2).1⟩)))
  exact ⟨f.trans g⟩

/-- The orbit of the point of level zero over a point of the polygon. -/
def IsIdealPolygon.hullPoint (hD : D.IsIdealPolygon w) (p : D.chamber) : D.SpaceOrbits :=
  Quot.mk _ ⟨spaceVec p 0, hD.spaceVec_mem_kleinianCone p ⟨0, by norm_num⟩⟩

/-- The place of a point over the hull in the slab. -/
theorem IsIdealPolygon.spaceHomeo_hullPoint (hD : D.IsIdealPolygon w) {N : Set Square}
    (e : (Σ _ : κ, D.chamber) ≃ₜ (Nᶜ : Set Square)) (i : κ) (p : D.chamber) :
    (hD.spaceHomeo e ⟨i, hD.hullPoint p⟩ : Slab) = ((e ⟨i, p⟩ : Square), ⟨0, by norm_num⟩) := by
  have h : hD.quotHomeo (hD.hullPoint p) = (p, ⟨0, by norm_num⟩) :=
    hD.quotHomeo.apply_symm_apply (p, ⟨0, by norm_num⟩)
  exact congrArg (fun b : D.chamber × Icc (-1 : ℝ) 1 => ((e ⟨i, b.1⟩ : Square), b.2)) h

/-- The points of hyperbolic space in the orbit of a point over the hull. -/
theorem IsIdealPolygon.exists_eq_spaceVec (hD : D.IsIdealPolygon w)
    {v : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3))} (hv : v.1 ∈ upperSheet 3)
    {p : D.chamber} (h : (Quot.mk _ v : D.SpaceOrbits) = hD.hullPoint p) :
    ∃ z : ℍ, v.1 = spaceVec z 0 ∧ D.fold z = p := by
  have h1 : hD.quotHomeo (Quot.mk _ v) = (p, ⟨0, by norm_num⟩) :=
    (congrArg hD.quotHomeo h).trans (hD.quotHomeo.apply_symm_apply (p, ⟨0, by norm_num⟩))
  have h2 : level v.1 = 0 := congrArg (fun b : D.chamber × Icc (-1 : ℝ) 1 => (b.2 : ℝ)) h1
  have h3 : v.1 3 = 0 :=
    (div_eq_zero_iff.1 h2).resolve_right (scale_ne_zero (upperSheet_subset_tube hv))
  exact ⟨_, eq_spaceVec_of_mem_upperSheet hv h3, congrArg Prod.fst h1⟩

/-- **The distance between two orbits over the hull** of one copy is that of the points of the
polygon. -/
theorem IsIdealPolygon.iInf_hyperbolicDist_eq (hD : D.IsIdealPolygon w) (i : κ) (p q : D.chamber) :
    (⨅ (j : κ) (v : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)))
      (u : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)))
      (_ : v.1 ∈ upperSheet 3 ∧ u.1 ∈ upperSheet 3 ∧
        (⟨j, Quot.mk _ v⟩ : Σ _ : κ, D.SpaceOrbits) = ⟨i, hD.hullPoint p⟩ ∧
        (⟨j, Quot.mk _ u⟩ : Σ _ : κ, D.SpaceOrbits) = ⟨i, hD.hullPoint q⟩),
      ENNReal.ofReal (hyperbolicDist v.1 u.1)) = edist (p : ℍ) q := by
  refine le_antisymm (iInf_le_of_le i <| iInf_le_of_le _ <| iInf_le_of_le _ <|
    iInf_le_of_le ⟨spaceVec_mem_upperSheet p, spaceVec_mem_upperSheet q, rfl, rfl⟩ ?_) ?_
  · rw [edist_dist, hyperbolicDist_spaceVec]
  · refine le_iInf fun j => le_iInf fun v => le_iInf fun u => le_iInf fun h => ?_
    obtain ⟨hv, hu, h1, h2⟩ := h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h1
    obtain ⟨z, hz, rfl⟩ := hD.exists_eq_spaceVec hv (eq_of_heq h3)
    obtain ⟨y, hy, rfl⟩ := hD.exists_eq_spaceVec hu (eq_of_heq (Sigma.mk.inj_iff.1 h2).2)
    rw [hz, hy, hyperbolicDist_spaceVec, edist_dist]
    exact ENNReal.ofReal_le_ofReal (D.dist_fold_le z y)

/-- **The thick part over the hull** consists of the orbits of the points of the polygon that are
close to at most one side. -/
theorem IsIdealPolygon.exists_finite_closure_iff (hD : D.IsIdealPolygon w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : Σ _ : κ, D.SpaceOrbits) :
    (∃ (i : κ) (v : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3))),
      (⟨i, Quot.mk _ v⟩ : Σ _ : κ, D.SpaceOrbits) = a ∧ v.1 ∈ upperSheet 3 ∧
        kleinProjection v.1 ∈
          convexHull ℝ (limitSet (D.spaceGroup.subgroupOf (isometryGroup 3))) ∧
        Finite (Subgroup.closure {γ : D.spaceGroup |
          hyperbolicDist ((γ.1 : Mat4) *ᵥ v.1) v.1 < ε})) ↔
      ∃ (i : κ) (p : D.chamber), a = ⟨i, hD.hullPoint p⟩ ∧ ∀ j l, j ≠ l →
        Real.sinh (ε / 2) ≤ D.height j p ∨ Real.sinh (ε / 2) ≤ D.height l p := by
  constructor
  · rintro ⟨i, v, rfl, hv, h1, h2⟩
    rw [hD.mem_convexHull_iff hv] at h1
    have h3 := eq_spaceVec_of_mem_upperSheet hv h1
    rw [h3, hD.finite_closure_iff hε] at h2
    refine ⟨i, _, Sigma.ext rfl (heq_of_eq (hD.quotHomeo.injective ?_)), h2⟩
    refine Eq.trans ?_ (hD.quotHomeo.apply_symm_apply (_, ⟨0, by norm_num⟩)).symm
    exact Prod.ext rfl (Subtype.ext (by
      show level v.1 = 0
      rw [level, h1, zero_div]))
  · rintro ⟨i, p, rfl, h⟩
    refine ⟨i, _, rfl, spaceVec_mem_upperSheet p, ?_, ?_⟩
    · exact (hD.mem_convexHull_iff (spaceVec_mem_upperSheet p)).2 rfl
    · exact (hD.finite_closure_iff hε p).2 (by rwa [D.fold_eq_self])

end DisjointMirrors

end ComplementaryLemmas.Pinching
