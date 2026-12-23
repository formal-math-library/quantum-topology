import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.FibresEasy

namespace SmillieAffine

open Set

variable {v : Fin 4 → ℂ}

/-- The six-way relation of (G6), on points of the plane. -/
def FibreRel (v : Fin 4 → ℂ) (z w : ℂ) : Prop :=
  z = w ∨ (z ∈ range v ∧ w ∈ range v) ∨
    (z ∈ segment ℝ (v 0) (v 1) ∧ w = σ₁ v z) ∨ (w ∈ segment ℝ (v 0) (v 1) ∧ z = σ₁ v w) ∨
    (z ∈ segment ℝ (v 0) (v 3) ∧ w = σ₂ v z) ∨ (w ∈ segment ℝ (v 0) (v 3) ∧ z = σ₂ v w)

section Edges

variable (hv : IsSimpleQuadrilateral v)
include hv

/-- `σ₁` is injective on a simple quadrilateral. -/
theorem σ₁_inj {p q : ℂ} (h : σ₁ v p = σ₁ v q) : p = q := by
  have h' : (v 2 - v 3) / (v 1 - v 0) * (p - v 0) = (v 2 - v 3) / (v 1 - v 0) * (q - v 0) := by
    simpa [σ₁] using h
  exact sub_left_injective (mul_left_cancel₀ (slope₁_ne_zero hv) h')

/-- `σ₂` is injective on a simple quadrilateral. -/
theorem σ₂_inj {p q : ℂ} (h : σ₂ v p = σ₂ v q) : p = q := by
  have h' : (v 2 - v 1) / (v 3 - v 0) * (p - v 0) = (v 2 - v 1) / (v 3 - v 0) * (q - v 0) := by
    simpa [σ₂] using h
  exact sub_left_injective (mul_left_cancel₀ (slope₂_ne_zero hv) h')

/-- `σ₁` sends `v 1` to `v 2`. -/
theorem σ₁_v1' : σ₁ v (v 1) = v 2 := σ₁_v1 (vertex_ne hv (by decide))

/-- `σ₂` sends `v 3` to `v 2`. -/
theorem σ₂_v3' : σ₂ v (v 3) = v 2 := σ₂_v3 (vertex_ne hv (by decide))

/-- `σ₁` maps `[v 0, v 1]` into `[v 2, v 3]`. -/
theorem σ₁_mem {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 1)) : σ₁ v p ∈ segment ℝ (v 2) (v 3) := by
  have e := image_segment ℝ (σ₁A hv).toAffineMap (v 0) (v 1)
  have h : σ₁ v p ∈ (σ₁A hv).toAffineMap '' segment ℝ (v 0) (v 1) := ⟨p, hp, rfl⟩
  rw [e] at h
  have h0 : (σ₁A hv).toAffineMap (v 0) = v 3 := σ₁_v0
  have h1 : (σ₁A hv).toAffineMap (v 1) = v 2 := σ₁_v1' hv
  rw [h0, h1, segment_symm] at h
  exact h

/-- `σ₂` maps `[v 0, v 3]` into `[v 1, v 2]`. -/
theorem σ₂_mem {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 3)) : σ₂ v p ∈ segment ℝ (v 1) (v 2) := by
  have e := image_segment ℝ (σ₂A hv).toAffineMap (v 0) (v 3)
  have h : σ₂ v p ∈ (σ₂A hv).toAffineMap '' segment ℝ (v 0) (v 3) := ⟨p, hp, rfl⟩
  rw [e] at h
  have h0 : (σ₂A hv).toAffineMap (v 0) = v 1 := σ₂_v0
  have h1 : (σ₂A hv).toAffineMap (v 3) = v 2 := σ₂_v3' hv
  rw [h0, h1] at h
  exact h

/-- Opposite edges `[v 0, v 1]` and `[v 2, v 3]` are disjoint. -/
theorem disj02 : Disjoint (segment ℝ (v 0) (v 1)) (segment ℝ (v 2) (v 3)) := hv.2.2 0

/-- Opposite edges `[v 1, v 2]` and `[v 0, v 3]` are disjoint. -/
theorem disj13 : Disjoint (segment ℝ (v 1) (v 2)) (segment ℝ (v 0) (v 3)) := by
  have h : Disjoint (segment ℝ (v 1) (v 2)) (segment ℝ (v 3) (v 0)) := hv.2.2 1
  rwa [segment_symm ℝ (v 3)] at h

/-- A point of `[v 0, v 1]` and `[v 1, v 2]` is `v 1`. -/
theorem meet01 {p : ℂ} (h₁ : p ∈ segment ℝ (v 0) (v 1)) (h₂ : p ∈ segment ℝ (v 1) (v 2)) :
    p = v 1 := by
  have e : segment ℝ (v 0) (v 1) ∩ segment ℝ (v 1) (v 2) = {v 1} := hv.2.1 0
  have h : p ∈ segment ℝ (v 0) (v 1) ∩ segment ℝ (v 1) (v 2) := ⟨h₁, h₂⟩
  rw [e] at h
  exact h

/-- A point of `[v 1, v 2]` and `[v 2, v 3]` is `v 2`. -/
theorem meet12 {p : ℂ} (h₁ : p ∈ segment ℝ (v 1) (v 2)) (h₂ : p ∈ segment ℝ (v 2) (v 3)) :
    p = v 2 := by
  have e : segment ℝ (v 1) (v 2) ∩ segment ℝ (v 2) (v 3) = {v 2} := hv.2.1 1
  have h : p ∈ segment ℝ (v 1) (v 2) ∩ segment ℝ (v 2) (v 3) := ⟨h₁, h₂⟩
  rw [e] at h
  exact h

/-- A point of `[v 2, v 3]` and `[v 0, v 3]` is `v 3`. -/
theorem meet23 {p : ℂ} (h₁ : p ∈ segment ℝ (v 2) (v 3)) (h₂ : p ∈ segment ℝ (v 0) (v 3)) :
    p = v 3 := by
  have e : segment ℝ (v 2) (v 3) ∩ segment ℝ (v 3) (v 0) = {v 3} := hv.2.1 2
  have h : p ∈ segment ℝ (v 2) (v 3) ∩ segment ℝ (v 3) (v 0) := ⟨h₁, by rwa [segment_symm]⟩
  rw [e] at h
  exact h

/-- A point of `[v 0, v 3]` and `[v 0, v 1]` is `v 0`. -/
theorem meet30 {p : ℂ} (h₁ : p ∈ segment ℝ (v 0) (v 3)) (h₂ : p ∈ segment ℝ (v 0) (v 1)) :
    p = v 0 := by
  have e : segment ℝ (v 3) (v 0) ∩ segment ℝ (v 0) (v 1) = {v 0} := hv.2.1 3
  have h : p ∈ segment ℝ (v 3) (v 0) ∩ segment ℝ (v 0) (v 1) := ⟨by rwa [segment_symm], h₂⟩
  rw [e] at h
  exact h

/-- No point of `[v 0, v 1]` is sent by `σ₁` into `[v 0, v 1]`. -/
theorem σ₁_not_mem {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 1))
    (h : σ₁ v p ∈ segment ℝ (v 0) (v 1)) : False :=
  disjoint_left.1 (disj02 hv) h (σ₁_mem hv hp)

/-- No point of `[v 0, v 3]` is sent by `σ₂` into `[v 0, v 3]`. -/
theorem σ₂_not_mem {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 3))
    (h : σ₂ v p ∈ segment ℝ (v 0) (v 3)) : False :=
  disjoint_left.1 (disj13 hv) (σ₂_mem hv hp) h

/-- A point of `[v 0, v 1]` that `σ₁` sends into `[v 0, v 3]` is `v 0`. -/
theorem eq_v0_of_σ₁_mem {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 1))
    (h : σ₁ v p ∈ segment ℝ (v 0) (v 3)) : p = v 0 :=
  σ₁_inj hv (by rw [meet23 hv (σ₁_mem hv hp) h, σ₁_v0])

/-- A point of `[v 0, v 3]` that `σ₂` sends into `[v 0, v 1]` is `v 0`. -/
theorem eq_v0_of_σ₂_mem {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 3))
    (h : σ₂ v p ∈ segment ℝ (v 0) (v 1)) : p = v 0 :=
  σ₂_inj hv (by rw [meet01 hv h (σ₂_mem hv hp), σ₂_v0])

/-- If `σ₁ p = σ₂ q` with `p ∈ [v 0, v 1]` and `q ∈ [v 0, v 3]`, then `p = v 1` and `q = v 3`. -/
theorem σ₁_eq_σ₂ {p q : ℂ} (hp : p ∈ segment ℝ (v 0) (v 1)) (hq : q ∈ segment ℝ (v 0) (v 3))
    (h : σ₁ v p = σ₂ v q) : p = v 1 ∧ q = v 3 := by
  have e : σ₁ v p = v 2 := meet12 hv (by rw [h]; exact σ₂_mem hv hq) (σ₁_mem hv hp)
  refine ⟨σ₁_inj hv (by rw [e, σ₁_v1' hv]), σ₂_inj hv (by rw [← h, e, σ₂_v3' hv])⟩

/-- A vertex on `[v 0, v 1]` is `v 0` or `v 1`. -/
theorem vertex_of_mem01 {p : ℂ} (hr : p ∈ range v) (hp : p ∈ segment ℝ (v 0) (v 1)) :
    p = v 0 ∨ p = v 1 := by
  obtain ⟨i, rfl⟩ := hr
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (left_mem_segment ℝ _ _) (disjoint_left.1 (disj02 hv) hp)
  · exact absurd (right_mem_segment ℝ _ _) (disjoint_left.1 (disj02 hv) hp)

/-- A vertex on `[v 0, v 3]` is `v 0` or `v 3`. -/
theorem vertex_of_mem03 {p : ℂ} (hr : p ∈ range v) (hp : p ∈ segment ℝ (v 0) (v 3)) :
    p = v 0 ∨ p = v 3 := by
  obtain ⟨i, rfl⟩ := hr
  fin_cases i
  · exact Or.inl rfl
  · exact absurd hp (disjoint_left.1 (disj13 hv) (left_mem_segment ℝ _ _))
  · exact absurd hp (disjoint_left.1 (disj13 hv) (right_mem_segment ℝ _ _))
  · exact Or.inr rfl

/-- `σ₁` sends a vertex on `[v 0, v 1]` to a vertex. -/
theorem σ₁_range {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 1)) (hr : p ∈ range v) :
    σ₁ v p ∈ range v := by
  rcases vertex_of_mem01 hv hr hp with rfl | rfl
  · exact ⟨3, σ₁_v0.symm⟩
  · exact ⟨2, (σ₁_v1' hv).symm⟩

/-- `σ₂` sends a vertex on `[v 0, v 3]` to a vertex. -/
theorem σ₂_range {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 3)) (hr : p ∈ range v) :
    σ₂ v p ∈ range v := by
  rcases vertex_of_mem03 hv hr hp with rfl | rfl
  · exact ⟨1, σ₂_v0.symm⟩
  · exact ⟨2, (σ₂_v3' hv).symm⟩

/-- A point of `[v 0, v 1]` that `σ₁` sends to a vertex is a vertex. -/
theorem range_of_σ₁ {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 1)) (hr : σ₁ v p ∈ range v) :
    p ∈ range v := by
  obtain ⟨i, hi⟩ := hr
  fin_cases i
  · refine (σ₁_not_mem hv hp ?_).elim
    rw [← hi]; exact left_mem_segment ℝ _ _
  · refine (σ₁_not_mem hv hp ?_).elim
    rw [← hi]; exact right_mem_segment ℝ _ _
  · exact ⟨1, σ₁_inj hv ((σ₁_v1' hv).trans hi)⟩
  · exact ⟨0, σ₁_inj hv (σ₁_v0.trans hi)⟩

/-- A point of `[v 0, v 3]` that `σ₂` sends to a vertex is a vertex. -/
theorem range_of_σ₂ {p : ℂ} (hp : p ∈ segment ℝ (v 0) (v 3)) (hr : σ₂ v p ∈ range v) :
    p ∈ range v := by
  obtain ⟨i, hi⟩ := hr
  fin_cases i
  · refine (σ₂_not_mem hv hp ?_).elim
    rw [← hi]; exact left_mem_segment ℝ _ _
  · exact ⟨0, σ₂_inj hv (σ₂_v0.trans hi)⟩
  · exact ⟨3, σ₂_inj hv ((σ₂_v3' hv).trans hi)⟩
  · refine (σ₂_not_mem hv hp ?_).elim
    rw [← hi]; exact right_mem_segment ℝ _ _

end Edges

/-- The six-way relation is symmetric. -/
theorem fibreRel_symm {z w : ℂ} (h : FibreRel v z w) : FibreRel v w z := by
  rcases h with h | ⟨a, b⟩ | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨b, a⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- The six-way relation is transitive on a simple quadrilateral. -/
theorem fibreRel_trans (hv : IsSimpleQuadrilateral v) {z w u : ℂ} (h₁ : FibreRel v z w)
    (h₂ : FibreRel v w u) : FibreRel v z u := by
  have vv : ∀ {a b : ℂ}, a ∈ range v → b ∈ range v → FibreRel v a b :=
    fun ha hb => Or.inr (Or.inl ⟨ha, hb⟩)
  rcases h₁ with rfl | ⟨hz, hw⟩ | ⟨hz, rfl⟩ | ⟨hw, rfl⟩ | ⟨hz, rfl⟩ | ⟨hw, rfl⟩
  · exact h₂
  ·
    rcases h₂ with rfl | ⟨-, hu⟩ | ⟨hw1, rfl⟩ | ⟨hu1, rfl⟩ | ⟨hw1, rfl⟩ | ⟨hu1, rfl⟩
    · exact vv hz hw
    · exact vv hz hu
    · exact vv hz (σ₁_range hv hw1 hw)
    · exact vv hz (range_of_σ₁ hv hu1 hw)
    · exact vv hz (σ₂_range hv hw1 hw)
    · exact vv hz (range_of_σ₂ hv hu1 hw)
  ·
    rcases h₂ with rfl | ⟨hw, hu⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hz, rfl⟩))
    · exact vv (range_of_σ₁ hv hz hw) hu
    · exact (σ₁_not_mem hv hz hw1).elim
    · exact Or.inl (σ₁_inj hv e)
    · have hzr : z ∈ range v := ⟨0, (eq_v0_of_σ₁_mem hv hz hw1).symm⟩
      exact vv hzr (σ₂_range hv hw1 (σ₁_range hv hz hzr))
    · obtain ⟨rfl, rfl⟩ := σ₁_eq_σ₂ hv hz hu1 e
      exact vv ⟨1, rfl⟩ ⟨3, rfl⟩
  ·
    rcases h₂ with rfl | ⟨hwr, hu⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩)))
    · exact vv (σ₁_range hv hw hwr) hu
    · exact Or.inl rfl
    · exact (σ₁_not_mem hv hu1 (by rw [← e]; exact hw)).elim
    · have hwr : w ∈ range v := ⟨0, (meet30 hv hw1 hw).symm⟩
      exact vv (σ₁_range hv hw hwr) (σ₂_range hv hw1 hwr)
    · have hur : u ∈ range v := ⟨0, (eq_v0_of_σ₂_mem hv hu1 (by rw [← e]; exact hw)).symm⟩
      have hwr : w ∈ range v := by rw [e]; exact σ₂_range hv hu1 hur
      exact vv (σ₁_range hv hw hwr) hur
  ·
    rcases h₂ with rfl | ⟨hw, hu⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, rfl⟩))))
    · exact vv (range_of_σ₂ hv hz hw) hu
    · have hzr : z ∈ range v := ⟨0, (eq_v0_of_σ₂_mem hv hz hw1).symm⟩
      exact vv hzr (σ₁_range hv hw1 (σ₂_range hv hz hzr))
    · obtain ⟨rfl, rfl⟩ := σ₁_eq_σ₂ hv hu1 hz e.symm
      exact vv ⟨3, rfl⟩ ⟨1, rfl⟩
    · exact (σ₂_not_mem hv hz hw1).elim
    · exact Or.inl (σ₂_inj hv e)
  ·
    rcases h₂ with rfl | ⟨hwr, hu⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩ | ⟨hw1, rfl⟩ | ⟨hu1, e⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, rfl⟩))))
    · exact vv (σ₂_range hv hw hwr) hu
    · have hwr : w ∈ range v := ⟨0, (meet30 hv hw hw1).symm⟩
      exact vv (σ₂_range hv hw hwr) (σ₁_range hv hw1 hwr)
    · have hur : u ∈ range v := ⟨0, (eq_v0_of_σ₁_mem hv hu1 (by rw [← e]; exact hw)).symm⟩
      have hwr : w ∈ range v := by rw [e]; exact σ₁_range hv hu1 hur
      exact vv (σ₂_range hv hw hwr) hur
    · exact Or.inl rfl
    · exact (σ₂_not_mem hv hu1 (by rw [← e]; exact hw)).elim

/-- The equivalence relation generated by the gluing lies in the six-way relation's. -/
theorem eqvGen_fibreRel {a b : quadrilateralRegion v}
    (h : Relation.EqvGen (fun z w : quadrilateralRegion v => smillieGluing v z w) a b) :
    Relation.EqvGen (fun z w : quadrilateralRegion v => FibreRel v z w) a b := by
  induction h with
  | rel a b hab =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases hab with hab | hab
    · exact Or.inr (Or.inr (Or.inl hab))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hab))))
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The hard direction of (G6): on a simple quadrilateral, two points that are one point of the
torus are equal, both vertices, or glued by `σ₁` or `σ₂`. -/
theorem fibres_mp (hv : IsSimpleQuadrilateral v) (z w : quadrilateralRegion v)
    (h : proj v z = proj v w) :
    z = w ∨ ((z : ℂ) ∈ range v ∧ (w : ℂ) ∈ range v) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (w : ℂ) = σ₁ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (z : ℂ) = σ₁ v w) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (w : ℂ) = σ₂ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (z : ℂ) = σ₂ v w) := by
  have hE : Equivalence (fun a b : quadrilateralRegion v => FibreRel v a b) :=
    ⟨fun _ => Or.inl rfl, fibreRel_symm, fibreRel_trans hv⟩
  have hr : FibreRel v z w := hE.eqvGen_iff.1 (eqvGen_fibreRel (Quot.eqvGen_exact h))
  rcases hr with hr | hr
  · exact Or.inl (Subtype.ext hr)
  · exact Or.inr hr

/-- (G6) on a simple quadrilateral: the fibres of the quotient map are the six-way classes. -/
theorem fibres (hv : IsSimpleQuadrilateral v) : Fibres v :=
  fibres_of_mp (vertex_ne hv (by decide)) (fibres_mp hv)

end SmillieAffine
