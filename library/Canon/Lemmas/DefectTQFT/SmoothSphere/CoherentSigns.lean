/-
The triangles of a complex have coherent signs in an oriented surface.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.FanAtlas
import Canon.Lemmas.DefectTQFT.SmoothSphere.NewLabels
import Canon.Lemmas.OrientedStratified.CoordinateSign

/-!
# Coherent signs

A homeomorphism from a connected complex with fans to an oriented surface preserves the orientations
of all triangles or reverses all of them.

## Main result

* `DefectTQFT.StratifiedComplex.exists_hasSign_simplexCoords`
-/

open Set Filter Topology SignedModel OrientedStratified MaximalAtlas

universe u v

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 1}

/-- Open stars are connected. -/
theorem isPreconnected_star (P : StratifiedComplex L 1) (v : ℕ) :
    IsPreconnected {x : P.Space | 0 < x.1 v} := by
  rcases {x : P.Space | 0 < x.1 v}.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact isPreconnected_empty
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have hv : v ∈ P.vertices := mem_vertices_of_mem x.2.2.2.1
    ((ne_zero_iff_mem_support x v).1 (ne_of_gt hx))
  suffices h : StarConvex ℝ (Pi.single v 1) (Subtype.val '' {x : P.Space | 0 < x.1 v}) from
    (h.isPathConnected ⟨⟨_, single_mem_points hv⟩, by simp, rfl⟩).isConnected.isPreconnected
  rintro _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hvy : v ∈ P.support y.1 := (ne_zero_iff_mem_support y v).1 (ne_of_gt hy)
  have hsub := subset_vertexFinset y.2.2.2.1
  refine ⟨⟨a • Pi.single v 1 + b • y.1, mem_points_of_mem_faces y.2.2.2.1 (fun w => ?_)
    (fun w hw => ?_) ?_⟩, ?_, rfl⟩
  · exact add_nonneg (mul_nonneg ha (by by_cases h : w = v <;> simp [h]))
      (mul_nonneg hb (y.2.1 w))
  · have h1 : w ≠ v := fun h => hw (h ▸ hvy)
    simp [h1, eq_zero_of_support_subset y subset_rfl hw]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_eq_one P y hsub subset_rfl, Finset.sum_pi_single', hvy, if_true, mul_one, hab]
  · change 0 < (a • (Pi.single v 1 : ℕ → ℝ) + b • y.1) v
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    · have hy' : 0 < y.1 v := hy
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      positivity

variable {X : Type v} [TopologicalSpace X] {a : MaximalAtlas (degreeGroupoid (fullSpace 2)) X}
  {φ : P.Space ≃ₜ X}

/-- A fan has one sign in an oriented surface. -/
theorem IsFan.exists_hasSign {v : ℕ} {z : ℕ → ℂ} (h : P.IsFan v z) :
    ∃ κ, ∀ x, 0 < x.1 v → a.HasSign κ (fun y => P.fanCoords z (φ.symm y)) (φ x) := by
  let U : Set X := φ '' {x | 0 < x.1 v}
  have hU : IsOpen U := φ.isOpenMap _ (isOpen_star v)
  have hf : Continuous (P.fanMap z) := continuous_finsetSum _ fun w _ =>
    (Complex.continuous_ofReal.comp ((continuous_apply w).comp continuous_subtype_val)).mul
      continuous_const
  have hc : Continuous fun y => P.fanCoords z (φ.symm y) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp (hf.comp φ.symm.continuous)
    · exact Complex.continuous_im.comp (hf.comp φ.symm.continuous)
  have hi : InjOn (fun y => P.fanCoords z (φ.symm y)) U := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    simp only [φ.symm_apply_apply] at e
    have h1 : P.fanMap z x = P.fanMap z y := Complex.ext (congrFun e 0) (congrFun e 1)
    exact congrArg φ (congrArg Subtype.val (h.isOpenEmbedding.injective (a₁ := ⟨x, hx⟩)
      (a₂ := ⟨y, hy⟩) h1))
  obtain ⟨κ, hκ⟩ := exists_hasSign_of_isPreconnected (a := a) hU hc.continuousOn hi le_rfl
    ((isPreconnected_star P v).image φ φ.continuous.continuousOn)
  exact ⟨κ, fun x hx => hκ _ (mem_image_of_mem φ hx)⟩

/-- On a triangle of a fan the sign of the fan is that of the triangle times its orientation. -/
theorem IsFan.hasSign {v : ℕ} {z : ℕ → ℂ} (h : P.IsFan v z) {s : Finset ℕ} (hs : s.card = 2 + 1)
    (hv : v ∈ s) {x : P.Space} (hx : P.support x.1 = s) {σ : ℤˣ}
    (hσ : a.HasSign σ (fun y => simplexCoords hs (φ.symm y).1) (φ x)) :
    a.HasSign (σ * P.orient s) (fun y => P.fanCoords z (φ.symm y)) (φ x) := by
  refine (hσ.comp (hasLocalDegree_add (h.orient_mul_det_pos hs (hx ▸ x.2.2.2.1) hv)
    ![(z (s.orderEmbOfFin hs 0)).re, (z (s.orderEmbOfFin hs 0)).im] _)).congr ?_
  have h1 : ∀ᶠ y in 𝓝 (φ x), P.support (φ.symm y).1 = s :=
    φ.symm.continuous.continuousAt.eventually
      (by rw [φ.symm_apply_apply]; exact eventually_support_eq hx hs)
  filter_upwards [h1] with y hy
  exact fanCoords_eq hs hy z

/-- **Coherent signs**: a homeomorphism from a connected complex with fans to an oriented surface
preserves the orientations of all triangles or reverses all of them. -/
theorem exists_hasSign_simplexCoords [PreconnectedSpace P.Space]
    (hz : ∀ v ∈ P.vertices, ∃ z, P.IsFan v z) :
    ∃ κ, ∀ {s} (hs : s.card = 2 + 1) x, P.support x.1 = s →
      a.HasSign (κ * P.orient s) (fun y => simplexCoords hs (φ.symm y).1) (φ x) := by
  choose! z hz using hz
  have hκ : ∀ v, ∃ κ, v ∈ P.vertices → ∀ x, 0 < x.1 v →
      a.HasSign κ (fun y => P.fanCoords (z v) (φ.symm y)) (φ x) := fun v => by
    by_cases hv : v ∈ P.vertices
    · exact ((hz v hv).exists_hasSign (a := a) (φ := φ)).imp fun κ h _ => h
    · exact ⟨1, fun h => absurd h hv⟩
  choose κ hκ using hκ
  -- the sign of a triangle from that of any of its vertices
  have hsign : ∀ {s} (hs : s.card = 2 + 1) x, P.support x.1 = s → ∀ v ∈ s,
      a.HasSign (κ v * P.orient s) (fun y => simplexCoords hs (φ.symm y).1) (φ x) := by
    intro s hs x hx v hv
    have hvP : v ∈ P.vertices := mem_vertices_of_mem x.2.2.2.1 (hx ▸ hv)
    let U : Set X := φ '' {x | P.support x.1 = s}
    have hU : IsOpen U := φ.isOpenMap _
      (isOpen_iff_mem_nhds.2 fun y hy => eventually_support_eq hy hs)
    have hc : Continuous fun y => simplexCoords hs (φ.symm y).1 := continuous_pi fun i =>
      (continuous_apply _).comp (continuous_subtype_val.comp φ.symm.continuous)
    have hi : InjOn (fun y => simplexCoords hs (φ.symm y).1) U := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      simp only [φ.symm_apply_apply] at e
      exact congrArg φ (eq_of_simplexCoords_eq hs hx.le hy.le (hx ▸ x.2.2.2.1) e)
    obtain ⟨σ, hσ⟩ := exists_hasSign (a := a) hU hc.continuousOn hi (mem_image_of_mem φ hx)
    have hx0 : 0 < x.1 v := (x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 (hx ▸ hv))
    have h1 := ((hz v hvP).hasSign hs hv hx hσ).unique le_rfl (hκ v hvP x hx0)
    rwa [← h1, mul_assoc, Int.units_mul_self, mul_one]
  -- the sign of a vertex does not depend on the vertex
  choose f hf using fun x : P.Space => nonempty_of_mem_faces x.2.2.2.1
  have hf0 : ∀ x : P.Space, 0 < x.1 (f x) := fun x =>
    (x.2.1 _).lt_of_ne' ((ne_zero_iff_mem_support x _).2 (hf x))
  have hfP : ∀ x, f x ∈ P.vertices := fun x => mem_vertices_of_mem x.2.2.2.1 (hf x)
  have hloc : IsLocallyConstant fun x => κ (f x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [(isOpen_star (f x)).mem_nhds (hf0 x)] with y hy
    obtain ⟨w, hw, hwx, hwy⟩ := (((hz _ (hfP x)).frequently_card_eq hy).and_eventually
      (((isOpen_star (f x)).eventually_mem hy).and
        ((isOpen_star (f y)).eventually_mem (hf0 y)))).exists
    have h1 := hsign hw w rfl (f x) ((ne_zero_iff_mem_support w _).1 (ne_of_gt hwx))
    have h2 := hsign hw w rfl (f y) ((ne_zero_iff_mem_support w _).1 (ne_of_gt hwy))
    exact mul_right_cancel (h2.unique le_rfl h1)
  rcases isEmpty_or_nonempty P.Space with hP | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun hs x => isEmptyElim x⟩
  · refine ⟨κ (f x₀), fun hs x hx => ?_⟩
    rw [hloc.apply_eq_of_preconnectedSpace x₀ x]
    exact hsign hs x hx _ (hx ▸ hf x)

end DefectTQFT.StratifiedComplex
