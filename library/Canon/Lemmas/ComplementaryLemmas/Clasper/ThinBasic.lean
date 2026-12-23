/-
Basic claspers from maps of space which are injective near a thin copy of the model.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.ThinModel
import Canon.Lemmas.Topology.Knot.Clasper.PlaneClasper

/-!
# Basic claspers with a thin neighbourhood

A map of space which is injective on the thin copy of the model of a basic clasper, and is affine
with the right orientation near its far end, gives a basic clasper in `ℂ × ℝ`.

## Main definitions

* `ComplementaryLemmas.ThinClasper.basic`: this basic clasper.
-/

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace ComplementaryLemmas.ThinClasper

/-- `ℂ × ℝ` has real dimension `3`, as an instance inside this namespace. -/
local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) := ⟨PlaneClasper.finrank_eq_three⟩

/-- The linear map of space with the columns `a`, `b` in the plane and `(c, k)`. -/
def frameMap (a b c : ℂ) (k : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v.1 * a.re + v.2.1 * b.re + v.2.2 * c.re, v.1 * a.im + v.2.1 * b.im + v.2.2 * c.im,
    v.2.2 * k)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' t v := by ext <;> simp <;> ring

/-- The coordinates of space as a linear equivalence. -/
def coord : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun f := (f 0, f 1, f 2)
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' t v := by ext i; fin_cases i <;> rfl
  left_inv v := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- The coordinates of a point of space. -/
theorem coord_apply (v : ℝ × ℝ × ℝ) : coord v = ![v.1, v.2.1, v.2.2] := rfl

/-- The point with given coordinates. -/
theorem coord_symm_apply (f : Fin 3 → ℝ) : coord.symm f = (f 0, f 1, f 2) := rfl

/-- The determinant of a frame whose first two vectors lie in the plane. -/
theorem det_frameMap (a b c : ℂ) (k : ℝ) :
    LinearMap.det (frameMap a b c k) = (a.re * b.im - a.im * b.re) * k := by
  have h : ∀ i j, LinearMap.toMatrix' ((coord : (ℝ × ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ
      frameMap a b c k ∘ₗ (coord.symm : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) i j =
      !![a.re, b.re, c.re; a.im, b.im, c.im; 0, 0, k] i j := by
    intro i j
    rw [LinearMap.toMatrix'_apply]
    show coord (frameMap a b c k (coord.symm (Pi.single j 1))) i = _
    rw [coord_symm_apply, coord_apply]
    fin_cases i <;> fin_cases j <;> simp [frameMap]
  rw [← LinearMap.det_conj _ coord, ← LinearMap.det_toMatrix', Matrix.ext h, Matrix.det_fin_three]
  simp
  ring

/-- A map of the cube which is affine, with a positive frame, is an oriented chart of `ℂ × ℝ`. -/
theorem mem_orientedCharts_of_affine {β : C(SkeinCube, ℂ × ℝ)} {p a b c : ℂ} {k : ℝ} (hk : 0 < k)
    (hab : 0 < a.re * b.im - a.im * b.re)
    (hβ : ∀ q : SkeinCube, β q = (p + (q : ℝ × ℝ × ℝ).1 * a + (q : ℝ × ℝ × ℝ).2.1 * b +
      (q : ℝ × ℝ × ℝ).2.2 * c, (q : ℝ × ℝ × ℝ).2.2 * k)) :
    β ∈ SkeinCube.orientedCharts PlaneClasper.orientation := by
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℂ × ℝ :=
    ((Complex.equivRealProdLm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)).symm
  have hdet : 0 < LinearMap.det (frameMap a b c k) := by
    rw [det_frameMap]
    exact mul_pos hab hk
  let S : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ := LinearMap.equivOfDetNeZero (frameMap a b c k) hdet.ne'
  have hSa : ∀ v, S v = frameMap a b c k v := fun v => rfl
  have hL (x y z : ℝ) : L (x, y, z) = ((x : ℂ) + (y : ℂ) * Complex.I, z) := by
    change (Complex.equivRealProd.symm (x, y), z) = _
    rw [Complex.equivRealProd_symm_apply]
  have hS : Orientation.map (Fin 3) S Canon.Skein.StandardBall.orientation =
      Canon.Skein.StandardBall.orientation := by
    rw [Orientation.map_eq_iff_det_pos _ _ (by simp [Module.finrank_prod])]
    exact hdet
  have htrans (x : Orientation ℝ (ℝ × ℝ × ℝ) (Fin 3)) :
      Orientation.map (Fin 3) (S.trans L) x = Orientation.map (Fin 3) L
        (Orientation.map (Fin 3) S x) := by
    induction x using Module.Ray.ind with
    | h v hv => rfl
  have hre {n m : ℕ} (h : n = m) (h' : m = n) (x : Orientation ℝ (ℂ × ℝ) (Fin n)) :
      Orientation.reindex ℝ (ℂ × ℝ) (finCongr h') (Orientation.reindex ℝ (ℂ × ℝ) (finCongr h) x) =
        x := by
    subst h
    simp [Orientation.reindex_refl]
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℂ × ℝ := (S.trans L).toContinuousLinearEquiv
  let T : ℝ × ℝ × ℝ → ℂ × ℝ := fun y => (p, (0 : ℝ)) + e y
  refine ⟨inferInstance, univ, T, isOpen_univ, fun _ => mem_univ _, ?_, ?_, fun y _ => ?_, ?_⟩
  · exact (contMDiff_iff_contDiff.2 (contDiff_const.add e.contDiff)).contMDiffOn
  · exact fun a _ b _ h => e.injective (add_left_cancel h)
  · refine ⟨e, ?_, ?_⟩
    · rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
      simp only [id, T]
      rw [fderiv_const_add, ContinuousLinearEquiv.fderiv]
    · change Orientation.map (Fin 3) (S.trans L) Canon.Skein.StandardBall.orientation = _
      rw [htrans, hS]
      exact (hre _ _ _).symm
  · intro q
    refine (hβ (SkeinCube.ofStandardBall q)).trans ?_
    show (p + ((q.1 : ℝ) : ℂ) * a + ((q.2.1 : ℝ) : ℂ) * b + ((q.2.2 : ℝ) : ℂ) * c,
      (q.2.2 : ℝ) * k) =
      (p, (0 : ℝ)) + L (frameMap a b c k ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)))
    have h := hL (((q.1 : ℝ) * a.re + (q.2.1 : ℝ) * b.re + (q.2.2 : ℝ) * c.re))
      ((q.1 : ℝ) * a.im + (q.2.1 : ℝ) * b.im + (q.2.2 : ℝ) * c.im) ((q.2.2 : ℝ) * k)
    refine Eq.trans ?_ (congrArg ((p, (0 : ℝ)) + ·) h.symm)
    refine Prod.ext (Complex.ext ?_ ?_) (zero_add _).symm <;> simp <;> ring

variable {K : ℝ} (hK : 0 ≤ K) (Φ : C(ℝ × ℝ × ℝ, ℂ × ℝ))
  (hi : InjOn Φ (thin K '' BasicClasper.model)) {p a b c : ℂ}
  (hab : 0 < a.re * b.im - a.im * b.re)
  (hfar : ∀ v : ℝ × ℝ × ℝ, 5 + K ≤ v.1 → Φ v = (p + v.1 * a + v.2.1 * b + v.2.2 * c, v.2.2))

/-- The basic clasper of a map `Φ` of space which is injective on the thin copy of the model, and
affine with a positive frame at its far end. -/
def basic : BasicClasper 𝓘(ℝ, ℂ × ℝ) PlaneClasper.orientation where
  toFun := Φ.comp
    ⟨fun x : BasicClasper.model => thin K x, (continuous_thin K).comp continuous_subtype_val⟩
  injective x y h := Subtype.ext (thin_injOn hK x.2 y.2
    (hi (mem_image_of_mem _ x.2) (mem_image_of_mem _ y.2) h))
  mem_interior _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  chart_mem := by
    have h : (Φ.comp ⟨fun x : BasicClasper.model => thin K x,
        (continuous_thin K).comp continuous_subtype_val⟩).comp BasicClasper.modelChart ∈
        SkeinCube.orientedCharts PlaneClasper.orientation := by
      refine mem_orientedCharts_of_affine (p := p + (501 / 100 + K : ℝ) * a)
        (a := (1 / 1000 : ℝ) * a) (b := (1 / 10 : ℝ) * b) (c := (1 / 1000 : ℝ) * c)
        (k := 1 / 1000) (by norm_num) ?_ fun q => ?_
      · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        linarith
      · have h1 := q.2.1.1
        have h1 : -1 ≤ (q : ℝ × ℝ × ℝ).1 := h1
        refine (congrArg Φ (thin_modelChart K q)).trans
          ((hfar _ (by show _ ≤ 501 / 100 + K + _; linarith)).trans ?_)
        refine Prod.ext ?_ ?_
        · push_cast
          ring
        · show (q : ℝ × ℝ × ℝ).2.2 / 1000 = _
          ring
    exact ⟨_, h, SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts _ h)⟩

/-- The leaves of the model of a basic clasper lie in the model. -/
theorem modelLeaf_subset_model (i : Fin 2) : BasicClasper.modelLeaf i ⊆ BasicClasper.model := by
  rintro ⟨w, t⟩ ⟨h0, h1, h2⟩
  have h2 : t = 0 := h2
  subst h2
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  have t1 := norm_sub_le (w + 2) 2
  have t2 := norm_add_le (w - 2) 2
  have t3 := norm_sub_le (w + 2) (w - 2)
  have e1 : w + 2 - 2 = w := by ring
  have e2 : w - 2 + 2 = w := by ring
  have e3 : w + 2 - (w - 2) = 4 := by ring
  rw [e1, Complex.norm_ofNat] at t1
  rw [e2, Complex.norm_ofNat] at t2
  rw [e3, Complex.norm_ofNat] at t3
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, c0, c1, sub_neg_eq_add] at h0 h1 ⊢ <;> linarith

/-- The edge of the model of a basic clasper lies in the model. -/
theorem modelEdge_subset_model : BasicClasper.modelEdge ⊆ BasicClasper.model := by
  rintro ⟨w, t⟩ ⟨h0, h1, h2, h3, h4⟩
  have h4 : t = 0 := h4
  subst h4
  refine ⟨?_, by linarith, by linarith, by norm_num⟩
  have := Complex.norm_le_abs_re_add_abs_im w
  linarith

/-- The image of a subset of the model under the embedding of the basic clasper. -/
theorem basic_image {S : Set (ℂ × ℝ)} (hS : S ⊆ BasicClasper.model) :
    (basic hK Φ hi hab hfar).toFun '' ((↑) ⁻¹' S) = Φ '' (thin K '' S) := by
  rw [image_image]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩

/-- The neighbourhood of the basic clasper. -/
theorem basic_nbhd : (basic hK Φ hi hab hfar).nbhd = Φ '' (thin K '' BasicClasper.model) := by
  rw [← basic_image hK Φ hi hab hfar Subset.rfl, Subtype.coe_preimage_self, image_univ]
  rfl

/-- The first leaf of the basic clasper. -/
theorem basic_leaf_zero : (basic hK Φ hi hab hfar).leaf 0 =
    Φ '' {v | v.2.2 = 0 ∧ 81 / 100 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ v.1 ^ 2 + v.2.1 ^ 2 ≤ 1} := by
  rw [← thin_image_leaf_zero K, ← basic_image hK Φ hi hab hfar (modelLeaf_subset_model 0)]
  rfl

/-- The second leaf of the basic clasper. -/
theorem basic_leaf_one : (basic hK Φ hi hab hfar).leaf 1 =
    Φ '' {v | v.2.2 = 0 ∧ 1 / 4 ≤ (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2 ∧
      (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2 ≤ 1} := by
  rw [← thin_image_leaf_one K, ← basic_image hK Φ hi hab hfar (modelLeaf_subset_model 1)]
  rfl

/-- The edge of the basic clasper. -/
theorem basic_edge : (basic hK Φ hi hab hfar).edge =
    Φ '' {v | v.2.2 = 0 ∧ |v.2.1| ≤ 1 / 4 ∧ 1 / 2 ≤ v.1 ∧ v.1 ≤ 7 / 2 + K ∧
      1 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ 1 ≤ (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2} := by
  rw [← thin_image_edge hK, ← basic_image hK Φ hi hab hfar modelEdge_subset_model]
  rfl

end ComplementaryLemmas.ThinClasper
