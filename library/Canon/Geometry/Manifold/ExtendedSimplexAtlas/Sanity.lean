import Canon.Geometry.Manifold.ExtendedSimplexAtlas
import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity
import Canon.Bordism.Higher.ExtendedSimplex
import Canon.Lemmas.ExtendedSimplex.LineCharts

/-!
# Tests for the smooth structure of the extended simplex

`ExtendedSimplex.smoothAtlas l` is compared with the manifold `ExtendedSimplex l`, whose structure
is given by the affine chart `ExtendedSimplex.chart`: the affine chart is one of its charts, its
charts are those smoothly compatible with the affine chart, and it is the maximal atlas of that
manifold. Its charts cover the hyperplane and are smoothly compatible with each other, it is
maximal, it is stable under restriction, and the affine maps between extended simplices are smooth
in its charts. The homeomorphisms `t ↦ t₁³` and `t ↦ ∛t₁` of `∆̄^1` onto `ℝ^1`, of
`Canon.Lemmas.ExtendedSimplex.LineCharts`, are not charts.
-/

noncomputable section

namespace ExtendedSimplex

open scoped Manifold ContDiff
open Set Filter

/-! ### The link with the manifold `ExtendedSimplex l` -/

/-- The affine chart `ExtendedSimplex.chart` is a chart of the inherited smooth structure. -/
theorem chart_mem_smoothAtlas (l : ℕ) :
    (ExtendedSimplex.chart l).toOpenPartialHomeomorph ∈ ExtendedSimplex.smoothAtlas l :=
  ⟨(contDiff_coe_chart_symm l).contDiffOn, univ, tail l, isOpen_univ, subset_univ _,
    (tail l).contDiff.contDiffOn, fun _ _ => rfl⟩

/-- Any two charts of `ExtendedSimplex.smoothAtlas` are smoothly compatible: the change of
coordinates is smooth on the open subset of `ℝ^l` where it is defined. -/
theorem contDiffOn_transition_of_mem_smoothAtlas {l : ℕ}
    {e e' : OpenPartialHomeomorph {t : Fin (l + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin l))}
    (he : e ∈ ExtendedSimplex.smoothAtlas l) (he' : e' ∈ ExtendedSimplex.smoothAtlas l) :
    ContDiffOn ℝ ∞ (fun s => e' (e.symm s)) (e.target ∩ e.symm ⁻¹' e'.source) := by
  obtain ⟨U, g, -, hsub, hg, hge⟩ := he'.2
  have h1 : ContDiffOn ℝ ∞ (fun s => g (e.symm s).1) (e.target ∩ e.symm ⁻¹' e'.source) :=
    hg.comp (he.1.mono inter_subset_left) fun s hs => hsub ⟨e.symm s, hs.2, rfl⟩
  exact h1.congr fun s hs => (hge _ hs.2).symm

/-- Membership in `ExtendedSimplex.smoothAtlas`, read in the affine chart `ExtendedSimplex.chart`:
`e` is a chart exactly when both changes of coordinates between `e` and the affine chart are
smooth. -/
theorem mem_smoothAtlas_iff_chart {l : ℕ}
    (e : OpenPartialHomeomorph (ExtendedSimplex l) (EuclideanSpace ℝ (Fin l))) :
    e ∈ ExtendedSimplex.smoothAtlas l ↔
      ContDiffOn ℝ ∞ (fun s => ExtendedSimplex.chart l (e.symm s)) e.target ∧
        ContDiffOn ℝ ∞ (fun s => e ((ExtendedSimplex.chart l).symm s))
          ((ExtendedSimplex.chart l).symm ⁻¹' e.source) := by
  constructor
  · intro he
    refine ⟨(tail l).contDiff.comp_contDiffOn he.1, ?_⟩
    have h := contDiffOn_transition_of_mem_smoothAtlas (chart_mem_smoothAtlas l) he
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, tail l ⁻¹' ((ExtendedSimplex.chart l).symm ⁻¹' e.source),
      fun x => e ((ExtendedSimplex.chart l).symm (tail l x)), ?_, ?_, ?_, ?_⟩
    · exact ((contDiff_coe_chart_symm l).comp_contDiffOn h1).congr fun s _ => by simp
    · exact (e.open_source.preimage (ExtendedSimplex.chart l).symm.continuous).preimage
        (tail l).continuous
    · rintro _ ⟨t, ht, rfl⟩
      change (ExtendedSimplex.chart l).symm (ExtendedSimplex.chart l t) ∈ e.source
      simpa using ht
    · exact h2.comp (tail l).contDiff.contDiffOn fun x hx => hx
    · intro t _
      change e ((ExtendedSimplex.chart l).symm (ExtendedSimplex.chart l t)) = e t
      simp

/-- The charts of `ExtendedSimplex.smoothAtlas` are the charts of the maximal smooth atlas of the
manifold `ExtendedSimplex l`, whose structure is given by the affine chart. -/
theorem smoothAtlas_eq_maximalAtlas (l : ℕ) :
    ExtendedSimplex.smoothAtlas l = IsManifold.maximalAtlas (𝓡 l) ∞ (ExtendedSimplex l) := by
  ext e
  rw [mem_smoothAtlas_iff_chart]
  have key : e ∈ IsManifold.maximalAtlas (𝓡 l) ∞ (ExtendedSimplex l) ↔
      e.symm ≫ₕ (ExtendedSimplex.chart l).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 l) ∧
      (ExtendedSimplex.chart l).toOpenPartialHomeomorph.symm ≫ₕ e ∈ contDiffGroupoid ∞ (𝓡 l) :=
    ⟨fun h => h _ (mem_singleton _), fun h e' he' => by
      rw [mem_singleton_iff.1 he']; exact h⟩
  rw [key]
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, preimage_id, inter_univ]
  simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, preimage_univ, inter_univ, univ_inter,
    Function.comp_def]
  tauto

/-! ### It is a maximal smooth atlas -/

/-- The charts of `ExtendedSimplex.smoothAtlas` cover the hyperplane. -/
theorem exists_mem_smoothAtlas_source {l : ℕ} (t : {t : Fin (l + 1) → ℝ // ∑ i, t i = 1}) :
    ∃ e ∈ ExtendedSimplex.smoothAtlas l, t ∈ e.source :=
  ⟨_, chart_mem_smoothAtlas l, mem_univ _⟩

/-- `ExtendedSimplex.smoothAtlas` is maximal: a homeomorphism between open subsets of the
hyperplane and of `ℝ^l` that is smoothly compatible, both ways, with every chart is a chart. -/
theorem mem_smoothAtlas_of_forall_contDiffOn {l : ℕ}
    (e : OpenPartialHomeomorph {t : Fin (l + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin l)))
    (h : ∀ e' ∈ ExtendedSimplex.smoothAtlas l,
      ContDiffOn ℝ ∞ (fun s => e' (e.symm s)) (e.target ∩ e.symm ⁻¹' e'.source) ∧
        ContDiffOn ℝ ∞ (fun s => e (e'.symm s)) (e'.target ∩ e'.symm ⁻¹' e.source)) :
    e ∈ ExtendedSimplex.smoothAtlas l := by
  obtain ⟨h1, h2⟩ := h _ (chart_mem_smoothAtlas l)
  refine (mem_smoothAtlas_iff_chart e).2 ⟨?_, ?_⟩
  · simpa using h1
  · simpa using h2

/-- The restriction of a chart of `ExtendedSimplex.smoothAtlas` to a subset is a chart. -/
theorem restr_mem_smoothAtlas {l : ℕ}
    {e : OpenPartialHomeomorph {t : Fin (l + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin l))}
    (he : e ∈ ExtendedSimplex.smoothAtlas l) (s : Set {t : Fin (l + 1) → ℝ // ∑ i, t i = 1}) :
    e.restr s ∈ ExtendedSimplex.smoothAtlas l := by
  obtain ⟨h1, U, g, hU, hsub, hg, hge⟩ := he
  have hs : (e.restr s).source ⊆ e.source := by
    rw [OpenPartialHomeomorph.restr_source]; exact inter_subset_left
  have ht : (e.restr s).target ⊆ e.target := by
    rw [OpenPartialHomeomorph.restr_target]; exact inter_subset_left
  exact ⟨h1.mono ht, U, g, hU, (image_mono hs).trans hsub, hg, fun t h => hge t (hs h)⟩

/-! ### Charts, and maps that are smooth in charts -/

/-- Another affine chart of `∆̄^l`: `t ↦ (t₀, …, t_(l-1))`, forgetting the last coordinate, with
inverse `s ↦ (s, 1 - ∑ sᵢ)`. -/
def lastChart (l : ℕ) : ExtendedSimplex l ≃ₜ EuclideanSpace ℝ (Fin l) :=
  Homeomorph.trans
    { toFun := fun t i => t.1 i.castSucc
      invFun := fun s => ⟨Fin.snoc (α := fun _ => ℝ) s (1 - ∑ i, s i), by
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel]⟩
      left_inv := fun t => by
        ext i; refine Fin.lastCases ?_ (fun j => by simp only [Fin.snoc_castSucc]) i
        have h := t.2; rw [Fin.sum_univ_castSucc] at h; simp only [Fin.snoc_last]; linarith
      right_inv := fun s => funext fun i => by simp only [Fin.snoc_castSucc]
      continuous_toFun := continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => Fin.lastCases
        (by simp only [Fin.snoc_last]; fun_prop)
        (fun j => by simp only [Fin.snoc_castSucc]; fun_prop) i) _ }
    (EuclideanSpace.equiv (Fin l) ℝ).toHomeomorph.symm

/-- The smooth structure does not depend on the coordinate that a chart forgets: the affine
chart forgetting the last coordinate is a chart of `ExtendedSimplex.smoothAtlas` as well. -/
theorem lastChart_mem_smoothAtlas (l : ℕ) :
    (lastChart l).toOpenPartialHomeomorph ∈ ExtendedSimplex.smoothAtlas l := by
  refine ⟨ContDiff.contDiffOn ?_, univ,
    fun x => (EuclideanSpace.equiv (Fin l) ℝ).symm fun i => x i.castSucc, isOpen_univ,
    subset_univ _, ContDiff.contDiffOn ?_, fun _ _ => rfl⟩
  · have : (fun s : EuclideanSpace ℝ (Fin l) => ((lastChart l).toOpenPartialHomeomorph.symm s).1) =
        fun s => (Fin.snoc (α := fun _ => ℝ) (fun i => s i) (1 - ∑ i, s i) : Fin (l + 1) → ℝ) :=
      rfl
    rw [this]
    refine contDiff_pi.2 fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; fun_prop
  · exact (EuclideanSpace.equiv (Fin l) ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.castSucc)

/-- In dimension `0` the hyperplane is a point, and every chart is a chart of
`ExtendedSimplex.smoothAtlas`. -/
theorem mem_smoothAtlas_zero
    (e : OpenPartialHomeomorph {t : Fin (0 + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin 0))) :
    e ∈ ExtendedSimplex.smoothAtlas 0 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  exact ⟨(contDiffOn_const (c := (e.symm 0).1)).congr fun s _ => by rw [Subsingleton.elim s 0],
    univ, fun _ => 0, isOpen_univ, subset_univ _, contDiffOn_const,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The affine map `∆̄^m → ∆̄^n` of a map `f : [m] → [n]` of vertices is smooth in the charts of
`ExtendedSimplex.smoothAtlas`. -/
theorem contDiffOn_map_of_mem_smoothAtlas {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    {e : OpenPartialHomeomorph (ExtendedSimplex m) (EuclideanSpace ℝ (Fin m))}
    {e' : OpenPartialHomeomorph (ExtendedSimplex n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ ExtendedSimplex.smoothAtlas m) (he' : e' ∈ ExtendedSimplex.smoothAtlas n) :
    ContDiffOn ℝ ∞ (fun s => e' (ExtendedSimplex.map f (e.symm s)))
      (e.target ∩ (fun s => ExtendedSimplex.map f (e.symm s)) ⁻¹' e'.source) := by
  obtain ⟨U, g, -, hsub, hg, hge⟩ := he'.2
  have hlin : ContDiff ℝ ∞ (FunOnFinite.linearMap ℝ ℝ f) :=
    (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ f)).contDiff
  have h1 : ContDiffOn ℝ ∞ (fun s => g (FunOnFinite.linearMap ℝ ℝ f (e.symm s).1))
      (e.target ∩ (fun s => ExtendedSimplex.map f (e.symm s)) ⁻¹' e'.source) :=
    hg.comp (hlin.comp_contDiffOn (he.1.mono inter_subset_left)) fun s hs =>
      hsub ⟨ExtendedSimplex.map f (e.symm s), hs.2, rfl⟩
  exact h1.congr fun s hs => (hge _ hs.2).symm

/-- Link with `HigherBord.ExtSimplex`, the same hyperplane: a chart of
`ExtendedSimplex.smoothAtlas` defined on the whole hyperplane is smooth in the sense of
`HigherBord.ExtSimplex.IsSmooth`, the restriction of a smooth map of `ℝ^(l+1)`. -/
theorem isSmooth_of_mem_smoothAtlas {l : ℕ}
    {e : OpenPartialHomeomorph (HigherBord.ExtSimplex l) (EuclideanSpace ℝ (Fin l))}
    (he : e ∈ ExtendedSimplex.smoothAtlas l) (h : e.source = univ) :
    HigherBord.ExtSimplex.IsSmooth fun t => e t := by
  have h2 := ((mem_smoothAtlas_iff_chart e).1 he).2
  rw [h, preimage_univ, contDiffOn_univ] at h2
  refine ⟨fun x => e ((ExtendedSimplex.chart l).symm (tail l x)),
    h2.comp (tail l).contDiff, fun t => ?_⟩
  change e ((ExtendedSimplex.chart l).symm (ExtendedSimplex.chart l t)) = e t
  simp

/-! ### Homeomorphisms that are not charts -/

/-- The affine chart `t ↦ t₁` of the line `∆̄^1` is a chart of `ExtendedSimplex.smoothAtlas`. -/
theorem lineAffineChart_mem_smoothAtlas : lineAffineChart ∈ ExtendedSimplex.smoothAtlas 1 :=
  ⟨contDiff_val_lineAffineChart_symm.contDiffOn, univ, fun x => lineCoord.symm (x 1), isOpen_univ,
    subset_univ _, contDiff_lineCoord_symm_apply_one.contDiffOn, fun _ _ => rfl⟩

/-- Something that fails it: `t ↦ t₁³` is a homeomorphism of `∆̄^1` onto `ℝ^1`, and the
restriction of a smooth map of `ℝ²`, but not a chart of `ExtendedSimplex.smoothAtlas`: its
inverse `s ↦ (1 - ∛s, ∛s)` is not smooth. -/
theorem lineCubeChart_not_mem_smoothAtlas : lineCubeChart ∉ ExtendedSimplex.smoothAtlas 1 :=
  fun h => not_contDiffOn_lineAffineChart_lineCubeChart_symm
    (contDiffOn_transition_of_mem_smoothAtlas h lineAffineChart_mem_smoothAtlas)

/-- Something that fails it: `t ↦ ∛t₁` is a homeomorphism of `∆̄^1` onto `ℝ^1` with smooth
inverse `s ↦ (1 - s³, s³)`, but not a chart of `ExtendedSimplex.smoothAtlas`: it is not the
restriction of a smooth map of `ℝ²`. -/
theorem lineCbrtChart_not_mem_smoothAtlas : lineCbrtChart ∉ ExtendedSimplex.smoothAtlas 1 :=
  fun h => not_contDiffOn_lineCbrtChart_lineAffineChart_symm
    (contDiffOn_transition_of_mem_smoothAtlas lineAffineChart_mem_smoothAtlas h)

end ExtendedSimplex

end
