import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Reflection

/-!
# Two charts of one star family

Two charts of one star family have the same fold, with the same critical values and derivatives
there.  Over the first times of the fold their points differ at most by the reflection of the
second coordinate, and not at all when both are oriented by the frames, so frames and labels in
the coordinates are then the same.  A chart or its reflection is so oriented.  Charts pass to
pieces which keep the points of the fold at the new levels.

## Main definitions

* `CobordismLow.Sites.BirthChart.reflect`, `piece`: reflected charts and charts of pieces.

## Main results

* `CobordismLow.Sites.BirthChart.foldSet_eq`, `profile_eq`, `levelPoint_eq`, `centre_eq`.
* `CobordismLow.Sites.BirthChart.point_eq`, `frame_eq`: for two charts oriented by the frames.
* `CobordismLow.Sites.BirthChart.exists_isPositive`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites.BirthChart

variable {m m' i : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C C' : BirthChart ε σ)
  {s : Canon.TopologicalSimplex a.len} {x : ℝ} {u : Fin 2 → ℝ}
  {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}

/-- The point of the family with given coordinates. -/
def point (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : Point 2 a.len :=
  inclPoint C.size (C.map q, q.2)

/-- The point of coordinates in the chart is in the family. -/
theorem point_mem (hq : q ∈ C.dom) : C.point q ∈ σ.family.total :=
  (C.isPatch.mem_inter hq).2

/-- The parameter of the point of coordinates. -/
theorem point_snd : (C.point q).2 = q.2 := by rw [point, inclPoint_eq]

/-- The times of the point of coordinates. -/
theorem point_time : (C.point q).1.2 = (C.map q).2 := by
  rw [point, inclPoint_eq]
  rfl

/-- Two charts have each point of the fold in common, with the derivatives of the critical
values. -/
theorem fold_eq (hx : x ∈ C.foldSet s) :
    x ∈ C'.foldSet s ∧ C'.point (![x, 0], s) = C.point (![x, 0], s) ∧
      ∀ j, iteratedDeriv j (fun X ↦ C'.profile (X, s)) x =
        iteratedDeriv j (fun X ↦ C.profile (X, s)) x :=
  have h := fold_congr C.ne_zero C.isPatch C.smooth C.times C'.ne_zero C'.isPatch C'.smooth
    C'.times hx
  ⟨h.1.1, h.1.2, h.2⟩

/-- Two charts have the same first times of the fold. -/
theorem foldSet_eq (s : Canon.TopologicalSimplex a.len) : C'.foldSet s = C.foldSet s :=
  Set.ext fun _ ↦ ⟨fun hx ↦ (C'.fold_eq C hx).1, fun hx ↦ (C.fold_eq C' hx).1⟩

/-- Two charts have the same critical values along the fold. -/
theorem profile_eq (hx : x ∈ C.foldSet s) : C'.profile (x, s) = C.profile (x, s) := by
  simpa using (C.fold_eq C' hx).2.2 0

/-- Two charts take levels at the same points. -/
theorem levelPoint_eq {v : Canon.TopologicalSimplex a.len → ℝ} (hv : IsLevel C.grid v)
    (s : Canon.TopologicalSimplex a.len) :
    levelPoint C'.profile C'.foldSet v s = levelPoint C.profile C.foldSet v s := by
  obtain ⟨hx, ex⟩ := C'.isStarFold.levelPoint_spec hv s
  rw [C.foldSet_eq C'] at hx
  exact C.isStarFold.eq_levelPoint hv hx ((C.profile_eq C' hx).symm.trans ex)

/-- Two charts have the same centres. -/
theorem centre_eq (s : Canon.TopologicalSimplex a.len) : C'.centre s = C.centre s :=
  C.levelPoint_eq C' (isLevel_lowerLevel (by norm_num) (by norm_num)) s

/-- Coordinates over the fold with the times of coordinates of another chart. -/
theorem mem_dom_of_sq_eq (hu : (u, s) ∈ C.dom) (hx : u 0 ∈ C.foldSet s) {w : Fin 2 → ℝ}
    (h₀ : w 0 = u 0) (h₁ : w 1 ^ 2 = u 1 ^ 2) : (w, s) ∈ C'.dom := by
  refine C'.mem_dom_of_mem_span ?_ ?_
  · show w 0 ∈ C'.foldSet s
    rw [h₀, C.foldSet_eq C']
    exact hx
  · have hb := C.isPatch.mem_box hu
    rw [C.times_eq hu] at hb
    show (![w 0, C'.profile (w 0, s) + ε * w 1 ^ 2], s) ∈ _
    rw [h₀, h₁, C.profile_eq C' hx]
    exact hb

/-- The reflection reverses the orientation. -/
theorem orientation_reflect (M : Fin 2 → Fin 2 → ℝ) :
    orientation ε (fun j ↦ reflectEquiv (M j)) = -orientation ε M := by
  simp [orientation, frameDet, reflectEquiv_apply]
  ring

/-- **Two oriented charts have the same points over the fold.** -/
theorem point_eq (hC : C.IsPositive) (hC' : C'.IsPositive) (hq : q ∈ C.dom)
    (hx : q.1 0 ∈ C.foldSet q.2) : q ∈ C'.dom ∧ C'.point q = C.point q := by
  obtain ⟨u, s⟩ := q
  set S := {v : Fin 2 → ℝ | v 0 ∈ C.foldSet s ∧ (v, s) ∈ C.dom}
  have hS : IsOpen S :=
    (((C.isStarFold.isOpen_at s).preimage (continuous_apply 0)) :
      IsOpen {v : Fin 2 → ℝ | v 0 ∈ C.foldSet s}).inter
      (C.isPatch.isOpen.preimage (Continuous.prodMk_left s))
  have hR : ∀ v ∈ S, (v, s) ∈ C'.dom ∧ (reflectEquiv v, s) ∈ C'.dom := fun v hv ↦
    ⟨C.mem_dom_of_sq_eq C' hv.2 hv.1 rfl rfl, C.mem_dom_of_sq_eq C' hv.2 hv.1
      (by simp [reflectEquiv_apply]) (by simp [reflectEquiv_apply])⟩
  exact ⟨(hR u ⟨hx, hq⟩).1, C.isPatch.point_eq_of_oriented C'.isPatch C.ne_zero C.times C'.times hS
    (fun v hv ↦ ⟨hv.2, (hR v hv).1, (hR v hv).2, C.profile_eq C' hv.1⟩) (orientation ε)
    orientation_reflect (fun v hv ↦ hC.orientation_pos hv.2 hv.1)
    (fun v hv ↦ hC'.orientation_pos (hR v hv).2
      (by simpa [C.foldSet_eq C', reflectEquiv_apply] using hv.1)) u ⟨hx, hq⟩⟩

/-- **Two oriented charts read frames and labels equally over the fold.** -/
theorem frame_eq (hC : C.IsPositive) (hC' : C'.IsPositive) (hq : q ∈ C.dom)
    (hx : q.1 0 ∈ C.foldSet q.2) : C'.frame q = C.frame q ∧ C'.tag q = C.tag q := by
  obtain ⟨u, s⟩ := q
  refine C.isPatch.coordinateFrame_eq_of_eventually C'.isPatch (ContinuousLinearEquiv.refl ℝ _) hq
    (C.point_eq C' hC hC' hq hx).1 ?_
  filter_upwards [(((C.isStarFold.isOpen_at s).preimage (continuous_apply 0)) :
      IsOpen {v : Fin 2 → ℝ | v 0 ∈ C.foldSet s}).mem_nhds hx,
    (C.isPatch.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hq] with v hv hv'
  exact (C.point_eq C' hC hC' (q := (v, s)) hv' hv).2

/-! ### Reflection and orientation -/

/-- Alignment does not see the reflection. -/
theorem isAligned_reflect {c : ℝ} {M : Fin 2 → Fin 2 → ℝ} {t : ℝ × ℝ}
    (h : IsAligned ε c M t) : IsAligned ε c (fun j ↦ reflectEquiv (M j)) t := by
  have hd := frameDet_reflect M
  have hX : labelX (fun j ↦ reflectEquiv (M j)) t = labelX M t := by
    rw [labelX, labelX, hd, ← neg_div_neg_eq, neg_neg]
    simp [reflectEquiv_apply]
    ring
  have hY : labelY (fun j ↦ reflectEquiv (M j)) t = -labelY M t := by
    rw [labelY, labelY, hd, div_neg]
    simp [reflectEquiv_apply]
  refine ⟨by rw [hd]; exact neg_ne_zero.2 h.1, ?_⟩
  rw [hX, hY]
  simpa [reflectEquiv_apply, neg_div, div_neg] using h.2

/-- The chart reflected in the first axis. -/
def reflect : BirthChart ε σ :=
  have hd : ∀ q, (reflectEquiv q.1, q.2) ∈ C.dom →
      fibreDeriv (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦
        C.map (reflectEquiv q.1, q.2)) q =
      (fibreDeriv C.map (reflectEquiv q.1, q.2)).comp
        (reflectEquiv : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) := fun q hq ↦
    ((C.isPatch.smooth.hasFDerivAt (q := (reflectEquiv q.1, q.2)) hq).comp q.1
      (f := fun x ↦ reflectEquiv x) reflectEquiv.hasFDerivAt).fderiv
  have hdom : ∀ s x, (reflectEquiv ![x, 0], s) ∈ C.dom ↔ x ∈ C.foldSet s := fun s x ↦ by
    simp [reflectEquiv_apply, foldSet]
  BirthChart.ofLevels (dom := {q | (reflectEquiv q.1, q.2) ∈ C.dom})
    (φ := fun q ↦ C.map (reflectEquiv q.1, q.2)) C.sign C.isPatch.reflect
    C.smooth C.third
    (fun q hq ↦ by
      have h := C.times _ hq
      simp only [reflectEquiv_apply] at h
      simpa [reflectEquiv_apply] using h)
    (fun q hq hp ↦ by
      obtain ⟨M, hM, hA⟩ := C.aligned (reflectEquiv q.1, q.2) hq (C.isPatch.mem_inter hq).2
      refine ⟨fun j ↦ reflectEquiv (M j), fun j ↦ ?_, ?_⟩
      · rw [hd q hq]
        refine (hM j).trans ?_
        show _ = inclLinear 2 C.size (fibreDeriv C.map (reflectEquiv q.1, q.2)
          (reflectEquiv (reflectEquiv (M j))))
        rw [reflectEquiv_reflectEquiv]
      · have e₀ : (reflectEquiv q.1) 0 = q.1 0 := by simp [reflectEquiv_apply]
        exact (congrArg (fun y ↦ IsAligned ε (iteratedDeriv 2 (fun x ↦ C.profile (x, q.2)) y)
          (fun j ↦ reflectEquiv (M j)) (value σ ⟨_, hp⟩).2) e₀).mp (isAligned_reflect hA))
    (fun s j v hv ↦ by
      obtain ⟨x, hx, ex⟩ := C.isStarFold.exists_level s j v hv
      exact ⟨x, ⟨(hdom s x).2 hx, ex⟩,
        fun y hy ↦ C.isStarFold.unique s j v hv y ((hdom s y).1 hy.1) x hx hy.2 ex⟩)
    fun s j v hv x hx ex ↦ C.isStarFold.rise s j v hv x ((hdom s x).1 hx) ex

/-- A chart or its reflection is oriented by the frames. -/
theorem exists_isPositive (C : BirthChart ε σ) : ∃ D : BirthChart ε σ, D.IsPositive := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hc : Continuous fun s ↦ orientation ε (C.frame (![C.centre s, 0], s)) :=
    C.continuousOn_orientation.comp_continuous ((continuous_pi (Fin.forall_fin_two.2
      ⟨C.continuous_centre, continuous_const⟩)).prodMk continuous_id) C.centre_mem
  have hne := fun s ↦ (C.isAligned (C.centre_mem s)).orientation_ne_zero
  by_cases hpos : C.IsPositive
  · exact ⟨C, hpos⟩
  obtain ⟨s₀, h₀⟩ := not_forall.1 hpos
  refine ⟨C.reflect, fun s ↦ ?_⟩
  have hlt : orientation ε (C.frame (![C.centre s, 0], s)) < 0 := by
    by_contra! h₁
    obtain ⟨r, hr⟩ := intermediate_value_univ s₀ s hc ⟨not_lt.1 h₀, h₁⟩
    exact hne r hr
  have hfix : reflectEquiv ![C.centre s, 0] = ![C.centre s, 0] := by simp [reflectEquiv_apply]
  have hF := (C.isPatch.coordinateFrame_eq_of_eventually C.reflect.isPatch reflectEquiv
    (C.centre_mem s)
    (show (reflectEquiv (reflectEquiv ![C.centre s, 0]), s) ∈ C.dom by
      rw [reflectEquiv_reflectEquiv]; exact C.centre_mem s)
    (Eventually.of_forall fun v ↦ by
      show inclPoint C.size (C.map (reflectEquiv (reflectEquiv v), s), s) = _
      rw [reflectEquiv_reflectEquiv])).1
  rw [hfix] at hF
  change C.reflect.frame _ = fun j ↦ reflectEquiv (C.frame _ j) at hF
  rw [C.centre_eq C.reflect, hF, orientation_reflect]
  linarith

/-! ### Pieces -/

variable {τ : StructuredFamily (fieldStructure labelType) m' k' b}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- The chart of a piece which has the points of the fold at the levels of its intervals, these
intervals lying in those of the family. -/
def piece (hτ : Stage.IsPiece i σ τ c)
    (hsub : ∀ s j, ∃ j', Ioo ((τ.family.intervals 1).lo j s) ((τ.family.intervals 1).hi j s) ⊆
      Ioo ((σ.family.intervals 1).lo j' (c s)) ((σ.family.intervals 1).hi j' (c s)))
    (hmem : ∀ s j, ∀ v ∈ Ioo ((τ.family.intervals 1).lo j s) ((τ.family.intervals 1).hi j s),
      ∀ x ∈ C.foldSet (c s), C.profile (x, c s) = v →
        inclPoint C.size (C.map (![x, 0], c s), s) ∈ τ.family.total) : BirthChart ε τ :=
  BirthChart.ofLevels (μ := fun z ↦ C.profile (z.1, c z.2)) C.sign (C.isPatch.piece hτ)
    ((C.smooth.pullback c.continuous).mono fun _ _ ↦ trivial) (fun s ↦ C.third (c s))
    (fun q hq ↦ C.times _ hq.1)
    (fun q hq hp ↦ by
      obtain ⟨M, hM, hA⟩ := C.aligned (q.1, c q.2) hq.1 (C.isPatch.mem_inter hq.1).2
      have hv : value τ ⟨_, hp⟩ = value σ ⟨_, (C.isPatch.mem_inter hq.1).2⟩ :=
        (hτ.value_eq _ hp).trans (congrArg (value σ) (Subtype.ext (by simp [inclPoint_eq])))
      exact ⟨M, fun j ↦ by rw [hv]; exact hM j, by rw [hv]; exact hA⟩)
    (fun s j v hv ↦ by
      obtain ⟨j', hj'⟩ := hsub s j
      obtain ⟨x, hx, ex⟩ := C.isStarFold.exists_level (c s) j' v (hj' hv)
      exact ⟨x, ⟨⟨hx, hmem s j v hv x hx ex⟩, ex⟩,
        fun y hy ↦ C.isStarFold.unique (c s) j' v (hj' hv) y hy.1.1 x hx hy.2 ex⟩)
    fun s j v hv x hx ex ↦
      let ⟨j', hj'⟩ := hsub s j
      C.isStarFold.rise (c s) j' v (hj' hv) x hx.1 ex

/-- The frames and labels of the chart of a piece are those of the chart. -/
theorem frame_piece (hτ : Stage.IsPiece i σ τ c)
    (hsub : ∀ s j, ∃ j', Ioo ((τ.family.intervals 1).lo j s) ((τ.family.intervals 1).hi j s) ⊆
      Ioo ((σ.family.intervals 1).lo j' (c s)) ((σ.family.intervals 1).hi j' (c s)))
    (hmem : ∀ s j, ∀ v ∈ Ioo ((τ.family.intervals 1).lo j s) ((τ.family.intervals 1).hi j s),
      ∀ x ∈ C.foldSet (c s), C.profile (x, c s) = v →
        inclPoint C.size (C.map (![x, 0], c s), s) ∈ τ.family.total)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ (C.piece hτ hsub hmem).dom) :
    (C.piece hτ hsub hmem).frame q = C.frame (q.1, c q.2) ∧
      (C.piece hτ hsub hmem).tag q = C.tag (q.1, c q.2) := by
  exact C.isPatch.coordinateFrame_piece hτ hq.1 hq.2

end CobordismLow.Sites.BirthChart
