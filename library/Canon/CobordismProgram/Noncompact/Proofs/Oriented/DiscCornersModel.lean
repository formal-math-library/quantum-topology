import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerRoundModel
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCells

/-!
# The corners of round discs with cuts, as labelled minima

A plane, a tilt and an interval between the two critical values of the first time on the circle
give a map out of the corner: over a face the points of the tilted cap whose times lie in the
intervals of its vertices.  It has minima only, and is natural in a simplex of such data.

## Main definitions

* `CobordismProgram.Oriented.CornerData P`: planes, tilts and middle intervals over a space.
* `CobordismProgram.Oriented.CornerData.family`: the surface over a face.
* `CobordismProgram.Oriented.CornerData.cornerHom`, `cornerAt`: the maps out of the corner.

## Main results

* `CobordismProgram.Oriented.CornerData.isPlaced_patches`: the surfaces are placed.
* `CobordismProgram.Oriented.CornerData.hasCriticalPointsIn_family`: they have minima only.
* `CobordismProgram.Oriented.CornerData.cornerAt_congr`: the map depends only on the data.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism
open HigherCat CobordismLow
open CobordismLow.DimensionTwo.Framed (labelType CriticalData HasCriticalPointsIn)
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (Index pairIndex pairCorner part)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (dotForm dotForm_apply colour faceGrid standardGrid)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

/-- Planes, tilts of length at most one and intervals lying between the critical values of the
tilted time on the circle of squared radius two, over a space. -/
structure CornerData (P : Type) [TopologicalSpace P] where
  /-- The frames of the planes. -/
  plane : C(P, StableTuple 2)
  /-- The tilts. -/
  tilt : C(P, Fin 2 → ℝ)
  /-- The left ends of the intervals. -/
  low : C(P, ℝ)
  /-- The right ends of the intervals. -/
  high : C(P, ℝ)
  /-- The number of coordinates used. -/
  coords : ℕ
  indep : ∀ p, LinearIndependent ℝ (plane p)
  eq_zero : ∀ p j r, coords ≤ r → plane p j r = 0
  tilt_le : ∀ p, tilt p 0 ^ 2 + tilt p 1 ^ 2 ≤ 1
  low_lt_high : ∀ p, low p < high p
  low_sq_le : ∀ p, low p ^ 2 ≤ 2 * (tilt p 0 ^ 2 + tilt p 1 ^ 2)
  high_sq_le : ∀ p, high p ^ 2 ≤ 2 * (tilt p 0 ^ 2 + tilt p 1 ^ 2)

namespace CornerData

section Grid

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (D : CornerData P)

/-- Data pulled back along a map. -/
@[simps]
def comap (g : C(Q, P)) : CornerData Q where
  plane := D.plane.comp g
  tilt := D.tilt.comp g
  low := D.low.comp g
  high := D.high.comp g
  coords := D.coords
  indep _ := D.indep _
  eq_zero _ := D.eq_zero _
  tilt_le _ := D.tilt_le _
  low_lt_high _ := D.low_lt_high _
  low_sq_le _ := D.low_sq_le _
  high_sq_le _ := D.high_sq_le _

/-- Pulling back twice is pulling back along the composite. -/
theorem comap_comap {R : Type} [TopologicalSpace R] (g : C(Q, P)) (h : C(R, Q)) :
    (D.comap g).comap h = D.comap (g.comp h) :=
  rfl

/-- The intervals lie strictly inside the middle. -/
theorem abs_low_high (p : P) : |D.low p| < 2 ∧ |D.high p| < 2 :=
  ⟨abs_lt_of_sq_lt_sq (by linarith [D.low_sq_le p, D.tilt_le p]) zero_le_two,
    abs_lt_of_sq_lt_sq (by linarith [D.high_sq_le p, D.tilt_le p]) zero_le_two⟩

/-- The left ends at the vertices. -/
def gridLo (p : P) (r : Fin 2) : Fin ((pairIndex r).len + 1) → ℝ :=
  match r with
  | 0 => (![-6, -4, D.low p, 2] : Fin 4 → ℝ)
  | 1 => (![-4, 2, 5] : Fin 3 → ℝ)

/-- The right ends at the vertices. -/
def gridHi (p : P) (r : Fin 2) : Fin ((pairIndex r).len + 1) → ℝ :=
  match r with
  | 0 => (![-5, -2, D.high p, 4] : Fin 4 → ℝ)
  | 1 => (![-2, 4, 6] : Fin 3 → ℝ)

/-- The intervals: those of the discs, with the given one in the middle of the first time. -/
def grid : MovingGrid P fun r ↦ (pairIndex r).len where
  lo r j := ⟨fun p ↦ D.gridLo p r j, by
    fin_cases r
    · change Fin 4 at j
      fin_cases j <;> simp [gridLo] <;> fun_prop
    · change Fin 3 at j
      fin_cases j <;> simp [gridLo] <;> fun_prop⟩
  hi r j := ⟨fun p ↦ D.gridHi p r j, by
    fin_cases r
    · change Fin 4 at j
      fin_cases j <;> simp [gridHi] <;> fun_prop
    · change Fin 3 at j
      fin_cases j <;> simp [gridHi] <;> fun_prop⟩
  lo_lt_hi r j p := by
    show D.gridLo p r j < D.gridHi p r j
    have := D.low_lt_high p
    fin_cases r
    · change Fin 4 at j
      fin_cases j <;> simp [gridLo, gridHi] <;> linarith
    · change Fin 3 at j
      fin_cases j <;> norm_num [gridLo, gridHi]
  monotone_lo r p := by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := (D.abs_low_high p).imp abs_lt.1 abs_lt.1
    fin_cases r
    · exact Sites.monotone_quad (by norm_num) (by linarith) (by linarith)
    · exact Sites.Exchange.monotone_triple (by norm_num) (by norm_num)
  monotone_hi r p := by
    obtain ⟨-, h₁, h₂⟩ := (D.abs_low_high p).imp abs_lt.1 abs_lt.1
    fin_cases r
    · exact Sites.monotone_quad (by norm_num) (by linarith) (by linarith)
    · exact Sites.Exchange.monotone_triple (by norm_num) (by norm_num)

variable {d : Index 2} {z : Index.mk 1 pairIndex ⟶ d}

/-- Over the corner the times lie in the square of the discs. -/
theorem span_subset (hz : Local.face z ∈ pairCorner) (p : P) :
    (faceGrid D.grid z).span p ⊆ {t | ∀ r, t r ∈ Ioo (-4 : ℝ) 4} := by
  obtain ⟨h₀, h₁, -⟩ := vertices_of_mem_pairCorner hz
  intro t ht
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have hlo : D.gridLo p 0 (Local.vertexMap z 0 0) < t 0 := (ht 0).1
    have hhi : t 0 < D.gridHi p 0 (Local.vertexMap z 0 (Fin.last _)) := (ht 0).2
    exact ⟨lt_of_le_of_lt (D.grid.monotone_lo 0 p (h₀ 0)) hlo,
      hhi.trans_le (D.grid.monotone_hi 0 p (Fin.le_last _))⟩
  · have hlo : D.gridLo p 1 (Local.vertexMap z 1 0) < t 1 := (ht 1).1
    have hhi : t 1 < D.gridHi p 1 (Local.vertexMap z 1 (Fin.last _)) := (ht 1).2
    refine ⟨lt_of_le_of_lt (D.grid.monotone_lo 1 p (Fin.zero_le _)) hlo, hhi.trans_le ?_⟩
    rcases h₁ (Fin.last _) with e | e <;> rw [e] <;> norm_num [gridHi]

/-- The middle interval lies between the critical values. -/
theorem sq_le_of_mem {p : P} {x : ℝ} (hx : x ∈ Icc (D.low p) (D.high p)) :
    x ^ 2 ≤ 2 * (D.tilt p 0 ^ 2 + D.tilt p 1 ^ 2) := by
  rcases le_total 0 x with h | h
  · nlinarith [hx.2, D.high_sq_le p]
  · nlinarith [hx.1, D.low_sq_le p]

/-- The tilts do not vanish. -/
theorem tilt_pos (p : P) : 0 < D.tilt p 0 ^ 2 + D.tilt p 1 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun e ↦ (D.low_lt_high p).ne ?_
  have hl := D.low_sq_le p
  have hh := D.high_sq_le p
  rw [← e, mul_zero] at hl hh
  rw [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hl (sq_nonneg _)),
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hh (sq_nonneg _))]

end Grid

section Family

variable {a b : SimplexCategory} (D D' : CornerData (Canon.TopologicalSimplex a.len))
  {d d' : Index 2}

/-- The points over a face: those of the tilted cap with times in the intervals. -/
abbrev patches (z : Index.mk 1 pairIndex ⟶ d) :
    Patches (Canon.TopologicalSimplex a.len) 2 (Bridge.toCanonGamma.obj d.1).card where
  num := (colour z).toList.length
  coords := D.coords
  label := (colour z).toList.get
  dom _ := {q | dotForm q.1 q.1 < 4 ∧
    ![dotForm (D.tilt q.2) q.1, dotForm q.1 q.1] ∈ (faceGrid D.grid z).span q.2}
  param _ := (discPatches D.plane D.tilt D.coords).param 0
  frame _ _ j := Pi.single j 1

variable {z : Index.mk 1 pairIndex ⟶ d}

/-- **The surfaces over the faces of the corner are placed.** -/
theorem isPlaced_patches (hz : Local.face z ∈ pairCorner) :
    (D.patches z).IsPlaced (faceGrid D.grid z) := by
  have hp := isPlaced_discPatches D.indep D.eq_zero D.tilt_le
  have hsm := isSmoothAlongFibres_discPatches D.plane D.tilt D.coords 0
  refine
    { isOpen := fun _ ↦ ?_
      smooth := fun _ ↦ hsm.mono (subset_univ _)
      continuousOn_frame := fun _ ↦ continuousOn_const
      inj := fun {s i i' w w'} hw hw' e ↦ ⟨(Sites.subsingleton_toList _).elim i i',
        (hp.inj (i := (0 : Fin 1)) (i' := (0 : Fin 1)) hw.1 hw'.1 e).2⟩
      injective_deriv := fun {i q} hq ↦ hp.injective_deriv (i := (0 : Fin 1)) hq.1
      frame_indep := fun {i q} hq ↦ hp.frame_indep (i := (0 : Fin 1)) hq.1
      mem_span := fun hq ↦ hq.2
      proper := fun i K hK hKD ↦ ?_
      bounded := fun _ ↦ (hp.bounded (0 : Fin 1)).subset (image_mono fun q hq ↦ hq.1)
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · have hc : Continuous ((discPatches D.plane D.tilt D.coords).time 0) :=
      continuous_snd.comp (continuousOn_univ.1 hsm.continuousOn)
    refine (hp.isOpen 0).inter ?_
    have e : {q | (discPatches D.plane D.tilt D.coords).time 0 q ∈
        (faceGrid D.grid z).span q.2} =
        ⋂ r, {q | (discPatches D.plane D.tilt D.coords).time 0 q r ∈
          Ioo ((faceGrid D.grid z).lo r 0 q.2) ((faceGrid D.grid z).hi r (Fin.last _) q.2)} :=
      Set.ext fun q ↦ ⟨fun h ↦ mem_iInter.2 h, fun h ↦ mem_iInter.1 h⟩
    refine (congrArg IsOpen e).mpr (isOpen_iInter_of_finite fun r ↦ ?_)
    have hr := (continuous_apply r).comp hc
    exact (isOpen_lt (((faceGrid D.grid z).lo r 0).continuous.comp continuous_snd) hr).inter
      (isOpen_lt hr (((faceGrid D.grid z).hi r _).continuous.comp continuous_snd))
  · convert hp.proper (0 : Fin 1) K hK fun q hq ↦ ?_ using 1
    · exact Set.ext fun q ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hKD _ h.2⟩, h.2⟩⟩
    · have := D.span_subset hz q.2 (hKD q hq)
      simpa [MovingGrid.span, Fin.forall_fin_two, standardGrid, Sites.Exchange.boxGrid] using this
  · obtain ⟨hw, hspan⟩ := hq
    obtain ⟨h₀, h₁, hno⟩ := vertices_of_mem_pairCorner hz
    have hsome : (colour z).isSome := by
      match h : colour z with
      | none => exact absurd i.2 (by simp [patches, h])
      | some _ => rfl
    set c := D.tilt q.2
    have hd : ∀ v, ((D.patches z).deriv i q v).2 = ![dotForm c v, 2 * dotForm q.1 v] :=
      fun v ↦ congrArg Prod.snd (deriv_discPatches D.plane D.tilt D.coords 0 q v)
    have hcw := abs_lt.1 (abs_dotForm_lt_two (D.tilt_le q.2) hw)
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · have hj' : dotForm c q.1 ∈ Icc (D.gridLo q.2 0 (Local.vertexMap z 0 j))
          (D.gridHi q.2 0 (Local.vertexMap z 0 j)) := hj
      rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x = 1 ∨ x = 2 ∨ x = 3) _ (h₀ j) with e | e | e <;>
        rw [e] at hj' <;> simp [gridLo, gridHi] at hj'
      · linarith [hj'.2]
      · have h' : Local.vertexMap z 1 0 = (1 : Fin 3) :=
          (h₁ 0).resolve_left (((hno hsome).resolve_left fun h ↦ h j e) 0)
        have hr : D.gridLo q.2 1 (Local.vertexMap z 1 0) < dotForm q.1 q.1 := (hspan 1).1
        rw [h'] at hr
        simp [gridLo] at hr
        have hdet : c 0 * q.1 1 - c 1 * q.1 0 ≠ 0 := fun e₀ ↦ by
          have hs := D.sq_le_of_mem hj'
          have := mul_pos (D.tilt_pos q.2) (sub_pos.2 hr)
          rw [dotForm_apply] at hs hr this
          nlinarith [mul_self_eq_zero.2 e₀]
        set v := ![w 0 * q.1 1 - c 1 * (w 1 / 2), c 0 * (w 1 / 2) - w 0 * q.1 0] with hv
        have h₀' : dotForm c v = w 0 * (c 0 * q.1 1 - c 1 * q.1 0) := by
          simp [dotForm_apply, hv]
          ring
        have h₁' : 2 * dotForm q.1 v = w 1 * (c 0 * q.1 1 - c 1 * q.1 0) := by
          simp [dotForm_apply, hv]
          ring
        refine ⟨(c 0 * q.1 1 - c 1 * q.1 0)⁻¹ • v, fun r' _ ↦ ?_⟩
        rw [hd]
        fin_cases r' <;> simp only [map_smul, smul_eq_mul, mul_left_comm (2 : ℝ)] <;>
          simp [h₀', h₁', hdet, mul_comm (w _)]
      · linarith [hj'.1]
    · have hj' : dotForm q.1 q.1 ∈ Icc (D.gridLo q.2 1 (Local.vertexMap z 1 j))
          (D.gridHi q.2 1 (Local.vertexMap z 1 j)) := hj
      have hpos : 0 < dotForm q.1 q.1 := by
        rw [dotForm_apply] at hj' ⊢
        rcases h₁ j with e | e <;> rw [e] at hj' <;> simp [gridLo, gridHi] at hj' <;>
          nlinarith [mul_self_nonneg (q.1 0), mul_self_nonneg (q.1 1)]
      refine ⟨(w 1 / (2 * dotForm q.1 q.1)) • q.1, fun r' hr' ↦ ?_⟩
      obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
      rw [hd]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, map_smul, smul_eq_mul]
      field_simp

/-- **The surface over a face.** -/
def family (hz : Local.face z ∈ pairCorner) :
    StructuredFamily (fieldStructure labelType) (Bridge.toCanonGamma.obj d.1).card
      (fun r ↦ (d.2.unop r).len) a :=
  (D.isPlaced_patches hz).labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    (ContinuousMap.id _)

/-- **The surfaces have minima only.** -/
theorem hasCriticalPointsIn_family (hz : Local.face z ∈ pairCorner) :
    HasCriticalPointsIn CriticalData.IsMinimum (D.family hz) := by
  intro p ch hch hcrit
  have hp := D.isPlaced_patches hz
  obtain ⟨i, -⟩ := (hp.mem_total_family_iff (ContinuousMap.id _) p.1).1 p.2
  have hP := hp.isPatchOf_labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    (ContinuousMap.id _) i fun j ↦ (Sites.subsingleton_toList _).elim j i
  have hF : IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦
      dotForm q.1 q.1) univ :=
    (isSmoothAlongFibres_capPatches D.plane D.coords 0).comp_left
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _))
  obtain ⟨hvv, hdet⟩ := hP.extremum_criticalData (ε := (1 : ℝ))
    (F := fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ dotForm q.1 q.1) hF
    (fun q v hv ↦ by
      show 0 < 1 * fderiv ℝ (fderiv ℝ fun w ↦ dotForm w w) q.1 v v
      have hd : ∀ w : Fin 2 → ℝ, fderiv ℝ (fun w ↦ dotForm w w) w = (dotForm + dotForm.flip) w :=
        fun w ↦ ((dotForm.hasFDerivAt.clm_apply (hasFDerivAt_id w)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)).fderiv
      rw [funext hd, (dotForm + dotForm.flip).hasFDerivAt.fderiv]
      simpa [← two_mul] using Sites.dotForm_self_pos hv)
    (fun q _ ↦ rfl) hch hcrit
  exact (Sites.minimum_data.{0} _ hvv hdet).1.2 ⟨PUnit.unit, trivial⟩

/-- Data with the same values give the same surfaces. -/
theorem family_congr {D' : CornerData (Canon.TopologicalSimplex a.len)}
    (hz : Local.face z ∈ pairCorner) (hu : ∀ s, D.plane s = D'.plane s)
    (hc : ∀ s, D.tilt s = D'.tilt s) (hl : ∀ s, D.low s = D'.low s)
    (hh : ∀ s, D.high s = D'.high s) : D.family hz = D'.family hz := by
  have hg : D.grid = D'.grid := by
    simp only [grid, gridLo, gridHi, ContinuousMap.ext hl, ContinuousMap.ext hh]
  refine (D.isPlaced_patches hz).labelled_congr_point _ _ (D'.isPlaced_patches hz) _ _
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ w s ↦ ?_) (by rw [hg]) (fun i w s _ ↦ ?_)
    (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  · simp [hc, hg]
  · refine (point_discPatches D'.eq_zero 0 (w, s)).trans
      (Eq.trans ?_ (point_discPatches D.eq_zero 0 (w, s)).symm)
    rw [hu, hc]

/-- **The surfaces over faces of faces** are the images of those over the faces. -/
theorem reindex_family (hz : Local.face z ∈ pairCorner) (g : d ⟶ d') :
    (D.family hz).reindex (Bridge.toCanonGamma.map g.1).toFun
        (fun i ↦ (g.2.unop i).toOrderHom) (𝟙 a) =
      D.family (pairCorner.lower (Local.face_comp_le z g) hz) := by
  set hz' := pairCorner.lower (Local.face_comp_le z g) hz
  set φ := (Bridge.toCanonGamma.map g.1).toFun
  set θ := fun i ↦ (g.2.unop i).toOrderHom
  have hid : ∀ p : Point 2 a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p := fun p ↦
    Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hI : (faceGrid D.grid (z ≫ g)).grid (ContinuousMap.id _) =
      ((faceGrid D.grid z).grid (ContinuousMap.id _)).reindex θ (𝟙 a) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
      Canon.TopologicalSimplex.map_id]
    all_goals rfl
  refine (D.isPlaced_patches hz').eq_labelled (tag := fun _ _ ↦ 0) _ (ContinuousMap.id _) hI.symm
    (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · refine Iff.trans ?_ ((D.patches (z ≫ g)).mem_piece_iff (ContinuousMap.id _) _ p).symm
    show (timeParam p ∈ (((faceGrid D.grid z).grid (ContinuousMap.id _)).reindex θ (𝟙 a)).box ∧
      ∃ β', φ β' = some β ∧ (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
        (D.patches z).piece (ContinuousMap.id _) fun i ↦ (colour z).toList.get i = β') ↔ _
    rw [← hI, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ :=
        ((D.patches z).mem_piece_iff (ContinuousMap.id _) _ p).1 hp
      have hsome : colour (z ≫ g) = some β := by
        rw [Sites.colour_comp, (Sites.exists_get_toList_iff (colour z) β').1 ⟨i, hi⟩]
        exact hβ
      obtain ⟨i', hi'⟩ := (Sites.exists_get_toList_iff _ β).2 hsome
      refine ⟨i', u, hi', ⟨hu.1, ?_⟩, he⟩
      have := ((faceGrid D.grid (z ≫ g)).mem_box_grid (ContinuousMap.id _)).1 hbox
      rw [timeParam, ← he] at this
      exact this
    · rintro ⟨i', u, hi', hu, he⟩
      obtain ⟨β', hβ', hβ⟩ := Option.bind_eq_some_iff.1 ((Sites.colour_comp z g).symm.trans
        ((Sites.exists_get_toList_iff _ β).1 ⟨i', hi'⟩))
      obtain ⟨i, hi⟩ := (Sites.exists_get_toList_iff (colour z) β').2 hβ'
      refine ⟨((faceGrid D.grid (z ≫ g)).mem_box_grid (ContinuousMap.id _)).2 ?_, β', hβ,
        ((D.patches z).mem_piece_iff (ContinuousMap.id _) _ p).2
          ⟨i, u, hi, ⟨hu.1, (faceGrid D.grid z).span_reindex_subset θ _ hu.2⟩, he⟩⟩
      rw [timeParam, ← he]
      exact hu.2
  · obtain ⟨i₀, u₀, hu₀, he₀⟩ := ((D.isPlaced_patches hz).mem_total_family_iff (ContinuousMap.id _)
      (Opens.basePoint (D.family hz) φ θ (𝟙 a) p).1).1
      (Opens.basePoint (D.family hz) φ θ (𝟙 a) p).2
    refine ((D.isPlaced_patches hz).value_labelled (tag := fun _ _ ↦ 0)
      (fun _ ↦ continuousOn_const) (ContinuousMap.id _)
      (Opens.basePoint (D.family hz) φ θ (𝟙 a) p) hu₀ he₀).trans ?_
    have hb : (Opens.basePoint (D.family hz) φ θ (𝟙 a) p).1 = p.1 := hid p.1
    rw [hb] at hu₀ he₀ ⊢
    obtain rfl : u₀ = u := ((D.isPlaced_patches hz).inj (i := i₀) (i' := i₀) hu₀
      ⟨hu.1, (faceGrid D.grid z).span_reindex_subset θ _ hu.2⟩
      (LeftInverse.injective projLinear_inclLinear (he₀.trans he.symm) :)).2
    rfl

/-- The surfaces are natural in the simplex of data. -/
theorem family_comap (hz : Local.face z ∈ pairCorner) (f : b ⟶ a) :
    (D.comap (Canon.TopologicalSimplex.map f)).family hz =
      (D.family hz).reindex some (fun _ ↦ OrderHom.id) f := by
  refine Eq.trans ?_ ((D.isPlaced_patches hz).labelled_comp_map (tag := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (ContinuousMap.id _) f)
  refine ((D.comap (Canon.TopologicalSimplex.map f)).isPlaced_patches hz).labelled_congr_point _ _
    (D.isPlaced_patches hz) _ _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl
    (fun i w s _ ↦ ?_) (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  exact (point_discPatches (c := D.tilt) D.eq_zero 0 (w, _)).trans
    (point_discPatches (c := (D.comap (Canon.TopologicalSimplex.map f)).tilt)
      (D.comap (Canon.TopologicalSimplex.map f)).eq_zero 0 (w, s)).symm

end Family

section Maps

variable {P : Type} [TopologicalSpace P] (D : CornerData P) {K : SSet.{0}}
  (R : DimensionOne.SimplexReading K P)

/-- The map out of the corner along a simplicial set of data, among all labelled bordisms. -/
def cornerFold : (part pairCorner).toDiagram ⋙ tensorRight K ⟶ fieldBord labelType where
  app d :=
    { app := fun l ↦ ↾fun y ↦
        ((D.comap (R.read y.2)).family (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d)) (a := l.unop)
          y.1.2 :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_ ((D.comap (R.read y.2)).family_comap
          (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d)) y.1.2 f.unop)
        exact congrArg (fun E : CornerData (Canon.TopologicalSimplex l'.unop.len) ↦
          E.family (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d)) y.1.2)
          ((congrArg D.comap (R.read_map f y.2)).trans (D.comap_comap _ _).symm) }
  naturality d d' g := by
    ext l y
    refine Eq.trans ?_ (Opens.fieldBord_map_apply g _).symm
    exact ((D.comap (R.read y.2)).reindex_family (z := (y.1.1 : Index.mk 1 pairIndex ⟶ d))
      y.1.2 g).symm

/-- **The map out of the corner along a simplicial set of data**, into bordisms with minima. -/
def cornerHom : (part pairCorner).toDiagram ⋙ tensorRight K ⟶ minimumSub.toDiagram :=
  Local.Sub.lift (D.cornerFold R) minimumSub fun y ↦
    (D.comap (R.read y.2)).hasCriticalPointsIn_family y.1.2

/-- The point read everywhere. -/
def pointReading (p : P) : DimensionOne.SimplexReading (Δ[0] : SSet.{0}) P where
  read _ _ := ContinuousMap.const _ p
  read_map _ _ _ _ := rfl

/-- **The corner of a disc and a cut at a point.** -/
def cornerAt (p : P) : (part pairCorner).toDiagram ⟶ minimumSub.toDiagram :=
  Local.insertParam _ (Slices.pointVertex (op ⦋0⦌)) ≫ D.cornerHom (pointReading p)

/-- Its value on a face. -/
theorem cornerAt_app (p : P) {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((part pairCorner).toDiagram.obj d).obj l) :
    ((((D.cornerAt p).app d).app l y).1 : StructuredFamily (fieldStructure labelType) _ _ _) =
      (D.comap (ContinuousMap.const _ p)).family (z := (y.1 : Index.mk 1 pairIndex ⟶ d))
        (a := l.unop) y.2 :=
  rfl

/-- **The corner depends only on the data.** -/
theorem cornerAt_congr {Q : Type} [TopologicalSpace Q] {D' : CornerData Q} {p : P} {q : Q}
    (hu : D.plane p = D'.plane q) (hc : D.tilt p = D'.tilt q) (hl : D.low p = D'.low q)
    (hh : D.high p = D'.high q) : D.cornerAt p = D'.cornerAt q := by
  refine (cancel_mono minimumSub.ι).1 (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  exact family_congr _ (z := (y.1 : Index.mk 1 pairIndex ⟶ d)) y.2 (fun _ ↦ hu) (fun _ ↦ hc)
    (fun _ ↦ hl) fun _ ↦ hh

end Maps

end CornerData

end CobordismProgram.Oriented

end
