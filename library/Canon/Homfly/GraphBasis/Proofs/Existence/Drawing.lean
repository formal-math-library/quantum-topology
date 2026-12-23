/-
The drawing of the spine in the cube.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SpineGraph
import Canon.RibbonGraph.Monoidal

/-!
# The drawing of the spine

A diagonal affine map carries the box round the handlebody to the cube.  It turns the squares and
curves of the spine into a ribbon diagram with all framings in the fixed horizontal direction
against the second axis, whose free ends are on the top face above the marks.

## Main definitions

* `SkeinStructure.GraphBasis.toCube`: the affine map.
* `SkeinStructure.GraphBasis.spineTop`, `spineDiagram`: the drawing.

## Main results

* `SkeinStructure.GraphBasis.support_spineDiagram`: the drawing covers the image of the spine.
-/

open Set RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The half width of the box round the handlebody. -/
def halfSide : ℝ := 3 * G + 3

/-- The box round the handlebody has positive width. -/
theorem halfSide_pos : 0 < halfSide G := by unfold halfSide; positivity

/-- The linear part of the map to the cube. -/
def cubeScale (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 / (2 * halfSide G), p.2.1 / (2 * halfSide G), p.2.2 / (2 * sheetHeight G))

/-- The map of the box round the handlebody to the cube. -/
def toCube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeScale G p + (1 / 2, 1 / 2, 1 / 2)

/-- The map to the cube is injective. -/
theorem injective_toCube : Function.Injective (toCube G) := fun p q h => by
  have := halfSide_pos G
  have := sheetHeight_pos G
  have h' : cubeScale G p = cubeScale G q := add_right_cancel h
  simp only [cubeScale, Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  rw [div_left_inj' (by positivity)] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The map to the cube is smooth. -/
theorem contDiff_toCube : ContDiff ℝ ∞ (toCube G) := by
  unfold toCube cubeScale; fun_prop

/-- The inside of the box goes to the open cube. -/
theorem toCube_mem_openCube {p : ℝ × ℝ × ℝ} (h1 : |p.1| < halfSide G) (h2 : |p.2.1| < halfSide G)
    (h3 : |p.2.2| < sheetHeight G) : toCube G p ∈ openCube := by
  have key : ∀ {x r : ℝ}, |x| < r → x / (2 * r) + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun {x r} h => by
    have hr : 0 < r := (abs_nonneg x).trans_lt h
    rw [abs_lt] at h
    have e : x / (2 * r) + 1 / 2 = (x + r) / (2 * r) := by field_simp
    rw [e]
    exact ⟨div_pos (by linarith [h.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [h.2])⟩
  exact ⟨⟨key h1, key h2⟩, key h3⟩

/-- The top of the box goes to the top face. -/
theorem toCube_of_top {a y : ℝ} :
    toCube G (a, y, sheetHeight G) =
      (a / (2 * halfSide G) + 1 / 2, y / (2 * halfSide G) + 1 / 2, 1) := by
  have := sheetHeight_pos G
  simp only [toCube, cubeScale, Prod.mk_add_mk]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  field_simp
  norm_num

/-- The square at the vertex `i` in the cube. -/
def plaqueMap (i : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ := toCube G (squarePoint G n i q)

/-- The derivative of the square at the vertex `i` in the cube. -/
def plaqueDeriv (i : ℕ) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((boxSize G n / halfSide G) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((boxHeight G n * (if i ≤ n then 0 else 1) / halfSide G) •
      ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((boxHeight G n * (if i ≤ n then 1 else tilt G) / sheetHeight G) •
        ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The square at a vertex is affine. -/
theorem plaqueMap_eq (i : ℕ) (q : ℝ × ℝ) :
    plaqueMap G n i q = plaqueDeriv G n i q + plaqueMap G n i 0 := by
  have := halfSide_pos G
  have := sheetHeight_pos G
  unfold plaqueMap plaqueDeriv squarePoint ofBoxCoord toCube cubeScale
  split_ifs <;> simp <;> repeat' constructor
  all_goals
    field_simp
    ring

/-- The derivative of the square at a vertex. -/
theorem hasFDerivAt_plaqueMap (i : ℕ) (q : ℝ × ℝ) :
    HasFDerivAt (plaqueMap G n i) (plaqueDeriv G n i) q := by
  rw [funext (plaqueMap_eq G n i)]
  exact (plaqueDeriv G n i).hasFDerivAt.add_const _

/-- The derivative of the square in coordinates. -/
theorem plaqueDeriv_apply (i : ℕ) (v : ℝ × ℝ) :
    plaqueDeriv G n i v = (boxSize G n / halfSide G * v.1,
      boxHeight G n * (if i ≤ n then 0 else 1) / halfSide G * v.2,
      boxHeight G n * (if i ≤ n then 1 else tilt G) / sheetHeight G * v.2) :=
  rfl

/-- The squares rise from bottom to top. -/
theorem plaqueDeriv_snd_pos (i : ℕ) : 0 < (plaqueDeriv G n i (0, 1)).2.2 := by
  have := boxHeight_pos G n
  have := sheetHeight_pos G
  have := tilt_pos G
  rw [plaqueDeriv_apply]
  split_ifs <;> positivity

/-- The curve of an edge in the cube. -/
def strandMap (e : Edge G n) (s : ℝ) : ℝ × ℝ × ℝ := toCube G (edgeCurve G n e s)

/-- The curves in the cube are smooth. -/
theorem contDiff_strandMap (e : Edge G n) : ContDiff ℝ ∞ (strandMap G n e) :=
  (contDiff_toCube G).comp (contDiff_edgeCurve G n e)

/-- The velocity of a curve is not along the second axis. -/
theorem deriv_strandMap_ne (e : Edge G n) (s : ℝ) :
    (deriv (strandMap G n e) s).1 ≠ 0 ∨ (deriv (strandMap G n e) s).2.2 ≠ 0 := by
  have hd : HasDerivAt (strandMap G n e) (deriv (strandMap G n e) s) s :=
    ((contDiff_strandMap G n e).differentiable (by simp) s).hasDerivAt
  have hR := halfSide_pos G
  have h1 : ∀ {c k : ℝ}, (∀ t, (strandMap G n e t).1 = c + t * k) →
      k ≠ 0 → (deriv (strandMap G n e) s).1 ≠ 0 := fun {c k} hf hk => by
    have ha := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).comp_hasDerivAt s hd
    have hb : HasDerivAt (fun t => (strandMap G n e t).1) k s := by
      rw [funext hf]
      simpa using ((hasDerivAt_id s).mul_const k).const_add c
    rw [show (deriv (strandMap G n e) s).1 = k from ha.unique hb]
    exact hk
  rcases e with i | j | m
  · refine Or.inl (h1 (c := (node n i + boxSize G n / 4) / (2 * halfSide G) + 1 / 2)
      (k := archSpan G n i / (2 * halfSide G)) (fun t => ?_)
      (div_ne_zero (archSpan_pos G n i).ne' (by positivity)))
    simp only [strandMap, toCube, cubeScale, edgeCurve, railPoint, archAbscissa, Prod.fst_add]
    field_simp
    ring
  · refine Or.inl (h1 (c := (centre j - 7 / 5 + domeTrim G n) / (2 * halfSide G) + 1 / 2)
      (k := domeSpan G n / (2 * halfSide G)) (fun t => ?_)
      (div_ne_zero (domeSpan_pos G n).ne' (by positivity)))
    simp only [strandMap, toCube, cubeScale, edgeCurve, vaultPoint, domeAbscissa, Prod.fst_add]
    field_simp
    ring
  · refine Or.inr ?_
    have hk := sub_pos.2 (boxHeight_lt_sheetHeight G n)
    have ha := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp _
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).comp_hasDerivAt s hd
    have hb : HasDerivAt (fun t => (strandMap G n (.inr (.inr m)) t).2.2)
        ((sheetHeight G - boxHeight G n) / (2 * sheetHeight G)) s := by
      have := (((hasDerivAt_id s).mul_const (sheetHeight G - boxHeight G n)).const_add
        (boxHeight G n)).div_const (2 * sheetHeight G)
      simpa [strandMap, toCube, cubeScale, edgeCurve] using this.add_const (1 / 2 : ℝ)
    rw [show (deriv (strandMap G n (.inr (.inr m))) s).2.2 = _ from ha.unique hb]
    exact div_ne_zero hk.ne' (by have := sheetHeight_pos G; positivity)

/-- The framing of all curves. -/
def framingVector : ℝ × ℝ × ℝ := (0, -1, 0)

/-- The spine lies over the flat part. -/
theorem fst_snd_mem_flat {p : ℝ × ℝ × ℝ} (hp : p ∈ spineSet G n) :
    (p.1, p.2.1) ∈ Model.flat G := by
  rcases (mem_spineSet_iff G n).1 hp with hp | ⟨i, hi, hp⟩
  · rcases hp with ⟨hc, -⟩ | ⟨hf, -⟩
    · exact core_subset_flat G n hc
    · exact core_subset_flat G n (feet_subset_core G n hf)
  · exact (nodeBox_subset G n hi (nodeRectangle_subset_nodeBox G n i hp)).1

/-- The flat part lies in the box. -/
theorem abs_lt_halfSide {q : ℝ × ℝ} (hq : q ∈ Model.flat G) :
    |q.1| < halfSide G ∧ |q.2| < halfSide G := by
  have h := ((mem_flat_iff G).1 hq).1
  have hR := halfSide_pos G
  have hle : (3 * (G : ℝ) + 2) ^ 2 - 1 / 2 ≤ halfSide G ^ 2 := by
    simp only [halfSide]; nlinarith [Nat.cast_nonneg (α := ℝ) G]
  constructor <;>
    exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]) hR.le

/-- Off the marks the curves lie strictly between the faces. -/
theorem abs_snd_edgeCurve_lt {e : Edge G n} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : endNode e true = none → s ≠ 1) :
    |(edgeCurve G n e s).2.2| < sheetHeight G := by
  have hH := sheetHeight_pos G
  have hη := boxSize_pos G n
  rcases e with i | j | m
  · have ha := archAbscissa_mem G n (i := i) hs
    have hI : archAbscissa G n i s ∈ Icc (-(3 / 4)) (spineEnd G n) :=
      ⟨by linarith [ha.1, node_zero_le n i],
        by linarith [ha.2, (strictMono_node n).monotone (show (i : ℕ) + 1 ≤ lastNode G n from i.2)]⟩
    rw [edgeCurve_inl_eq G n i hs, railPoint_rise]
    exact (abs_height_le G n (rail_mem_core G n hI)).trans_lt (by linarith)
  · have hj : |domeAbscissa G n j s - centre j| ≤ 7 / 5 := by
      linarith [abs_domeAbscissa_le G n (j := j) hs, domeTrim_pos G n]
    rw [edgeCurve, vaultPoint_eq G n hj]
    exact (abs_height_le G n (Or.inr ⟨j, j.2, hj, rfl⟩)).trans_lt (by linarith)
  · have hlt : s < 1 := lt_of_le_of_ne hs.2 (h rfl)
    have hh := boxHeight_pos G n
    have hk := sub_pos.2 (boxHeight_lt_sheetHeight G n)
    show |boxHeight G n + s * (sheetHeight G - boxHeight G n)| < _
    rw [abs_of_nonneg (by positivity [hs.1])]
    linarith [mul_lt_mul_of_pos_right hlt hk]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (row : Fin n → C × Bool)

/-- The place of the mark `m` on the top face. -/
def markPosition (m : Fin n) : ℝ × ℝ :=
  (node n ((m : ℕ) + 1) / (2 * halfSide G) + 1 / 2, -(3 / 2) / (2 * halfSide G) + 1 / 2)

/-- The marks have distinct places on the top face. -/
theorem injective_markPosition : Function.Injective (markPosition G n) := fun m m' h => by
  have h1 : node n ((m : ℕ) + 1) / (2 * halfSide G) + 1 / 2 =
      node n ((m' : ℕ) + 1) / (2 * halfSide G) + 1 / 2 := congrArg Prod.fst h
  rw [add_left_inj, div_left_inj' (by have := halfSide_pos G; positivity)] at h1
  have := (strictMono_node n).injective h1
  exact Fin.ext (by omega)

/-- The top of the segment to a mark goes to the place of the mark. -/
theorem toCube_mark (m : Fin n) :
    toCube G (node n ((m : ℕ) + 1), -(3 / 2), sheetHeight G) =
      ((markPosition G n m).1, (markPosition G n m).2, 1) :=
  toCube_of_top G

/-- The points of the top face of the cube on the drawing. -/
def spineTop : Boundary C where
  pts := range fun m => (markPosition G n m, (0, -1), (row m).1, (row m).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨h1, h2⟩ := abs_lt_halfSide G (core_subset_flat G n (foot_mem_core G n m))
    obtain ⟨⟨hx, hy⟩, -⟩ := toCube_mem_openCube G (p := ((foot n m).1, (foot n m).2, 0)) h1 h2
      (by simpa using sheetHeight_pos G)
    exact ⟨hx, hy⟩
  framing_ne_zero := by rintro _ ⟨m, rfl⟩; simp
  position_injective := by
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ h
    rw [injective_markPosition G n h]

/-- The segment to a mark ends at its place. -/
theorem strandMap_mark_eq (m : Fin n) :
    strandMap G n (.inr (.inr m)) 1 =
      ((markPosition G n m).1, (markPosition G n m).2, 1) := by
  rw [← toCube_mark]
  simp [strandMap, edgeCurve]

/-- The framing is on the front of the squares. -/
theorem det3_plaqueDeriv (i : ℕ) :
    0 < det3 (plaqueDeriv G n i (1, 0)) (plaqueDeriv G n i (0, 1)) framingVector := by
  have h := plaqueDeriv_snd_pos G n i
  rw [plaqueDeriv_apply] at h
  simp only [mul_one] at h
  simp only [det3, framingVector, plaqueDeriv_apply]
  refine (mul_pos (div_pos (boxSize_pos G n) (halfSide_pos G)) h).trans_eq ?_
  ring

variable [Limits.HasZeroMorphisms C]

/-- **The drawing of the spine.** -/
def spineDiagram : Diagram (Boundary.empty : Boundary C) (spineTop G n row) where
  graph := spineGraph G n row
  colouring := spineColouring G n row
  strand r := strandMap G n ((edgeEquiv G n).symm r)
  framing _ _ := framingVector
  plaque c := plaqueMap G n c
  boundary_covered top a ha := by
    cases top
    · exact absurd ha (Set.notMem_empty a)
    obtain ⟨m, rfl⟩ := ha
    refine ⟨(edgeEquiv G n (.inr (.inr m)), true),
      (isFree_spineGraph_iff G n row).2 ⟨m, Equiv.symm_apply_apply _ _, rfl⟩, ?_⟩
    show strandMap G n ((edgeEquiv G n).symm (edgeEquiv G n _)) 1 = _
    rw [Equiv.symm_apply_apply, strandMap_mark_eq]
    rfl
  plaque_upward c q _ := by
    rw [(hasFDerivAt_plaqueMap G n c q).fderiv]
    exact plaqueDeriv_snd_pos G n c
  strand_contDiff r := contDiff_strandMap G n _
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := by
    rw [funext (plaqueMap_eq G n c)]
    fun_prop
  framing_independent r s _ := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hxy
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hxy
    simp only [framingVector, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_zero, add_zero] at h1 h2 h3
    have hx : x = 0 := (deriv_strandMap_ne G n ((edgeEquiv G n).symm r) s).elim
      (fun h => (mul_eq_zero.1 h1).resolve_right h) fun h => (mul_eq_zero.1 h3).resolve_right h
    exact ⟨hx, by simpa [hx] using h2⟩
  plaque_immersion c q _ := by
    rw [(hasFDerivAt_plaqueMap G n c q).fderiv]
    intro v w h
    have h' := plaqueDeriv_snd_pos G n c
    rw [plaqueDeriv_apply, plaqueDeriv_apply, Prod.ext_iff, Prod.ext_iff] at h
    rw [plaqueDeriv_apply, mul_one] at h'
    exact Prod.ext (mul_left_cancel₀ (div_pos (boxSize_pos G n) (halfSide_pos G)).ne' h.1)
      (mul_left_cancel₀ h'.ne' (by simpa using h.2.2))
  annular_periodic r hr := Bool.noConfusion hr
  strand_injective r r' s s' hs hs' h :=
    have h' := edgeCurve_inj G n hs hs' (injective_toCube G h)
    ⟨(edgeEquiv G n).symm.injective h'.1, Or.inl h'.2⟩
  plaque_injective c c' q q' hq hq' h := by
    have h' := injective_toCube G h
    have hmem : ∀ {i : ℕ} {x}, x ∈ unitSquare →
        squarePoint G n i x ∈ nodeBox G n i := fun {i x} hx =>
      nodeRectangle_subset_nodeBox G n i (nodeRectangle_eq G n i ▸ mem_image_of_mem _ hx)
    obtain rfl : c = c' := Fin.ext (eq_of_mem_nodeBoxes G n (h' ▸ hmem hq) (hmem hq'))
    refine ⟨rfl, ?_⟩
    have e := congrArg (boxCoord G n c) h'
    rw [boxCoord_squarePoint, boxCoord_squarePoint, Prod.mk.injEq, Prod.mk.injEq,
      mul_right_inj' (boxSize_pos G n).ne', mul_right_inj' (boxHeight_pos G n).ne'] at e
    exact Prod.ext (by linarith [e.1]) (by linarith [e.2.1])
  strand_plaque r c s q hs hq h := by
    have h' := injective_toCube G h
    obtain ⟨b, hb, hsb, hy⟩ := edgeCurve_mem_rectangle G n hs (i := (c : ℕ))
      (h' ▸ nodeRectangle_eq G n c ▸ mem_image_of_mem _ hq)
    rw [h', boxCoord_squarePoint] at hy
    refine ⟨b, true, (mem_legs_spineGraph_iff G n row).2 ⟨rfl, hb⟩, hsb, ?_⟩
    have := mul_left_cancel₀ (boxHeight_pos G n).ne' (hy.trans (mul_one _).symm)
    simp only [level, if_true]
    linarith
  legs_attached c top := by
    cases top
    · exact ⟨[], List.sortedLT_iff_pairwise.2 .nil, by simp, List.Forall₂.nil⟩
    refine ⟨(vertexEnds G n c).map fun x => endPos x.1 x.2,
      List.sortedLT_iff_pairwise.2 (pairwise_vertexEnds G n c), ?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact endPos_mem G n y.1 y.2
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 ?_))
    rintro ⟨e, b⟩ hx
    have hi : endNode e b = some (c : ℕ) := (mem_vertexEnds_iff G n).1 hx
    show IsLegAt (strandMap G n ((edgeEquiv G n).symm (edgeEquiv G n e))) _ _ b true (endPos e b)
    rw [Equiv.symm_apply_apply]
    obtain ⟨w, hw, hev⟩ := edgeCurve_near_end G n hi
    have hend : strandMap G n e (level b) = plaqueMap G n c (endPos e b, level true) := by
      rw [strandMap, plaqueMap, edgeCurve_end G n hi]; rfl
    have hderiv : deriv (strandMap G n e) (level b) = plaqueDeriv G n c w := by
      have hev' : strandMap G n e =ᶠ[𝓝 (level b)]
          fun s => plaqueMap G n c ((endPos e b, 1) + (s - level b) • w) := by
        filter_upwards [hev] with s hs
        rw [strandMap, hs]
        rfl
      rw [hev'.deriv_eq]
      have hline : HasDerivAt (fun s : ℝ => (endPos e b, (1 : ℝ)) + (s - level b) • w) w
          (level b) := by
        simpa using (((hasDerivAt_id (level b)).sub_const (level b)).smul_const w).const_add
          (endPos e b, (1 : ℝ))
      exact ((hasFDerivAt_plaqueMap G n c _).comp_hasDerivAt _ hline).deriv
    refine ⟨hend, ⟨-outward b * w.1, -outward b * w.2, hw, ?_⟩, ?_⟩
    · rw [hderiv, (hasFDerivAt_plaqueMap G n c _).fderiv, ← map_smul, ← map_smul, ← map_smul,
        ← map_add]
      congr 1
      cases b <;> simp [outward, Prod.ext_iff]
    · rw [(hasFDerivAt_plaqueMap G n c _).fderiv]
      exact det3_plaqueDeriv G n c
  strand_mem_openCube r s hs h := by
    have hp : edgeCurve G n ((edgeEquiv G n).symm r) s ∈ spineSet G n :=
      (mem_spineSet_iff G n).2 (Or.inl (edgeCurve_mem_liftedCore G n _ hs))
    obtain ⟨h1, h2⟩ := abs_lt_halfSide G (fst_snd_mem_flat G n hp)
    refine toCube_mem_openCube G h1 h2 (abs_snd_edgeCurve_lt G n hs fun he => ?_)
    refine h true ((isFree_spineGraph_iff G n row).2 ?_)
    rcases hr : (edgeEquiv G n).symm r with k | j | m <;> rw [hr] at he <;>
      simp [endNode] at he ⊢
  plaque_mem_openCube c q hq := by
    have hp : squarePoint G n c q ∈ nodeBox G n c :=
      nodeRectangle_subset_nodeBox G n c (nodeRectangle_eq G n c ▸ mem_image_of_mem _ hq)
    obtain ⟨hf, hz⟩ := nodeBox_subset G n (Nat.lt_succ_iff.1 c.2) hp
    obtain ⟨h1, h2⟩ := abs_lt_halfSide G hf
    exact toCube_mem_openCube G h1 h2 hz
  free_end b hb := by
    obtain ⟨m, hm, hb2⟩ := (isFree_spineGraph_iff G n row).1 hb
    refine ⟨true, (markPosition G n m, (0, -1), (row m).1, (row m).2), ⟨m, rfl⟩, ?_, ?_,
      ?_, rfl, ?_⟩
    · show edgeColour G n row ((edgeEquiv G n).symm b.1) = _
      rw [hm]; rfl
    · show (row m).2 = ((b.2 == edgeDir G n row ((edgeEquiv G n).symm b.1)) == true)
      rw [hm, hb2]
      simp [edgeDir]
    · show strandMap G n ((edgeEquiv G n).symm b.1) (level b.2) = _
      rw [hm, hb2]
      exact strandMap_mark_eq G n m
    · refine Filter.Eventually.of_forall fun s => ⟨?_, ?_, rfl⟩
      all_goals
        show _ = _
        rw [show (edgeEquiv G n).symm b.1 = _ from hm]
        simp [strandMap, edgeCurve, toCube, cubeScale, markPosition]

/-- **The drawing covers exactly the image of the spine.** -/
theorem support_spineDiagram :
    (spineDiagram G n row).support = toCube G '' spineSet G n := by
  rw [spineSet_eq, image_union, image_iUnion, image_iUnion]
  simp only [← image_comp]
  refine congrArg₂ (· ∪ ·) ?_ rfl
  exact ((edgeEquiv G n).symm.surjective.iUnion_comp
    fun e => (toCube G ∘ edgeCurve G n e) '' Icc 0 1)

end SkeinStructure.GraphBasis

end
