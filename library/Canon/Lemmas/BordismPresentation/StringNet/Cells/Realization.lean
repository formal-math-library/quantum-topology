/-
The surface of a combinatorial map and the surface on which it is drawn.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides
import Canon.Lemmas.CombinatorialMap.Realization.Sides

/-!
# Cell decompositions and the surface of their combinatorial map

A surface with a cell decomposition is homeomorphic to the surface glued from the triangles of the
combinatorial map of the decomposition, and the closed faces go to the closed polygons.

## Main definitions and results

* `BordismPresentation.StringNet.CellDecomposition.homeomorph`: the homeomorphism.
* `BordismPresentation.StringNet.CellDecomposition.image_closedFace`: the image of a closed face.
-/

open Set BordismPresentation.StringNet Function CombinatorialMapB
open scoped Manifold

universe s t

namespace BordismPresentation.StringNets

/-! ### The square as a cone over its rim -/

theorem norm_rim_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖rim t‖ ≤ 2 := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := rim_mem ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg h1, abs_of_nonneg h3]
  exact (add_le_add h2 h4).trans (by norm_num)

theorem centre_mem : RimLoop.centre ∈ openUnitSquare := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [RimLoop.centre]

/-- The points on the way from a point of the square to the centre are inside. -/
theorem combo_centre_mem {w : ℂ} (hw : w ∈ unitSquare) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    (1 - r) • w + r • RimLoop.centre ∈ openUnitSquare := by
  obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hw
  have h6 := mul_nonneg (sub_nonneg.2 h1) h2
  have h7 := mul_nonneg (sub_nonneg.2 h1) h4
  have h8 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)
  have h9 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h5)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [RimLoop.centre] <;> nlinarith

/-- Polar coordinates of the square. -/
theorem eq_of_combo_centre {w w' : ℂ} (hw : w ∈ unitSquare \ openUnitSquare)
    (hw' : w' ∈ unitSquare \ openUnitSquare) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1)
    (h : (1 - r) • w + r • RimLoop.centre = (1 - r') • w' + r' • RimLoop.centre) :
    r = r' ∧ (r ≠ 1 → w = w') := by
  have key : ∀ {w w' : ℂ} {r r' : ℝ}, w ∉ openUnitSquare → w' ∈ unitSquare → r' ≤ 1 →
      (1 - r) • w + r • RimLoop.centre = (1 - r') • w' + r' • RimLoop.centre → r' ≤ r := by
    intro w w' r r' hw hw' hr' h
    by_contra! hlt
    have h1 : 0 < 1 - r := by linarith
    refine hw ?_
    have h2 : w = (1 - (r' - r) / (1 - r)) • w' + ((r' - r) / (1 - r)) • RimLoop.centre := by
      have h3 : (1 - r) • w = (1 - r') • w' + (r' - r) • RimLoop.centre := by
        rw [sub_smul r' r, ← add_sub_assoc, ← h, add_sub_cancel_right]
      rw [eq_comm, ← inv_smul_smul₀ h1.ne' w, h3, smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp
      ring
    rw [h2]
    exact combo_centre_mem hw' (div_pos (by linarith) h1) ((div_le_one h1).2 (by linarith))
  have h1 : r = r' := le_antisymm (key hw'.2 hw.1 hr.2 h.symm) (key hw.2 hw'.1 hr'.2 h)
  subst h1
  exact ⟨rfl, fun hr1 => smul_right_injective ℂ (sub_ne_zero.2 hr1.symm) (add_right_cancel h)⟩

/-- Every point of the square is on the way from a point of its boundary to the centre. -/
theorem exists_combo_centre {z : ℂ} (hz : z ∈ unitSquare) :
    ∃ w ∈ unitSquare \ openUnitSquare, ∃ r ∈ Icc (0 : ℝ) 1,
      (1 - r) • w + r • RimLoop.centre = z := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hz
  set a := 2 * z.re - 1 with ha
  set b := 2 * z.im - 1 with hb
  set m := max |a| |b| with hm
  have hm0 : 0 ≤ m := (abs_nonneg a).trans (le_max_left _ _)
  have hm1 : m ≤ 1 := max_le (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  rcases hm0.eq_or_lt with h | h
  · have ha0 : a = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans h.ge)
    have hb0 : b = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans h.ge)
    refine ⟨rim 0, rim_mem ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    apply Complex.ext <;> simp [RimLoop.centre] <;> linarith
  · have hab (c : ℝ) (hc : |c| ≤ m) : c / m ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos h]
      exact (div_le_one h).2 hc
    have hlt (c : ℝ) (hc : (1 + c / m) / 2 ∈ Ioo (0 : ℝ) 1) : |c| < m := by
      have := abs_lt.2 (⟨by linarith [hc.1], by linarith [hc.2]⟩ : -1 < c / m ∧ c / m < 1)
      rwa [abs_div, abs_of_pos h, div_lt_one h] at this
    have hmem (c : ℝ) (hc : |c| ≤ m) : (1 + c / m) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hab c hc).1], by linarith [(hab c hc).2]⟩
    refine ⟨⟨(1 + a / m) / 2, (1 + b / m) / 2⟩,
      ⟨⟨hmem a (le_max_left _ _), hmem b (le_max_right _ _)⟩, fun h8 =>
        (max_lt (hlt a h8.1) (hlt b h8.2)).ne hm⟩, 1 - m, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [RimLoop.centre] <;> field_simp <;> linarith

/-! ### The rim of a polygon -/

section Time

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (base : {b : F → D // ∀ f, M.face (b f) = f})

open Classical in
/-- The time at which the rim of the polygon on the left of the dart `d` has run along the part `u`
of the side `d`. -/
noncomputable def sideTime (d : D) (u : ℝ) : ℝ :=
  ((_root_.StringNet.walk M (base.1 (M.face d))).idxOf d + u) /
    (_root_.StringNet.walk M (base.1 (M.face d))).length

variable {base}

/-- The number of a side. -/
theorem exists_side_eq {d : D} {f : F} (h : M.face d = f) :
    ∃ j : Fin (_root_.StringNet.walk M (base.1 f)).length,
      (_root_.StringNet.walk M (base.1 f)).get j = d ∧
        ∀ u, sideTime base d u = (j + u) / (_root_.StringNet.walk M (base.1 f)).length := by
  classical
  subst h
  have h : d ∈ _root_.StringNet.walk M (base.1 (M.face d)) :=
    (_root_.StringNet.mem_walk_base_iff M base.2 _ d).2 rfl
  exact ⟨⟨_, List.idxOf_lt_length_iff.2 h⟩, List.idxOf_get _, fun u => rfl⟩

theorem continuous_sideTime (d : D) : Continuous (sideTime base d) :=
  (continuous_const.add continuous_id).div_const _

theorem sideTime_mem (d : D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sideTime base d u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, -, hj⟩ := exists_side_eq (base := base) (d := d) rfl
  exact hj u ▸ side_time_mem j hu

/-- The rim of a polygon is injective up to its end. -/
theorem eq_of_rim_sideTime {d e : D} (he : M.face d = M.face e) {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (h : rim (sideTime base d u) = rim (sideTime base e u')) :
    d = e ∧ u = u' := by
  obtain ⟨i, hi, hiu⟩ := exists_side_eq (base := base) he
  obtain ⟨j, hj, hju⟩ := exists_side_eq (base := base) (d := e) rfl
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face e))).length := by
    exact_mod_cast length_walk_pos (base := base) (M.face e)
  have hmem (k : Fin (_root_.StringNet.walk M (base.1 (M.face e))).length) {v : ℝ}
      (hv : v ∈ Ico (0 : ℝ) 1) :
      (k + v) / (_root_.StringNet.walk M (base.1 (M.face e))).length ∈ Ico (0 : ℝ) 1 := by
    have hk : (k : ℝ) + 1 ≤ (_root_.StringNet.walk M (base.1 (M.face e))).length := by
      exact_mod_cast k.2
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hv.1) hn.le,
      (div_lt_one hn).2 (by linarith [hv.2])⟩
  rw [hiu, hju] at h
  have h1 := (div_left_inj' hn.ne').1 (rim_injOn (hmem i hu) (hmem j hu') h)
  have h2 : i = j := Fin.ext (by
    have h3 : (i : ℝ) < j + 1 := by linarith [hu.1, hu'.2]
    have h4 : (j : ℝ) < i + 1 := by linarith [hu.2, hu'.1]
    norm_cast at h3 h4
    omega)
  subst h2
  exact ⟨hi.symm.trans hj, add_left_cancel h1⟩

theorem face_next (d : D) : M.face ((M.rot⁻¹ * M.flip) d) = M.face d :=
  (M.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- The next side of a polygon begins where a side ends. -/
theorem rim_sideTime_one (d : D) :
    rim (sideTime base d 1) = rim (sideTime base ((M.rot⁻¹ * M.flip) d) 0) := by
  obtain ⟨j, hj, hju⟩ := exists_side_eq (base := base) (d := d) rfl
  obtain ⟨i, hi, hiu⟩ := exists_side_eq (base := base) (face_next d)
  have hn := length_walk_pos (base := base) (M.face d)
  have hn' : ((_root_.StringNet.walk M (base.1 (M.face d))).length : ℝ) ≠ 0 := by
    exact_mod_cast hn.ne'
  have hget (k : Fin (_root_.StringNet.walk M (base.1 (M.face d))).length) :
      (_root_.StringNet.walk M (base.1 (M.face d))).get k =
        (M.rot⁻¹ * M.flip)^[k.1] (base.1 (M.face d)) :=
    List.getElem_iterate ..
  rw [hju, hiu]
  rcases (Nat.succ_le_of_lt j.2).lt_or_eq with h | h
  · have h1 : i = ⟨j + 1, h⟩ := side_injective (M.face d) (by
      rw [hi, hget, iterate_succ_apply', ← hget, hj])
    rw [h1]
    simp
  · have h1 : i = ⟨0, hn⟩ := side_injective (M.face d) (by
      have h2 : Nat.succ j.1 = minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (M.face d)) :=
        h.trans (List.length_iterate ..)
      refine hi.trans ((congrArg _ (hj.symm.trans (hget j))).trans ?_)
      rw [hget, iterate_zero_apply, ← iterate_succ_apply' (⇑(M.rot⁻¹ * M.flip)), h2,
        iterate_minimalPeriod])
    have h3 : ((j : ℝ) + 1) = (_root_.StringNet.walk M (base.1 (M.face d))).length := by
      exact_mod_cast h
    rw [h1, h3, div_self hn', RimLoop.rim_one]
    simp [RimLoop.rim_zero]

theorem cone_mem_unitSquare (d : D) {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) • rim (sideTime base d u) + r • RimLoop.centre ∈ unitSquare :=
  isPiece_unitSquare.convex (rim_mem (sideTime_mem d hu)).1
    ⟨Ioo_subset_Icc_self centre_mem.1, Ioo_subset_Icc_self centre_mem.2⟩ (sub_nonneg.2 hr.2) hr.1
    (sub_add_cancel _ _)

end Time

/-- The product of a function with a bounded one is continuous if the second factor is continuous
where the first does not vanish. -/
theorem continuous_smul_of_bounded {X : Type*} [TopologicalSpace X] {a : X → ℝ} {b : X → ℂ} {C : ℝ}
    (ha : Continuous a) (hb : ∀ x, a x ≠ 0 → ContinuousAt b x) (hC : ∀ x, ‖b x‖ ≤ C) :
    Continuous fun x => a x • b x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : a x = 0
  · rw [ContinuousAt, hx, zero_smul]
    refine squeeze_zero_norm (a := fun y => ‖a y‖ * C) (fun y => ?_) ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
    · simpa [hx] using (ha.norm.mul_const C).tendsto x
  · exact ha.continuousAt.smul (hb x hx)

end BordismPresentation.StringNets

namespace BordismPresentation.StringNet.CellDecomposition

open BordismPresentation.StringNets

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)

/-- The point of the polygon on the left of `d` on the segment from the part `u` of the side `d` to
the centre, at the part `r`. -/
noncomputable def cone (d : D) (u r : ℝ) : S :=
  Δ.cell (M.face d) ((1 - r) • rim (sideTime base d u) + r • RimLoop.centre)

theorem cone_zero (d : D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Δ.cone d u 0 = Δ.arc d u := by
  obtain ⟨j, hj, hju⟩ := exists_side_eq (base := base) (d := d) rfl
  rw [cone, sub_zero, one_smul, zero_smul, add_zero, hju, Δ.cell_rim _ j u hu, hj]

theorem cone_one (d : D) (u : ℝ) : Δ.cone d u 1 = Δ.cell (M.face d) RimLoop.centre := by
  rw [cone, sub_self, zero_smul, zero_add, one_smul]

theorem cone_next (d : D) (r : ℝ) : Δ.cone ((M.rot⁻¹ * M.flip) d) 0 r = Δ.cone d 1 r := by
  rw [cone, cone, face_next, rim_sideTime_one]

/-- The point of the surface at a point of a triangle of the combinatorial map. -/
noncomputable def flagPoint (x : D × Bool) (t : stdSimplex ℝ (Fin 3)) : S :=
  Δ.cone (sideDart M x) (sidePart x t) (t.1 2)

theorem flagPoint_flagChange (i : Fin 3) (x : D × Bool) (t : stdSimplex ℝ (Fin 3))
    (h : t.1 i = 0) : Δ.flagPoint (M.flagChange i x) t = Δ.flagPoint x t := by
  have key : ∀ i d, t.1 i = 0 → Δ.flagPoint (M.flagChange i (d, true)) t =
      Δ.flagPoint (d, true) t := by
    clear h i
    intro i d h
    have hsum := coord_add t
    have hmem := edgePart_mem t
    fin_cases i
    · change t.1 0 = 0 at h
      change Δ.cone (M.flip (M.flip d)) (1 - edgePart t) _ = Δ.cone d (edgePart t) _
      rw [M.flip_flip]
      by_cases h1 : t.1 1 = 0
      · rw [show t.1 2 = 1 by linarith, cone_one, cone_one]
      · rw [show edgePart t = 1 / 2 by rw [edgePart, h, zero_add]; field_simp]
        norm_num
    · change t.1 1 = 0 at h
      change Δ.cone (M.flip (M.rot d)) (1 - edgePart t) _ = Δ.cone d (edgePart t) _
      rw [show edgePart t = 0 by rw [edgePart, h, zero_div], sub_zero, ← cone_next]
      simp [M.flip_flip]
    · change t.1 2 = 0 at h
      change Δ.cone (M.flip d) (1 - edgePart t) _ = Δ.cone d (edgePart t) _
      rw [h, cone_zero Δ _ ⟨by linarith [hmem.2], by linarith [hmem.1]⟩,
        cone_zero Δ _ ⟨hmem.1, by linarith [hmem.2]⟩,
        Δ.arc_flip d _ ⟨by linarith [hmem.2], by linarith [hmem.1]⟩, sub_sub_cancel]
  obtain ⟨d, _ | _⟩ := x
  · obtain ⟨e, he⟩ : ∃ e, M.flagChange i (d, false) = (e, true) :=
      ⟨_, Prod.ext rfl (snd_flagChange i (d, false))⟩
    rw [he, ← key i e h, ← he, flagChange_flagChange]
  · exact key i d h

theorem continuous_flagPoint (x : D × Bool) : Continuous (Δ.flagPoint x) := by
  have hi (i : Fin 3) : Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have hc (t : stdSimplex ℝ (Fin 3)) (ht : 1 - t.1 2 ≠ 0) : ContinuousAt edgePart t :=
    (hi 1).continuousAt.div (continuous_const.mul ((hi 0).add (hi 1))).continuousAt
      (mul_ne_zero two_ne_zero (by rwa [coord_add]))
  have hs (t : stdSimplex ℝ (Fin 3)) (ht : 1 - t.1 2 ≠ 0) : ContinuousAt (sidePart x) t := by
    obtain ⟨d, _ | _⟩ := x
    · exact continuousAt_const.sub (hc t ht)
    · exact hc t ht
  refine (continuousOn_cell Δ _).comp_continuous ?_ fun t =>
    cone_mem_unitSquare _ (sidePart_mem x t) (coord_two_mem t)
  exact (continuous_smul_of_bounded (continuous_const.sub (hi 2))
    (fun t ht => (continuous_rim.comp (continuous_sideTime _)).continuousAt.comp (hs t ht))
    fun t => norm_rim_le (sideTime_mem _ (sidePart_mem x t))).add ((hi 2).smul continuous_const)

/-- The triangles of a face cover its polygon. -/
theorem exists_flagPoint_eq (f : F) {z : ℂ} (hz : z ∈ unitSquare) :
    ∃ x t, M.flagFace x = f ∧ Δ.flagPoint x t = Δ.cell f z := by
  obtain ⟨w, hw, r, hr, rfl⟩ := exists_combo_centre hz
  obtain ⟨τ, hτ, rfl⟩ := exists_rim_eq hw
  obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) hτ
  obtain ⟨i, hi, hiu⟩ := exists_side_eq (face_side f j)
  obtain rfl : i = j := side_injective f hi
  obtain ⟨x, t, hx, ht, htu⟩ := exists_sidePart_eq M
    ((_root_.StringNet.walk M (base.1 f)).get i) (Ico_subset_Icc_self hu) hr
  refine ⟨x, t, by rw [← face_sideDart, hx, face_side], ?_⟩
  rw [flagPoint, hx, ht, cone, face_side]
  by_cases hr1 : r = 1
  · subst hr1
    simp
  · rw [htu hr1, hiu]

/-- The map of the surface of the combinatorial map to the surface on which it is drawn. -/
noncomputable def realizationMap : M.Realization → S :=
  FlagSpace.desc Δ.flagPoint Δ.flagPoint_flagChange

theorem continuous_realizationMap : Continuous Δ.realizationMap :=
  FlagSpace.continuous_desc _ Δ.continuous_flagPoint

theorem realizationMap_surjective : Surjective Δ.realizationMap := fun s => by
  obtain ⟨f, z, hz, rfl⟩ := exists_cell_eq Δ s
  obtain ⟨x, t, -, h⟩ := Δ.exists_flagPoint_eq f hz
  exact ⟨FlagSpace.mk _ x t, h⟩

theorem realizationMap_injective : Injective Δ.realizationMap := by
  intro p q h
  obtain ⟨x, t, rfl, hx⟩ := exists_mk_sidePart_lt p
  obtain ⟨y, t', rfl, hy⟩ := exists_mk_sidePart_lt q
  have h : Δ.cone (sideDart M x) (sidePart x t) (t.1 2) =
    Δ.cone (sideDart M y) (sidePart y t') (t'.1 2) := h
  have hu : sidePart x t ∈ Ico (0 : ℝ) 1 := ⟨(sidePart_mem x t).1, hx⟩
  have hu' : sidePart y t' ∈ Ico (0 : ℝ) 1 := ⟨(sidePart_mem y t').1, hy⟩
  have hopen (x : D × Bool) (t : stdSimplex ℝ (Fin 3)) (h : 0 < t.1 2) :
      (1 - t.1 2) • rim (sideTime base (sideDart M x) (sidePart x t)) + t.1 2 • RimLoop.centre ∈
        openUnitSquare :=
    combo_centre_mem (rim_mem (sideTime_mem _ (sidePart_mem x t))).1 h (coord_two_mem t).2
  have hskel (x y : D × Bool) (t t' : stdSimplex ℝ (Fin 3)) (h : t.1 2 = 0) (h' : 0 < t'.1 2) :
      Δ.cone (sideDart M x) (sidePart x t) (t.1 2) ≠
        Δ.cone (sideDart M y) (sidePart y t') (t'.1 2) := fun he => by
    refine Δ.cell_notMem (M.face (sideDart M y)) _ (hopen y t' h')
      (.inr (mem_iUnion.2 ⟨sideDart M x, sidePart x t, sidePart_mem x t, ?_⟩))
    rw [← cone_zero Δ _ (sidePart_mem x t), ← h]
    exact he
  rcases (t.2.1 2).eq_or_lt with h2 | h2 <;> rcases (t'.2.1 2).eq_or_lt with h2' | h2'
  · -- both points lie on edges
    rw [← h2, ← h2', cone_zero Δ _ (sidePart_mem x t), cone_zero Δ _ (sidePart_mem y t')] at h
    have h1 : t.1 2 ≠ 1 := by rw [← h2]; exact zero_ne_one
    rcases hu.1.eq_or_lt with hu0 | hu0 <;> rcases hu'.1.eq_or_lt with hu0' | hu0'
    · rw [← hu0, ← hu0', Δ.arc_zero, Δ.arc_zero] at h
      exact mk_eq_of_vert (Δ.point_injective h) hu0.symm hu0'.symm h2.symm h2'.symm
    · rw [← hu0, Δ.arc_zero] at h
      exact (Δ.arc_notMem _ _ ⟨hu0', hu'.2⟩ ⟨_, h⟩).elim
    · rw [← hu0', Δ.arc_zero] at h
      exact (Δ.arc_notMem _ _ ⟨hu0, hu.2⟩ ⟨_, h.symm⟩).elim
    · have he : M.edge (sideDart M x) = M.edge (sideDart M y) := by
        by_contra he
        exact Δ.arc_disjoint _ _ he _ ⟨hu0, hu.2⟩ _ ⟨hu0', hu'.2⟩ h
      rcases (M.edge_eq_iff _ _).1 he with h3 | h3
      · rw [h3] at h
        exact mk_eq_of_sidePart h3.symm (Δ.arc_injOn _ ⟨hu0, hu.2⟩ ⟨hu0', hu'.2⟩ h)
          (h2.symm.trans h2') h1
      · rw [h3, Δ.arc_flip _ _ (sidePart_mem y t')] at h
        have h4 := Δ.arc_injOn _ ⟨hu0, hu.2⟩ ⟨by linarith [hu'.2], by linarith⟩ h
        obtain ⟨z, hz, hzd, hzu⟩ := exists_mk_flip x h2.symm
        rw [← hz]
        exact mk_eq_of_sidePart (hzd.trans h3.symm) (by rw [hzu, h4, sub_sub_cancel])
          (h2.symm.trans h2') h1
  · exact (hskel x y t t' h2.symm h2' h).elim
  · exact (hskel y x t' t h2'.symm h2 h.symm).elim
  · -- both points lie inside faces
    have hf : M.face (sideDart M x) = M.face (sideDart M y) := by
      by_contra hf
      exact Δ.cell_disjoint _ _ hf _ (hopen x t h2) _ (hopen y t' h2') h
    rw [cone, cone, hf] at h
    obtain ⟨h4, h5⟩ := eq_of_combo_centre (rim_mem (sideTime_mem _ (sidePart_mem x t)))
      (rim_mem (sideTime_mem _ (sidePart_mem y t'))) (coord_two_mem t) (coord_two_mem t')
      (Δ.cell_injOn _ (hopen x t h2) (hopen y t' h2') h)
    by_cases h1 : t.1 2 = 1
    · exact mk_eq_of_face (by rw [← face_sideDart, ← face_sideDart, hf]) h1 (h4.symm.trans h1)
    · obtain ⟨h6, h7⟩ := eq_of_rim_sideTime hf hu hu' (h5 h1)
      exact mk_eq_of_sidePart h6 h7 h4 h1

/-- A surface with a cell decomposition is the surface of the combinatorial map. -/
noncomputable def homeomorph [T2Space S] : M.Realization ≃ₜ S :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨Δ.realizationMap_injective, Δ.realizationMap_surjective⟩)
    Δ.continuous_realizationMap

/-- The closed faces are the closed polygons. -/
theorem image_closedFace [T2Space S] (f : F) :
    Δ.homeomorph '' M.closedFace f = Δ.cell f '' unitSquare := by
  ext s
  constructor
  · rintro ⟨_, ⟨x, t, rfl, rfl⟩, rfl⟩
    refine ⟨_, cone_mem_unitSquare (base := base) (sideDart M x) (sidePart_mem x t)
      (coord_two_mem t), ?_⟩
    rw [← face_sideDart]
    rfl
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, t, hx, h⟩ := Δ.exists_flagPoint_eq f hz
    exact ⟨_, ⟨x, t, hx, rfl⟩, h⟩

end BordismPresentation.StringNet.CellDecomposition
