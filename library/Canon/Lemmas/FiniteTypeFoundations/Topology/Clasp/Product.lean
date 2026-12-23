/-
The cube off the square tubes of a row of clasps is a product.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Push
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.ModelExterior
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces

/-!
# The product in the square model

The push of the ceiling carries the level `1` of the collar of the ceiling onto that of the floor.
So the two collars, the upper one pushed down, fill the cube off the square tubes as a product
over the surface, its two ends differing by a homeomorphism of the surface fixing the rim.

## Main results

* `FiniteTypeFoundations.Clasp.exists_squareProduct`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

variable {g : ℕ}

theorem collarLevel_one_iff {top : Bool} {q : Space} :
    q ∈ collarLevel g top 1 ↔ q ∈ standardCube ∧
      ((faceHeight top * q 2 = 3 / 10 ∧ q ∉ openSquares g top 10) ∨
        (faceHeight top * q 2 ≤ 3 / 10 ∧ q ∈ closedSquares g top 10 ∧
          q ∉ openSquares g top 10)) := by
  have ht : collarTime 1 = 1 := collarTime_of_mem (by norm_num)
  have h1 : collarWidth 1 = 10 := by rw [collarWidth, ht]; norm_num
  have h2 : collarHeight 1 = 3 / 10 := by rw [collarHeight, ht]; norm_num
  simp only [collarLevel, mem_ofPred_eq, h1, h2]

/-- The part of a shell below the height `3/10` off the fattened tubes is the last level. -/
theorem collarShell_inter {top : Bool} {q : Space} (hq : q ∈ collarShell g top)
    (hz : faceHeight top * q 2 ≤ 3 / 10) (ho : q ∉ openSquares g top 10) :
    q ∈ collarLevel g top 1 := by
  rw [collarLevel_one_iff]
  rcases hq.2.2 with h | h
  exacts [⟨hq.1, Or.inl ⟨le_antisymm hz h, ho⟩⟩, ⟨hq.1, Or.inr ⟨hz, h, ho⟩⟩]

/-- The floor with the fattened bottom hooks is away from the top hooks. -/
theorem floorSide_notMem {q : Space} (hq : q ∈ floorSide g) :
    q ∉ closedSquares g true 14 := by
  refine notMem_closedSquares_not (top := false) ?_
  rcases hq.2 with h | h
  · exact Or.inl (by simp only [faceHeight, Bool.false_eq_true, ↓reduceIte]; linarith)
  · exact Or.inr (closedSquares_mono (by norm_num) h)

/-- The shell of the floor lies in the floor with the fattened bottom hooks. -/
theorem collarShell_false_subset : collarShell g false ⊆ floorSide g := fun q hq =>
  ⟨hq.1, hq.2.2.imp (fun h => by
    simp only [faceHeight, Bool.false_eq_true, ↓reduceIte] at h; linarith) id⟩

section Push

variable {Φ : Space ≃ₜ Space}
  (hfix : ∀ q ∈ standardCube, q ∈ closedSquares g true 5 ∨ 1 / 3 ≤ q 2 → Φ q = q)
  (hcube : ∀ q, Φ q ∈ standardCube ↔ q ∈ standardCube)
  (hfloor : ∀ q ∈ standardCube, Φ q ∈ floorSide g ↔ q 2 ≤ 3 / 10 ∧ q ∉ openSquares g true 10)

include hfix in
/-- The push keeps the cube off the open top tubes. -/
theorem pushDown_openSquares (hcube : ∀ q, Φ q ∈ standardCube ↔ q ∈ standardCube) {q : Space}
    (hq : q ∈ standardCube) : Φ q ∈ openSquares g true 5 ↔ q ∈ openSquares g true 5 := by
  constructor <;> intro h
  · have e := hfix _ ((hcube q).2 hq) (Or.inl (openSquares_subset_closedSquares h))
    rwa [Φ.injective e] at h
  · rwa [hfix _ hq (Or.inl (openSquares_subset_closedSquares h))]

include hcube hfloor in
/-- The push carries the last upper level onto the last lower one. -/
theorem image_pushDown_collarLevel :
    Φ '' collarLevel g true 1 = collarLevel g false 1 := by
  have htime : ∀ s ∈ Icc (0 : ℝ) (11 / 10),
      collarWidth s = 5 + 5 * s ∧ collarHeight s = 1 - 7 / 10 * s := fun s hs => by
    have ht : collarTime s = s := collarTime_of_mem ⟨by linarith [hs.1], hs.2⟩
    simp only [collarWidth, collarHeight, ht, true_and]
    exact min_eq_right (by linarith [hs.1])
  apply Subset.antisymm
  · rintro w ⟨q, hq, rfl⟩
    obtain ⟨hqc, hq1⟩ := collarLevel_one_iff.1 hq
    have hin : Φ q ∈ floorSide g := (hfloor q hqc).2 (by
      rcases hq1 with ⟨h, hn⟩ | ⟨h, -, hn⟩ <;>
        simp only [faceHeight, ↓reduceIte, one_mul] at h <;> exact ⟨by linarith, hn⟩)
    by_contra hnot
    let U : Set Space := {z | z 2 < -(3 / 10)} ∪ openSquares g false 10
    have hU : IsOpen U :=
      (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const).union isOpen_openSquares
    have hUq : Φ q ∈ U := by
      by_contra hc
      simp only [U, mem_union, mem_ofPred_eq, not_or, not_lt] at hc
      refine hnot (collarLevel_one_iff.2 ⟨hin.1, ?_⟩)
      simp only [faceHeight, Bool.false_eq_true, ↓reduceIte]
      rcases hin.2 with h | h
      exacts [Or.inl ⟨by linarith, hc.2⟩, Or.inr ⟨by linarith, h, hc.2⟩]
    have hcl : q ∈ closure (⋃ s ∈ Ioo (9 / 10 : ℝ) 1, collarLevel g true s) :=
      mem_closure_of_collarLevel (by rw [closure_Ioo (by norm_num)]; norm_num)
        (fun a ha => subset_biUnion_of_mem (u := fun s => collarLevel g true s) ha) hq
    obtain ⟨p, hpU, hp⟩ := mem_closure_iff.1 hcl (Φ ⁻¹' U) (hU.preimage Φ.continuous) hUq
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hp
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
    have hpf : Φ p ∈ floorSide g := ⟨(hcube p).2 hps.1, hpU.imp (fun h => le_of_lt h)
      fun h => openSquares_subset_closedSquares h⟩
    obtain ⟨hz, hn⟩ := (hfloor p hps.1).1 hpf
    have := eq_of_mem_collarLevel hs' (right_mem_Icc.2 zero_le_one) hps
      (collarShell_inter (collarLevel_subset_collarShell hs' hps)
        (by simpa [faceHeight] using hz) hn)
    linarith [hs.2]
  · intro w hw
    obtain ⟨hwc, hw1⟩ := collarLevel_one_iff.1 hw
    simp only [faceHeight, Bool.false_eq_true, ↓reduceIte] at hw1
    have hp : Φ.symm w ∈ standardCube := (hcube _).1 (by rwa [Φ.apply_symm_apply])
    obtain ⟨hz, hn⟩ := (hfloor _ hp).1 (by
      rw [Φ.apply_symm_apply]
      refine ⟨hwc, ?_⟩
      rcases hw1 with ⟨h, -⟩ | ⟨-, h, -⟩
      exacts [Or.inl (by linarith), Or.inr h])
    refine ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩
    by_contra hnot
    let U : Set Space := {z | z 2 < 3 / 10} ∩ (closedSquares g true 10)ᶜ
    have hU : IsOpen U :=
      (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const).inter
        isClosed_closedSquares.isOpen_compl
    have hUp : Φ.symm w ∈ U := by
      by_contra hc
      simp only [U, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_and_or, not_lt,
        not_not] at hc
      refine hnot (collarLevel_one_iff.2 ⟨hp, ?_⟩)
      simp only [faceHeight, ↓reduceIte, one_mul]
      rcases hc with h | h
      exacts [Or.inl ⟨le_antisymm hz h, hn⟩, Or.inr ⟨hz, h, hn⟩]
    have hcl : w ∈ closure (⋃ s ∈ Ioo (1 : ℝ) (11 / 10), collarLevel g false s) :=
      mem_closure_of_collarLevel (by rw [closure_Ioo (by norm_num)]; norm_num)
        (fun a ha => subset_biUnion_of_mem (u := fun s => collarLevel g false s) ha) hw
    obtain ⟨p, hpU, hps⟩ := mem_closure_iff.1 hcl (Φ.symm ⁻¹' U)
      (hU.preimage Φ.symm.continuous) hUp
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hps
    have hp' : Φ.symm p ∈ standardCube := (hcube _).1 (by rw [Φ.apply_symm_apply]; exact hps.1)
    have hpf : p ∈ floorSide g := by
      rw [← Φ.apply_symm_apply p]
      exact (hfloor _ hp').2 ⟨le_of_lt hpU.1, fun h => hpU.2 (openSquares_subset_closedSquares h)⟩
    obtain ⟨hr, hh⟩ := htime s ⟨by linarith [hs.1], hs.2.le⟩
    obtain ⟨-, hlev⟩ := hps
    simp only [faceHeight, Bool.false_eq_true, ↓reduceIte, hr, hh] at hlev
    have h10 : p ∈ closedSquares g false 10 → p ∈ openSquares g false (5 + 5 * s) :=
      fun h => closedSquares_subset_openSquares (by linarith [hs.1]) h
    rcases hlev with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;>
    · rcases hpf.2 with h | h
      exacts [by linarith [hs.1], h2 (h10 h)]

end Push

/-- The height of the product over a rim point at the parameter `s`. -/
def productHeight (s : ℝ) : ℝ :=
  if s ≤ 0 then 7 / 10 * s - 3 / 10
  else pinch (-(73 / 240)) (3 / 10) (-(3 / 10)) (73 / 240) (3 / 10 + 7 / 10 * s)

theorem exists_heightHomeo :
    ∃ η : Icc (-1 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1, ∀ s, (η s : ℝ) = productHeight s := by
  have hc : Continuous productHeight := by
    refine Continuous.if_le (by fun_prop) (by unfold pinch; fun_prop) continuous_id continuous_const
      fun x hx => ?_
    have hx : x = 0 := hx
    subst hx
    rw [mul_zero, add_zero, pinch_apply_knot (by norm_num) (by norm_num)]
    norm_num
  have hm : StrictMono productHeight := by
    have hp := strictMono_pinch (a := -(73 / 240)) (b := 3 / 10) (c := -(3 / 10)) (d := 73 / 240)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro s t hst
    unfold productHeight
    split_ifs with h1 h2
    · linarith
    · have := hp (show (3 / 10 : ℝ) < 3 / 10 + 7 / 10 * t by linarith)
      rw [pinch_apply_knot (by norm_num) (by norm_num)] at this
      linarith
    · linarith
    · exact hp (by linarith)
  have h0 : productHeight (-1) = -1 := by norm_num [productHeight]
  have h1 : productHeight 1 = 1 := by
    rw [productHeight, if_neg (by norm_num), pinch_of_ge (by norm_num) (by norm_num)]; norm_num
  let e : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun s =>
    ⟨productHeight s, h0.symm.le.trans (hm.monotone s.2.1), (hm.monotone s.2.2).trans_eq h1⟩
  have hsurj : Function.Surjective e := fun z => by
    obtain ⟨s, hs, e'⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
      (show (z : ℝ) ∈ Icc (productHeight (-1)) (productHeight 1) by rw [h0, h1]; exact z.2)
    exact ⟨⟨s, hs⟩, Subtype.ext e'⟩
  have hinj : Function.Injective e := fun s t h =>
    Subtype.ext (hm.injective (congrArg Subtype.val h))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e ⟨hinj, hsurj⟩)
    ((hc.comp continuous_subtype_val).subtype_mk _), fun _ => rfl⟩

/-! ### The two collars glued -/

section Glue

variable {F : Type*} {Φ : Space ≃ₜ Space} {a b : F → Space} {k : F → F}

/-- The two collars over the parameters of `[-1, 1]`, the upper one pushed down. -/
def gluedMap (g : ℕ) (Φ : Space ≃ₜ Space) (a b : F → Space) (k : F → F) (p : F × ℝ) : Space :=
  if p.2 ≤ 0 then collar g false (1 + p.2) (b (k p.1))
  else Φ (collar g true (1 - p.2) (a p.1))

variable (hA : range a = collarLevel g true 0) (hB : range b = collarLevel g false 0)
  (hfloor : ∀ q ∈ standardCube, Φ q ∈ floorSide g ↔ q 2 ≤ 3 / 10 ∧ q ∉ openSquares g true 10)

include hA in
theorem collar_mem_upper (x : F) (s : ℝ) : collar g true s (a x) ∈ collarLevel g true s :=
  (collar_mem_collarLevel s).2 (hA ▸ mem_range_self x)

include hB in
theorem collar_mem_lower (x : F) (s : ℝ) : collar g false s (b x) ∈ collarLevel g false s :=
  (collar_mem_collarLevel s).2 (hB ▸ mem_range_self x)

include hA hfloor in
theorem eq_one_of_pushed_mem_floorSide {σ : ℝ} {x : F} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hf : Φ (collar g true σ (a x)) ∈ floorSide g) : σ = 1 := by
  have hl := collar_mem_upper hA x σ
  obtain ⟨hz, hn⟩ := (hfloor _ hl.1).1 hf
  exact eq_of_mem_collarLevel hσ (right_mem_Icc.2 zero_le_one) hl
    (collarShell_inter (collarLevel_subset_collarShell hσ hl)
      (by simpa [faceHeight] using hz) hn)

include hA hB hfloor in
theorem gluedMap_injective (ha : Function.Injective a) (hb : Function.Injective b)
    (hk : Function.Injective k) {x y : F} {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (e : gluedMap g Φ a b k (x, s) = gluedMap g Φ a b k (y, t)) :
    x = y ∧ s = t := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hfl : ∀ (z : F) (r : ℝ), -1 ≤ r → r ≤ 0 → collar g false (1 + r) (b z) ∈ floorSide g :=
    fun z r h h' => collarShell_false_subset
      (collarLevel_subset_collarShell ⟨by linarith, by linarith⟩ (collar_mem_lower hB z _))
  simp only [gluedMap] at e
  split_ifs at e with h1 h2 h2
  · have e' := eq_of_mem_collarLevel (s := 1 + s) (s' := 1 + t) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (collar_mem_lower hB (k x) _) (e ▸ collar_mem_lower hB (k y) _)
    rw [e'] at e
    exact ⟨hk (hb (collar_injective _ e)), by linarith⟩
  · have := eq_one_of_pushed_mem_floorSide hA hfloor (σ := 1 - t) (x := y)
      ⟨by linarith, by linarith⟩ (e ▸ hfl (k x) s hs0 h1)
    exact absurd (show t ≤ 0 by linarith) h2
  · have := eq_one_of_pushed_mem_floorSide hA hfloor (σ := 1 - s) (x := x)
      ⟨by linarith, by linarith⟩ (e.symm ▸ hfl (k y) t ht0 h2)
    exact absurd (show s ≤ 0 by linarith) h1
  · have e' := eq_of_mem_collarLevel (s := 1 - s) (s' := 1 - t) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (collar_mem_upper hA x _)
      (Φ.injective e ▸ collar_mem_upper hA y _)
    rw [e'] at e
    exact ⟨ha (collar_injective _ (Φ.injective e)), by linarith⟩

variable (hfix : ∀ q ∈ standardCube, q ∈ closedSquares g true 5 ∨ 1 / 3 ≤ q 2 → Φ q = q)
  (hcube : ∀ q, Φ q ∈ standardCube ↔ q ∈ standardCube)

include hA hB hfloor hfix hcube in
theorem gluedMap_mem (x : F) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    gluedMap g Φ a b k (x, s) ∈
      {q | q ∈ standardCube ∧ q ∉ openSquares g true 5 ∧ q ∉ openSquares g false 5} := by
  obtain ⟨hs0, hs1⟩ := hs
  simp only [gluedMap, mem_ofPred_eq]
  split_ifs with h
  · have hl := collar_mem_lower hB (k x) (1 + s)
    have hsh := collarLevel_subset_collarShell ⟨by linarith, by linarith⟩ hl
    exact ⟨hl.1, fun ho => collarLevel_notMem_not hl (closedSquares_mono (by norm_num)
      (openSquares_subset_closedSquares ho)), hsh.2.1⟩
  · have hσ : (1 - s) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hl := collar_mem_upper hA x (1 - s)
    refine ⟨(hcube _).2 hl.1, fun ho => (collarLevel_subset_collarShell hσ hl).2.1
      ((pushDown_openSquares hfix hcube hl.1).1 ho), fun ho => ?_⟩
    have := eq_one_of_pushed_mem_floorSide hA hfloor hσ ⟨(hcube _).2 hl.1,
      Or.inr (closedSquares_mono (by norm_num) (openSquares_subset_closedSquares ho))⟩
    linarith

include hA hB hfloor hfix hcube in
theorem exists_gluedMap_eq (hk : Function.Surjective k)
    (hglue : ∀ x, collar g false 1 (b (k x)) = Φ (collar g true 1 (a x))) {w : Space}
    (hw : w ∈ standardCube) (hwt : w ∉ openSquares g true 5) (hwb : w ∉ openSquares g false 5) :
    ∃ (x : F) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 ∧ gluedMap g Φ a b k (x, s) = w := by
  by_cases hf : w ∈ floorSide g
  · obtain ⟨σ, hσ, hl⟩ := exists_mem_collarLevel (q := w) (top := false) ⟨hw, hwb,
      hf.2.imp (fun h => by simp only [faceHeight, Bool.false_eq_true, ↓reduceIte]; linarith) id⟩
    rw [← image_collar_collarLevel, ← hB] at hl
    obtain ⟨-, ⟨y, rfl⟩, rfl⟩ := hl
    obtain ⟨x, rfl⟩ := hk y
    refine ⟨x, σ - 1, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
    simp only [gluedMap, if_pos (show σ - 1 ≤ 0 by linarith [hσ.2])]
    congr 1
    ring
  · have hp : Φ.symm w ∈ standardCube := (hcube _).1 (by rwa [Φ.apply_symm_apply])
    have hpo : Φ.symm w ∉ openSquares g true 5 := fun ho => by
      have := (pushDown_openSquares hfix hcube hp).2 ho
      rw [Φ.apply_symm_apply] at this
      exact hwt this
    have hsh : Φ.symm w ∈ collarShell g true := by
      refine ⟨hp, hpo, ?_⟩
      by_contra hc
      rw [not_or, not_le] at hc
      simp only [faceHeight, ↓reduceIte, one_mul] at hc
      refine hf (Φ.apply_symm_apply w ▸ (hfloor _ hp).2 ⟨hc.1.le, fun ho => hc.2 ?_⟩)
      exact openSquares_subset_closedSquares ho
    obtain ⟨σ, hσ, hl⟩ := exists_mem_collarLevel hsh
    rw [← image_collar_collarLevel, ← hA] at hl
    obtain ⟨-, ⟨x, rfl⟩, hx⟩ := hl
    refine ⟨x, 1 - σ, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, ?_⟩
    have hσ1 : ¬(1 - σ) ≤ 0 := fun hle => by
      obtain rfl : σ = 1 := by linarith [hσ.2]
      refine hf ?_
      rw [← Φ.apply_symm_apply w, ← hx, ← hglue]
      exact collarShell_false_subset
        (collarLevel_subset_collarShell (right_mem_Icc.2 zero_le_one) (collar_mem_lower hB _ 1))
    simp only [gluedMap, if_neg hσ1, sub_sub_cancel]
    rw [hx, Φ.apply_symm_apply]

end Glue

/-- **The cube off the square tubes is a product.** -/
theorem exists_squareProduct (a b : C(standardSurface g, Space))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hA : range a = collarLevel g true 0) (hB : range b = collarLevel g false 0)
    (harim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      a x = setHeight x 1)
    (hbrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      b x = setHeight x (-1)) :
    ∃ (h : standardSurface g ≃ₜ standardSurface g)
      (P : C(standardSurface g × Icc (-1 : ℝ) 1, Space)),
      (∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x) ∧
      Function.Injective P ∧
      range P = {q | q ∈ standardCube ∧ q ∉ openSquares g true 5 ∧ q ∉ openSquares g false 5} ∧
      (∀ x, P (x, ⟨1, by norm_num⟩) = a x) ∧ (∀ x, P (x, ⟨-1, by norm_num⟩) = b (h x)) ∧
      ∀ (x : standardSurface g) (z : Icc (-1 : ℝ) 1),
        max |(x : Space) 0| |(x : Space) 1| = 1 → P (x, z) = setHeight x z := by
  have : CompactSpace (standardSurface g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface g)
  obtain ⟨Φ, hfix, hcube, hfloor, hside⟩ := exists_pushDown g
  have hlev : ∀ (top : Bool) (c : C(standardSurface g, Space)),
      range c = collarLevel g top 0 → ∀ σ,
      range (fun x => collar g top σ (c x)) = collarLevel g top σ := fun top c hc σ => by
    rw [← image_collar_collarLevel, ← hc, ← range_comp]
    rfl
  have hct : ∀ top σ, Continuous (collar g top σ) := fun top σ =>
    Continuous.comp (g := fun x : ℝ × Space => collar g top x.1 x.2)
      (f := fun q : Space => (σ, q)) continuous_collar (continuous_const.prodMk continuous_id)
  -- the gluing of the two last levels
  let u : standardSurface g → Space := fun x => Φ (collar g true 1 (a x))
  let v : standardSurface g → Space := fun x => collar g false 1 (b x)
  have hu : IsEmbedding u := ((Φ.continuous.comp ((hct true 1).comp a.continuous)).isClosedEmbedding
    (Φ.injective.comp ((collar_injective 1).comp ha))).isEmbedding
  have hv : IsEmbedding v := (((hct false 1).comp b.continuous).isClosedEmbedding
    ((collar_injective 1).comp hb)).isEmbedding
  have huv : range u = range v := by
    rw [show range v = _ from hlev false b hB 1, ← image_pushDown_collarLevel hcube hfloor,
      ← hlev true a hA 1, ← range_comp]
    rfl
  let h : standardSurface g ≃ₜ standardSurface g :=
    hu.toHomeomorph.trans ((Homeomorph.setCongr huv).trans hv.toHomeomorph.symm)
  have hh : ∀ x, v (h x) = u x := fun x =>
    congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr huv) (hu.toHomeomorph x)))
  -- the map
  let P : standardSurface g × ℝ → Space := gluedMap g Φ a b h
  have hP : Continuous P := by
    have hj : ∀ top, Continuous fun p : ℝ × Space => collar g top p.1 p.2 :=
      fun top => continuous_collar
    have hb' : Continuous fun p : standardSurface g × ℝ =>
        collar g false (1 + p.2) (b (h p.1)) :=
      Continuous.comp (g := fun x : ℝ × Space => collar g false x.1 x.2)
        (f := fun p : standardSurface g × ℝ => (1 + p.2, b (h p.1))) (hj false)
        ((continuous_const.add continuous_snd).prodMk
          (b.continuous.comp (h.continuous.comp continuous_fst)))
    have ha' : Continuous fun p : standardSurface g × ℝ =>
        collar g true (1 - p.2) (a p.1) :=
      Continuous.comp (g := fun x : ℝ × Space => collar g true x.1 x.2)
        (f := fun p : standardSurface g × ℝ => (1 - p.2, a p.1)) (hj true)
        ((continuous_const.sub continuous_snd).prodMk (a.continuous.comp continuous_fst))
    refine Continuous.if_le hb' (Φ.continuous.comp ha') continuous_snd continuous_const
      fun p hp => ?_
    have hp : p.2 = 0 := hp
    show collar g false (1 + p.2) (b (h p.1)) = Φ (collar g true (1 - p.2) (a p.1))
    rw [hp, add_zero, sub_zero]
    exact hh p.1
  obtain ⟨η, hη⟩ := exists_heightHomeo
  have hrimP : ∀ (x : standardSurface g) (s : Icc (-1 : ℝ) 1),
      max |(x : Space) 0| |(x : Space) 1| = 1 → P (x, s) = setHeight x (productHeight s) ∧
        h x = x := by
    have hval : ∀ σ ∈ Icc (0 : ℝ) 1, collarHeight σ = 1 - 7 / 10 * σ := fun σ hσ => by
      rw [collarHeight, collarTime_of_mem ⟨by linarith [hσ.1], by linarith [hσ.2]⟩,
        min_eq_right (by linarith [hσ.1])]
    have hcol : ∀ (top : Bool) (x : standardSurface g) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
        max |(x : Space) 0| |(x : Space) 1| = 1 →
        collar g top σ (setHeight x (faceHeight top)) =
          setHeight x (faceHeight top * (1 - 7 / 10 * σ)) := fun top x σ hσ hx => by
      obtain ⟨e0, e1, e2⟩ := setHeight_apply (x : Space) (faceHeight top)
      rw [collar_of_wall (by rw [e0, e1]; exact hx), e2, setHeight_setHeight,
        show faceHeight top * faceHeight top = 1 by cases top <;> simp [faceHeight],
        pinch_apply_knot (by norm_num) (by norm_num), hval σ hσ]
    have hu' : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → ∀ σ,
        σ ∈ Icc (0 : ℝ) 1 → Φ (collar g true σ (a x)) = setHeight x
          (pinch (-(73 / 240)) (3 / 10) (-(3 / 10)) (73 / 240) (1 - 7 / 10 * σ)) :=
      fun x hx σ hσ => by
        rw [harim x hx, show (1 : ℝ) = faceHeight true from rfl, hcol true x σ hσ hx]
        obtain ⟨e0, e1, e2⟩ :=
          setHeight_apply (x : Space) (faceHeight true * (1 - 7 / 10 * σ))
        rw [hside _ (by rw [e0, e1]; exact hx), e2, setHeight_setHeight]
        simp [faceHeight]
    have hv' : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → ∀ σ,
        σ ∈ Icc (0 : ℝ) 1 →
          collar g false σ (b x) = setHeight x (-(1 - 7 / 10 * σ)) := fun x hx σ hσ => by
      rw [hbrim x hx, show (-1 : ℝ) = faceHeight false from rfl, hcol false x σ hσ hx]
      simp [faceHeight]
    intro x s hx
    have e : h x = x := hv.injective (by
      rw [hh]
      show Φ (collar g true 1 (a x)) = collar g false 1 (b x)
      rw [hu' x hx 1 (right_mem_Icc.2 zero_le_one), hv' x hx 1 (right_mem_Icc.2 zero_le_one),
        show (1 : ℝ) - 7 / 10 * 1 = 3 / 10 by norm_num,
        pinch_apply_knot (by norm_num) (by norm_num)])
    refine ⟨?_, e⟩
    simp only [P, gluedMap, productHeight]
    split_ifs with hs
    · rw [e, hv' x hx _ ⟨by linarith [s.2.1], by linarith⟩]
      congr 1
      ring
    · rw [hu' x hx _ ⟨by linarith [s.2.2], by linarith⟩]
      congr 2
      ring
  refine ⟨h, ⟨fun p => P (p.1, (η.symm p.2 : ℝ)), hP.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (η.symm.continuous.comp continuous_snd)))⟩,
    fun x hx => (hrimP x ⟨0, by norm_num⟩ hx).2, ?_, ?_, fun x => ?_, fun x => ?_,
      fun x z hx => ?_⟩
  · rintro ⟨x, z⟩ ⟨y, z'⟩ e
    obtain ⟨e1, e2⟩ := gluedMap_injective hA hB hfloor ha hb h.injective (x := x) (y := y)
      (η.symm z).2 (η.symm z').2 e
    exact Prod.ext e1 (η.symm.injective (Subtype.ext e2))
  · ext w
    constructor
    · rintro ⟨⟨x, z⟩, rfl⟩
      exact gluedMap_mem hA hB hfloor hfix hcube x (η.symm z).2
    · rintro ⟨hw, hwt, hwb⟩
      obtain ⟨x, s, hs, e⟩ := exists_gluedMap_eq hA hB hfloor hfix hcube h.surjective hh hw hwt hwb
      exact ⟨(x, η ⟨s, hs⟩), by
        show P (x, (η.symm (η ⟨s, hs⟩) : ℝ)) = w
        rw [η.symm_apply_apply]; exact e⟩
  · show P (x, (η.symm ⟨1, _⟩ : ℝ)) = a x
    rw [show η.symm ⟨1, by norm_num⟩ = (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1) from
      (Homeomorph.symm_apply_eq η).2 (Subtype.ext (by
        rw [hη]
        norm_num [productHeight]
        rw [pinch_of_ge (by norm_num) (by norm_num)]))]
    simp only [P, gluedMap]
    rw [if_neg (by norm_num), show (1 : ℝ) - 1 = 0 by norm_num, collar_zero]
    have hax : a x ∈ collarLevel g true 0 := hA ▸ mem_range_self x
    refine hfix _ hax.1 ?_
    have hw : collarWidth 0 = 5 ∧ collarHeight 0 = 1 := by
      simp [collarWidth, collarHeight, collarTime_of_mem (s := 0) (by norm_num)]
    rcases hax.2 with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · right
      simp only [faceHeight, ↓reduceIte, one_mul, hw.2] at h1
      rw [h1]; norm_num
    · left
      rwa [hw.1] at h1
  · show P (x, (η.symm ⟨-1, _⟩ : ℝ)) = b (h x)
    rw [show η.symm ⟨-1, by norm_num⟩ = (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1) from
      (Homeomorph.symm_apply_eq η).2 (Subtype.ext (by
        rw [hη]
        norm_num [productHeight]))]
    simp only [P, gluedMap]
    rw [if_pos (by norm_num), show (1 : ℝ) + -1 = 0 by norm_num, collar_zero]
  · show P (x, (η.symm z : ℝ)) = _
    rw [(hrimP x _ hx).1, ← hη, η.apply_symm_apply]

end Clasp

end FiniteTypeFoundations

end
