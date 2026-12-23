import Canon.Lemmas.GenericMap.CompactChambering
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Half-spaces and the local models of chambering graphs and foams

A filtered space that near a point is a half-space, with the boundary one step lower in the
filtration, has there the shape of a Euclidean space times the open cone on one point.

## Main results

* `ComplementaryLemmas.GenericMap.coneHomeomorph`: the open cone on one point is `[0, 1)`.
* `ComplementaryLemmas.GenericMap.isModelAt_euclidean`: coordinates give the Euclidean shape.
* `ComplementaryLemmas.GenericMap.isModelAt_halfSpace`: coordinates with one of them in `[0, 1)` give the
  shape `ℝᵏ × C` with `C` the open cone on one point.
* `ComplementaryLemmas.GenericMap.not_injective_of_cone_three`: the open cone on three points does not
  embed in a line.
-/

open Set Filter Stratified
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.GenericMap

variable {Y : Type*}

/-- The point of the cone on `Y` over `y` at the height `t`. -/
def conePoint (y : Y) (t : Ico (0 : ℝ) 1) : PointedOpenCone Y :=
  Quotient.mk (PointedOpenCone.setoid Y) (Sum.inr (y, t))

/-- Two points over `y` and `y'` are equal only if `y = y'` or both heights vanish. -/
theorem conePoint_eq_iff {y y' : Y} {t t' : Ico (0 : ℝ) 1} :
    conePoint y t = conePoint y' t' ↔ (y = y' ∧ t = t') ∨ ((t : ℝ) = 0 ∧ (t' : ℝ) = 0) := by
  refine Quotient.eq.trans ⟨fun h => h.imp (fun h => ?_) id, fun h => h.imp ?_ id⟩
  · exact Prod.mk.inj (Sum.inr.inj h)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A point over `y` is the cone point exactly if its height vanishes. -/
theorem conePoint_eq_apex_iff {y : Y} {t : Ico (0 : ℝ) 1} :
    conePoint y t = PointedOpenCone.apex ↔ (t : ℝ) = 0 :=
  Quotient.eq.trans ⟨fun h => h.elim (fun h => (Sum.inr_ne_inl h).elim) And.left,
    fun h => Or.inr ⟨h, trivial⟩⟩

theorem continuous_conePoint [TopologicalSpace Y] (y : Y) : Continuous (conePoint y) :=
  continuous_quotient_mk'.comp (continuous_inr.comp (Continuous.prodMk_right y))

/-- The open cone on one point is the half-open interval `[0, 1)`. -/
def coneHomeomorph : PointedOpenCone (Fin 1) ≃ₜ Ico (0 : ℝ) 1 where
  toFun := Quotient.lift (Sum.elim (fun _ => ⟨0, by simp⟩) Prod.snd) <| by
    rintro (_ | ⟨y, t⟩) (_ | ⟨y', t'⟩) (h | h)
    · rfl
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact Subtype.ext h.2.symm
    · exact (Sum.inr_ne_inl h).elim
    · exact Subtype.ext h.1
    · exact (Prod.mk.inj (Sum.inr.inj h)).2
    · exact Subtype.ext (h.1.trans h.2.symm)
  invFun := conePoint 0
  left_inv := by
    rintro ⟨_ | ⟨y, t⟩⟩
    · exact conePoint_eq_apex_iff.2 rfl
    · exact conePoint_eq_iff.2 (Or.inl ⟨Subsingleton.elim _ _, rfl⟩)
  right_inv _ := rfl
  continuous_toFun := (continuous_const.sumElim continuous_snd).quotient_lift _
  continuous_invFun := continuous_conePoint 0

@[simp]
theorem coneHomeomorph_symm_apply (t : Ico (0 : ℝ) 1) : coneHomeomorph.symm t = conePoint 0 t :=
  rfl

/-- The open cone on three points has no continuous injection to the line: two of its arcs would
leave the image of the cone point on the same side. -/
theorem not_injective_of_cone_three {f : PointedOpenCone (Fin 3) → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  let o : Ico (0 : ℝ) 1 := ⟨0, by simp⟩
  let m : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let g (i : Fin 3) (t : Ico (0 : ℝ) 1) : ℝ := f (conePoint i t)
  have hg i : Continuous (g i) := hf.comp (continuous_conePoint i)
  have ho i : g i o = f PointedOpenCone.apex := congrArg f (conePoint_eq_apex_iff.2 rfl)
  have hm0 : (m : ℝ) ≠ 0 := by norm_num [m]
  have hne i : g i m ≠ f PointedOpenCone.apex := fun h => hm0 (conePoint_eq_apex_iff.1 (hinj h))
  -- no value on the arc `j` is the value at the middle of another arc `i`
  have hcross {i j} (hij : i ≠ j) (t) : g j t ≠ g i m := fun h => by
    rcases conePoint_eq_iff.1 (hinj h) with h | h
    exacts [hij h.1.symm, hm0 h.2]
  have up {i j} (hij : i ≠ j) (hi : f .apex < g i m) (hj : f .apex < g j m) : False := by
    wlog h : g i m ≤ g j m generalizing i j
    · exact this hij.symm hj hi (le_of_not_ge h)
    obtain ⟨t, ht⟩ := intermediate_value_univ o m (hg j) ⟨(ho j).trans_le hi.le, h⟩
    exact hcross hij t ht
  have down {i j} (hij : i ≠ j) (hi : g i m < f .apex) (hj : g j m < f .apex) : False := by
    wlog h : g j m ≤ g i m generalizing i j
    · exact this hij.symm hj hi (le_of_not_ge h)
    obtain ⟨t, ht⟩ := intermediate_value_univ m o (hg j) ⟨h, hi.le.trans_eq (ho j).symm⟩
    exact hcross hij t ht
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hne 1) with h1 | h1
  · exact down h01 h0 h1
  · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
    exacts [down h02 h0 h2, up h12 h1 h2]
  · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
    exacts [down h12 h1 h2, up h02 h0 h2]
  · exact up h01 h0 h1

variable {E : Type} [TopologicalSpace E] {s : ℕ → Set E} {x : E} {V : Set E} {k : ℕ}

/-- Coordinates `φ` about `x` on `s k`, where the lower members of the filtration are empty, give
the Euclidean shape of dimension `k`. -/
theorem isModelAt_euclidean (hV : IsOpen V) (φ : ↥(V ∩ s k) ≃ₜ (Fin k → ℝ))
    (hx : (φ.symm 0 : E) = x) (hs : ∀ (j : ℕ) (v : ↥(V ∩ s k)), (v : E) ∈ s j ↔ k ≤ j) :
    (LocalModel.euclidean.{0} k).IsModelAt s x := by
  let e : (Fin k → ℝ) ≃ₜ (LocalModel.euclidean.{0} k).Carrier :=
    { toFun a := (a, fun i => i.elim0)
      invFun z := z.1
      left_inv _ := rfl
      right_inv z := Prod.ext rfl (funext fun i => i.elim0)
      continuous_toFun := continuous_id.prodMk (continuous_pi fun i => i.elim0)
      continuous_invFun := continuous_fst }
  exact ⟨V, hV, φ.trans e, hx, fun j v => (hs j v).trans
    (LocalModel.mem_euclidean_skeleton_iff k j _).symm⟩

variable (k) in
/-- The model `ℝᵏ × C` with `C` the open cone on one point. -/
abbrev halfSpaceModel : ConeProduct.{0} (k + 1) :=
  ⟨k, 1, fun _ => 0, fun _ => Link.finDiscrete 1, by simp⟩

/-- The filtration of `ℝᵏ × C`. -/
theorem mem_halfSpaceModel_skeleton_iff (j : ℕ) (z : (halfSpaceModel k).Carrier) :
    z ∈ (halfSpaceModel k).skeleton j ↔
      k < j ∨ (k = j ∧ z.2 (0 : Fin 1) = PointedOpenCone.apex) := by
  constructor
  · rintro ⟨d, hd, hz⟩
    have hd : k + ∑ i : Fin 1, d i ≤ j := hd
    rw [Fin.sum_univ_one] at hd
    rcases Nat.eq_zero_or_pos (d 0) with h | h
    · rcases hd.lt_or_eq with h' | h'
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, ?_⟩
        have := hz 0
        rwa [h, PointedOpenCone.skeleton_zero_eq_singleton] at this
    · exact Or.inl (by omega)
  · rintro (h | ⟨h, hz⟩)
    · refine ⟨fun _ => 1, ?_, fun i => ?_⟩
      · show k + ∑ _i : Fin 1, 1 ≤ j
        simpa using h
      · induction z.2 i using Quotient.ind with
        | _ a => exact ⟨a, by rcases a with _ | a; exacts [trivial, Or.inr ⟨0, rfl, trivial⟩], rfl⟩
    · refine ⟨fun _ => 0, ?_, fun i => ?_⟩
      · show k + ∑ _i : Fin 1, 0 ≤ j
        simp [h]
      · rw [PointedOpenCone.skeleton_zero_eq_singleton, Subsingleton.elim (α := Fin 1) i 0]
        exact hz

/-- Coordinates `φ` about `x` on `s (k + 1)`, the last of them in `[0, 1)` and zero exactly on
`s k`, give the shape `ℝᵏ × C`. -/
theorem isModelAt_halfSpace (hV : IsOpen V)
    (φ : ↥(V ∩ s (k + 1)) ≃ₜ (Fin k → ℝ) × Ico (0 : ℝ) 1)
    (hx : (φ.symm (0, ⟨0, by simp⟩) : E) = x)
    (hs : ∀ (j : ℕ) (v : ↥(V ∩ s (k + 1))), (v : E) ∈ s j ↔
      k < j ∨ (k = j ∧ ((φ v).2 : ℝ) = 0)) :
    (halfSpaceModel k).IsModelAt s x := by
  let e : (Fin k → ℝ) × Ico (0 : ℝ) 1 ≃ₜ (halfSpaceModel k).Carrier :=
    { toFun a := (a.1, fun _ => coneHomeomorph.symm a.2)
      invFun z := (z.1, coneHomeomorph (z.2 (0 : Fin 1)))
      left_inv _ := rfl
      right_inv z := Prod.ext rfl <| funext fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact coneHomeomorph.symm_apply_apply _
      continuous_toFun := continuous_fst.prodMk
        (continuous_pi fun _ => coneHomeomorph.symm.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (coneHomeomorph.continuous.comp ((continuous_apply (0 : Fin 1)).comp continuous_snd)) }
  refine ⟨V, hV, φ.trans e, hx, fun j v => ?_⟩
  rw [hs, mem_halfSpaceModel_skeleton_iff]
  exact or_congr_right (and_congr_right fun _ => conePoint_eq_apex_iff.symm)

/-- An open interval is homeomorphic to the line, with any of its points going to zero. -/
theorem exists_homeomorph_Ioo {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ θ : Ioo a b ≃ₜ ℝ, θ ⟨t, ht⟩ = 0 := by
  have hab : 0 < b - a := sub_pos.2 (ht.1.trans ht.2)
  let θ₁ : Ioo a b ≃ₜ Ioo (-1 : ℝ) 1 :=
    (affineHomeomorph (2 / (b - a)) (-(a + b) / (b - a)) (by positivity)).sets (by
      ext r
      have : affineHomeomorph (2 / (b - a)) (-(a + b) / (b - a)) (by positivity) r =
        (2 * r - (a + b)) / (b - a) := by
          rw [affineHomeomorph_apply]; ring
      rw [mem_preimage, this, mem_Ioo, mem_Ioo, lt_div_iff₀ hab, div_lt_iff₀ hab]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith)
  let θ₂ : Ioo a b ≃ₜ ℝ := θ₁.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
  exact ⟨θ₂.trans (Homeomorph.addRight (-θ₂ ⟨t, ht⟩)), by simp⟩

end ComplementaryLemmas.GenericMap
