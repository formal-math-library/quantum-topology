/-
Squeezing open intervals of the line into smaller ones.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Squeezing the line towards a point

For a point `c` of an open interval `U` contained in an open interval `V`, the inclusion of `U` in
`V` has an inverse up to isotopy through open embeddings that fix `c`.  The isotopies are convex
combinations of the identity and one strictly increasing map of `ℝ` with image in `U`.
-/

noncomputable section

open Set TopologicalSpace Topology

namespace IntervalSqueeze

/-- An open embedding between open subsets of the line that sends `c` to itself. -/
def FixesPoint (c : ℝ) {U V : Opens ℝ} (f : C(U, V)) : Prop :=
  IsOpenEmbedding f ∧ ∀ x : U, (x : ℝ) = c → (f x : ℝ) = c

/-- A strictly increasing continuous real function is an open embedding. -/
theorem isOpenEmbedding_of_strictMono {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f) :
    IsOpenEmbedding f := by
  refine ⟨hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected, ?_⟩
  refine isOpen_iff_mem_nhds.2 fun y ⟨x, hx⟩ => ?_
  refine Filter.mem_of_superset (Ioo_mem_nhds (a := f (x - 1)) (b := f (x + 1))
    (hx ▸ hm (by linarith)) (hx ▸ hm (by linarith))) fun z hz => ?_
  obtain ⟨w, -, hw⟩ := intermediate_value_Ioo (by linarith : x - 1 ≤ x + 1) hc.continuousOn hz
  exact ⟨w, hw⟩

/-- Convex combination of the identity with the map `x ↦ c + r arctan (x - c)`. -/
def blend (c r t x : ℝ) : ℝ := (1 - t) * x + t * (c + r * Real.arctan (x - c))

theorem continuous_blend (c r : ℝ) : Continuous fun p : ℝ × ℝ => blend c r p.1 p.2 :=
  ((continuous_const.sub continuous_fst).mul continuous_snd).add (continuous_fst.mul
    (continuous_const.add (continuous_const.mul
      (Real.continuous_arctan.comp (continuous_snd.sub continuous_const)))))

theorem blend_self (c r t : ℝ) : blend c r t c = c := by
  rw [blend, sub_self, Real.arctan_zero]; ring

theorem strictMono_blend (c : ℝ) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMono (blend c r t) := by
  intro x y h
  have ha := Real.arctan_strictMono (show x - c < y - c by linarith)
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simpa only [blend, sub_zero, one_mul, zero_mul, add_zero] using h
  · have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ha hr) h0
    have h2 := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht.2)
    unfold blend
    linarith

theorem squeezed_mem (c : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    c + r * Real.arctan (x - c) ∈ Ioo (c - 2 * r) (c + 2 * r) := by
  have h := Real.arctan_mem_Ioo (x - c)
  have hp := Real.pi_le_four
  constructor <;> nlinarith [h.1, h.2]

/-- If the interval of radius `2r` around `c` lies in the convex set `W`, each blend maps `W`
into itself. -/
theorem blend_mem {c r t x : ℝ} {W : Set ℝ} (hW : W.OrdConnected) (hr : 0 < r)
    (hball : Ioo (c - 2 * r) (c + 2 * r) ⊆ W) (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ W) :
    blend c r t x ∈ W :=
  hW.convex hx (hball (squeezed_mem c hr x)) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- The inclusion of an open interval in a larger one is inverted up to isotopy through open
embeddings that fix a given point `c` of the smaller interval. -/
theorem exists_squeeze {U V : Opens ℝ} (h : U ≤ V) (hU : (U : Set ℝ).OrdConnected)
    (hV : (V : Set ℝ).OrdConnected) {c : ℝ} (hc : c ∈ U) :
    ∃ j : C(V, U), FixesPoint c j ∧
      (ContinuousMap.id U).HomotopicWith (j.comp ⟨Set.inclusion h, continuous_inclusion h⟩)
        (FixesPoint c) ∧
      (ContinuousMap.id V).HomotopicWith
        ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(U, V)).comp j) (FixesPoint c) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen c hc
  have hr : 0 < ε / 2 := half_pos hε
  have hb : Ioo (c - 2 * (ε / 2)) (c + 2 * (ε / 2)) ⊆ (U : Set ℝ) := by
    rw [show 2 * (ε / 2) = ε by ring, ← Real.ball_eq_Ioo]; exact hball
  have emb (W : Opens ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (W' : Opens ℝ)
      (f : C(W, W')) (hf : ∀ x, (f x : ℝ) = blend c (ε / 2) t x) : FixesPoint c f := by
    refine ⟨(IsOpenEmbedding.of_comp_iff f W'.isOpen.isOpenEmbedding_subtypeVal).1 ?_,
      fun x hx => by rw [hf, hx, blend_self]⟩
    refine Eq.mpr (congrArg IsOpenEmbedding (funext hf)) ?_
    exact (isOpenEmbedding_of_strictMono
      ((continuous_blend c _).comp (Continuous.prodMk_right t))
      (strictMono_blend c hr ht)).comp W.isOpen.isOpenEmbedding_subtypeVal
  have homotopy (W : Opens ℝ) (hW : (W : Set ℝ).OrdConnected)
      (hbW : Ioo (c - 2 * (ε / 2)) (c + 2 * (ε / 2)) ⊆ (W : Set ℝ)) (g : C(W, W))
      (hg : ∀ x, (g x : ℝ) = blend c (ε / 2) 1 x) :
      (ContinuousMap.id W).HomotopicWith g (FixesPoint c) := by
    refine ⟨
      { toFun := fun p => ⟨blend c (ε / 2) p.1 p.2, blend_mem hW hr hbW p.1.2 p.2.2⟩
        continuous_toFun := ((continuous_blend c _).comp (Continuous.prodMk
          (continuous_subtype_val.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (by
          show blend c (ε / 2) 0 x = x
          unfold blend; ring)
        map_one_left := fun x => Subtype.ext (hg x).symm
        prop' := fun t => emb W t t.2 W _ fun _ => rfl }⟩
  have hsq (x : ℝ) : blend c (ε / 2) 1 x ∈ (U : Set ℝ) := by
    simpa only [blend, sub_self, zero_mul, zero_add, one_mul] using
      hb (squeezed_mem c hr x)
  refine ⟨⟨fun x => ⟨blend c (ε / 2) 1 x, hsq x⟩, (((continuous_blend c _).comp
      (Continuous.prodMk_right 1)).comp continuous_subtype_val).subtype_mk _⟩,
    emb V 1 (right_mem_Icc.2 zero_le_one) U _ fun _ => rfl,
    homotopy U hU hb _ fun _ => rfl, homotopy V hV (hb.trans h) _ fun _ => rfl⟩

end IntervalSqueeze

end
