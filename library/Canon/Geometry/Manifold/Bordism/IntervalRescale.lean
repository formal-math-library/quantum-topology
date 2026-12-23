import Canon.Geometry.Manifold.Bordism.Interval

/-!
# Rescaling tuples of ordered intervals to the unit interval

The affine map that sends the box of a tuple of ordered closed intervals to the unit interval,
the tuple rescaled by it, the simplicial space of the tuples whose box is the unit interval, and
the rescaling of the open box of a tuple in several directions onto the open unit cube.
-/

open CategoryTheory Opposite Set
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace Bordism

namespace OrderedIntervals

variable {k m : ℕ}

/-- The affine map `ℝ → ℝ`, `t ↦ (t - a₀) / (b_k - a₀)`, sending `a₀ ↦ 0` and `b_k ↦ 1`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.11.
Catalogue: qt-def-box-rescaling-map. -/
def rescaleMap (x : OrderedIntervals k) (t : ℝ) : ℝ :=
  (t - (x.1 0).1) / ((x.1 (Fin.last k)).2 - (x.1 0).1)

/-- The tuple `ρ(I₀ ≤ ⋯ ≤ I_k)`: every endpoint moved by `rescaleMap`, so `a₀ = 0`, `b_k = 1`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.5, unnumbered.
Catalogue: qt-def-int-0-1-closed-intervals-in-0-1. -/
def rescale (x : OrderedIntervals k) : OrderedIntervals k :=
  ⟨fun j => (x.rescaleMap (x.1 j).1, x.rescaleMap (x.1 j).2), by
    have hw : 0 < (x.1 (Fin.last k)).2 - (x.1 0).1 :=
      sub_pos.2 ((x.2.2.1 (Fin.zero_le _)).trans_lt (x.2.1 _))
    have hm : StrictMono x.rescaleMap := fun s t h => div_lt_div_of_pos_right (by linarith) hw
    exact ⟨fun j => hm (x.2.1 j), hm.monotone.comp x.2.2.1, hm.monotone.comp x.2.2.2⟩⟩

end OrderedIntervals

/-- `Int^{(0,1)}_•`: the subspaces `a₀ = 0`, `b_k = 1` of `Int^c_k`; `g : [m] → [k]` reindexes and
then rescales by `ρ_g`, the affine map sending `a_{g(0)} ↦ 0` and `b_{g(m)} ↦ 1`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.5, unnumbered.
Catalogue: qt-def-int-0-1-closed-intervals-in-0-1. -/
def unitIntervalSpaces : SimplicialObject TopCat.{0} where
  obj k := TopCat.of {x : OrderedIntervals k.unop.len // (x.1 0).1 = 0 ∧ (x.1 (Fin.last _)).2 = 1}
  map {k m} g := TopCat.ofHom
    { toFun := fun x => ⟨(OrderedIntervals.reindex g.unop.toOrderHom x.1).rescale, by
        have h := sub_ne_zero.2 ((((OrderedIntervals.reindex g.unop.toOrderHom x.1).2.2.1
          (Fin.zero_le (Fin.last _))).trans_lt
          ((OrderedIntervals.reindex g.unop.toOrderHom x.1).2.1 (Fin.last _)))).ne'
        exact ⟨by simp only [OrderedIntervals.rescale, OrderedIntervals.rescaleMap, sub_self,
          zero_div], div_self h⟩⟩
      continuous_toFun := by
        have hc : ∀ j, Continuous fun y : OrderedIntervals m.unop.len => y.1 j :=
          fun j => (continuous_apply j).comp continuous_subtype_val
        have h0 := continuous_fst.comp (hc 0)
        have hw := (continuous_snd.comp (hc (Fin.last _))).sub h0
        have hne : ∀ y : OrderedIntervals m.unop.len, (y.1 (Fin.last _)).2 - (y.1 0).1 ≠ 0 :=
          fun y => sub_ne_zero.2 ((y.2.2.1 (Fin.zero_le _)).trans_lt (y.2.1 _)).ne'
        have hr : Continuous (OrderedIntervals.rescale : OrderedIntervals m.unop.len → _) :=
          Continuous.subtype_mk (continuous_pi fun j =>
            .prodMk (.div ((continuous_fst.comp (hc j)).sub h0) hw hne)
              (.div ((continuous_snd.comp (hc j)).sub h0) hw hne)) _
        exact Continuous.subtype_mk (hr.comp ((OrderedIntervals.reindex _).continuous.comp
          continuous_subtype_val)) _ }
  map_id k := by
    ext ⟨x, h0, h1⟩ : 2
    refine Subtype.ext (funext fun j => ?_)
    simp only [OrderedIntervals.rescale, OrderedIntervals.rescaleMap, OrderedIntervals.reindex,
      unop_id, SimplexCategory.id_toOrderHom, OrderHom.id_coe, CompTriple.comp_eq,
      Subtype.coe_eta, ContinuousMap.coe_mk, ConcreteCategory.hom_ofHom, h0, sub_zero, h1,
      div_one, Prod.mk.eta, TopCat.hom_id, ContinuousMap.id_apply]
  map_comp {k m p} f g := by
    ext ⟨x, h0, h1⟩ : 2
    refine Subtype.ext (funext fun j => ?_)
    have hw : (x.1 (f.unop.toOrderHom (Fin.last _))).2 - (x.1 (f.unop.toOrderHom 0)).1 ≠ 0 :=
      sub_ne_zero.2 ((x.2.2.1 (f.unop.toOrderHom.monotone (Fin.zero_le _))).trans_lt
        (x.2.1 _)).ne'
    simp only [OrderedIntervals.rescale, OrderedIntervals.rescaleMap, OrderedIntervals.reindex]
    simp only [unop_comp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      ContinuousMap.coe_mk, Function.comp_apply, ConcreteCategory.hom_ofHom, TopCat.hom_comp,
      ContinuousMap.comp_apply, div_sub_div_same, sub_sub_sub_cancel_right,
      div_div_div_cancel_right₀ hw]

/-- The box rescaling map `ρ(I) : B(I) → (0,1)^n`, the product over the coordinates of the affine
maps sending `a^i_0 ↦ 0` and `b^i_{k_i} ↦ 1`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.11.
Catalogue: qt-def-box-rescaling-map. -/
def boxRescaling {n : ℕ} {k : Fin n → ℕ} (x : ∀ i, OrderedIntervals (k i)) :
    C(boxSet x, univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1) where
  toFun p := ⟨fun i => (x i).box.rescaleMap (p.1 i), fun i _ => by
    have h := p.2 i (mem_univ i)
    have hw := sub_pos.2 ((x i).box.2.1 0)
    exact ⟨div_pos (sub_pos.2 h.1) hw, (div_lt_one hw).2 (sub_lt_sub_right h.2 _)⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => Continuous.div_const
    (((continuous_apply i).comp continuous_subtype_val).sub continuous_const) _) _

end Bordism
