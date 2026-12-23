/-
Functions that are cut into pieces by transfers between test spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting

/-!
# Cutting functions into pieces

The functions on a space are multiplied by a cut-off and, near each of finitely many ends, carried
to a model of the end.  If the parts can be glued, the operators on the space split into an operator
on the space and operators on the models as soon as the parts of order zero nearly correspond.

## Main definitions

* `FarFloer.Taubes.TestSpace.Cuts 𝒳 𝒴 κ`: transfers that cut and glue.
* `FarFloer.Taubes.TestSpace.Cuts.pieces`: the maps between Banach spaces.

## Main results

* `FarFloer.Taubes.TestSpace.Cuts.isBoundedBy`, `FarFloer.Taubes.TestSpace.Cuts.isSplit`
-/

open Filter Set Topology
open FurtherProofs.InstantonKnot (Pieces)

noncomputable section

namespace FarFloer.Taubes.TestSpace

variable {X Y : Type*} {𝒳 : TestSpace X} {𝒴 : TestSpace Y}

namespace Transfer

variable (t : Transfer 𝒳 𝒴) {c : ℝ}

/-- The size of a transfer. -/
structure IsBoundedBy (c : ℝ) : Prop where
  norm_m_le (y : Y) : ‖t.m y‖ ≤ c
  norm_n_le (y : Y) : ‖t.n y‖ ≤ c
  norm_q_le (y : Y) : ‖t.q y‖ ≤ c

variable {t}

theorem IsBoundedBy.norm_onValues_le (h : t.IsBoundedBy c) (hc : 0 ≤ c) (g : 𝒳.values) :
    ‖t.onValues g‖ ≤ c * ‖g‖ :=
  (norm_value_le (by positivity)).2 fun y => by
    rw [onValues_apply]
    exact ((t.n y).le_of_opNorm_le (h.norm_n_le y) _).trans
      (mul_le_mul_of_nonneg_left (g.1.norm_apply_le _) hc)

theorem IsBoundedBy.norm_onFields_le (h : t.IsBoundedBy c) (hc : 0 ≤ c) (w : 𝒳.fields) :
    ‖t.onFields w‖ ≤ 2 * c * ‖w‖ :=
  (norm_le (by positivity)).2 fun y => by
    have h1 := mul_le_mul_of_nonneg_left (norm_fst_apply_le w (t.map y)) hc
    have h2 := mul_le_mul_of_nonneg_left (norm_snd_apply_le w (t.map y)) hc
    have h3 := mul_nonneg hc (norm_nonneg w)
    rw [onFields_fst_apply, onFields_snd_apply]
    refine ⟨((t.m y).le_of_opNorm_le (h.norm_m_le y) _).trans (by linarith),
      (norm_add_le _ _).trans ?_⟩
    linarith [(t.n y).le_of_opNorm_le (h.norm_n_le y) (w.1.2 (t.map y)),
      (t.q y).le_of_opNorm_le (h.norm_q_le y) (w.1.1 (t.map y))]

end Transfer

variable {κ : Type*} [Fintype κ]

variable (𝒳 𝒴 κ) in
/-- Transfers that cut functions on a space into a part on the space and parts on models of its
ends, and glue such parts. -/
structure Cuts where
  /-- The part on the space. -/
  keep : Transfer 𝒳 𝒳
  /-- The parts on the models of the ends. -/
  cut (k : κ) : Transfer 𝒳 𝒴
  /-- Gluing the parts on the models. -/
  glue (k : κ) : Transfer 𝒴 𝒳
  sum_m {f : X → ℂ} (hf : f ∈ 𝒳.tests) (x : X) :
    keep.m x (keep.m (keep.map x) (f (keep.map (keep.map x)))) +
      ∑ k, (glue k).m x ((cut k).m ((glue k).map x) (f ((cut k).map ((glue k).map x)))) = f x
  sum_n {f : X → ℂ} (hf : f ∈ 𝒳.tests) (x : X) :
    keep.n x (keep.n (keep.map x) (f (keep.map (keep.map x)))) +
      ∑ k, (glue k).n x ((cut k).n ((glue k).map x) (f ((cut k).map ((glue k).map x)))) = f x

namespace Cuts

variable (C : Cuts 𝒳 𝒴 κ)

private theorem glue_cut (u : 𝒳.fields) : C.keep.onFields (C.keep.onFields u) +
    ∑ k, (C.glue k).onFields ((C.cut k).onFields u) = u := by
  have h : C.keep.onFields ∘L C.keep.onFields +
      ∑ k, (C.glue k).onFields ∘L (C.cut k).onFields = .id ℝ 𝒳.fields := by
    refine ContinuousLinearMap.coeFn_injective (denseRange_graph.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun f => ?_))
    simp only [Function.comp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, Transfer.onFields_graph]
    refine Subtype.ext ?_
    rw [Submodule.coe_add, Submodule.coe_sum]
    refine ((map_add 𝒳.graph _ _).trans (congrArg _ (map_sum 𝒳.graph _ _))).symm.trans
      (congrArg 𝒳.graph (Subtype.ext (funext fun x => ?_)))
    refine Eq.trans ?_ (C.sum_m f.2 x)
    rw [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
  simpa using DFunLike.congr_fun h u

private theorem glueF_cutF (w : 𝒳.values) : C.keep.onValues (C.keep.onValues w) +
    ∑ k, (C.glue k).onValues ((C.cut k).onValues w) = w := by
  have h : C.keep.onValues ∘L C.keep.onValues +
      ∑ k, (C.glue k).onValues ∘L (C.cut k).onValues = .id ℝ 𝒳.values := by
    refine ContinuousLinearMap.coeFn_injective (denseRange_value.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun f => ?_))
    refine Subtype.ext (BoundedMap.ext fun x => Eq.trans ?_ (C.sum_n f.2 x))
    simp only [Function.comp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, Submodule.coe_add,
      Submodule.coe_sum, BoundedMap.add_apply, BoundedMap.sum_apply]
    rfl
  simpa using DFunLike.congr_fun h w

/-- **Cutting and gluing** the elements of the Banach spaces. -/
def pieces : Pieces 𝒳.fields 𝒳.values (𝒳.fields × (κ → 𝒴.fields)) (𝒳.values × (κ → 𝒴.values)) where
  cut := C.keep.onFields.prod (.pi fun k => (C.cut k).onFields)
  cutF := C.keep.onValues.prod (.pi fun k => (C.cut k).onValues)
  glue := C.keep.onFields ∘L .fst ℝ 𝒳.fields (κ → 𝒴.fields) +
    (∑ k, (C.glue k).onFields ∘L .proj k) ∘L .snd ℝ 𝒳.fields (κ → 𝒴.fields)
  glueF := C.keep.onValues ∘L .fst ℝ 𝒳.values (κ → 𝒴.values) +
    (∑ k, (C.glue k).onValues ∘L .proj k) ∘L .snd ℝ 𝒳.values (κ → 𝒴.values)
  glue_cut u := by simpa using C.glue_cut u
  glueF_cutF w := by simpa using C.glueF_cutF w

theorem pieces_glue_apply (v : 𝒳.fields × (κ → 𝒴.fields)) : C.pieces.glue v =
    C.keep.onFields v.1 + ∑ k, (C.glue k).onFields (v.2 k) := by
  simp [pieces]

theorem pieces_glueF_apply (w : 𝒳.values × (κ → 𝒴.values)) : C.pieces.glueF w =
    C.keep.onValues w.1 + ∑ k, (C.glue k).onValues (w.2 k) := by
  simp [pieces]

/-- Cutting and gluing test functions with their derivatives. -/
theorem exists_cut_glue (f : 𝒳.tests) (g : κ → 𝒴.tests) : ∃ (f' : 𝒳.tests) (g' : κ → 𝒴.tests),
    C.pieces.cut (C.pieces.glue (𝒳.inFields f, fun k => 𝒴.inFields (g k))) =
        (𝒳.inFields f', fun k => 𝒴.inFields (g' k)) ∧
      (∀ x, f'.1 x = C.keep.m x (C.keep.m (C.keep.map x) (f.1 (C.keep.map (C.keep.map x))) +
        ∑ k, (C.glue k).m (C.keep.map x) ((g k).1 ((C.glue k).map (C.keep.map x))))) ∧
      ∀ k y, (g' k).1 y = (C.cut k).m y (C.keep.m ((C.cut k).map y)
        (f.1 (C.keep.map ((C.cut k).map y))) + ∑ j, (C.glue j).m ((C.cut k).map y)
          ((g j).1 ((C.glue j).map ((C.cut k).map y)))) := by
  set u : 𝒳.tests := ⟨_, C.keep.mem f.2⟩ + ∑ k, ⟨_, (C.glue k).mem (g k).2⟩ with hu
  have h1 (x : X) : u.1 x = C.keep.m x (f.1 (C.keep.map x)) +
      ∑ k, (C.glue k).m x ((g k).1 ((C.glue k).map x)) := by
    rw [hu, Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
  have h2 : C.pieces.glue (𝒳.inFields f, fun k => 𝒴.inFields (g k)) = 𝒳.inFields u := by
    rw [pieces_glue_apply, hu, map_add, map_sum]
    exact congrArg₂ (· + ·) (C.keep.onFields_graph f)
      (Finset.sum_congr rfl fun k _ => (C.glue k).onFields_graph (g k))
  refine ⟨⟨_, C.keep.mem u.2⟩, fun k => ⟨_, (C.cut k).mem u.2⟩, ?_, fun x => ?_, fun k y => ?_⟩
  · rw [h2]
    exact Prod.ext (C.keep.onFields_graph u) (funext fun k => (C.cut k).onFields_graph u)
  · exact congrArg (C.keep.m x) (h1 _)
  · exact congrArg ((C.cut k).m y) (h1 _)

/-- Cutting and gluing test functions. -/
theorem cutF_glueF_apply (f : 𝒳.tests) (g : κ → 𝒴.tests) :
    (∀ x, (C.pieces.cutF (C.pieces.glueF (𝒳.inValues f, fun k => 𝒴.inValues (g k)))).1.1 x =
      C.keep.n x (C.keep.n (C.keep.map x) (f.1 (C.keep.map (C.keep.map x))) +
        ∑ k, (C.glue k).n (C.keep.map x) ((g k).1 ((C.glue k).map (C.keep.map x))))) ∧
      ∀ k y, ((C.pieces.cutF (C.pieces.glueF (𝒳.inValues f, fun k => 𝒴.inValues (g k)))).2 k).1 y =
        (C.cut k).n y (C.keep.n ((C.cut k).map y) (f.1 (C.keep.map ((C.cut k).map y))) +
          ∑ j, (C.glue j).n ((C.cut k).map y) ((g j).1 ((C.glue j).map ((C.cut k).map y)))) := by
  have h (x : X) : (C.pieces.glueF (𝒳.inValues f, fun k => 𝒴.inValues (g k))).1 x =
      C.keep.n x (f.1 (C.keep.map x)) + ∑ k, (C.glue k).n x ((g k).1 ((C.glue k).map x)) := by
    rw [pieces_glueF_apply, Submodule.coe_add, Submodule.coe_sum, BoundedMap.add_apply,
      BoundedMap.sum_apply]
    rfl
  exact ⟨fun x => congrArg (C.keep.n x) (h _), fun k y => congrArg ((C.cut k).n y) (h _)⟩

variable {C} {c ε : ℝ}

private theorem norm_add_sum_le {V : Type*} [SeminormedAddCommGroup V] {a : V} {b : κ → V}
    (ha : ‖a‖ ≤ c) (hb : ∀ k, ‖b k‖ ≤ c) : ‖a + ∑ k, b k‖ ≤ c * (1 + Fintype.card κ) := by
  refine (norm_add_le_of_le ha (norm_sum_le_of_le _ fun k _ => hb k)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Bounded transfers cut and glue with a bound. -/
theorem isBoundedBy (hc : 0 ≤ c) (hk : C.keep.IsBoundedBy c) (hcut : ∀ k, (C.cut k).IsBoundedBy c)
    (hglue : ∀ k, (C.glue k).IsBoundedBy c) :
    C.pieces.IsBoundedBy (2 * c * (1 + Fintype.card κ)) := by
  have h0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have h1 : 2 * c ≤ 2 * c * (1 + Fintype.card κ) := by nlinarith
  refine ⟨fun u => ?_, fun w => ?_, fun v => ?_, fun w => ?_⟩
  · refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_⟩
    · exact (hk.norm_onFields_le hc u).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
    · exact ((hcut k).norm_onFields_le hc u).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
  · have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    have h3 := mul_nonneg hc (norm_nonneg w)
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_⟩
    · exact (hk.norm_onValues_le hc w).trans (by linarith)
    · exact ((hcut k).norm_onValues_le hc w).trans (by linarith)
  · rw [pieces_glue_apply, mul_right_comm]
    exact norm_add_sum_le ((hk.norm_onFields_le hc _).trans (mul_le_mul_of_nonneg_left
      (norm_fst_le v) (by positivity))) fun k => ((hglue k).norm_onFields_le hc _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.2 k).trans (norm_snd_le v)) (by positivity))
  · rw [pieces_glueF_apply, mul_right_comm]
    have h2 := mul_nonneg hc (norm_nonneg w)
    refine norm_add_sum_le ((hk.norm_onValues_le hc _).trans ((mul_le_mul_of_nonneg_left
      (norm_fst_le w) hc).trans (by linarith))) fun k => ((hglue k).norm_onValues_le hc _).trans
        ((mul_le_mul_of_nonneg_left ((norm_le_pi_norm w.2 k).trans (norm_snd_le w)) hc).trans
          (by linarith))

/-- **Operators split** if their parts of order zero nearly correspond. -/
theorem isSplit {A A₀ : 𝒳.potentials} {B : κ → 𝒴.potentials} (hε : 0 ≤ ε)
    (hk : ∀ x, (∃ f ∈ 𝒳.tests, f (C.keep.map x) ≠ 0) →
      ‖C.keep.defect A A₀ x‖ ≤ ε ∧ ‖C.keep.defect A₀ A x‖ ≤ ε)
    (hcut : ∀ k y, ‖(C.cut k).defect A (B k) y‖ ≤ ε)
    (hglue : ∀ k x, ‖(C.glue k).defect (B k) A x‖ ≤ ε) :
    C.pieces.IsSplit (𝒳.operator A)
      ((𝒳.operator A₀).prodMap (.piMap fun k => 𝒴.operator (B k))) (ε * (1 + Fintype.card κ)) where
  comm_cut u := by
    have h0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    have h1 : ε * ‖u‖ ≤ ε * (1 + Fintype.card κ) * ‖u‖ := by
      have := mul_nonneg (mul_nonneg hε h0) (norm_nonneg u)
      linarith
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_⟩
    · exact (Transfer.norm_operator_sub_le _ hε (fun x hx => (hk x hx).1) u).trans h1
    · exact (Transfer.norm_operator_sub_le _ hε (fun y _ => hcut k y) u).trans h1
  comm_glue v := by
    have h1 : 𝒳.operator A (C.pieces.glue v) - C.pieces.glueF
        ((𝒳.operator A₀).prodMap (.piMap fun k => 𝒴.operator (B k)) v) =
          (𝒳.operator A (C.keep.onFields v.1) - C.keep.onValues (𝒳.operator A₀ v.1)) +
            ∑ k, (𝒳.operator A ((C.glue k).onFields (v.2 k)) -
              (C.glue k).onValues (𝒴.operator (B k) (v.2 k))) := by
      rw [pieces_glue_apply, pieces_glueF_apply, map_add, map_sum, Finset.sum_sub_distrib]
      exact add_sub_add_comm _ _ _ _
    rw [h1, mul_right_comm]
    exact norm_add_sum_le ((Transfer.norm_operator_sub_le _ hε (fun x hx => (hk x hx).2) _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) hε)) fun k =>
        (Transfer.norm_operator_sub_le _ hε (fun x _ => hglue k x) _).trans
          (mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.2 k).trans (norm_snd_le v)) hε)

end Cuts

end FarFloer.Taubes.TestSpace
