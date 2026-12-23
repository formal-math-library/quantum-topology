/-
The darts of a cable of a link diagram placed on the parallels of its components.
-/
import Canon.Lemmas.Diagram.CableFamilyDarts
import Canon.Lemmas.Diagram.ParallelFamily
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsErase

/-!
# A cable of a code on the parallels of its plane diagram

Let an oriented code `P` be placed on a plane diagram `D` by a marking, and let the parallels of
`D` form a grid.  For a number of copies of each component, the curves of the plane diagram `Dk`
are parallels of the components of `D`, at levels that grow with the number of the copy.  A
placement of the cable of `P` puts every dart at the crossing of the two parallels of its two
strands next to the dart of `P` beside which it runs.  The crossings of the cable are then the
crossings of `Dk`.

## Main definitions and results

* `Diagram.PD.IsFamilyPlacement`: the darts of the cable are placed on the parallels.
* `Diagram.PD.IsFamilyPlacement.bijOn`: the crossings of the cable are those of the parallels.
-/

open scoped ContDiff

namespace Diagram

namespace PD

variable {n M : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}

/-- In a marking, the parameters of a dart and of the next dart counterclockwise are the two
parameters of a crossing. -/
theorem IsMarking.isCrossingParam_rot (h : P.IsMarking o D comp par) (d : P.Dart) :
    D.IsCrossingParam (comp d) (comp (P.rot d)) (par d) (par (P.rot d)) := by
  refine ⟨(h.apply_dart_eq d).trans (h.apply_dart_eq (P.rot d)).symm, fun hs => ?_⟩
  have hi : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  rcases h.eq_or_eq_opp hs with e | e
  · exact (hi d.2).1 (congrArg Prod.snd e)
  · exact (hi d.2).2 (congrArg Prod.snd e)

/-- **A placement of a cable on the parallels.**  The code `P` is placed on the plane diagram `D`
by a marking whose components are matched by `e`; the curve `a` of `Dk` is the parallel of the
component `own a` of `D` at the level `lev a`, and it is the copy `num a` of that component, the
levels growing with the copies; every dart of the cable of `P` lies on the curve of its copy, at a
parameter within `δ` of that of the dart of `P` beside which it runs, at the same point as the
next dart counterclockwise. -/
structure IsFamilyPlacement (P : PD) (o : P.Orientation) (m : P.Component → ℕ)
    (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (z : Fin n → ℝ → ℝ)
    (ε₀ δ : ℝ) (e : P.Component ≃ Fin n) (own : Fin M → Fin n) (num : Fin M → ℕ)
    (lev : Fin M → ℝ) (Dk : PlaneDiagram M) (cp : (P.cable m).Dart → Fin M)
    (pr : (P.cable m).Dart → ℝ) : Prop where
  marking : P.IsMarking o D comp par
  grid : IsFamilyGrid D z ε₀ δ
  comp_eq : ∀ d, e (P.componentOf d) = comp d
  num_lt : ∀ a, num a < m (e.symm (own a))
  exists_copy : ∀ i j, j < m (e.symm i) → ∃ a, own a = i ∧ num a = j
  copy_ext : ∀ a b, own a = own b → num a = num b → a = b
  abs_le : ∀ a, |lev a| ≤ ε₀
  lev_lt : ∀ a b, own a = own b → num a < num b → lev a < lev b
  apply_eq : ∀ a t, Dk a t = parallel (D (own a)) (lev a) t
  own_cp : ∀ x, own (cp x) = comp (P.cableCoord m x).1
  num_cp : ∀ x, num (cp x) = P.cableIdx m o x
  abs_sub_lt : ∀ x, |pr x - par (P.cableCoord m x).1| < δ
  apply_rot : ∀ x, Dk (cp x) (pr x) = Dk (cp ((P.cable m).rot x)) (pr ((P.cable m).rot x))

namespace IsFamilyPlacement

variable {m : P.Component → ℕ} {z : Fin n → ℝ → ℝ} {ε₀ δ : ℝ} {e : P.Component ≃ Fin n}
  {own : Fin M → Fin n} {num : Fin M → ℕ} {lev : Fin M → ℝ} {Dk : PlaneDiagram M}
  {cp : (P.cable m).Dart → Fin M} {pr : (P.cable m).Dart → ℝ}
  (h : IsFamilyPlacement P o m D comp par z ε₀ δ e own num lev Dk cp pr)

include h

/-- The number of copies of the strand through a dart is that of its component. -/
theorem strandMult_eq (d : P.Dart) : P.strandMult m d = m (e.symm (comp d)) := by
  rw [← h.comp_eq d, Equiv.symm_apply_apply]
  rfl

/-- Two curves of one component at the same level are equal. -/
theorem eq_of_lev_eq {a b : Fin M} (ho : own a = own b) (hl : lev a = lev b) : a = b := by
  refine h.copy_ext a b ho ?_
  rcases lt_trichotomy (num a) (num b) with h1 | h1 | h1
  · exact absurd hl (h.lev_lt a b ho h1).ne
  · exact h1
  · exact absurd hl (h.lev_lt b a ho.symm h1).ne'

/-- The copy of a dart across a crossing is the same. -/
theorem cp_opp (x : (P.cable m).Dart) : cp ((P.cable m).opp x) = cp x := by
  refine h.copy_ext _ _ ?_ (by rw [h.num_cp, h.num_cp, cableIdx_opp])
  rw [h.own_cp, h.own_cp, cableCoord_opp]
  exact (h.marking.1 _).1

/-- The copy of the far end of an arc is the same. -/
theorem cp_edge (x : (P.cable m).Dart) : cp ((P.cable m).edge x) = cp x := by
  refine h.copy_ext _ _ ?_ (by rw [h.num_cp, h.num_cp, cableIdx_edge])
  have key : ∀ d, e.symm (comp d) = P.componentOf d := fun d => by
    rw [← h.comp_eq d, Equiv.symm_apply_apply]
  apply e.symm.injective
  rw [h.own_cp, h.own_cp, key, key]
  by_cases hs : (P.cableCoord m x).2.2 = 0
  · rw [P.cableCoord_edge_of_eq_zero m x hs]
    obtain ⟨t, -, -, -, hn⟩ :=
      P.nextInCable_spec m (P.cableCoord m x).1 (P.cableTriple_valid m x.1).inCable
    rw [hn, componentOf_edge]
    have hit : ∀ k d, P.componentOf (P.strandStep^[k] d) = P.componentOf d := fun k d => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', strandStep, componentOf_opp, componentOf_edge, ih]
    exact hit t _
  · rw [P.cableCoord_edge_of_ne_zero m x hs, componentOf_opp]

/-- The next dart counterclockwise is placed within `δ` of the next dart of the code. -/
theorem abs_sub_rot_lt (x : (P.cable m).Dart) :
    |pr ((P.cable m).rot x) - par (P.rot (P.cableCoord m x).1)| < δ := by
  have h1 := h.abs_sub_lt ((P.cable m).rot x)
  rw [cableCoord_rot] at h1
  split_ifs at h1 <;> exact h1

/-- The component of the curve of the next dart counterclockwise. -/
theorem own_cp_rot (x : (P.cable m).Dart) :
    own (cp ((P.cable m).rot x)) = comp (P.rot (P.cableCoord m x).1) := by
  rw [h.own_cp, cableCoord_rot]
  split_ifs <;> rfl

/-- The two parallels through the place of a dart of the cable meet there. -/
theorem parallel_eq (x : (P.cable m).Dart) :
    parallel (D (comp (P.cableCoord m x).1)) (lev (cp x)) (pr x) =
      parallel (D (comp (P.rot (P.cableCoord m x).1))) (lev (cp ((P.cable m).rot x)))
        (pr ((P.cable m).rot x)) := by
  rw [← h.own_cp, ← h.own_cp_rot, ← h.apply_eq, ← h.apply_eq]
  exact h.apply_rot x

/-- **The placement is unique.** -/
theorem eq_of_apply_eq (x : (P.cable m).Dart) {t t' : ℝ}
    (ht : |t - par (P.cableCoord m x).1| < δ) (ht' : |t' - par (P.rot (P.cableCoord m x).1)| < δ)
    (he : Dk (cp x) t = Dk (cp ((P.cable m).rot x)) t') :
    t = pr x ∧ t' = pr ((P.cable m).rot x) := by
  rw [h.apply_eq, h.apply_eq, h.own_cp, h.own_cp_rot] at he
  have hu := h.grid.existsUnique _ _ _ _ (h.marking.isCrossingParam_rot (P.cableCoord m x).1)
    (lev (cp x)) (lev (cp ((P.cable m).rot x))) (h.abs_le _) (h.abs_le _)
  have e := hu.unique (y₁ := (t, t')) (y₂ := (pr x, pr ((P.cable m).rot x)))
    ⟨ht, ht', he⟩ ⟨h.abs_sub_lt x, h.abs_sub_rot_lt x, h.parallel_eq x⟩
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- The two darts of a strand through a crossing of the cable have the same parameter. -/
theorem pr_opp (x : (P.cable m).Dart) : pr ((P.cable m).opp x) = pr x := by
  have hro : (P.cable m).rot ((P.cable m).opp x) = (P.cable m).opp ((P.cable m).rot x) :=
    Prod.ext rfl (add_right_comm x.2 2 1)
  have hro' : P.rot (P.opp (P.cableCoord m x).1) = P.opp (P.rot (P.cableCoord m x).1) :=
    Prod.ext rfl (add_right_comm (P.cableCoord m x).1.2 2 1)
  have h1 := h.abs_sub_lt ((P.cable m).opp x)
  rw [cableCoord_opp, (h.marking.1 _).2] at h1
  have h2 := h.abs_sub_rot_lt ((P.cable m).opp x)
  rw [cableCoord_opp, hro', (h.marking.1 _).2] at h2
  have h3 := h.apply_rot ((P.cable m).opp x)
  rw [hro, h.cp_opp, h.cp_opp, ← hro] at h3
  exact (h.eq_of_apply_eq x h1 h2 h3).1

/-- Two parameters in the windows of two darts that differ by a multiple of the period: the darts
sit at the same parameter point. -/
theorem sameParam_of_abs_sub_lt {d d' : P.Dart} {t t' : ℝ} (hc : comp d = comp d')
    (ht : |t - par d| < δ) (ht' : |t' - par d'| < δ) {k : ℤ}
    (hk : t - t' = k * (2 * Real.pi)) : SameParam (comp d) (comp d') (par d) (par d') := by
  refine ⟨hc, k, ?_⟩
  by_contra hne
  have hx := h.marking.isCrossingParam_rot d'
  have h2 : D.IsCrossingParam (comp d) (comp (P.rot d')) (par d' + k * (2 * Real.pi))
      (par (P.rot d')) := by
    rw [hc]
    have hs : SameParam (comp d') (comp d') (par d' + k * (2 * Real.pi)) (par d') :=
      ⟨rfl, k, by ring⟩
    exact ⟨(D.apply_eq_of_sameParam hs).trans hx.1, fun h' => hx.2 (hs.symm.trans h')⟩
  have h3 := h.grid.separated _ _ _ _ _ _ _ (h.marking.isCrossingParam_rot d) h2
    (fun e => hne (by linarith))
  have h4 := abs_lt.1 ht
  have h5 := abs_lt.1 ht'
  have h6 : |par d - (par d' + k * (2 * Real.pi))| < 2 * δ := by
    rw [abs_lt]
    constructor <;> linarith
  linarith [h.grid.δ_pos]

/-- A dart of the cable and the next one counterclockwise are at different parameter points. -/
theorem not_sameParam (x : (P.cable m).Dart) :
    ¬ SameParam (cp x) (cp ((P.cable m).rot x)) (pr x) (pr ((P.cable m).rot x)) := by
  rintro ⟨hcp, k, hk⟩
  have hc : comp (P.cableCoord m x).1 = comp (P.rot (P.cableCoord m x).1) := by
    rw [← h.own_cp, ← h.own_cp_rot, hcp]
  exact (h.marking.isCrossingParam_rot _).2
    (h.sameParam_of_abs_sub_lt hc (h.abs_sub_lt x) (h.abs_sub_rot_lt x) hk)

/-- The two parameters of a crossing of the parallels are close to those of a crossing of `D`. -/
theorem exists_window {a b : Fin M} {t t' : ℝ} (he : Dk a t = Dk b t')
    (hne : ¬ SameParam a b t t') :
    ∃ u v, D.IsCrossingParam (own a) (own b) u v ∧ |t - u| < δ ∧ |t' - v| < δ := by
  rw [h.apply_eq, h.apply_eq] at he
  rcases h.grid.complete _ _ _ _ _ _ (h.abs_le a) (h.abs_le b) he with ⟨hs, hsp⟩ | hw
  · exact absurd ⟨h.eq_of_lev_eq hsp.1 hs, hsp.2⟩ hne
  · exact hw

/-- **Every crossing in a window is the place of a dart.** -/
theorem exists_dart_of_apply_eq {d : P.Dart} {a b : Fin M} {t t' : ℝ} (hd : own a = comp d)
    (ht : |t - par d| < δ) (he : Dk a t = Dk b t') (hne : ¬ SameParam a b t t') :
    ∃ y : (P.cable m).Dart, (P.cableCoord m y).1 = d ∧ cp y = a ∧
      cp ((P.cable m).rot y) = b ∧ pr y = t := by
  obtain ⟨u, v, huv, htu, htv⟩ := h.exists_window he hne
  rw [hd] at huv
  have hx := h.marking.isCrossingParam_rot d
  have hu : u = par d := by
    by_contra hne'
    have h3 := h.grid.separated _ _ _ _ _ _ _ huv hx hne'
    have h4 := abs_lt.1 htu
    have h5 := abs_lt.1 ht
    have h6 : |u - par d| < 2 * δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [h.grid.δ_pos]
  rw [hu] at huv
  obtain ⟨hob, k, hk⟩ := huv.sameParam hx
  obtain ⟨y, hy1, hy2, hy3⟩ := P.exists_cableIdx_eq m o d (i := num a) (j := num b)
    (by rw [h.strandMult_eq, ← hd]; exact h.num_lt a)
    (by rw [h.strandMult_eq, ← hob]; exact h.num_lt b)
  have ha : cp y = a := h.copy_ext _ _ (by rw [h.own_cp, hy1, hd]) (by rw [h.num_cp, hy2])
  have hb : cp ((P.cable m).rot y) = b :=
    h.copy_ext _ _ (by rw [h.own_cp_rot, hy1, hob]) (by rw [h.num_cp, hy3])
  refine ⟨y, hy1, ha, hb, ?_⟩
  have ht2 : |t' - k * (2 * Real.pi) - par (P.rot (P.cableCoord m y).1)| < δ := by
    rw [hy1, show t' - k * (2 * Real.pi) - par (P.rot d) = t' - v by linarith]
    exact htv
  have he' : Dk (cp y) t = Dk (cp ((P.cable m).rot y)) (t' - k * (2 * Real.pi)) := by
    rw [ha, hb, he]
    exact Dk.apply_eq_of_sameParam ⟨rfl, k, by ring⟩
  exact (h.eq_of_apply_eq y (by rw [hy1]; exact ht) ht2 he').1.symm

/-- The four darts at a crossing of the cable sit at one point. -/
theorem apply_dart_eq (x : (P.cable m).Dart) :
    Dk (cp x) (pr x) = Dk (cp (x.1, 0)) (pr (x.1, 0)) := by
  obtain ⟨q, i⟩ := x
  have hf : ∀ j : ZMod 4, Dk (cp (q, j)) (pr (q, j)) = Dk (cp (q, j + 1)) (pr (q, j + 1)) :=
    fun j => h.apply_rot (q, j)
  have h3 := hf 3
  have h2 := hf 2
  have h1 := hf 1
  fin_cases i
  · rfl
  · exact h1.trans (h2.trans h3)
  · exact h2.trans h3
  · exact h3

/-- Every crossing of the parallels on a curve is the place of a dart of that curve. -/
theorem exists_dart {a : Fin M} {t : ℝ} (ht : Dk a t ∈ Dk.crossings) :
    ∃ y : (P.cable m).Dart, SameParam (cp y) a (pr y) t := by
  obtain ⟨b, t', he, hne⟩ : ∃ b t', Dk a t = Dk b t' ∧ ¬ SameParam a b t t' := by
    obtain ⟨i', j', s', t', h1, h2, hne⟩ := ht
    by_cases hs : SameParam a i' t s'
    · exact ⟨j', t', h2.symm, fun h3 => hne (hs.symm.trans h3)⟩
    · exact ⟨i', s', h1.symm, hs⟩
  obtain ⟨u, v, huv, htu, -⟩ := h.exists_window he hne
  obtain ⟨d, ⟨hd, k, hk⟩, -⟩ :=
    h.marking.exists_dart (D.mem_crossings huv.1 huv.2) true
  have hw : |t + k * (2 * Real.pi) - par d| < δ := by
    rw [show t + k * (2 * Real.pi) - par d = t - u by linarith]
    exact htu
  have he' : Dk a (t + k * (2 * Real.pi)) = Dk b t' := by
    rw [← he]
    exact Dk.apply_eq_of_sameParam ⟨rfl, k, by ring⟩
  obtain ⟨y, -, hy2, -, hy4⟩ := h.exists_dart_of_apply_eq hd.symm hw he'
    (fun ⟨h1, l, hl⟩ => hne ⟨h1, l - k, by push_cast; linarith⟩)
  exact ⟨y, hy2, k, by rw [hy4]; ring⟩

/-- **The crossings of the cable are the crossings of the parallels.** -/
theorem bijOn :
    Set.BijOn (fun q => Dk (cp (q, 0)) (pr (q, 0))) Set.univ Dk.crossings := by
  refine ⟨fun q _ => Dk.mem_crossings (h.apply_rot (q, 0)) (h.not_sameParam (q, 0)),
    fun q _ q' _ he => ?_, fun p hp => ?_⟩
  · have e := h.apply_rot (q, 0)
    have hne := h.not_sameParam (q, 0)
    have hkey : ∀ {x : (P.cable m).Dart}, SameParam (cp (q', 0)) (cp x) (pr (q', 0)) (pr x) →
        (P.cableCoord m (q', 0)).1 = (P.cableCoord m x).1 ∨
          (P.cableCoord m (q', 0)).1 = P.opp (P.cableCoord m x).1 := by
      rintro x ⟨h1, k, hk⟩
      rcases h.marking.eq_or_eq_opp (h.sameParam_of_abs_sub_lt
        (by rw [← h.own_cp, ← h.own_cp, h1]) (h.abs_sub_lt (q', 0)) (h.abs_sub_lt x) hk) with
        e1 | e1
      · exact Or.inl e1.symm
      · exact Or.inr (by rw [e1, P.opp_opp])
    rcases Dk.sameParam_or_sameParam e he.symm hne with h1 | h1
    · rcases hkey h1 with e1 | e1
      · have e' : Dk (cp ((P.cable m).rot (q', 0))) (pr ((P.cable m).rot (q', 0))) =
            Dk (cp (q, 0)) (pr (q, 0)) := (h.apply_rot (q', 0)).symm.trans he.symm
        rcases Dk.sameParam_or_sameParam e e' hne with h2 | h2
        · exact absurd (h1.trans h2.symm) (h.not_sameParam (q', 0))
        · exact congrArg Prod.fst (cableIdx_ext o e1.symm
            (by rw [← h.num_cp, ← h.num_cp, h1.1]) (by rw [← h.num_cp, ← h.num_cp, h2.1]))
      · exact absurd (congrArg Prod.snd e1) (by show (0 : ZMod 4) ≠ 0 + 2; decide)
    · rcases hkey h1 with e1 | e1
      · have e2 := congrArg Prod.snd e1
        rw [cableCoord_rot] at e2
        split_ifs at e2 <;> exact absurd e2 (by show (0 : ZMod 4) ≠ 0 + 1; decide)
      · have e2 := congrArg Prod.snd e1
        rw [cableCoord_rot] at e2
        split_ifs at e2 <;> exact absurd e2 (by show (0 : ZMod 4) ≠ 0 + 1 + 2; decide)
  · obtain ⟨i, j, s, t, h1, h2, hne⟩ := hp
    obtain ⟨y, hy⟩ := h.exists_dart (Dk.mem_crossings (h1.trans h2.symm) hne)
    refine ⟨y.1, Set.mem_univ _, ?_⟩
    change Dk (cp (y.1, 0)) (pr (y.1, 0)) = p
    rw [← h.apply_dart_eq y, Dk.apply_eq_of_sameParam hy, h1]

end IsFamilyPlacement

end PD

end Diagram
