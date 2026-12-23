/-
A cable of the code of a link diagram is the code of the parallels of its components.
-/
import Canon.Lemmas.Diagram.CableFamilyGrid

/-!
# A cable of a code is the code of the parallels

Let an oriented code `P` be placed on a plane diagram `D` by a marking and let the parallels of
`D` form a grid.  For any numbers of copies of the components, the cable of `P`, directed along
`P`, is the code of the plane diagram of the corresponding parallels.

## Main results

* `Diagram.PD.IsFamilyPlacement.exists_next`: the arcs of the cable follow the parallels.
* `Diagram.PD.IsFamilyPlacement.isMarking`: a placement is a marking.
* `Diagram.PD.IsMarking.presents_cable_family`: the cable presents the diagram of the parallels.
-/

open scoped ContDiff

namespace Diagram

namespace PD

variable {n M : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}

/-- Along a strand that leaves a kept crossing, up to the next kept crossing, only crossings are
passed that are not kept in the cable. -/
theorem IsMarking.exists_walk (h : P.IsMarking o D comp par) (m : P.Component → ℕ) {d : P.Dart}
    (hd : o.out d = true) (hk : P.InCable m d.1) :
    ∃ θ > 0, SameParam (comp (P.nextInCable m d)) (comp d) (par (P.nextInCable m d)) (par d + θ) ∧
      ∀ τ ∈ Set.Ioo 0 θ, ∀ d', SameParam (comp d') (comp d) (par d') (par d + τ) →
        ¬ P.InCable m d'.1 := by
  obtain ⟨t, -, hmin, -, hnext⟩ := P.nextInCable_spec m d hk
  have walk : ∀ k ≤ t, ∃ θ > 0,
      SameParam (comp (P.edge (P.strandStep^[k] d))) (comp d)
        (par (P.edge (P.strandStep^[k] d))) (par d + θ) ∧
      ∀ τ ∈ Set.Ioo 0 θ, ∀ d', SameParam (comp d') (comp d) (par d') (par d + τ) →
        ¬ P.InCable m d'.1 := by
    intro k hk'
    induction k with
    | zero =>
      obtain ⟨θ, hθ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
      refine ⟨θ, hθ, hs, fun τ hτ d' hd' => absurd ?_ (hfree τ hτ)⟩
      rw [← D.apply_eq_of_sameParam hd']
      exact h.mem_crossings d'
    | succ k ih =>
      obtain ⟨θ, hθ, hs, hfree⟩ := ih (by omega)
      have hout : o.out (P.strandStep^[k + 1] d) = true := by rw [out_iterate_strandStep, hd]
      obtain ⟨η, hη, hs', hfree'⟩ := h.2.2.2.2.2.1 _ hout
      have hstep : SameParam (comp (P.strandStep^[k + 1] d)) (comp d)
          (par (P.strandStep^[k + 1] d)) (par d + θ) := by
        rw [Function.iterate_succ_apply', strandStep, (h.1 _).1, (h.1 _).2]
        exact hs
      obtain ⟨hc, l, hl⟩ := hstep
      refine ⟨θ + η, by linarith, hs'.trans ⟨hc, l, by linarith⟩, fun τ hτ d' hd' => ?_⟩
      rcases lt_trichotomy τ θ with hlt | heq | hgt
      · exact hfree τ ⟨hτ.1, hlt⟩ d' hd'
      · rw [heq] at hd'
        have hc' : d'.1 = (P.edge (P.strandStep^[k] d)).1 := by
          rcases h.eq_or_eq_opp (hs.trans hd'.symm) with e | e <;> rw [e]
          rfl
        rw [hc']
        exact hmin k (by omega)
      · refine absurd ?_ (hfree' (τ - θ) ⟨by linarith, by linarith [hτ.2]⟩)
        rw [D.apply_eq_of_sameParam (j := comp d) (t := par d + τ) ⟨hc, l, by linarith⟩,
          ← D.apply_eq_of_sameParam hd']
        exact h.mem_crossings d'
  rw [hnext]
  exact walk t le_rfl

namespace IsFamilyPlacement

variable {m : P.Component → ℕ} {z : Fin n → ℝ → ℝ} {ε₀ δ : ℝ} {e : P.Component ≃ Fin n}
  {own : Fin M → Fin n} {num : Fin M → ℕ} {lev : Fin M → ℝ} {Dk : PlaneDiagram M}
  {cp : (P.cable m).Dart → Fin M} {pr : (P.cable m).Dart → ℝ}
  (h : IsFamilyPlacement P o m D comp par z ε₀ δ e own num lev Dk cp pr)

include h

/-- The order of two crossings on a parallel is the order of the copies of the transverse
strand, up to the sign of the crossing. -/
theorem pr_sub_mul_planeDet_pos {x y : (P.cable m).Dart}
    (hd : (P.cableCoord m x).1 = (P.cableCoord m y).1) (hl : cp x = cp y)
    (hlt : P.cableIdx m o ((P.cable m).rot x) < P.cableIdx m o ((P.cable m).rot y)) :
    0 < (pr x - pr y) * planeDet (deriv (D (comp (P.cableCoord m x).1)) (par (P.cableCoord m x).1))
      (deriv (D (comp (P.rot (P.cableCoord m x).1))) (par (P.rot (P.cableCoord m x).1))) := by
  have hy1 := h.abs_sub_lt y
  have hy2 := h.abs_sub_rot_lt y
  have hy3 := h.parallel_eq y
  rw [← hd] at hy1 hy2 hy3
  rw [← hl] at hy3
  refine h.grid.monotone _ _ _ _ (h.marking.isCrossingParam_rot _) _ _ _ _ _ _ _ (h.abs_le _)
    (h.abs_le _) (h.abs_le _) (h.abs_sub_lt x) (h.abs_sub_rot_lt x) hy1 hy2 (h.parallel_eq x) hy3
    (h.lev_lt _ _ ?_ (by rw [h.num_cp, h.num_cp]; exact hlt))
  rw [h.own_cp_rot, h.own_cp_rot, hd]

/-- Along a parallel, of two darts beside the same dart of the code the one with at least as many
crossings of the grid before the side comes first exactly if the code is directed outwards. -/
theorem pr_le {x y : (P.cable m).Dart} (hd : (P.cableCoord m x).1 = (P.cableCoord m y).1)
    (hl : cp x = cp y) (hs : (P.cableCoord m y).2.2 ≤ (P.cableCoord m x).2.2) :
    (o.out (P.cableCoord m x).1 = true → pr x ≤ pr y) ∧
      (o.out (P.cableCoord m x).1 = false → pr y ≤ pr x) := by
  rcases hs.lt_or_eq with hs | heq
  swap
  · rw [cableIdx_ext o hd (by rw [← h.num_cp, ← h.num_cp, hl])
      (by rw [cableIdx_rot, cableIdx_rot, hd, heq])]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hiff := h.marking.out_eq_rot_iff (P.cableCoord m x).1
  have hne := D.planeDet_deriv_ne_zero (h.marking.isCrossingParam_rot (P.cableCoord m x).1).1
    (h.marking.isCrossingParam_rot (P.cableCoord m x).1).2
  have hxl := (P.cableCoord_lt m x).2
  have hx := P.cableIdx_rot m o x
  have hy := P.cableIdx_rot m o y
  rw [← hd] at hy
  cases hr : o.out (P.rot (P.cableCoord m x).1)
  · rw [hr, if_neg Bool.false_ne_true] at hx hy
    have h1 := h.pr_sub_mul_planeDet_pos hd hl (by omega)
    constructor <;> intro ho <;> rw [ho, hr] at hiff
    · have hdet := lt_of_le_of_ne (not_lt.1 fun h0 => Bool.noConfusion (hiff.2 h0)) hne
      nlinarith
    · have hdet := hiff.1 rfl
      nlinarith
  · rw [hr, if_pos rfl] at hx hy
    have h1 := h.pr_sub_mul_planeDet_pos hd.symm hl.symm (by omega)
    rw [← hd] at h1
    constructor <;> intro ho <;> rw [ho, hr] at hiff
    · have hdet := hiff.1 rfl
      nlinarith
    · have hdet := lt_of_le_of_ne (not_lt.1 fun h0 => Bool.noConfusion (hiff.2 h0)) hne
      nlinarith

/-- Inside a grid the dart across the next crossing is placed strictly later. -/
theorem pr_lt_of_lt {x y : (P.cable m).Dart} (hd : (P.cableCoord m x).1 = (P.cableCoord m y).1)
    (hl : cp x = cp y) (ho : o.out (P.cableCoord m x).1 = true)
    (hs : (P.cableCoord m y).2.2 < (P.cableCoord m x).2.2) : pr x < pr y := by
  refine lt_of_le_of_ne ((h.pr_le hd hl hs.le).1 ho) fun he => ?_
  rcases (show P.cableIdx m o ((P.cable m).rot x) ≠ P.cableIdx m o ((P.cable m).rot y) by
    have hxl := (P.cableCoord_lt m x).2
    rw [cableIdx_rot, cableIdx_rot, ← hd]
    split_ifs <;> omega).lt_or_gt with hlt | hgt
  · have h1 := h.pr_sub_mul_planeDet_pos hd hl hlt
    rw [he, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1
  · have h1 := h.pr_sub_mul_planeDet_pos hd.symm hl.symm hgt
    rw [he, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1

/-- **The arcs of the cable follow the parallels.** -/
theorem exists_next (x : (P.cable m).Dart) (hx : o.out (P.cableCoord m x).1 = true) :
    ∃ θ > 0, SameParam (cp ((P.cable m).edge x)) (cp x) (pr ((P.cable m).edge x)) (pr x + θ) ∧
      ∀ t ∈ Set.Ioo 0 θ, Dk (cp x) (pr x + t) ∉ Dk.crossings := by
  have hδ := h.grid.δ_pos
  have hx' := abs_lt.mp (h.abs_sub_lt x)
  have hown := h.own_cp x
  by_cases hs : (P.cableCoord m x).2.2 = 0
  · -- the dart points to the side of its grid: the arc leads to the next grid
    have hedge := P.cableCoord_edge_of_eq_zero m x hs
    obtain ⟨θ₁, hθ₁, ⟨hcn, k, hk⟩, hfree⟩ :=
      h.marking.exists_walk m hx (P.cableTriple_valid m x.1).inCable
    have hy' := abs_lt.mp (h.abs_sub_lt ((P.cable m).edge x))
    rw [hedge] at hy'
    dsimp only at hy'
    have hA := h.marking.isCrossingParam_rot (P.cableCoord m x).1
    have hB : D.IsCrossingParam (comp (P.cableCoord m x).1)
        (comp (P.rot (P.nextInCable m (P.cableCoord m x).1))) (par (P.cableCoord m x).1 + θ₁)
        (par (P.rot (P.nextInCable m (P.cableCoord m x).1))) := by
      have hn := h.marking.isCrossingParam_rot (P.nextInCable m (P.cableCoord m x).1)
      have hs' : SameParam (comp (P.cableCoord m x).1)
          (comp (P.nextInCable m (P.cableCoord m x).1)) (par (P.cableCoord m x).1 + θ₁)
          (par (P.nextInCable m (P.cableCoord m x).1)) := ⟨hcn.symm, -k, by push_cast; linarith⟩
      exact ⟨(D.apply_eq_of_sameParam hs').trans hn.1, fun h' => hn.2 (hs'.symm.trans h')⟩
    have h3 : 3 * δ ≤ θ₁ := by
      have h3' := h.grid.separated _ _ _ _ _ _ _ hA hB (by linarith)
      rwa [show par (P.cableCoord m x).1 - (par (P.cableCoord m x).1 + θ₁) = -θ₁ by ring,
        abs_neg, abs_of_pos hθ₁] at h3'
    refine ⟨pr ((P.cable m).edge x) - k * (2 * Real.pi) - pr x, by linarith,
      ⟨h.cp_edge x, k, by ring⟩, ?_⟩
    intro t ht hc
    obtain ⟨j, t', he, hne⟩ : ∃ j t', Dk (cp x) (pr x + t) = Dk j t' ∧
        ¬ SameParam (cp x) j (pr x + t) t' := by
      obtain ⟨i', j', s', t', h1, h2, hne⟩ := hc
      by_cases hsp : SameParam (cp x) i' (pr x + t) s'
      · exact ⟨j', t', h2.symm, fun h3 => hne (hsp.symm.trans h3)⟩
      · exact ⟨i', s', h1.symm, hsp⟩
    obtain ⟨a, b, hab, ha, -⟩ := h.exists_window he hne
    rw [hown] at hab
    rw [abs_lt] at ha
    by_cases haA : a = par (P.cableCoord m x).1
    · have hτ : |pr x + t - par (P.cableCoord m x).1| < δ := by
        rw [abs_lt]
        constructor <;> linarith [ht.1]
      obtain ⟨w, hw1, hw2, -, hw4⟩ := h.exists_dart_of_apply_eq hown hτ he hne
      have hle := (h.pr_le hw1 hw2 (by rw [hs]; exact Nat.zero_le _)).1 (by rw [hw1]; exact hx)
      linarith [ht.1]
    · by_cases haB : a = par (P.cableCoord m x).1 + θ₁
      · have hτ : |pr x + t + k * (2 * Real.pi) -
            par (P.cableCoord m ((P.cable m).edge x)).1| < δ := by
          rw [hedge, abs_lt]
          dsimp only
          constructor <;> linarith [ht.1]
        have he' : Dk (cp x) (pr x + t + k * (2 * Real.pi)) = Dk j t' := by
          rw [← he]
          exact Dk.apply_eq_of_sameParam ⟨rfl, k, by ring⟩
        have hne' : ¬ SameParam (cp x) j (pr x + t + k * (2 * Real.pi)) t' :=
          fun ⟨h1, l, hl⟩ => hne ⟨h1, l - k, by push_cast; linarith⟩
        obtain ⟨w, hw1, hw2, -, hw4⟩ := h.exists_dart_of_apply_eq
          (by rw [← h.cp_edge x]; exact h.own_cp _) hτ he' hne'
        have hle := (h.pr_le hw1 (hw2.trans (h.cp_edge x).symm)
          (by rw [hedge]; exact Nat.zero_le _)).2
          (by rw [hw1, P.out_cableCoord_edge m o, hx]; rfl)
        linarith [ht.2]
      · have h1 := h.grid.separated _ _ _ _ _ _ _ hab hA haA
        have h2 := h.grid.separated _ _ _ _ _ _ _ hab hB haB
        have h1' : 3 * δ ≤ a - par (P.cableCoord m x).1 := by
          rcases le_abs.mp h1 with h1 | h1
          · exact h1
          · linarith [ht.1]
        have h2' : a - (par (P.cableCoord m x).1 + θ₁) ≤ -(3 * δ) := by
          rcases le_abs.mp h2 with h2 | h2
          · linarith [ht.2]
          · linarith
        obtain ⟨d', ⟨hdc, l, hl⟩, -⟩ := h.marking.exists_dart (D.mem_crossings hab.1 hab.2) true
        have hw : |pr x + t + l * (2 * Real.pi) - par d'| < δ := by
          rw [show pr x + t + l * (2 * Real.pi) - par d' = pr x + t - a by linarith, abs_lt]
          exact ha
        have he' : Dk (cp x) (pr x + t + l * (2 * Real.pi)) = Dk j t' := by
          rw [← he]
          exact Dk.apply_eq_of_sameParam ⟨rfl, l, by ring⟩
        obtain ⟨w, hw1, -⟩ := h.exists_dart_of_apply_eq (hown.trans hdc.symm) hw he'
          (fun ⟨h1, l', hl'⟩ => hne ⟨h1, l' - l, by push_cast; linarith⟩)
        refine hfree (a - par (P.cableCoord m x).1) ⟨by linarith, by linarith⟩ d'
          ⟨hdc, l, by linarith⟩ ?_
        rw [← hw1]
        exact (P.cableTriple_valid m w.1).inCable
  · -- inside the grid: the arc leads to the next crossing of the grid
    obtain ⟨hbd, hdepth⟩ := cableCoord_opp_edge_of_ne_zero hs
    have hcopy : cp ((P.cable m).opp ((P.cable m).edge x)) = cp x := by
      rw [h.cp_opp, h.cp_edge]
    have hpr := h.pr_opp ((P.cable m).edge x)
    have hy' := abs_lt.mp (h.abs_sub_lt ((P.cable m).opp ((P.cable m).edge x)))
    rw [hbd, hpr] at hy'
    have hlt : pr x < pr ((P.cable m).edge x) := by
      rw [← hpr]
      exact h.pr_lt_of_lt hbd.symm hcopy.symm hx (by omega)
    refine ⟨pr ((P.cable m).edge x) - pr x, sub_pos.mpr hlt, ⟨h.cp_edge x, 0, by ring⟩, ?_⟩
    intro t ht hc
    obtain ⟨j, t', he, hne⟩ : ∃ j t', Dk (cp x) (pr x + t) = Dk j t' ∧
        ¬ SameParam (cp x) j (pr x + t) t' := by
      obtain ⟨i', j', s', t', h1, h2, hne⟩ := hc
      by_cases hsp : SameParam (cp x) i' (pr x + t) s'
      · exact ⟨j', t', h2.symm, fun h3 => hne (hsp.symm.trans h3)⟩
      · exact ⟨i', s', h1.symm, hsp⟩
    have hτ : |pr x + t - par (P.cableCoord m x).1| < δ := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨w, hw1, hw2, -, hw4⟩ := h.exists_dart_of_apply_eq hown hτ he hne
    rcases lt_or_ge (P.cableCoord m w).2.2 (P.cableCoord m x).2.2 with hlt' | hge
    · have hle := (h.pr_le (hbd.trans hw1.symm) (hcopy.trans hw2.symm) (by omega)).1
        (by rw [hbd]; exact hx)
      rw [hpr] at hle
      linarith [ht.2]
    · have hle := (h.pr_le hw1 hw2 hge).1 (by rw [hw1]; exact hx)
      linarith [ht.1]

/-- **A placement of the cable is a marking.**  If heights tell the overcrossings of `D` and of
the diagram of the parallels and the cable is directed along the code, the copies of the darts and
their places mark the diagram of the parallels. -/
theorem isMarking
    (hover : ∀ a b s t, Dk a s = Dk b t → ¬ SameParam a b s t →
      (Dk.IsOver a s ↔ z (own b) t < z (own a) s))
    (hz : ∀ i j s t, D.IsCrossingParam i j s t → (D.IsOver i s ↔ z j t < z i s))
    {oE : (P.cable m).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) :
    (P.cable m).IsMarking oE Dk cp pr := by
  classical
  refine ⟨fun x => ⟨h.cp_opp x, h.pr_opp x⟩, fun q => ⟨h.apply_rot (q, 0),
    h.not_sameParam (q, 0)⟩, fun q => ?_, fun q => ?_, h.bijOn, fun x hx => ?_, ?_⟩
  · -- the overcrossings
    have hab := h.marking.isCrossingParam_rot ((P.cableTriple m q).1, 0)
    have h1 := h.marking.2.2.1 (P.cableTriple m q).1
    have h2 := hz _ _ _ _ hab.symm
    have h3 := hover _ _ _ _ (h.apply_rot (q, 0)).symm
      (fun hsp => h.not_sameParam (q, 0) hsp.symm)
    rw [h.own_cp_rot, h.own_cp] at h3
    have h4 := h.grid.height _ _ _ _ hab _ _ (h.abs_sub_lt (q, 0)) (h.abs_sub_rot_lt (q, 0))
    exact h1.trans (h2.trans (h4.symm.trans h3.symm))
  · -- the signs
    rw [hoE, hoE]
    have hab := h.marking.isCrossingParam_rot ((P.cableTriple m q).1, 0)
    have h1 := h.marking.out_eq_rot_iff ((P.cableTriple m q).1, 0)
    have h2 := h.grid.planeDet_pos _ _ _ _ hab _ _ (pr (q, 0)) (pr ((P.cable m).rot (q, 0)))
      (h.abs_le (cp (q, 0))) (h.abs_le (cp ((P.cable m).rot (q, 0))))
      (h.abs_sub_lt (q, 0)) (h.abs_sub_rot_lt (q, 0))
    have e : ∀ a, (Dk a : ℝ → EuclideanSpace ℝ (Fin 2)) = parallel (D (own a)) (lev a) :=
      fun a => funext fun t => h.apply_eq a t
    have e1 : (Dk (cp (q, 0)) : ℝ → EuclideanSpace ℝ (Fin 2)) =
        parallel (D (comp ((P.cableTriple m q).1, 0))) (lev (cp (q, 0))) :=
      (e _).trans (by rw [h.own_cp]; rfl)
    have e2 : (Dk (cp ((P.cable m).rot (q, 0))) : ℝ → EuclideanSpace ℝ (Fin 2)) =
        parallel (D (comp (P.rot ((P.cableTriple m q).1, 0)))) (lev (cp ((P.cable m).rot (q, 0)))) :=
      (e _).trans (by rw [h.own_cp_rot]; rfl)
    exact h1.trans ((pos_iff_pos_of_mul_pos (by rw [← e1, ← e2] at h2; exact h2)).symm)
  · -- the arcs
    exact h.exists_next x (by rw [← hx, hoE]; rfl)
  · -- the loops
    have hkey : ∀ d, e.symm (comp d) = P.componentOf d := fun d => by
      rw [← h.comp_eq d, Equiv.symm_apply_apply]
    have hiff : ∀ a, (∀ t, Dk a t ∉ Dk.crossings) ↔
        ∀ d, P.componentOf d = e.symm (own a) → ¬ P.InCable m d.1 := by
      intro a
      constructor
      · intro hno d hd hin
        have hda : comp d = own a := e.symm.injective (by rw [hkey, hd])
        obtain ⟨x, hx1, hx2, -⟩ := P.exists_cableIdx_eq m o d (i := num a) (j := 0)
          (by rw [h.strandMult_eq, hda]; exact h.num_lt a) (hin.strandMult_pos (d.2 + 1))
        have ha : cp x = a := h.copy_ext _ _ (by rw [h.own_cp, hx1, hda]) (by rw [h.num_cp, hx2])
        refine hno (pr x) ?_
        rw [← ha]
        exact Dk.mem_crossings (h.apply_rot x) (h.not_sameParam x)
      · intro hno t ht
        obtain ⟨y, hy⟩ := h.exists_dart ht
        refine hno (P.cableCoord m y).1 ?_ (P.cableTriple_valid m y.1).inCable
        rw [← hkey, ← h.own_cp, hy.1]
    have hcard : ∀ i, (Finset.univ.filter fun a => own a = i).card = m (e.symm i) := fun i => by
      rw [← Finset.card_range (m (e.symm i))]
      refine Finset.card_bij (fun a _ => num a) (fun a ha => ?_) (fun a ha b hb hab => ?_)
        fun j hj => ?_
      · rw [Finset.mem_filter] at ha
        rw [Finset.mem_range, ← ha.2]
        exact h.num_lt a
      · rw [Finset.mem_filter] at ha hb
        exact h.copy_ext a b (ha.2.trans hb.2.symm) hab
      · obtain ⟨a, h1, h2⟩ := h.exists_copy i j (Finset.mem_range.1 hj)
        exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := own) (t := Finset.univ)
        fun a _ => Finset.mem_univ _]
    show ∑ i : P.Component, _ = _
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter]
    split_ifs with hi
    · rw [← hcard i]
      refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
      exact ⟨fun ha => ⟨(hiff a).2 (ha ▸ hi), ha⟩, fun ha => ha.2⟩
    · rw [Finset.filter_false_of_mem fun a _ (ha : (∀ t, Dk a t ∉ Dk.crossings) ∧ own a = i) =>
        hi (ha.2 ▸ (hiff a).1 ha.1), Finset.card_empty]

end IsFamilyPlacement

/-- **The cable presents the diagram of the parallels.**  Let `Dk` be a plane diagram whose curve
`a` is the parallel of the component `own a` at the level `lev a`, the copies of each component
being numbered by `num` in the order of their levels, inside a grid, and let heights tell the
overcrossings of `D` and of `Dk`.  Then the cable of `P`, directed along `P`, is the code of
`Dk`. -/
theorem IsMarking.presents_cable_family (hP : P.IsMarking o D comp par)
    {e : P.Component ≃ Fin n} (he : ∀ d, e (P.componentOf d) = comp d) {m : P.Component → ℕ}
    {z : Fin n → ℝ → ℝ} {ε₀ δ : ℝ} (hgrid : IsFamilyGrid D z ε₀ δ) {own : Fin M → Fin n}
    {num : Fin M → ℕ} {lev : Fin M → ℝ} (hnum : ∀ a, num a < m (e.symm (own a)))
    (hex : ∀ i j, j < m (e.symm i) → ∃ a, own a = i ∧ num a = j)
    (hext : ∀ a b, own a = own b → num a = num b → a = b) (hlev : ∀ a, |lev a| ≤ ε₀)
    (hlt : ∀ a b, own a = own b → num a < num b → lev a < lev b) {Dk : PlaneDiagram M}
    (hDk : ∀ a t, Dk a t = parallel (D (own a)) (lev a) t)
    (hover : ∀ a b s t, Dk a s = Dk b t → ¬ SameParam a b s t →
      (Dk.IsOver a s ↔ z (own b) t < z (own a) s))
    (hz : ∀ i j s t, D.IsCrossingParam i j s t → (D.IsOver i s ↔ z j t < z i s))
    {oE : (P.cable m).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) :
    (P.cable m).Presents oE Dk := by
  have hcopy : ∀ x : (P.cable m).Dart, ∃ a, own a = comp (P.cableCoord m x).1 ∧
      num a = P.cableIdx m o x := fun x => hex _ _ (by
    rw [← he, Equiv.symm_apply_apply]
    exact P.cableIdx_lt m o x)
  choose cp hown hncp using hcopy
  have H : ∀ x : (P.cable m).Dart, ∃! q : ℝ × ℝ,
      |q.1 - par (P.cableCoord m x).1| < δ ∧ |q.2 - par (P.rot (P.cableCoord m x).1)| < δ ∧
        parallel (D (comp (P.cableCoord m x).1)) (lev (cp x)) q.1 =
          parallel (D (comp (P.rot (P.cableCoord m x).1))) (lev (cp ((P.cable m).rot x))) q.2 :=
    fun x => hgrid.existsUnique _ _ _ _ (hP.isCrossingParam_rot _) _ _ (hlev _) (hlev _)
  choose Y hY using fun x => (H x).exists
  have hrr : ∀ (y : (P.cable m).Dart),
      (P.cable m).rot ((P.cable m).rot y) = (P.cable m).opp y := fun y =>
    Prod.ext rfl ((add_assoc _ 1 1).trans (congrArg _ one_add_one_eq_two))
  have hrot : ∀ x, (P.cableCoord m ((P.cable m).rot x)).1 = P.rot (P.cableCoord m x).1 := fun x => by
    rw [cableCoord_rot]
    split_ifs <;> rfl
  have hrrP : ∀ d : P.Dart, P.rot (P.rot d) = P.opp d := fun d =>
    Prod.ext rfl ((add_assoc _ 1 1).trans (congrArg _ one_add_one_eq_two))
  have hswap : ∀ x, Y ((P.cable m).rot x) = ((Y x).2, (Y x).1) := by
    intro x
    refine (H ((P.cable m).rot x)).unique (hY _) ⟨?_, ?_, ?_⟩
    · rw [hrot]
      exact (hY x).2.1
    · rw [hrot, hrrP, (hP.1 _).2]
      exact (hY x).1
    · rw [hrot, hrrP, (hP.1 _).1, hrr]
      have hcp : cp ((P.cable m).opp x) = cp x :=
        hext _ _ (by rw [hown, hown, cableCoord_opp]; exact (hP.1 _).1)
          (by rw [hncp, hncp, cableIdx_opp])
      rw [hcp]
      exact (hY x).2.2.symm
  refine ⟨cp, fun x => (Y x).1, IsFamilyPlacement.isMarking (z := z) (ε₀ := ε₀) (δ := δ)
    (comp := comp) (par := par) (e := e) (own := own) (num := num) (lev := lev)
    ⟨hP, hgrid, he, hnum, hex, hext, hlev, hlt, hDk, hown, hncp, fun x => (hY x).1, fun x => ?_⟩
    hover hz hoE⟩
  rw [hDk, hDk, hswap, hown, hown, hrot]
  exact (hY x).2.2

end PD

end Diagram
