import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Lifting families of elements of normed groups along a quotient map

Iterated loops in a normed group are maps from the cube with a coordinate for every integer that
depend on finitely many coordinates and vanish on some faces. Let `p : E → G` be a quotient map of
normed groups, where `E` is complete and contracts to zero through homomorphisms, and let small
families in the kernel be joined to zero by small paths. Then small families in `G` lift to small
families in `E`, and a family of paths that start at zero lifts even if it is not small.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.IsCube D F x`: the map `x` depends on the coordinates in `D` only
  and vanishes on the faces in `F`.
* `ComplementaryLemmas.EilenbergMacLane.Contraction E`: a contraction of `E` through homomorphisms.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.LiftsOn.insert`: lifting of small families, one more coordinate.
* `ComplementaryLemmas.EilenbergMacLane.LiftsOn.exists_lift`: lifting of paths that start at zero.
-/

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- The cube with a coordinate for every integer. -/
abbrev Cube : Type := ℤ → I

/-- The cube with the coordinate `i` replaced by a function. -/
def move (i : ℤ) (a : C(Cube, I)) : C(Cube, Cube) :=
  ⟨fun t => update t i (a t), continuous_id.update i a.continuous⟩

/-- The cube with the coordinate `i` replaced by a number. -/
abbrev slice (i : ℤ) (a : I) : C(Cube, Cube) := move i (.const _ a)

theorem move_apply (i : ℤ) (a : C(Cube, I)) (t : Cube) : move i a t = update t i (a t) := rfl

/-- The middle of the interval. -/
def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The faces of the cube with coordinates in `D`. -/
def faces (D : Set ℤ) : Set (ℤ × I) := {q | q.1 ∈ D ∧ (q.2 = 0 ∨ q.2 = 1)}

variable {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]

/-- The slices of a map depend continuously on the number. -/
theorem continuous_slice (i : ℤ) (x : C(Cube, E)) : Continuous fun a : I => x.comp (slice i a) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (x.continuous.comp ?_)
  exact continuous_snd.update i continuous_fst

/-- A map from the cube that depends on the coordinates in `D` only and vanishes on the faces in
`F`. -/
structure IsCube (D : Set ℤ) (F : Set (ℤ × I)) (x : C(Cube, E)) : Prop where
  /-- The map depends on the coordinates in `D` only. -/
  congr : ∀ t t' : Cube, (∀ i ∈ D, t i = t' i) → x t = x t'
  /-- The map vanishes on the faces in `F`. -/
  face : ∀ q ∈ F, ∀ t : Cube, t q.1 = q.2 → x t = 0

namespace IsCube

variable {D D' : Set ℤ} {F F' : Set (ℤ × I)} {x y : C(Cube, E)} {i : ℤ}

protected theorem zero : IsCube D F (0 : C(Cube, E)) := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

protected theorem add (hx : IsCube D F x) (hy : IsCube D F y) : IsCube D F (x + y) :=
  ⟨fun t t' h => congrArg₂ (· + ·) (hx.congr t t' h) (hy.congr t t' h), fun q hq t h => by
    rw [ContinuousMap.add_apply, hx.face q hq t h, hy.face q hq t h, add_zero]⟩

protected theorem neg (hx : IsCube D F x) : IsCube D F (-x) :=
  ⟨fun t t' h => congrArg Neg.neg (hx.congr t t' h), fun q hq t h => by
    rw [ContinuousMap.neg_apply, hx.face q hq t h, neg_zero]⟩

protected theorem sub (hx : IsCube D F x) (hy : IsCube D F y) : IsCube D F (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem mono (hx : IsCube D F x) (hD : D ⊆ D') (hF : F' ⊆ F) : IsCube D' F' x :=
  ⟨fun t t' h => hx.congr t t' fun i hi => h i (hD hi), fun q hq => hx.face q (hF hq)⟩

theorem isClosed (D : Set ℤ) (F : Set (ℤ × I)) : IsClosed {x : C(Cube, E) | IsCube D F x} := by
  have h : {x : C(Cube, E) | IsCube D F x} =
      (⋂ (t : Cube) (t' : Cube) (_ : ∀ i ∈ D, t i = t' i), {x | x t = x t'}) ∩
        ⋂ (q : ℤ × I) (_ : q ∈ F) (t : Cube) (_ : t q.1 = q.2), {x | x t = 0} := by
    ext x
    simp only [mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun t => isClosed_iInter fun t' => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const t) (continuous_eval_const t')
  · exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_eq (continuous_eval_const t) continuous_const

/-- Moving a coordinate keeps the faces of the other coordinates. -/
theorem comp_move (hx : IsCube (insert i D) F x) {a : C(Cube, I)}
    (ha : ∀ t t' : Cube, (∀ j ∈ D', t j = t' j) → a t = a t') (hD : D ⊆ D')
    (hF : ∀ q ∈ F, q.1 ≠ i) : IsCube D' F (x.comp (move i a)) :=
  ⟨fun t t' h => hx.congr _ _ fun j hj => by
    rw [move_apply, move_apply]
    rcases eq_or_ne j i with rfl | hji
    · rw [update_self, update_self, ha t t' h]
    · rw [update_of_ne hji, update_of_ne hji]
      exact h j (hD (hj.resolve_left hji)),
    fun q hq t h => hx.face q hq _ (by rwa [move_apply, update_of_ne (hF q hq)])⟩

end IsCube

variable (E) in
/-- A contraction of a normed group to zero through homomorphisms. -/
structure Contraction where
  /-- The homomorphisms. -/
  toFun : I → E →+ E
  continuous_toFun : Continuous fun q : I × E => toFun q.1 q.2
  norm_le : ∀ s e, ‖toFun s e‖ ≤ ‖e‖
  zero : ∀ e, toFun 0 e = 0
  one : ∀ e, toFun 1 e = e

/-- Small families in the kernel of `p` are joined to zero by small paths in the kernel, the paths
being written in the coordinate `i`. -/
def SmallPaths (p : E →+ G) (D : Set ℤ) (F : Set (ℤ × I)) (i : ℤ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ h : C(Cube, E), IsCube D F h → (∀ t, p (h t) = 0) → ‖h‖ < δ →
    ∃ η : C(Cube, E), IsCube (insert i D) (insert (i, 0) F) η ∧ (∀ t, p (η t) = 0) ∧
      (∀ t, t i = 1 → η t = h t) ∧ ‖η‖ ≤ C * ‖h‖

/-- Small families in `G` lift to small families in `E`. -/
def LiftsOn (p : E →+ G) (D : Set ℤ) (F : Set (ℤ × I)) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : C(Cube, G), IsCube D F x → ‖x‖ < δ →
    ∃ y : C(Cube, E), IsCube D F y ∧ (∀ t, p (y t) = x t) ∧ ‖y‖ ≤ C * ‖x‖

namespace LiftsOn

variable {p : E →+ G} {D : Set ℤ} {F : Set (ℤ × I)} {i : ℤ}

/-- Small families in `G` with one more coordinate lift approximately. -/
theorem exists_approx (hp : ∀ e, ‖p e‖ ≤ ‖e‖) (c : Contraction E) (hi : i ∉ D)
    (hF : ∀ q ∈ F, q.1 = i → q.2 = 0 ∨ q.2 = 1) (h : LiftsOn p D {q ∈ F | q.1 ≠ i})
    (hs : SmallPaths p D {q ∈ F | q.1 ≠ i} i) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : C(Cube, G), IsCube (insert i D) F x → ‖x‖ < δ →
      ∃ y : C(Cube, E), IsCube (insert i D) F y ∧ ‖y‖ ≤ C * ‖x‖ ∧
        ∀ t, ‖x t - p (y t)‖ ≤ ‖x‖ / 2 := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h₁⟩ := h
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h₂⟩ := hs
  set F' := {q ∈ F | q.1 ≠ i} with hF'
  refine ⟨min δ₁ (δ₂ / (3 * C₁ + 1)), C₁ + C₁ + C₂ * (3 * C₁), by positivity, by positivity,
    fun x hx hxδ => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, .zero, by simp, fun t => by simp⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxδ₁ : ‖x‖ < δ₁ := hxδ.trans_le (min_le_left _ _)
  have hxδ₂ : 3 * C₁ * ‖x‖ < δ₂ := by
    have := hxδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  let ε := ‖x‖ / (2 * (1 + C₁))
  have hε : 0 < ε := by positivity
  have hεx : ε ≤ ‖x‖ := div_le_self hn.le (by linarith)
  have hε2 : ε + C₁ * ε = ‖x‖ / 2 := by
    simp only [ε]
    field_simp
  obtain ⟨d, hd, hdx⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (continuous_slice i x)) ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / d)
  have hR0 : 0 < (R : ℝ) := (by positivity : 0 < 1 / d).trans hR
  have hRd : 1 / (R : ℝ) < d := by
    rw [div_lt_iff₀ hR0]
    rwa [div_lt_iff₀ hd, mul_comm] at hR
  have hclose (a b : I) (hab : |(a : ℝ) - b| ≤ 1 / R) :
      ‖x.comp (slice i a) - x.comp (slice i b)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hdx (a := a) (b := b) (hab.trans_lt hRd)).le
  have hslice (a : I) : IsCube D F' (x.comp (slice i a)) :=
    (hx.mono subset_rfl (sep_subset _ _)).comp_move (fun _ _ _ => rfl) subset_rfl fun q hq => hq.2
  have hslicen (a : I) : ‖x.comp (slice i a)‖ ≤ ‖x‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => x.norm_coe_le_norm _
  choose Y hY hYp hYn using fun a : I => h₁ _ (hslice a) ((hslicen a).trans_lt hxδ₁)
  have hYn' (a : I) : ‖Y a‖ ≤ C₁ * ‖x‖ :=
    (hYn a).trans (mul_le_mul_of_nonneg_left (hslicen a) hC₁)
  have hY0 (a : I) (ha : (i, a) ∈ F) : Y a = 0 := by
    have : x.comp (slice i a) = 0 := ContinuousMap.ext fun t => hx.face _ ha _ (update_self ..)
    have h := hYn a
    rw [this, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hself (t : Cube) (a : I) (ha : t i = a) : slice i a t = t := by
    rw [move_apply, ContinuousMap.const_apply, ← ha, update_eq_self]
  let pt (q : ℕ) : I := projIcc 0 1 zero_le_one ((q : ℝ) / R)
  have hpt (q : ℕ) (hq : q ≤ R) : (pt q : ℝ) = q / R := by
    have : (q : ℝ) / R ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hR0).2 (Nat.cast_le.2 hq)⟩
    simp only [pt, projIcc_of_mem zero_le_one this]
  have key (q : ℕ) (hq : q ≤ R) : ∃ y : C(Cube, E), IsCube (insert i D) F' y ∧
      (∀ t, t i = 0 → y t = Y 0 t) ∧ (∀ t, t i = pt q → y t = Y (pt q) t) ∧
      ∀ t, t i ≤ pt q → ‖y t‖ ≤ (C₁ + C₁ + C₂ * (3 * C₁)) * ‖x‖ ∧
        ‖x t - p (y t)‖ ≤ ‖x‖ / 2 := by
    induction q with
    | zero =>
      have h0 : pt 0 = 0 := Subtype.ext (by simp [hpt 0 hq])
      refine ⟨Y 0, (hY 0).mono (subset_insert _ _) subset_rfl, fun _ _ => rfl,
        fun t _ => by rw [h0], fun t ht => ?_⟩
      rw [h0] at ht
      have ht0 : t i = 0 := le_antisymm ht (t i).2.1
      constructor
      · refine ((Y 0).norm_coe_le_norm t).trans ((hYn' 0).trans ?_)
        gcongr
        have := mul_nonneg hC₂ (mul_nonneg zero_le_three hC₁)
        linarith
      · rw [hYp, ContinuousMap.comp_apply, hself t 0 ht0, sub_self, norm_zero]
        positivity
    | succ q ih =>
      obtain ⟨y, hy, hy0, hyq, hyn⟩ := ih (by omega)
      have hq' := hpt q (by omega)
      have hq1 := hpt (q + 1) hq
      have hstep : |((pt (q + 1) : I) : ℝ) - pt q| ≤ 1 / R := by
        rw [hq', hq1, Nat.cast_succ, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      obtain ⟨e, he, hep, hen⟩ := h₁ _ ((hslice (pt (q + 1))).sub (hslice (pt q)))
        (((hclose _ _ hstep).trans hεx).trans_lt hxδ₁)
      have hen' : ‖e‖ ≤ C₁ * ε := hen.trans (mul_le_mul_of_nonneg_left (hclose _ _ hstep) hC₁)
      have hhn : ‖Y (pt (q + 1)) - Y (pt q) - e‖ ≤ 3 * C₁ * ‖x‖ := by
        refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        have := hYn' (pt q)
        have := hYn' (pt (q + 1))
        have := mul_le_mul_of_nonneg_left hεx hC₁
        linarith
      obtain ⟨η, hη, hηp, hη1, hηn⟩ := h₂ _ (((hY (pt (q + 1))).sub (hY (pt q))).sub he)
        (fun t => by
          simp only [ContinuousMap.sub_apply, map_sub, hYp, hep, sub_self]) (hhn.trans_lt hxδ₂)
      let s : C(Cube, I) := ⟨fun t => projIcc 0 1 zero_le_one ((R : ℝ) * t i - q), by fun_prop⟩
      let y' : C(Cube, E) := y.comp (move i ⟨fun t => min (t i) (pt q), by fun_prop⟩) +
        ⟨fun t => c.toFun (s t) (e t),
          c.continuous_toFun.comp (s.continuous.prodMk e.continuous)⟩ +
          η.comp (move i s)
      have hlow (t : Cube) (ht : t i ≤ pt q) : y' t = y t := by
        have hs0 : s t = 0 := by
          refine projIcc_of_le_left zero_le_one ?_
          have : (t i : ℝ) ≤ q / R := hq' ▸ ht
          rw [le_div_iff₀ hR0] at this
          linarith
        change y (update t i (min (t i) (pt q))) + c.toFun (s t) (e t) + η (update t i (s t)) = y t
        rw [min_eq_left ht, update_eq_self, hs0, c.zero, hη.face (i, 0) (mem_insert _ _) _
          (update_self ..), add_zero, add_zero]
      have hhigh (t : Cube) (ht : pt q ≤ t i) :
          y' t = Y (pt q) t + c.toFun (s t) (e t) + η (update t i (s t)) := by
        change y (update t i (min (t i) (pt q))) + c.toFun (s t) (e t) + η (update t i (s t)) = _
        rw [min_eq_right ht, hyq _ (update_self ..), (hY (pt q)).congr _ t fun j hj => ?_]
        exact update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      refine ⟨y', ⟨fun t t' htt' => ?_, fun r hr t ht => ?_⟩, fun t ht => ?_, fun t ht => ?_,
        fun t ht => ?_⟩
      · have hti := htt' i (mem_insert _ _)
        have hst : s t = s t' := by simp only [s, ContinuousMap.coe_mk, hti]
        have hup (a : I) : ∀ j ∈ insert i D, update t i a j = update t' i a j := fun j hj => by
          rcases eq_or_ne j i with rfl | hji
          · rw [update_self, update_self]
          · rw [update_of_ne hji, update_of_ne hji, htt' j hj]
        change y (update t i (min (t i) (pt q))) + c.toFun (s t) (e t) + η (update t i (s t)) =
          y (update t' i (min (t' i) (pt q))) + c.toFun (s t') (e t') + η (update t' i (s t'))
        rw [hti, hst, hy.congr _ _ (hup _), hη.congr _ _ (hup _),
          he.congr t t' fun j hj => htt' j (mem_insert_of_mem _ hj)]
      · have hri : r.1 ≠ i := hr.2
        change y (update t i (min (t i) (pt q))) + c.toFun (s t) (e t) + η (update t i (s t)) = 0
        rw [hy.face r hr _ (by rwa [update_of_ne hri]), he.face r hr t ht, map_zero,
          hη.face r (mem_insert_of_mem _ hr) _ (by rwa [update_of_ne hri]), add_zero, add_zero]
      · rw [hlow t (ht ▸ (pt q).2.1), hy0 t ht]
      · have hs1 : s t = 1 := by
          refine projIcc_of_right_le zero_le_one ?_
          rw [ht, hq1, Nat.cast_succ, mul_div_cancel₀ _ hR0.ne']
          linarith
        have hle : pt q ≤ t i := by
          rw [ht, ← Subtype.coe_le_coe, hq', hq1]
          gcongr
          exact q.le_succ
        rw [hhigh t hle, hs1, c.one, hη1 _ (update_self ..),
          (((hY (pt (q + 1))).sub (hY (pt q))).sub he).congr _ t fun j hj =>
            update_of_ne (ne_of_mem_of_not_mem hj hi) _ _]
        simp only [ContinuousMap.sub_apply]
        abel
      · rcases le_total (t i) (pt q) with hle | hle
        · rw [hlow t hle]
          exact hyn t hle
        · have hdist : |(t i : ℝ) - pt q| ≤ 1 / R := by
            have h1 : (t i : ℝ) ≤ pt (q + 1) := ht
            have h2 : (pt q : ℝ) ≤ t i := hle
            rw [abs_of_nonneg (by linarith)]
            refine le_trans ?_ ((le_abs_self _).trans hstep)
            linarith
          have hxt : ‖x t - x (slice i (pt q) t)‖ ≤ ε := by
            have := (ContinuousMap.norm_coe_le_norm (x.comp (slice i (t i)) -
              x.comp (slice i (pt q))) t).trans (hclose _ _ hdist)
            rwa [ContinuousMap.sub_apply, ContinuousMap.comp_apply, hself t _ rfl] at this
          have hce : ‖c.toFun (s t) (e t)‖ ≤ C₁ * ε :=
            (c.norm_le _ _).trans ((e.norm_coe_le_norm t).trans hen')
          rw [hhigh t hle]
          constructor
          · refine (norm_add₃_le).trans ?_
            have h1 := ((Y (pt q)).norm_coe_le_norm t).trans (hYn' _)
            have h2 := (η.norm_coe_le_norm (update t i (s t))).trans
              (hηn.trans (mul_le_mul_of_nonneg_left hhn hC₂))
            have h3 := mul_le_mul_of_nonneg_left hεx hC₁
            linarith
          · rw [map_add, map_add, hηp, add_zero, hYp, ← sub_sub]
            refine (norm_sub_le _ _).trans ?_
            rw [← hε2]
            exact add_le_add hxt ((hp _).trans hce)
  obtain ⟨y, hy, hy0, hy1, hyn⟩ := key R le_rfl
  have hR1 : pt R = 1 := Subtype.ext (by rw [hpt R le_rfl, div_self hR0.ne']; rfl)
  rw [hR1] at hy1 hyn
  refine ⟨y, ⟨hy.congr, fun r hr t ht => ?_⟩, ?_, fun t => (hyn t (t i).2.2).2⟩
  · rcases eq_or_ne r.1 i with hri | hri
    · obtain ⟨j, a⟩ := r
      obtain rfl : j = i := hri
      rcases hF _ hr rfl with rfl | rfl
      · rw [hy0 t ht, hY0 _ hr, ContinuousMap.zero_apply]
      · rw [hy1 t ht, hY0 _ hr, ContinuousMap.zero_apply]
    · exact hy.face r ⟨hr, hri⟩ t ht
  · exact (ContinuousMap.norm_le _ (by positivity)).2 fun t => (hyn t (t i).2.2).1

/-- Where small families lift approximately, they lift. -/
theorem of_approx [CompleteSpace E] (hp : ∀ e, ‖p e‖ ≤ ‖e‖)
    (h : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : C(Cube, G), IsCube D F x → ‖x‖ < δ →
      ∃ y : C(Cube, E), IsCube D F y ∧ ‖y‖ ≤ C * ‖x‖ ∧ ∀ t, ‖x t - p (y t)‖ ≤ ‖x‖ / 2) :
    LiftsOn p D F := by
  obtain ⟨δ, C, hδ, hC, h⟩ := h
  have hpc : Continuous p := AddMonoidHomClass.continuous_of_bound p 1 fun e => by
    rw [one_mul]
    exact hp e
  let P : C(Cube, E) → C(Cube, G) := fun y => ⟨fun t => p (y t), hpc.comp y.continuous⟩
  have hP : Continuous P := ContinuousMap.continuous_postcomp ⟨p, hpc⟩
  choose! Y hY hYn hYx using h
  refine ⟨δ, 2 * C, hδ, by positivity, fun x hx hxδ => ?_⟩
  let T : C(Cube, G) → C(Cube, G) := fun z => z - P (Y z)
  have hT (n : ℕ) : IsCube D F (T^[n] x) ∧ ‖T^[n] x‖ ≤ ‖x‖ * (1 / 2) ^ n := by
    induction n with
    | zero => exact ⟨hx, by simp⟩
    | succ n ih =>
      have hn : ‖T^[n] x‖ < δ := (ih.2.trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hxδ
      rw [iterate_succ_apply']
      refine ⟨ih.1.sub ⟨fun t t' htt' => congrArg p ((hY _ ih.1 hn).congr t t' htt'),
        fun q hq t ht => (congrArg p ((hY _ ih.1 hn).face q hq t ht)).trans p.map_zero⟩, ?_⟩
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => (hYx _ ih.1 hn t).trans ?_
      rw [pow_succ]
      linarith [ih.2]
  have hTδ (n : ℕ) : ‖T^[n] x‖ < δ := ((hT n).2.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hxδ
  let S : ℕ → C(Cube, E) := fun n => ∑ j ∈ Finset.range n, Y (T^[j] x)
  have hS (n : ℕ) : IsCube D F (S n) ∧ P (S n) = x - T^[n] x := by
    induction n with
    | zero => exact ⟨.zero, ContinuousMap.ext fun t => by simp [P, S]⟩
    | succ n ih =>
      have hSn : S (n + 1) = S n + Y (T^[n] x) := Finset.sum_range_succ _ _
      rw [hSn]
      refine ⟨ih.1.add (hY _ (hT n).1 (hTδ n)), ?_⟩
      have : P (S n + Y (T^[n] x)) = P (S n) + P (Y (T^[n] x)) :=
        ContinuousMap.ext fun t => map_add p _ _
      rw [this, ih.2, iterate_succ_apply']
      simp only [T]
      abel
  have hdist (n : ℕ) : dist (S n) (S (n + 1)) ≤ C * ‖x‖ * (1 / 2) ^ n := by
    rw [dist_comm, dist_eq_norm, show S (n + 1) = S n + Y (T^[n] x) from Finset.sum_range_succ _ _,
      add_sub_cancel_left]
    refine (hYn _ (hT n).1 (hTδ n)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT n).2 hC
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (C * ‖x‖) (by norm_num) hdist)
  refine ⟨y, (IsCube.isClosed D F).mem_of_tendsto hy (Eventually.of_forall fun n => (hS n).1),
    fun t => ?_, ?_⟩
  · have h1 : Tendsto (fun n => P (S n)) atTop (𝓝 (P y)) := (hP.tendsto y).comp hy
    have h2 : Tendsto (fun n => P (S n)) atTop (𝓝 x) := by
      simp only [fun n => (hS n).2]
      have h0 : Tendsto (fun n => T^[n] x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => (hT n).2) ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul ‖x‖
      simpa using h0.const_sub x
    exact congrArg (fun f : C(Cube, G) => f t) (tendsto_nhds_unique h1 h2)
  · have h0 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (C * ‖x‖) (by norm_num) hdist hy
    have hS0 : S 0 = 0 := Finset.sum_range_zero _
    rw [hS0, dist_zero_left] at h0
    exact h0.trans_eq (by ring)

/-- **Small families in `G` with one more coordinate lift**, if small families in the kernel are
joined to zero by small paths. -/
protected theorem insert [CompleteSpace E] (hp : ∀ e, ‖p e‖ ≤ ‖e‖) (c : Contraction E) (hi : i ∉ D)
    (hF : ∀ q ∈ F, q.1 = i → q.2 = 0 ∨ q.2 = 1) (h : LiftsOn p D {q ∈ F | q.1 ≠ i})
    (hs : SmallPaths p D {q ∈ F | q.1 ≠ i} i) : LiftsOn p (insert i D) F :=
  of_approx hp (exists_approx hp c hi hF h hs)

/-- A family in `G` that vanishes at the start of the coordinate `i` lifts, even if it is not small,
when its faces at the end of this coordinate are free. -/
theorem exists_lift (h : LiftsOn p D F) (hi : i ∈ D) (hF : ∀ q ∈ F, q.1 = i → q.2 = 0)
    (h0 : (i, 0) ∈ F) {x : C(Cube, G)} (hx : IsCube D F x) :
    ∃ y : C(Cube, E), IsCube D F y ∧ ∀ t, p (y t) = x t := by
  obtain ⟨δ, C, hδ, -, h⟩ := h
  obtain ⟨d, hd, hdx⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (continuous_slice i x)) δ hδ
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / d)
  have hR0 : 0 < (R : ℝ) := (by positivity : 0 < 1 / d).trans hR
  have hRd : 1 / (R : ℝ) < d := by
    rw [div_lt_iff₀ hR0]
    rwa [div_lt_iff₀ hd, mul_comm] at hR
  let a (q : ℕ) : C(Cube, I) :=
    ⟨fun t => min (t i) (projIcc 0 1 zero_le_one ((q : ℝ) / R)), by fun_prop⟩
  have hmove (q : ℕ) : IsCube D F (x.comp (move i (a q))) := by
    refine ⟨fun t t' htt' => hx.congr _ _ fun j hj => ?_, fun r hr t ht => hx.face r hr _ ?_⟩
    · rw [move_apply, move_apply]
      rcases eq_or_ne j i with rfl | hji
      · rw [update_self, update_self]
        simp only [a, ContinuousMap.coe_mk, htt' j hj]
      · rw [update_of_ne hji, update_of_ne hji, htt' j hj]
    · rw [move_apply]
      rcases eq_or_ne r.1 i with hri | hri
      · rw [hri, update_self, hF r hr hri]
        rw [hri, hF r hr hri] at ht
        change min (t i) _ = 0
        rw [ht]
        exact min_eq_left (projIcc 0 1 zero_le_one ((q : ℝ) / R)).2.1
      · rwa [update_of_ne hri]
  have hsmall (q : ℕ) : ‖x.comp (move i (a (q + 1))) - x.comp (move i (a q))‖ < δ := by
    refine (ContinuousMap.norm_lt_iff _ hδ).2 fun t => ?_
    have hab : dist (a (q + 1) t) (a q t) < d := by
      refine lt_of_le_of_lt ?_ hRd
      change |((min (t i) (projIcc 0 1 zero_le_one (((q + 1 : ℕ) : ℝ) / R)) : I) : ℝ) -
        (min (t i) (projIcc 0 1 zero_le_one ((q : ℝ) / R)) : I)| ≤ 1 / R
      have hc (u v : I) : ((min u v : I) : ℝ) = min (u : ℝ) v := (Subtype.mono_coe _).map_min
      rw [hc, hc]
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [coe_projIcc, coe_projIcc]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [Nat.cast_succ, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have h1 := hdx hab
    rw [dist_eq_norm] at h1
    exact ((x.comp (slice i (a (q + 1) t)) - x.comp (slice i (a q t))).norm_coe_le_norm t).trans_lt
      h1
  choose y hy hyp _ using fun q => h _ ((hmove (q + 1)).sub (hmove q)) (hsmall q)
  refine ⟨∑ q ∈ Finset.range R, y q, ?_, fun t => ?_⟩
  · exact Finset.sum_induction y (IsCube D F) (fun _ _ => IsCube.add) .zero fun q _ => hy q
  · rw [ContinuousMap.sum_apply, map_sum]
    simp only [hyp, ContinuousMap.sub_apply]
    rw [Finset.sum_range_sub fun q => (x.comp (move i (a q))) t]
    have h1 : a R t = t i := by
      have : projIcc (0 : ℝ) 1 zero_le_one ((R : ℝ) / R) = 1 := by
        rw [div_self hR0.ne']
        exact projIcc_right zero_le_one
      change min (t i) _ = t i
      rw [this]
      exact min_eq_left (t i).2.2
    have h2 : a 0 t = 0 := by
      have : projIcc (0 : ℝ) 1 zero_le_one (((0 : ℕ) : ℝ) / R) = 0 := by
        rw [Nat.cast_zero, zero_div]
        exact projIcc_left zero_le_one
      change min (t i) _ = 0
      rw [this]
      exact min_eq_right (t i).2.1
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, move_apply, move_apply, h1, h2,
      update_eq_self, hx.face _ h0 _ (update_self ..), sub_zero]

end LiftsOn

end ComplementaryLemmas.EilenbergMacLane
