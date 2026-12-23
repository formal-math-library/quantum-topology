import Canon.Lemmas.HomotopyFinite.Weight
import Canon.Lemmas.Topology.CubeLifts

/-!
# Weak equivalences and homotopy fibres

Let `p : X → Y` be a map and `h : X' → X` a weak equivalence. Then `h` gives a weak equivalence from
the homotopy fibre of `p ∘ h` over a point `b` to the one of `p`.

## Main results

* `ComplementaryLemmas.HomotopyFibre.isPiBijective_map`
-/

universe u

open DeltaGeneratedQuillen HomotopyFinite Set
open scoped Topology unitInterval

namespace ComplementaryLemmas.HomotopyFibre

variable {X X' Y : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-- The points of `X` with a path in `Y` from their image to `b`. -/
abbrev PathsTo (p : C(X, Y)) (b : Y) : Type u :=
  {q : X × C(I, Y) // q.2 0 = p q.1 ∧ q.2 1 = b}

variable (h : C(X', X)) (p : C(X, Y)) (b : Y)

/-- The points of `X'` with a path in `X` to their image, and a path in `Y` from the image of the
start of the first path to `b`. -/
abbrev TwoPaths : Type u :=
  {q : EndPaths h × C(I, Y) // q.2 0 = p (q.1.1.2 0) ∧ q.2 1 = b}

variable {h p b}

/-- The second path, continued by the image of the reversed first path for negative times. -/
noncomputable def value (q : TwoPaths h p b × ℝ) : Y :=
  if q.2 ≤ 0 then p (q.1.1.1.1.2 (projIcc 0 1 zero_le_one (-q.2)))
    else q.1.1.2 (projIcc 0 1 zero_le_one q.2)

/-- The values depend continuously on the paths and on the time. -/
theorem continuous_value : Continuous (value : TwoPaths h p b × ℝ → Y) := by
  refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun q hq => ?_
  · have h₁ : Continuous fun q : TwoPaths h p b × ℝ => q.1.1.1.1.2 := by fun_prop
    exact p.continuous.comp (continuous_eval.comp (h₁.prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd.neg)))
  · have h₁ : Continuous fun q : TwoPaths h p b × ℝ => q.1.1.2 := by fun_prop
    exact continuous_eval.comp (h₁.prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  · rw [hq, neg_zero, projIcc_left]
    exact q.1.2.1.symm

/-- For negative times the values are those of the image of the first path. -/
theorem value_neg (q : TwoPaths h p b) (s : I) : value (q, -s) = p (q.1.1.1.2 s) := by
  rw [value, if_pos (neg_nonpos.2 s.2.1), neg_neg, projIcc_val]

/-- For times in the unit interval the values are those of the second path. -/
theorem value_coe (q : TwoPaths h p b) (s : I) : value (q, s) = q.1.2 s := by
  rcases eq_or_lt_of_le s.2.1 with hs | hs
  · obtain rfl : s = 0 := Subtype.ext hs.symm
    exact (congrArg (fun u : ℝ => value (q, u)) neg_zero.symm).trans
      ((value_neg q 0).trans q.2.1.symm)
  · rw [value, if_neg (not_le.2 hs), projIcc_val]

/-- Moving along the first path up to the time `s`. -/
noncomputable def slide : C(TwoPaths h p b × I, TwoPaths h p b) := by
  let ω : C((TwoPaths h p b × I) × I, X) := ⟨fun q => q.1.1.1.1.1.2 (max q.1.2 q.2), by
    have h₁ : Continuous fun q : (TwoPaths h p b × I) × I => q.1.1.1.1.1.2 := by fun_prop
    exact continuous_eval.comp (h₁.prodMk (by fun_prop))⟩
  let γ : C((TwoPaths h p b × I) × I, Y) :=
    ⟨fun q => value (q.1.1, (q.2 : ℝ) * (1 + q.1.2) - q.1.2), continuous_value.comp
      ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))⟩
  refine ⟨fun q => ⟨(⟨(q.1.1.1.1.1, ω.curry q), ?_⟩, γ.curry q), ?_, ?_⟩, ?_⟩
  · exact (congrArg q.1.1.1.1.2 (max_eq_right unitInterval.le_one')).trans q.1.1.1.2
  · refine (congrArg (fun u : ℝ => value (q.1, u)) ?_).trans ((value_neg q.1 q.2).trans
      (congrArg (fun s => p (q.1.1.1.1.2 s)) (max_eq_left unitInterval.nonneg').symm))
    simp
  · exact (congrArg (fun u : ℝ => value (q.1, u)) (by simp)).trans ((value_coe q.1 1).trans q.1.2.2)
  · exact (((by fun_prop : Continuous fun q : TwoPaths h p b × I => q.1.1.1.1.1).prodMk
      ω.curry.continuous).subtype_mk _ |>.prodMk γ.curry.continuous).subtype_mk _

/-- At time zero nothing has moved. -/
theorem slide_zero (q : TwoPaths h p b) : slide (q, 0) = q := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
    (ContinuousMap.ext fun t => ?_))
  · exact congrArg q.1.1.1.2 (max_eq_right unitInterval.nonneg')
  · exact (congrArg (fun u : ℝ => value (q, u)) (by simp)).trans (value_coe q t)

/-- At time one the first path is constant. -/
theorem slide_one_fst (q : TwoPaths h p b) (t : I) : (slide (q, 1)).1.1.1.2 t = h q.1.1.1.1 :=
  (congrArg q.1.1.1.2 (max_eq_left unitInterval.le_one')).trans q.1.1.2

/-- A weak equivalence gives weak equivalences of homotopy fibres. -/
theorem isPiBijective_map (hh : IsPiBijective h) (p : C(X, Y)) (b : Y) :
    IsPiBijective (⟨fun q => ⟨(h q.1.1, q.1.2), q.2⟩, by fun_prop⟩ :
      C(PathsTo (p.comp h) b, PathsTo p b)) := by
  let i : C(PathsTo (p.comp h) b, TwoPaths h p b) :=
    ⟨fun q => ⟨(⟨(q.1.1, .const I (h q.1.1)), rfl⟩, q.1.2), q.2⟩, by fun_prop⟩
  let r : C(TwoPaths h p b, PathsTo (p.comp h) b) :=
    ⟨fun q => ⟨(q.1.1.1.1, (slide (q, 1)).1.2),
      (slide (q, 1)).2.1.trans (congrArg p (slide_one_fst q 0)), (slide (q, 1)).2.2⟩, by fun_prop⟩
  have hi : IsPiBijective i := by
    refine isPiBijective_of_homotopyEquiv ⟨i, r,
      .symm ⟨⟨⟨fun q => ⟨(q.2.1.1, (slide (i q.2, q.1)).1.2), (slide (i q.2, q.1)).2.1,
        (slide (i q.2, q.1)).2.2⟩, by fun_prop⟩, fun q => ?_, fun q => rfl⟩⟩,
      .symm ⟨⟨slide.comp .prodSwap, fun q => slide_zero q, fun q => ?_⟩⟩⟩
    · exact Subtype.ext (Prod.ext rfl
        (congrArg (fun w : TwoPaths h p b => w.1.2) (slide_zero (i q))))
    · exact Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext rfl (ContinuousMap.ext (slide_one_fst q)))) rfl)
  let e : C(TwoPaths h p b, PathsTo p b) := ⟨fun q => ⟨(q.1.1.1.2 0, q.1.2), q.2⟩, by fun_prop⟩
  refine isPiBijective_comp (f := i) (g := e) hi (isPiBijective_of_hasCubeLifts fun n β c hβ => ?_)
  obtain ⟨L, hL, hL'⟩ := hasCubeLifts_endPathsStart hh n ⟨fun s => (β s).1.1, by fun_prop⟩
    ⟨fun t => (c t).1.1, by fun_prop⟩ fun s => congrArg (fun w : PathsTo p b => w.1.1) (hβ s)
  have hL'' (t) : (L t).1.2 0 = (c t).1.1 := DFunLike.congr_fun hL' t
  refine ⟨⟨fun t => ⟨(L t, (c t).1.2), (c t).2.1.trans (congrArg p (hL'' t).symm), (c t).2.2⟩,
    by fun_prop⟩, fun s => ?_, ContinuousMap.ext fun t => Subtype.ext (Prod.ext (hL'' t) rfl)⟩
  exact Subtype.ext (Prod.ext (hL s) (congrArg (fun w : PathsTo p b => w.1.2) (hβ s)))

end ComplementaryLemmas.HomotopyFibre
