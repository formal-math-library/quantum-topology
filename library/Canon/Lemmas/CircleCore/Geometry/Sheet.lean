/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarFamily

/-!
# Plain sheets

A sheet `t₁ = m - r x` with `r > 0`, framed as a part of the plane, is a framed bordism for all cuts
between whose levels in the direction `1` the coordinate `x` stays bounded. It is the identity of a
point with any identities on it. Families of such sheets are compatible with the structure maps,
and they can be moved, all at once, to the sheet `t₁ = -x` with unit intervals as cuts.

## Main definitions

* `AdditionalLemmas.CircleCore.Sheet k l`: families of sheets with cuts.
* `AdditionalLemmas.CircleCore.Sheet.toFamily`: their bordisms.
* `AdditionalLemmas.CircleCore.Sheet.contract`: sheets on their way to the standard one.

## Main results

* `AdditionalLemmas.CircleCore.toTuple_eq_sheet`: planar bordisms that are sheets in their box.
-/

open HigherBord HigherFusion Set
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {k k' : Fin 3 → ℕ} {l l' : ℕ}

/-- **Families of sheets** `t₁ = m - r x` over the extended simplex, with cuts: between the levels
of the cuts in the direction `1` the coordinate `x` is bounded. -/
@[ext]
structure Sheet (k : Fin 3 → ℕ) (l : ℕ) where
  /-- The cuts. -/
  I : ∀ i : Fin 3, IntSimplex (k i) l
  /-- The position. -/
  m : ExtSimplex l → ℝ
  /-- The slope. -/
  r : ExtSimplex l → ℝ
  isSmooth : ExtSimplex.IsSmooth m
  isSmooth_r : ExtSimplex.IsSmooth r
  pos : ∀ s, 0 < r s
  bounded : ∃ R : ℝ, ∀ s, m s - (I 1).a 0 s ≤ R * r s ∧ (I 1).b (Fin.last _) s - m s ≤ R * r s

namespace Sheet

variable (T : Sheet k l)

/-- The function whose graph is the sheet. -/
def height : (Fin (l + 1) → ℝ) × ℝ × ℝ → ℝ :=
  fun y => T.isSmooth.choose y.1 - T.isSmooth_r.choose y.1 * y.2.1

theorem height_apply (s : ExtSimplex l) (q : ℝ × ℝ) : T.height (s.1, q) = T.m s - T.r s * q.1 :=
  congrArg₂ (· - · * q.1) (T.isSmooth.choose_spec.2 s) (T.isSmooth_r.choose_spec.2 s)

theorem fderiv_height (s : ExtSimplex l) (q : ℝ × ℝ) :
    fderiv ℝ (fun q => T.height (s.1, q)) q (1, 0) ≠ 0 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => T.m s - T.r s * q.1)
      (-(T.r s • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := (hasFDerivAt_fst.const_mul _).const_sub _
  rw [funext (T.height_apply s), h.fderiv]
  simpa using (T.pos s).ne'

/-- The bordisms of a family of sheets. -/
def toFamily : PlanarFamily 1 k l where
  I := T.I
  h _ := T.height
  contDiff _ := (T.isSmooth.choose_spec.1.comp contDiff_fst).sub
    ((T.isSmooth_r.choose_spec.1.comp contDiff_fst).mul (by fun_prop))
  bounded := by
    refine T.bounded.imp fun R hR _ s x t ht hx => ?_
    rw [height_apply] at hx
    change T.m s - T.r s * x = _ at hx
    have h1 := ht 1
    have h2 := hR s
    exact abs_le.2 ⟨le_of_mul_le_mul_right (by linarith [h1.2]) (T.pos s),
      le_of_mul_le_mul_right (by linarith [h1.1]) (T.pos s)⟩
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero _ _ s x t _ _ _ := T.fderiv_height s (x, t 0)
  cut_one _ _ s x t _ _ _ := ⟨_, T.fderiv_height s (x, t 0)⟩

/-- Sheets pull back along maps of parameters. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) : Sheet k l' where
  I i := (T.I i).spatial f
  m s := T.m (ExtSimplex.map f s)
  r s := T.r (ExtSimplex.map f s)
  isSmooth := T.isSmooth.comp_map f
  isSmooth_r := T.isSmooth_r.comp_map f
  pos s := T.pos (ExtSimplex.map f s)
  bounded := T.bounded.imp fun _ h s => h (ExtSimplex.map f s)

/-- Sheets with selected cuts. -/
def reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : Sheet k' l where
  I i := (T.I i).reindex (g i)
  m := T.m
  r := T.r
  isSmooth := T.isSmooth
  isSmooth_r := T.isSmooth_r
  pos := T.pos
  bounded := T.bounded.imp fun _ h s =>
    ⟨(sub_le_sub_left ((T.I 1).a_mono 0 (g 1 0) (Fin.zero_le _) s) _).trans (h s).1,
      (sub_le_sub_right ((T.I 1).b_mono (g 1 (Fin.last _)) (Fin.last _) (Fin.le_last _) s) _).trans
        (h s).2⟩

/-- The standard sheet `t₁ = -x`, with unit intervals as cuts. -/
def unit (k : Fin 3 → ℕ) (l : ℕ) : Sheet k l where
  I i := IntSimplex.const (k i) l 0 1 zero_lt_one
  m _ := 0
  r _ := 1
  isSmooth := ExtSimplex.isSmooth_const 0
  isSmooth_r := ExtSimplex.isSmooth_const 1
  pos _ := one_pos
  bounded := ⟨1, fun _ => ⟨by norm_num [IntSimplex.const], by norm_num [IntSimplex.const]⟩⟩

/-- **Sheets on their way to the standard one**: at the vertices with `c = 0` they have not moved,
at those with `c = 1` they have arrived. -/
def contract (c : Fin (l + 1) → ℝ) : Sheet k l where
  I i := (T.I i).contract c
  m s := (1 - Real.smoothTransition (ExtSimplex.affine c s)) * T.m s
  r s := (1 - Real.smoothTransition (ExtSimplex.affine c s)) * T.r s +
    Real.smoothTransition (ExtSimplex.affine c s)
  isSmooth := ((ExtSimplex.isSmooth_const 1).sub
    ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)).mul T.isSmooth
  isSmooth_r := (((ExtSimplex.isSmooth_const 1).sub
    ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)).mul
      T.isSmooth_r).add
        ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)
  pos s := by
    have h1 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
    have h2 := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one (ExtSimplex.affine c s)))
      (T.pos s).le
    rcases h1.eq_or_lt with h | h
    · simpa [← h] using T.pos s
    · exact add_pos_of_nonneg_of_pos h2 h
  bounded := by
    obtain ⟨R, hR⟩ := T.bounded
    refine ⟨max R 1, fun s => ?_⟩
    have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
    have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (ExtSimplex.affine c s))
    change (1 - Real.smoothTransition (ExtSimplex.affine c s)) * T.m s -
        (1 - Real.smoothTransition (ExtSimplex.affine c s)) * (T.I 1).a 0 s ≤ _ ∧
      (1 - Real.smoothTransition (ExtSimplex.affine c s)) * (T.I 1).b (Fin.last _) s +
        Real.smoothTransition (ExtSimplex.affine c s) -
          (1 - Real.smoothTransition (ExtSimplex.affine c s)) * T.m s ≤ _
    set w := Real.smoothTransition (ExtSimplex.affine c s)
    have h2 := mul_le_mul_of_nonneg_left ((hR s).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left R 1) (T.pos s).le)) h1
    have h3 := mul_le_mul_of_nonneg_left ((hR s).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left R 1) (T.pos s).le)) h1
    have h4 := mul_le_mul_of_nonneg_left (le_max_right R 1) h0
    exact ⟨by linarith, by linarith⟩

theorem contract_spatial (c : Fin (l + 1) → ℝ) (f : Fin (l' + 1) → Fin (l + 1)) :
    (T.contract c).spatial f = (T.spatial f).contract (c ∘ f) :=
  Sheet.ext (funext fun i => IntSimplex.contract_spatial f c (T.I i)) (funext fun s => by
    change (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) * _ =
      (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * _
    rw [ExtSimplex.affine_map]
    rfl) (funext fun s => by
    change (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) * _ +
        Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s)) =
      (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * _ +
        Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)
    rw [ExtSimplex.affine_map]
    rfl)

variable {T} in
/-- Where the sheets have not moved. -/
theorem contract_eq_self {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0) : T.contract c = T := by
  obtain rfl : c = fun _ => 0 := funext hc
  refine Sheet.ext (funext fun i => IntSimplex.contract_zero (T.I i)) (funext fun s => ?_)
    (funext fun s => ?_)
  · change (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s)) * T.m s = T.m s
    rw [ExtSimplex.affine_zero, Real.smoothTransition.zero, sub_zero, one_mul]
  · change (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s)) * T.r s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s) = T.r s
    rw [ExtSimplex.affine_zero, Real.smoothTransition.zero, sub_zero, one_mul, add_zero]

variable {T} in
/-- Where the sheets have arrived. -/
theorem contract_eq_unit {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1) : T.contract c = unit k l := by
  obtain rfl : c = fun _ => 1 := funext hc
  refine Sheet.ext (funext fun i => IntSimplex.contract_one (T.I i)) (funext fun s => ?_)
    (funext fun s => ?_)
  · change (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s)) * T.m s = 0
    rw [ExtSimplex.affine_one, Real.smoothTransition.one, sub_self, zero_mul]
  · change (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s)) * T.r s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s) = 1
    rw [ExtSimplex.affine_one, Real.smoothTransition.one, sub_self, zero_mul, zero_add]

/-- The sheets are compatible with the maps of parameters. -/
theorem toTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) :
    T.toFamily.toTuple.spatial f = (T.spatial f).toFamily.toTuple := by
  rw [PlanarFamily.toTuple_spatial]
  refine PlanarFamily.toTuple_eq rfl fun _ => Set.ext fun x => and_congr_left fun _ => ?_
  refine Eq.congr_left ?_
  exact (T.height_apply (ExtSimplex.map f x.2.2) (x.1 0, x.2.1 0)).trans
    ((T.spatial f).height_apply x.2.2 (x.1 0, x.2.1 0)).symm

/-- The sheets are compatible with the choice of cuts. -/
theorem toTuple_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    T.toFamily.toTuple.reindex g = (T.reindex g).toFamily.toTuple :=
  PlanarFamily.toTuple_reindex _ g

end Sheet

/-- Planar bordisms are equal if they agree between their cuts. -/
theorem toTuple_eq_of_iff {P Q : PlanarFamily 1 k l} (hI : P.I = Q.I)
    (h : ∀ (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily P.I →
      (P.h 0 (s.1, x, t 0) = t 1 ↔ Q.h 0 (s.1, x, t 0) = t 1)) : P.toTuple = Q.toTuple :=
  PlanarFamily.toTuple_eq hI fun β => by
    obtain rfl := Fin.fin_one_eq_zero β
    refine Set.ext fun x => (and_congr_left fun hx => h x.2.2 (x.1 0) x.2.1 hx).trans
      (and_congr_right fun _ => ?_)
    rw [hI]

/-- **A planar bordism that is a sheet in its box** is the bordism of this sheet. -/
theorem toTuple_eq_sheet {P : PlanarFamily 1 k l} {T : Sheet k l} (hI : P.I = T.I)
    (h : ∀ (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily P.I →
      (P.h 0 (s.1, x, t 0) = t 1 ↔ T.m s - T.r s * x = t 1)) : P.toTuple = T.toFamily.toTuple :=
  toTuple_eq_of_iff hI fun s x t ht => (h s x t ht).trans
    (Eq.congr_left (T.height_apply s (x, t 0)).symm)

end AdditionalLemmas.CircleCore

end
