/-
Parameters and parallels of pictures of two storeys.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pieces

/-!
# Parameters and parallels of two storeys

After a birth a parallel is an old one or one of the pair.  The arc of a birth lengthened through
a further layer consists of three pieces, and its parameter is changed so that it runs one unit
ahead near each end.

## Main definitions and results

* `FoamCat.KirbyColour.pairParallel`, `FoamCat.KirbyColour.splitParallel`: the parallels.
* `FoamCat.KirbyColour.shiftNumber`, `FoamCat.KirbyColour.IsSideBySide`: two pairs born in
  either order.
-/

open scoped Manifold ContDiff Topology
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

theorem orient_congr {j k : ℕ} (h : parallelSign j = parallelSign k) : orient j = orient k := by
  funext u
  simp [orient, h]

/-- A change of parameter read in the directions. -/
theorem orient_orientMap (j k : ℕ) (a b v : ℝ) :
    orient k (orientMap j k a b v) = a + b * orient j v :=
  orient_orient k _

theorem eq_orient_of_orient_eq {j : ℕ} {u o : ℝ} (h : orient j u = o) : u = orient j o := by
  rw [← h, orient_orient]

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- The number of the parallel with the number `l` of the component `k` after a pair is born. -/
def shiftNumber (i : Fin n) (j : ℕ) (k : Fin n) (l : ℕ) : ℕ := if k = i then skipPair j l else l

theorem newNumber_eq_shiftNumber (a : Parallel m) :
    newNumber i j a = shiftNumber i j a.1 a.2 :=
  rfl

theorem parallelSign_shiftNumber (i : Fin n) (j : ℕ) (k : Fin n) (l : ℕ) :
    parallelSign (shiftNumber i j k l) = parallelSign l := by
  unfold shiftNumber
  split_ifs <;> simp [parallelSign_skipPair]

/-- Different parallels stay different. -/
theorem injective_newParallel : Injective (newParallel (m := m) i j) := fun a b e => by
  have h1 : a.1 = b.1 := congrArg (fun q : Parallel (addPair m i) => q.1) e
  have h2 : newNumber i j a = newNumber i j b :=
    congrArg (fun q : Parallel (addPair m i) => (q.2 : ℕ)) e
  rcases lt_trichotomy (a.2 : ℕ) b.2 with h | h | h
  · exact absurd h2 (newNumber_lt j h1 h).ne
  · exact parallel_ext h1 h
  · exact absurd h2.symm (newNumber_lt j h1.symm h).ne

/-- The lower (`false`) and the upper (`true`) parallel of a pair. -/
def pairParallel (hj : j ≤ m i) (t : Bool) : Parallel (addPair m i) :=
  ⟨i, ⟨if t then j + 1 else j, by
    simp only [addPair, Pi.add_apply, Pi.single_eq_same]; split_ifs <;> omega⟩⟩

theorem pairParallel_val (hj : j ≤ m i) (t : Bool) :
    ((pairParallel hj t).2 : ℕ) = if t then j + 1 else j :=
  rfl

theorem exists_old_or_pair (hj : j ≤ m i) (b : Parallel (addPair m i)) :
    (∃ a, newParallel i j a = b) ∨ ∃ t, pairParallel hj t = b := by
  rcases parallel_addPair_cases hj b with ⟨hb, hl | hl⟩ | ⟨a, ha, hl⟩
  · exact .inr ⟨false, parallel_ext hb.symm hl.symm⟩
  · exact .inr ⟨true, parallel_ext hb.symm hl.symm⟩
  · exact .inl ⟨a, parallel_ext ha hl⟩

open Classical in
/-- A parallel after a birth as an old one or as one of the pair. -/
def splitParallel (_hj : j ≤ m i) (b : Parallel (addPair m i)) : Parallel m ⊕ Bool :=
  if h : ∃ a, newParallel i j a = b then .inl h.choose
  else .inr (decide ((b.2 : ℕ) = j + 1))

theorem newParallel_ne_pairParallel (hj : j ≤ m i) (a : Parallel m) (t : Bool) :
    newParallel i j a ≠ pairParallel hj t := by
  intro e
  have h1 : a.1 = i := congrArg (fun q : Parallel (addPair m i) => q.1) e
  have h2 : newNumber i j a = if t then j + 1 else j :=
    congrArg (fun q : Parallel (addPair m i) => (q.2 : ℕ)) e
  rcases newNumber_ne j h1 with h | h <;> cases t <;> simp at h2 <;> omega

theorem splitParallel_new (hj : j ≤ m i) (a : Parallel m) :
    splitParallel hj (newParallel i j a) = .inl a := by
  have h : ∃ a', newParallel i j a' = newParallel i j a := ⟨a, rfl⟩
  rw [splitParallel, dif_pos h]
  exact congrArg _ (injective_newParallel h.choose_spec)

theorem splitParallel_pair (hj : j ≤ m i) (t : Bool) :
    splitParallel hj (pairParallel hj t) = .inr t := by
  rw [splitParallel, dif_neg fun ⟨a, e⟩ => newParallel_ne_pairParallel hj a t e]
  cases t <;> simp [pairParallel]

/-- The change of parameter of a parallel of a pair in the lengthened arc of the birth. -/
def pairParam (j : ℕ) : Bool → ℝ → ℝ
  | true => orientMap (j + 1) (j + 1) (3 / 4) (1 / 4)
  | false => orientMap j (j + 1) (1 / 4) (-(1 / 4))

theorem deriv_pairParam_pos (j : ℕ) : ∀ t v, 0 < deriv (pairParam j t) v
  | true, v => deriv_orientMap_pos (by
      rw [mul_left_comm, parallelSign_mul_self]; norm_num) v
  | false, v => deriv_orientMap_pos (by
      rw [parallelSign_succ, show -parallelSign j * (-(1 / 4) * parallelSign j) =
        1 / 4 * (parallelSign j * parallelSign j) by ring, parallelSign_mul_self]
      norm_num) v

theorem differentiable_pairParam (j : ℕ) : ∀ t, Differentiable ℝ (pairParam j t)
  | true => fun _ => (hasDerivAt_orientMap ..).differentiableAt
  | false => fun _ => (hasDerivAt_orientMap ..).differentiableAt

theorem pairParam_mem (j : ℕ) : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, pairParam j t v ∈ Icc (0 : ℝ) 1
  | true, _, hv => orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
  | false, _, hv => orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv

/-- The parameter of the lengthened arc at a point of the upper piece. -/
theorem arcParam_pairParam_true (j : ℕ) (v : ℝ) :
    2 * arcParam j (pairParam j true v) = 1 + orient (j + 1) v := by
  rw [arcParam, pairParam, orient_orientMap]; ring

/-- The parameter of the lengthened arc at a point of the lower piece. -/
theorem arcParam_pairParam_false (j : ℕ) (v : ℝ) :
    2 * arcParam j (pairParam j false v) = -1 - orient j v := by
  rw [arcParam, pairParam, orient_orientMap]; ring

/-- The change of parameter of the arc of the birth in the lengthened arc. -/
def arcInner (j : ℕ) : ℝ → ℝ := orientMap (j + 1) (j + 1) (1 / 4) (1 / 2)

theorem arcParam_arcInner (j : ℕ) (v : ℝ) : 2 * arcParam j (arcInner j v) = arcParam j v := by
  rw [arcParam, arcParam, arcInner, orient_orientMap]; ring

/-- The change of parameter of the lengthened arc: one unit ahead near each end. -/
def stretchParam (j : ℕ) (u : ℝ) : ℝ := orient (j + 1) ((stretch (arcParam j u) / 2 + 1) / 2)

theorem arcParam_stretchParam (j : ℕ) (u : ℝ) :
    2 * arcParam j (stretchParam j u) = stretch (arcParam j u) := by
  rw [arcParam, stretchParam, orient_orient]; ring

theorem isParameterChange_stretchParam (j : ℕ) : IsParameterChange (stretchParam j) := by
  have hd : ∀ u, HasDerivAt (stretchParam j) (parallelSign (j + 1) *
      (deriv stretch (arcParam j u) * (2 * parallelSign (j + 1)) / 2 / 2)) u := fun u =>
    (hasDerivAt_orient (j + 1) _).comp u
      (((((contDiff_stretch.differentiable (by simp) _).hasDerivAt.comp u
        (hasDerivAt_arcParam j u)).div_const 2).add_const 1).div_const 2)
  have hs : parallelSign (j + 1) * parallelSign (j + 1) = 1 := parallelSign_mul_self _
  have hend : ∀ u : ℝ, u = 0 ∨ u = 1 → stretchParam j u = u := fun u hu => by
    rcases arcParam_end j hu with e | e
    · have : orient (j + 1) u = 0 := by rw [arcParam] at e; linarith
      rw [stretchParam, e, stretch_of_le (by norm_num), eq_orient_of_orient_eq this]
      norm_num
    · have : orient (j + 1) u = 1 := by rw [arcParam] at e; linarith
      rw [stretchParam, e, stretch_of_ge (by norm_num), eq_orient_of_orient_eq this]
      norm_num
  refine ⟨(contDiff_orient _).comp ((((contDiff_stretch.comp (contDiff_arcParam j)).div_const 2).add
    contDiff_const).div_const 2), fun u => ?_, hend 0 (.inl rfl), hend 1 (.inr rfl)⟩
  rw [(hd u).deriv]
  calc (0 : ℝ) < deriv stretch (arcParam j u) / 2 := half_pos (deriv_stretch_pos _)
    _ = _ := by linear_combination (-(deriv stretch (arcParam j u)) / 2) * hs

/-- A change of parameter for curves upside down. -/
def revParam (φ : ℝ → ℝ) (v : ℝ) : ℝ := 1 - φ (1 - v)

theorem hasDerivAt_revParam {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (v : ℝ) :
    HasDerivAt (revParam φ) (deriv φ (1 - v)) v := by
  simpa [revParam] using!
    ((hφ _).hasDerivAt.comp v ((hasDerivAt_id' v).const_sub 1)).const_sub 1

theorem flipCurve_revParam (D : ℝ) (e : ℝ → ℝ × ℝ) (φ : ℝ → ℝ) (v : ℝ) :
    flipCurve D e (revParam φ v) = (D - (e (φ (1 - v))).1, (e (φ (1 - v))).2) := by
  simp [flipCurve, revParam]

theorem IsParameterChange.rev {φ : ℝ → ℝ} (hφ : IsParameterChange φ) :
    IsParameterChange (revParam φ) := by
  refine ⟨contDiff_const.sub (hφ.contDiff.comp (contDiff_const.sub contDiff_id)), fun u => ?_,
    by simp [revParam, hφ.map_one], by simp [revParam, hφ.map_zero]⟩
  rw [(hasDerivAt_revParam (hφ.contDiff.differentiable (by simp)) u).deriv]
  exact hφ.deriv_pos _

theorem isParameterChange_id : IsParameterChange fun u : ℝ => u :=
  ⟨contDiff_id, fun u => by rw [deriv_id'']; exact one_pos, rfl, rfl⟩

/-- **Two pairs born in either order**: the pair at `a` of the component `i` and the pair at `c`
of `i'`, which is at `c'` when it is born second, while the first keeps its numbers. -/
structure IsSideBySide (i : Fin n) (a : ℕ) (i' : Fin n) (c c' : ℕ) : Prop where
  commutes : ∀ k l, shiftNumber i' c' k (shiftNumber i a k l) =
    shiftNumber i a k (shiftNumber i' c k l)
  bottom : shiftNumber i' c' i a = a
  top : shiftNumber i' c' i (a + 1) = a + 1
  bottom' : shiftNumber i a i' c = c'
  top' : shiftNumber i a i' (c + 1) = c' + 1

theorem IsSideBySide.parallelSign_eq {a : ℕ} {i' : Fin n} {c c' : ℕ}
    (h : IsSideBySide i a i' c c') : parallelSign c' = parallelSign c := by
  rw [← h.bottom', parallelSign_shiftNumber]

/-- Pairs on different components are side by side. -/
theorem isSideBySide_of_ne {i' : Fin n} (h : i ≠ i') (a c : ℕ) : IsSideBySide i a i' c c := by
  refine ⟨fun k l => ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [shiftNumber, if_neg h, if_neg h.symm]
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk]

/-- A pair to the right of another is side by side with it. -/
theorem isSideBySide_of_le (i : Fin n) {a c : ℕ} (h : a ≤ c) :
    IsSideBySide i a i c (c + 2) := by
  refine ⟨fun k l => ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [shiftNumber, if_true, skipPair] <;>
    (split_ifs <;> omega)

/-- The paths of two layers glued through the number `k` of the middle cable. -/
def gluePath (k : ℕ) (p q : ℝ → ℝ) (v : ℝ) : ℝ := p v + (q (v - 1) - copyRadius k)

theorem contDiff_gluePath {k : ℕ} {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (gluePath k p q) :=
  hp.add ((hq.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)

theorem gluePath_of_le {k : ℕ} {p q : ℝ → ℝ} (hq : ∀ v ≤ (1 / 16 : ℝ), q v = copyRadius k)
    {v : ℝ} (hv : v ≤ 17 / 16) : gluePath k p q v = p v := by
  simp [gluePath, hq (v - 1) (by linarith)]

theorem gluePath_of_ge {k : ℕ} {p q : ℝ → ℝ} (hp : ∀ v ≥ (15 / 16 : ℝ), p v = copyRadius k)
    {v : ℝ} (hv : 15 / 16 ≤ v) : gluePath k p q v = q (v - 1) := by
  simp [gluePath, hp v hv]

end FoamCat.KirbyColour

end
