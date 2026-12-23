import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.Checks.PointedMorita.FlagGridFaces
import Canon.Lemmas.Checks.PointedMorita.LineFaces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The half-spaces of a flag

The hyperplane on which the coordinate `k` is zero cuts `ℝⁿ` into two half-spaces.  Either of them
is the image of an open embedding of `ℝⁿ` that sends the flag grids for the flag of length `k` to
those for the flag of length `k + 1`, over the source or the target of a `(k + 1)`-morphism.

## Main definitions

* `FactorizationHomology.halfSpace`: the embedding of `ℝⁿ` as a half-space, direction by direction.
* `FactorizationHomology.flagEnd`: the source and the target of a `(k + 1)`-morphism.
* `FactorizationHomology.CubeFlagGrid.toHalf`: the functor of flag grids.
-/

universe u

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {e : Fin n → ℝ → ℝ}

/-- The map of `ℝⁿ` that is given by a map of the line in every direction. -/
def coordinateMap (e : Fin n → ℝ → ℝ) (x : ULift.{u} (Fin n → ℝ)) : ULift.{u} (Fin n → ℝ) :=
  ⟨Pi.map e x.down⟩

/-- Increasing continuous maps of the line give an open embedding of `ℝⁿ`. -/
theorem isOpenEmbedding_coordinateMap (he : ∀ d, StrictMono (e d)) (hc : ∀ d, Continuous (e d)) :
    IsOpenEmbedding (coordinateMap.{u} e) :=
  have h : IsOpenEmbedding (Pi.map e) := .of_continuous_injective_isOpenMap (Continuous.piMap hc)
    (Function.Injective.piMap fun d => (he d).injective)
    (.piMap (fun d => isOpenMap_of_strictMono (he d) (hc d)) (by simp))
  (Homeomorph.ulift.symm.isOpenEmbedding.comp h).comp Homeomorph.ulift.isOpenEmbedding

/-- Increasing continuous maps of the line send boxes to boxes. -/
theorem coordinateMap_image_box (he : ∀ d, StrictMono (e d)) (hc : ∀ d, Continuous (e d))
    (a b : Fin n → ℝ) :
    coordinateMap.{u} e '' (ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (a d) (b d)) =
      ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (e d (a d)) (e d (b d)) := by
  simp_rw [← fun d => (hc d).image_Ioo_of_strictMono (he d), ← Set.piMap_image_univ_pi]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.down, hy, rfl⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨⟨y⟩, hy, ULift.ext _ _ hx⟩

/-- The embedding of the line in itself whose image consists of the negative numbers, for `v = 0`,
or of the positive numbers, for `v = 1`. -/
def halfLine (v : Fin 2) (t : ℝ) : ℝ :=
  if v = 0 then -(Real.exp (-t) / 3) else Real.exp t / 3

theorem halfLine_ne_zero (v : Fin 2) (t : ℝ) : halfLine v t ≠ 0 := by
  unfold halfLine
  split_ifs <;> simp [Real.exp_ne_zero]

/-- The embedding of the line sends `(-1, 1)` to `(-1, 0)` or `(0, 1)`. -/
theorem halfLine_mem (v : Fin 2) {t : ℝ} (h : -1 < t) (h' : t < 1) :
    (v : ℝ) - 1 < halfLine v t ∧ halfLine v t < v := by
  have h₁ := (Real.exp_lt_exp.2 (neg_lt.1 h)).trans Real.exp_one_lt_three
  have h₂ := (Real.exp_lt_exp.2 h').trans Real.exp_one_lt_three
  have h₃ := Real.exp_pos t
  have h₄ := Real.exp_pos (-t)
  fin_cases v <;> simp [halfLine] <;> constructor <;> linarith

/-- The maps of the line that embed `ℝⁿ` as a half-space: they are the identity in all directions
except `k`. -/
def halfSpace (k : ℕ) (v : Fin 2) (d : Fin n) : ℝ → ℝ :=
  if (d : ℕ) = k then halfLine v else id

theorem strictMono_halfSpace (k : ℕ) (v : Fin 2) (d : Fin n) : StrictMono (halfSpace k v d) := by
  unfold halfSpace halfLine
  split_ifs
  · exact fun s t h => by linarith [Real.exp_lt_exp.2 (neg_lt_neg h)]
  · exact fun s t h => by linarith [Real.exp_lt_exp.2 h]
  · exact strictMono_id

theorem continuous_halfSpace (k : ℕ) (v : Fin 2) (d : Fin n) : Continuous (halfSpace k v d) := by
  unfold halfSpace halfLine
  split_ifs <;> fun_prop

/-- The source, for `v = 0`, or the target, for `v = 1`, of a `(k + 1)`-morphism: the map of shapes
that is constant at `v` in the direction `k` and the identity in all other directions. -/
def flagEnd (n k : ℕ) (v : Fin 2) : flagIndex n k ⟶ flagIndex n (k + 1) := fun d =>
  SimplexCategory.Hom.mk
    { toFun := fun j => ⟨if (d : ℕ) = k then v else j, by
        have hj := j.2
        have hv := v.2
        revert hj
        generalize (j : ℕ) = j
        simp only [flagIndex]
        split_ifs <;> simp <;> omega⟩
      monotone' := fun i j h => by
        simp only [Fin.mk_le_mk]
        split_ifs
        exacts [le_rfl, h] }

/-- The half-space is compatible with the intervals to which flag grids are subordinate. -/
theorem halfSpace_mem (k : ℕ) (v : Fin 2) (d : Fin n) (j : Fin ((flagIndex n k d).len + 1)) (t : ℝ)
    (h : (j : ℝ) - 1 < t) (h' : t < flagUpper n k d j) :
    (((flagEnd n k v d).toOrderHom j : ℕ) : ℝ) - 1 < halfSpace k v d t ∧
      halfSpace k v d t < flagUpper n (k + 1) d ((flagEnd n k v d).toOrderHom j) := by
  have hv : ((flagEnd n k v d).toOrderHom j : ℕ) = if (d : ℕ) = k then (v : ℕ) else j := rfl
  rw [flagUpper] at h' ⊢
  rw [halfSpace, hv]
  by_cases hd : (d : ℕ) = k
  · have hl : (flagIndex n k d).len = 0 := congrArg SimplexCategory.len (if_neg hd.not_lt)
    have hj : (j : ℕ) = 0 := by omega
    rw [if_neg hd.not_lt] at h'
    rw [hj, Nat.cast_zero, zero_sub] at h
    rw [if_pos hd, if_pos hd, if_pos (hd.trans_lt k.lt_succ_self)]
    exact halfLine_mem v h h'
  · rw [if_neg hd, if_neg hd]
    refine ⟨h, h'.trans_eq ?_⟩
    split_ifs <;> first | rfl | omega

/-- The functor of flag grids that is given by the embedding of `ℝⁿ` as a half-space. -/
def CubeFlagGrid.toHalf (n k : ℕ) (v : Fin 2) :
    CubeFlagGrid.{u} n k ⥤ CubeFlagGrid.{u} n (k + 1) :=
  FlagGrid.map (flagEnd n k v) (strictMono_halfSpace k v) (halfSpace_mem k v)

end FactorizationHomology
