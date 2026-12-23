/-
Complexes with local conditions on a space, and their Čech complexes.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels
import Mathlib.Topology.Neighborhoods

/-!
# Complexes with local conditions

A complex with local conditions on a space `X` is a complex `A` with a filtration over each subset
`V` of `X`, larger for smaller `V`.  Examples are the singular cochains of an open subset `U` of `X`
whose restrictions to `U ∩ V` belong to a canonical truncation.

Its Čech complex consists of the functions on the tuples of points of `X`, with values that satisfy
the conditions over the intersections of neighbourhoods of the points.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex X`: the complexes with local conditions.
* `FurtherNotions.DeligneWeight.LocalComplex.cechD`: the differential of the Čech complex.
* `FurtherNotions.DeligneWeight.LocalComplex.cechStep`: the filtration of the Čech complex.
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

/-- A **complex with local conditions** on the space `X`: an additive group `A` with a differential
and, over each subset `V`, the subgroups `P V n m` of the elements of degree `n` that belong over
`V` to the step `m` of a filtration. -/
structure LocalComplex (X : Type u) where
  /-- The elements of all degrees. -/
  A : Type v
  [addCommGroup : AddCommGroup A]
  /-- The differential. -/
  d : A →+ A
  /-- The elements of degree `n` that belong to the step `m` over the subset `V`. -/
  P : Set X → ℤ → ℤ → AddSubgroup A
  d_d : ∀ a, d (d a) = 0
  anti : ∀ {V V' : Set X}, V ⊆ V' → ∀ {n m a}, a ∈ P V' n m → a ∈ P V n m
  mono : ∀ {V : Set X} {n m m' : ℤ}, m ≤ m' → ∀ {a}, a ∈ P V n m → a ∈ P V n m'
  d_mem : ∀ {V : Set X} {n m : ℤ} {a : A}, a ∈ P V n m → d a ∈ P V (n + 1) m
  /-- Over the empty set there is no condition but that on the degree. -/
  mem_empty : ∀ {n m : ℤ} {a : A}, a ∈ P ∅ n m → ∀ m', a ∈ P ∅ n m'

namespace LocalComplex

variable {X : Type u} (F : LocalComplex.{u, v} X)

instance : AddCommGroup F.A := F.addCommGroup

/-- The Čech cochains: the functions on the tuples of points. -/
abbrev Cech : Type (max u v) := ∀ b : ℕ, (Fin (b + 1) → X) → F.A

/-- The alternating sum over the points that are left out. -/
def cechFace : F.Cech →+ F.Cech where
  toFun w
    | 0, _ => 0
    | b + 1, x => ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) • w b (x ∘ j.succAbove)
  map_zero' := by
    funext b x
    cases b <;> simp
  map_add' v w := by
    funext b x
    cases b <;> simp [Finset.sum_add_distrib]

@[simp] theorem cechFace_zero (w : F.Cech) (x : Fin 1 → X) : F.cechFace w 0 x = 0 := rfl

theorem cechFace_succ (w : F.Cech) (b : ℕ) (x : Fin (b + 2) → X) :
    F.cechFace w (b + 1) x = ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) • w b (x ∘ j.succAbove) := rfl

theorem cechFace_cechFace (w : F.Cech) : F.cechFace (F.cechFace w) = 0 := by
  funext b x
  rcases b with _ | _ | b
  · rfl
  · simp [cechFace_succ]
  · simp only [cechFace_succ, Finset.smul_sum, smul_smul]
    refine WeightFiltration.sum_sum_eq_zero (fun j i => ((-1 : ℤ) ^ (j : ℕ) * (-1) ^ (i : ℕ)) •
      w b ((x ∘ j.succAbove) ∘ i.succAbove)) fun i j h => ?_
    have hx : (x ∘ j.succ.succAbove) ∘ i.succAbove = (x ∘ i.castSucc.succAbove) ∘ j.succAbove :=
      funext fun k => congrArg x (by
        have h1 := Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j k
        rwa [Fin.succAbove_castSucc_of_le _ _ h, Fin.predAbove_castSucc_of_le _ _ h] at h1)
    rw [hx, ← add_smul]
    simp [pow_succ, mul_comm]

/-- The **differential of the Čech complex**. -/
def cechD : F.Cech →+ F.Cech where
  toFun w b x := (-1 : ℤ) ^ b • F.d (w b x) + F.cechFace w b x
  map_zero' := by
    funext b x
    simp
  map_add' v w := by
    funext b x
    simp [add_add_add_comm]

theorem cechD_apply (w : F.Cech) (b : ℕ) (x : Fin (b + 1) → X) :
    F.cechD w b x = (-1 : ℤ) ^ b • F.d (w b x) + F.cechFace w b x := rfl

theorem cechD_cechD (w : F.Cech) : F.cechD (F.cechD w) = 0 := by
  funext b x
  have h : F.cechFace (F.cechD w) b x =
      -((-1 : ℤ) ^ b • F.d (F.cechFace w b x)) + F.cechFace (F.cechFace w) b x := by
    cases b with
    | zero => simp
    | succ b =>
      simp only [cechFace_succ, cechD_apply, smul_add, Finset.sum_add_distrib, map_sum, map_zsmul,
        Finset.smul_sum, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, neg_neg]
      congr 1
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [cechD_apply, h, cechFace_cechFace, cechD_apply]
  simp [F.d_d]

variable {F} {n m : ℤ} {w : F.Cech} {N : X → Set X}

theorem cechFace_mem {b : ℕ} (hw : ∀ x : Fin (b + 1) → X, w b x ∈ F.P (⋂ j, N (x j)) (n - b) m)
    (x : Fin (b + 2) → X) :
    F.cechFace w (b + 1) x ∈ F.P (⋂ j, N (x j)) (n + 1 - (b + 1 : ℕ)) m := by
  rw [cechFace_succ]
  refine sum_mem fun j _ => zsmul_mem ?_ _
  have h := hw (x ∘ j.succAbove)
  rw [show n - (b : ℤ) = n + 1 - ((b + 1 : ℕ) : ℤ) by push_cast; ring] at h
  exact F.anti (fun _ hy => mem_iInter.2 fun _ => mem_iInter.1 hy _) h

variable [TopologicalSpace X]

variable (F n m) in
/-- The **filtration of the Čech complex**: the cochains of degree `n` whose value at the points `x`
belongs to the step `m` over the intersection of neighbourhoods of these points. -/
def cechStep : AddSubgroup F.Cech where
  carrier := {w | ∃ N : X → Set X, (∀ x, N x ∈ 𝓝 x) ∧
    ∀ b (x : Fin (b + 1) → X), w b x ∈ F.P (⋂ j, N (x j)) (n - b) m}
  zero_mem' := ⟨fun _ => univ, fun _ => Filter.univ_mem, fun _ _ => zero_mem _⟩
  add_mem' := fun ⟨N, hN, h⟩ ⟨N', hN', h'⟩ => ⟨fun x => N x ∩ N' x,
    fun x => Filter.inter_mem (hN x) (hN' x), fun b x => add_mem
      (F.anti (iInter_mono fun _ => inter_subset_left) (h b x))
      (F.anti (iInter_mono fun _ => inter_subset_right) (h' b x))⟩
  neg_mem' := fun ⟨N, hN, h⟩ => ⟨N, hN, fun b x => neg_mem (h b x)⟩

theorem cechStep_mono {m' : ℤ} (h : m ≤ m') : F.cechStep n m ≤ F.cechStep n m' :=
  fun _ ⟨N, hN, hw⟩ => ⟨N, hN, fun b x => F.mono h (hw b x)⟩

theorem cechD_mem (hw : w ∈ F.cechStep n m) : F.cechD w ∈ F.cechStep (n + 1) m := by
  obtain ⟨N, hN, hw⟩ := hw
  refine ⟨N, hN, fun b x => add_mem (zsmul_mem ?_ _) ?_⟩
  · have h := F.d_mem (hw b x)
    rwa [show n - (b : ℤ) + 1 = n + 1 - b by ring] at h
  · cases b with
    | zero => exact zero_mem _
    | succ b => exact cechFace_mem (hw b) x

end LocalComplex

end FurtherNotions.DeligneWeight

end
