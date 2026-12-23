/-
Tests for the basepoint-insertion maps of an operad.
-/
import Canon.AlgebraicTopology.Operad.Degeneracy
import Canon.AlgebraicTopology.Operad.Monad.Widening.RecoversSource
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for `Operad.degeneracy`

* `σᵢ(c)` is `γ(c; sᵢ)`, relabelled along the order-preserving bijection of the inputs.
* The source's formula in the endomorphism operad of a based space: `σᵢ(c) = c ∘ sᵢ`, where `sᵢ`
  inserts the basepoint as the coordinate of index `i`.  Values: for the first projection
  `ℝ² → ℝ`, `σ₀` is the constant map `0` and `σ₁` is the identity; for
  `c (y₀, y₁, y₂) = y₀ + 2 y₁ + 3 y₂`, the three maps `σ₀ c`, `σ₁ c`, `σ₂ c` are
  `2a + 3b`, `a + 3b`, `a + 2b`.
* In every algebra over the operad, `θ(σᵢ c; y) = θ(c; sᵢ y)`; maps of operads commute with `σᵢ`.
* In the associative operad, `σᵢ` deletes the letter `i` from a word.
-/

namespace OperadDegeneracySanity

universe u v

open scoped BigOperators

section General

variable (C : Operad.{u})

/-- Reading an operation in another arity along an equality is relabelling along the
order-preserving bijection of the inputs. -/
theorem cast_eq_relabel {m n : ℕ} (h : m = n) (c : C.ops m) :
    h ▸ c = C.relabel (finCongr h) c := by
  subst h
  exact (C.relabel_refl c).symm

/-- `σᵢ(c)` is `γ(c; sᵢ)`, relabelled along the order-preserving bijection of the inputs. -/
theorem degeneracy_eq_relabel {j : ℕ} (i : Fin (j + 1)) (c : C.ops (j + 1)) :
    C.degeneracy i c = C.relabel (finCongr (Operad.sum_arity_pointOrUnit i))
      (C.comp (fun l => cond (decide (l = i)) 0 1) c fun l =>
        C.toData.pointOrUnit (decide (l = i))) :=
  cast_eq_relabel C _ _

/-- The entries of `sᵢ`: the point of `C(0)` and the unit of `C(1)`. -/
theorem pointOrUnit_eq :
    C.toData.pointOrUnit true = (default : C.ops 0) ∧ C.toData.pointOrUnit false = C.one :=
  ⟨rfl, rfl⟩

/-- In an algebra over the operad, with action `θ` and basepoint `x₀`:
`θ(σᵢ c; y) = θ(c; sᵢ y)`, where `sᵢ y` is `y` with `x₀` inserted as the coordinate of index
`i`. -/
theorem act_degeneracy {X : Type v} [TopologicalSpace X] {x₀ : X} (A : C.Algebra X x₀) {j : ℕ}
    (i : Fin (j + 1)) (c : C.ops (j + 1)) (y : Fin j → X) :
    A.act (C.degeneracy i c) y = A.act c (Fin.insertNth i x₀ y) := by
  have hpt : ∀ b : Bool, b = true → ∀ z : Fin (cond b 0 1) → X,
      A.act (C.toData.pointOrUnit b) z = x₀ := by
    rintro b rfl z
    have hz : z = Fin.elim0 := funext fun r => Fin.elim0 r
    rw [hz]
    exact A.act_zero
  have hunit : ∀ b : Bool, b = false → ∀ (z : Fin (cond b 0 1) → X) (t : Fin (cond b 0 1)),
      A.act (C.toData.pointOrUnit b) z = z t := by
    rintro b rfl z t
    exact (A.act_one z).trans (congrArg z (Fin.ext (by
      have := t.2
      simp only [cond_false] at this
      change (0 : ℕ) = t
      omega)))
  rw [degeneracy_eq_relabel, A.act_relabel, A.act_comp]
  congr 1
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Fin.insertNth_apply_same]
    exact hpt _ (decide_eq_true rfl) _
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [Fin.insertNth_apply_succAbove]
    have hb : decide (i.succAbove l' = i) = false := decide_eq_false (Fin.succAbove_ne i l')
    have ht : 0 < cond (decide (i.succAbove l' = i)) 0 1 := by
      rw [hb]
      exact Nat.one_pos
    refine (hunit _ hb _ ⟨0, ht⟩).trans ?_
    have hx : finCongr (Operad.sum_arity_pointOrUnit i)
        (finSigmaFinEquiv ⟨i.succAbove l', ⟨0, ht⟩⟩) = l' := by
      have := OperadMonadModels.General.degen_fst i (finSigmaFinEquiv ⟨i.succAbove l', ⟨0, ht⟩⟩)
      rw [Equiv.symm_apply_apply] at this
      exact (Fin.succAbove_right_injective this).symm
    exact congrArg y hx

/-- Maps of operads commute with the maps `σᵢ`. -/
theorem hom_degeneracy {D : Operad.{v}} (F : Operad.Hom C D) {j : ℕ} (i : Fin (j + 1))
    (c : C.ops (j + 1)) : F.app j (C.degeneracy i c) = D.degeneracy i (F.app (j + 1) c) := by
  have h : ∀ b : Bool, F.app _ (C.toData.pointOrUnit b) = D.toData.pointOrUnit b := by
    rintro (_ | _)
    · exact F.map_one
    · exact Subsingleton.elim (α := D.ops 0) _ _
  rw [degeneracy_eq_relabel, degeneracy_eq_relabel, F.map_relabel, F.map_comp]
  exact congrArg (fun s => D.relabel (finCongr (Operad.sum_arity_pointOrUnit i))
    (D.comp (fun l => cond (decide (l = i)) 0 1) (F.app (j + 1) c) s))
    (funext fun l => h (decide (l = i)))

end General

section Endomorphism

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] (x₀ : X)

/-- The source's formula in the endomorphism operad of a based space `X`: `σᵢ` turns a based map
`c : X^{j+1} → X` into `c ∘ sᵢ`, where `sᵢ : X^j → X^{j+1}` inserts the basepoint as the
coordinate of index `i` and keeps the other coordinates in their order. -/
theorem end_degeneracy_apply {j : ℕ} (i : Fin (j + 1)) (c : (Operad.End X x₀).ops (j + 1))
    (y : Fin j → X) : ((Operad.End X x₀).degeneracy i c).1 y = c.1 (Fin.insertNth i x₀ y) := by
  have hpt : ∀ b : Bool, b = true → ∀ (g : (Operad.End X x₀).ops (cond b 0 1))
      (z : Fin (cond b 0 1) → X), g.1 z = x₀ := by
    rintro b rfl g z
    have hz : z = fun _ => x₀ := funext fun r => Fin.elim0 r
    rw [hz]
    exact g.2
  have hunit : ∀ b : Bool, b = false → ∀ (z : Fin (cond b 0 1) → X) (t : Fin (cond b 0 1)),
      ((Operad.End X x₀).toData.pointOrUnit b).1 z = z t := by
    rintro b rfl z t
    exact congrArg z (Fin.ext (by have := t.2; simp only [cond_false] at this; omega))
  rw [degeneracy_eq_relabel]
  change c.1 (fun l => ((Operad.End X x₀).toData.pointOrUnit (decide (l = i))).1 fun r =>
    y (finCongr (Operad.sum_arity_pointOrUnit i) (finSigmaFinEquiv ⟨l, r⟩))) = _
  congr 1
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Fin.insertNth_apply_same]
    exact hpt _ (decide_eq_true rfl) _ _
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [Fin.insertNth_apply_succAbove]
    have hb : decide (i.succAbove l' = i) = false := decide_eq_false (Fin.succAbove_ne i l')
    have ht : 0 < cond (decide (i.succAbove l' = i)) 0 1 := by
      rw [hb]
      exact Nat.one_pos
    refine (hunit _ hb _ ⟨0, ht⟩).trans ?_
    have hx : finCongr (Operad.sum_arity_pointOrUnit i)
        (finSigmaFinEquiv ⟨i.succAbove l', ⟨0, ht⟩⟩) = l' := by
      have := OperadMonadModels.General.degen_fst i (finSigmaFinEquiv ⟨i.succAbove l', ⟨0, ht⟩⟩)
      rw [Equiv.symm_apply_apply] at this
      exact (Fin.succAbove_right_injective this).symm
    exact congrArg y hx

/-- The first projection `X² → X`, an operation of arity `2` of the endomorphism operad. -/
def proj₀ : (Operad.End X x₀).ops 2 :=
  ⟨⟨fun y => y 0, continuous_apply 0⟩, rfl⟩

end Endomorphism

/-- For the first projection `ℝ² → ℝ`, with `ℝ` based at `0`: `σ₀` gives the constant map `0`
and `σ₁` gives the identity. -/
theorem degeneracy_proj₀ (y : Fin 1 → ℝ) :
    ((Operad.End ℝ 0).degeneracy 0 (proj₀ (0 : ℝ))).1 y = 0 ∧
      ((Operad.End ℝ 0).degeneracy 1 (proj₀ (0 : ℝ))).1 y = y 0 := by
  constructor
  · rw [end_degeneracy_apply]
    rfl
  · rw [end_degeneracy_apply]
    rfl

/-- The based map `ℝ³ → ℝ`, `(y₀, y₁, y₂) ↦ y₀ + 2 y₁ + 3 y₂`. -/
def weighted : (Operad.End ℝ 0).ops 3 :=
  ⟨⟨fun y => y 0 + 2 * y 1 + 3 * y 2, by fun_prop⟩, by simp⟩

/-- For `c (y₀, y₁, y₂) = y₀ + 2 y₁ + 3 y₂` the maps `σ₀ c`, `σ₁ c`, `σ₂ c` send `(a, b)` to
`2a + 3b`, `a + 3b`, `a + 2b`. -/
theorem degeneracy_weighted (a b : ℝ) :
    ((Operad.End ℝ 0).degeneracy 0 weighted).1 ![a, b] = 2 * a + 3 * b ∧
      ((Operad.End ℝ 0).degeneracy 1 weighted).1 ![a, b] = a + 3 * b ∧
      ((Operad.End ℝ 0).degeneracy 2 weighted).1 ![a, b] = a + 2 * b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [end_degeneracy_apply]
    show (Fin.insertNth 0 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 0 +
      2 * (Fin.insertNth 0 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 1 +
      3 * (Fin.insertNth 0 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 2 = _
    have h0 : (Fin.insertNth 0 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 0 = 0 := rfl
    have h1 : (Fin.insertNth 0 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 1 = a := rfl
    have h2 : (Fin.insertNth 0 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 2 = b := rfl
    rw [h0, h1, h2]
    ring
  · rw [end_degeneracy_apply]
    show (Fin.insertNth 1 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 0 +
      2 * (Fin.insertNth 1 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 1 +
      3 * (Fin.insertNth 1 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 2 = _
    have h0 : (Fin.insertNth 1 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 0 = a := rfl
    have h1 : (Fin.insertNth 1 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 1 = 0 := rfl
    have h2 : (Fin.insertNth 1 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 2 = b := rfl
    rw [h0, h1, h2]
    ring
  · rw [end_degeneracy_apply]
    show (Fin.insertNth 2 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 0 +
      2 * (Fin.insertNth 2 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 1 +
      3 * (Fin.insertNth 2 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 2 = _
    have h0 : (Fin.insertNth 2 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 0 = a := rfl
    have h1 : (Fin.insertNth 2 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 1 = b := rfl
    have h2 : (Fin.insertNth 2 (0 : ℝ) ![a, b] : Fin 3 → ℝ) 2 = 0 := rfl
    rw [h0, h1, h2]
    ring

/-- In the associative operad, on words: `σ₀` deletes the letter `0` from the word `x₁x₂x₀`,
which leaves the identity of `M(2)`, and `σ₂` deletes the letter `2`, which leaves the word
`x₁x₀`. -/
theorem associative_degeneracy :
    Operad.associative.degeneracy 0 (finRotate 3) = 1 ∧
      List.ofFn (Operad.associative.degeneracy 2 (finRotate 3)) = [1, 0] :=
  ⟨(degeneracy_eq_relabel Operad.associative 0 _).trans (by decide),
    (congrArg (fun p : Equiv.Perm (Fin 2) => List.ofFn p)
      (degeneracy_eq_relabel Operad.associative 2 _)).trans (by decide)⟩

end OperadDegeneracySanity
