/-
Sums over the vertices one step below a vertex of the cube.
-/
import Canon.Lemmas.Burnside.CubeCochain

/-!
# Sums over the vertices one step below a vertex of the cube

The vertices of the cube that receive a morphism from a vertex `w` and have one coordinate `1`
fewer than `w` are the vertices `w` with one coordinate `1` replaced by `0`, one for every
coordinate `1` of `w`.  So a sum over all the vertices of a given weight, of a function that
vanishes away from the vertices below `w`, is a sum over the coordinates of `w`: the form in
which the differential of the cochains of a functor on the cube is written.

## Main results

* `Burnside.Cube.exists_eq_update_false_of_hom`: a vertex below `w` with one coordinate `1`
  fewer is `w` with one coordinate `1` replaced by `0`.
* `Burnside.Cube.sum_weight_eq_sum_coord`: the sum over the vertices of the weight below as a
  sum over the coordinates.
-/

open CategoryTheory

namespace Burnside

namespace Cube

variable {n m : ℕ}

/-- A vertex `v` of the cube that receives a morphism from the vertex `w` and has one
coordinate `1` fewer than `w` is `w` with one of its coordinates `1` replaced by `0`. -/
theorem exists_eq_update_false_of_hom {w v : Cube n} (hw : w.weight = m + 1)
    (hv : v.weight = m) (g : w ⟶ v) :
    ∃ c : Fin n, w.vertex c = true ∧ v.vertex = Function.update w.vertex c false := by
  have hle : ∀ i, v.vertex i ≤ w.vertex i := g.down.down
  have hsub : (Finset.univ.filter fun i => v.vertex i = true) ⊆
      Finset.univ.filter fun i => w.vertex i = true := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    have := hle i
    rw [hi.2] at this
    exact ⟨hi.1, top_le_iff.1 this⟩
  have hcard : ((Finset.univ.filter fun i => w.vertex i = true) \
      Finset.univ.filter fun i => v.vertex i = true).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    change w.weight - v.weight = 1
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
  have hmem : ∀ i, (w.vertex i = true ∧ ¬ v.vertex i = true) ↔ i = c := by
    intro i
    have := Finset.ext_iff.1 hc i
    simpa using this
  have hcw := (hmem c).2 rfl
  refine ⟨c, hcw.1, funext fun i => ?_⟩
  by_cases hi : i = c
  · subst hi
    rw [Function.update_self]
    exact Bool.eq_false_iff.2 hcw.2
  · rw [Function.update_of_ne hi]
    cases hwi : w.vertex i
    · have := hle i
      rw [hwi] at this
      exact le_bot_iff.1 this
    · by_contra hvi
      exact hi ((hmem i).1 ⟨hwi, hvi⟩)

/-- **A sum over the vertices one step below a vertex, as a sum over its coordinates.**  For a
vertex `w` of the cube with `m + 1` coordinates `1`, and a function `f` on the vertices with
`m` coordinates `1` that vanishes at the vertices receiving no morphism from `w`, the sum of
`f` is the sum, over the coordinates `c` of `w` that are `1`, of the value of `f` at the
vertex `w` with the coordinate `c` replaced by `0`. -/
theorem sum_weight_eq_sum_coord {A : Type*} [AddCommMonoid A]
    [Fintype {v : Cube n // v.weight = m}] (w : Cube n) (hw : w.weight = m + 1)
    (f : {v : Cube n // v.weight = m} → A) (hf : ∀ v, IsEmpty (w ⟶ v.1) → f v = 0) :
    ∑ v, f v = ∑ c : Fin n, if h : w.vertex c = true then
      f ⟨⟨Function.update w.vertex c false⟩, CubeCochain.weight_update_false hw h⟩ else 0 := by
  symm
  have htrue : ∀ c : Fin n, (if h : w.vertex c = true then
      f ⟨⟨Function.update w.vertex c false⟩, CubeCochain.weight_update_false hw h⟩ else 0) ≠ 0 →
      w.vertex c = true := by
    intro c hc
    by_contra h
    exact hc (dif_neg h)
  refine Finset.sum_bij_ne_zero
    (fun c _ hc => ⟨⟨Function.update w.vertex c false⟩,
      CubeCochain.weight_update_false hw (htrue c hc)⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ _ h₁ c₂ _ h₂ h
    have h' : Function.update w.vertex c₁ false = Function.update w.vertex c₂ false :=
      congrArg (fun v : {v : Cube n // v.weight = m} => v.1.vertex) h
    by_contra hne
    have := congrFun h' c₁
    rw [Function.update_self, Function.update_of_ne hne, htrue c₁ h₁] at this
    exact Bool.false_ne_true this
  · intro v _ hv
    have hne : ¬ IsEmpty (w ⟶ v.1) := fun h => hv (hf v h)
    obtain ⟨g⟩ := not_isEmpty_iff.1 hne
    obtain ⟨c, hc, hvc⟩ := exists_eq_update_false_of_hom hw v.2 g
    have hveq : (⟨⟨Function.update w.vertex c false⟩,
        CubeCochain.weight_update_false hw hc⟩ : {v : Cube n // v.weight = m}) = v := by
      apply Subtype.ext
      change Cube.mk (Function.update w.vertex c false) = v.1
      rw [← hvc]
    refine ⟨c, Finset.mem_univ c, ?_, hveq⟩
    rw [dif_pos hc, hveq]
    exact hv
  · intro c _ hc
    rw [dif_pos (htrue c hc)]

end Cube

end Burnside
