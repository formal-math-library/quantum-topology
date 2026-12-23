/-
The part of degree `n` of the space of chord diagrams is the free module on the chord diagrams of
order `n` modulo the four-term relations among them.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Order

/-!
# The space of chord diagrams of a given order

`ChordDiagram.Space.degree R k n` is defined inside the space of chord diagrams of all orders, as
the span of the classes of the diagrams with `n` chords. This file identifies it with the space
that is built from the diagrams of order `n` alone: the free module on the chord diagrams of order
`n` on `k` circles, modulo the span of the four-term combinations `D₁ - D₂ + D₃ - D₄` of diagrams
of order `n` (`ChordDiagram.Space.exists_linearEquiv_degree`). The class of a diagram goes to the
class of the same diagram.

The proof uses the two linear maps between the free modules: the inclusion
`ChordDiagram.ofOrderIncl` of the combinations of diagrams of order `n`, and the projection
`ChordDiagram.ofOrderProj` that keeps the terms of order `n`. A four-term combination consists of
four diagrams of one order, so that both maps respect the four-term relations.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The four-term relations among the chord diagrams of order `n` on `k` circles: the span of the
four-term combinations all of whose four diagrams have order `n`. -/
def fourTermOfOrder (k n : ℕ) : Submodule R ({D : OnCircles k // D.order = n} →₀ R) :=
  Submodule.span R
    {x | ∃ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
      (o₁ : (OnCircles.mk _ h₁).order = n) (o₂ : (OnCircles.mk _ h₂).order = n)
      (o₃ : (OnCircles.mk _ h₃).order = n) (o₄ : (OnCircles.mk _ h₄).order = n),
      (w c₁)[i₁]? = some a ∧ (w c₂)[i₂]? = some a ∧ (c₁, i₁) ≠ (c₂, i₂) ∧
        x = single ⟨OnCircles.mk _ h₁, o₁⟩ 1 - single ⟨OnCircles.mk _ h₂, o₂⟩ 1
          + single ⟨OnCircles.mk _ h₃, o₃⟩ 1 - single ⟨OnCircles.mk _ h₄, o₄⟩ 1}

/-- A combination of chord diagrams of order `n`, as a combination of chord diagrams. -/
def ofOrderIncl (k n : ℕ) : ({D : OnCircles k // D.order = n} →₀ R) →ₗ[R] (OnCircles k →₀ R) :=
  Finsupp.linearCombination R fun D : {D : OnCircles k // D.order = n} => single D.1 (1 : R)

/-- The terms of order `n` of a combination of chord diagrams, as a combination of chord diagrams
of order `n`. -/
def ofOrderProj (k n : ℕ) : (OnCircles k →₀ R) →ₗ[R] ({D : OnCircles k // D.order = n} →₀ R) :=
  Finsupp.linearCombination R fun D : OnCircles k =>
    if h : D.order = n then single (⟨D, h⟩ : {D : OnCircles k // D.order = n}) (1 : R) else 0

variable {R}

/-- The inclusion sends the multiple `r D` of a chord diagram `D` of order `n` to the multiple `r D`
of the same diagram among the chord diagrams of all orders. -/
theorem ofOrderIncl_single {n : ℕ} (D : {D : OnCircles k // D.order = n}) (r : R) :
    ofOrderIncl R k n (single D r) = single D.1 r := by
  unfold ofOrderIncl
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The projection to the terms of order `n` keeps a multiple of a chord diagram of order `n`. -/
theorem ofOrderProj_single_of_order_eq {n : ℕ} {D : OnCircles k} (h : D.order = n) (r : R) :
    ofOrderProj R k n (single D r) = single ⟨D, h⟩ r := by
  unfold ofOrderProj
  rw [Finsupp.linearCombination_single, dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The projection to the terms of order `n` sends a multiple of a chord diagram of another order to
zero. -/
theorem ofOrderProj_single_of_order_ne {n : ℕ} {D : OnCircles k} (h : D.order ≠ n) (r : R) :
    ofOrderProj R k n (single D r) = 0 := by
  unfold ofOrderProj
  rw [Finsupp.linearCombination_single, dif_neg h, smul_zero]

/-- Keeping the terms of order `n` of a combination of diagrams of order `n` changes nothing. -/
theorem ofOrderProj_ofOrderIncl {n : ℕ} (x : {D : OnCircles k // D.order = n} →₀ R) :
    ofOrderProj R k n (ofOrderIncl R k n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single D r => rw [ofOrderIncl_single, ofOrderProj_single_of_order_eq D.2]

/-- Putting one more letter into a family of words gives a diagram of order half the new number
of letters. -/
theorem order_mk_insertAt_eq {w : Fin k → List ℕ} {c : Fin k} {i b : ℕ}
    (hi : i ≤ (w c).length) (h : IsCode (insertAt w c i b)) :
    (OnCircles.mk _ h).order = ((flat w).length + 1) / 2 := by
  rw [OnCircles.order_mk, ← length_flat, length_flat_insertAt w c hi b]

/-- A four-term combination of diagrams of order `n` is a four-term combination. -/
theorem ofOrderIncl_mem_fourTerm {n : ℕ} {x : {D : OnCircles k // D.order = n} →₀ R}
    (hx : x ∈ fourTermOfOrder R k n) : ofOrderIncl R k n x ∈ fourTerm R k := by
  have hle : fourTermOfOrder R k n ≤ (fourTerm R k).comap (ofOrderIncl R k n) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, o₁, o₂, o₃, o₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    simp only [map_add, map_sub, ofOrderIncl_single]
    exact Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  exact hle hx

/-- The terms of order `n` of a combination of four-term relations form a combination of
four-term relations among diagrams of order `n`: the four diagrams of a four-term combination
have the same order. -/
theorem ofOrderProj_mem_fourTermOfOrder (n : ℕ) {x : OnCircles k →₀ R}
    (hx : x ∈ fourTerm R k) : ofOrderProj R k n x ∈ fourTermOfOrder R k n := by
  have hle : fourTerm R k ≤ (fourTermOfOrder R k n).comap (ofOrderProj R k n) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have e₁ := order_mk_insertAt_eq hi₁.le h₁
    have e₂ : (OnCircles.mk _ h₂).order = ((flat w).length + 1) / 2 :=
      order_mk_insertAt_eq (Nat.succ_le_of_lt hi₁) h₂
    have e₃ := order_mk_insertAt_eq hi₂.le h₃
    have e₄ : (OnCircles.mk _ h₄).order = ((flat w).length + 1) / 2 :=
      order_mk_insertAt_eq (Nat.succ_le_of_lt hi₂) h₄
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases hn : ((flat w).length + 1) / 2 = n
    · simp only [map_add, map_sub, ofOrderProj_single_of_order_eq (e₁.trans hn),
        ofOrderProj_single_of_order_eq (e₂.trans hn), ofOrderProj_single_of_order_eq (e₃.trans hn),
        ofOrderProj_single_of_order_eq (e₄.trans hn)]
      exact Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, e₁.trans hn,
        e₂.trans hn, e₃.trans hn, e₄.trans hn, ha₁, ha₂, hne, rfl⟩
    · simp only [map_add, map_sub, ofOrderProj_single_of_order_ne (e₁ ▸ hn),
        ofOrderProj_single_of_order_ne (e₂ ▸ hn), ofOrderProj_single_of_order_ne (e₃ ▸ hn),
        ofOrderProj_single_of_order_ne (e₄ ▸ hn)]
      simp
  exact hle hx

/-- The map from the chord diagrams of order `n` modulo their four-term relations to the space
of chord diagrams of all orders, which takes the class of a diagram to the class of the
diagram. -/
def Space.ofOrderMap (R : Type*) [CommRing R] (k n : ℕ) :
    (({D : OnCircles k // D.order = n} →₀ R) ⧸ fourTermOfOrder R k n) →ₗ[R] Space R k :=
  (fourTermOfOrder R k n).mapQ (fourTerm R k) (ofOrderIncl R k n)
    fun _ hx => ofOrderIncl_mem_fourTerm hx

/-- The map from the chord diagrams of order `n` modulo their four-term relations sends the class of
a combination of diagrams to the class of the same combination in the space of chord diagrams. -/
theorem Space.ofOrderMap_mk {n : ℕ} (x : {D : OnCircles k // D.order = n} →₀ R) :
    Space.ofOrderMap R k n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ofOrderIncl R k n x) :=
  rfl

/-- The map from the chord diagrams of order `n` modulo their four-term relations sends the class of
a diagram to the class of the same diagram in the space of chord diagrams. -/
theorem Space.ofOrderMap_single {n : ℕ} (D : {D : OnCircles k // D.order = n}) :
    Space.ofOrderMap R k n (Submodule.Quotient.mk (single D 1)) = Space.of R D.1 := by
  rw [Space.ofOrderMap_mk, ofOrderIncl_single]
  rfl

/-- The map from the chord diagrams of order `n` modulo their four-term relations to the space
of chord diagrams is injective. -/
theorem Space.ofOrderMap_injective (R : Type*) [CommRing R] (k n : ℕ) :
    Function.Injective (Space.ofOrderMap R k n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Space.ofOrderMap_mk] at hy
  have hx : ofOrderIncl R k n x ∈ fourTerm R k := (Submodule.Quotient.mk_eq_zero _).mp hy
  have h := ofOrderProj_mem_fourTermOfOrder n hx
  rw [ofOrderProj_ofOrderIncl] at h
  exact (Submodule.Quotient.mk_eq_zero _).mpr h

/-- The image of the chord diagrams of order `n` modulo their four-term relations is the part of
degree `n` of the space of chord diagrams. -/
theorem Space.range_ofOrderMap (R : Type*) [CommRing R] (k n : ℕ) :
    LinearMap.range (Space.ofOrderMap R k n) = Space.degree R k n := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero]
      exact Submodule.zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact Submodule.add_mem _ hf hg
    | single D r =>
      have h : (Submodule.Quotient.mk (single D r) :
          ({D : OnCircles k // D.order = n} →₀ R) ⧸ fourTermOfOrder R k n) =
            r • Submodule.Quotient.mk (single D 1) := by
        rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, map_smul, Space.ofOrderMap_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D.1, D.2, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨Submodule.Quotient.mk (single ⟨D, hD⟩ 1), Space.ofOrderMap_single ⟨D, hD⟩⟩

/-- The part of degree `n` of the space of chord diagrams on `k` circles is the space of chord
diagrams of order `n`: the free module on the chord diagrams of order `n`, modulo the span of
the four-term combinations of diagrams of order `n`, is linearly equivalent to it, the class of a
diagram going to the class of the diagram. -/
theorem Space.exists_linearEquiv_degree (R : Type*) [CommRing R] (k n : ℕ) :
    ∃ e : (({D : OnCircles k // D.order = n} →₀ R) ⧸
        Submodule.span R
          {x | ∃ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ)
            (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
            (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
            (o₁ : (OnCircles.mk _ h₁).order = n) (o₂ : (OnCircles.mk _ h₂).order = n)
            (o₃ : (OnCircles.mk _ h₃).order = n) (o₄ : (OnCircles.mk _ h₄).order = n),
            (w c₁)[i₁]? = some a ∧ (w c₂)[i₂]? = some a ∧ (c₁, i₁) ≠ (c₂, i₂) ∧
              x = single ⟨OnCircles.mk _ h₁, o₁⟩ 1 - single ⟨OnCircles.mk _ h₂, o₂⟩ 1
                + single ⟨OnCircles.mk _ h₃, o₃⟩ 1 - single ⟨OnCircles.mk _ h₄, o₄⟩ 1}) ≃ₗ[R]
          Space.degree R k n,
      ∀ D : {D : OnCircles k // D.order = n},
        (e (Submodule.Quotient.mk (single D 1)) : Space R k) = Space.of R D.1 := by
  refine ⟨(LinearEquiv.ofInjective (Space.ofOrderMap R k n)
    (Space.ofOrderMap_injective R k n)).trans
      (LinearEquiv.ofEq _ _ (Space.range_ofOrderMap R k n)), fun D => ?_⟩
  exact Space.ofOrderMap_single D

end ChordDiagram

end
