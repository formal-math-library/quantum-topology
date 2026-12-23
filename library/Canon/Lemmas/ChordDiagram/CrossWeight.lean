/-
The homogeneity of the four-term relations, weight systems as linear functionals, and the weight
system of order two.
-/
import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.ChordDiagram.Order

/-!
# Homogeneous parts of the relations, and the weight system of order two

Facts about the four-term relations on one circle that the functionals of weight systems rest
on.

* The four diagrams of a four-term combination have the same number of chords. So the part of
  order `n` of a combination of four-term relations is again one, and its class in the part of
  degree `n` of the space of unframed chord diagrams vanishes
  (`ChordDiagram.linearCombination_ofDegree_eq_zero`).
* The linear extension of an unframed weight system of order `n` vanishes on the four-term and
  the one-term relations (`ChordDiagram.fourTerm_sup_oneTerm_le_ker`); a linear map on the part
  of degree `n` of the space of unframed chord diagrams is known from its values at the classes
  of the diagrams with `n` chords (`ChordDiagram.ReducedSpace.degree_hom_ext`); and the values
  of a linear functional at these classes form an unframed weight system
  (`ChordDiagram.apply_class_mem_unframedWeightSystem`).
* The coefficient of the diagram of two crossing chords vanishes on the four-term relations
  (`ChordDiagram.apply_cross_eq_zero_of_mem_fourTerm`). So the function that is one on that
  diagram and zero on the other diagram with two chords is an unframed weight system
  (`ChordDiagram.crossIndicator_mem_unframedWeightSystem`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R]

/-! ### The relations are homogeneous -/

/-- Putting one more letter into a Gauss code on one circle gives a diagram whose order is half
the new number of letters. -/
theorem order_mk_insertAt_one {w : Fin 1 → List ℕ} {c : Fin 1} {i b : ℕ}
    (hi : i ≤ (w c).length) (h : IsCode (insertAt w c i b)) :
    (OnCircles.mk _ h).order = ((flat w).length + 1) / 2 := by
  rw [OnCircles.order_mk, ← length_flat, length_flat_insertAt w c hi b]

/-- The class of a chord diagram, as an element of the part of degree `n` of the space of unframed
chord diagrams on a circle, if the diagram has `n` chords, and zero otherwise. -/
def ReducedSpace.ofDegree (n : ℕ) (D : OnCircles 1) : ReducedSpace.degree R 1 n :=
  if h : D.order = n then ⟨ReducedSpace.of R D, Submodule.subset_span ⟨D, h, rfl⟩⟩ else 0

/-- The underlying element of `ChordDiagram.ReducedSpace.ofDegree`. -/
theorem ReducedSpace.coe_ofDegree (n : ℕ) (D : OnCircles 1) :
    (ReducedSpace.ofDegree R n D : ReducedSpace R 1)
      = if D.order = n then ReducedSpace.of R D else 0 := by
  unfold ReducedSpace.ofDegree
  split_ifs <;> rfl

/-- The four-term relations are homogeneous: the four diagrams of a four-term combination have
the same number of chords, so the part of order `n` of a combination of four-term relations has
class zero in the part of degree `n` of the space of unframed chord diagrams. -/
theorem linearCombination_ofDegree_eq_zero (n : ℕ) {x : OnCircles 1 →₀ R}
    (hx : x ∈ fourTerm R 1) :
    Finsupp.linearCombination R (ReducedSpace.ofDegree R n) x = 0 := by
  have hle : fourTerm R 1
      ≤ LinearMap.ker (Finsupp.linearCombination R (ReducedSpace.ofDegree R n)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
    have hmem : (single (OnCircles.mk _ k₁) 1 - single (OnCircles.mk _ k₂) 1
        + single (OnCircles.mk _ k₃) 1 - single (OnCircles.mk _ k₄) 1 : OnCircles 1 →₀ R)
          ∈ fourTerm R 1 ⊔ oneTerm R 1 :=
      Submodule.mem_sup_left (Submodule.subset_span
        ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩)
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_add, ReducedSpace.coe_ofDegree,
      order_mk_insertAt_one hi₁.le k₁, order_mk_insertAt_one (Nat.succ_le_of_lt hi₁) k₂,
      order_mk_insertAt_one hi₂.le k₃, order_mk_insertAt_one (Nat.succ_le_of_lt hi₂) k₄,
      ZeroMemClass.coe_zero]
    split_ifs with h
    · exact (Submodule.Quotient.mk_eq_zero (fourTerm R 1 ⊔ oneTerm R 1)).mpr hmem
    · abel
  exact LinearMap.mem_ker.mp (hle hx)

/-! ### Weight systems and linear functionals -/

section Functional

variable (n : ℕ)

/-- The linear extension of a function on the chord diagrams of order `n`, with the value zero on
the diagrams of other orders, is additive in the function. -/
theorem linearCombination_extendByZero_add (f g : {D : OnCircles 1 // D.order = n} → R)
    (x : OnCircles 1 →₀ R) :
    Finsupp.linearCombination R (extendByZero R n (f + g)) x
      = Finsupp.linearCombination R (extendByZero R n f) x
        + Finsupp.linearCombination R (extendByZero R n g) x := by
  have h : extendByZero R n (f + g) = extendByZero R n f + extendByZero R n g := by
    funext D
    by_cases hD : D.order = n <;> simp [extendByZero, hD]
  rw [h]
  simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add]
  exact Finsupp.sum_add

/-- The linear extension of a function on the chord diagrams of order `n`, with the value zero on
the diagrams of other orders, is homogeneous in the function. -/
theorem linearCombination_extendByZero_smul (c : R) (f : {D : OnCircles 1 // D.order = n} → R)
    (x : OnCircles 1 →₀ R) :
    Finsupp.linearCombination R (extendByZero R n (c • f)) x
      = c • Finsupp.linearCombination R (extendByZero R n f) x := by
  have h : extendByZero R n (c • f) = c • extendByZero R n f := by
    funext D
    by_cases hD : D.order = n <;> simp [extendByZero, hD]
  rw [h]
  simp only [Finsupp.linearCombination_apply, Pi.smul_apply, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun D _ => ?_
  simp only [smul_eq_mul]
  ring

/-- The linear extension of an unframed weight system of order `n`, with the value zero on the
diagrams of other orders, vanishes on the four-term and on the one-term relations. -/
theorem fourTerm_sup_oneTerm_le_ker (w : unframedWeightSystem R n) :
    fourTerm R 1 ⊔ oneTerm R 1
      ≤ LinearMap.ker (Finsupp.linearCombination R (extendByZero R n w.1)) := by
  refine sup_le (fun x hx => w.2.1 x hx) (Submodule.span_le.2 ?_)
  rintro x ⟨D, hD, rfl⟩
  change Finsupp.linearCombination R (extendByZero R n w.1) (Finsupp.single D 1) = 0
  rw [Finsupp.linearCombination_single, one_smul, extendByZero]
  split_ifs with h
  · exact w.2.2 ⟨D, h⟩ hD
  · rfl

/-- Two linear maps on the part of degree `n` of the space of unframed chord diagrams on a circle
that agree on the classes of the chord diagrams with `n` chords are equal. -/
theorem ReducedSpace.degree_hom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : ReducedSpace.degree R 1 n →ₗ[R] M}
    (h : ∀ D : {D : OnCircles 1 // D.order = n},
      φ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩
        = ψ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩) :
    φ = ψ := by
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    exact h ⟨D, hD⟩
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, Submodule.add_mem _ hy hz⟩ : ReducedSpace.degree R 1 n)
        = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e, map_add, map_add, ihy, ihz]
  | smul c y hy ihy =>
    have e : (⟨c • y, Submodule.smul_mem _ c hy⟩ : ReducedSpace.degree R 1 n)
        = c • ⟨y, hy⟩ := rfl
    rw [e, map_smul, map_smul, ihy]

/-- The values of a linear functional on the part of degree `n` of the space of unframed chord
diagrams at the classes of the chord diagrams with `n` chords form an unframed weight system:
the four-term relations are homogeneous, and the class of a diagram with an isolated chord is
zero. -/
theorem apply_class_mem_unframedWeightSystem (φ : ReducedSpace.degree R 1 n →ₗ[R] R) :
    (fun D : {D : OnCircles 1 // D.order = n} =>
      φ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩)
      ∈ unframedWeightSystem R n := by
  have key : Finsupp.linearCombination R
      (extendByZero R n fun D : {D : OnCircles 1 // D.order = n} =>
        φ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩)
      = φ ∘ₗ Finsupp.linearCombination R (ReducedSpace.ofDegree R n) := by
    refine Finsupp.lhom_ext fun D r => ?_
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    unfold extendByZero ReducedSpace.ofDegree
    split_ifs with h
    · rfl
    · exact (map_zero φ).symm
  refine ⟨fun x hx => ?_, fun D hD => ?_⟩
  · rw [key, LinearMap.comp_apply, linearCombination_ofDegree_eq_zero R n hx, map_zero]
  · have h0 : (⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩ :
        ReducedSpace.degree R 1 n) = 0 :=
      Subtype.ext ((Submodule.Quotient.mk_eq_zero (fourTerm R 1 ⊔ oneTerm R 1)).mpr
        (Submodule.mem_sup_right (Submodule.subset_span ⟨D.1, hD, rfl⟩)))
    change φ _ = 0
    rw [h0, map_zero]

end Functional

/-! ### The diagram of two crossing chords -/

/-- Whether a word reads `x y x y` with two different letters. -/
def isCrossWord : List ℕ → Bool
  | [x, y, x', y'] => x == x' && y == y' && x != y
  | _ => false

/-- A word that reads `x y x y` has four letters. -/
theorem length_of_isCrossWord {l : List ℕ} (h : isCrossWord l = true) : l.length = 4 := by
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, u⟩⟩⟩⟩⟩ <;> simp [isCrossWord] at h ⊢

/-- A Gauss code on one circle gives the diagram of two crossing chords exactly when its word
reads `x y x y`. -/
theorem mk_eq_cross_iff {v : Fin 1 → List ℕ} (hv : IsCode v) :
    OnCircles.mk v hv = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ↔ isCrossWord (v 0) = true := by
  constructor
  · intro h
    obtain ⟨r, f, hf, hv'⟩ := (OnCircles.mk_eq_mk_iff (w := ![[0, 1, 0, 1]]) (by decide) hv).mp h
    have h01 : f 0 ≠ f 1 := fun h' => by
      have := hf 0 (by decide) 1 (by decide) h'
      omega
    have hv0 := hv' 0
    rw [← List.rotate_mod] at hv0
    have hlt : r 0 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only [Matrix.cons_val_zero, List.length_cons, List.length_nil] at hv0
    rw [hv0]
    interval_cases (r 0 % 4) <;> simp [isCrossWord, h01, Ne.symm h01]
  · intro h
    rcases hv0 : v 0 with _ | ⟨x, _ | ⟨y, _ | ⟨x', _ | ⟨y', _ | ⟨t, u⟩⟩⟩⟩⟩ <;>
      rw [hv0] at h <;> simp [isCrossWord] at h
    obtain ⟨⟨rfl, rfl⟩, hxy⟩ := h
    refine (OnCircles.mk_eq_mk_iff (w := ![[0, 1, 0, 1]]) (by decide) hv).mpr
      ⟨fun _ => 0, fun n => if n = 0 then x else y, ?_, ?_⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 := by
        have : a ∈ [0, 1, 0, 1] := ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        tauto
      have hb' : b = 0 ∨ b = 1 := by
        have : b ∈ [0, 1, 0, 1] := hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        tauto
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    · intro c
      obtain rfl : c = 0 := Subsingleton.elim _ _
      rw [hv0]
      simp

/-- The four words of a four-term combination on one circle: those that read `x y x y` come in
pairs of opposite signs. -/
theorem isCrossWord_fourTerm (l : List ℕ) (a b i₁ i₂ : ℕ) (h₁ : l[i₁]? = some a)
    (h₂ : l[i₂]? = some a) (hne : i₁ ≠ i₂) :
    (if isCrossWord (l.insertIdx i₁ b) = true then (1 : R) else 0)
      - (if isCrossWord (l.insertIdx (i₁ + 1) b) = true then 1 else 0)
      + (if isCrossWord (l.insertIdx i₂ b) = true then 1 else 0)
      - (if isCrossWord (l.insertIdx (i₂ + 1) b) = true then 1 else 0) = 0 := by
  have hi₁ : i₁ < l.length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < l.length := (List.getElem?_eq_some_iff.mp h₂).1
  by_cases hlen : l.length = 3
  · obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.length_cons, List.length_nil] at hi₁ hi₂
    interval_cases i₁ <;> interval_cases i₂ <;> simp at hne h₁ h₂ <;> subst_vars <;>
      simp [isCrossWord, List.insertIdx_succ_cons] <;>
      first
        | (intros; contradiction)
        | (split_ifs <;> first | (exfalso; omega) | simp)
  · have hfalse : ∀ i, i ≤ l.length → isCrossWord (l.insertIdx i b) = false := by
      intro i hi
      by_contra hc
      have := length_of_isCrossWord (Bool.eq_true_of_not_eq_false hc)
      rw [List.length_insertIdx_of_le_length hi] at this
      omega
    rw [hfalse i₁ hi₁.le, hfalse (i₁ + 1) hi₁, hfalse i₂ hi₂.le, hfalse (i₂ + 1) hi₂]
    simp

/-- The coefficient of the diagram of two crossing chords vanishes on the four-term relations:
the only four-term relation among the diagrams of order two is trivial. -/
theorem apply_cross_eq_zero_of_mem_fourTerm {x : OnCircles 1 →₀ R} (hx : x ∈ fourTerm R 1) :
    x (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 0 := by
  have hle : fourTerm R 1
      ≤ LinearMap.ker (Finsupp.lapply (R := R) (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hne' : i₁ ≠ i₂ := fun h' => hne (by rw [h'])
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_add, map_sub, Finsupp.lapply_apply, Finsupp.single_apply, mk_eq_cross_iff]
    exact isCrossWord_fourTerm R (w 0) a b i₁ i₂ ha₁ ha₂ hne'
  exact LinearMap.mem_ker.mp (hle hx)

/-- The function on the diagrams with two chords that is one on the diagram of two crossing
chords and zero on the diagram of two chords that do not cross is an unframed weight system. -/
theorem crossIndicator_mem_unframedWeightSystem :
    (fun D : {D : OnCircles 1 // D.order = 2} =>
      if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : R) else 0)
      ∈ unframedWeightSystem R 2 := by
  have hval : ∀ D : OnCircles 1,
      extendByZero R 2 (fun D : {D : OnCircles 1 // D.order = 2} =>
        if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : R) else 0) D
      = if D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0 := by
    intro D
    unfold extendByZero
    by_cases h : D.order = 2
    · rw [dif_pos h]
    · rw [dif_neg h, if_neg]
      rintro rfl
      exact h (by decide)
  have key : Finsupp.linearCombination R
      (extendByZero R 2 fun D : {D : OnCircles 1 // D.order = 2} =>
        if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : R) else 0)
      = Finsupp.lapply (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
    refine Finsupp.lhom_ext fun D r => ?_
    rw [Finsupp.linearCombination_single, Finsupp.lapply_apply, Finsupp.single_apply, hval,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine ⟨fun x hx => ?_, fun D hD => if_neg ?_⟩
  · rw [key, Finsupp.lapply_apply]
    exact apply_cross_eq_zero_of_mem_fourTerm R hx
  · intro h
    rw [h] at hD
    exact absurd hD (by decide)

end ChordDiagram

end
