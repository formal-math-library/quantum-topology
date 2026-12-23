/-
The space of chord diagrams of one order and the part of that degree of the space of chord
diagrams of all orders.
-/
import Canon.ChordDiagram.FramedSpace
import Canon.Lemmas.ChordDiagram.DegreeQuotient
import Canon.Lemmas.ChordDiagram.FramedFunctional
import Canon.Lemmas.ChordDiagram.Functional

/-!
# The space of chord diagrams of order `n`

The space `ChordDiagram.FramedSpace R n` is the free module on the chord diagrams of order `n` on
a circle modulo the four-term combinations of diagrams of order `n`. This file proves

* the four-term relation among the classes of the four diagrams of a configuration
  (`ChordDiagram.FramedSpace.of_sub_of_add_of_sub_of`), that the classes of the diagrams span the
  space, and its universal property (`ChordDiagram.FramedSpace.lift`);
* that the map to the space of chord diagrams of all orders, which sends the class of a diagram
  to its class, is injective with range the part of degree `n`, because the four diagrams of a
  four-term combination have the same order (`ChordDiagram.FramedSpace.equivDegree`);
* that the linear functionals on the space are the weight systems of order `n`
  (`ChordDiagram.FramedSpace.dualEquiv`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The four-term combinations of diagrams of order `n` on a circle that are divided out in
`ChordDiagram.FramedSpace` are the four-term combinations `ChordDiagram.fourTermOfOrder` of
diagrams of order `n` on any number of circles, for one circle. -/
theorem framedFourTerm_eq_fourTermOfOrder : framedFourTerm R n = fourTermOfOrder R 1 n := by
  unfold framedFourTerm fourTermOfOrder
  congr 1
  ext x
  constructor
  · rintro ⟨w, a, b, i₁, i₂, ⟨D₁, o₁⟩, ⟨D₂, o₂⟩, ⟨D₃, o₃⟩, ⟨D₄, o₄⟩, h₁, h₂, h₃, h₄, ha₁, ha₂,
      hne, e₁, e₂, e₃, e₄, rfl⟩
    dsimp only at e₁ e₂ e₃ e₄
    subst e₁ e₂ e₃ e₄
    exact ⟨w, a, b, 0, 0, i₁, i₂, h₁, h₂, h₃, h₄, o₁, o₂, o₃, o₄, ha₁, ha₂,
      fun h => hne (Prod.ext_iff.mp h).2, rfl⟩
  · rintro ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, o₁, o₂, o₃, o₄, ha₁, ha₂, hne, rfl⟩
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    exact ⟨w, a, b, i₁, i₂, ⟨_, o₁⟩, ⟨_, o₂⟩, ⟨_, o₃⟩, ⟨_, o₄⟩, h₁, h₂, h₃, h₄, ha₁, ha₂,
      fun h => hne (by rw [h]), rfl, rfl, rfl, rfl, rfl⟩

/-- The four-term relation among the classes of the four diagrams of order `n` of a
configuration. -/
theorem FramedSpace.of_sub_of_add_of_sub_of (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hne : i₁ ≠ i₂)
    (e₁ : D₁.1 = OnCircles.mk _ h₁) (e₂ : D₂.1 = OnCircles.mk _ h₂)
    (e₃ : D₃.1 = OnCircles.mk _ h₃) (e₄ : D₄.1 = OnCircles.mk _ h₄) :
    FramedSpace.of R n D₁ - FramedSpace.of R n D₂ + FramedSpace.of R n D₃
      - FramedSpace.of R n D₄ = 0 :=
  (Submodule.Quotient.mk_eq_zero (framedFourTerm R n)).mpr
    (Submodule.subset_span
      ⟨w, a, b, i₁, i₂, D₁, D₂, D₃, D₄, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, e₁, e₂, e₃, e₄, rfl⟩)

/-- The projection of the free module on the chord diagrams of order `n` onto the space of chord
diagrams of order `n`. -/
def FramedSpace.mkQ : ({D : OnCircles 1 // D.order = n} →₀ R) →ₗ[R] FramedSpace R n :=
  (framedFourTerm R n).mkQ

/-- The class of a diagram is the image of the corresponding basis vector. -/
theorem FramedSpace.of_eq_mkQ (D : {D : OnCircles 1 // D.order = n}) :
    FramedSpace.of R n D = FramedSpace.mkQ R n (single D 1) :=
  rfl

/-- A combination of diagrams of order `n` has class zero exactly when it is a combination of
four-term combinations of order `n`. -/
theorem FramedSpace.mkQ_eq_zero_iff {x : {D : OnCircles 1 // D.order = n} →₀ R} :
    FramedSpace.mkQ R n x = 0 ↔ x ∈ framedFourTerm R n :=
  Submodule.Quotient.mk_eq_zero _

/-- Every element of the space of chord diagrams of order `n` is the class of a combination of
diagrams. -/
theorem FramedSpace.mkQ_surjective : Function.Surjective (FramedSpace.mkQ R n) :=
  Submodule.mkQ_surjective _

/-- The class of a combination of diagrams is the combination of their classes. -/
theorem FramedSpace.mkQ_eq_linearCombination :
    FramedSpace.mkQ R n = Finsupp.linearCombination R (FramedSpace.of R n) := by
  refine Finsupp.lhom_ext fun D r => ?_
  rw [Finsupp.linearCombination_single, FramedSpace.of_eq_mkQ, ← map_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- The classes of the diagrams of order `n` span the space of chord diagrams of order `n`. -/
theorem FramedSpace.span_range_of :
    Submodule.span R (Set.range (FramedSpace.of R n)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := FramedSpace.mkQ_surjective R n x
  rw [FramedSpace.mkQ_eq_linearCombination, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

/-- Two linear maps on the space of chord diagrams of order `n` that agree on the classes of the
diagrams are equal. -/
theorem FramedSpace.hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : FramedSpace R n →ₗ[R] M}
    (h : ∀ D, φ (FramedSpace.of R n D) = ψ (FramedSpace.of R n D)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := FramedSpace.mkQ_surjective R n x
  rw [FramedSpace.mkQ_eq_linearCombination, Finsupp.linearCombination_apply, map_finsuppSum,
    map_finsuppSum]
  exact Finsupp.sum_congr fun D _ => by rw [map_smul, map_smul, h]

/-- A function on the diagrams of order `n`, with values in a module, whose values at the four
diagrams of every configuration have alternating sum zero, vanishes, extended linearly, on the
four-term combinations of order `n`. -/
theorem framedFourTerm_le_ker {M : Type*} [AddCommGroup M] [Module R M]
    (f : {D : OnCircles 1 // D.order = n} → M)
    (hf : ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ) (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
      (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
      D₁.1 = OnCircles.mk _ h₁ → D₂.1 = OnCircles.mk _ h₂ →
      D₃.1 = OnCircles.mk _ h₃ → D₄.1 = OnCircles.mk _ h₄ →
        f D₁ - f D₂ + f D₃ - f D₄ = 0) :
    framedFourTerm R n ≤ LinearMap.ker (Finsupp.linearCombination R f) := by
  unfold framedFourTerm
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, i₁, i₂, D₁, D₂, D₃, D₄, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, e₁, e₂, e₃, e₄, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  exact hf w a b i₁ i₂ D₁ D₂ D₃ D₄ h₁ h₂ h₃ h₄ ha₁ ha₂ hne e₁ e₂ e₃ e₄

/-- The universal property of the space of chord diagrams of order `n`: a function on the
diagrams of order `n`, with values in a module, whose values at the four diagrams of every
configuration have alternating sum zero, extends to a linear map on the space. -/
def FramedSpace.lift {M : Type*} [AddCommGroup M] [Module R M]
    (f : {D : OnCircles 1 // D.order = n} → M)
    (hf : ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ) (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
      (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
      D₁.1 = OnCircles.mk _ h₁ → D₂.1 = OnCircles.mk _ h₂ →
      D₃.1 = OnCircles.mk _ h₃ → D₄.1 = OnCircles.mk _ h₄ →
        f D₁ - f D₂ + f D₃ - f D₄ = 0) :
    FramedSpace R n →ₗ[R] M :=
  (framedFourTerm R n).liftQ (Finsupp.linearCombination R f) (framedFourTerm_le_ker R n f hf)

/-- The value of the extension at the class of a diagram. -/
theorem FramedSpace.lift_of {M : Type*} [AddCommGroup M] [Module R M]
    (f : {D : OnCircles 1 // D.order = n} → M)
    (hf : ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ) (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
      (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
      D₁.1 = OnCircles.mk _ h₁ → D₂.1 = OnCircles.mk _ h₂ →
      D₃.1 = OnCircles.mk _ h₃ → D₄.1 = OnCircles.mk _ h₄ →
        f D₁ - f D₂ + f D₃ - f D₄ = 0)
    (D : {D : OnCircles 1 // D.order = n}) :
    FramedSpace.lift R n f hf (FramedSpace.of R n D) = f D := by
  show (framedFourTerm R n).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-! ### The part of degree `n` of the space of chord diagrams of all orders -/

/-- The map from the space of chord diagrams of order `n` to the space of chord diagrams of all
orders that sends the class of a diagram to its class. -/
def FramedSpace.toSpace : FramedSpace R n →ₗ[R] Space R 1 :=
  FramedSpace.lift R n (fun D => Space.of R D.1) (by
    intro w a b i₁ i₂ D₁ D₂ D₃ D₄ h₁ h₂ h₃ h₄ ha₁ ha₂ hne e₁ e₂ e₃ e₄
    rw [e₁, e₂, e₃, e₄]
    exact Space.of_sub_of_add_of_sub_of R w a b 0 0 i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂
      fun h => hne (congrArg Prod.snd h))

/-- The map to the space of chord diagrams of all orders sends the class of a diagram to its
class. -/
theorem FramedSpace.toSpace_of (D : {D : OnCircles 1 // D.order = n}) :
    FramedSpace.toSpace R n (FramedSpace.of R n D) = Space.of R D.1 :=
  FramedSpace.lift_of R n _ _ D

/-- The map to the space of chord diagrams of all orders sends the class of a combination of
diagrams of order `n` to the class of the same combination. -/
theorem FramedSpace.toSpace_mkQ (x : {D : OnCircles 1 // D.order = n} →₀ R) :
    FramedSpace.toSpace R n (FramedSpace.mkQ R n x)
      = Space.mkQ R 1 (Finsupp.mapDomain Subtype.val x) := by
  have h : FramedSpace.toSpace R n ∘ₗ FramedSpace.mkQ R n
      = Space.mkQ R 1 ∘ₗ Finsupp.lmapDomain R R Subtype.val := by
    refine Finsupp.lhom_ext fun D r => ?_
    have e : (single D r : {D : OnCircles 1 // D.order = n} →₀ R) = r • single D 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
      ← FramedSpace.of_eq_mkQ, FramedSpace.toSpace_of, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, ← Space.of_eq_mkQ]
  exact LinearMap.congr_fun h x

/-- The class, in the space of chord diagrams of order `n`, of a chord diagram of any order: its
class if it has `n` chords, and zero otherwise. -/
def FramedSpace.ofAny (D : OnCircles 1) : FramedSpace R n :=
  if h : D.order = n then FramedSpace.of R n ⟨D, h⟩ else 0

/-- The four-term relations are homogeneous: the part of order `n` of a combination of four-term
relations among diagrams of all orders has class zero in the space of chord diagrams of order
`n`. -/
theorem FramedSpace.linearCombination_ofAny_eq_zero {x : OnCircles 1 →₀ R}
    (hx : x ∈ fourTerm R 1) :
    Finsupp.linearCombination R (FramedSpace.ofAny R n) x = 0 := by
  have hle : fourTerm R 1
      ≤ LinearMap.ker (Finsupp.linearCombination R (FramedSpace.ofAny R n)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp h₁).1
    have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp h₂).1
    have o₁ := order_mk_insertAt_one hi₁.le k₁
    have o₂ := order_mk_insertAt_one (Nat.succ_le_of_lt hi₁) k₂
    have o₃ := order_mk_insertAt_one hi₂.le k₃
    have o₄ := order_mk_insertAt_one (Nat.succ_le_of_lt hi₂) k₄
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    unfold FramedSpace.ofAny
    by_cases h : ((flat w).length + 1) / 2 = n
    · rw [dif_pos (o₁.trans h), dif_pos (o₂.trans h), dif_pos (o₃.trans h), dif_pos (o₄.trans h)]
      exact FramedSpace.of_sub_of_add_of_sub_of R n w a b i₁ i₂ _ _ _ _ k₁ k₂ k₃ k₄ h₁ h₂
        (fun e => hne (by rw [e])) rfl rfl rfl rfl
    · rw [dif_neg (fun e => h (o₁.symm.trans e)), dif_neg (fun e => h (o₂.symm.trans e)),
        dif_neg (fun e => h (o₃.symm.trans e)), dif_neg (fun e => h (o₄.symm.trans e))]
      abel
  exact LinearMap.mem_ker.mp (hle hx)

/-- The map from the space of chord diagrams of all orders to the space of chord diagrams of
order `n` that sends the class of a diagram of order `n` to its class and the class of a diagram
of any other order to zero. -/
def FramedSpace.ofSpace : Space R 1 →ₗ[R] FramedSpace R n :=
  (fourTerm R 1).liftQ (Finsupp.linearCombination R (FramedSpace.ofAny R n)) fun _ hx =>
    LinearMap.mem_ker.mpr (FramedSpace.linearCombination_ofAny_eq_zero R n hx)

/-- The value of `ChordDiagram.FramedSpace.ofSpace` at the class of a diagram. -/
theorem FramedSpace.ofSpace_of (D : OnCircles 1) :
    FramedSpace.ofSpace R n (Space.of R D) = FramedSpace.ofAny R n D := by
  show (fourTerm R 1).liftQ _ _ (Submodule.Quotient.mk (single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- Going to the space of chord diagrams of all orders and back is the identity. -/
theorem FramedSpace.ofSpace_toSpace (x : FramedSpace R n) :
    FramedSpace.ofSpace R n (FramedSpace.toSpace R n x) = x := by
  have h : FramedSpace.ofSpace R n ∘ₗ FramedSpace.toSpace R n = LinearMap.id :=
    FramedSpace.hom_ext R n fun D => by
      rw [LinearMap.comp_apply, FramedSpace.toSpace_of, FramedSpace.ofSpace_of,
        FramedSpace.ofAny, dif_pos D.2, LinearMap.id_apply]
  exact LinearMap.congr_fun h x

/-- The space of chord diagrams of order `n` embeds into the space of chord diagrams of all
orders: a combination of diagrams of order `n` that is a combination of four-term relations
among diagrams of all orders is a combination of four-term relations of order `n`. -/
theorem FramedSpace.toSpace_injective : Function.Injective (FramedSpace.toSpace R n) :=
  Function.LeftInverse.injective (FramedSpace.ofSpace_toSpace R n)

/-- The four-term combinations of order `n` are the combinations of diagrams of order `n` that
are combinations of four-term relations among diagrams of all orders. -/
theorem mem_framedFourTerm_iff {x : {D : OnCircles 1 // D.order = n} →₀ R} :
    x ∈ framedFourTerm R n ↔ Finsupp.mapDomain Subtype.val x ∈ fourTerm R 1 := by
  rw [← FramedSpace.mkQ_eq_zero_iff, ← Space.mkQ_eq_zero_iff, ← FramedSpace.toSpace_mkQ]
  exact ⟨fun h => by rw [h, map_zero],
    fun h => FramedSpace.toSpace_injective R n (h.trans (map_zero _).symm)⟩

/-- A family of diagrams of order `n` whose classes are linearly independent in the space of
chord diagrams of all orders has linearly independent classes in the space of chord diagrams of
order `n`. -/
theorem FramedSpace.linearIndependent_of {ι : Type*} (D : ι → {D : OnCircles 1 // D.order = n})
    (h : LinearIndependent R fun i => Space.of R (D i).1) :
    LinearIndependent R fun i => FramedSpace.of R n (D i) := by
  refine LinearIndependent.of_comp (FramedSpace.toSpace R n) ?_
  have e : (FramedSpace.toSpace R n ∘ fun i => FramedSpace.of R n (D i))
      = fun i => Space.of R (D i).1 := funext fun i => FramedSpace.toSpace_of R n (D i)
  rw [e]
  exact h

/-- The image of the space of chord diagrams of order `n` in the space of chord diagrams of all
orders is the part of degree `n`. -/
theorem FramedSpace.range_toSpace :
    LinearMap.range (FramedSpace.toSpace R n) = Space.degree R 1 n := by
  rw [LinearMap.range_eq_map, ← FramedSpace.span_range_of R n, Submodule.map_span,
    ← Set.range_comp]
  unfold Space.degree
  congr 1
  ext y
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.1, D.2, (FramedSpace.toSpace_of R n D).symm⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨⟨D, hD⟩, FramedSpace.toSpace_of R n ⟨D, hD⟩⟩

/-- The space of chord diagrams of order `n` is the part of degree `n` of the space of chord
diagrams of all orders: the linear equivalence that sends the class of a diagram to its class. -/
def FramedSpace.equivDegree : FramedSpace R n ≃ₗ[R] Space.degree R 1 n :=
  (LinearEquiv.ofInjective (FramedSpace.toSpace R n) (FramedSpace.toSpace_injective R n)).trans
    (LinearEquiv.ofEq _ _ (FramedSpace.range_toSpace R n))

/-- The equivalence with the part of degree `n` sends the class of a diagram to its class. -/
theorem FramedSpace.coe_equivDegree (x : FramedSpace R n) :
    (FramedSpace.equivDegree R n x : Space R 1) = FramedSpace.toSpace R n x :=
  rfl

/-- The equivalence with the part of degree `n` sends the class of a diagram to its class. -/
theorem FramedSpace.coe_equivDegree_of (D : {D : OnCircles 1 // D.order = n}) :
    (FramedSpace.equivDegree R n (FramedSpace.of R n D) : Space R 1) = Space.of R D.1 :=
  FramedSpace.toSpace_of R n D

/-- The space of chord diagrams of order `n` and the part of degree `n` of the space of chord
diagrams of all orders have the same rank. -/
theorem FramedSpace.finrank_eq :
    Module.finrank R (FramedSpace R n) = Module.finrank R (Space.degree R 1 n) :=
  (FramedSpace.equivDegree R n).finrank_eq

/-! ### Weight systems -/

/-- The values of a linear functional on the space of chord diagrams of order `n` at the classes
of the diagrams form a weight system of order `n`. -/
theorem FramedSpace.apply_of_mem_weightSystem (φ : FramedSpace R n →ₗ[R] R) :
    (fun D => φ (FramedSpace.of R n D)) ∈ weightSystem R n := by
  have key : Finsupp.linearCombination R (extendByZero R n fun D => φ (FramedSpace.of R n D))
      = φ ∘ₗ Finsupp.linearCombination R (FramedSpace.ofAny R n) := by
    refine Finsupp.lhom_ext fun D r => ?_
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    unfold extendByZero FramedSpace.ofAny
    split_ifs with h
    · rfl
    · exact (map_zero φ).symm
  intro x hx
  rw [key, LinearMap.comp_apply, FramedSpace.linearCombination_ofAny_eq_zero R n hx, map_zero]

/-- A weight system of order `n` takes values with alternating sum zero at the four diagrams of
every configuration of order `n`. -/
theorem weightSystem_fourTerm {f : {D : OnCircles 1 // D.order = n} → R}
    (hf : f ∈ weightSystem R n) (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hne : i₁ ≠ i₂)
    (e₁ : D₁.1 = OnCircles.mk _ h₁) (e₂ : D₂.1 = OnCircles.mk _ h₂)
    (e₃ : D₃.1 = OnCircles.mk _ h₃) (e₄ : D₄.1 = OnCircles.mk _ h₄) :
    f D₁ - f D₂ + f D₃ - f D₄ = 0 := by
  have h := hf _ (Submodule.subset_span
    ⟨w, a, b, 0, 0, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, fun e => hne (congrArg Prod.snd e), rfl⟩)
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul] at h
  have v : ∀ D : {D : OnCircles 1 // D.order = n}, extendByZero R n f D.1 = f D := fun D => by
    rw [extendByZero, dif_pos D.2]
  rw [← e₁, ← e₂, ← e₃, ← e₄, v, v, v, v] at h
  exact h

/-- The linear functionals on the space of chord diagrams of order `n` are the weight systems of
order `n`: a functional corresponds to its values at the classes of the diagrams. -/
def FramedSpace.dualEquiv : Module.Dual R (FramedSpace R n) ≃ₗ[R] weightSystem R n where
  toFun φ := ⟨fun D => φ (FramedSpace.of R n D), FramedSpace.apply_of_mem_weightSystem R n φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := FramedSpace.lift R n f.1 (weightSystem_fourTerm R n f.2)
  left_inv _ := FramedSpace.hom_ext R n fun D => FramedSpace.lift_of R n _ _ D
  right_inv _ := Subtype.ext (funext fun D => FramedSpace.lift_of R n _ _ D)

/-- The weight system of a linear functional takes the values of the functional at the classes
of the diagrams. -/
theorem FramedSpace.dualEquiv_apply (φ : Module.Dual R (FramedSpace R n))
    (D : {D : OnCircles 1 // D.order = n}) :
    (FramedSpace.dualEquiv R n φ).1 D = φ (FramedSpace.of R n D) :=
  rfl

end ChordDiagram

end
