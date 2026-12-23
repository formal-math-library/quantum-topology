import Canon.Lemmas.CombinatorialMap.GenusZeroCycles
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Flows of words on a Cayley graph

A word read from a vertex of the Cayley graph of generators `ν : β → G` gives a flow on the edges
`G × β`. A freely reduced form has the same flow, so elements of the free group have flows. An
element of the kernel with flow zero is a product of commutators of the kernel, and every flow
without divergence is the flow of an element of the kernel.

* `CayleyFlow.wordFlow`, `CayleyFlow.flow`: the flows.
* `CayleyFlow.mem_commutator_of_flow_eq_zero`: flow zero.
* `CayleyFlow.exists_flow_eq`: flows without divergence.
-/

open CombinatorialMapB

namespace CayleyFlow

variable {β G : Type*} [Group G] (ν : β → G)

/-- The flow of a word read from `g`. -/
noncomputable def wordFlow : G → List (β × Bool) → (G × β →₀ ℤ)
  | _, [] => 0
  | g, (a, true) :: L => Finsupp.single (g, a) 1 + wordFlow (g * ν a) L
  | g, (a, false) :: L => -Finsupp.single (g * (ν a)⁻¹, a) 1 + wordFlow (g * (ν a)⁻¹) L

/-- The value of a word. -/
def wordValue (L : List (β × Bool)) : G := (L.map (letterValue ν)).prod

@[simp] theorem wordValue_nil : wordValue ν [] = 1 := rfl

@[simp] theorem wordValue_cons (x : β × Bool) (L : List (β × Bool)) :
    wordValue ν (x :: L) = letterValue ν x * wordValue ν L := by simp [wordValue]

/-- The value of a concatenation. -/
theorem wordValue_append (L L' : List (β × Bool)) :
    wordValue ν (L ++ L') = wordValue ν L * wordValue ν L' := by simp [wordValue]

/-- The flow of a concatenation. -/
theorem wordFlow_append (g : G) (L L' : List (β × Bool)) :
    wordFlow ν g (L ++ L') = wordFlow ν g L + wordFlow ν (g * wordValue ν L) L' := by
  induction L generalizing g with
  | nil => simp [wordFlow]
  | cons x L ih =>
    obtain ⟨a, _ | _⟩ := x <;> simp [wordFlow, ih, letterValue, mul_assoc, add_assoc]

/-- A free cancellation keeps the flow. -/
theorem wordFlow_step {L L' : List (β × Bool)} (h : FreeGroup.Red.Step L L') (g : G) :
    wordFlow ν g L = wordFlow ν g L' := by
  obtain @⟨u, v, a, e⟩ := h
  rw [wordFlow_append, wordFlow_append]
  cases e <;> simp [wordFlow, mul_assoc]

/-- The flow of an element of the free group read from `g`. -/
noncomputable def flow (g : G) (w : FreeGroup β) : G × β →₀ ℤ :=
  Quot.lift (wordFlow ν g) (fun _ _ h => wordFlow_step ν h g) w

/-- The flow of the class of a word. -/
theorem flow_mk (g : G) (L : List (β × Bool)) :
    flow ν g (FreeGroup.mk L) = wordFlow ν g L := rfl

/-- The flow of the empty word. -/
theorem flow_one (g : G) : flow ν g 1 = 0 := rfl

/-- The value of the class of a word. -/
theorem lift_mk_eq (L : List (β × Bool)) :
    FreeGroup.lift ν (FreeGroup.mk L) = wordValue ν L := by
  rw [FreeGroup.lift_mk]; rfl

/-- The flow of a product. -/
theorem flow_mul (g : G) (x y : FreeGroup β) :
    flow ν g (x * y) = flow ν g x + flow ν (g * FreeGroup.lift ν x) y := by
  induction x using Quot.inductionOn with
  | _ L =>
    induction y using Quot.inductionOn with
    | _ L' =>
      change flow ν g (FreeGroup.mk L * FreeGroup.mk L') =
        flow ν g (FreeGroup.mk L) + flow ν (g * FreeGroup.lift ν (FreeGroup.mk L)) (FreeGroup.mk L')
      rw [FreeGroup.mul_mk, flow_mk, flow_mk, flow_mk, lift_mk_eq, wordFlow_append]

/-- The flow of an inverse. -/
theorem flow_inv (g : G) (x : FreeGroup β) :
    flow ν g x⁻¹ = -flow ν (g * (FreeGroup.lift ν x)⁻¹) x := by
  have h := flow_mul ν g x⁻¹ x
  rw [inv_mul_cancel, flow_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The flow of a generator. -/
theorem flow_of (g : G) (a : β) : flow ν g (FreeGroup.of a) = Finsupp.single (g, a) 1 := by
  change wordFlow ν g [(a, true)] = _
  simp [wordFlow]

/-- The elements of the kernel have flows that form a group. -/
noncomputable def kerFlow : Additive (FreeGroup.lift ν).ker →+ (G × β →₀ ℤ) where
  toFun x := flow ν 1 x.toMul.1
  map_zero' := rfl
  map_add' x y := by
    change flow ν 1 (x.toMul.1 * y.toMul.1) = _
    rw [flow_mul, x.toMul.2, mul_one]

variable {ν}

/-- **An element of the kernel with flow zero** is a product of commutators of the kernel. -/
theorem mem_commutator_of_flow_eq_zero (hsurj : Function.Surjective (FreeGroup.lift ν))
    {w : FreeGroup β} (hw : w ∈ (FreeGroup.lift ν).ker) (h : flow ν 1 w = 0) :
    w ∈ ⁅(FreeGroup.lift ν).ker, (FreeGroup.lift ν).ker⁆ := by
  classical
  set N := (FreeGroup.lift ν).ker
  let T : G → FreeGroup β := fun g => if g = 1 then 1 else Function.surjInv hsurj g
  have hT : ∀ g, FreeGroup.lift ν (T g) = g := fun g => by
    by_cases hg : g = 1
    · simp [T, hg]
    · simpa [T, hg] using Function.surjInv_eq hsurj g
  let loop : G → FreeGroup β → N := fun g x =>
    ⟨T g * x * (T (g * FreeGroup.lift ν x))⁻¹, by simp [N, hT]⟩
  let Ψ : (G × β →₀ ℤ) →+ Additive (Abelianization N) :=
    Finsupp.liftAddHom fun e =>
      zmultiplesHom _ (Additive.ofMul (Abelianization.of (loop e.1 (FreeGroup.of e.2))))
  have key : ∀ x, ∀ g, Ψ (flow ν g x) = Additive.ofMul (Abelianization.of (loop g x)) := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 =>
      intro g
      have h1 : loop g 1 = 1 := Subtype.ext (by simp [loop])
      simp [flow_one, h1]
    | of a =>
      intro g
      simp [flow_of, Ψ]
    | inv_of a ih =>
      intro g
      rw [flow_inv, map_neg, ih]
      have : loop g (FreeGroup.of a)⁻¹ = (loop (g * (FreeGroup.lift ν (FreeGroup.of a))⁻¹)
          (FreeGroup.of a))⁻¹ := Subtype.ext (by
        simp [loop, mul_assoc])
      change _ = Additive.ofMul (Abelianization.of (loop g (FreeGroup.of a)⁻¹))
      rw [this, map_inv]
      rfl
    | mul x y hx hy =>
      intro g
      rw [flow_mul, map_add, hx, hy, ← ofMul_mul, ← map_mul]
      congr 2
      exact Subtype.ext (by simp [loop, mul_assoc])
  have hlw : loop 1 w = ⟨w, hw⟩ := Subtype.ext (by
    simp [loop, T, (MonoidHom.mem_ker).1 hw])
  have h1 := key w 1
  rw [h, map_zero, hlw] at h1
  have h2 : (⟨w, hw⟩ : N) ∈ commutator N := by
    rw [← Abelianization.ker_of]
    exact MonoidHom.mem_ker.2 h1.symm
  have h3 := Subgroup.mem_map_of_mem N.subtype h2
  rwa [map_commutator_eq, Subgroup.range_subtype] at h3

/-- **A flow without divergence** is the flow of an element of the kernel. -/
theorem exists_flow_eq (hsurj : Function.Surjective (FreeGroup.lift ν)) {z : G × β →₀ ℤ}
    (hz : (z.sum fun e n => Finsupp.single e.1 n - Finsupp.single (e.1 * ν e.2) n) = 0) :
    ∃ w, FreeGroup.lift ν w = 1 ∧ flow ν 1 w = z := by
  let T : G → FreeGroup β := Function.surjInv hsurj
  have hT : ∀ g, FreeGroup.lift ν (T g) = g := Function.surjInv_eq hsurj
  let S : (G →₀ ℤ) →+ (G × β →₀ ℤ) :=
    Finsupp.liftAddHom fun g => zmultiplesHom _ (flow ν 1 (T g))
  have hloop : ∀ e : G × β, T e.1 * FreeGroup.of e.2 * (T (e.1 * ν e.2))⁻¹ ∈
      (FreeGroup.lift ν).ker := fun e => by simp [hT]
  have hflow : ∀ e : G × β, kerFlow ν (Additive.ofMul ⟨_, hloop e⟩) =
      S (Finsupp.single e.1 1) - S (Finsupp.single (e.1 * ν e.2) 1) + Finsupp.single e 1 := by
    intro e
    change flow ν 1 (T e.1 * FreeGroup.of e.2 * (T (e.1 * ν e.2))⁻¹) = _
    simp [flow_mul, flow_inv, flow_of, hT, S, sub_eq_add_neg]
    abel
  let d : (G × β →₀ ℤ) →+ (G →₀ ℤ) :=
    Finsupp.liftAddHom fun e => Finsupp.singleAddHom e.1 - Finsupp.singleAddHom (e.1 * ν e.2)
  have hmem : ∀ z, S (d z) + z ∈ (kerFlow ν).range := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, add_add_add_comm]
      exact add_mem hx hy
    | single e n =>
      rw [show Finsupp.single e n = n • Finsupp.single e (1 : ℤ) by simp, map_zsmul, map_zsmul,
        ← zsmul_add]
      exact zsmul_mem (AddMonoidHom.mem_range.2 ⟨_, (hflow e).trans (by simp [d])⟩) n
  have hd : d z = 0 := hz
  obtain ⟨x, hx⟩ := hmem z
  rw [hd, map_zero, zero_add] at hx
  exact ⟨x.toMul.1, x.toMul.2, hx⟩

end CayleyFlow
