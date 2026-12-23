/-
The value of an automorphism that keeps the classes in the classes of triples.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Pushes
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TripleClass
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.SecondTrace

/-!
# Half the tensor on the Torelli part

The second order function of a word is, modulo two, a function of its class.  So on the kernel of
the action on the classes the tensor is even; its half modulo the products with the symplectic
class is a homomorphism, equivariant for conjugation, that vanishes on what is trivial modulo the
third term of the lower central series.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.johnsonValue`: the homomorphism.
* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_conj`: its equivariance.
* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_of_secondTrivial`: its vanishing.
* `FiniteTypeFoundations.JohnsonKernel.halfTensor_window`: the tensor of a block of handles.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut Vec Tens act tensor classMatrix cl secondFun wedgeTensor secondTrivial)

variable {g k p : ℕ}

section Parity

/-- **The second order function modulo two** is a function of the class. -/
theorem two_dvd_secondFun_sub (x : FreeGroup (Fin g ⊕ Fin g)) (p q : Fin g ⊕ Fin g) :
    2 ∣ secondFun x p q - (cl x p * cl x q + if p = q then cl x p else 0) := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [secondFun]
  | of a =>
    rcases eq_or_ne p a with rfl | hp <;> rcases eq_or_ne q p with rfl | hq <;>
      simp [secondFun, *, Ne.symm]
  | inv_of a _ =>
    rcases eq_or_ne p a with rfl | hp <;> rcases eq_or_ne q p with rfl | hq <;>
      simp [secondFun, MoritaCore.quadraticLift_inv, *, Ne.symm]
  | mul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b - cl y p * cl x q, ?_⟩
    simp only [MoritaCore.secondFun_mul, MoritaCore.cl_mul, Matrix.add_apply, Pi.add_apply,
      MoritaCore.wedgeTensor_apply]
    split_ifs at ha hb ⊢ <;> linear_combination ha + hb

/-- The inverse of an automorphism that keeps the classes keeps them. -/
theorem classMatrix_inv_eq_one {α : Aut g} (h : classMatrix α = 1) : classMatrix α⁻¹ = 1 := by
  have e := MoritaCore.classMatrix_mul α⁻¹ α
  rwa [inv_mul_cancel, MoritaCore.classMatrix_one, h, Matrix.mul_one, eq_comm] at e

/-- The tensor of an automorphism that keeps the classes. -/
theorem tensor_of_classMatrix_eq_one {α : Aut g} (h : classMatrix α = 1) :
    tensor α = Sum.elim (fun i => secondFun (α⁻¹ (genB i))) fun i => -secondFun (α⁻¹ (genA i)) := by
  funext r
  rcases r with i | i <;>
    simp [tensor, MoritaCore.displacement, h, genA, genB, secondFun]

/-- **The tensor is even on the Torelli part.** -/
theorem two_dvd_tensor {α : Aut g} (h : classMatrix α = 1) (r p q : Fin g ⊕ Fin g) :
    2 ∣ tensor α r p q := by
  have key : ∀ a, 2 ∣ secondFun (α⁻¹ (FreeGroup.of a)) p q := fun a => by
    have e := two_dvd_secondFun_sub (α⁻¹ (FreeGroup.of a)) p q
    rw [MoritaCore.cl_apply, classMatrix_inv_eq_one h, Matrix.one_mulVec, MoritaCore.cl_of] at e
    refine (dvd_sub_left ?_).1 e
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  rw [tensor_of_classMatrix_eq_one h]
  rcases r with i | i
  · exact key _
  · exact dvd_neg.2 (key _)

end Parity

section Half

/-- Half of the tensor. -/
def halfTensor (α : Aut g) : Tens g := fun r => Matrix.of fun p q => tensor α r p q / 2

/-- Twice the half is the tensor. -/
theorem two_smul_halfTensor {α : Aut g} (h : classMatrix α = 1) :
    (2 : ℤ) • halfTensor α = tensor α := by
  ext r p q
  simp [halfTensor, Int.mul_ediv_cancel' (two_dvd_tensor h r p q)]

/-- A tensor is the half when its double is the tensor. -/
theorem halfTensor_eq {α : Aut g} (h : classMatrix α = 1) {T : Tens g}
    (hT : (2 : ℤ) • T = tensor α) : halfTensor α = T :=
  smul_right_injective _ (two_ne_zero (α := ℤ)) ((two_smul_halfTensor h).trans hT.symm)

/-- The unit matrix acts trivially. -/
theorem act_one (T : Tens g) : act (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) T = T := by
  ext r p q
  simp [MoritaCore.act_apply, Matrix.one_apply]

/-- An element of the kernel keeps the classes. -/
theorem classMatrix_of_mem_ker {α : wordStabilizer g} (h : α ∈ (homologyHom g).ker) :
    classMatrix (α : Aut g) = 1 :=
  Matrix.ext_of_mulVec_single fun a => by
    rw [← homologyHom_apply, MonoidHom.mem_ker.1 h, Matrix.one_mulVec]; rfl

/-- What keeps the classes is in the kernel. -/
theorem mem_ker_of_classMatrix {α : wordStabilizer g} (h : classMatrix (α : Aut g) = 1) :
    α ∈ (homologyHom g).ker :=
  MonoidHom.mem_ker.2 (LinearEquiv.ext fun v => by
    rw [homologyHom_apply, h, Matrix.one_mulVec]; rfl)

/-- The tensor of the unit. -/
theorem tensor_one : tensor (1 : Aut g) = 0 := by
  have h := MoritaCore.tensor_mul (1 : wordStabilizer g) 1
  rwa [mul_one, OneMemClass.coe_one, MoritaCore.classMatrix_one, act_one, left_eq_add] at h

/-- **The value of an element that keeps the classes**: half the tensor modulo the products with
the symplectic class. -/
def johnsonValue : (homologyHom g).ker →* Multiplicative (TripleClass g) where
  toFun α := Multiplicative.ofAdd
    (Submodule.Quotient.mk (halfTensor ((α : wordStabilizer g) : Aut g)))
  map_one' := by
    simp only [OneMemClass.coe_one]
    rw [halfTensor_eq (T := 0) MoritaCore.classMatrix_one (by simp [tensor_one])]
    rfl
  map_mul' α β := by
    have hα := classMatrix_of_mem_ker α.2
    have hβ := classMatrix_of_mem_ker β.2
    have h : classMatrix ((α * β : (homologyHom g).ker).1 : Aut g) = 1 :=
      classMatrix_of_mem_ker (α * β).2
    rw [halfTensor_eq h (T := halfTensor ((α : wordStabilizer g) : Aut g) +
        halfTensor ((β : wordStabilizer g) : Aut g)) (by
      rw [smul_add, two_smul_halfTensor hα, two_smul_halfTensor hβ, Subgroup.coe_mul (H := _),
        MoritaCore.tensor_mul, hα, act_one])]
    rfl

/-- The value in terms of the half tensor. -/
theorem johnsonValue_apply (α : (homologyHom g).ker) : johnsonValue α =
    Multiplicative.ofAdd
      (Submodule.Quotient.mk (halfTensor ((α : wordStabilizer g) : Aut g))) := rfl

/-- **Conjugation acts on the value.** -/
theorem johnsonValue_conj (θ : wordStabilizer g) (α : (homologyHom g).ker)
    (h : θ * (α : wordStabilizer g) * θ⁻¹ ∈ (homologyHom g).ker) :
    johnsonValue ⟨θ * (α : wordStabilizer g) * θ⁻¹, h⟩ =
      Multiplicative.ofAdd (classAct θ (johnsonValue α).toAdd) := by
  have hα := classMatrix_of_mem_ker α.2
  have h1 := MoritaCore.tensor_mul θ θ⁻¹
  rw [mul_inv_cancel, OneMemClass.coe_one, tensor_one] at h1
  rw [johnsonValue_apply, johnsonValue_apply, toAdd_ofAdd, classAct_mk]
  rw [halfTensor_eq (classMatrix_of_mem_ker h)
    (T := act (classMatrix (θ : Aut g)) (halfTensor ((α : wordStabilizer g) : Aut g)))]
  rw [← map_smul, two_smul_halfTensor hα, MoritaCore.tensor_mul, MoritaCore.tensor_mul,
    Subgroup.coe_mul (H := wordStabilizer g), MoritaCore.classMatrix_mul, hα, Matrix.mul_one,
    add_right_comm, ← h1, zero_add]

/-- **The value vanishes on what is trivial modulo the third term.** -/
theorem johnsonValue_of_secondTrivial {α : (homologyHom g).ker}
    (h : (α : wordStabilizer g) ∈ secondTrivial g) : johnsonValue α = 1 := by
  have hα := classMatrix_of_mem_ker α.2
  have key : ∀ a, secondFun (((α : wordStabilizer g) : Aut g)⁻¹ (FreeGroup.of a)) = 0 := fun a => by
    have hy := inv_mem h (FreeGroup.of a)
    rw [Subgroup.coe_inv] at hy
    obtain ⟨h0, h2, -⟩ := MoritaCore.thirdLift_of_mem_two hy
    have hs := MoritaCore.thirdLift_second (((α : wordStabilizer g) : Aut g)⁻¹ (FreeGroup.of a) *
      (FreeGroup.of a)⁻¹)
    rw [h2, Matrix.transpose_zero, sub_zero] at hs
    rw [← inv_mul_cancel_right (((α : wordStabilizer g) : Aut g)⁻¹ (FreeGroup.of a))
      (FreeGroup.of a), MoritaCore.secondFun_mul, ← hs, h0, map_zero, LinearMap.zero_apply]
    simp [secondFun]
  rw [johnsonValue_apply, halfTensor_eq (T := 0) hα]
  · rfl
  · rw [tensor_of_classMatrix_eq_one hα, smul_zero]
    funext r
    rcases r with i | i
    · exact (key _).symm
    · exact (neg_eq_zero.2 (key _)).symm

/-- The twists of blocks keep the classes and have value zero. -/
theorem johnsonValue_blockTwist {q l : ℕ} (hql : q + l ≤ g)
    (h : MoritaCore.blockTwist q l hql ∈ (homologyHom g).ker) : johnsonValue ⟨_, h⟩ = 1 :=
  johnsonValue_of_secondTrivial (MoritaCore.blockTwist_mem_secondTrivial hql)

end Half

section Window

variable (h : p + k ≤ g)

/-- The matrix of the places of the block. -/
def placeMatrix : Matrix (Fin g ⊕ Fin g) (Fin k ⊕ Fin k) ℤ :=
  fun b a => if b = place h a then 1 else 0

/-- The class of a word of the block. -/
theorem cl_map_place (x : FreeGroup (Fin k ⊕ Fin k)) :
    cl (FreeGroup.map (place h) x) = placeMatrix h *ᵥ cl x := by
  rw [MoritaCore.eq_sum_of_additive (fun y => cl (FreeGroup.map (place h) y))
    (fun y z => by simp) x]
  ext b
  simp [Matrix.mulVec, dotProduct, placeMatrix, Pi.single_apply]

/-- The second order function of a word of the block. -/
theorem secondFun_map_place (x : FreeGroup (Fin k ⊕ Fin k)) :
    secondFun (FreeGroup.map (place h) x) = placeMatrix h * secondFun x * (placeMatrix h)ᵀ := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [secondFun]
  | of a => simp [secondFun]
  | inv_of a _ =>
    have hw : ∀ {m : ℕ} (u : Vec m), wedgeTensor u u = 0 := fun u => by ext p q; simp
    simp [secondFun, MoritaCore.quadraticLift_inv, hw]
  | mul x y hx hy =>
    rw [map_mul, MoritaCore.secondFun_mul, MoritaCore.secondFun_mul, hx, hy, cl_map_place,
      cl_map_place, MoritaCore.wedgeTensor_mulVec]
    simp only [Matrix.mul_add, Matrix.add_mul]

/-- The generators of the other handles stay. -/
theorem window_gen_of_ne (α : wordStabilizer k) {b : Fin g ⊕ Fin g} (hb : ∀ a, place h a ≠ b) :
    (window h α : Aut g) (FreeGroup.of b) = FreeGroup.of b :=
  (windowAut_of h _ _).trans (windowImages_of_ne h _ hb)

/-- The block keeps the classes with its element. -/
theorem window_mem_ker {α : wordStabilizer k} (hα : α ∈ (homologyHom k).ker) :
    window h α ∈ (homologyHom g).ker := by
  refine mem_ker_of_classMatrix (Matrix.ext_of_mulVec_single fun b => ?_)
  rw [Matrix.one_mulVec, ← MoritaCore.cl_of, ← MoritaCore.cl_apply]
  by_cases hb : ∃ a, place h a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [window_gen_place, cl_map_place, MoritaCore.cl_apply, classMatrix_of_mem_ker hα,
      Matrix.one_mulVec, ← cl_map_place, FreeGroup.map.of]
  · rw [window_gen_of_ne h α fun a e => hb ⟨a, e⟩]

/-- **The tensor of an element of a block.** -/
theorem halfTensor_window {α : wordStabilizer k} (hα : α ∈ (homologyHom k).ker) :
    halfTensor (window h α : Aut g) = act (placeMatrix h) (halfTensor (α : Aut k)) := by
  refine halfTensor_eq (classMatrix_of_mem_ker (window_mem_ker h hα)) ?_
  rw [← map_smul, two_smul_halfTensor (classMatrix_of_mem_ker hα),
    tensor_of_classMatrix_eq_one (classMatrix_of_mem_ker (window_mem_ker h hα)),
    ← Subgroup.coe_inv, ← map_inv]
  funext r
  change ∑ s, placeMatrix h r s • (placeMatrix h * tensor (α : Aut k) s * (placeMatrix h)ᵀ) = _
  simp only [placeMatrix, ite_smul, one_smul, zero_smul]
  by_cases hr : ∃ a, place h a = r
  · obtain ⟨a, rfl⟩ := hr
    rw [Finset.sum_eq_single a (fun c _ hc => if_neg fun e => hc (place_injective h e).symm)
      (fun hc => absurd (Finset.mem_univ a) hc), if_pos rfl,
      tensor_of_classMatrix_eq_one (classMatrix_of_mem_ker hα)]
    rcases a with i | i
    · simp only [place, Sum.map_inl, Sum.elim_inl]
      have e := window_gen_place h α⁻¹ (.inr i)
      simp only [place, Sum.map_inr] at e
      rw [genB, e]
      exact (secondFun_map_place h _).symm
    · simp only [place, Sum.map_inr, Sum.elim_inr]
      have e := window_gen_place h α⁻¹ (.inl i)
      simp only [place, Sum.map_inl] at e
      rw [genA, e, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
      exact (secondFun_map_place h _).symm
  · rw [Finset.sum_eq_zero fun c _ => if_neg fun e => hr ⟨c, e.symm⟩]
    rcases r with i | i
    all_goals
      simp only [Sum.elim_inl, Sum.elim_inr, genA, genB]
      rw [window_gen_of_ne]
      · simp [secondFun]
      · rintro (a | a) e <;> simp [place] at e
        first
          | exact hr ⟨.inl a, congrArg Sum.inl e⟩
          | exact hr ⟨.inr a, congrArg Sum.inr e⟩

end Window

end FiniteTypeFoundations.JohnsonKernel
