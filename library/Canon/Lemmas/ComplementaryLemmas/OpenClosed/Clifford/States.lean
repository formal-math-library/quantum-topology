/-
The graded state spaces of open strings with states in a Clifford algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Identity
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Permute
import Canon.Lemmas.OpenClosedTFT.ScalarTheory
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# State spaces and kernels

An open string has an even state `1` and an odd state `ξ`, a closed string has an even state only.
The tensor product of the state spaces of a list of strings has a basis indexed by the parities of
the open strings, and a kernel is the matrix of a linear map between two such tensor products.

## Main definitions and results

* `ComplementaryLemmas.Clifford.States`, `ComplementaryLemmas.Clifford.stateGrading`: the graded state spaces.
* `ComplementaryLemmas.Clifford.ofKernel`: the linear map with a given kernel.
* `ComplementaryLemmas.Clifford.ofKernel_glue`, `ComplementaryLemmas.Clifford.ofKernel_idKernel`: composition and
  identity.
-/

open Finset TensorProduct

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

variable {L : Type*} {m n p : ℕ}

/-- The parities of the basis states of a string: a closed string has an even one only. -/
abbrev Parity (s : Option (L × L)) : Type := {d : ZMod 2 // d = 0 ∨ s.isSome}

/-- The states of a string with the sector `s`. -/
abbrev States (s : Option (L × L)) : Type := Parity s → ℂ

/-- The even and the odd states of a string. -/
def stateGrading (s : Option (L × L)) : SuperVectorSpace ℂ (States s) where
  part e :=
    { carrier := {v | ∀ d : Parity s, d.1 ≠ e → v d = 0}
      add_mem' := fun {v w} hv hw d hd => by rw [Pi.add_apply, hv d hd, hw d hd, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv d hd => by rw [Pi.smul_apply, hv d hd, smul_zero] }
  isCompl := by
    refine ⟨Submodule.disjoint_def.2 fun v h0 h1 => funext fun d => ?_,
      Submodule.codisjoint_iff_exists_add_eq.2 fun v => ⟨fun d => if d.1 = 0 then v d else 0,
        fun d => if d.1 = 0 then 0 else v d, fun d hd => if_neg hd, fun d hd => ?_,
        funext fun d => ?_⟩⟩
    · rcases eq_zero_or_one d.1 with h | h
      · exact h1 d (by rw [h]; exact zero_ne_one)
      · exact h0 d (by rw [h]; exact one_ne_zero)
    · exact if_pos ((eq_zero_or_one d.1).resolve_right hd)
    · change (if d.1 = 0 then v d else 0) + (if d.1 = 0 then 0 else v d) = v d
      split_ifs
      · exact add_zero _
      · exact zero_add _

/-- A basis state is homogeneous. -/
theorem single_mem (s : Option (L × L)) (d : Parity s) :
    (Pi.single d 1 : States s) ∈ (stateGrading s).part d.1 := fun _ hd =>
  Pi.single_eq_of_ne (fun h => hd (congrArg Subtype.val h)) 1

/-- The basis of the tensor product of the state spaces of a list of strings. -/
def stateBasis (a : Fin m → Option (L × L)) :
    Module.Basis (∀ i, Parity (a i)) ℂ (⨂[ℂ] i, States (a i)) :=
  Basis.piTensorProduct fun i => Pi.basisFun ℂ (Parity (a i))

theorem stateBasis_apply (a : Fin m → Option (L × L)) (d : ∀ i, Parity (a i)) :
    stateBasis a d = ⨂ₜ[ℂ] i, (Pi.single (d i) 1 : States (a i)) := by
  rw [stateBasis, Basis.piTensorProduct_apply]
  simp only [Pi.basisFun_apply]

/-- The parities of the basis states of a list of strings are those of its open strings. -/
def parityEquiv (a : Fin m → Option (L × L)) : (∀ i, Parity (a i)) ≃ (Open a → ZMod 2) where
  toFun d i := (d i.1).1
  invFun x i := ⟨extend x i, by
    by_cases h : (a i).isSome
    · exact Or.inr h
    · exact Or.inl (dif_neg h)⟩
  left_inv d := funext fun i => Subtype.ext (by
    by_cases h : (a i).isSome
    · exact dif_pos h
    · exact (dif_neg h).trans ((d i).2.resolve_right h).symm)
  right_inv x := funext fun i => extend_coe x i

theorem extend_parityEquiv (a : Fin m → Option (L × L)) (d : ∀ i, Parity (a i)) (i : Fin m) :
    extend (parityEquiv a d) i = (d i).1 :=
  congrArg Subtype.val (congrFun ((parityEquiv a).symm_apply_apply d) i)

variable {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)} {c : Fin p → Option (L × L)}

/-- The linear map with the kernel `K`. -/
def ofKernel (K : Kernel (Open a) (Open b)) :
    (⨂[ℂ] i, States (a i)) →ₗ[ℂ] ⨂[ℂ] j, States (b j) :=
  (stateBasis a).constr ℂ fun d => ∑ e, K (parityEquiv a d, parityEquiv b e) • stateBasis b e

theorem ofKernel_stateBasis (K : Kernel (Open a) (Open b)) (d : ∀ i, Parity (a i)) :
    ofKernel K (stateBasis a d) =
      ∑ e, K (parityEquiv a d, parityEquiv b e) • stateBasis b e :=
  (stateBasis a).constr_basis ℂ _ d

theorem ofKernel_neg (K : Kernel (Open a) (Open b)) : ofKernel (-K) = -ofKernel K := by
  refine (stateBasis a).ext fun d => ?_
  rw [LinearMap.neg_apply, ofKernel_stateBasis, ofKernel_stateBasis, ← sum_neg_distrib]
  exact sum_congr rfl fun e _ => neg_smul (K (parityEquiv a d, parityEquiv b e)) (stateBasis b e)

/-- The composite of two linear maps. -/
theorem ofKernel_glue (K₁ : Kernel (Open a) (Open b)) (K₂ : Kernel (Open b) (Open c)) :
    ofKernel (glue K₁ K₂) = ofKernel K₂ ∘ₗ ofKernel K₁ := by
  refine (stateBasis a).ext fun d => ?_
  rw [LinearMap.comp_apply, ofKernel_stateBasis, ofKernel_stateBasis, map_sum]
  simp only [map_smul, ofKernel_stateBasis, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_smul]
  exact congrArg (fun r : ℂ => r • stateBasis c e) (Equiv.sum_comp (parityEquiv b) fun y =>
    K₁ (parityEquiv a d, y) * K₂ (y, parityEquiv c e)).symm

/-- The kernel of the identity. -/
theorem ofKernel_idKernel : ofKernel (idKernel : Kernel (Open a) (Open a)) = LinearMap.id := by
  refine (stateBasis a).ext fun d => ?_
  rw [ofKernel_stateBasis, LinearMap.id_apply, sum_eq_single d]
  · exact (congrArg (fun r : ℂ => r • stateBasis a d) (if_pos rfl)).trans (one_smul ℂ _)
  · intro e _ he
    exact (congrArg (fun r : ℂ => r • stateBasis a e)
      (if_neg fun h => he ((parityEquiv a).injective h).symm)).trans (zero_smul ℂ _)
  · exact fun h => absurd (mem_univ d) h

/-- The change of the order of the incoming strings. -/
theorem ofKernel_permIn (σ : Equiv.Perm (Fin m)) (K : Kernel (Open fun i => a (σ i)) (Open b)) :
    ofKernel K ∘ₗ gradedReindex (fun i => stateGrading (a i)) σ =
      ofKernel
        (relabel (permuteOpen σ) (.refl _) (fun x => koszulSign σ (extend x)) (fun _ => 1) K) := by
  refine (stateBasis a).ext fun d => ?_
  rw [LinearMap.comp_apply, ofKernel_stateBasis, stateBasis_apply,
    gradedReindex_tprod _ σ fun i => single_mem (a i) (d i), map_smul]
  have h1 := stateBasis_apply (fun i => a (σ i)) fun i => d (σ i)
  rw [← h1, ofKernel_stateBasis, smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [smul_smul]
  have h2 : extend (parityEquiv a d) = fun i => (d i).1 := funext (extend_parityEquiv a d)
  have h3 : relabel (permuteOpen σ) (.refl _) (fun x => koszulSign σ (extend x)) (fun _ => 1) K
      (parityEquiv a d, parityEquiv b e) = koszulSign σ (extend (parityEquiv a d)) * 1 *
        K (parityEquiv _ fun i => d (σ i), parityEquiv b e) := rfl
  rw [h3, h2, mul_one]

/-- The change of the order of the outgoing strings. -/
theorem ofKernel_permOut (τ : Equiv.Perm (Fin n)) (K : Kernel (Open a) (Open fun j => b (τ j))) :
    gradedReindex (fun i => stateGrading (b i)) τ ∘ₗ ofKernel
      (relabel (.refl _) (permuteOpen τ) (fun _ => 1) (fun y => koszulSign τ (extend y)) K) =
        ofKernel K := by
  refine (stateBasis a).ext fun d => ?_
  rw [LinearMap.comp_apply, ofKernel_stateBasis, ofKernel_stateBasis, map_sum]
  refine Eq.trans (sum_congr rfl fun e _ => ?_)
    (Equiv.sum_comp (Equiv.piCongrLeft' (fun i => Parity (b i)) τ.symm) fun e =>
      K (parityEquiv a d, parityEquiv (fun j => b (τ j)) e) • stateBasis (fun j => b (τ j)) e)
  have h1 := stateBasis_apply (fun i => b (τ i)) fun i => e (τ i)
  rw [map_smul, stateBasis_apply b e, gradedReindex_tprod _ τ fun i => single_mem (b i) (e i), ← h1,
    smul_smul]
  have h2 : extend (parityEquiv b e) = fun i => (e i).1 := funext (extend_parityEquiv b e)
  have h3 : relabel (.refl _) (permuteOpen τ) (fun _ => 1) (fun y => koszulSign τ (extend y)) K
      (parityEquiv a d, parityEquiv b e) = 1 * koszulSign τ (extend (parityEquiv b e)) *
        K (parityEquiv a d, parityEquiv _ fun i => e (τ i)) := rfl
  have h4 := koszulSign_mul_self τ fun i => (e i).1
  rw [h3, h2, one_mul, mul_right_comm, h4, one_mul]
  rfl

/-- The sum of the parities of the open strings. -/
theorem sum_parityEquiv (d : ∀ i, Parity (a i)) : ∑ i, parityEquiv a d i = ∑ i, (d i).1 := by
  have h := sum_extend (fun _ => True) (parityEquiv a d)
  simp only [filter_true, extend_parityEquiv] at h
  exact h.symm

theorem stateBasis_mem (d : ∀ i, Parity (a i)) :
    stateBasis a d ∈ tensorPart (fun i => stateGrading (a i)) (∑ i, (d i).1) := by
  rw [stateBasis_apply]
  exact tprod_mem_tensorPart _ fun i => single_mem (a i) (d i)

/-- The coordinates of a homogeneous tensor. -/
theorem repr_eq_zero {e : ZMod 2} {t : ⨂[ℂ] i, States (a i)}
    (ht : t ∈ tensorPart (fun i => stateGrading (a i)) e) {d : ∀ i, Parity (a i)}
    (hd : ∑ i, (d i).1 ≠ e) : (stateBasis a).repr t d = 0 := by
  refine Submodule.span_induction ?_ ?_ (fun s t _ _ hs ht => ?_) (fun r t _ ht => ?_) ht
  · rintro _ ⟨deg, x, hx, hs, rfl⟩
    refine (Basis.piTensorProduct_repr_tprod_apply _ x d).trans ?_
    by_contra h
    rw [prod_eq_zero_iff, not_exists] at h
    refine hd (hs ▸ sum_congr rfl fun i _ => ?_)
    by_contra hne
    exact h i ⟨mem_univ i, hx i (d i) hne⟩
  · rw [map_zero, Finsupp.zero_apply]
  · rw [map_add, Finsupp.add_apply, hs, ht, add_zero]
  · rw [map_smul, Finsupp.smul_apply, ht, smul_zero]

/-- The degree of a linear map whose kernel has a parity. -/
theorem hasDegree_ofKernel {δ : ZMod 2} {K : Kernel (Open a) (Open b)}
    (hK : ∀ x y, K (x, y) ≠ 0 → ∑ i, x i + ∑ j, y j = δ) :
    HasDegree (fun i => stateGrading (a i)) (fun j => stateGrading (b j)) (ofKernel K) δ := by
  intro e t ht
  rw [← (stateBasis a).sum_repr t, map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [map_smul, ofKernel_stateBasis]
  by_cases hd : ∑ i, (d i).1 = e
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun f _ => ?_)
    by_cases h0 : K (parityEquiv a d, parityEquiv b f) = 0
    · rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · have h1 := hK _ _ h0
      rw [sum_parityEquiv, sum_parityEquiv, hd] at h1
      rw [← h1, ← add_assoc, add_self, zero_add]
      exact Submodule.smul_mem _ _ (stateBasis_mem f)
  · rw [repr_eq_zero ht hd, zero_smul]
    exact Submodule.zero_mem _

/-- The kernel is the matrix of the linear map. -/
theorem repr_ofKernel (K : Kernel (Open a) (Open b)) (d : ∀ i, Parity (a i))
    (e : ∀ j, Parity (b j)) :
    (stateBasis b).repr (ofKernel K (stateBasis a d)) e = K (parityEquiv a d, parityEquiv b e) := by
  rw [ofKernel_stateBasis]
  exact congrFun ((stateBasis b).repr_sum_self fun e => K (parityEquiv a d, parityEquiv b e)) e

theorem ofKernel_ne_zero {K : Kernel (Open a) (Open b)} (h : K ≠ 0) : ofKernel K ≠ 0 := by
  refine fun h0 => h (funext fun z => ?_)
  have h1 := repr_ofKernel K ((parityEquiv a).symm z.1) ((parityEquiv b).symm z.2)
  rw [h0, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- A linear map with an odd kernel is not even. -/
theorem not_hasDegree_ofKernel {K : Kernel (Open a) (Open b)}
    (hK : ∀ x y, K (x, y) ≠ 0 → ∑ i, x i + ∑ j, y j = 1) (h0 : K ≠ 0) :
    ¬ HasDegree (fun i => stateGrading (a i)) (fun j => stateGrading (b j)) (ofKernel K) 0 := by
  intro h
  obtain ⟨⟨x, y⟩, hxy⟩ := Function.ne_iff.1 h0
  obtain ⟨d, rfl⟩ := (parityEquiv a).surjective x
  obtain ⟨f, rfl⟩ := (parityEquiv b).surjective y
  have h2 := hK _ _ hxy
  rw [sum_parityEquiv, sum_parityEquiv] at h2
  refine hxy ((repr_ofKernel K d f).symm.trans
    (repr_eq_zero (h _ _ (stateBasis_mem d)) fun e => ?_))
  rw [e, add_zero, add_self] at h2
  exact zero_ne_one h2

end ComplementaryLemmas.Clifford
