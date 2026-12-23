/-
Triple products in the tensors modulo the products with the symplectic class.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Invariant
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The classes of triples

An alternated product of a matrix and a vector sends the form to the products of the symplectic
class with the vectors.  Modulo these the classes of triples of basis vectors are universal among
alternating functions of three generators that vanish on the relation of the handles, and the
stabiliser of the surface word acts on them.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.TripleClass`: the quotient.
* `FiniteTypeFoundations.JohnsonKernel.tripleClass_universal`: its universality.
* `FiniteTypeFoundations.JohnsonKernel.classAct`: the action.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Aut Vec Tens act wedgeTensor omegaMatrix classMatrix)

variable {g n : ℕ}

/-- The cyclic sum of a matrix in two of three places and a vector in the third. -/
def wedgeWith : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →ₗ[ℤ] Vec g →ₗ[ℤ] Tens g :=
  LinearMap.mk₂ ℤ (fun A w r => Matrix.of fun p q => w r * A p q + w p * A q r + w q * A r p)
    (fun A A' w => by ext r p q; simp; ring)
    (fun c A w => by ext r p q; simp; ring)
    (fun A w w' => by ext r p q; simp; ring)
    (fun c A w => by ext r p q; simp; ring)

/-- The cyclic sum in coordinates. -/
@[simp] theorem wedgeWith_apply (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (w : Vec g)
    (r p q : Fin g ⊕ Fin g) :
    wedgeWith A w r p q = w r * A p q + w p * A q r + w q * A r p := rfl

/-- The alternated product of three vectors. -/
def wedgeTriple (u v w : Vec g) : Tens g := wedgeWith (wedgeTensor u v) w

/-- The product is invariant under rotation. -/
theorem wedgeTriple_rotate (u v w : Vec g) : wedgeTriple v w u = wedgeTriple u v w := by
  ext r p q
  simp [wedgeTriple]
  ring

/-- The product changes sign under a swap. -/
theorem wedgeTriple_swap (u v w : Vec g) : wedgeTriple v u w = -wedgeTriple u v w := by
  ext r p q
  simp [wedgeTriple]
  ring

/-- The product with a repeated vector vanishes. -/
theorem wedgeTriple_self (u w : Vec g) : wedgeTriple u u w = 0 := by
  ext r p q
  simp [wedgeTriple]

/-- The action of a matrix on a cyclic sum. -/
theorem act_wedgeWith (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ)
    (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (w : Vec g) :
    act M (wedgeWith A w) = wedgeWith (M * A * Mᵀ) (M *ᵥ w) := by
  ext r p q
  have key : ∀ x y z, (M *ᵥ w) x * (M * A * Mᵀ) y z =
      ∑ s, ∑ a, ∑ b, M x s * M y a * M z b * (w s * A a b) := fun x y z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [MoritaCore.act_apply, wedgeWith_apply, mul_add, Finset.sum_add_distrib, key]
  congr 1
  congr 1
  · rw [← Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

/-- The action of a matrix on an alternated product. -/
theorem act_wedgeTriple (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) (u v w : Vec g) :
    act M (wedgeTriple u v w) = wedgeTriple (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) := by
  rw [wedgeTriple, act_wedgeWith, ← MoritaCore.wedgeTensor_mulVec, wedgeTriple]

/-- The form is the sum of the products of the generators of the handles. -/
theorem omegaMatrix_eq_sum : omegaMatrix g =
    ∑ j, wedgeTensor (Pi.single (.inl j) 1) (Pi.single (.inr j) (1 : ℤ)) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [omegaMatrix, Matrix.J, Matrix.sum_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

variable (g) in
/-- The products of the symplectic class with the vectors. -/
def omegaTriples : Submodule ℤ (Tens g) := LinearMap.range (wedgeWith (omegaMatrix g))

variable (g) in
/-- The tensors modulo the products with the symplectic class. -/
abbrev TripleClass : Type := Tens g ⧸ omegaTriples g

/-- The class of an alternated product. -/
def tripleClass (u v w : Vec g) : TripleClass g := Submodule.Quotient.mk (wedgeTriple u v w)

/-- The class is invariant under rotation. -/
theorem tripleClass_rotate (u v w : Vec g) : tripleClass v w u = tripleClass u v w :=
  congrArg _ (wedgeTriple_rotate u v w)

/-- The class changes sign under a swap. -/
theorem tripleClass_swap (u v w : Vec g) : tripleClass v u w = -tripleClass u v w := by
  rw [tripleClass, tripleClass, wedgeTriple_swap, Submodule.Quotient.mk_neg]

/-- The class with a repeated vector vanishes. -/
theorem tripleClass_self (u w : Vec g) : tripleClass u u w = 0 := by
  rw [tripleClass, wedgeTriple_self, Submodule.Quotient.mk_zero]

/-- The class changes sign under a swap of the last two places. -/
theorem tripleClass_swap_right (u v w : Vec g) : tripleClass u w v = -tripleClass u v w := by
  rw [← tripleClass_rotate u w v, tripleClass_swap, tripleClass_rotate]

/-- The class is additive in the middle place. -/
theorem tripleClass_add (u v v' w : Vec g) :
    tripleClass u (v + v') w = tripleClass u v w + tripleClass u v' w := by
  rw [tripleClass_rotate w u, tripleClass_rotate w u, tripleClass_rotate w u]
  simp [tripleClass, wedgeTriple]

/-- The class is additive in the last place. -/
theorem tripleClass_add_right (u v w w' : Vec g) :
    tripleClass u v (w + w') = tripleClass u v w + tripleClass u v w' := by
  simp [tripleClass, wedgeTriple]

/-- The class with the middle vector zero vanishes. -/
theorem tripleClass_zero (u w : Vec g) : tripleClass u 0 w = 0 := by
  simpa using tripleClass_add u 0 0 w

/-- The class is homogeneous in each place. -/
theorem tripleClass_smul (a b c : ℤ) (u v w : Vec g) :
    tripleClass (a • u) (b • v) (c • w) = (a * b * c) • tripleClass u v w := by
  rw [tripleClass, tripleClass, ← Submodule.Quotient.mk_smul]
  refine congrArg _ ?_
  ext r p q
  simp [wedgeTriple]
  ring

/-- **The relation of the handles.** -/
theorem sum_tripleClass (v : Vec g) :
    ∑ j, tripleClass (Pi.single (.inl j) 1) (Pi.single (.inr j) 1) v = 0 := by
  simp only [tripleClass, ← Submodule.mkQ_apply, ← map_sum]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨v, by simp [omegaMatrix_eq_sum, wedgeTriple, map_sum]⟩

/-- An alternating function of three indices, on the increasing triples of an order. -/
private theorem sum_ordered {I A : Type*} [Fintype I] [AddCommGroup A] (o : I → ℕ)
    (ho : Function.Injective o) {f : I → I → I → A} (hrot : ∀ c d e, f d e c = f c d e)
    (hswap : ∀ c d e, f d c e = -f c d e) (hself : ∀ c e, f c c e = 0) (c d e : I) :
    (if o c < o d ∧ o d < o e then f c d e else 0) + (if o d < o e ∧ o e < o c then f d e c else 0)
      + (if o e < o c ∧ o c < o d then f e c d else 0)
      - (if o d < o c ∧ o c < o e then f d c e else 0)
      - (if o c < o e ∧ o e < o d then f c e d else 0)
      - (if o e < o d ∧ o d < o c then f e d c else 0) = f c d e := by
  have h1 : f e c d = f c d e := by rw [hrot d e c, hrot c d e]
  have h2 : f c e d = -f c d e := by rw [hrot d c e, hswap]
  have h3 : f e d c = -f c d e := by rw [hswap d e c, hrot c d e]
  rw [hrot c d e, h1, hswap c d e, h2, h3]
  have hr : ∀ x y, f x y y = 0 := fun x y => by rw [← hrot x y y, hself]
  have hm : ∀ x y, f x y x = 0 := fun x y => by rw [← hrot x y x, hr]
  rcases eq_or_ne c d with rfl | hcd
  · simp [hself]
  rcases eq_or_ne d e with rfl | hde
  · simp [hr]
  rcases eq_or_ne c e with rfl | hce
  · simp [hm]
  have := ho.ne hcd
  have := ho.ne hde
  have := ho.ne hce
  rcases lt_trichotomy (o c) (o d) with x | x | x <;>
    rcases lt_trichotomy (o d) (o e) with y | y | y <;>
      rcases lt_trichotomy (o c) (o e) with z | z | z <;>
        first
          | omega
          | simp [x, y, z, x.not_gt, y.not_gt, z.not_gt]

/-- **The classes of triples are universal.** -/
theorem tripleClass_universal {A : Type*} [AddCommGroup A]
    (f : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → A)
    (hrot : ∀ c d e, f d e c = f c d e) (hswap : ∀ c d e, f d c e = -f c d e)
    (hself : ∀ c e, f c c e = 0) (hrel : ∀ c, ∑ j, f (.inl j) (.inr j) c = 0) :
    ∃ φ : TripleClass g →+ A, ∀ c d e,
      φ (tripleClass (Pi.single c 1) (Pi.single d 1) (Pi.single e 1)) = f c d e := by
  classical
  let o : Fin g ⊕ Fin g → ℕ := fun i => Fintype.equivFin (Fin g ⊕ Fin g) i
  have ho : Function.Injective o := Fin.val_injective.comp (Equiv.injective _)
  let ψ : Tens g →ₗ[ℤ] A :=
    { toFun := fun T => ∑ i, ∑ j, ∑ k, if o i < o j ∧ o j < o k then T i j k • f i j k else 0
      map_add' := fun T T' => by
        simp only [Pi.add_apply, Matrix.add_apply, add_zsmul, ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun m T => by
        simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_zsmul, RingHom.id_apply,
          Finset.smul_sum, smul_ite, smul_zero] }
  have hψ : ∀ c d e, ψ (wedgeTriple (Pi.single c 1) (Pi.single d 1) (Pi.single e 1)) =
      f c d e := fun c d e => by
    have hδ : ∀ a b x : Fin g ⊕ Fin g, (∑ i, ∑ j, ∑ k, if o i < o j ∧ o j < o k then
        ((Pi.single a 1 : Vec g) i * (Pi.single b 1 : Vec g) j * (Pi.single x 1 : Vec g) k) •
          f i j k else 0) = if o a < o b ∧ o b < o x then f a b x else 0 := fun a b x => by
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single x]
      · simp
      all_goals first
        | exact fun h => absurd (Finset.mem_univ _) h
        | intro y _ hy
          simp [Pi.single_eq_of_ne hy]
    refine Eq.trans ?_ (sum_ordered o ho hrot hswap hself c d e)
    rw [← hδ c d e, ← hδ d e c, ← hδ e c d, ← hδ d c e, ← hδ c e d, ← hδ e d c]
    simp only [ψ, wedgeTriple, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · simp only [wedgeWith_apply, MoritaCore.wedgeTensor_apply]
      module
    · simp
  have hle : omegaTriples g ≤ LinearMap.ker ψ := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, pi_eq_sum_univ' v, map_sum, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_zsmul, map_zsmul, omegaMatrix_eq_sum, map_sum, LinearMap.sum_apply, map_sum]
    exact smul_eq_zero_of_right _
      ((Finset.sum_congr rfl fun j _ => hψ (.inl j) (.inr j) c).trans (hrel c))
  exact ⟨((omegaTriples g).liftQ ψ hle).toAddMonoidHom, hψ⟩

/-- The action keeps the form. -/
theorem classMatrix_mul_omegaMatrix (θ : wordStabilizer g) :
    classMatrix (θ : Aut g) * omegaMatrix g * (classMatrix (θ : Aut g))ᵀ = omegaMatrix g := by
  rw [omegaMatrix, Matrix.mul_neg, Matrix.neg_mul,
    SymplecticGroup.mem_iff.1 (MoritaCore.classMatrix_mem_symplecticGroup θ)]

/-- The action on the classes of triples. -/
def classAct (θ : wordStabilizer g) : TripleClass g →+ TripleClass g :=
  (Submodule.mapQ _ _ (act (classMatrix (θ : Aut g))) (by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_comap, act_wedgeWith, classMatrix_mul_omegaMatrix]
    exact LinearMap.mem_range_self _ _)).toAddMonoidHom

/-- The action on a class. -/
theorem classAct_mk (θ : wordStabilizer g) (T : Tens g) :
    classAct θ (Submodule.Quotient.mk T) =
      Submodule.Quotient.mk (act (classMatrix (θ : Aut g)) T) := rfl

/-- **The action on the class of a triple.** -/
theorem classAct_tripleClass (θ : wordStabilizer g) (u v w : Vec g) :
    classAct θ (tripleClass u v w) = tripleClass (classMatrix (θ : Aut g) *ᵥ u)
      (classMatrix (θ : Aut g) *ᵥ v) (classMatrix (θ : Aut g) *ᵥ w) := by
  rw [tripleClass, classAct_mk, act_wedgeTriple, tripleClass]

end FiniteTypeFoundations.JohnsonKernel
