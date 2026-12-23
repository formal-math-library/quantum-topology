import Canon.KLR.CupCap
import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.StendhalDividedIdempotent

/-!
# The module `L_λ` of the categorified coevaluation as a right module

Webster's module `L_λ` is a right module: the quotient of `e(i^λ) T` by the images of the maps
from the projective modules `e(s) T` whose second red strand has a black strand on its right.
The library takes the left module got from it by the reflection of diagrams
(`exists_rightModule`). Its generator sits in the degree of the generator of the projective
module of the same divided-power sequence (`boxShift_eq_divShift`).
-/

universe u v

open CategoryTheory QuantumGroup KLR KLR.CupCap MulOpposite

namespace Checks.PairModule

section Abstract

variable {A : Type*} [Ring A] (φ : A →+ A) (e : A) (S H : Set A)

/-- The left ideal of `A` that is divided out. -/
def leftPart : Submodule A A :=
  Submodule.span A ({1 - φ e} ∪ {z | ∃ s ∈ S, ∃ y ∈ H, z = s * y * φ e})

/-- The right ideal of `A` that is divided out of `e A`. -/
def rightPart : Submodule Aᵐᵒᵖ A :=
  Submodule.span Aᵐᵒᵖ {z | ∃ s ∈ S, ∃ y, z = e * y * s}

variable {φ e S H}

/-- An additive map that reverses products and fixes the elements of `S` sends the right ideal that
is divided out into the left ideal that is divided out. -/
theorem flip_mem_leftPart (h2 : ∀ x y, φ (x * y) = φ y * φ x) (hS : ∀ s ∈ S, φ s = s)
    (hH : ∀ x, x ∈ AddSubgroup.closure H) {z : A} (hz : z ∈ rightPart e S) :
    φ z ∈ leftPart φ e S H := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs, x, rfl⟩ := hz
    rw [h2, h2, hS s hs, ← mul_assoc]
    generalize φ x = y
    induction hH y using AddSubgroup.closure_induction with
    | mem y hy => exact Submodule.subset_span (Or.inr ⟨s, hs, y, hy, rfl⟩)
    | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact Submodule.add_mem _ hx hy
    | neg x _ hx => rw [mul_neg, neg_mul]; exact Submodule.neg_mem _ hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [← op_unop a, op_smul_eq_mul, h2]
    exact Submodule.smul_mem _ _ hx

/-- An element is divided out on the left exactly when its reflection is divided out of `e A`. -/
theorem mem_leftPart_iff (h1 : φ 1 = 1) (h2 : ∀ x y, φ (x * y) = φ y * φ x)
    (h3 : ∀ x, φ (φ x) = x) (he : e * e = e) (hS : ∀ s ∈ S, φ s = s)
    (hH : ∀ x, x ∈ AddSubgroup.closure H) (x : A) :
    x ∈ leftPart φ e S H ↔ e * φ x ∈ rightPart e S := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨s, hs, y, -, rfl⟩
      · rw [map_sub, h1, h3, mul_sub, mul_one, he, sub_self]
        exact Submodule.zero_mem _
      · refine Submodule.subset_span ⟨s, hs, φ y, ?_⟩
        rw [h2, h2, hS s hs, h3, ← mul_assoc, ← mul_assoc, he]
    | zero => rw [map_zero, mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, h2, ← mul_assoc, ← op_smul_eq_mul]
      exact Submodule.smul_mem _ _ hx
  · intro h
    have h4 := flip_mem_leftPart h2 hS hH h
    rw [h2, h3] at h4
    have h5 : x * (1 - φ e) ∈ leftPart φ e S H :=
      Submodule.smul_mem _ x (Submodule.subset_span (Or.inl rfl))
    have h6 := Submodule.add_mem _ h4 h5
    rwa [mul_sub, mul_one, add_sub_cancel] at h6

end Abstract

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I) (lam mu : I → ℕ)

/-- The idempotent of the divided-power sequence `i^λ` between the two red strands. -/
noncomputable def box : Block C Q w lam mu :=
  TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.dividedIdem Q ![lam, mu]
    (extremalSequence C w fun j => (lam j : ℤ)) (redPlaces C w lam))

omit [Fintype I] in
/-- The idempotent of the divided-power sequence is an idempotent. -/
theorem box_mul_self : box C Q w lam mu * box C Q w lam mu = box C Q w lam mu :=
  (map_mul (TensorProductAlgebra.mk Q ![lam, mu]) _ _).symm.trans
    (congrArg _ (StendhalAlgebra.ofTensorKLR_tprod_mul_self Q _ _ _
      fun _ => KLRAlgebra.dividedSeqIdem_mul_self Q _))

/-- The idempotents of the triples with a black strand on the right of the second red strand. -/
def triples : Set (Block C Q w lam mu) :=
  {z | ∃ s : StendhalTriple ![lam, mu] (content C w lam),
    (s.kappa 1 : ℕ) < Multiset.card (content C w lam) ∧
      z = TensorProductAlgebra.idem Q ![lam, mu] s}

variable [Fact (IsParameterPolynomials C Q)]

/-- The reflection of diagrams, as an additive map. -/
noncomputable def reflect : Block C Q w lam mu →+ Block C Q w lam mu :=
  (TensorProductAlgebra.flip Q ![lam, mu]).toAddMonoidHom

/-- The image in `L_λ` of an element of the algebra. -/
noncomputable def toPair (x : Block C Q w lam mu) : pairModule C Q D w lam mu :=
  Submodule.mkQ (Submodule.span (Block C Q w lam mu)
    (killed C Q D w lam mu : Set (Block C Q w lam mu))) x

omit [Fintype I] in
/-- An element of the algebra is zero in `L_λ` exactly when it lies in the left ideal that is
divided out. -/
theorem toPair_eq_zero_iff (x : Block C Q w lam mu) : toPair C Q D w lam mu x = 0 ↔
    x ∈ leftPart (reflect C Q w lam mu) (box C Q w lam mu) (triples C Q w lam mu)
      {y | ∃ n, y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
        (content C w lam) n} := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  have h : (killed C Q D w lam mu : Set (Block C Q w lam mu)) =
      {1 - reflect C Q w lam mu (box C Q w lam mu)} ∪ {z | ∃ s ∈ triples C Q w lam mu,
        ∃ y ∈ {y | ∃ n, y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
          ![lam, mu] (content C w lam) n},
        z = s * y * reflect C Q w lam mu (box C Q w lam mu)} := by
    refine congrArg (_ ∪ ·) (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨s, hs, n, y, hy, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, y, ⟨n, hy⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, y, ⟨n, hy⟩, rfl⟩
      exact ⟨s, hs, n, y, hy, rfl⟩
  rw [leftPart, ← h]
  rfl

omit [Fintype I] in
/-- Webster's module `L_λ` is a right module: the quotient of `e T`, for the idempotent `e` of the
divided-power sequence `i^λ`, by the sum of the images of the maps from the right modules
`e(s) T`, for the triples `s` with a black strand on the right of the second red strand. The
library's left module is that quotient, the algebra acting through the reflection of diagrams:
an additive map `ψ` from the algebra onto it turns right multiplication into the action of the
reflected element, an element `y` goes where `e y` goes, and `ψ y = 0` exactly when `e y` is in
the sum of the images. -/
theorem exists_rightModule : ∃ ψ : Block C Q w lam mu →+ pairModule C Q D w lam mu,
    Function.Surjective ψ ∧
    (∀ y a, ψ (y * a) = TensorProductAlgebra.flip Q ![lam, mu] a • ψ y) ∧
    (∀ y, ψ (box C Q w lam mu * y) = ψ y) ∧
    (∀ y, ψ y = 0 ↔ box C Q w lam mu * y ∈ rightPart (box C Q w lam mu)
      (triples C Q w lam mu)) ∧
    ∀ n, ∀ y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
      (content C w lam) n, ψ y ∈ (pairModule C Q D w lam mu).deg (n - D * boxShift C w lam) := by
  have hT : ∀ x, x ∈ AddSubgroup.closure {y : Block C Q w lam mu | ∃ n,
      y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
        (content C w lam) n} := fun x => by
    classical
    rw [← DirectSum.sum_support_decompose (TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q ![lam, mu] (content C w lam)) x]
    exact sum_mem fun n _ => AddSubgroup.subset_closure ⟨n, SetLike.coe_mem _⟩
  have hS : ∀ s ∈ triples C Q w lam mu, reflect C Q w lam mu s = s := by
    rintro _ ⟨s, -, rfl⟩
    exact TensorProductAlgebra.flip_idem Q _ s
  have h1 : reflect C Q w lam mu 1 = 1 :=
    (TensorProductAlgebra.flip_apply Q _ _).trans ((congrArg unop (map_one _)).trans unop_one)
  have h2 : ∀ x y, reflect C Q w lam mu (x * y) = reflect C Q w lam mu y * reflect C Q w lam mu x :=
    TensorProductAlgebra.flip_mul Q _
  have h3 : ∀ x, reflect C Q w lam mu (reflect C Q w lam mu x) = x :=
    TensorProductAlgebra.flip_flip Q _
  have hadd : ∀ x y, toPair C Q D w lam mu (x + y) =
      toPair C Q D w lam mu x + toPair C Q D w lam mu y := fun x y =>
    map_add (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)))) x y
  have hker : ∀ y, toPair C Q D w lam mu (reflect C Q w lam mu y) = 0 ↔
      box C Q w lam mu * y ∈ rightPart (box C Q w lam mu) (triples C Q w lam mu) := fun y => by
    rw [toPair_eq_zero_iff, mem_leftPart_iff h1 h2 h3 (box_mul_self C Q w lam mu) hS hT, h3]
  let ψ : Block C Q w lam mu →+ pairModule C Q D w lam mu :=
    AddMonoidHom.mk' (fun y => toPair C Q D w lam mu (reflect C Q w lam mu y))
      fun x y => (congrArg _ (map_add _ x y)).trans (hadd _ _)
  refine ⟨ψ, fun z => ?_, fun y a => ?_, fun y => ?_, hker, fun n y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    exact ⟨reflect C Q w lam mu x, congrArg (toPair C Q D w lam mu) (h3 x)⟩
  · exact (congrArg (toPair C Q D w lam mu) (h2 y a)).trans
      ((Submodule.mkQ (Submodule.span (Block C Q w lam mu)
        (killed C Q D w lam mu : Set (Block C Q w lam mu)))).map_smul _ _)
  · refine sub_eq_zero.1 ((map_sub ψ _ _).symm.trans ((hker _).2 ?_))
    rw [mul_sub, ← mul_assoc, box_mul_self, sub_self]
    exact Submodule.zero_mem _
  · refine ⟨reflect C Q w lam mu y, ?_, rfl⟩
    rw [sub_neg_eq_add, sub_add_cancel]
    exact TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D)
      (fun i j => by simp only [form, CartanDatum.pairing, C.symm i j]) hy

omit [Fintype I] in
/-- The generator of `L_λ` is as low as that of the projective module of the divided-power
sequence `i^λ`, when all `d_i` are `1`. -/
theorem boxShift_eq_divShift (hd : ∀ i, C.d i = 1) : (boxShift C w lam : ℤ) =
    KLRAlgebra.divShift (extremalSequence C w fun j => (lam j : ℤ)) := by
  rw [boxShift, KLRAlgebra.divShift, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [Function.comp_apply, hd, one_mul, Nat.choose_two_right]

end Checks.PairModule
