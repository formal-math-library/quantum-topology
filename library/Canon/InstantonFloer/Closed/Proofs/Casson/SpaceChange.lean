/-
Perturbations of two spaces with the same gradients.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.TimesHomotopy
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate

/-!
# Change of the space of perturbations

Two perturbations, of two spaces on one frame, with the same gradient at every connection have
the same Hessians, shifted or not.  First terms of two spaces whose data agree are such, so times
of given layers may be read in a space with more layers.

## Main results

* `FarTopology.InstantonClosed.gradient_firstTerms_eq_of_data`: first terms with the same data.
* `FarTopology.InstantonClosed.shiftedHessian_eq_of_gradient`: the operators.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- A functional has one gradient at most at a connection. -/
theorem eq_of_isGradient {f : Form M → ℝ} {A ν ν' : Form M} (h : IsGradient e f A ν)
    (h' : IsGradient e f A ν') : ν = ν' := by
  have hd : IsConnection (ν - ν') := fun a =>
    ⟨(h.1 a).1.sub (h'.1 a).1, fun x => by simp [(h.1 a).2 x, (h'.1 a).2 x]⟩
  have he := (h.2 _ hd fun _ => .of_compactSpace _).unique (h'.2 _ hd fun _ => .of_compactSpace _)
  have hs : formField e (ν - ν') hd = formField e ν h.1 - formField e ν' h'.1 :=
    toPair_injective <| by simp [toPair_formField]
  refine sub_eq_zero.1 (eq_zero_of_l2Inner_self_eq_zero (e := e) (fun a => (hd a).1.continuous) ?_)
  rw [← inner_formField_formField hd hd]
  nth_rw 1 [hs]
  rw [inner_sub_left, inner_formField_formField h.1 hd, inner_formField_formField h'.1 hd, he,
    sub_self]

variable {P Q : PerturbationFamily e} {π : P.Element} {π' : Q.Element}

omit [T2Space M] [CompactSpace M] in
/-- The gradient of first terms is the sum of the terms. -/
theorem gradient_firstTerms (P : PerturbationFamily e) {m : ℕ} (u : Fin m → ℝ) (A : Form M)
    (a : Fin 3) (x : M) :
    P.gradient (firstTerms P m u) A a x = ∑ j : Fin m, u j • P.grad j A a x := by
  rw [PerturbationFamily.gradient, tsum_eq_sum (s := Finset.range m) fun i hi => by
    rw [firstTerms_apply, dif_neg (by simpa using hi), zero_smul], Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [firstTerms_apply, dif_pos j.2]

omit [T2Space M] in
/-- **First terms in two spaces with the same first data** have the same gradient, the further
times being zero. -/
theorem gradient_firstTerms_eq_of_data {m k : ℕ} (hdata : ∀ i < m, P.data i = Q.data i)
    (u : Fin m → ℝ) {A : Form M} (hA : IsConnection A) :
    P.gradient (firstTerms P m u) A = Q.gradient (firstTerms Q (m + k) (Fin.append u 0)) A := by
  funext a x
  rw [gradient_firstTerms, gradient_firstTerms, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, Fin.val_castAdd]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := P.isGradient j A hA
  rw [hdata j j.2] at h
  rw [eq_of_isGradient h (Q.isGradient j A hA)]

variable (h : ∀ A : Form M, IsConnection A → P.gradient π A = Q.gradient π' A)
include h

omit [T2Space M] [CompactSpace M] in
/-- Equal gradients give the same Hessians on smooth pairs. -/
theorem hessian_eq_of_gradient {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) : hessian P π A u = hessian Q π' A u := by
  have hd : P.gradientDeriv π A u.2 = Q.gradientDeriv π' A u.2 := by
    funext a x
    simp only [PerturbationFamily.gradientDeriv]
    congr 1
    funext r
    rw [h (A + r • u.2) (hA.add (hu.2.2.smul r))]
  simp only [hessian, hd]

omit [T2Space M] [CompactSpace M] in
/-- **Equal gradients give the same shifted Hessians.** -/
theorem shiftedHessian_eq_of_gradient (δ : ℝ) {A : Form M} (hA : IsConnection A) :
    shiftedHessian P π δ A = shiftedHessian Q π' δ A := by
  simp only [shiftedHessian]
  congr 2
  ext p
  exact and_congr_right fun hp => by rw [hessian_eq_of_gradient h hA hp]

omit [T2Space M] [CompactSpace M] in
/-- Equal gradients give the same non-degenerate points. -/
theorem isNondegenerate_iff_of_gradient {A : Form M} (hA : IsConnection A) :
    IsNondegenerate P π A ↔ IsNondegenerate Q π' A :=
  forall_congr' fun u => forall_congr' fun hu => by rw [hessian_eq_of_gradient h hA hu]

end FarTopology.InstantonClosed

end
