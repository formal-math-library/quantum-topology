/-
Comparing two forms on surgery presentations through the values of closed braids.
-/
import Canon.Bridge.Proofs.HenningsSmall.BraidValue
import Canon.Bridge.Proofs.HenningsSmall.Invariance
import Canon.Lemmas.Inertia.DetSign
import Canon.Lemmas.Inertia.Nondegenerate

/-!
# The Hennings value as a multiple of the value of another form

Let `λ` be a left integral and `ω` a second ad-invariant form on a ribbon Hopf algebra, with
`λ(v⁻¹) = c ω(v⁻¹)` and `λ(v) = -c ω(v)`.  If on every closed braid with linking matrix `B` on `n`
components the value of `λ` is `c ^ n det B` times the value of `ω`, then the normalised value of
`λ` on a presentation of a 3-manifold `M` is `|H₁(M; ℤ)|` times that of `ω` when the homology is
finite and `0` otherwise, and both values depend on `M` alone.

## Main definitions

* `Hennings.IsDetMultiple`: the hypothesis on closed braids.
* `Hennings.IsPresentedDetMultiple`: the same identity on the presentations of one manifold.

## Main results

* `Hennings.IsPresentedDetMultiple.exists_values`: the case of finite homology.
* `Hennings.IsPresentedDetMultiple.isBottomTangleInvariant_iff_zero`: the case of infinite homology.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Diagram.Sliced Canon.BraidBeads Canon.BraidGroup Canon.BraidWord

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- On every closed braid word, labelled by its components, with linking matrix `B` on `n`
components, the bead value of `lam` is `c ^ n det B` times that of `om`. -/
def IsDetMultiple (hv : Hopf.IsRibbonElement k R v) (lam om : A →ₗ[k] k) (c : k) : Prop :=
  ∀ (n m : ℕ) (b : Canon.BraidWord (m + 1)) (l : Fin (m + 1) → Fin n)
    (B : Matrix (Fin n) (Fin n) ℤ), Function.Surjective l →
    (∀ p q, l p = l q ↔ (toPerm (ofWord b)).SameCycle p q) → B.IsSymm →
    (∀ {κ : Type} {G : κ → κ → ℤ}, (∀ x y, G x y = G y x) → ∀ u : Fin n → κ,
      crossingLabelSum G b (u ∘ l) = ∑ i, ∑ j, B i j * G (u i) (u j)) →
    closedWordValue hv.toOther (lam ∘ₗ LinearMap.mulLeft k
        (HopfAlgebra.antipode k (Canon.balancedElement hv.toOther))) b =
      c ^ n * (B.det : k) * closedWordValue hv.toOther (om ∘ₗ LinearMap.mulLeft k
        (HopfAlgebra.antipode k (Canon.balancedElement hv.toOther))) b

/-- On every presentation of `M` the evaluation by `lam` is `c ^ n det B` times that by `om`. -/
def IsPresentedDetMultiple (R : A ⊗[k] A) (v : A) (lam om : A →ₗ[k] k) (c : k) (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) : Prop :=
  ∀ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ), IsPresentation w f M o →
    Hopf.piTensorForm k (fun _ : Fin n => lam)
        (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
          Hopf.universalInvariant k R v w n) =
      c ^ n * ((bottomLinkingMatrix w n + Matrix.diagonal f).det : k) *
        Hopf.piTensorForm k (fun _ : Fin n => om)
          (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
            Hopf.universalInvariant k R v w n)

variable {hv : Hopf.IsRibbonElement k R v} {lam om : A →ₗ[k] k} {c : k}
  {w : List (List Diagram.Elementary)} {n : ℕ} {f : Fin n → ℤ}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  [ConnectedSpace M] in
/-- The matrix of a presentation is symmetric. -/
theorem IsPresentation.isSymm (h : IsPresentation w f M o) :
    (bottomLinkingMatrix w n + Matrix.diagonal f).IsSymm := by
  obtain ⟨-, K, hK, -⟩ := h
  obtain ⟨L, F, e, -, -, -, -, hlk⟩ := hK.exists_framedClosure f
  exact hlk ▸ F.isSymm_linkingMatrix.submatrix e

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  [ConnectedSpace M] in
/-- On the tangle of a presentation the evaluation by `lam` is `c ^ n det B` times that by
`om`. -/
theorem IsDetMultiple.piTensorForm_eq (hid : IsDetMultiple hv lam om c)
    (hlam : Hopf.IsAdInvariant k lam) (hom : Hopf.IsAdInvariant k om)
    (h : IsPresentation w f M o) :
    Hopf.piTensorForm k (fun _ : Fin n => lam)
        (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
          Hopf.universalInvariant k R v w n) =
      c ^ n * ((bottomLinkingMatrix w n + Matrix.diagonal f).det : k) *
        Hopf.piTensorForm k (fun _ : Fin n => om)
          (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
            Hopf.universalInvariant k R v w n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun _ : Fin 0 => lam) = fun _ => om from funext fun i => i.elim0,
      Matrix.det_fin_zero, pow_zero, Int.cast_one, mul_one, one_mul]
  have : NeZero n := ⟨hn.ne'⟩
  have hsym := h.isSymm
  obtain ⟨-, K, hK, -⟩ := h
  obtain ⟨m, b, l, s, hl, hcyc, hsum, hval⟩ := exists_braidWord_of_isClosureLink hK f
  set B := bottomLinkingMatrix w n + Matrix.diagonal f
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i => (s i : ℤ)
  have hij : ∀ i j, (D * B * D) i j = (s i : ℤ) * s j * B i j := fun i j => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hdet : (D * B * D).det = B.det := by
    have hsq : D.det * D.det = 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hsq, one_mul]
  have hsymD : (D * B * D).IsSymm := Matrix.IsSymm.ext fun i j => by
    rw [hij, hij, hsym.apply i j]
    ring
  rw [hval hv hlam, hval hv hom, hid n m b l (D * B * D) hl hcyc hsymD
    (fun hG u => by rw [hsum hG u]; simp only [hij]), hdet]

omit [SecondCountableTopology M] in
/-- With finite first homology the normalised value of `lam` is the order of the homology times
that of `om`. -/
theorem IsPresentedDetMultiple.surgeryValue_eq_card_mul
    (hid : IsPresentedDetMultiple R v lam om c M o) (hc : c ≠ 0)
    (hpos : lam (Ring.inverse v) = c * om (Ring.inverse v)) (hneg : lam v = -c * om v)
    (h : IsPresentation w f M o)
    [Finite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M))] :
    surgeryValue k R v lam w f =
      Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) *
        surgeryValue k R v om w f := by
  obtain ⟨h0, hcard⟩ := h.card_homology
  have hn := Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero h.isSymm h0
  rw [Fintype.card_fin] at hn
  simp only [surgeryValue, hid _ _ _ h, hcard, hpos, hneg,
    Ring.inverse_eq_inv', mul_pow, mul_inv]
  generalize Hopf.piTensorForm k (fun _ : Fin n => om) _ = x
  set B := bottomLinkingMatrix w n + Matrix.diagonal f with hB
  set p := (B.map (Int.cast : ℤ → ℝ)).posInertia
  set q := (B.map (Int.cast : ℤ → ℝ)).negInertia with hq
  have hd : (B.det : k) = (-1) ^ q * (B.det.natAbs : k) := by
    have hsgn := Matrix.det_eq_neg_one_pow_negInertia_mul_natAbs h.isSymm
    rw [← hB, ← hq] at hsgn
    simpa using congrArg (Int.cast : ℤ → k) hsgn
  have hsq : ((-1 : k) ^ q)⁻¹ * (-1) ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero _ (by simp))
  rw [hd, show c ^ n = c ^ p * c ^ q by rw [← pow_add, hn], neg_pow c q, mul_inv]
  have hcp : (c ^ p)⁻¹ * c ^ p = 1 := inv_mul_cancel₀ (pow_ne_zero _ hc)
  have hcq : (c ^ q)⁻¹ * c ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero _ hc)
  linear_combination (((-1 : k) ^ q)⁻¹ * (-1) ^ q * ((c ^ q)⁻¹ * c ^ q) * B.det.natAbs *
      (om (Ring.inverse v) ^ p)⁻¹ * (om v ^ q)⁻¹ * x) * hcp +
    (((-1 : k) ^ q)⁻¹ * (-1) ^ q * B.det.natAbs *
      (om (Ring.inverse v) ^ p)⁻¹ * (om v ^ q)⁻¹ * x) * hcq +
    ((B.det.natAbs : k) * (om (Ring.inverse v) ^ p)⁻¹ * (om v ^ q)⁻¹ * x) * hsq

omit [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [SecondCountableTopology M]
  [ConnectedSpace M] in
/-- With a singular matrix the value of `lam` on a presentation is zero. -/
theorem IsPresentedDetMultiple.surgeryValue_eq_zero
    (hid : IsPresentedDetMultiple R v lam om c M o)
    (h : IsPresentation w f M o) (h0 : (bottomLinkingMatrix w n + Matrix.diagonal f).det = 0) :
    surgeryValue k R v lam w f = 0 := by
  simp [surgeryValue, hid _ _ _ h, h0]

/-- On a manifold with finite first homology the Hennings invariant and the normalised value of
`om` have one value each, and the first is the order of the homology times the second. -/
theorem IsPresentedDetMultiple.exists_values [CharZero k] [Module.Finite k A]
    (hid : IsPresentedDetMultiple R v lam om c M o) (hlam : Hopf.IsAdInvariant k lam)
    (hv : Hopf.IsRibbonElement k R v) (hint : Hopf.IsLeftIntegralOn k lam) (hc : c ≠ 0)
    (hom1 : om v ≠ 0) (hom2 : om (Ring.inverse v) ≠ 0)
    (hpos : lam (Ring.inverse v) = c * om (Ring.inverse v)) (hneg : lam v = -c * om v)
    [Finite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M))] :
    ∃ ψ τ : k, (∀ z, IsBottomTangleInvariant k R v lam M o z ↔ z = ψ) ∧
      (∀ z, (∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ),
        IsPresentation w f M o ∧ surgeryValue k R v om w f = z) ↔ z = τ) ∧
      ψ = Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) * τ := by
  obtain ⟨n, w, f, h⟩ := exists_isPresentation M o
  have hv0 : lam v ≠ 0 := by rw [hneg]; exact mul_ne_zero (neg_ne_zero.2 hc) hom1
  have hu0 : lam (Ring.inverse v) ≠ 0 := by rw [hpos]; exact mul_ne_zero hc hom2
  have hiff := isBottomTangleInvariant_iff_of_closed hv hlam hint hv0 hu0 h
  refine ⟨_, surgeryValue k R v om w f, hiff, fun z => ⟨?_, fun hz => ⟨n, w, f, h, hz.symm⟩⟩,
    hid.surgeryValue_eq_card_mul hc hpos hneg h⟩
  rintro ⟨n', w', f', h', rfl⟩
  have he := (hiff _).1 ⟨⟨hv, hlam, hint, hv0.isUnit, hu0.isUnit⟩, n', w', f', h', rfl⟩
  rw [hid.surgeryValue_eq_card_mul hc hpos hneg h',
    hid.surgeryValue_eq_card_mul hc hpos hneg h] at he
  have hcard : (Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact mul_left_cancel₀ hcard he

/-- On a manifold with infinite first homology the Hennings invariant is zero. -/
theorem IsPresentedDetMultiple.isBottomTangleInvariant_iff_zero [Module.Finite k A]
    (hid : IsPresentedDetMultiple R v lam om c M o) (hlam : Hopf.IsAdInvariant k lam)
    (hv : Hopf.IsRibbonElement k R v) (hint : Hopf.IsLeftIntegralOn k lam)
    (hv0 : lam v ≠ 0) (hu0 : lam (Ring.inverse v) ≠ 0)
    [Infinite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M))] (z : k) :
    IsBottomTangleInvariant k R v lam M o z ↔ z = 0 := by
  obtain ⟨n, w, f, h⟩ := exists_isPresentation M o
  rw [isBottomTangleInvariant_iff_of_closed hv hlam hint hv0 hu0 h,
    hid.surgeryValue_eq_zero h h.det_eq_zero_of_infinite]

end Hennings

end
