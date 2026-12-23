import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Tactic.Abel

/-!
# Gradings of a group algebra and an elementary coprimality criterion

An additive functional `φ` on an abelian group `G` grades the group algebra `A[G]`. If `p` is
homogeneous and the highest component of `s` is a single monomial with invertible coefficient,
then `p` is coprime to `s` in the sense that `p ∣ s * r` gives `p ∣ r`. No factoriality of `A` is
needed. This is the coprimality used in the proof of the Laurent phenomenon.

* `AddMonoidAlgebra.SupportedLT`, `AddMonoidAlgebra.Homog`, `AddMonoidAlgebra.TopUnit`: the
  three conditions on the degrees of the terms.
* `AddMonoidAlgebra.dvd_of_dvd_mul_of_homog_of_topUnit`: the criterion.
-/

namespace AddMonoidAlgebra

variable {A : Type*} [CommRing A] {G : Type*} [AddCommGroup G] (φ : G →+ ℤ)

/-- All terms have degree smaller than `d`. -/
def SupportedLT (d : ℤ) (r : AddMonoidAlgebra A G) : Prop := ∀ g ∈ r.coeff.support, φ g < d

/-- All terms have the degree `d`. -/
def Homog (d : ℤ) (r : AddMonoidAlgebra A G) : Prop := ∀ g ∈ r.coeff.support, φ g = d

/-- The element is a monomial with invertible coefficient plus terms of smaller degree. -/
def TopUnit (s : AddMonoidAlgebra A G) : Prop :=
  ∃ (g : G) (u : Aˣ) (r : AddMonoidAlgebra A G), SupportedLT φ (φ g) r ∧ s = single g (u : A) + r

/-- The component of degree `d`. -/
noncomputable def degreePart (d : ℤ) (r : AddMonoidAlgebra A G) : AddMonoidAlgebra A G :=
  ofCoeff (r.coeff.filter fun g => φ g = d)

/-- A term of a product is a product of terms. -/
theorem exists_add_eq_of_mem_support_mul {r s : AddMonoidAlgebra A G} {g : G}
    (h : g ∈ (r * s).coeff.support) :
    ∃ a ∈ r.coeff.support, ∃ b ∈ s.coeff.support, a + b = g := by
  classical
  simpa [Finset.mem_add] using support_coeff_mul_subset r s h

/-- A monomial is homogeneous of its degree. -/
theorem homog_single (g : G) (a : A) : Homog φ (φ g) (single g a) := by
  classical
  intro g' hg'
  rw [coeff_single] at hg'
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]

/-- One is homogeneous of degree zero. -/
theorem homog_one : Homog φ 0 (1 : AddMonoidAlgebra A G) := by
  rw [one_def, ← φ.map_zero]
  exact homog_single φ 0 1

variable {φ}

/-- The sum of two homogeneous elements of the same degree is homogeneous. -/
theorem Homog.add {d : ℤ} {r s : AddMonoidAlgebra A G} (hr : Homog φ d r) (hs : Homog φ d s) :
    Homog φ d (r + s) := by
  classical
  intro g hg
  rw [coeff_add] at hg
  exact (Finset.mem_union.1 (Finsupp.support_add hg)).elim (hr g) (hs g)

/-- The product of homogeneous elements is homogeneous. -/
theorem Homog.mul {d e : ℤ} {r s : AddMonoidAlgebra A G} (hr : Homog φ d r) (hs : Homog φ e s) :
    Homog φ (d + e) (r * s) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_eq_of_mem_support_mul hg
  rw [φ.map_add, hr a ha, hs b hb]

/-- A power of a homogeneous element is homogeneous. -/
theorem Homog.pow {d : ℤ} {r : AddMonoidAlgebra A G} (hr : Homog φ d r) :
    ∀ n : ℕ, Homog φ (n * d) (r ^ n)
  | 0 => by simpa using homog_one φ
  | n + 1 => by
    rw [pow_succ, show ((n + 1 : ℕ) : ℤ) * d = n * d + d by push_cast; ring]
    exact (Homog.pow hr n).mul hr

/-- A homogeneous element has terms only below any larger degree. -/
theorem Homog.supportedLT {d e : ℤ} {r : AddMonoidAlgebra A G} (hr : Homog φ d r) (h : d < e) :
    SupportedLT φ e r := fun g hg => by rw [hr g hg]; exact h

/-- Bounds on the degree of two elements bound the degree of their sum. -/
theorem SupportedLT.add {d : ℤ} {r s : AddMonoidAlgebra A G} (hr : SupportedLT φ d r)
    (hs : SupportedLT φ d s) : SupportedLT φ d (r + s) := by
  classical
  intro g hg
  rw [coeff_add] at hg
  exact (Finset.mem_union.1 (Finsupp.support_add hg)).elim (hr g) (hs g)

/-- Zero has no terms. -/
theorem supportedLT_zero (d : ℤ) : SupportedLT φ d (0 : AddMonoidAlgebra A G) := by
  simp [SupportedLT]

/-- Bounds on the degree of two elements, one of them not strict, bound that of their product. -/
theorem SupportedLT.mul_of_le {d e : ℤ} {r s : AddMonoidAlgebra A G} (hr : SupportedLT φ d r)
    (hs : ∀ g ∈ s.coeff.support, φ g ≤ e) : SupportedLT φ (d + e) (r * s) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_eq_of_mem_support_mul hg
  rw [φ.map_add]
  exact add_lt_add_of_lt_of_le (hr a ha) (hs b hb)

/-- An element whose top component is a unit monomial has terms only up to that degree. -/
theorem SupportedLT.le_single_add {g : G} {u : A} {r : AddMonoidAlgebra A G}
    (hr : SupportedLT φ (φ g) r) : ∀ a ∈ (single g u + r).coeff.support, φ a ≤ φ g := by
  classical
  intro a ha
  rw [coeff_add] at ha
  exact (Finset.mem_union.1 (Finsupp.support_add ha)).elim
    (fun h => (homog_single φ g u a h).le) fun h => (hr a h).le

/-- A monomial with invertible coefficient is its own top component. -/
theorem topUnit_single (g : G) (u : Aˣ) : TopUnit φ (single g (u : A)) :=
  ⟨g, u, 0, supportedLT_zero _, by rw [add_zero]⟩

/-- Products of elements with unit top component have unit top component. -/
theorem TopUnit.mul {r s : AddMonoidAlgebra A G} (hr : TopUnit φ r) (hs : TopUnit φ s) :
    TopUnit φ (r * s) := by
  obtain ⟨g, u, r', hr', rfl⟩ := hr
  obtain ⟨h, v, s', hs', rfl⟩ := hs
  refine ⟨g + h, u * v, single g (u : A) * s' + r' * (single h (v : A) + s'),
    SupportedLT.add ?_ ?_, ?_⟩
  · rw [φ.map_add, add_comm (φ g), mul_comm]
    exact hs'.mul_of_le fun a ha => (homog_single φ g (u : A) a ha).le
  · rw [φ.map_add]
    exact hr'.mul_of_le hs'.le_single_add
  · rw [Units.val_mul, ← single_mul_single]
    ring

/-- Powers of an element with unit top component have unit top component. -/
theorem TopUnit.pow {r : AddMonoidAlgebra A G} (hr : TopUnit φ r) : ∀ n : ℕ, TopUnit φ (r ^ n)
  | 0 => by
    rw [pow_zero, one_def]
    exact topUnit_single 0 1
  | n + 1 => by
    rw [pow_succ]
    exact (TopUnit.pow hr n).mul hr

/-- The component of degree `d` of an element without terms of that degree is zero. -/
theorem degreePart_eq_zero {d : ℤ} {r : AddMonoidAlgebra A G}
    (h : ∀ g ∈ r.coeff.support, φ g ≠ d) : degreePart φ d r = 0 := by
  rw [degreePart, (Finsupp.filter_eq_zero_iff _ _).2 fun g hg =>
    Finsupp.notMem_support_iff.1 fun hg' => h g hg' hg]
  rfl

/-- The component of degree `d` of a homogeneous element of degree `d` is the element. -/
theorem Homog.degreePart_eq {d : ℤ} {r : AddMonoidAlgebra A G} (hr : Homog φ d r) :
    degreePart φ d r = r := by
  rw [degreePart, (Finsupp.filter_eq_self_iff _ _).2 fun g hg => hr g (Finsupp.mem_support_iff.2 hg)]

/-- The components are additive. -/
theorem degreePart_add (d : ℤ) (r s : AddMonoidAlgebra A G) :
    degreePart φ d (r + s) = degreePart φ d r + degreePart φ d s := by
  rw [degreePart, coeff_add, Finsupp.filter_add]
  rfl

/-- A component is homogeneous. -/
theorem homog_degreePart (d : ℤ) (r : AddMonoidAlgebra A G) : Homog φ d (degreePart φ d r) := by
  intro g hg
  simp only [degreePart, Finsupp.support_filter, Finset.mem_filter] at hg
  exact hg.2

/-- The rest of an element after one component has no terms of that degree. -/
theorem exists_eq_degreePart_add (d : ℤ) (r : AddMonoidAlgebra A G) :
    ∃ r', r = degreePart φ d r + r' ∧
      ∀ g ∈ r'.coeff.support, φ g ≠ d ∧ g ∈ r.coeff.support := by
  refine ⟨ofCoeff (r.coeff.filter fun g => ¬φ g = d), ?_, fun g hg => ?_⟩
  · rw [degreePart, ← ofCoeff_add, Finsupp.filter_add_filter_not]
  · simp only [Finsupp.support_filter, Finset.mem_filter] at hg
    exact ⟨hg.2, hg.1⟩

/-- The components of the product with a homogeneous element. -/
theorem Homog.degreePart_mul {a : ℤ} {p : AddMonoidAlgebra A G} (hp : Homog φ a p) (d : ℤ)
    (w : AddMonoidAlgebra A G) : degreePart φ (a + d) (p * w) = p * degreePart φ d w := by
  obtain ⟨w', hw, hw'⟩ := exists_eq_degreePart_add (φ := φ) d w
  conv_lhs => rw [hw, mul_add, degreePart_add, (hp.mul (homog_degreePart d w)).degreePart_eq]
  rw [degreePart_eq_zero (r := p * w') fun g hg => ?_, add_zero]
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_add_eq_of_mem_support_mul hg
  rw [φ.map_add, hp x hx]
  exact fun h => (hw' y hy).1 (by omega)

/-- **The coprimality criterion.** A homogeneous element that divides the product of an element
with unit top component and `r` divides `r`. -/
theorem dvd_of_dvd_mul_of_homog_of_topUnit {a : ℤ} {p s r : AddMonoidAlgebra A G}
    (hp : Homog φ a p) (hs : TopUnit φ s) (h : p ∣ s * r) : p ∣ r := by
  classical
  induction hn : r.coeff.support.card using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rcases r.coeff.support.eq_empty_or_nonempty with hr0 | hr0
    · have h0 : r = 0 := coeff_eq_zero.1 (Finsupp.support_eq_empty.1 hr0)
      exact h0 ▸ dvd_zero p
    obtain ⟨g₁, hg₁, hmax⟩ := r.coeff.support.exists_max_image φ hr0
    obtain ⟨r', hr, hr'⟩ := exists_eq_degreePart_add (φ := φ) (φ g₁) r
    obtain ⟨g, u, s', hs', hse⟩ := hs
    obtain ⟨w, hw⟩ := h
    have hmax' : ∀ b ∈ r'.coeff.support, φ b < φ g₁ := fun b hb =>
      lt_of_le_of_ne (hmax b (hr' b hb).2) (hr' b hb).1
    have key : degreePart φ (φ g + φ g₁) (s * r) =
        single g (u : A) * degreePart φ (φ g₁) r := by
      have e : s * r = single g (u : A) * r + s' * r := by rw [hse]; ring
      rw [e, degreePart_add, (homog_single φ g (u : A)).degreePart_mul,
        degreePart_eq_zero (r := s' * r), add_zero]
      intro b hb
      exact ((hs'.mul_of_le hmax) b hb).ne
    rw [hw, show φ g + φ g₁ = a + (φ g + φ g₁ - a) by ring, hp.degreePart_mul] at key
    have h1 : p ∣ degreePart φ (φ g₁) r :=
      ⟨single (-g) ((u⁻¹ : Aˣ) : A) * degreePart φ (φ g + φ g₁ - a) w, by
        rw [← mul_left_comm, key, ← mul_assoc, single_mul_single, neg_add_cancel, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, ← one_def, one_mul]⟩
    have h2 : p ∣ s * r' := by
      have e : s * r' = s * r - s * degreePart φ (φ g₁) r := by
        conv_rhs => arg 1; rw [hr]
        ring
      rw [e]
      exact dvd_sub ⟨w, hw⟩ (dvd_mul_of_dvd_right h1 s)
    have hlt : r'.coeff.support.card < n := by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun b hb => (hr' b hb).2) |>.2
        ⟨g₁, hg₁, fun hb => (hr' g₁ hb).1 rfl⟩)
    rw [hr]
    exact dvd_add h1 (ih _ hlt h2 rfl)

end AddMonoidAlgebra
