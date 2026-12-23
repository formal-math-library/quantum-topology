/-
The Laplacian of an odd symplectic space against products.
-/
import Canon.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Laplacian of an odd symplectic space

The BV Laplacian is linear, passes a factor that does not depend on the residual fields with a
sign, and its commutator with the multiplication by the linear function `b (x, ·)` is the
derivative along `x`.  On this rest the changes of representatives and kernels of Gaussian
solutions of the master equation.

## Main results

* `BVBFV.IsOddSymplectic.sum_pairing_smul`, `BVBFV.IsOddSymplectic.sum_coord_smul_dualVector`.
* `BVBFV.laplacian_mul_of_insertion_eq_zero`
* `BVBFV.laplacian_pairingFunctional_mul`
-/

open Module

universe u w

noncomputable section

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

namespace IsOddSymplectic

/-- A vector is determined by its pairings with the conjugate degree. -/
theorem eq_zero_of_pairing (hb : IsOddSymplectic b) {g h : ℤ} (hgh : g + h = -1) {w : V h}
    (hw : ∀ v, b g h v w = 0) : w = 0 := by
  refine hb.2.2.2.2 h w fun g' v => ?_
  by_cases hg : g' = g
  · subst hg
    rw [← hb.2.2.2.1 g' h]
    exact hw v
  · rw [hb.2.2.1 h g' (by omega)]
    rfl

/-- Every linear form on `V g` is the pairing with a vector of the conjugate degree. -/
theorem exists_pairing_eq (hb : IsOddSymplectic b) {g h : ℤ} (hgh : g + h = -1)
    (φ : V g →ₗ[ℝ] ℝ) : ∃ w : V h, ∀ v, b g h v w = φ v := by
  have := hb.1 g
  have := hb.1 h
  have hi : ∀ g h : ℤ, g + h = -1 → Function.Injective (b g h).flip := fun g h hgh =>
    (injective_iff_map_eq_zero _).2 fun w hw =>
      hb.eq_zero_of_pairing hgh fun v => LinearMap.congr_fun hw v
  have h1 : finrank ℝ (V h) ≤ finrank ℝ (V g) := by
    simpa using LinearMap.finrank_le_finrank_of_injective (hi g h hgh)
  have h2 : finrank ℝ (V g) ≤ finrank ℝ (V h) := by
    simpa using LinearMap.finrank_le_finrank_of_injective (hi h g (by omega))
  have hs : Function.Surjective (b g h).flip := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; omega)).1 (hi g h hgh)
  obtain ⟨w, hw⟩ := hs φ
  exact ⟨w, fun v => LinearMap.congr_fun hw v⟩

/-- The dual vector represents its form. -/
theorem pairing_dualVector (hb : IsOddSymplectic b) (g : ℤ) (φ : V g →ₗ[ℝ] ℝ) (v : V g) :
    b g (-1 - g) v (dualVector b g φ) = φ v :=
  Classical.epsilon_spec (hb.exists_pairing_eq (h := -1 - g) (by ring) φ) v

/-- The dual vector is linear in the form: its values on a basis determine it. -/
theorem sum_coord_smul_dualVector (hb : IsOddSymplectic b) {g : ℤ} {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (V g)) (φ : V g →ₗ[ℝ] ℝ) :
    ∑ i, φ (e i) • dualVector b g (e.coord i) = dualVector b g φ := by
  refine sub_eq_zero.1 (hb.eq_zero_of_pairing (g := g) (by ring) fun v => ?_)
  simp only [map_sub, map_sum, map_smul, hb.pairing_dualVector, Basis.coord_apply, smul_eq_mul]
  rw [sub_eq_zero]
  conv_rhs => rw [← e.sum_repr v, map_sum]
  simp [mul_comm]

/-- A vector in a basis, by its pairings with the dual vectors. -/
theorem sum_pairing_smul (hb : IsOddSymplectic b) {g : ℤ} {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (V g)) (v : V g) :
    ∑ i, b g (-1 - g) v (dualVector b g (e.coord i)) • e i = v := by
  simp only [hb.pairing_dualVector, Basis.coord_apply]
  exact e.sum_repr v

/-- The dual vector of the pairing with a vector is that vector. -/
theorem leftPoint_dualVector_pairing (hb : IsOddSymplectic b) (B : GradedSpace.{u}) {g h : ℤ}
    (hgh : g + h = -1) (x : V h) :
    leftPoint B (dualVector b g (b h g x)) = leftPoint B x := by
  obtain rfl : h = -1 - g := by omega
  refine congrArg (leftPoint B) (sub_eq_zero.1 (hb.eq_zero_of_pairing (g := g) hgh fun v => ?_))
  rw [map_sub, hb.pairing_dualVector, hb.2.2.2.1 g (-1 - g) v x, sub_self]

end IsOddSymplectic

variable {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- The linear function `y ↦ b (x, y)` of the residual fields as a formal functional. -/
def pairingFunctional (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (B : GradedSpace.{u}) {g : ℤ} (x : V g) :
    List ((GradedSpace.ofDegrees V).prod B).Point → R
  | [⟨Sum.inl ⟨h⟩, v⟩] => algebraMap ℝ R (b g h x v)
  | _ => 0

/-- The values of the Laplacian, as finite sums. -/
theorem laplacian_apply (hb : IsOddSymplectic b) {s : Finset ℤ} (hs : hb.2.1.toFinset ⊆ s)
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    laplacian b f l = (2⁻¹ : ℝ) • ∑ g ∈ s, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
      f (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) ::
        leftPoint B (Basis.ofVectorSpace ℝ (V g) i) :: l) := by
  refine congrArg _ (finsum_eq_finsetSum_of_support_subset _ fun g hg => ?_)
  by_contra hgs
  refine hg ?_
  have : Subsingleton (V g) := not_nontrivial_iff_subsingleton.1 fun hn =>
    hgs (hs (hb.2.1.mem_toFinset.2 hn))
  have : IsEmpty (Basis.ofVectorSpaceIndex ℝ (V g)) :=
    ⟨fun i => (Basis.ofVectorSpace ℝ (V g)).ne_zero i (Subsingleton.elim _ _)⟩
  exact finsum_of_isEmpty _

/-- The Laplacian is additive. -/
theorem laplacian_add (hb : IsOddSymplectic b)
    (f f' : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    laplacian b (f + f') = laplacian b f + laplacian b f' := by
  funext l
  rw [Pi.add_apply, laplacian_apply hb subset_rfl, laplacian_apply hb subset_rfl,
    laplacian_apply hb subset_rfl, ← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  have := hb.1 g
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

/-- The Laplacian as a sum of second derivatives. -/
theorem laplacian_eq_sum (hb : IsOddSymplectic b) {s : Finset ℤ} (hs : hb.2.1.toFinset ⊆ s)
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    laplacian b f = (algebraMap ℝ R 2⁻¹) • ∑ g ∈ s,
      ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
        insertion (leftPoint B (Basis.ofVectorSpace ℝ (V g) i))
          (insertion (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) f) := by
  funext l
  rw [laplacian_apply hb hs, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Algebra.smul_def]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  have := hb.1 g
  rw [finsum_apply (Set.toFinite _)]
  rfl

/-- The Laplacian commutes with scalars. -/
theorem laplacian_smul (hb : IsOddSymplectic b) (c : R)
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    laplacian b (c • f) = c • laplacian b f := by
  rw [laplacian_eq_sum hb subset_rfl, laplacian_eq_sum hb subset_rfl, smul_comm c]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := hb.1 g
  rw [smul_finsum' c (Set.toFinite _)]
  rfl

omit [Algebra ℝ R] in
/-- The second derivative of a product along two vectors. -/
theorem insertion_insertion_mul {W : GradedSpace.{u}} (f g : List W.Point → R) (x y : W.Point) :
    insertion y (insertion x (mul f g)) =
      mul (insertion y (insertion x f)) g +
        mul (twist (W.degree y.1) (insertion x f)) (insertion y g) +
      (mul (insertion y (twist (W.degree x.1) f)) (insertion x g) +
        mul (twist (W.degree y.1) (twist (W.degree x.1) f)) (insertion y (insertion x g))) := by
  funext l
  simp only [insertion, Pi.add_apply]
  rw [mul_cons f g x, mul_cons, mul_cons]

omit [Algebra ℝ R] in
/-- The twist of zero. -/
theorem twist_apply_zero {W : GradedSpace.{u}} (a : ℤ) :
    twist a (0 : List W.Point → R) = 0 := by
  funext l; simp [twist]

/-- The product with a fixed left factor, as a linear map. -/
def mulLeftHom {W : GradedSpace.{u}} (f : List W.Point → R) :
    (List W.Point → R) →ₗ[R] (List W.Point → R) where
  toFun := mul f
  map_add' := mul_add' f
  map_smul' c g := mul_smul' c f g

omit [Algebra ℝ R] in
/-- The sign of a degree and its opposite. -/
theorem koszulSign_neg_one (m : ℤ) : koszulSign R (-1) m = koszulSign R 1 m := by
  rw [koszulSign, koszulSign, neg_one_mul, one_mul, Int.negOnePow_neg]

/-- **A factor which does not depend on the residual fields** passes the Laplacian with the sign
of its parity. -/
theorem laplacian_mul_of_insertion_eq_zero (hb : IsOddSymplectic b)
    {A : List ((GradedSpace.ofDegrees V).prod B).Point → R} {m : ℤ}
    (hA : ∀ a, twist a A = koszulSign R a m • A)
    (h0 : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) A = 0)
    (G : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    laplacian b (mul A G) = koszulSign R 1 m • mul A (laplacian b G) := by
  have hterm : ∀ g (v : V g) (w : V (-1 - g)),
      insertion (leftPoint B v) (insertion (leftPoint B w) (mul A G)) =
        koszulSign R 1 m •
          mulLeftHom A (insertion (leftPoint B v) (insertion (leftPoint B w) G)) := by
    intro g v w
    rw [insertion_insertion_mul, h0, insertion_twist, h0, twist_twist, hA,
      show insertion (leftPoint B v)
        (0 : List ((GradedSpace.ofDegrees V).prod B).Point → R) = 0 from rfl,
      twist_apply_zero, twist_apply_zero, smul_zero, zero_mul', zero_mul', zero_mul', zero_add,
      zero_add, smul_mul',
      show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B v).1 +
        ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B w).1 = -1 from
          show g + (-1 - g) = -1 by ring, koszulSign_neg_one, zero_add]
    rfl
  rw [laplacian_eq_sum hb subset_rfl, laplacian_eq_sum hb subset_rfl]
  show _ = koszulSign R 1 m • mulLeftHom A _
  rw [map_smul, map_sum, smul_comm, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := hb.1 g
  rw [map_finsum (mulLeftHom A) (Set.toFinite _), smul_finsum' (koszulSign R 1 m)
    (Set.toFinite _), finsum_congr fun i => hterm g _ _]

omit [Algebra ℝ R] in
/-- An even product of degrees gives no sign. -/
theorem koszulSign_of_even_mul {a c : ℤ} (h : Even (a * c)) : koszulSign R a c = 1 := by
  rw [koszulSign, Int.negOnePow_even _ h]
  simp

omit [Algebra ℝ R] in
/-- A twist does not change the constant function one. -/
theorem twist_one {W : GradedSpace.{u}} (a : ℤ) : twist a (one : List W.Point → R) = one := by
  funext l
  rcases l with _ | ⟨y, l⟩ <;> simp [twist, one, GradedSpace.listDegree]

/-- The derivative of a linear function of the residual fields is a constant. -/
theorem insertion_pairingFunctional {g h : ℤ} (x : V g) (v : V h) :
    insertion (leftPoint B v) (pairingFunctional (R := R) b B x) =
      algebraMap ℝ R (b g h x v) • one := by
  funext l
  rcases l with _ | ⟨y, l⟩ <;> simp [insertion, pairingFunctional, leftPoint, one]

/-- The linear function `b (x, ·)` has degree `-1 - g`. -/
theorem twist_pairingFunctional (hb : IsOddSymplectic b) {g : ℤ} (x : V g) (a : ℤ) :
    twist a (pairingFunctional (R := R) b B x) =
      koszulSign R a (-1 - g) • pairingFunctional (R := R) b B x := by
  refine twist_of_hasDegree (fun l hl => ?_) a
  rcases l with _ | ⟨⟨i, v⟩, _ | ⟨z, l⟩⟩
  · rfl
  · rcases i with i | i
    · obtain ⟨h⟩ : ULift.{u} ℤ := i
      have hh : g + h ≠ -1 := fun hc => hl (by
        show h + 0 = -1 - g
        omega)
      show algebraMap ℝ R (b g h x v) = 0
      rw [hb.2.2.1 g h hh]
      exact map_zero _
    · rfl
  · rcases i with i | i
    · obtain ⟨h⟩ : ULift.{u} ℤ := i
      rfl
    · rfl

/-- A formal functional is linear in an inserted residual vector. -/
theorem isLinearMap_insertion {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) (g : ℤ) :
    IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) G where
  map_add w w' := funext fun m => hG.1 [] m (Sum.inl ⟨g⟩) w w'
  map_smul a w := funext fun m => hG.2.1 [] m (Sum.inl ⟨g⟩) a w

/-- Linearity in an inserted residual vector on finite sums. -/
theorem insertion_leftPoint_sum {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    {g : ℤ} (hG : IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) G) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (v : ι → V g) :
    insertion (leftPoint B (∑ i ∈ s, c i • v i)) G =
      ∑ i ∈ s, algebraMap ℝ R (c i) • insertion (leftPoint B (v i)) G := by
  let L := hG.mk' _
  show L _ = ∑ i ∈ s, algebraMap ℝ R (c i) • L (v i)
  simp only [map_sum, map_smul, algebraMap_smul]

/-- **The commutator with a linear function**: `Δ (z G) = ∂ₓ G ± z ΔG` for `z = b (x, ·)`. -/
theorem laplacian_pairingFunctional_mul (hb : IsOddSymplectic b) {g₀ : ℤ} (x : V g₀)
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : ∀ g, IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) G) :
    laplacian b (mul (pairingFunctional b B x) G) =
      insertion (leftPoint B x) G +
        koszulSign R 1 (-1 - g₀) • mul (pairingFunctional b B x) (laplacian b G) := by
  classical
  set Z : List ((GradedSpace.ofDegrees V).prod B).Point → R := pairingFunctional b B x
  have hterm : ∀ g (v : V g) (w : V (-1 - g)),
      insertion (leftPoint B v) (insertion (leftPoint B w) (mul Z G)) =
        algebraMap ℝ R (b g₀ (-1 - g) x w) • insertion (leftPoint B v) G +
          algebraMap ℝ R (b g₀ g x v) • insertion (leftPoint B w) G +
        koszulSign R 1 (-1 - g₀) •
          mulLeftHom Z (insertion (leftPoint B v) (insertion (leftPoint B w) G)) := by
    intro g v w
    have hk : koszulSign R (-1 - g) g = 1 := by
      refine koszulSign_of_even_mul ?_
      rw [show (-1 - g) * g = -(g * (g + 1)) by ring]
      exact (Int.even_mul_succ_self g).neg
    have h11 : insertion (leftPoint B v) (insertion (leftPoint B w) Z) = 0 := by
      rw [insertion_pairingFunctional]
      funext m
      simp [insertion, one]
    have h12 : ∀ (a : ℤ) (c : R) (X : List ((GradedSpace.ofDegrees V).prod B).Point → R),
        mul (twist a (c • one)) X = c • X := fun a c X => by
      have : twist a (c • (one : List ((GradedSpace.ofDegrees V).prod B).Point → R)) = c • one := by
        funext m
        rcases m with _ | ⟨y, m⟩ <;> simp [twist, one, GradedSpace.listDegree]
      rw [this, smul_mul', one_mul']
    rw [insertion_insertion_mul, h11, zero_mul', zero_add, insertion_twist,
      insertion_pairingFunctional, insertion_pairingFunctional, h12, smul_mul', h12,
      show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B v).1 = g from rfl,
      show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B w).1 = -1 - g from rfl, hk,
      one_smul, twist_twist, twist_pairingFunctional hb, smul_mul',
      show g + (-1 - g) = -1 by ring, koszulSign_neg_one, ← add_assoc]
    rfl
  set s : Finset ℤ := insert g₀ (insert (-1 - g₀) hb.2.1.toFinset)
  have hs : hb.2.1.toFinset ⊆ s := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  rw [laplacian_eq_sum hb hs, laplacian_eq_sum hb hs]
  simp only [finsum_eq_sum_of_fintype, hterm, Finset.sum_add_distrib]
  have h1 : ∀ g, g ≠ g₀ → ∀ w : V (-1 - g), b g₀ (-1 - g) x w = 0 := fun g hg w => by
    rw [hb.2.2.1 g₀ (-1 - g) (by omega)]; rfl
  have h2 : ∀ g, g ≠ -1 - g₀ → ∀ v : V g, b g₀ g x v = 0 := fun g hg v => by
    rw [hb.2.2.1 g₀ g (by omega)]; rfl
  have hT1 : ∑ g ∈ s, ∑ i : Basis.ofVectorSpaceIndex ℝ (V g),
      algebraMap ℝ R (b g₀ (-1 - g) x (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) •
        insertion (leftPoint B (Basis.ofVectorSpace ℝ (V g) i)) G =
      insertion (leftPoint B x) G := by
    rw [Finset.sum_eq_single g₀]
    · rw [← insertion_leftPoint_sum (hG _), hb.sum_pairing_smul]
    · intro g _ hg
      simp [h1 g hg]
    · exact fun h => absurd (Finset.mem_insert_self _ _) h
  have hT2 : ∑ g ∈ s, ∑ i : Basis.ofVectorSpaceIndex ℝ (V g),
      algebraMap ℝ R (b g₀ g x (Basis.ofVectorSpace ℝ (V g) i)) •
        insertion (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) G =
      insertion (leftPoint B x) G := by
    rw [Finset.sum_eq_single (-1 - g₀)]
    · rw [← insertion_leftPoint_sum (hG _), hb.sum_coord_smul_dualVector,
        hb.leftPoint_dualVector_pairing B (by ring)]
    · intro g _ hg
      simp [h2 g hg]
    · exact fun h => absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h
  rw [hT1, hT2, ← two_smul R (insertion (leftPoint B x) G), smul_add, smul_smul,
    show algebraMap ℝ R 2⁻¹ * 2 = 1 by
      rw [show (2 : R) = algebraMap ℝ R 2 from (map_ofNat _ 2).symm, ← map_mul]
      norm_num, one_smul]
  show _ = _ + koszulSign R 1 (-1 - g₀) • mulLeftHom Z _
  rw [map_smul, map_sum, smul_comm (koszulSign R 1 (-1 - g₀))]
  simp only [map_sum, Finset.smul_sum]

end BVBFV
