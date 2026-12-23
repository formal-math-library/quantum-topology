/-
The graded bimodule of a polynomial ring with one action twisted by an automorphism is a Soergel
bimodule for the identity only.
-/
import Canon.Lemmas.Checks.Soergel.DoubledLetter

/-!
# Standard bimodules among the Soergel bimodules

For an automorphism `φ` of the graded polynomial ring `R` the standard bimodule `R_φ` is `R` with
the usual left action and with the right action through `φ`. It is free of rank one on either
side, and the Soergel bimodules are filtered by such bimodules, the `φ` being elements of the
Coxeter group. Yet `R_φ` itself is a Soergel bimodule only if `φ` is the identity: a map from `R_φ`
to a Bott-Samelson bimodule and back again has its values in the ideal of the roots.

## Main results

* `Checks.StandardBimodule.isSoergelComplex_standard_iff`.
-/

open scoped TensorProduct
open MvPolynomial Soergel BimoduleComplex Checks.DoubledLetter

noncomputable section

namespace Checks.StandardBimodule

variable {k : Type} [Field k] {n : ℕ}

/-- The standard bimodule `R_φ`: the polynomial ring with the usual grading and left action, on
which a polynomial `g` acts from the right as multiplication by `φ g`. -/
def standard (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hφ : IsDegreePreserving φ) : BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k
  xl i := LinearMap.mulLeft k (X i)
  xr i := LinearMap.mulLeft k (φ (X i))
  xl_comm i j := LinearMap.ext fun _ => mul_left_comm _ _ _
  xr_comm i j := LinearMap.ext fun _ => mul_left_comm _ _ _
  xl_xr_comm i j := LinearMap.ext fun _ => mul_left_comm _ _ _
  piece := (regular k n).piece
  isInternal := (regular k n).isInternal
  xl_mem := (regular k n).xl_mem
  xr_mem i a b m hm := by
    change m ∈ (if b = 0 then polyPiece k n a else ⊥) at hm
    change φ (X i) * m ∈ (if b = 0 then polyPiece k n (a + 2) else ⊥)
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      rw [mul_comm]
      exact mul_mem_polyPiece k n a 2 m _ hm (hφ 2 _ (X_mem_polyPiece k n i))
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  d := 0
  d_xl i := by simp
  d_xr i := by simp
  d_mem a b _ _ := Submodule.zero_mem _
  d_comp_d := by simp

/-- The elements of a standard bimodule as polynomials. -/
def toPoly (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hφ : IsDegreePreserving φ) : (standard φ hφ).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  LinearMap.id

/-- A map that commutes with the variables on the left commutes with all polynomials. -/
theorem map_lact {M N : BimoduleComplex k n} (f : M.carrier →ₗ[k] N.carrier)
    (hf : ∀ i m, f (M.xl i m) = N.xl i (f m)) (p : MvPolynomial (Fin n) k) (m : M.carrier) :
    f (lact M p m) = lact N p (f m) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a => rw [lact_C, lact_C, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp => rw [lact_mul_X, lact_mul_X, hp, hf]

/-- Polynomials act on a standard bimodule from the left by multiplication. -/
theorem toPoly_lact (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hφ : IsDegreePreserving φ) (p : MvPolynomial (Fin n) k) (m : (standard φ hφ).carrier) :
    toPoly φ hφ (lact (standard φ hφ) p m) = p * toPoly φ hφ m := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a => rw [lact_C, map_smul, C_mul']
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_mul]
  | mul_X p i hp =>
    rw [lact_mul_X, hp, mul_assoc]
    rfl

/-- Polynomials act on a tensor product through its first factor. -/
theorem lact_tmul (M N : BimoduleComplex k n) (p : MvPolynomial (Fin n) k) (m : M.carrier)
    (m' : N.carrier) : lact (M.tensor N) p (tmul M N m m') = tmul M N (lact M p m) m' := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a => rw [lact_C, lact_C, smul_tmul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_tmul]
  | mul_X p i hp => rw [lact_mul_X, lact_mul_X, tensor_xl_tmul, hp]

variable {B : Type*} {W : CoxeterMatrix B} (P : W.Realization k (Fin n → k))

/-- The reflection in the first factor of `B_s = R ⊗ R`. -/
def reflectFst (s : B) :
    (reflectionBimodule k P s).carrier →ₗ[k] (reflectionBimodule k P s).carrier :=
  lift P s (pure P s ∘ₗ (rootReflection k P s).toLinearMap) fun c hc f g => by
    change pure P s (rootReflection k P s (c * f)) g = pure P s (rootReflection k P s f) (c * g)
    rw [map_mul, mem_fixedPoly.1 hc, pure_mul hc]

/-- The reflection in the first factor on pure tensors. -/
theorem reflectFst_pure (s : B) (f g : MvPolynomial (Fin n) k) :
    reflectFst P s (pure P s f g) = pure P s (rootReflection k P s f) g :=
  rfl

/-- The reflection in the first factor commutes with the right action. -/
theorem reflectFst_xr (s : B) (i : Fin n) (t : (reflectionBimodule k P s).carrier) :
    reflectFst P s ((reflectionBimodule k P s).xr i t) =
      (reflectionBimodule k P s).xr i (reflectFst P s t) := by
  induction t using pure_induction with
  | pure f g => rw [xr_pure, reflectFst_pure, reflectFst_pure, xr_pure]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (N : BimoduleComplex k n)

/-- The reflection in the first factor of `B_s ⊗ N = R ⊗ N`. -/
def reflect (s : B) : ((reflectionBimodule k P s).tensor N).carrier →ₗ[k]
    ((reflectionBimodule k P s).tensor N).carrier :=
  tensorMap (reflectFst P s) LinearMap.id (reflectFst_xr P s) fun _ _ => rfl

/-- The reflection in the first factor is linear along the reflection of polynomials. -/
theorem reflect_lact (s : B) (p : MvPolynomial (Fin n) k)
    (t : ((reflectionBimodule k P s).tensor N).carrier) :
    reflect P N s (lact _ p t) = lact _ (rootReflection k P s p) (reflect P N s t) := by
  induction t using tensor_induction with
  | tmul m m' =>
    rw [lact_tmul, reflect, tensorMap_tmul, tensorMap_tmul, lact_tmul]
    congr 1
    induction m using pure_induction with
    | pure f g => rw [lact_pure, reflectFst_pure, reflectFst_pure, lact_pure, map_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The reflection in the first factor commutes with the right action. -/
theorem reflect_xr (s : B) (i : Fin n) (t : ((reflectionBimodule k P s).tensor N).carrier) :
    reflect P N s (((reflectionBimodule k P s).tensor N).xr i t) =
      ((reflectionBimodule k P s).tensor N).xr i (reflect P N s t) := by
  induction t using tensor_induction with
  | tmul m m' => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An element of `B_s ⊗ N` and its reflection differ by a multiple of the root. -/
theorem exists_sub_reflect (s : B) (t : ((reflectionBimodule k P s).tensor N).carrier) :
    ∃ u, t - reflect P N s t = lact _ (rootPoly k P s) u := by
  induction t using tensor_induction with
  | tmul m m' =>
    induction m using pure_induction with
    | pure f g =>
      obtain ⟨h, hh⟩ := rootPoly_dvd P s f
      refine ⟨tmul _ _ (pure P s h g) m', ?_⟩
      rw [lact_tmul, lact_pure, ← hh, reflect, tensorMap_tmul, reflectFst_pure, LinearMap.id_apply,
        ← sub_tmul, map_sub, LinearMap.sub_apply]
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add (lact _ _), ← hu, ← hv, add_tmul, map_add]; abel⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add (lact _ _), ← hu, ← hv, map_add]; abel⟩

variable {N}

/-- Bimodule maps from `R_φ` to `B_s ⊗ N` and back again compose to a map with values in the ideal
of the root of `s`. -/
theorem exists_toPoly_eq_rootPoly_mul [CharZero k]
    {φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k} {hφ : IsDegreePreserving φ}
    (hs : Function.Surjective φ) (s : B)
    {ι : (standard φ hφ).carrier →ₗ[k] ((reflectionBimodule k P s).tensor N).carrier}
    {π : ((reflectionBimodule k P s).tensor N).carrier →ₗ[k] (standard φ hφ).carrier}
    (hιl : ∀ i m, ι ((standard φ hφ).xl i m) = ((reflectionBimodule k P s).tensor N).xl i (ι m))
    (hιr : ∀ i m, ι ((standard φ hφ).xr i m) = ((reflectionBimodule k P s).tensor N).xr i (ι m))
    (hπl : ∀ i m, π (((reflectionBimodule k P s).tensor N).xl i m) = (standard φ hφ).xl i (π m))
    (hπr : ∀ i m, π (((reflectionBimodule k P s).tensor N).xr i m) = (standard φ hφ).xr i (π m))
    (m : (standard φ hφ).carrier) :
    ∃ g, toPoly φ hφ (π (ι m)) = rootPoly k P s * g := by
  have hxr : ∀ i (m : (standard φ hφ).carrier),
      toPoly φ hφ ((standard φ hφ).xr i m) = φ (X i) * toPoly φ hφ m := fun i m => rfl
  have hxr' : ∀ i (m : (standard φ hφ).carrier),
      (standard φ hφ).xr i m = lact (standard φ hφ) (φ (X i)) m := fun i m =>
    (toPoly_lact φ hφ (φ (X i)) m).symm
  have hz : toPoly φ hφ (π (reflect P N s (ι m))) = 0 := by
    by_contra hne
    have hfix : (rootReflection k P s).comp φ = φ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      have h := congrArg (fun t => toPoly φ hφ (π t)) (reflect_xr P N s i (ι m))
      rw [← hιr, hxr', map_lact ι hιl, reflect_lact, map_lact π hπl, toPoly_lact, hπr, hxr] at h
      exact mul_right_cancel₀ hne h
    obtain ⟨f, hf⟩ := hs (rootPoly k P s)
    have h := DFunLike.congr_fun hfix f
    rw [AlgHom.comp_apply, hf, rootReflection_rootPoly] at h
    exact rootPoly_ne_zero P s (self_eq_neg.1 h.symm)
  obtain ⟨u, hu⟩ := exists_sub_reflect P N s (ι m)
  refine ⟨toPoly φ hφ (π u), ?_⟩
  rw [← toPoly_lact, ← map_lact π hπl, ← hu, map_sub, map_sub, hz, sub_zero]

/-- For an automorphism `φ` other than the identity, bimodule maps from `R_φ` to a Bott-Samelson
bimodule and back again compose to a map whose values have no constant term. -/
theorem constantCoeff_toPoly_eq_zero [CharZero k]
    {φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k} {hφ : IsDegreePreserving φ}
    (hs : Function.Surjective φ) (hne : φ ≠ AlgHom.id k (MvPolynomial (Fin n) k)) (w : List B)
    {ι : (standard φ hφ).carrier →ₗ[k] (cartanBottSamelson k P w).carrier}
    {π : (cartanBottSamelson k P w).carrier →ₗ[k] (standard φ hφ).carrier}
    (hιl : ∀ i m, ι ((standard φ hφ).xl i m) = (cartanBottSamelson k P w).xl i (ι m))
    (hιr : ∀ i m, ι ((standard φ hφ).xr i m) = (cartanBottSamelson k P w).xr i (ι m))
    (hπl : ∀ i m, π ((cartanBottSamelson k P w).xl i m) = (standard φ hφ).xl i (π m))
    (hπr : ∀ i m, π ((cartanBottSamelson k P w).xr i m) = (standard φ hφ).xr i (π m))
    (m : (standard φ hφ).carrier) : constantCoeff (toPoly φ hφ (π (ι m))) = 0 := by
  cases w with
  | nil =>
    suffices h : toPoly φ hφ (π (ι m)) = 0 by rw [h, map_zero]
    by_contra h0
    refine hne (MvPolynomial.algHom_ext fun i => ?_)
    have h := congrArg (fun t => toPoly φ hφ (π t)) (hιr i m)
    have hx : (cartanBottSamelson k P []).xr i (ι m) = (cartanBottSamelson k P []).xl i (ι m) := rfl
    have hxr : (standard φ hφ).xr i m = lact (standard φ hφ) (φ (X i)) m :=
      (toPoly_lact φ hφ (φ (X i)) m).symm
    rw [hx, hxr, map_lact ι hιl, map_lact π hπl, toPoly_lact, hπl] at h
    exact mul_right_cancel₀ h0 h
  | cons s w =>
    obtain ⟨g, hg⟩ := exists_toPoly_eq_rootPoly_mul P hs s hιl hιr hπl hπr m
    refine (congrArg constantCoeff hg).trans ?_
    rw [map_mul, show constantCoeff (rootPoly k P s) = 0 by simp [rootPoly], zero_mul]

/-- The standard bimodule `R_φ` of an automorphism `φ` is a Soergel bimodule, as a complex in
degree zero, for the identity only. -/
theorem isSoergelComplex_standard_iff [CharZero k]
    {φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k} (hφ : IsDegreePreserving φ)
    (hs : Function.Surjective φ) :
    IsSoergelComplex k P (standard φ hφ) ↔ φ = AlgHom.id k (MvPolynomial (Fin n) k) := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hne
    obtain ⟨r, w, m, ι, π, hι, hπ, h⟩ := h 0
    obtain ⟨u, hu, hu1⟩ : ∃ u ∈ (standard φ hφ).piece 0 0, toPoly φ hφ u = 1 :=
      ⟨(1 : MvPolynomial (Fin n) k), one_mem_polyPiece k n, rfl⟩
    have h0 : ∀ t, constantCoeff (toPoly φ hφ (π t (ι t u))) = 0 := fun t =>
      constantCoeff_toPoly_eq_zero P hs hne (w t) (fun i => LinearMap.congr_fun ((hι t).1 i))
        (fun i => LinearMap.congr_fun ((hι t).2.1 i)) (fun i => LinearMap.congr_fun ((hπ t).1 i))
        (fun i => LinearMap.congr_fun ((hπ t).2.1 i)) u
    have h1 := congrArg (fun t => constantCoeff (toPoly φ hφ t)) (h 0 u hu)
    simp only [map_sum, h0, hu1, Finset.sum_const_zero, map_one] at h1
    exact zero_ne_one h1
  · rintro rfl
    have hb : ∀ a b : ℤ, b ≠ 0 → (standard _ hφ).piece a b = ⊥ := fun a b hb => if_neg hb
    refine ⟨⟨0, fun a b h => hb a b fun h0 => by simp [h0] at h⟩, fun b => ?_⟩
    rcases eq_or_ne b 0 with rfl | hb'
    · refine ⟨1, fun _ => [], fun _ => 0, fun _ => LinearMap.id, fun _ => LinearMap.id,
        fun _ => ⟨fun _ => rfl, fun _ => rfl, fun a b x hx => ?_⟩,
        fun _ => ⟨fun _ => rfl, fun _ => rfl, fun a b x hx => ?_⟩, fun a x _ => ?_⟩
      · change x ∈ (regular k n).piece (a - 0) (b + 0 - 0)
        rw [sub_zero, sub_zero, add_zero]
        exact hx
      · change x ∈ (regular k n).piece (a - 0) (b - 0) at hx
        change x ∈ (regular k n).piece a (b + 0)
        rw [sub_zero, sub_zero] at hx
        rw [add_zero]
        exact hx
      · rw [Fin.sum_univ_one]
        rfl
    · refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
        fun t => t.elim0, fun a x hx => ?_⟩
      rw [hb a b hb', Submodule.mem_bot] at hx
      rw [hx, Finset.univ_eq_empty, Finset.sum_empty]

end Checks.StandardBimodule
