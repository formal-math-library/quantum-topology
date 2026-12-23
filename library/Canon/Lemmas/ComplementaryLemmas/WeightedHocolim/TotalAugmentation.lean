import Canon.Lemmas.FieldTheoryResults.BlobGluing.ExactRows
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Augmented total complexes

Let `K` be a bicomplex in two degrees `(p, q)` of natural numbers. A map from its part of first
degree `0` to a complex `Y` that vanishes on the boundaries from first degree `1` gives a map from
the total complex of `K` to `Y`. If it resolves `Y` in every second degree `q`, then this map is a
quasi-isomorphism.

## Main definitions

* `ComplementaryLemmas.totalAugmentation`: the map from the total complex.

## Main results

* `ComplementaryLemmas.quasiIso_totalAugmentation`
* `ComplementaryLemmas.quasiIso_totalAugmentation_of_homotopyEquiv`
-/

open CategoryTheory Limits HomologicalComplex₂ FieldTheoryResults.BlobGluing

universe v u

noncomputable section

namespace ComplementaryLemmas

section Augmentation

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)] {Y : ChainComplex C ℕ} (e : K.X 0 ⟶ Y) (he : K.d 1 0 ≫ e = 0)

/-- The components of the map from the total complex. -/
def totalAugmentationComponent : ∀ p q n : ℕ, p + q = n → ((K.X p).X q ⟶ Y.X n)
  | 0, q, n, h => e.f q ≫ eqToHom (congrArg Y.X (by omega))
  | _ + 1, _, _, _ => 0

/-- The map from the total complex to `Y`, which is zero in positive first degrees. -/
def totalAugmentation : K.total (ComplexShape.down ℕ) ⟶ Y where
  f n := K.totalDesc (c₁₂ := ComplexShape.down ℕ) fun p q h =>
    totalAugmentationComponent K e p q n h
  comm' := by
    rintro _ n rfl
    refine total.hom_ext _ fun p q h => ?_
    change p + q = n + 1 at h
    have he' : (K.d 1 0).f q ≫ e.f q = 0 := by rw [← HomologicalComplex.comp_f, he]; rfl
    rw [total_d, ι_totalDesc_assoc, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc,
      ι_D₂_assoc]
    match p, h with
    | 0, h =>
      obtain rfl : q = n + 1 := by omega
      rw [K.d₁_eq_zero _ _ _ _ (by simp), zero_comp, zero_add,
        K.d₂_eq (ComplexShape.down ℕ) 0 (i₂' := n) (by simp) n (zero_add n)]
      simp [totalAugmentationComponent]
    | 1, h =>
      obtain rfl : q = n := by omega
      rw [K.d₁_eq (ComplexShape.down ℕ) (i₁' := 0) (by simp) q q (zero_add q)]
      rcases q with _ | q
      · rw [K.d₂_eq_zero _ _ _ _ (by simp)]
        simp [totalAugmentationComponent, he']
      · rw [K.d₂_eq (ComplexShape.down ℕ) 1 (i₂' := q) (by simp) (q + 1) (add_comm 1 q)]
        simp [totalAugmentationComponent, he']
    | p + 2, h =>
      rw [K.d₁_eq (ComplexShape.down ℕ) (i₁' := p + 1) (by simp) q n (by show p + 1 + q = n; omega)]
      rcases q with _ | q
      · rw [K.d₂_eq_zero _ _ _ _ (by simp)]
        simp [totalAugmentationComponent]
      · rw [K.d₂_eq (ComplexShape.down ℕ) (p + 2) (i₂' := q) (by simp) n
          (by show p + 2 + q = n; omega)]
        simp [totalAugmentationComponent]

/-- In first degree `0` the map of the total complex is the given one. -/
theorem ιTotal_zero_totalAugmentation (q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫ (totalAugmentation K e he).f q = e.f q :=
  (K.ι_totalDesc (c₁₂ := ComplexShape.down ℕ)
    (fun p q' h => totalAugmentationComponent K e p q' q h) 0 q (zero_add q)).trans
      (Category.comp_id _)

/-- In positive first degrees the map of the total complex vanishes. -/
theorem ιTotal_succ_totalAugmentation (p q n : ℕ) (h : p + 1 + q = n) :
    K.ιTotal (ComplexShape.down ℕ) (p + 1) q n h ≫ (totalAugmentation K e he).f n = 0 :=
  K.ι_totalDesc (c₁₂ := ComplexShape.down ℕ)
    (fun p q h => totalAugmentationComponent K e p q n h) (p + 1) q h

end Augmentation

/-- Exchanging the two degrees of a bicomplex multiplies bidegree `(p, q)` by `(-1) ^ (p * q)`. -/
local instance : TotalComplexShapeSymmetry (.down ℕ) (.down ℕ) (.down ℕ) where
  symm p q := add_comm q p
  σ p q := (-1) ^ (p * q)
  σ_ε₁ {p p'} h q := by
    obtain rfl : p' + 1 = p := h
    change (-1 : ℤˣ) ^ ((p' + 1) * q) * 1 = (-1) ^ q * (-1) ^ (p' * q)
    rw [mul_one, add_one_mul, pow_add, mul_comm]
  σ_ε₂ p {q q'} h := by
    obtain rfl : q' + 1 = q := h
    change (-1 : ℤˣ) ^ (p * (q' + 1)) * (-1) ^ p = 1 * (-1) ^ (p * q')
    rw [one_mul, mul_add_one, pow_add, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]

variable {R : Type u} [CommRing R]
  {K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
  [K.HasTotal (ComplexShape.down ℕ)] {Y : ChainComplex (ModuleCat.{v} R) ℕ} {e : K.X 0 ⟶ Y}
  (he : K.d 1 0 ≫ e = 0)

/-- **Resolutions.** If the bicomplex resolves `Y` in every second degree, then the map of the total
complex to `Y` is a quasi-isomorphism. -/
theorem quasiIso_totalAugmentation (hsurj : ∀ q, Function.Surjective (e.f q))
    (hker : ∀ q z, e.f q z = 0 → ∃ w, (K.d 1 0).f q w = z)
    (hrow : ∀ q p z, (K.d (p + 1) p).f q z = 0 → ∃ w, (K.d (p + 2) (p + 1)).f q w = z) :
    QuasiIso (totalAugmentation K e he) := by
  let D := (K.totalFlipIso (.down ℕ)).hom ≫ totalAugmentation K e he
  have hσ (q : ℕ) : ComplexShape.σ (.down ℕ) (.down ℕ) (.down ℕ) 0 q = 1 := by
    change (-1 : ℤˣ) ^ (0 * q) = 1
    rw [zero_mul, pow_zero]
  have hι (p q n : ℕ) (h : q + p = n) : K.flip.ιTotal (.down ℕ) q p n h ≫ D.f n =
      ComplexShape.σ (.down ℕ) (.down ℕ) (.down ℕ) p q •
        (K.ιTotal (.down ℕ) p q n ((add_comm p q).trans h) ≫ (totalAugmentation K e he).f n) :=
    (K.ιTotal_totalFlipIso_f_hom_assoc (.down ℕ) p q n h _).trans (Linear.units_smul_comp _ _ _)
  have haug (q : ℕ) : rowAugmentation (K := K.flip) D q = e.f q := by
    refine (hι 0 q q rfl).trans ?_
    rw [ιTotal_zero_totalAugmentation, hσ, one_smul]
  have hD (q p n : ℕ) (h : q + (p + 1) = n) :
      K.flip.ιTotal (.down ℕ) q (p + 1) n h ≫ D.f n = 0 := by
    refine (hι (p + 1) q n h).trans ?_
    rw [ιTotal_succ_totalAugmentation, smul_zero]
    rfl
  have : QuasiIso D := quasiIso_of_exact_rows (K := K.flip) D hD
    (fun q p z hz => hrow q p z hz) (fun q z hz => hker q z (by rw [← haug]; exact hz))
    fun q => by rw [haug]; exact hsurj q
  exact quasiIso_of_comp_left (K.totalFlipIso (.down ℕ)).hom _

/-- If a bicomplex is homotopy equivalent to `Y`, placed in first degree `0`, as a complex of
complexes, then the map from its total complex to `Y` is a quasi-isomorphism. -/
theorem quasiIso_totalAugmentation_of_homotopyEquiv
    (H : HomotopyEquiv K ((ChainComplex.single₀ _).obj Y)) (hH : H.hom.f 0 = e) :
    QuasiIso (totalAugmentation K e he) := by
  obtain ⟨i, hi, h0⟩ : ∃ i : Y ⟶ K.X 0, i ≫ e = 𝟙 Y ∧
      e ≫ i = H.homotopyHomInvId.hom 0 1 ≫ K.d 1 0 + 𝟙 _ := by
    have h₁ := H.homotopyInvHomId.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
      HomologicalComplex.single_obj_d, comp_zero, zero_add, zero_add] at h₁
    have h₂ := H.homotopyHomInvId.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h₂
    rw [← hH]
    exact ⟨H.inv.f 0, h₁, h₂⟩
  have hp (p : ℕ) : 0 = K.d (p + 1) p ≫ H.homotopyHomInvId.hom p (p + 1) +
      H.homotopyHomInvId.hom (p + 1) (p + 2) ≫ K.d (p + 2) (p + 1) + 𝟙 _ := by
    have h := H.homotopyHomInvId.comm (p + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
    refine Eq.trans ?_ h
    rw [HomologicalComplex.comp_f, (HomologicalComplex.isZero_single_obj_X _ 0 Y (p + 1)
      p.succ_ne_zero).eq_of_tgt (H.hom.f (p + 1)) 0, zero_comp]
  refine quasiIso_totalAugmentation he (fun q y => ⟨i.f q y, congr($(hi).f q y)⟩)
    (fun q z hz => ⟨-(H.homotopyHomInvId.hom 0 1).f q z, ?_⟩)
    fun q p z hz => ⟨-(H.homotopyHomInvId.hom (p + 1) (p + 2)).f q z, ?_⟩
  · have h : i.f q (e.f q z) = (K.d 1 0).f q ((H.homotopyHomInvId.hom 0 1).f q z) + z :=
      congr($(h0).f q z)
    rw [hz, map_zero] at h
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right h.symm
  · have h : 0 = (H.homotopyHomInvId.hom p (p + 1)).f q ((K.d (p + 1) p).f q z) +
        (K.d (p + 2) (p + 1)).f q ((H.homotopyHomInvId.hom (p + 1) (p + 2)).f q z) + z :=
      congr($(hp p).f q z)
    rw [hz, map_zero, zero_add] at h
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right h.symm

end ComplementaryLemmas

end
