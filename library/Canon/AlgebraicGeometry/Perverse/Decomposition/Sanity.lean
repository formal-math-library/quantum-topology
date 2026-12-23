import Canon.AlgebraicGeometry.Perverse.Decomposition
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

open CategoryTheory Limits Pretriangulated ComposableArrows ZeroObject

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.ShiftSequence ℤ]

/-- If `K ∈ pD^{≤-p}`, then `P^p H^j(Y, K)` is all of `H^j(Y, K)`.
Catalogue: rt-con-perverse-filtration. -/
theorem perverseFiltration_eq_top_of_isLE (K : C) (p j : ℤ) [t.IsLE K (-p)] :
    t.perverseFiltration H K p j = ⊤ := by
  rw [perverseFiltration, imageSubobject_mono]
  exact Subobject.mk_eq_top_of_isIso _

/-- If `K ∈ pD^{≥1-p}`, then `P^p H^j(Y, K) = 0`.
Catalogue: rt-con-perverse-filtration. -/
theorem perverseFiltration_eq_bot_of_isGE [H.PreservesZeroMorphisms] (K : C) (p j : ℤ)
    [t.IsGE K (-p + 1)] : t.perverseFiltration H K p j = ⊥ := by
  have hz := t.isZero_truncLE_obj_of_isGE (-p) (-p + 1) rfl K
  have h0 : (H.shift j).map ((t.truncLEι (-p)).app K) = 0 := by
    rw [hz.eq_of_src ((t.truncLEι (-p)).app K) 0, Functor.map_zero]
  simp only [perverseFiltration, h0, imageSubobject_zero]

/-- The perverse filtration is decreasing: `P^{p+1} ⊆ P^p`.
Catalogue: rt-con-perverse-filtration. -/
theorem perverseFiltration_succ_le (K : C) (p j : ℤ) :
    t.perverseFiltration H K (p + 1) j ≤ t.perverseFiltration H K p j := by
  have e := t.natTransTruncLEOfLE_ι_app (-(p + 1)) (-p) (by omega) K
  simp only [perverseFiltration, ← e, Functor.map_comp]
  exact imageSubobject_comp_le _ _

variable {DX : Type*} [Category* DX] (fStar : DX ⥤ C) (QX : DX) (n : ℕ)

/-- Semismall case: if `f_*Q_X[n]` is perverse, `P^0 H(X)` is all of `H(X)`.
Catalogue: rt-con-perverse-leray-filtration. -/
theorem perverseLerayFiltration_zero_eq_top [t.IsLE ((fStar.obj QX)⟦(n : ℤ)⟧) 0] (j : ℤ) :
    t.perverseLerayFiltration H fStar QX n 0 j = ⊤ := by
  have : t.IsLE ((fStar.obj QX)⟦(n : ℤ)⟧) (-0) := by rw [neg_zero]; infer_instance
  exact t.perverseFiltration_eq_top_of_isLE H _ 0 j

/-- Semismall case: if `f_*Q_X[n]` is perverse, `P^1 H(X) = 0`.
Catalogue: rt-con-perverse-leray-filtration. -/
theorem perverseLerayFiltration_one_eq_bot [H.PreservesZeroMorphisms]
    [t.IsGE ((fStar.obj QX)⟦(n : ℤ)⟧) 0] (j : ℤ) :
    t.perverseLerayFiltration H fStar QX n 1 j = ⊥ := by
  have : t.IsGE ((fStar.obj QX)⟦(n : ℤ)⟧) (-1 + 1) := by
    rw [show (-1 + 1 : ℤ) = 0 by omega]; infer_instance
  exact t.perverseFiltration_eq_bot_of_isGE H _ 1 j

/-- If `f_*Q_X` itself is perverse (unshifted), the jump of `P^• H(X)` is at `p = n = dim X`:
`P^n H(X)` is everything.
Catalogue: rt-con-perverse-leray-filtration. -/
theorem perverseLerayFiltration_dim_eq_top [t.IsLE (fStar.obj QX) 0] (j : ℤ) :
    t.perverseLerayFiltration H fStar QX n n j = ⊤ := by
  have := t.isLE_shift (fStar.obj QX) 0 (n : ℤ) (-(n : ℤ)) (by omega)
  exact t.perverseFiltration_eq_top_of_isLE H _ n j

variable [IsTriangulated C] [H.IsHomological]

/-- The E₂ term: `E_2^{p,q} ≅ H^{p+q}(Y, pτ≥q pτ<q+1 K) = H^p(Y, pH^q(K))`.
Catalogue: rt-con-perverse-leray-spectral-sequence-perverse-filtration. -/
theorem nonempty_perverseSpectralSequence_E₂_iso (K : C) (p q : ℤ) :
    Nonempty (((t.perverseSpectralSequence H K).page 2).X (p, q) ≅
      (H.shift (p + q)).obj ((t.truncGE q).obj ((t.truncLT (q + 1)).obj K))) := by
  let X := t.perverseSpectralObject H K
  have h₀ : ((q : ℤ) : EInt) = Abelian.SpectralObject.coreE₂Cohomological.i₀ 2 (p, q) le_rfl := by
    dsimp [Abelian.SpectralObject.coreE₂Cohomological]; congr 1; omega
  have h₃ : (((q + 1 : ℤ)) : EInt) =
      Abelian.SpectralObject.coreE₂Cohomological.i₃ 2 (p, q) le_rfl := by
    dsimp [Abelian.SpectralObject.coreE₂Cohomological]; congr 1; omega
  let e₁ := X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological 2 le_rfl (p, q)
    (q : EInt) (q : EInt) ((q + 1 : ℤ) : EInt) ((q + 1 : ℤ) : EInt) h₀ rfl rfl h₃
    (p + q - 1) (p + q) (p + q + 1) rfl
  let f : (q : EInt) ⟶ ((q + 1 : ℤ) : EInt) := homOfLE (by simp)
  have e : X.E (homOfLE (le_refl (q : EInt))) f (homOfLE (le_refl ((q + 1 : ℤ) : EInt)))
      (p + q - 1) (p + q) (p + q + 1) = X.E (𝟙 _) f (𝟙 _) (p + q - 1) (p + q) (p + q + 1) := by
    rw [Subsingleton.elim (homOfLE (le_refl (q : EInt))) (𝟙 _),
      Subsingleton.elim (homOfLE (le_refl ((q + 1 : ℤ) : EInt))) (𝟙 _)]
  exact ⟨e₁ ≪≫ eqToIso e ≪≫ X.EIsoH f (p + q - 1) (p + q) (p + q + 1)⟩

/-- Degenerate case: for a perverse `K`, `E_2^{p,q} = 0` unless `q = 0`.
Catalogue: rt-con-perverse-leray-spectral-sequence-perverse-filtration. -/
theorem isZero_perverseSpectralSequence_E₂_of_heart (K : C) [t.IsLE K 0] [t.IsGE K 0]
    (p q : ℤ) (hq : q ≠ 0) : IsZero (((t.perverseSpectralSequence H K).page 2).X (p, q)) := by
  obtain ⟨e⟩ := t.nonempty_perverseSpectralSequence_E₂_iso H K p q
  refine IsZero.of_iso ((H.shift (p + q)).map_isZero ?_) e
  rcases lt_or_gt_of_ne hq with hq | hq
  · have hz := t.isZero_eTruncLT_obj_obj K 0 ((q + 1 : ℤ) : EInt) (by simp; omega)
    exact (t.truncGE q).map_isZero hz
  · exact t.isZero_eTruncGE_obj_obj ((t.eTruncLT.obj ((q + 1 : ℤ) : EInt)).obj K) 0 (q : EInt)
      (by simpa using hq)

variable {t} {K : C}

/-- `η^0` acts invertibly on perverse cohomology: `η^0 : pH^j(K) ⟶ pH^j(K)` is an isomorphism.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
theorem isIso_lefschetzHomology_zero (η : K ⟶ K⟦(2 : ℤ)⟧) (j : ℤ) :
    IsIso (lefschetzHomology (t := t) η 0 j j (by simp)) := by
  unfold lefschetzHomology lefschetzPower
  infer_instance

/-- For `η = 0`, every `η^r` with `r ≥ 1` vanishes on perverse cohomology.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
theorem lefschetzHomology_zero_succ (r : ℕ) (j k : ℤ) (h : 2 * ((r + 1 : ℕ) : ℤ) + j = k) :
    lefschetzHomology (t := t) (0 : K ⟶ K⟦(2 : ℤ)⟧) (r + 1) j k h = 0 := by
  have : (t.homology j).PreservesZeroMorphisms := by unfold TStructure.homology; infer_instance
  rw [lefschetzHomology, lefschetzPower, zero_comp, Functor.map_zero, zero_comp]

variable (t)

variable [HasKernels t.heart.FullSubcategory]

/-- For `η = 0` every class is primitive: `P^{-i} = pH^{-i}(K)`.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
theorem primitivePart_zero (i : ℕ) : t.primitivePart (0 : K ⟶ K⟦(2 : ℤ)⟧) i = ⊤ := by
  simp only [primitivePart, lefschetzHomology_zero_succ, kernelSubobject_zero]

/-- `η^{m+1}` kills `P^{-m}`: the summand `η^{m+1} P^{-m} ⊆ pH^{m+2}(K)` is zero.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
theorem primitiveSummand_succ_eq_bot [HasImages t.heart.FullSubcategory]
    (η : K ⟶ K⟦(2 : ℤ)⟧) (m : ℕ) (h : 2 * ((m + 1 : ℕ) : ℤ) + -(m : ℤ) = m + 2) :
    t.primitiveSummand η m (m + 1) (m + 2) h = ⊥ := by
  simp only [primitiveSummand, primitivePart, kernelSubobject_arrow_comp, imageSubobject_zero]

/-- For `η = 0` the summands `η^r P^{-m}` with `r ≥ 1` vanish.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
theorem primitiveSummand_zero_succ [HasImages t.heart.FullSubcategory] (m r : ℕ) (k : ℤ)
    (h : 2 * ((r + 1 : ℕ) : ℤ) + -(m : ℤ) = k) :
    t.primitiveSummand (0 : K ⟶ K⟦(2 : ℤ)⟧) m (r + 1) k h = ⊥ := by
  simp only [primitiveSummand, lefschetzHomology_zero_succ, comp_zero, imageSubobject_zero]

end CategoryTheory.Triangulated.TStructure
