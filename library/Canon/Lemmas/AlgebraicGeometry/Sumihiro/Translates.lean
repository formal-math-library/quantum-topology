import Canon.Lemmas.AlgebraicGeometry.Sumihiro.SemiInvariance
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Stable affine neighbourhoods

Let the multiplicative group over an infinite field act on a separated scheme. The translates of the
locus where a coefficient of the polynomial of a smooth affine chart is not zero form an affine
open.

The proof maps the union of these translates to an affine space by the quotients of the
coefficients. The values of the polynomial at the numbers are functions on this affine space whose
non-vanishing loci pull back to the translates.

## Main results

* `AlgebraicGeometry.isAffineOpen_iSup_translate`: the union of the translates is affine.
* `AlgebraicGeometry.exists_isAffineOpen_preimage_eq`: stable affine neighbourhoods.

## See more

* H. Sumihiro, *Equivariant completion*.
-/

universe v u

open CategoryTheory Limits TopologicalSpace LaurentPolynomial

noncomputable section

/-- If one coefficient of a polynomial expression is invertible, its values at the non-zero numbers
generate the unit ideal. -/
theorem Ideal.span_range_sum_pow_mul_eq_top {k R : Type*} [Field k] [Infinite k] [CommRing R]
    [Algebra k R] (m : ℕ → R) {n i : ℕ} (hi : i < n) (hm : IsUnit (m i)) :
    Ideal.span (Set.range fun s : kˣ =>
      ∑ j ∈ Finset.range n, algebraMap k R (s ^ j) * m j) = ⊤ := by
  by_contra hne
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
  let p : Polynomial (R ⧸ q) :=
    ∑ j ∈ Finset.range n, Polynomial.C (Ideal.Quotient.mk q (m j)) * Polynomial.X ^ j
  have : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q
  have hk : Infinite kˣ := unitsEquivNeZero.infinite_iff.2
    (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.infinite_of_injective_forall_mem
      (f := fun s : kˣ => algebraMap k (R ⧸ q) s)
      ((algebraMap k (R ⧸ q)).injective.comp Units.val_injective) fun s => ?_)
    have h1 := Ideal.Quotient.eq_zero_iff_mem.2 (hle (subset_span ⟨s, rfl⟩))
    rw [map_sum] at h1
    show p.eval _ = 0
    rw [Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
      mul_comm, ← map_pow]
    rfl
  have h2 := congrArg (fun p => p.coeff i) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hi, if_true] at h2
  exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q (Ideal.Quotient.eq_zero_iff_mem.1 h2) hm)

namespace AlgebraicGeometry

/-- Morphisms from the members of an open cover glue if they agree at the points of the overlaps
with values in rings. -/
theorem exists_glued_hom {J : Type v} {V Y : Scheme.{u}} {X : J → Scheme.{u}} (f : ∀ j, X j ⟶ V)
    [∀ j, IsOpenImmersion (f j)] (hf : ∀ v, ∃ j x, f j x = v) (h : ∀ j, X j ⟶ Y)
    (hh : ∀ (i j : J) {R : CommRingCat.{u}} (a : Spec R ⟶ X i) (b : Spec R ⟶ X j),
      a ≫ f i = b ≫ f j → a ≫ h i = b ≫ h j) : ∃ H : V ⟶ Y, ∀ j, f j ≫ H = h j := by
  let 𝒰 : V.OpenCover := Scheme.Cover.mkOfCovers J X f hf fun _ => inferInstance
  have hglue (i j : J) : pullback.fst (f i) (f j) ≫ h i = pullback.snd (f i) (f j) ≫ h j := by
    refine Scheme.Cover.hom_ext (pullback (f i) (f j)).affineOpenCover.openCover _ _ fun c => ?_
    let e := (pullback (f i) (f j)).affineOpenCover.f c
    have h1 := hh i j (e ≫ pullback.fst (f i) (f j)) (e ≫ pullback.snd (f i) (f j))
      (by rw [Category.assoc, Category.assoc, pullback.condition])
    rw [Category.assoc, Category.assoc] at h1
    exact h1
  exact ⟨𝒰.glueMorphisms h hglue, 𝒰.ι_glueMorphisms h hglue⟩

/-- A scheme is affine if functions that generate the unit ideal pull back to functions with affine
non-vanishing loci. -/
theorem isAffine_of_isAffineOpen_preimage {V : Scheme.{u}} {R : CommRingCat.{u}} (H : V ⟶ Spec R)
    {s : Set R} (hs : Ideal.span s = ⊤)
    (h : ∀ a ∈ s, IsAffineOpen (H ⁻¹ᵁ PrimeSpectrum.basicOpen a)) : IsAffine V := by
  let E := (Scheme.ΓSpecIso R).inv ≫ H.appTop
  refine isAffine_of_isAffineOpen_basicOpen (E.hom '' s) ?_ ?_
  · rw [← Ideal.map_span, hs, Ideal.map_top]
  · rintro _ ⟨a, ha, rfl⟩
    have h1 := Scheme.preimage_basicOpen H ((Scheme.ΓSpecIso R).inv a)
    rw [basicOpen_eq_of_affine] at h1
    exact h1 ▸ h a ha

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {Z : Scheme.{u}}
  {u : Spec (.of A) ⟶ Z} {ρ : kˣ → (Z ⟶ Z)} {P : Polynomial A}

variable (P) in
/-- The coordinates on a translate. -/
def translateCoord (i : ℕ) (t : kˣ) :
    MvPolynomial ℕ k →+* Localization.Away (P.coeff i) :=
  MvPolynomial.eval₂Hom (algebraMap k _) fun j =>
    algebraMap A (Localization.Away (P.coeff i)) (P.coeff j) *
      algebraMap k (Localization.Away (P.coeff i)) (t ^ j * (t ^ i)⁻¹ : kˣ) *
        IsLocalization.Away.invSelf (P.coeff i)

/-- The coordinates on different translates agree where both are defined. -/
theorem comp_translateCoord_eq {R : Type u} [CommRing R] {i : ℕ} {s t : kˣ}
    {φ ψ : Localization.Away (P.coeff i) →+* R} {p : R}
    (hk : φ.comp (algebraMap k _) = ψ.comp (algebraMap k _))
    (h : ∀ j, p * ψ (algebraMap A _ (P.coeff j)) =
      φ (algebraMap A _ (P.coeff j)) * φ (algebraMap k _ ((t * s⁻¹) ^ j : kˣ))) :
    φ.comp (translateCoord P i t) = ψ.comp (translateCoord P i s) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
  · simpa [translateCoord] using RingHom.congr_fun hk c
  have hα := congrArg φ (IsLocalization.Away.mul_invSelf (S := Localization.Away (P.coeff i))
    (P.coeff i))
  have hβ := congrArg ψ (IsLocalization.Away.mul_invSelf (S := Localization.Away (P.coeff i))
    (P.coeff i))
  rw [map_mul, map_one] at hα hβ
  have hp : IsUnit p := by
    refine isUnit_of_mul_isUnit_left (y := ψ (algebraMap A _ (P.coeff i))) ?_
    rw [h i]
    exact (IsUnit.of_mul_eq_one _ hα).mul ((((t * s⁻¹) ^ i).isUnit.map (algebraMap k _)).map φ)
  have hc : φ (algebraMap k _ ((t * s⁻¹) ^ i : kˣ)) * φ (algebraMap k _ (t ^ j * (t ^ i)⁻¹ : kˣ)) =
      φ (algebraMap k _ ((t * s⁻¹) ^ j : kˣ)) * φ (algebraMap k _ (s ^ j * (s ^ i)⁻¹ : kˣ)) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul]
    refine congrArg (fun x : kˣ => φ (algebraMap k _ x)) ?_
    simp only [← div_eq_mul_inv, div_pow, div_mul_div_cancel', div_mul_div_cancel]
  have hs := RingHom.congr_fun hk (s ^ j * (s ^ i)⁻¹ : kˣ)
  rw [RingHom.comp_apply, RingHom.comp_apply] at hs
  refine hp.mul_left_cancel ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, translateCoord, translateCoord,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_mul, map_mul, map_mul, map_mul, ← hs]
  linear_combination
    -(p * φ (algebraMap A _ (P.coeff j)) * φ (algebraMap k _ (t ^ j * (t ^ i)⁻¹ : kˣ)) *
      φ (IsLocalization.Away.invSelf (P.coeff i))) * hβ +
    φ (algebraMap A _ (P.coeff j)) * φ (algebraMap k _ (t ^ j * (t ^ i)⁻¹ : kˣ)) *
      φ (IsLocalization.Away.invSelf (P.coeff i)) *
      ψ (IsLocalization.Away.invSelf (P.coeff i)) * h i +
    φ (algebraMap A _ (P.coeff j)) * φ (algebraMap k _ (t ^ j * (t ^ i)⁻¹ : kˣ)) *
      ψ (IsLocalization.Away.invSelf (P.coeff i)) * φ (algebraMap k _ ((t * s⁻¹) ^ i : kˣ)) * hα +
    φ (algebraMap A _ (P.coeff j)) * ψ (IsLocalization.Away.invSelf (P.coeff i)) * hc -
    φ (algebraMap k _ (s ^ j * (s ^ i)⁻¹ : kˣ)) *
      ψ (IsLocalization.Away.invSelf (P.coeff i)) * h j

/-- A coordinate, or one for the chosen index. -/
def coordOrOne (k : Type u) [Field k] (i j : ℕ) : MvPolynomial ℕ k :=
  if j = i then 1 else MvPolynomial.X j

/-- The value of such a coordinate on a translate. -/
theorem translateCoord_coordOrOne (i j : ℕ) (t : kˣ) : translateCoord P i t (coordOrOne k i j) =
    algebraMap A (Localization.Away (P.coeff i)) (P.coeff j) *
      algebraMap k (Localization.Away (P.coeff i)) (t ^ j * (t ^ i)⁻¹ : kˣ) *
        IsLocalization.Away.invSelf (P.coeff i) := by
  rw [coordOrOne]
  split_ifs with h
  · rw [h, mul_inv_cancel, Units.val_one, map_one, map_one, mul_one,
      IsLocalization.Away.mul_invSelf]
  · exact MvPolynomial.eval₂Hom_X' _ _ j

/-- The values of the polynomial in coordinates. -/
theorem translateCoord_sum {n : ℕ} (hn : P.natDegree < n) (i : ℕ) (s t : kˣ) :
    translateCoord P i t (∑ j ∈ Finset.range n, algebraMap k _ (s ^ j) * coordOrOne k i j) =
      algebraMap A (Localization.Away (P.coeff i)) (P.eval (algebraMap k A (s * t : kˣ))) *
        (algebraMap k (Localization.Away (P.coeff i)) ((t ^ i)⁻¹ : kˣ) *
          IsLocalization.Away.invSelf (P.coeff i)) := by
  rw [Polynomial.eval_eq_sum_range' hn, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (c : k) : translateCoord P i t (algebraMap k _ c) =
      algebraMap k (Localization.Away (P.coeff i)) c := MvPolynomial.eval₂Hom_C _ _ c
  have h' (c : k) : algebraMap A (Localization.Away (P.coeff i)) (algebraMap k A c) =
      algebraMap k (Localization.Away (P.coeff i)) c :=
    (IsScalarTower.algebraMap_apply k A (Localization.Away (P.coeff i)) c).symm
  rw [map_mul, translateCoord_coordOrOne, h, map_mul, ← map_pow (algebraMap k A), h',
    Units.val_mul, Units.val_mul, mul_pow, map_mul, map_mul, Units.val_pow_eq_pow_val t j]
  ring

variable (u ρ) in
/-- A translate of the locus in an affine open where a function is not zero. -/
abbrev translateChart (f : A) (t : kˣ) : Spec (.of (Localization.Away f)) ⟶ Z :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫ u ≫ ρ t

section

variable [IsOpenImmersion u] {p : Z ⟶ Spec (.of k)} {i : ℕ}
  (hl : ∀ (t : kˣ) {R : Type u} [CommRing R] {φ ψ : A →+* R},
    Spec.map (CommRingCat.ofHom ψ) ≫ u = Spec.map (CommRingCat.ofHom φ) ≫ u ≫ ρ t → ∀ i,
      φ (P.eval (algebraMap k A t)) * ψ (P.coeff i) = φ (P.coeff i * algebraMap k A t ^ i))
include hl

/-- The locus where a coefficient is not zero is stable as far as possible. -/
theorem coeff_notMem {t : kˣ} {y z : Spec (.of A)} (h : ρ t (u z) = u y)
    (hz : P.coeff i ∉ z.asIdeal) : P.coeff i ∉ y.asIdeal := by
  have := z.2
  let κ := z.asIdeal.ResidueField
  let f : Spec (.of κ) ⟶ Z := Spec.map (CommRingCat.ofHom (algebraMap A κ)) ≫ u ≫ ρ t
  have hw (w : Spec (.of κ)) : f w = u y := by
    rw [← h]
    refine congrArg (fun x => ρ t (u x)) (PrimeSpectrum.ext ?_)
    refine Eq.trans ?_ (Ideal.ker_algebraMap_residueField z.asIdeal)
    exact congrArg (fun x : PrimeSpectrum κ => x.asIdeal.comap (algebraMap A κ))
      (Subsingleton.elim (α := PrimeSpectrum κ) w ⊥)
  obtain ⟨b, hb⟩ := Spec.map_surjective
    (IsOpenImmersion.lift u f (by rintro _ ⟨w, rfl⟩; exact ⟨y, (hw w).symm⟩))
  have hbu : Spec.map b ≫ u = f :=
    (congrArg (· ≫ u) hb).trans (IsOpenImmersion.lift_fac u f _)
  have h1 := hl t (φ := algebraMap A κ) (ψ := b.hom) hbu i
  intro hy
  let w : Spec (.of κ) := (⊥ : PrimeSpectrum κ)
  have h2 : Spec.map b w = y := u.isOpenEmbedding.injective (by
    rw [← hw w, ← hbu]
    rfl)
  have h3 : b.hom (P.coeff i) = 0 := by
    rw [← h2] at hy
    exact hy
  rw [h3, mul_zero, eq_comm, Ideal.algebraMap_residueField_eq_zero] at h1
  refine (z.2.mem_or_mem h1).elim hz fun h4 => ?_
  exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h4 ((t.isUnit.map (algebraMap k A)).pow i))

variable (h1 : ρ 1 = 𝟙 Z) (hmul : ∀ s t, ρ s ≫ ρ t = ρ (s * t))
    (hu : u ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) (hρ : ∀ t, ρ t ≫ p = p)
include h1 hmul hu hρ

omit [IsOpenImmersion u] in
/-- The coordinates on different translates agree at the common points. -/
theorem comp_translateCoord_eq_of_comp_eq {R : CommRingCat.{u}}
    {φ ψ : CommRingCat.of (Localization.Away (P.coeff i)) ⟶ R} {s t : kˣ}
    (h : Spec.map φ ≫ translateChart u ρ (P.coeff i) t =
      Spec.map ψ ≫ translateChart u ρ (P.coeff i) s) :
    φ.hom.comp (translateCoord P i t) = ψ.hom.comp (translateCoord P i s) := by
  let A' := Localization.Away (P.coeff i)
  let j : CommRingCat.of A ⟶ CommRingCat.of A' := CommRingCat.ofHom (algebraMap A A')
  have h2 : Spec.map (j ≫ ψ) ≫ u = Spec.map (j ≫ φ) ≫ u ≫ ρ (t * s⁻¹) := by
    rw [Spec.map_comp, Spec.map_comp, ← hmul]
    have h3 := congrArg (· ≫ ρ s⁻¹) h
    simp only [translateChart, Category.assoc] at h3
    rw [Category.assoc, Category.assoc, h3, hmul, mul_inv_cancel, h1, Category.comp_id]
  have hj : CommRingCat.ofHom (algebraMap k A) ≫ j = CommRingCat.ofHom (algebraMap k A') :=
    CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k A A').symm
  have h3 : CommRingCat.ofHom (algebraMap k A') ≫ φ = CommRingCat.ofHom (algebraMap k A') ≫ ψ := by
    have h4 := congrArg (· ≫ p) h2
    simp only [Category.assoc, hρ, hu, ← Spec.map_comp] at h4
    rw [← hj, Category.assoc, Category.assoc]
    exact (Spec.map_injective h4).symm
  refine comp_translateCoord_eq
    (p := φ.hom (algebraMap A A' (P.eval (algebraMap k A (t * s⁻¹ : kˣ)))))
    (congrArg CommRingCat.Hom.hom h3) fun l => ?_
  refine (hl (t * s⁻¹) (φ := (j ≫ φ).hom) (ψ := (j ≫ ψ).hom) h2 l).trans ?_
  rw [map_mul, ← map_pow, ← Units.val_pow_eq_pow_val]
  refine congrArg (φ.hom (algebraMap A A' (P.coeff l)) * ·) ?_
  exact congrArg φ.hom (IsScalarTower.algebraMap_apply k A A' _).symm

/-- **The translates of the locus where a coefficient is not zero form an affine open.** -/
theorem isAffineOpen_iSup_translate [Infinite k]
    (hr : ∀ (t : kˣ) (y : Spec (.of A)),
      ρ t (u y) ∈ u.opensRange ↔ P.eval (algebraMap k A t) ∉ y.asIdeal)
    [∀ t, IsOpenImmersion (translateChart u ρ (P.coeff i) t)] :
    IsAffineOpen (⨆ t, (translateChart u ρ (P.coeff i) t).opensRange) := by
  let A' := Localization.Away (P.coeff i)
  let g := translateChart u ρ (P.coeff i)
  let V := ⨆ t, (g t).opensRange
  have hg (t : kˣ) : Set.range (g t) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun t => (g t).opensRange) t
  let f (t : kˣ) : Spec (.of A') ⟶ V.toScheme := IsOpenImmersion.lift V.ι (g t) (hg t)
  have hf (t : kˣ) : f t ≫ V.ι = g t := IsOpenImmersion.lift_fac _ _ _
  have hact (s t : kˣ) (x : Z) : ρ s (ρ t x) = ρ (t * s) x := by
    rw [← Scheme.Hom.comp_apply, hmul]
  have hfg (t : kˣ) (z : Spec (.of A')) :
      V.ι (f t z) = ρ t (u (Spec.map (CommRingCat.ofHom (algebraMap A A')) z)) := by
    rw [← Scheme.Hom.comp_apply, hf]
    rfl
  have hcov (v : V.toScheme) : ∃ t y, f t y = v := by
    obtain ⟨t, y, hy⟩ := Opens.mem_iSup.1 v.2
    refine ⟨t, y, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hf]
    exact hy
  obtain ⟨H, hH⟩ := exists_glued_hom f hcov
    (fun t => Spec.map (CommRingCat.ofHom (translateCoord P i t))) fun t s R a b hab => by
      obtain ⟨φ, rfl⟩ := Spec.map_surjective a
      obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext
        (comp_translateCoord_eq_of_comp_eq hl h1 hmul hu hρ ?_))
      have h2 := congrArg (· ≫ V.ι) hab
      simp only [Category.assoc, hf] at h2
      exact h2
  let n := P.natDegree + i + 1
  let l (s : kˣ) : MvPolynomial ℕ k :=
    ∑ j ∈ Finset.range n, algebraMap k _ (s ^ j) * coordOrOne k i j
  refine isAffine_of_isAffineOpen_preimage H (s := Set.range l)
    (Ideal.span_range_sum_pow_mul_eq_top _ (i := i) (by omega) (by simp [coordOrOne])) ?_
  rintro _ ⟨s, rfl⟩
  refine (?_ : H ⁻¹ᵁ PrimeSpectrum.basicOpen (l s) = (f s⁻¹).opensRange) ▸
    isAffineOpen_opensRange (f s⁻¹)
  ext v
  obtain ⟨t, z, rfl⟩ := hcov v
  have h2 : f t z ∈ H ⁻¹ᵁ PrimeSpectrum.basicOpen (l s) ↔
      P.eval (algebraMap k A (s * t : kˣ)) ∉
        (Spec.map (CommRingCat.ofHom (algebraMap A A')) z).asIdeal := by
    have h3 : H (f t z) = Spec.map (CommRingCat.ofHom (translateCoord P i t)) z := by
      rw [← hH, Scheme.Hom.comp_apply]
    show H (f t z) ∈ PrimeSpectrum.basicOpen (l s) ↔ _
    rw [h3]
    refine not_congr ?_
    show translateCoord P i t (l s) ∈ (z : PrimeSpectrum A').asIdeal ↔
      algebraMap A A' (P.eval _) ∈ (z : PrimeSpectrum A').asIdeal
    rw [translateCoord_sum (by omega)]
    refine (z : PrimeSpectrum A').asIdeal.mul_unit_mem_iff_mem ?_
    exact ((t ^ i)⁻¹.isUnit.map _).mul (IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (P.coeff i)))
  refine h2.trans ((hr (s * t) _).symm.trans ⟨?_, ?_⟩)
  · rintro ⟨y, hy⟩
    have h3 : P.coeff i ∉ (y : PrimeSpectrum A).asIdeal :=
      coeff_notMem hl hy.symm fun h4 => z.2.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h4 (IsLocalization.Away.algebraMap_isUnit (P.coeff i)))
    obtain ⟨w, hw⟩ := (PrimeSpectrum.localization_away_comap_range A' (P.coeff i)).ge h3
    refine ⟨w, V.ι.isOpenEmbedding.injective ?_⟩
    refine (hfg s⁻¹ w).trans (Eq.trans ?_ (hfg t z).symm)
    refine (congrArg (fun x => ρ s⁻¹ (u x)) hw).trans ?_
    rw [hy, hact, mul_comm, inv_mul_cancel_left]
  · rintro ⟨w, hw⟩
    have h3 := (hfg s⁻¹ w).symm.trans ((congrArg V.ι hw).trans (hfg t z))
    have h4 := congrArg (ρ s) h3
    rw [hact, hact, inv_mul_cancel, h1, mul_comm] at h4
    exact ⟨_, h4⟩

end

/-- **Stable affine neighbourhoods in a smooth chart.** Let the numbers act algebraically on a
separated scheme over an infinite field. Each point of an affine chart whose functions form a smooth
domain has an affine neighbourhood that the numbers preserve. -/
theorem exists_isAffineOpen_preimage_eq [Infinite k] [IsDomain A] [Algebra.Smooth k A]
    [Z.IsSeparated] [IsOpenImmersion u] {p : Z ⟶ Spec (.of k)} {α : Spec (.of A[T;T⁻¹]) ⟶ Z}
    (h1 : ρ 1 = 𝟙 Z) (hmul : ∀ s t, ρ s ≫ ρ t = ρ (s * t))
    (hu : u ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) (hρ : ∀ t, ρ t ≫ p = p)
    (hα : ∀ t, Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ α = u ≫ ρ t)
    (x : Spec (.of A)) :
    ∃ V : Z.Opens, IsAffineOpen V ∧ u x ∈ V ∧ ∀ t, ρ t ⁻¹ᵁ V = V := by
  obtain ⟨P, hP1, hrad, hX, hP⟩ := exists_polynomial_mem_opensRange_iff h1 hα
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ∉ x.asIdeal := by
    by_contra! h
    refine x.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← hP1, Polynomial.eval_eq_sum_range]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (h i)
  have (t : kˣ) : IsOpenImmersion (translateChart u ρ (P.coeff i) t) := by
    have := isIso_of_comp_eq h1 hmul t
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization.Away (P.coeff i))))) :=
      IsOpenImmersion.of_isLocalization (P.coeff i)
    infer_instance
  have hmem (t : kˣ) {z : Z}
      (hz : z ∈ ⨆ t, (translateChart u ρ (P.coeff i) t).opensRange) :
      ρ t z ∈ ⨆ t, (translateChart u ρ (P.coeff i) t).opensRange := by
    obtain ⟨s, y, rfl⟩ := Opens.mem_iSup.1 hz
    refine Opens.mem_iSup.2 ⟨s * t, y, ?_⟩
    rw [← Scheme.Hom.comp_apply, translateChart, translateChart, Category.assoc, Category.assoc,
      hmul]
  refine ⟨_, isAffineOpen_iSup_translate
    (fun t _ _ _ _ h => mul_map_coeff h1 hmul hu hρ hα hP1 hrad hX hP t h) h1 hmul hu hρ
    (apply_mem_opensRange_iff hα hP) (i := i), ?_, fun t => ?_⟩
  · obtain ⟨y, hy⟩ := (PrimeSpectrum.localization_away_comap_range
      (Localization.Away (P.coeff i)) (P.coeff i)).ge hi
    refine Opens.mem_iSup.2 ⟨1, y, ?_⟩
    rw [translateChart, h1, Category.comp_id]
    exact congrArg u hy
  · refine le_antisymm (fun z hz => ?_) fun z hz => hmem t hz
    have h2 := hmem t⁻¹ hz
    rwa [← Scheme.Hom.comp_apply, hmul, mul_inv_cancel, h1] at h2

end AlgebraicGeometry
