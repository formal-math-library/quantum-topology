import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Length
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Order
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.InvertibleModule
import Mathlib.RingTheory.Ideal.Height

/-!
# Orders of a section on an affine chart of a curve over a field

Let `U` be an affine open of an integral scheme over a field `K` whose functions have finite
dimensional quotients by non-zero ones. For a non-zero section `p` over `U` of a line bundle `L`,
the dimension of `Γ(L, U) / Γ(Y, U) p` is the sum over the points of `U` of the order of `p`
times the residue degree.

## Main results

* `Scheme.Modules.IsInvertible.finrank_quotient_span_singleton_and_finite`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Order
open ClassicalLanglands.Picard

noncomputable section

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} {K : Type u} [Field K] {q : Y ⟶ Spec (.of K)} {U : Y.Opens}
  [Algebra K Γ(Y, U)]

/-- The residue degree over a field as a dimension over the field. -/
theorem residueDegree_eq_finrank_of_algebraMap
    (halg : algebraMap K Γ(Y, U) = baseFunctions q U) {x : Y} (hx : x ∈ U)
    [Algebra K (Y.presheaf.stalk x)]
    (hst : algebraMap K (Y.presheaf.stalk x) =
      (Y.presheaf.germ U x hx).hom.comp (algebraMap K Γ(Y, U))) :
    q.residueDegree x = Module.finrank K (IsLocalRing.ResidueField (Y.presheaf.stalk x)) := by
  let ρ : CommRingCat.of K ⟶ (Spec (.of K)).residueField (q x) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).presheaf.germ ⊤ (q x) trivial ≫
      (Spec (.of K)).residue (q x)
  let _ : Algebra K ((Spec (.of K)).residueField (q x)) := ρ.hom.toAlgebra
  have hsurj : Function.Surjective ρ.hom := by
    have : (q x).asIdeal.IsPrime := PrimeSpectrum.isPrime _
    have : (q x).asIdeal.IsMaximal := by
      rw [Ideal.eq_bot_of_prime (I := (q x).asIdeal)]; exact Ideal.bot_isMaximal
    rw [← congrArg CommRingCat.Hom.hom (Scheme.Spec.algebraMap_residueFieldIso_inv (.of K) (q x))]
    exact (Scheme.Spec.residueFieldIso (.of K) (q x)).commRingCatIsoToRingEquiv.symm.surjective.comp
      (q x).asIdeal.algebraMap_residueField_surjective
  let _ : Algebra ((Spec (.of K)).residueField (q x))
      (IsLocalRing.ResidueField (Y.presheaf.stalk x)) := (q.residueFieldMap x).hom.toAlgebra
  have hcompat : ρ ≫ q.residueFieldMap x =
      CommRingCat.ofHom (baseFunctions q U) ≫ Y.presheaf.germ U x hx ≫ Y.residue x := by
    simp only [ρ, Category.assoc, Scheme.residue_residueFieldMap,
      baseFunctions, CommRingCat.ofHom_hom, Scheme.Hom.appLE]
    erw [Scheme.Hom.germ_stalkMap_assoc q ⊤ x trivial]
    congr 2
    exact (Y.presheaf.germ_res_assoc (homOfLE le_top) x hx _).symm
  have : IsScalarTower K ((Spec (.of K)).residueField (q x))
      (IsLocalRing.ResidueField (Y.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K (Y.presheaf.stalk x), hst, RingHom.comp_apply, halg]
      exact (ConcreteCategory.congr_hom hcompat c).symm
  have h1 : Module.finrank K ((Spec (.of K)).residueField (q x)) = 1 :=
    (AlgEquiv.ofBijective (Algebra.ofId K _) ⟨(algebraMap K _).injective, hsurj⟩).toLinearEquiv
      |>.finrank_eq.symm.trans (Module.finrank_self K)
  have h2 := Module.finrank_mul_finrank K ((Spec (.of K)).residueField (q x))
    (IsLocalRing.ResidueField (Y.presheaf.stalk x))
  rw [h1, one_mul] at h2
  exact h2

/-- A non-zero prime of a domain with finite dimensional quotients is maximal. -/
theorem isMaximal_of_finite_quotient {D : Type*} [CommRing D] [Algebra K D]
    (hfin : ∀ a : D, a ≠ 0 → Module.Finite K (D ⧸ Ideal.span {a}))
    (P : Ideal D) [P.IsPrime] (hP : P ≠ ⊥) : P.IsMaximal := by
  obtain ⟨a, haP, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have := hfin a ha
  have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 haP
  have : Module.Finite K (D ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ K hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  have : IsArtinianRing (D ⧸ P) := IsArtinianRing.of_finite K _
  exact Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)

namespace Scheme.Modules.IsInvertible

variable [IsIntegral Y] {L : Y.Modules}

/-- At a point of an affine open the stalk localises the sections of a line bundle by taking the
coefficient in a frame, whose order is that of the section. -/
theorem exists_isLocalizedModule_stalk [IsLocallyNoetherian Y] (hL : L.IsInvertible)
    (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(Y, U)) (hy : hU.fromSpec y ∈ U) :
    letI : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y)) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨hU.fromSpec y, hy⟩ : U)
    ∃ φ : Γ(L, U) →ₗ[Γ(Y, U)] Y.presheaf.stalk (hU.fromSpec y),
      IsLocalizedModule y.asIdeal.primeCompl φ ∧
        ∀ s, s ≠ 0 → φ s ≠ 0 ∧ L.orderAt s (hU.fromSpec y) =
          ord (algebraMap _ Y.functionField (φ s)) (hU.fromSpec y) := by
  let : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨hU.fromSpec y, hy⟩ : U)
  have : IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y hy
  obtain ⟨V, hVU, hxV, t, ht⟩ := hL.exists_isTrivializingSection (U := U) hy
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  let coef : Γ(L, U) → Γ(Y, V) := fun s ↦ (ht V le_rfl).2 (L.res hVU s) |>.choose
  have hcoef : ∀ s, coef s • L.res le_rfl t = L.res hVU s := fun s ↦
    ((ht V le_rfl).2 (L.res hVU s)).choose_spec
  have huniq : ∀ s a, a • L.res le_rfl t = L.res hVU s → coef s = a := fun s a ha ↦
    (ht V le_rfl).1 ((hcoef s).trans ha.symm)
  let φ : Γ(L, U) →ₗ[Γ(Y, U)] Y.presheaf.stalk (hU.fromSpec y) :=
    { toFun := fun s ↦ Y.presheaf.germ V _ hxV (coef s)
      map_add' := fun s s' ↦ by
        rw [← map_add]
        exact congrArg _ (huniq _ _ (by rw [add_smul, hcoef, hcoef]; exact (map_add _ s s').symm))
      map_smul' := fun a s ↦ by
        rw [huniq (a • s) (Y.presheaf.map (homOfLE hVU).op a * coef s)
          (by rw [mul_smul, hcoef, Scheme.Modules.res_smul]), map_mul]
        exact congrArg (· * _) (Y.presheaf.germ_res_apply (homOfLE hVU) _ hxV a) }
  have hord : ∀ s, s ≠ 0 → φ s ≠ 0 ∧ L.orderAt s (hU.fromSpec y) =
      ord (algebraMap _ Y.functionField (φ s)) (hU.fromSpec y) := fun s hs ↦ by
    have h0 : coef s ≠ 0 := fun h ↦ hL.map_ne_zero hVU hs
      ((hcoef s).symm.trans (by rw [h, zero_smul]))
    refine ⟨(map_ne_zero_iff _ (germ_injective_of_isIntegral Y _ hxV)).2 h0, orderAt_eq L
      ⟨V, t, hxV, ht, V, hVU, le_rfl, inferInstance, coef s, h0, (hcoef s).symm, ?_⟩⟩
    exact congrArg (ord · _) (Y.algebraMap_germ_eq_germToFunctionField hxV _).symm
  refine ⟨φ, ⟨fun c ↦ ?_, fun z ↦ ?_, fun {s s'} h ↦ ⟨1, ?_⟩⟩, hord⟩
  · exact (IsLocalization.map_units _ c).map (Algebra.lmul Γ(Y, U) _)
  · obtain ⟨g, hgV, hyg⟩ := hU.exists_basicOpen_le (V := V) ⟨_, hxV⟩ hy
    have := hL.isQuasicoherent
    obtain ⟨n, m, hm⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := L) hU).exists_lift g
      (L.res hgV t)
    have hu : IsUnit (φ m) := by
      have h1 : Y.presheaf.map (homOfLE hgV).op (coef m) =
          Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g ^ n :=
        (ht _ hgV).1 <| by
          have h2 := congrArg (L.res hgV) (hcoef m)
          rw [Scheme.Modules.res_smul, Scheme.Modules.res_res, Scheme.Modules.res_res] at h2
          exact h2.trans hm
      change IsUnit (Y.presheaf.germ V _ hxV (coef m))
      rw [← Y.presheaf.germ_res_apply (homOfLE hgV) _ hyg (coef m), h1]
      exact ((RingedSpace.isUnit_res_basicOpen Y.toRingedSpace g).pow n).map _
    obtain ⟨⟨a, c⟩, hac⟩ := IsLocalization.surj y.asIdeal.primeCompl (z * ↑hu.unit⁻¹)
    refine ⟨⟨a • m, c⟩, ?_⟩
    change (c : Γ(Y, U)) • z = φ (a • m)
    rw [φ.map_smul, Algebra.smul_def, Algebra.smul_def, ← hac]
    rw [mul_right_comm z, mul_assoc _ _ (φ m), hu.val_inv_mul, mul_one, mul_comm]
  · by_contra hne
    exact (hord (s - s') (sub_ne_zero.2 fun he ↦ hne (by rw [he]))).1
      (by rw [φ.map_sub, h, sub_self])

variable [IsLocallyNoetherian Y]

/-- At a closed point of an affine chart the dimension of the stalk modulo the coefficient of a
section is the order times the residue degree. -/
theorem finrank_stalk_quotient_eq (hU : IsAffineOpen U)
    (halg : algebraMap K Γ(Y, U) = baseFunctions q U)
    (hfin : ∀ a : Γ(Y, U), a ≠ 0 → Module.Finite K (Γ(Y, U) ⧸ Ideal.span {a}))
    (y : PrimeSpectrum Γ(Y, U)) (hy : hU.fromSpec y ∈ U)
    [Algebra K (Y.presheaf.stalk (hU.fromSpec y))]
    (hst : algebraMap K (Y.presheaf.stalk (hU.fromSpec y)) =
      (Y.presheaf.germ U _ hy).hom.comp (algebraMap K Γ(Y, U)))
    {a : Y.presheaf.stalk (hU.fromSpec y)} (ha : a ≠ 0)
    [Module.Finite K (Y.presheaf.stalk (hU.fromSpec y) ⧸ Ideal.span {a})] :
    (Module.finrank K (Y.presheaf.stalk (hU.fromSpec y) ⧸ Ideal.span {a}) : ℤ) =
      ord (algebraMap _ Y.functionField a) (hU.fromSpec y) *
        q.residueDegree (hU.fromSpec y) := by
  let : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨hU.fromSpec y, hy⟩ : U)
  have : IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y hy
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  by_cases hbot : y.asIdeal = ⊥
  · have hu : IsUnit a := by
      obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.surj y.asIdeal.primeCompl a
      have hb : b ∈ y.asIdeal.primeCompl := fun hb ↦ by
        rw [hbot] at hb
        rw [show b = 0 from hb, map_zero] at hbc
        exact ha ((IsLocalization.map_units _ c).mul_left_eq_zero.1 hbc)
      exact isUnit_of_mul_isUnit_left (hbc ▸ IsLocalization.map_units _ ⟨b, hb⟩)
    have hc : coheight (hU.fromSpec y) ≠ 1 := fun hc ↦ by
      have h := IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal
        (Y.presheaf.stalk (hU.fromSpec y))
      rw [ringKrullDim_stalk_eq_coheight, hc, hbot, Ideal.height_bot] at h
      exact one_ne_zero (α := WithBot ℕ∞) h
    rw [ord_eq_zero_of_coheight_neq_one hc, zero_mul, Nat.cast_eq_zero]
    have := Submodule.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu)
    exact Module.finrank_zero_of_subsingleton
  have : Ring.KrullDimLE 1 Γ(Y, U) :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.2 fun P hP hprime ↦
      isMaximal_of_finite_quotient hfin P hP
  have hc : coheight (hU.fromSpec y) = 1 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal
      (Y.presheaf.stalk (hU.fromSpec y))
    rw [ringKrullDim_stalk_eq_coheight] at h
    have h1 : y.asIdeal.height ≤ 1 := WithBot.coe_le_coe.1 <|
      (Ideal.height_le_ringKrullDim_of_ne_top y.2.ne_top).trans (Ring.krullDimLE_iff.1 this)
    have h2 : y.asIdeal.height ≠ 0 := mt Ideal.height_eq_zero_iff_eq_bot.1 hbot
    exact_mod_cast h.trans (congrArg _ (le_antisymm h1 (Order.one_le_iff_ne_zero.2 h2)))
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk (hU.fromSpec y)) := krullDimLE_of_coheight_le hc.le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
    (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))
  have hord : ord (algebraMap _ Y.functionField a) (hU.fromSpec y) = n := by
    rw [ord_eq_iff hc ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha)]
    change Ring.ordFrac _ _ = _
    rw [Ring.ordFrac_eq_ord _ ha,
      Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ha) hn.symm]
  rw [hord, residueDegree_eq_finrank_of_algebraMap halg hy hst,
    Module.finrank_eq_length_mul_finrank_residueField
      (B := Y.presheaf.stalk (hU.fromSpec y))]
  change ((((Ring.ord _ a).toNat * _ : ℕ)) : ℤ) = _
  rw [← hn, ENat.toNat_natCast, Nat.cast_mul]

variable [Module K Γ(L, U)] [IsScalarTower K Γ(Y, U) Γ(L, U)]

/-- The sections on an affine chart modulo a non-zero one: their dimension and the finitely many
points where its order is not zero. -/
theorem finrank_quotient_span_singleton_and_finite (hL : L.IsInvertible) (hU : IsAffineOpen U)
    (halg : algebraMap K Γ(Y, U) = baseFunctions q U)
    (hfin : ∀ a : Γ(Y, U), a ≠ 0 → Module.Finite K (Γ(Y, U) ⧸ Ideal.span {a}))
    {p : Γ(L, U)} (hp : p ≠ 0) :
    (Module.finrank K (Γ(L, U) ⧸ Submodule.span Γ(Y, U) {p}) : ℤ) =
        ∑ᶠ x ∈ (U : Set Y), L.orderAt p x * q.residueDegree x ∧
      ((U : Set Y) ∩ Function.support fun x ↦ L.orderAt p x * q.residueDegree x).Finite := by
  have := nonempty_of_ne_zero hp
  have := hL.invertible_sections hU
  obtain ⟨a₀, ha₀, hspan⟩ := exists_ne_zero_forall_smul_mem_span (B := Γ(Y, U)) hp
  have := hfin a₀ ha₀
  have : Module.Finite K (Γ(L, U) ⧸ Submodule.span Γ(Y, U) {p}) :=
    have := finite_quotient_of_forall_smul_mem (k := K) _ a₀ hspan
    .equiv (Submodule.Quotient.restrictScalarsEquiv K _)
  have hy : ∀ y : PrimeSpectrum Γ(Y, U), hU.fromSpec y ∈ U := fun y ↦
    hU.range_fromSpec.le (Set.mem_range_self y)
  let (y : PrimeSpectrum Γ(Y, U)) : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨hU.fromSpec y, hy y⟩ : U)
  let := fun y : PrimeSpectrum Γ(Y, U) ↦
    ((algebraMap Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y))).comp (algebraMap K Γ(Y, U))).toAlgebra
  have : ∀ y : PrimeSpectrum Γ(Y, U),
      IsScalarTower K Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y)) := fun y ↦
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  choose φ hφ hordφ using fun y ↦ hL.exists_isLocalizedModule_stalk hU y (hy y)
  have (y : PrimeSpectrum Γ(Y, U)) :
      IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y (hy y)
  let pt : MaximalSpectrum Γ(Y, U) → PrimeSpectrum Γ(Y, U) := fun m ↦
    ⟨m.asIdeal, m.isMaximal.isPrime⟩
  have (m : MaximalSpectrum Γ(Y, U)) :
      IsLocalization m.asIdeal.primeCompl (Y.presheaf.stalk (hU.fromSpec (pt m))) :=
    hU.isLocalization_stalk' (pt m) (hy _)
  have (m : MaximalSpectrum Γ(Y, U)) : IsLocalizedModule m.asIdeal.primeCompl (φ (pt m)) :=
    hφ (pt m)
  let N := Submodule.span Γ(Y, U) {p}
  let f := fun m ↦ N.toLocalizedQuotient' (Y.presheaf.stalk (hU.fromSpec (pt m)))
    m.asIdeal.primeCompl (φ (pt m))
  have hf : ∀ m, IsLocalizedModule m.asIdeal.primeCompl (f m) := fun m ↦
    IsLocalizedModule.toLocalizedQuotient' _ _ _ N
  have hloc : ∀ m, (Module.finrank K (Y.presheaf.stalk (hU.fromSpec (pt m)) ⧸
      N.localized' (Y.presheaf.stalk (hU.fromSpec (pt m))) m.asIdeal.primeCompl (φ (pt m))) : ℤ) =
        L.orderAt p (hU.fromSpec (pt m)) * q.residueDegree (hU.fromSpec (pt m)) := fun m ↦ by
    have hN : N.localized' (Y.presheaf.stalk (hU.fromSpec (pt m))) m.asIdeal.primeCompl
        (φ (pt m)) = Ideal.span {φ (pt m) p} := by
      rw [Submodule.localized'_span, Set.image_singleton]
    have : Module.Finite K (Y.presheaf.stalk (hU.fromSpec (pt m)) ⧸ N.localized'
        (Y.presheaf.stalk (hU.fromSpec (pt m))) m.asIdeal.primeCompl (φ (pt m))) :=
      Module.Finite.of_surjective ((f m).restrictScalars K)
        (Module.surjective_of_isLocalizedModule K m.asIdeal (f m))
    rw [(hordφ _ p hp).2]
    rw [hN] at this ⊢
    exact finrank_stalk_quotient_eq hU halg hfin (pt m) (hy _) rfl (hordφ _ p hp).1
  let g : MaximalSpectrum Γ(Y, U) → Y := fun m ↦ hU.fromSpec (pt m)
  have hg : Function.Injective g := fun m m' h ↦
    MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal
      (hU.fromSpec.isOpenEmbedding.injective h))
  have hzero : ∀ x ∈ (U : Set Y), x ∉ Set.range g → L.orderAt p x * q.residueDegree x = 0 := by
    rintro x hx hnot
    obtain ⟨(y : PrimeSpectrum Γ(Y, U)), rfl⟩ : x ∈ Set.range hU.fromSpec :=
      hU.range_fromSpec.symm ▸ hx
    have hbot : y.asIdeal = ⊥ := by
      by_contra hne
      exact hnot ⟨⟨y.asIdeal, isMaximal_of_finite_quotient hfin _ hne⟩, rfl⟩
    have hc : coheight (hU.fromSpec y) ≠ 1 := fun hc ↦ by
      have h := IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal
        (Y.presheaf.stalk (hU.fromSpec y))
      rw [ringKrullDim_stalk_eq_coheight, hc, hbot, Ideal.height_bot] at h
      exact one_ne_zero (α := WithBot ℕ∞) h
    rw [(hordφ y p hp).2, ord_eq_zero_of_coheight_neq_one hc, zero_mul]
  refine ⟨?_, ((Module.finite_support_finrank (K := K) f).image g).subset fun x hx ↦ ?_⟩
  · rw [Module.finrank_eq_finsum_of_isLocalizedModule f,
      show ∀ (F : MaximalSpectrum Γ(Y, U) → ℕ), ((∑ᶠ m, F m : ℕ) : ℤ) = ∑ᶠ m, (F m : ℤ) from
        fun F ↦ (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective F,
      finsum_congr hloc, ← finsum_mem_range (f := fun x ↦ L.orderAt p x * q.residueDegree x) hg]
    refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun x ↦ and_congr_left fun hne ↦ ?_)
    refine ⟨?_, fun hx ↦ by_contra fun hnot ↦ hne (hzero x hx hnot)⟩
    rintro ⟨m, rfl⟩
    exact hy (pt m)
  · obtain ⟨m, rfl⟩ : x ∈ Set.range g := by_contra fun hnot ↦ hx.2 (hzero x hx.1 hnot)
    refine ⟨m, fun h0 ↦ hx.2 ?_, rfl⟩
    change L.orderAt p (g m) * _ = 0
    rw [← hloc]
    exact (congrArg ((↑) : ℕ → ℤ) h0).trans Nat.cast_zero

end Scheme.Modules.IsInvertible

end AlgebraicGeometry
