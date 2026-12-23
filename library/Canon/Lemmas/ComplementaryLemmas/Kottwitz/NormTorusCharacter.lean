import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Exponent
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.NormTorusSplitting
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# The torus of elements of norm one has no characters

If `√d` is not in `F`, every character over `F` of the torus of elements of norm one in `F(√d)` is
trivial.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.Kottwitz

section Exponent

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  (χ : ∀ (R : Type) [CommRing R] [Algebra F R] [Algebra Ω R] [IsScalarTower F Ω R], Rˣ →* Rˣ)
  (hχ : ∀ (R S : Type) [CommRing R] [Algebra F R] [Algebra Ω R] [IsScalarTower F Ω R]
    [CommRing S] [Algebra F S] [Algebra Ω S] [IsScalarTower F Ω S] (φ : R →ₐ[Ω] S)
    (z : Rˣ), χ S (Units.map (φ : R →* S) z) = Units.map (φ : R →* S) (χ R z))

include hχ

/-- An endomorphism of `𝔾_m` over a field is a power map. -/
theorem exists_exponent_unit : ∃ m : ℤ, ∀ z : Ωˣ, χ Ω z = z ^ m := by
  let B := AddMonoidAlgebra Ω ℤ
  let t : Bˣ := Units.map (AddMonoidAlgebra.of Ω ℤ) (toUnits (Multiplicative.ofAdd 1))
  let l : B →ₐ[Ω] B ⊗[Ω] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[Ω] B ⊗[Ω] B := Algebra.TensorProduct.includeRight
  have hlr (b : B) : l b * r b = b ⊗ₜ b :=
    (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [one_mul, mul_one])
  have h : IsGroupLikeElem Ω (χ B t : B) :=
    { counit_eq_one := by
        refine (congrArg Units.val (hχ _ _ (Bialgebra.counitAlgHom Ω B) t)).symm.trans ?_
        have h2 : Units.map (Bialgebra.counitAlgHom Ω B : B →* Ω) t = 1 :=
          Units.ext (AddMonoidAlgebra.isGroupLikeElem_of _).counit_eq_one
        rw [h2, map_one, Units.val_one]
      comul_eq_tmul_self := by
        refine (congrArg Units.val (hχ _ _ (Bialgebra.comulAlgHom Ω B) t)).symm.trans ?_
        have h2 : Units.map (Bialgebra.comulAlgHom Ω B : B →* B ⊗[Ω] B) t =
            Units.map (l : B →* B ⊗[Ω] B) t * Units.map (r : B →* B ⊗[Ω] B) t :=
          Units.ext ((AddMonoidAlgebra.isGroupLikeElem_of _).comul_eq_tmul_self.trans (hlr _).symm)
        rw [h2, map_mul, hχ, hχ]
        exact hlr _ }
  obtain ⟨m, hm⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of.1 h
  refine ⟨m.toAdd, fun z => ?_⟩
  let ψ : B →ₐ[Ω] Ω := AddMonoidAlgebra.lift Ω Ω ℤ ((Units.coeHom Ω).comp (zpowersHom Ωˣ z))
  have hψ (n : Multiplicative ℤ) : ψ (AddMonoidAlgebra.of Ω ℤ n) = ((z ^ n.toAdd : Ωˣ) : Ω) :=
    (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  have hz : Units.map (ψ : B →* Ω) t = z := Units.ext ((hψ _).trans (congrArg _ (zpow_one z)))
  have h3 := hχ _ _ ψ t
  rw [hz] at h3
  rw [h3]
  exact Units.ext ((congrArg ψ hm.symm).trans (hψ m))

end Exponent

namespace NormTorus

open Polynomial in
/-- If `a` is no square in `L`, some automorphism of a normal extension exchanges its two square
roots. -/
theorem exists_neg_conj {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Normal L Ω] {s : Ω} {a : L}
    (hs : s * s = algebraMap L Ω a) (ha : ∀ r : L, r ^ 2 ≠ a) : ∃ σ : Ω ≃ₐ[L] Ω, σ s = -s := by
  have hm : X ^ 2 - C a = minpoly L s :=
    minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two ha)
      (by simp [sq, hs]) (monic_X_pow_sub_C a two_ne_zero)
  have h : IsConjRoot L s (-s) :=
    isConjRoot_of_aeval_eq_zero (Normal.isIntegral inferInstance s) (by simp [← hm, sq, hs])
  obtain ⟨σ, h⟩ := isConjRoot_iff_exists_algEquiv.1 h.symm
  exact ⟨σ, h⟩

variable {F : Type} [Field F] {d : F} {Ω : Type} [Field Ω] [Algebra F Ω] {s : Ω}
  (hs : s * s = algebraMap F Ω d) (h2 : (2 : Ω) * s ≠ 0)
  (χ : ∀ R : CommAlgCat.{0} F, (group d).obj R →* Rˣ)
  (hχ : ∀ {R S : CommAlgCat.{0} F} (φ : R ⟶ S) (g : (group d).obj R),
    χ S (((group d).map φ).hom g) = Units.map (φ.hom : R →* S) (χ R g))

include hχ in
theorem exists_exponent : ∃ m : ℤ, ∀ y (z : Ωˣ),
    χ (.of F Ω) ((splitting d hs h2).cocharacterValue y z) =
      z ^ LinearMap.toSpanSingleton ℤ ℤ m y := by
  obtain ⟨m, hm⟩ := exists_exponent_unit (F := F) (Ω := Ω)
    (fun R _ _ _ _ => (χ (.of F R)).comp (torusEquiv d R hs h2).symm.toMonoidHom) <| by
      intro R S _ _ _ _ _ _ _ _ φ z
      refine Eq.trans (congrArg (χ (.of F S)) ((torusEquiv d S hs h2).injective ?_))
        (hχ (CommAlgCat.ofHom (φ.restrictScalars F)) ((torusEquiv d R hs h2).symm z))
      exact ((torusEquiv d S hs h2).apply_symm_apply _).trans
        ((congrArg _ ((torusEquiv d R hs h2).apply_symm_apply z).symm).trans
          (torusEquiv_map d hs h2 φ _).symm)
  refine ⟨m, fun y z => ?_⟩
  have h : (torusEquiv d Ω hs h2).symm (z ^ y) = (splitting d hs h2).cocharacterValue y z :=
    (MulEquiv.symm_apply_eq _).2 (torusEquiv_cocharacterValue d hs h2 y z).symm
  refine (congrArg (χ (.of F Ω)) h.symm).trans ((hm (z ^ y)).trans ?_)
  rw [← zpow_mul]
  rfl

/-- The automorphism of `Ω` with `√d ↦ -√d` inverts the coordinate. -/
theorem torusEquiv_conj {σ : Ω ≃ₐ[F] Ω} (hσ : σ s = -s) (g : (group d).obj (.of F Ω)) :
    torusEquiv d Ω hs h2 (((group d).map (CommAlgCat.ofHom σ.toAlgHom)).hom g) =
      (Units.map (σ : Ω →* Ω) (torusEquiv d Ω hs h2 g))⁻¹ := by
  let g' : (Units.map (QuadraticAlgebra.norm : Quadratic d Ω →* Ω)).ker := g
  have hg : g'.1.1.re + g'.1.1.im * s = torusEquiv d Ω hs h2 g :=
    (torusEquiv_apply d Ω hs h2 g').symm
  have hn : (g'.1.1 : Quadratic d Ω).norm = 1 := congrArg Units.val g'.2
  rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero] at hn
  have h3 : g'.1.1.re - g'.1.1.im * s = ((torusEquiv d Ω hs h2 g)⁻¹ : Ωˣ) :=
    Units.eq_inv_of_mul_eq_one_right <| by
      rw [← hg]
      linear_combination hn - g'.1.1.im * g'.1.1.im * hs
  rw [← map_inv]
  refine Units.ext ((torusEquiv_apply d Ω hs h2 _).trans (Eq.trans ?_ (congrArg σ h3)))
  rw [map_sub, map_mul, hσ, mul_neg, sub_neg_eq_add]
  rfl

/-- Every cocharacter of the torus is a power map in the coordinate. -/
theorem exists_cocharacter_exponent {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : GeometricSplitting (group d) Ω ι X Y) (y : Y) :
    ∃ m : ℤ, ∀ z, torusEquiv d Ω hs h2 (D.cocharacterValue y z) = z ^ m := by
  let c := D.split.rootDatum.toLinearMap.flip y
  let T (R : Type) [CommRing R] [Algebra Ω R] : Rˣ →* HopfAlgebra.Points Ω D.coord R :=
    .mk' (fun z => HopfAlgebra.torusPoint (D.split.torus : D.coord →ₐ[Ω] AddMonoidAlgebra Ω X)
      (HopfAlgebra.cocharacterPoint c z)) fun z w => by
        rw [← HopfAlgebra.torusPoint_mul]
        exact congrArg _ (MonoidHom.ext fun x => congrArg Units.val (mul_zpow z w (c x.toAdd)))
  have hT {R S : Type} [CommRing R] [Algebra Ω R] [CommRing S] [Algebra Ω S] (φ : R →ₐ[Ω] S)
      (z : Rˣ) : HopfAlgebra.pointsMap Ω D.coord φ (T R z) = T S (Units.map (φ : R →* S) z) := by
    refine (HopfAlgebra.pointsMap_torusPoint φ _ _).trans (congrArg _ (MonoidHom.ext fun x => ?_))
    exact congrArg Units.val (map_zpow (Units.map (φ : R →* S)) z (c x.toAdd))
  refine exists_exponent_unit (F := F) (Ω := Ω) (fun R _ _ _ _ =>
    (torusEquiv d R hs h2).toMonoidHom.comp ((D.points R).symm.toMonoidHom.comp (T R))) ?_
  intro R S _ _ _ _ _ _ _ _ φ z
  have h1 := D.points_map R S φ ((D.points R).symm (T R z))
  rw [(D.points R).apply_symm_apply, hT] at h1
  exact (congrArg (torusEquiv d S hs h2) ((D.points S).eq_symm_apply.2 h1).symm).trans
    (torusEquiv_map d hs h2 φ ((D.points R).symm (T R z)))

include hs h2 in
/-- The automorphism of `Ω` with `√d ↦ -√d` inverts the cocharacters of the torus. -/
theorem neg_mem_cocharacterGalois {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : GeometricSplitting (group d) Ω ι X Y)
    {σ : Ω ≃ₐ[F] Ω} (hσ : σ s = -s) : LinearEquiv.neg ℤ ∈ D.cocharacterGalois := by
  refine Subgroup.subset_closure ⟨σ, fun y => ⟨1, fun z => ?_⟩⟩
  rw [one_mul, inv_one, mul_one]
  refine (torusEquiv d Ω hs h2).injective ((torusEquiv_conj hs h2 hσ _).trans ?_)
  obtain ⟨m, hm⟩ := exists_cocharacter_exponent hs h2 D y
  have h : D.cocharacterValue (-y) z = D.cocharacterValue y z⁻¹ := by
    refine congrArg (fun t => (D.points Ω).symm (HopfAlgebra.torusPoint _ t))
      (MonoidHom.ext fun x => congrArg Units.val ?_)
    change z ^ D.split.rootDatum.toLinearMap.flip (-y) x.toAdd =
      z⁻¹ ^ D.split.rootDatum.toLinearMap.flip y x.toAdd
    rw [map_neg, LinearMap.neg_apply, zpow_neg, inv_zpow]
  rw [hm, map_zpow]
  refine Eq.trans ?_ ((congrArg (torusEquiv d Ω hs h2) h).trans (hm _)).symm
  have hw : Units.map (σ : Ω →* Ω) (Units.map (σ.symm : Ω →* Ω) z) = z :=
    Units.ext (σ.apply_symm_apply z)
  rw [hw, inv_zpow]

include hs h2 in
/-- The group `π₁(T)_Γ` of the torus is killed by `2`. -/
theorem two_smul_eq_zero {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : GeometricSplitting (group d) Ω ι X Y)
    {σ : Ω ≃ₐ[F] Ω} (hσ : σ s = -s) (a : D.FundamentalCoinvariants) : (2 : ℤ) • a = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ a
  rw [← map_smul]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ?_)
  have h := Representation.Coinvariants.sub_mem_ker (ρ := D.cocharacterGaloisRep)
    ⟨_, neg_mem_cocharacterGalois hs h2 D hσ⟩ (-y)
  have h' : (2 : ℤ) • y = - -y - -y := by rw [neg_neg, sub_neg_eq_add, two_smul]
  rwa [h']

/-- The torus has no cocharacter over a field `L` without square root of `d`. -/
theorem eq_zero_of_rational [Infinite Ω] {σ : Ω ≃ₐ[F] Ω} (hσ : σ s = -s)
    {c : Ωˣ → (group d).obj (.of F Ω)}
    (hc : ∀ z, ((group d).map (CommAlgCat.ofHom σ.toAlgHom)).hom (c z) =
      c (Units.map (σ : Ω →* Ω) z)) {y : ℤ} (hy : (splitting d hs h2).IsConjCocharacter c y) :
    y = 0 := by
  obtain ⟨g, hg⟩ := hy
  let e : (group d).obj (.of F Ω) ≃* Ωˣ := torusEquiv d Ω hs h2
  have h (z : Ωˣ) : e (c z) = z ^ y := by
    rw [hg, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    exact torusEquiv_cocharacterValue d hs h2 y z
  have h3 (w : Ωˣ) : w ^ (2 * y) = 1 := by
    have hw : Units.map (σ : Ω →* Ω) (Units.map (σ.symm : Ω →* Ω) w) = w :=
      Units.ext (σ.apply_symm_apply w)
    have h1 := (torusEquiv_conj hs h2 hσ (c (Units.map (σ.symm : Ω →* Ω) w))).symm.trans
      (congrArg e (hc _))
    rw [hw, h] at h1
    have h4 := congrArg (Units.map (σ : Ω →* Ω)) (h (Units.map (σ.symm : Ω →* Ω) w))
    rw [map_zpow, hw] at h4
    have h5 : (w ^ y)⁻¹ = w ^ y := (congrArg (·⁻¹) h4).symm.trans h1
    rw [two_mul, zpow_add]
    exact inv_eq_iff_mul_eq_one.1 h5
  have := eq_zero_of_zpow_eq_one h3
  omega

include hs h2 hχ in
/-- Every character of the torus is trivial. -/
theorem character_eq_one [Infinite Ω] {σ : Ω ≃ₐ[F] Ω} (hσ : σ s = -s) {L : Type} [Field L]
    [Algebra F L] [Algebra L Ω] [IsScalarTower F L Ω] (b : (group d).obj (.of F L)) :
    χ (.of F L) b = 1 := by
  obtain ⟨m, hm⟩ := exists_exponent hs h2 χ hχ
  have h := exponent_galois (splitting d hs h2) χ hχ _ hm (neg_mem_cocharacterGalois hs h2 _ hσ) 1
  have hm0 : m = 0 := by
    have h' : (-1) * m = 1 * m := h
    omega
  refine Units.map_injective (f := (algebraMap L Ω : L →* Ω)) (algebraMap L Ω).injective ?_
  rw [map_one]
  refine (hχ (CommAlgCat.ofHom (IsScalarTower.toAlgHom F L Ω)) b).symm.trans ?_
  have hg (g : (group d).obj (.of F Ω)) : χ (.of F Ω) g = 1 := by
    have h1 : g = (splitting d hs h2).cocharacterValue 1 (torusEquiv d Ω hs h2 g) :=
      (torusEquiv d Ω hs h2).injective ((zpow_one _).symm.trans
        (torusEquiv_cocharacterValue d hs h2 1 _).symm)
    rw [h1, hm, hm0, LinearMap.toSpanSingleton_zero, LinearMap.zero_apply, zpow_zero]
  exact hg _

end NormTorus

end ComplementaryLemmas.Kottwitz
