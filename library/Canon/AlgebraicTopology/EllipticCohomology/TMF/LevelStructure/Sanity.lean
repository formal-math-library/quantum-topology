import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Sanity
import Canon.AlgebraicTopology.EllipticCohomology.TMF.LevelStructure
import Canon.Lemmas.ComplementaryLemmas.EllipticCohomology.InverseImage
import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.LocalizedFamily
import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.OrdinaryFamily
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.RingHom.FinitePresentation

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
  SemiCartesianMonoidalCategory

open scoped MonObj TensorProduct

namespace AlgebraicGeometry.EllipticCurve

attribute [local instance] EllipticCurve.grpObj

/-- The trivial `Γ₁(1)`-structure `ℤ/1 → E(R)` on an elliptic curve. -/
def gammaOneOneLevel {R : CommRingCat.{u}} (E : EllipticCurve R) :
    LevelHom (ZMod 1) E.obj.right where
  toHom := 1
  injective _ _ _ _ _ _ :=
    haveI : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
    Multiplicative.toAdd.injective (Subsingleton.elim _ _)

/-- Every object `(R, E)` of `U` lifts to the étale site of `M_ell(Γ₁(1))`: `M_ell(Γ₁(1)) = M_ell`
on objects, so `TMF₁(1)` is taken over all of `U`. Fails if the level site ignores `Γ` (a `Γ(1)`-
structure is not a homomorphism from `ℤ/1`) or demands more than the level structure.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
theorem levelEtaleSite_gamma1_one_forget_surjective :
    Function.Surjective (LevelEtaleSite.forget.{u} LevelType.gamma1 1).obj := fun X =>
  ⟨⟨⟨X.obj, by simp, gammaOneOneLevel X.obj.E⟩, X.property⟩, rfl⟩

/-- `M_ell(Γ₁(1)) → M_ell` is full on étale sites: every cartesian map of curves carries the
trivial level structure to itself, because the level structure is the zero section. Fails if the
level site ignores `Γ` or if compatibility of level structures is not checked against the zero
section.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
theorem levelEtaleSite_gamma1_one_forget_full (X Y : LevelEtaleSite.{u} LevelType.gamma1 1)
    (f : (LevelEtaleSite.forget LevelType.gamma1 1).obj X ⟶
      (LevelEtaleSite.forget LevelType.gamma1 1).obj Y) :
    ∃ g : X ⟶ Y, (LevelEtaleSite.forget LevelType.gamma1 1).map g = f := by
  have one_eq (Z : LevelEtaleSite.{u} LevelType.gamma1 1) :
      (1 : 𝟙_ (Over (Spec Z.obj.toTotal.R)) ⟶ Z.obj.toTotal.E.obj.right) =
        Z.obj.toTotal.E.obj.hom := by
    show toUnit _ ≫ _ = _
    rw [toUnit_unit, Category.id_comp]
    exact Classical.choose_spec Z.obj.toTotal.E.property.2.2.2
  have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨ObjectProperty.homMk (WithLevel.Hom.mk f.hom fun a => ?_), rfl⟩
  obtain rfl : a = 1 := Multiplicative.toAdd.injective (Subsingleton.elim _ _)
  rw [map_one, map_one, one_eq X, one_eq Y]
  exact f.hom.zero_comp

/-- The trivial level structure `A → E(R)` on an elliptic curve, `A` trivial. -/
def subsingletonLevel (A : Type) [AddCommGroup A] [Subsingleton A] {R : CommRingCat.{u}}
    (E : EllipticCurve R) : LevelHom A E.obj.right where
  toHom := 1
  injective _ _ _ _ _ _ := Multiplicative.toAdd.injective (Subsingleton.elim _ _)

/-- A point of `E` is the zero point exactly when it factors through the zero section. -/
theorem eq_one_iff_factors {R : CommRingCat.{u}} (E : EllipticCurve R) (T : Over (Spec R))
    (x : T ⟶ E.obj.right) : x = 1 ↔ ∃ y, y ≫ E.obj.hom.left = x.left := by
  have one_eq : (1 : 𝟙_ (Over (Spec R)) ⟶ E.obj.right) = E.obj.hom := by
    show toUnit _ ≫ _ = _
    rw [toUnit_unit, Category.id_comp]
    exact Classical.choose_spec E.property.2.2.2
  have hT : (1 : T ⟶ E.obj.right) = toUnit T ≫ E.obj.hom := by
    rw [← one_eq]; rfl
  have hu : (toUnit T).left = T.hom := by
    simp
  have he : E.obj.hom.left ≫ E.obj.right.hom = 𝟙 _ := by
    simp
  rw [hT]
  constructor
  · rintro rfl
    exact ⟨(toUnit T).left, rfl⟩
  · rintro ⟨y, hy⟩
    have hy' : y = T.hom := by
      have := congrArg (· ≫ E.obj.right.hom) hy
      simpa [reassoc_of% he] using this
    ext
    rw [← hy, hy', Over.comp_left, hu]

/-- The zero section of `E` as a cyclic subgroup scheme of order `1` (a `Γ₀(1)`-structure).
-/
def zeroSectionSubgroup {R : CommRingCat.{u}} (E : EllipticCurve R) :
    CyclicSubgroupScheme 1 E.obj.right where
  sub := (𝟙_ (Over (Spec R))).left
  incl := E.obj.hom.left
  isClosedImmersion := by
    have he : E.obj.hom.left ≫ E.obj.right.hom = 𝟙 _ := by simp
    have : IsSeparated E.obj.right.hom := E.property.1.toIsSeparated
    have : IsClosedImmersion (E.obj.hom.left ≫ E.obj.right.hom) := by
      rw [he]; infer_instance
    exact IsClosedImmersion.of_comp _ E.obj.right.hom
  isFinite := by
    have he : E.obj.hom.left ≫ E.obj.right.hom = 𝟙 _ := by simp
    rw [he]; infer_instance
  etale := by
    have he : E.obj.hom.left ≫ E.obj.right.hom = 𝟙 _ := by simp
    rw [he]; infer_instance
  isSubgroup T := ⟨⊥, fun x => Subgroup.mem_bot.trans (eq_one_iff_factors E T x)⟩
  cyclic K _ _ s := ⟨1, orderOf_one, fun x => by
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot, eq_one_iff_factors]⟩

/-- At level one all three families are trivial: for each `k`, every object `(R, E)` of `U` lifts
to the étale site of `M_ell(Γ_k(1))` (with the zero section for `Γ₀(1)`, the trivial homomorphism
for `Γ₁(1)` and `Γ(1)`), so `TMF₀(1)`, `TMF₁(1)` and `TMF(1)` are taken over all of `U`. Fails if
`toLevelType` sends a family to a level type that is not trivial at `N = 1`.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n. -/
theorem _root_.AlgebraicGeometry.LevelType.Kind.levelEtaleSite_one_forget_surjective
    (k : LevelType.Kind) :
    Function.Surjective (LevelEtaleSite.forget.{u} k.toLevelType 1).obj := by
  intro X
  have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  cases k
  · exact ⟨⟨⟨X.obj, by simp, zeroSectionSubgroup X.obj.E⟩, X.property⟩, rfl⟩
  · exact ⟨⟨⟨X.obj, by simp, subsingletonLevel (ZMod 1) X.obj.E⟩, X.property⟩, rfl⟩
  · exact ⟨⟨⟨X.obj, by simp, subsingletonLevel (ZMod 1 × ZMod 1) X.obj.E⟩, X.property⟩, rfl⟩

/-- A `Γ(N)`-structure `ℓ : (ℤ/N)² → E` restricts to the `Γ₁(N)`-structure `a ↦ ℓ(a, 0)`.
-/
def gammaToGammaOne (N : ℕ) : LevelEtaleSite (LevelType.Kind.gamma.toLevelType.{u}) N ⥤
    LevelEtaleSite (LevelType.Kind.gamma1.toLevelType.{u}) N where
  obj X := ⟨⟨X.obj.toTotal, X.obj.isUnit,
    { toHom := (X.obj.level : LevelHom (ZMod N × ZMod N) _).toHom.comp
        (AddMonoidHom.inl (ZMod N) (ZMod N)).toMultiplicative
      injective K _ s a b h := by
        have := (X.obj.level : LevelHom (ZMod N × ZMod N) _).injective K s h
        simpa using this }⟩, X.property⟩
  map f := ObjectProperty.homMk ⟨f.hom.hom, fun a => f.hom.compat (Multiplicative.ofAdd
    (Multiplicative.toAdd a, 0))⟩

/-- A `Γ(N)`-structure induces a `Γ₁(N)`-structure: there is a functor from the étale site of
`M_ell(Γ(N))` to that of `M_ell(Γ₁(N))` over `U` (the map `M_ell(Γ(N)) → M_ell(Γ₁(N))`). Fails if
`toLevelType` swaps `gamma1` and `gamma`, or sends `gamma` to `Γ₀`.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n. -/
theorem _root_.AlgebraicGeometry.LevelType.Kind.exists_gamma_gamma1_comp_forget (N : ℕ) :
    ∃ F : LevelEtaleSite (LevelType.Kind.gamma.toLevelType.{u}) N ⥤
        LevelEtaleSite (LevelType.Kind.gamma1.toLevelType.{u}) N,
      F ⋙ LevelEtaleSite.forget _ N = LevelEtaleSite.forget _ N :=
  ⟨gammaToGammaOne N, rfl⟩

/-- `M_ell(Γ(0))` lives over the zero ring: `N = 0` is inverted on every object of its étale site,
so `TMF(Γ, 0)` is sections over zero rings only. Fails if the level site forgets that `N` is
inverted (e.g. is built from `M_ell(Γ(1))` for every `N`).
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
theorem levelEtaleSite_zero_subsingleton (Γ : ℕ → LevelType.{u})
    (X : LevelEtaleSite.{u} Γ 0) : Subsingleton X.obj.toTotal.R := by
  have h := X.obj.isUnit
  rw [Nat.cast_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

/-- `M_ell[1/0]` lives over the zero ring: every object of the étale site of `M_ell[1/0]` has zero
ring, so `TMF[1/0] = O^top(∅)`. Fails if `n` is not inverted in the site of `M_ell[1/n]`.
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
theorem etaleSiteAway_zero_subsingleton (X : EtaleSiteAway.{u} 0) : Subsingleton X.obj.obj.R := by
  have h := X.property
  rw [Nat.cast_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

/-- `M_ell[1/1] = M_ell`: every object of `U` lies in the étale site of `M_ell[1/1]`, so
`TMF[1/1] = TMF`. Fails if the site of `M_ell[1/n]` excludes the zero ring or inverts more.
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
theorem etaleSiteAway_one_surjective :
    Function.Surjective (ObjectProperty.ι _ : EtaleSiteAway.{u} 1 ⥤ EtaleSite.{u}).obj :=
  fun X => ⟨⟨X, by simp⟩, rfl⟩

open ComplementaryLemmas.EllipticModuli

/-- Étale objects pull back to étale objects: a curve whose base ring is formally étale over that of
a curve of the étale site of `M_ell`, and finitely presented over `ℤ_(p)`, is étale over
`(M_ell)_{ℤ(p)}`. Fails if finite presentation is asked over `ℤ`.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.localizedAt_of_formallyEtale {p : ℕ} [Fact p.Prime] {X : Total.{u}}
    (hX : IsEtaleClassified X) {Y : LocalizedAt.{u} p} (f : Y.obj ⟶ X)
    (hf : f.ring.hom.FormallyEtale)
    (hY : ∃ φ : Localization.AtPrime (Ideal.span {(p : ℤ)}) →+* Y.obj.R, φ.FinitePresentation) :
    EtaleSite.localizedAt p Y := by
  refine ⟨hY, fun A B q hq hk g => ?_⟩
  obtain ⟨h, hh, hu⟩ := existsUnique_lift_of_formallyEtale hX f hf q.hom hq hk g.hom
  exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh, fun k hk =>
    ObjectProperty.hom_ext _ (hu k.hom (congrArg (·.hom) hk))⟩

/-- A prime `ℓ ≠ p` is invertible in `ℤ_(p)`. -/
theorem isUnit_localizationAtPrime {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≠ p) :
    IsUnit (ℓ : Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have := IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)}))
    (⟨ℓ, fun hm => h ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).1
      (Int.natCast_dvd_natCast.1 (Ideal.mem_span_singleton.1 hm))).symm⟩ :
      (Ideal.span {(p : ℤ)}).primeCompl)
  rwa [map_natCast] at this

/-- The pullback of a curve `(R, E)` of the étale site to `R ⊗ S`, for a formally étale
`ℤ`-algebra `S` finitely presented over `ℤ_(p)`, is étale over `(M_ell)_{ℤ(p)}`. -/
theorem EtaleSite.exists_localizedAt {p : ℕ} [Fact p.Prime] {X : Total.{0}}
    (hX : IsEtaleClassified X) {S : Type} [CommRing S] (hS : (Int.castRingHom S).FormallyEtale)
    {φ : Localization.AtPrime (Ideal.span {(p : ℤ)}) →+* S} (hφ : φ.FinitePresentation) :
    ∃ Y : LocalizedAt.{0} p, EtaleSite.localizedAt p Y ∧ Nonempty (S →+* Y.obj.R) ∧
      ∀ (K : Type) [CommRing K], (X.R →+* K) → (S →+* K) → Nonempty (Y.obj.R →+* K) := by
  have : Algebra.FormallyEtale ℤ S := RingHom.formallyEtale_algebraMap.1 hS
  obtain ⟨Y, -, _, hfp, hK, hl⟩ := exists_tensor hX S
  refine ⟨⟨Y, fun ℓ hℓ hne => ?_⟩, ⟨⟨(algebraMap S Y.R).comp φ,
    (RingHom.finitePresentation_algebraMap.2 hfp).comp hφ⟩, fun A B q hq hk g => ?_⟩,
    ⟨algebraMap S Y.R⟩, fun K _ α β => ?_⟩
  · have := (isUnit_localizationAtPrime hℓ hne).map ((algebraMap S Y.R).comp φ)
    rwa [map_natCast] at this
  · obtain ⟨h, hh, hu⟩ := hl q.hom hq hk g.hom
    exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh, fun k hk =>
      ObjectProperty.hom_ext _ (hu k.hom (congrArg (·.hom) hk))⟩
  · let := β.toAlgebra
    exact (hK K ⟨α⟩).map (·.toRingHom)

/-- `ℤ_(p)` is formally étale over `ℤ`. -/
theorem formallyEtale_localizationAtPrime (p : ℕ) [Fact p.Prime] :
    (Int.castRingHom (Localization.AtPrime (Ideal.span {(p : ℤ)}))).FormallyEtale := by
  rw [Subsingleton.elim (Int.castRingHom _) (algebraMap ℤ _)]
  exact RingHom.formallyEtale_algebraMap.2
    (.of_isLocalization (Ideal.span {(p : ℤ)}).primeCompl)

/-- A homomorphism from `ℤ_(p)` to a field in which the integers prime to `p` are not zero.
-/
theorem nonempty_localizationAtPrime_ringHom {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (h : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → (n : K) ≠ 0) :
    Nonempty (Localization.AtPrime (Ideal.span {(p : ℤ)}) →+* K) :=
  ⟨IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom K) fun n =>
    (h _ fun hn => n.2 (Ideal.mem_span_singleton.2 hn)).isUnit⟩

open FurtherNotions.WeierstrassScheme.Deuring in
/-- The étale site of `(M_ell)_{ℤ(p)}` has curves in characteristic zero, with fibres in
characteristic `p` for `p ≠ 3`: the family `y² + 3bxy + y = x³` over `ℤ_(p)[b][1/3(b³ - 1)]`. Fails
if `R` is to be finitely presented over `ℤ`: then `p` is nilpotent in `R`.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.exists_localizedAt_charZero (p : ℕ) [hp : Fact p.Prime] :
    ∃ X : LocalizedAt.{0} p, EtaleSite.localizedAt p X ∧ CharZero X.obj.R ∧
      (p ≠ 3 → ¬ IsUnit (p : X.obj.R)) := by
  obtain ⟨Y, hY, -, h⟩ := exists_localizedAt isEtaleClassified_family
    (formallyEtale_localizationAtPrime p) (.id _)
  refine ⟨Y, hY, ?_, fun hp3 hu => ?_⟩
  · obtain ⟨φ, -⟩ := exists_parameter_eq (0 : ℚ) (by simp)
    obtain ⟨ψ⟩ := nonempty_localizationAtPrime_ringHom (p := p) (K := ℚ) fun n hn h0 =>
      hn (Int.cast_eq_zero.1 h0 ▸ dvd_zero _)
    obtain ⟨χ⟩ := h ℚ φ ψ
    exact χ.charZero
  · have h3 : (3 : ZMod p) ≠ 0 := fun h0 => hp3 ((Nat.prime_dvd_prime_iff_eq hp.out
      Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h0)))
    obtain ⟨φ, -⟩ := exists_parameter_eq (0 : ZMod p) (by simpa using h3)
    obtain ⟨ψ⟩ := nonempty_localizationAtPrime_ringHom (p := p) (K := ZMod p) fun n hn => by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨χ⟩ := h (ZMod p) φ ψ
    have := hu.map χ
    rw [map_natCast, ZMod.natCast_self] at this
    exact not_isUnit_zero this

/-- `ℤ_(p)`, as a ring without a choice of its `ℤ`-algebra structure. -/
lemma isLocalization_atPrime_int (p : ℕ) [Fact p.Prime] :
    @IsLocalization.AtPrime ℤ _ (Localization.AtPrime (Ideal.span {(p : ℤ)})) _
      (Ring.toIntAlgebra _) (Ideal.span {(p : ℤ)}) _ := by
  rw [Subsingleton.elim (Ring.toIntAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})))
    OreLocalization.instAlgebra]
  exact Localization.isLocalization

/-- The étale site of `(M^ord_ell)_{ℤ(2)}` has a curve over a ring in which `2` is neither nilpotent
nor invertible: `y² + 3bxy + y = x³` over `ℤ_(2)[b][1/b(b³ - 1)]`.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.exists_ordinary_two : ∃ X : LocalizedAt.{0} 2, EtaleSite.ordinary 2 X ∧
    ¬ IsNilpotent ((2 : ℕ) : X.obj.R) ∧ ¬ IsUnit ((2 : ℕ) : X.obj.R) := by
  have := isLocalization_atPrime_int 2
  obtain ⟨Y, _, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ComplementaryLemmas.EllipticModuli.exists_ordinary_family
    (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))
  refine ⟨⟨Y, h₂⟩, ⟨⟨⟨algebraMap _ _, RingHom.finitePresentation_algebraMap.2 h₁⟩,
    fun A B q hq hk g => ?_⟩, h₆⟩, h₃, h₄⟩
  obtain ⟨h, hh, hu⟩ := h₅ q.hom hq hk g.hom
  exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh, fun k hk =>
    ObjectProperty.hom_ext _ (hu _ (congrArg (·.hom) hk))⟩

/-- Not every curve étale over `(M_ell)_{ℤ(2)}` is ordinary: `y² + 3bxy + y = x³` over
`ℤ_(2)[b][1/(b³ - 1)]` has the member `y² + y = x³` in characteristic two.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.exists_localizedAt_not_ordinary_two :
    ∃ X : LocalizedAt.{0} 2, EtaleSite.localizedAt 2 X ∧ ¬ EtaleSite.ordinary 2 X := by
  have := isLocalization_atPrime_int 2
  obtain ⟨Y, _, h₁, h₂, h₅, Z, f, hZ, hc, h₆⟩ :=
    ComplementaryLemmas.EllipticModuli.exists_supersingular_family
      (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))
  refine ⟨⟨Y, h₂⟩, ⟨⟨algebraMap _ _, RingHom.finitePresentation_algebraMap.2 h₁⟩,
    fun A B q hq hk g => ?_⟩, fun h => h₆ (h.2 Z f hZ hc)⟩
  obtain ⟨h, hh, hu⟩ := h₅ q.hom hq hk g.hom
  exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh, fun k hk =>
    ObjectProperty.hom_ext _ (hu _ (congrArg (·.hom) hk))⟩

/-- A family that is constant in a parameter is not étale over `(M_ell)_{ℤ(p)}`: for `(R, E)` with
`R ≠ 0`, the pullback of `E` to `R[t]` extends from `t = 0` to the dual numbers both by `t = 0` and
by `t = ε`. Fails if the extension along thickenings is not unique.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.not_localizedAt_polynomial {p : ℕ} [Fact p.Prime] {X Y : LocalizedAt.{u} p}
    [Nontrivial X.obj.R] (c : Y ⟶ X) (e : Y.obj.R ≃+* Polynomial X.obj.R)
    (he : e.toRingHom.comp c.hom.ring.hom = Polynomial.C) : ¬ EtaleSite.localizedAt p Y := by
  intro h
  let D := DualNumber X.obj.R
  obtain ⟨E, a, ha⟩ := Total.exists_baseChange X.obj (CommRingCat.ofHom (algebraMap X.obj.R D))
  let A : LocalizedAt.{u} p := ⟨⟨.of D, E⟩, fun ℓ hℓ hne => by
    have := (X.property ℓ hℓ hne).map (algebraMap X.obj.R D)
    rwa [map_natCast] at this⟩
  let π : D →+* X.obj.R := (TrivSqZeroExt.fstHom X.obj.R X.obj.R X.obj.R).toRingHom
  obtain ⟨q, ⟨hq, hqa⟩, -⟩ := Total.existsUnique_hom a (𝟙 X.obj) (CommRingCat.ofHom π) (by
    rw [ha]
    rfl)
  have hs : Function.Surjective q.ring.hom := by
    rw [hq]
    exact TrivSqZeroExt.fst_surjective
  have hk : RingHom.ker q.ring.hom ^ 2 = ⊥ := by
    rw [hq]
    exact TrivSqZeroExt.kerIdeal_sq X.obj.R X.obj.R
  let σ (s : D) : Y.obj.R →+* D := (Polynomial.eval₂RingHom (algebraMap X.obj.R D) s).comp
    e.toRingHom
  have hσ (s : D) : (σ s).comp c.hom.ring.hom = algebraMap X.obj.R D := by
    rw [RingHom.comp_assoc, he]
    exact RingHom.ext fun x => Polynomial.eval₂_C _ _
  have key (s : D) : ∃ k : A.obj ⟶ Y.obj, k.ring = CommRingCat.ofHom (σ s) ∧ k ≫ c.hom = a :=
    (Total.existsUnique_hom c.hom a _ (by
      rw [ha]
      exact CommRingCat.hom_ext (hσ s))).exists
  obtain ⟨k₀, hk₀, hka₀⟩ := key 0
  obtain ⟨k₁, hk₁, hka₁⟩ := key DualNumber.eps
  have hqk : q ≫ k₀ = q ≫ k₁ := (Total.existsUnique_hom c.hom (𝟙 X.obj) (q ≫ k₁).ring (by
    rw [← hqa, ← hka₁]; rfl)).unique ⟨by
      change k₀.ring ≫ q.ring = k₁.ring ≫ q.ring
      rw [hk₀, hk₁, hq]
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      change π (Polynomial.eval₂ _ _ (e x)) = π (Polynomial.eval₂ _ _ (e x))
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1, by rw [Category.assoc, hka₀, hqa]⟩ ⟨rfl, by rw [Category.assoc, hka₁, hqa]⟩
  have := (h.2 (A := A) (B := X) (ObjectProperty.homMk q) hs hk
    (ObjectProperty.homMk (q ≫ k₁))).unique
    (y₁ := ObjectProperty.homMk k₀) (y₂ := ObjectProperty.homMk k₁)
    (ObjectProperty.hom_ext _ hqk) rfl
  have h01 : σ 0 = σ DualNumber.eps := by
    have := congrArg (fun k => k.hom.ring.hom) this
    change k₀.ring.hom = k₁.ring.hom at this
    rwa [hk₀, hk₁] at this
  have := RingHom.congr_fun h01 (e.symm Polynomial.X)
  change Polynomial.eval₂ _ _ (e (e.symm _)) = Polynomial.eval₂ _ _ (e (e.symm _)) at this
  rw [e.apply_symm_apply, Polynomial.eval₂_X, Polynomial.eval₂_X] at this
  exact one_ne_zero (congrArg TrivSqZeroExt.snd this).symm

/-- The ordinary locus lies in `(M_ell)_{ℤ(p)}`: `TMF_(p) → TMF^ord_(p)` is a restriction to an
open substack. Fails if the ordinary locus is not taken inside the étale site of `(M_ell)_{ℤ(p)}`.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.ordinary_le_localizedAt (p : ℕ) [Fact p.Prime] :
    EtaleSite.ordinary.{u} p ≤ EtaleSite.localizedAt p := inf_le_left

/-- A `ℤ_(p)`-local object on which `p` is invertible is ordinary (no fibre of characteristic
`p`): `M_ell ⊗ ℚ ⊂ M^ord_ell`. Fails if the ordinary locus is replaced by the supersingular one or
required of every fibre.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.ordinary_of_isUnit {p : ℕ} [Fact p.Prime] {X : LocalizedAt.{u} p}
    (h : EtaleSite.localizedAt p X) (hp : IsUnit (p : X.obj.R)) : EtaleSite.ordinary p X := by
  refine ⟨h, fun Y f hY hc => ?_⟩
  have := hc
  have hu : IsUnit (p : Y.R) := by simpa using hp.map f.ring.hom
  rw [CharP.cast_eq_zero, isUnit_zero_iff] at hu
  obtain ⟨a, b, hab⟩ := hY.exists_pair_ne
  exact absurd ((subsingleton_of_zero_eq_one hu).elim a b) hab

open FurtherNotions.WeierstrassScheme.Deuring in
/-- The étale site of `(M^ord_ell)_{ℤ(p)}` has curves in characteristic zero: the family
`y² + 3bxy + y = x³` with `p` inverted. Fails if `R` is to be finitely presented over `ℤ`: then `p`
is nilpotent in `R`.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.exists_ordinary_charZero (p : ℕ) [hp : Fact p.Prime] :
    ∃ X : LocalizedAt.{0} p, EtaleSite.ordinary p X ∧ CharZero X.obj.R := by
  let Z := Localization.AtPrime (Ideal.span {(p : ℤ)})
  let S := Localization.Away (p : Z)
  have hS : (algebraMap Z S).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.2 (.of_isLocalization (.powers (p : Z)))
  have hφ : (algebraMap Z S).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.2 (IsLocalization.Away.finitePresentation (p : Z))
  obtain ⟨Y, hY, ⟨j⟩, h⟩ := exists_localizedAt (p := p) isEtaleClassified_family (S := S)
    (Subsingleton.elim ((algebraMap Z S).comp (Int.castRingHom Z)) (Int.castRingHom S) ▸
      (formallyEtale_localizationAtPrime p).comp hS) hφ
  refine ⟨Y, ordinary_of_isUnit hY ?_, ?_⟩
  · have := (IsLocalization.Away.algebraMap_isUnit (S := S) (p : Z)).map j
    rwa [map_natCast, map_natCast] at this
  · obtain ⟨φ, -⟩ := exists_parameter_eq (0 : ℚ) (by simp)
    obtain ⟨ψ⟩ := nonempty_localizationAtPrime_ringHom (p := p) (K := ℚ) fun n hn h0 =>
      hn (Int.cast_eq_zero.1 h0 ▸ dvd_zero _)
    obtain ⟨χ⟩ := h ℚ φ (IsLocalization.Away.lift (g := ψ) (p : Z) (by
      rw [map_natCast]
      exact (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit))
    exact χ.charZero

/-- Over a field of characteristic `p`, an object of the ordinary locus is an ordinary curve.
Fails if the ordinary condition is dropped (the ordinary locus taken to be all of `(M_ell)_{ℤ(p)}`).
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem EtaleSite.isOrdinary_of_ordinary {p : ℕ} [Fact p.Prime] {X : LocalizedAt.{u} p}
    (hX : IsField X.obj.R) (hc : CharP X.obj.R p) (h : EtaleSite.ordinary p X) :
    X.obj.E.IsOrdinary p :=
  h.2 X.obj (𝟙 _) hX hc

end AlgebraicGeometry.EllipticCurve

namespace EInfinityModel

variable (M : EInfinityModel.{u})

/-- `Q ⋙ const_J ≅ const_J ⋙ Q_J`, the isomorphism lifting `constLocalizedOn J`. -/
def constLocalizedOnIso (J : Type*) [Category* J] :
    M.W.Q ⋙ M.constLocalizedOn J ≅ Functor.const J ⋙ (M.W.functorCategory J).Q :=
  letI : Localization.Lifting M.W.Q M.W (Functor.const J ⋙ (M.W.functorCategory J).Q)
    (M.constLocalizedOn J) := Localization.liftingLift _ _ _
  Localization.Lifting.iso M.W.Q M.W _ _

/-- `Q_K ⋙ π^* ≅ π^* ⋙ Q_J`, the isomorphism lifting `precompLocalized π`. -/
def precompLocalizedIso {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K) :
    (M.W.functorCategory K).Q ⋙ M.precompLocalized π ≅
      (Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q :=
  letI : Localization.Lifting (M.W.functorCategory K).Q (M.W.functorCategory K)
    ((Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q)
    (M.precompLocalized π) := Localization.liftingLift _ _ _
  Localization.Lifting.iso _ (M.W.functorCategory K) _ _

/-- `constPrecompIso π` on the localization of an object. -/
theorem constPrecompIso_inv_app {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K)
    (x : M.Obj) :
    (M.constPrecompIso π).inv.app (M.W.Q.obj x) =
      (M.constLocalizedOnIso J).hom.app x ≫
        (M.precompLocalizedIso π).inv.app ((Functor.const K).obj x) ≫
          (M.precompLocalized π).map ((M.constLocalizedOnIso K).inv.app x) := by
  dsimp only [constPrecompIso, Localization.liftNatIso, constLocalizedOnIso,
    precompLocalizedIso]
  erw [Localization.liftNatTrans_app]
  have hcc : (Functor.constCompWhiskeringLeftIso J π).inv.app x =
      𝟙 ((Functor.const J).obj x) := by
    ext; simp [Functor.constCompWhiskeringLeftIso]
  simp [hcc]
  rfl

end EInfinityModel

namespace ComplementaryLemmas

variable {M : EInfinityModel.{u}}

/-- Restriction of homotopy limits along the identity is the identity. -/
theorem homotopyLimitRes_id {K : Type*} [Category* K] (F : K ⥤ M.Obj)
    [(M.constLocalizedOn K).IsLeftAdjoint] : homotopyLimitRes (𝟭 K) F = 𝟙 (homotopyLimit F) := by
  let _ : Localization.Lifting (M.W.functorCategory K).Q (M.W.functorCategory K)
      ((Functor.whiskeringLeft K K M.Obj).obj (𝟭 K) ⋙ (M.W.functorCategory K).Q)
      (M.precompLocalized (𝟭 K)) := Localization.liftingLift _ _ _
  let _ : Localization.Lifting M.W.Q M.W (Functor.const K ⋙ (M.W.functorCategory K).Q)
      (M.constLocalizedOn K) := Localization.liftingLift _ _ _
  let θ : M.precompLocalized (𝟭 K) ⟶ 𝟭 _ := Localization.liftNatTrans
    (M.W.functorCategory K).Q (M.W.functorCategory K)
    ((Functor.whiskeringLeft K K M.Obj).obj (𝟭 K) ⋙ (M.W.functorCategory K).Q)
    (M.W.functorCategory K).Q _ _ (𝟙 _)
  have hθ (F : K ⥤ M.Obj) : θ.app ((M.W.functorCategory K).Q.obj F) =
      (Localization.Lifting.iso (M.W.functorCategory K).Q (M.W.functorCategory K)
        ((Functor.whiskeringLeft K K M.Obj).obj (𝟭 K) ⋙ (M.W.functorCategory K).Q)
        (M.precompLocalized (𝟭 K))).hom.app F := by
    simp [θ, Localization.liftNatTrans_app, Localization.Lifting.iso]
  have hc : (M.constPrecompIso (𝟭 K)).inv ≫ Functor.whiskerLeft _ θ =
      𝟙 (M.constLocalizedOn K) := by
    apply Localization.natTrans_ext M.W.Q M.W
    intro X
    have hn := θ.naturality ((Localization.Lifting.iso M.W.Q M.W
      (Functor.const K ⋙ (M.W.functorCategory K).Q) (M.constLocalizedOn K)).inv.app X)
    simp only [Functor.id_map] at hn
    rw [NatTrans.comp_app, Functor.whiskerLeft_app]
    dsimp only [EInfinityModel.constPrecompIso, Localization.liftNatIso, Iso.trans_inv,
      Iso.symm_inv]
    erw [Localization.liftNatTrans_app]
    rw [show (Localization.Lifting.iso M.W.Q M.W
        ((Functor.const K ⋙ (M.W.functorCategory K).Q) ⋙ M.precompLocalized (𝟭 K))
        (M.constLocalizedOn K ⋙ M.precompLocalized (𝟭 K))).inv.app X =
      (M.precompLocalized (𝟭 K)).map ((Localization.Lifting.iso M.W.Q M.W
        (Functor.const K ⋙ (M.W.functorCategory K).Q) (M.constLocalizedOn K)).inv.app X) from rfl]
    simp only [Category.assoc]
    erw [hn, hθ]
    have hcc : (Functor.constCompWhiskeringLeftIso K (𝟭 K)).inv.app X =
        𝟙 ((Functor.const K).obj X) := by
      ext; simp [Functor.constCompWhiskeringLeftIso]
    simp [hcc]
  have key (G : (M.W.functorCategory K).Localization) :
      (M.constPrecompIso (𝟭 K)).inv.app ((M.constLocalizedOn K).rightAdjoint.obj G) ≫
        (M.precompLocalized (𝟭 K)).map ((Adjunction.ofIsLeftAdjoint _).counit.app G) ≫
          θ.app G = (Adjunction.ofIsLeftAdjoint _).counit.app G := by
    have hS := NatTrans.congr_app hc ((M.constLocalizedOn K).rightAdjoint.obj G)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app] at hS
    erw [θ.naturality, ← Category.assoc, hS, Category.id_comp]
    rfl
  unfold homotopyLimitRes
  erw [← hθ, key, ← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply]
  rfl

/-- The adjunct of `homotopyLimitRes`. -/
theorem homEquiv_symm_homotopyLimitRes {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K)
    (F : K ⥤ M.Obj) [(M.constLocalizedOn J).IsLeftAdjoint] [(M.constLocalizedOn K).IsLeftAdjoint] :
    ((Adjunction.ofIsLeftAdjoint (M.constLocalizedOn J)).homEquiv _ _).symm
      (homotopyLimitRes π F) = (M.constPrecompIso π).inv.app (homotopyLimit F) ≫
        (M.precompLocalized π).map ((Adjunction.ofIsLeftAdjoint (M.constLocalizedOn K)).counit.app
          ((M.W.functorCategory K).Q.obj F)) ≫
          (M.precompLocalizedIso π).hom.app F :=
  Equiv.symm_apply_apply _ _

/-- Restriction of homotopy limits along a composite is the composite of the restrictions. -/
theorem homotopyLimitRes_comp {J K K' : Type*} [Category* J] [Category* K] [Category* K']
    (π : J ⥤ K) (ρ : K ⥤ K') (F : K' ⥤ M.Obj)
    [(M.constLocalizedOn J).IsLeftAdjoint] [(M.constLocalizedOn K).IsLeftAdjoint]
    [(M.constLocalizedOn K').IsLeftAdjoint] :
    homotopyLimitRes ρ F ≫ homotopyLimitRes π (ρ ⋙ F) = homotopyLimitRes (π ⋙ ρ) F := by
  let _ : Localization.Lifting (M.W.functorCategory K').Q (M.W.functorCategory K')
      ((Functor.whiskeringLeft J K' M.Obj).obj (π ⋙ ρ) ⋙ (M.W.functorCategory J).Q)
      (M.precompLocalized (π ⋙ ρ)) := Localization.liftingLift _ _ _
  let κ : M.precompLocalized ρ ⋙ M.precompLocalized π ⟶ M.precompLocalized (π ⋙ ρ) :=
    Localization.liftNatTrans (M.W.functorCategory K').Q (M.W.functorCategory K')
      ((M.W.functorCategory K').Q ⋙ M.precompLocalized ρ ⋙ M.precompLocalized π)
      ((Functor.whiskeringLeft J K' M.Obj).obj (π ⋙ ρ) ⋙ (M.W.functorCategory J).Q) _ _
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (M.precompLocalizedIso ρ).hom (M.precompLocalized π) ≫
          (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft _ (M.precompLocalizedIso π).hom)
  have hκ (F : K' ⥤ M.Obj) : κ.app ((M.W.functorCategory K').Q.obj F) =
      (M.precompLocalized π).map ((M.precompLocalizedIso ρ).hom.app F) ≫
        (M.precompLocalizedIso π).hom.app (ρ ⋙ F) ≫
          (M.precompLocalizedIso (π ⋙ ρ)).inv.app F := by
    simp only [κ, Localization.liftNatTrans_app]
    simp [EInfinityModel.precompLocalizedIso]
  have hc : (M.constPrecompIso π).inv ≫
      Functor.whiskerRight (M.constPrecompIso ρ).inv (M.precompLocalized π) ≫
        Functor.whiskerLeft (M.constLocalizedOn K') κ = (M.constPrecompIso (π ⋙ ρ)).inv := by
    apply Localization.natTrans_ext M.W.Q M.W
    intro x
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      EInfinityModel.constPrecompIso_inv_app, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (M.precompLocalized π), Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.id_comp]
    have hn := κ.naturality ((M.constLocalizedOnIso K').inv.app x)
    dsimp only [Functor.comp_map] at hn
    erw [hn, hκ]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.id_comp]
    erw [Iso.inv_hom_id_app_assoc]
  apply ((Adjunction.ofIsLeftAdjoint (M.constLocalizedOn J)).homEquiv _ _).symm.injective
  erw [Adjunction.homEquiv_naturality_left_symm, homEquiv_symm_homotopyLimitRes,
    homEquiv_symm_homotopyLimitRes]
  rw [(M.constPrecompIso π).inv.naturality_assoc, Functor.comp_map]
  erw [← Functor.map_comp_assoc, ← Adjunction.homEquiv_counit, homEquiv_symm_homotopyLimitRes]
  rw [← NatTrans.congr_app hc]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc, Functor.map_comp]
  erw [← κ.naturality_assoc, hκ]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id]
  rfl

end ComplementaryLemmas

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

variable {P : TopCat.{u}} {m : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P m}
  {M : EInfinityModel.{u}} {L : O.Lift M}

/-- Universal property of `TMF(Γ, N)`: maps `X → TMF(Γ, N)` are maps from the constant diagram to
`O^top` restricted to the étale site of `M_ell(Γ(N))`. Fails if `TMF(Γ, N)` is taken over `U`
(level forgotten) or at a single chart.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
theorem Lift.periodicTMFWithLevel_homEquiv (Γ : ℕ → LevelType.{u}) (N : ℕ)
    [(M.constLocalizedOn (LevelEtaleSite Γ N)ᵒᵖ).IsLeftAdjoint] (X : M.W.Localization) :
    Nonempty (((M.constLocalizedOn (LevelEtaleSite Γ N)ᵒᵖ).obj X ⟶
      (M.W.functorCategory _).Q.obj ((LevelEtaleSite.forget Γ N).op ⋙ L.obj)) ≃
        (X ⟶ L.periodicTMFWithLevel Γ N)) :=
  ⟨(Adjunction.ofIsLeftAdjoint _).homEquiv _ _⟩

/-- Restriction along the identity is the identity: `sectionsMap (𝟭 K) σ = 𝟙`, functoriality of
`X ↦ O^top(X)` at `𝟭` (so `levelCover n` is a genuine restriction map). Fails if `sectionsMap` drops
the counit, or `constPrecompIso`/`precompLocalized` are not the restriction of diagrams.
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
theorem Lift.sectionsMap_id {K : Type*} [Category* K] (σ : K ⥤ EtaleSite.{u}ᵒᵖ)
    [(M.constLocalizedOn K).IsLeftAdjoint] : L.sectionsMap (𝟭 K) σ = 𝟙 _ :=
  ComplementaryLemmas.homotopyLimitRes_id _

/-- Restriction along a composite is the composite of the restrictions:
`sectionsMap ρ σ ≫ sectionsMap π (ρ ⋙ σ) = sectionsMap (π ⋙ ρ) σ`, functoriality of
`X ↦ O^top(X)` (so `levelCover n` and `toPeriodicTMFWithLevel Γ N` are genuine restriction maps).
Fails if `sectionsMap` drops the counit or does not restrict along `π`, or if `constPrecompIso` and
`precompLocalized` are not the restriction of diagrams.
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
theorem Lift.sectionsMap_comp {J K K' : Type*} [Category* J] [Category* K] [Category* K']
    (π : J ⥤ K) (ρ : K ⥤ K') (σ : K' ⥤ EtaleSite.{u}ᵒᵖ)
    [(M.constLocalizedOn J).IsLeftAdjoint] [(M.constLocalizedOn K).IsLeftAdjoint]
    [(M.constLocalizedOn K').IsLeftAdjoint] :
    L.sectionsMap ρ σ ≫ L.sectionsMap π (ρ ⋙ σ) = L.sectionsMap (π ⋙ ρ) σ :=
  ComplementaryLemmas.homotopyLimitRes_comp π ρ (σ ⋙ L.obj)

/-- Restriction is transitive: `TMF → TMF[1/n] → TMF(n)` is `TMF → TMF(n)`, i.e. `levelCover n`
after the restriction `TMF → TMF[1/n]` is `toPeriodicTMFWithLevel LevelType.gamma n`. Fails to
elaborate if `levelCover` classifies `Γ₁(n)`-structures (its codomain is then `TMF₁(n)`), and fails
if `levelCover` or `toPeriodicTMFWithLevel` is not the restriction along `M(n) → M_ell[1/n]`,
`M(n) → M_ell`.
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
theorem Lift.levelCover_comp (n : ℕ) [h : M.constLocalized.IsLeftAdjoint]
    [(M.constLocalizedOn (EtaleSiteAway.{u} n)ᵒᵖ).IsLeftAdjoint]
    [(M.constLocalizedOn (LevelEtaleSite LevelType.gamma.{u} n)ᵒᵖ).IsLeftAdjoint] :
    haveI : (M.constLocalizedOn EtaleSite.{u}ᵒᵖ).IsLeftAdjoint := h
    L.sectionsMap (ObjectProperty.ι _ : EtaleSiteAway.{u} n ⥤ _).op (𝟭 _) ≫
      L.levelCover n = L.toPeriodicTMFWithLevel LevelType.gamma n :=
  haveI : (M.constLocalizedOn EtaleSite.{u}ᵒᵖ).IsLeftAdjoint := h
  L.sectionsMap_comp (LevelEtaleSite.toAway LevelType.gamma n).op (ObjectProperty.ι _).op (𝟭 _)

/-- The inverse image does not change `O^top` on étale objects: for a diagram `σ` of curves of the
étale site, the sections of the inverse image of `O^top` are those of `O^top`. Fails if the inverse
image is extended by zero or by a constant.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem Lift.nonempty_inverseImageSections_iso {J : Type*} [Category* J] (σ : J ⥤ EtaleSite.{u})
    [(M.constLocalizedOn Jᵒᵖ).IsLeftAdjoint] :
    Nonempty (ComplementaryLemmas.inverseImageSections L (σ ⋙ IsEtaleClassified.ι) ≅
      L.sectionsOver Jᵒᵖ σ.op) :=
  (ComplementaryLemmas.nonempty_inverseImageSheaf_iso σ L).map (M.constLocalizedOn Jᵒᵖ).rightAdjoint.mapIso

/-- Universal property of `TMF_(p)`: maps `X → TMF_(p)` are maps from the constant diagram to the
inverse image of `O^top` on the étale site of `(M_ell)_{ℤ(p)}`. Fails if `TMF_(p)` is taken over
`U`.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
theorem Lift.periodicTMFLocalizedAt_homEquiv (p : ℕ) [Fact p.Prime]
    [(M.constLocalizedOn (EtaleSite.localizedAt.{u} p).FullSubcategoryᵒᵖ).IsLeftAdjoint]
    [(M.precompLocalized (Comma.fst ((EtaleSite.localizedAt.{u} p).ι ⋙ ObjectProperty.ι _)
      IsEtaleClassified.ι).op).IsRightAdjoint] (X : M.W.Localization) :
    Nonempty (((M.constLocalizedOn _).obj X ⟶ ComplementaryLemmas.inverseImageSheaf L
      ((EtaleSite.localizedAt p).ι ⋙ ObjectProperty.ι _)) ≃ (X ⟶ L.periodicTMFLocalizedAt p)) :=
  ⟨(Adjunction.ofIsLeftAdjoint _).homEquiv _ _⟩

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

namespace ComplementaryLemmas

open Limits AlgebraicGeometry AlgebraicGeometry.EllipticCurve

section Etale

/-- An elliptic curve is étale over `M_ell` in the sense of `IsEtaleOver` exactly when it belongs to
the étale site. -/
theorem isEtaleOver_int_iff (X : Total.{u}) :
    IsEtaleOver ℤ (CompactifiedTotal.openInclusion ⋙ CompactifiedTotal.ring) X ↔
      IsEtaleClassified X := by
  refine and_congr_left fun _ => ⟨fun ⟨φ, hφ⟩ => ?_, fun h => ⟨algebraMap ℤ X.R, ?_⟩⟩
  · obtain rfl : φ = algebraMap ℤ X.R := Subsingleton.elim _ _
    exact RingHom.finitePresentation_algebraMap.1 hφ
  · exact RingHom.finitePresentation_algebraMap.2 h

/-- The curves étale over `(M_ell)_{ℤ(p)}` are those of `EtaleSite.localizedAt`. -/
theorem isEtaleOver_localizedAt_iff (p : ℕ) [Fact p.Prime] (X : LocalizedAt.{u} p) :
    IsEtaleOver (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (ObjectProperty.ι _ ⋙ CompactifiedTotal.openInclusion ⋙ CompactifiedTotal.ring) X ↔
        EtaleSite.localizedAt p X :=
  .rfl

end Etale

namespace CompactifiedTotal

/-- `M_ell` is a full subcategory of `M̄_ell`. -/
theorem nonempty_fullyFaithful_openInclusion : Nonempty openInclusion.{u}.FullyFaithful :=
  ⟨{ preimage {X Y} f := ⟨Hom.ring f, Hom.map f, Hom.isPullback f, by
        have hX : (X.E.grpObj).one = X.E.obj.hom := X.E.property.2.2.2.choose_spec
        have hY : (Y.E.grpObj).one = Y.E.obj.hom := Y.E.property.2.2.2.choose_spec
        have h : Hom.map f = Hom.smoothMap f :=
          (Category.id_comp _).symm.trans ((Hom.incl_comp f).trans (Category.comp_id _))
        rw [h]
        exact (congrArg (fun e => e.left ≫ Hom.smoothMap f) hX).symm.trans
          ((Hom.one_comp f).trans (congrArg (fun e => Spec.map (Hom.ring f) ≫ e.left) hY))⟩
     map_preimage f := Hom.ext rfl rfl
        ((Category.id_comp _).symm.trans ((Hom.incl_comp f).trans (Category.comp_id _)))
     preimage_map f := Total.Hom.ext rfl rfl }⟩

end CompactifiedTotal

section Contraction

variable {Γ : ℕ → LevelType.{u}} {N : ℕ}

/-- A curve whose fibres are irreducible is its own contraction. -/
theorem isContraction_id (X : DeligneRapoport Γ N) (h) :
    IsContraction X ⟨X.R, ⟨⟨X.C.toGeneralized, h⟩⟩⟩ (𝟙 (Arrow.mk X.C.curve.hom)) :=
  ⟨inferInstanceAs (IsIso (𝟙 (Spec X.R))),
    (congrArg (η[X.C.smoothLocus].left ≫ ·) (Category.comp_id _)).trans
      (Category.id_comp _).symm, by
    change IsIso (pullback.snd (𝟙 X.C.curve.left) X.C.incl.left)
    infer_instance⟩

/-- A contraction to a smooth curve is an isomorphism. -/
theorem IsContraction.isIso_left {X : DeligneRapoport Γ N} {Y : CompactifiedTotal.{u}}
    {f : (levelCurve Γ N).obj X ⟶ CompactifiedTotal.family.obj Y} (h : IsContraction X Y f)
    [IsIso Y.curve.incl.left] : IsIso f.left := by
  let g : X.C.curve.left ⟶ Y.curve.curve.left := f.left
  have : IsIso (pullback.snd g Y.curve.incl.left) := h.2.2
  have e : g = inv (pullback.fst g Y.curve.incl.left) ≫
      pullback.snd g Y.curve.incl.left ≫ Y.curve.incl.left := by
    rw [IsIso.eq_inv_comp, pullback.condition]
  change IsIso g
  rw [e]
  infer_instance

/-- `M̄_ell(Γ(0))` lives over the zero ring, so that `Tmf(Γ, 0)` is the value on the empty scheme.
-/
theorem subsingleton_of_level_zero {P : ObjectProperty (DeligneRapoport Γ 0)}
    (Z : CompactifiedChart P) : Subsingleton Z.obj.left.R := by
  have h := Z.obj.left.isUnit
  rw [Nat.cast_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

end Contraction

open FurtherNotions.WeierstrassScheme.Deuring in
/-- The log-étale site has curves in characteristic zero. -/
theorem LogEtaleSite.exists_charZero : ∃ Y : LogEtaleSite.{0}, CharZero Y.obj.R :=
  ⟨ofEtale.obj ⟨_, isEtaleClassified_family⟩,
    inferInstanceAs (CharZero ParameterRing)⟩

end ComplementaryLemmas

namespace ComplementaryLemmas

open Limits AlgebraicGeometry AlgebraicGeometry.EllipticCurve FurtherTheory
  FurtherTheory.TopologicalModularForms FurtherNotions

/-- For an elliptic curve the cohomology theories of its group are its elliptic cohomology theories.
-/
theorem isEllipticCohomology_iff {R : CommRingCat.{0}} (E : EllipticCurve R)
    (A : CommutativeRingSpectrum) (i : R ≅ (cohomologyRing.obj A).obj (op (.of PUnit))) (x) :
    IsEllipticCohomology E A i x ↔ ∀ [GrpObj E.obj.right], η[E.obj.right] = E.obj.hom →
      IsCohomologyOfGroup E.obj.right A i x :=
  ⟨fun h _ hη => ⟨h.1, h.2.1, h.2.2 hη⟩, fun h =>
    let := E.grpObj
    have h' := h E.property.2.2.2.choose_spec
    ⟨h'.1, h'.2.1, fun hη => (h hη).2.2⟩⟩

namespace IsLogStructureSheaf

open FurtherNotions.WeierstrassScheme.Deuring in
/-- No constant presheaf is a structure sheaf of the log-étale site: its values would have different
coefficient rings. -/
theorem not_const (A : CommutativeRingSpectrum) :
    ¬ IsLogStructureSheaf ((Functor.const LogEtaleSite.{0}ᵒᵖ).obj A) := by
  rintro ⟨⟨i, -⟩, -⟩
  let Y : LogEtaleSite.{0} := LogEtaleSite.ofEtale.obj ⟨_, isEtaleClassified_family⟩
  let Z : LogEtaleSite.{0} := LogEtaleSite.ofEtale.obj ⟨_, isEtaleClassified_zeroRing⟩
  let e : Y.obj.R ≅ Z.obj.R := i.app (op Y) ≪≫ (i.app (op Z)).symm
  have : Subsingleton Z.obj.R := inferInstanceAs (Subsingleton PUnit)
  exact not_subsingleton ParameterRing e.commRingCatIsoToRingEquiv.injective.subsingleton

variable {F : LogEtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum} (h : IsLogStructureSheaf F)

include h

/-- The coefficient ring of the value on a generalized elliptic curve is the base ring of the curve.
-/
theorem nonempty_coeff_iso (Y : LogEtaleSite.{0}) :
    Nonempty (Y.obj.R ≅ (cohomologyRing.obj (F.obj (op Y))).obj (op (.of PUnit))) :=
  let ⟨⟨i, _⟩, _⟩ := h
  ⟨i.app (op Y)⟩

/-- Gluing: for a map `Z → Y` of the log-étale site that is surjective on the base schemes, the
value at `Y` is the homotopy limit of the values on the maps that factor through `Z`. -/
theorem isRepresentedBy_of_surjective {Y Z : LogEtaleSite.{0}} (f : Z ⟶ Y)
    (hf : Function.Surjective (Spec.map f.hom.ring)) :
    let S := Sieve.generate (Presieve.singleton f)
    (homotopyCones stableEquivalences (S.arrows.diagram.op ⋙ F)).IsRepresentedBy
      (classOfCone stableEquivalences (F.mapCone S.arrows.cocone.op)) :=
  h.2 Y _ (Precoverage.generate_mem_toGrothendieck fun p => ⟨Z, f, .mk, hf p⟩)

end IsLogStructureSheaf

end ComplementaryLemmas

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf.Lift.HillLawsonExtension

open ComplementaryLemmas

variable {P : TopCat.{0}} {m : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P m}
  {M : EInfinityModel.{0}} {L : O.Lift M} (H : L.HillLawsonExtension)

/-- On the curves of the étale site of `M_ell` a Hill–Lawson extension has the values of `O^top`, up
to equivalence.
Catalogue: ht-con-hill-lawson-compactified-level-structure-sheaf-m-n-and-tmf-1. -/
theorem nonempty_restrict_app_iso (X : EtaleSite.{0}) :
    Nonempty (M.W.Q.obj (H.obj.obj (op (LogEtaleSite.ofEtale.obj X))) ≅
      M.W.Q.obj (L.obj.obj (op X))) := by
  let ev : (M.W.functorCategory EtaleSite.{0}ᵒᵖ).Localization ⥤ M.W.Localization :=
    Localization.lift (W := M.W.functorCategory _) ((evaluation _ _).obj (op X) ⋙ M.W.Q)
      (fun _ _ _ hf => Localization.inverts M.W.Q M.W _ (hf _)) (M.W.functorCategory _).Q
  let e : (M.W.functorCategory EtaleSite.{0}ᵒᵖ).Q ⋙ ev ≅ (evaluation _ _).obj (op X) ⋙ M.W.Q :=
    Localization.fac _ _ _
  exact ⟨(e.app (LogEtaleSite.ofEtale.op ⋙ H.obj)).symm ≪≫ ev.mapIso H.restrict ≪≫ e.app L.obj⟩

/-- Universal property of `Tmf(Γ, N)`: maps `X → Tmf(Γ, N)` are maps from the constant diagram to
the values of the Hill–Lawson extension on the affine schemes étale over `M̄_ell(Γ(N))`.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n. -/
theorem nonempty_homEquiv_tmfWithLevel (k : LevelType.Kind) (N : ℕ) [(M.constLocalizedOn
    (CompactifiedChart (IsEtaleOver ℤ (levelRing k.toLevelType.{0} N)))ᵒᵖ).IsLeftAdjoint]
    (X : M.W.Localization) : Nonempty (((M.constLocalizedOn _).obj X ⟶
      (M.W.functorCategory _).Q.obj ((LogEtaleSite.ofLevel k N).op ⋙ H.obj)) ≃
        (X ⟶ H.tmfWithLevel k N)) :=
  ⟨(Adjunction.ofIsLeftAdjoint _).homEquiv _ _⟩

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf.Lift.HillLawsonExtension

namespace WeierstrassCurve

/-- `c₄ = a₁(a₁³ - 24a₃)` for `y² + a₁xy + a₃y = x³` (Bruner–Rognes' formula). Fails if `a₁` and
`a₃` trade places or `a₂ ≠ 0`.
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
theorem gammaOneThreeNormalForm_c₄ {R : Type*} [CommRing R] (a₁ a₃ : R) :
    (gammaOneThreeNormalForm a₁ a₃).c₄ = a₁ * (a₁ ^ 3 - 24 * a₃) := by
  simp only [c₄, b₂, b₄, gammaOneThreeNormalForm]
  ring

/-- `Δ = a₃³(a₁³ - 27a₃)` for `y² + a₁xy + a₃y = x³`. Fails if `a₁` and `a₃` trade places.
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
theorem gammaOneThreeNormalForm_Δ {R : Type*} [CommRing R] (a₁ a₃ : R) :
    (gammaOneThreeNormalForm a₁ a₃).Δ = a₃ ^ 3 * (a₁ ^ 3 - 27 * a₃) := by
  simp only [Δ, b₂, b₄, b₆, b₈, gammaOneThreeNormalForm]
  ring

/-- `(0, 0)` is a nonsingular point exactly when `a₃ ≠ 0`. Fails if `a₆ ≠ 0` (then `(0, 0)` is
not on the curve) or `a₁` and `a₃` trade places.
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
theorem gammaOneThreeNormalForm_nonsingular_zero {R : Type*} [CommRing R] (a₁ a₃ : R) :
    (gammaOneThreeNormalForm a₁ a₃).toAffine.Nonsingular 0 0 ↔ a₃ ≠ 0 := by
  simp [gammaOneThreeNormalForm]

/-- The flex `(0, 0)` has order `3`: `3 • (0, 0) = 0` in the group of nonsingular points, the
`Γ₁(3)`-structure of the normal form. Fails if the tangent at `(0, 0)` is not a flex tangent
(`a₂ ≠ 0` or `a₄ ≠ 0`).
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
theorem gammaOneThreeNormalForm_three_nsmul {F : Type*} [Field F] [DecidableEq F] (a₁ a₃ : F)
    (h : a₃ ≠ 0) :
    3 • (Affine.Point.some 0 0 ((gammaOneThreeNormalForm_nonsingular_zero a₁ a₃).2 h) :
      (gammaOneThreeNormalForm a₁ a₃).toAffine.Point) = 0 := by
  have hy : (0 : F) ≠ (gammaOneThreeNormalForm a₁ a₃).toAffine.negY 0 0 := by
    simp [Affine.negY, gammaOneThreeNormalForm, h]
  have h2 : (Affine.Point.some 0 0 ((gammaOneThreeNormalForm_nonsingular_zero a₁ a₃).2 h) :
      (gammaOneThreeNormalForm a₁ a₃).toAffine.Point) +
        Affine.Point.some 0 0 ((gammaOneThreeNormalForm_nonsingular_zero a₁ a₃).2 h) =
      -Affine.Point.some 0 0 ((gammaOneThreeNormalForm_nonsingular_zero a₁ a₃).2 h) := by
    rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
      gammaOneThreeNormalForm]
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, h2, neg_add_cancel]

end WeierstrassCurve

end
