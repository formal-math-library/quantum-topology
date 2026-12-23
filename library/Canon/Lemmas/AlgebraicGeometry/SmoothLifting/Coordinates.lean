import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates of lifts of points along an infinitesimal thickening

Let `X` lie over `Spec A` and `s` be an `A ⧸ I`-point of `X`.  A lift of `s` over an `A`-algebra
`R` with values in an affine open `W` is a map of algebras out of the functions on `W`, its
coordinates.

## Main definitions

* `AlgebraicGeometry.SmoothLifting.Functions p W`: the functions on `W`, as an algebra.
* `AlgebraicGeometry.SmoothLifting.IsCoordinates`, `IsLiftAt`, `MapsInto`.

## Main results

* `IsLiftAt.sub_mem`: coordinates of two lifts agree modulo `I`.
* `exists_isLiftAt`: lifts exist where the point maps into a smooth affine open.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.SmoothLifting

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (p : X ⟶ Spec (.of A))

theorem le_preimage_top (W : X.Opens) : W ≤ p ⁻¹ᵁ ⊤ := fun _ _ => trivial

/-- The functions on an open of a scheme over `A`, as a type with an algebra structure. -/
def Functions (_p : X ⟶ Spec (.of A)) (W : X.Opens) : Type u := Γ(X, W)

instance (W : X.Opens) : CommRing (Functions p W) := inferInstanceAs (CommRing Γ(X, W))

instance (W : X.Opens) : Algebra A (Functions p W) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appLE ⊤ W (le_preimage_top p W)).hom.toAlgebra

theorem ofHom_algebraMap (W : X.Opens) :
    CommRingCat.ofHom (algebraMap A (Functions p W)) =
      (Scheme.ΓSpecIso (.of A)).inv ≫ p.appLE ⊤ W (le_preimage_top p W) := rfl

/-- Restriction of functions to a smaller open. -/
def res {W W' : X.Opens} (h : W' ≤ W) : Functions p W →ₐ[A] Functions p W' :=
  { toRingHom := (X.presheaf.map (homOfLE h).op).hom
    commutes' := fun a => ConcreteCategory.congr_hom
      (show ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appLE ⊤ W (le_preimage_top p W)) ≫
        X.presheaf.map (homOfLE h).op = (Scheme.ΓSpecIso (.of A)).inv ≫
          p.appLE ⊤ W' (le_preimage_top p W') by
        rw [Category.assoc, Scheme.Hom.appLE_map]) a }

variable {R R' : Type u} [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R']

/-- The point of `X` with given values of the functions on an affine open. -/
def point {W : X.Opens} (hW : IsAffineOpen W) (χ : Functions p W →ₐ[A] R) : Spec (.of R) ⟶ X :=
  Spec.map (CommRingCat.ofHom (R := Γ(X, W)) χ.toRingHom) ≫ hW.fromSpec

/-- `χ` gives the values at a point `m` of the functions on the affine open `W`. -/
def IsCoordinates {W : X.Opens} (hW : IsAffineOpen W) (m : Spec (.of R) ⟶ X)
    (χ : Functions p W →ₐ[A] R) : Prop :=
  point p hW χ = m

variable {p} {W W' : X.Opens} {hW : IsAffineOpen W} {hW' : IsAffineOpen W'}
  {m : Spec (.of R) ⟶ X}

theorem fromSpec_comp (hW : IsAffineOpen W) :
    hW.fromSpec ≫ p = Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫
      p.appLE ⊤ W (le_preimage_top p W)) := by
  rw [← (isAffineOpen_top (Spec (.of A))).SpecMap_appLE_fromSpec p hW (le_preimage_top p W),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

theorem point_comp_over (hW : IsAffineOpen W) (χ : Functions p W →ₐ[A] R) :
    point p hW χ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
  rw [point, Category.assoc, fromSpec_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) χ.comp_algebraMap

theorem map_comp_point (hW : IsAffineOpen W) (χ : Functions p W →ₐ[A] R) (ρ : R →ₐ[A] R') :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ point p hW χ = point p hW (ρ.comp χ) := by
  rw [point, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem exists_isCoordinates (hW : IsAffineOpen W) (m : Spec (.of R) ⟶ X)
    (hm : m ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A R))) (hr : Set.range m ⊆ W) :
    ∃ χ : Functions p W →ₐ[A] R, IsCoordinates p hW m χ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(X, W) ⟶ .of R, Spec.map φ ≫ hW.fromSpec = m :=
    ⟨Spec.preimage (IsOpenImmersion.lift hW.fromSpec m (by rwa [hW.range_fromSpec])), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  have h : ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appLE ⊤ W (le_preimage_top p W)) ≫ φ =
      CommRingCat.ofHom (algebraMap A R) := Spec.map_injective (by
    rw [Spec.map_comp, ← fromSpec_comp hW, ← hm, ← hφ, Category.assoc])
  exact ⟨{ toRingHom := φ.hom, commutes' := fun a => ConcreteCategory.congr_hom h a }, hφ⟩

theorem IsCoordinates.unique {χ χ' : Functions p W →ₐ[A] R} (h : IsCoordinates p hW m χ)
    (h' : IsCoordinates p hW m χ') : χ = χ' := by
  have e := Spec.map_injective ((cancel_mono hW.fromSpec).1 (h.trans h'.symm))
  exact AlgHom.ext fun x => ConcreteCategory.congr_hom e x

theorem IsCoordinates.comp {χ : Functions p W →ₐ[A] R} (h : IsCoordinates p hW m χ)
    (ρ : R →ₐ[A] R') :
    IsCoordinates p hW (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ m) (ρ.comp χ) := by
  subst h
  exact (map_comp_point hW χ ρ).symm

/-- Coordinates on a smaller open give those on a larger one. -/
theorem isCoordinates_comp_res_iff (h : W' ≤ W) {χ : Functions p W' →ₐ[A] R} :
    IsCoordinates p hW m (χ.comp (res p h)) ↔ IsCoordinates p hW' m χ := by
  unfold IsCoordinates point
  rw [← hW.map_fromSpec hW' (homOfLE h).op, ← Category.assoc (Spec.map _) (Spec.map _),
    ← Spec.map_comp]
  rfl

variable (p) (I : Ideal A) (s : Spec (.of (A ⧸ I)) ⟶ X)

/-- `m` is a lift of `s` over the algebra `R`. -/
structure IsLiftAt (m : Spec (.of R) ⟶ X) : Prop where
  over : m ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A R))
  restrict : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A R)))) ≫ m =
    Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap (I.map (algebraMap A R)) (algebraMap A R) Ideal.le_comap_map)) ≫ s

/-- `s` takes the part of its source over the basic open of `a` into `W`. -/
def MapsInto (a : A) (W : X.Opens) : Prop :=
  ∀ z, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) z ∈ PrimeSpectrum.basicOpen a → s z ∈ W

variable {p I s}

theorem MapsInto.inf {a b : A} (h : MapsInto I s a W) (h' : MapsInto I s b W') :
    MapsInto I s (a * b) (W ⊓ W') := fun z hz => by
  rw [PrimeSpectrum.basicOpen_mul] at hz
  exact ⟨h z hz.1, h' z hz.2⟩

theorem MapsInto.mono {a : A} (h : MapsInto I s a W) (b : A) : MapsInto I s (a * b) W :=
  fun z hz => h z (PrimeSpectrum.basicOpen_mul_le_left a b hz)

theorem mul_eq_zero_of_mem_map (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) :
    ∀ x ∈ I.map (algebraMap A R), ∀ y ∈ I.map (algebraMap A R), x * y = 0 := fun x hx y hy => by
  have h : I * I = ⊥ := eq_bot_iff.2 (Ideal.mul_le.2 fun a ha b hb => hI a ha b hb)
  have := Ideal.mul_mem_mul hx hy
  rwa [← Ideal.map_mul, h, Ideal.map_bot, Ideal.mem_bot] at this

/-- Lifts restrict along maps of algebras. -/
theorem IsLiftAt.comp (hm : IsLiftAt p I s m) (ρ : R →ₐ[A] R') :
    IsLiftAt p I s (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ m) := by
  have hle : I.map (algebraMap A R) ≤ (I.map (algebraMap A R')).comap ρ.toRingHom :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      show ρ (algebraMap A R a) ∈ I.map (algebraMap A R')
      rw [ρ.commutes]
      exact Ideal.mem_map_of_mem _ ha
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, hm.over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ρ.comp_algebraMap
  · have h₁ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A R')))) ≫
        Spec.map (CommRingCat.ofHom ρ.toRingHom) =
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ρ.toRingHom hle)) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A R)))) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    have h₂ : Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ρ.toRingHom hle)) ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap (I.map (algebraMap A R)) (algebraMap A R) Ideal.le_comap_map)) =
        Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap (I.map (algebraMap A R')) (algebraMap A R') Ideal.le_comap_map)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (Ideal.Quotient.ringHom_ext ?_)
      ext a
      exact congrArg (Ideal.Quotient.mk _) (ρ.commutes a)
    rw [← Category.assoc, h₁, Category.assoc, hm.restrict, ← Category.assoc, h₂]

theorem range_quotientMap_comp_subset {a : A} (ha : IsUnit (algebraMap A R a))
    (h : MapsInto I s a W) :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map (algebraMap A R))
      (algebraMap A R) Ideal.le_comap_map)) ≫ s) ⊆ W := by
  rintro _ ⟨z, rfl⟩
  refine h _ fun hmem => ?_
  have h₀ : Ideal.quotientMap (I.map (algebraMap A R)) (algebraMap A R) Ideal.le_comap_map
      (Ideal.Quotient.mk I a) ∈ z.asIdeal := hmem
  rw [Ideal.quotientMap_mk] at h₀
  exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h₀ (ha.map _))

/-- A lift over an algebra inverting `a` has values where `s` takes the basic open of `a`. -/
theorem IsLiftAt.range_subset (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) (hm : IsLiftAt p I s m) {a : A}
    (ha : IsUnit (algebraMap A R a)) (h : MapsInto I s a W) : Set.range m ⊆ W := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ : y ∈ Set.range (PrimeSpectrum.comap
      (Ideal.Quotient.mk (I.map (algebraMap A R)))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, (PrimeSpectrum.zeroLocus_eq_univ_iff _).2 fun x hx =>
        ⟨2, by rw [pow_two]; exact mul_eq_zero_of_mem_map hI x hx x hx⟩]
    trivial
  refine range_quotientMap_comp_subset ha h ⟨z, ?_⟩
  exact (congrArg (fun g : Spec (.of (R ⧸ I.map (algebraMap A R))) ⟶ X => g z) hm.restrict).symm

theorem IsLiftAt.exists_isCoordinates (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) (hm : IsLiftAt p I s m)
    {a : A} (ha : IsUnit (algebraMap A R a)) (hW : IsAffineOpen W) (h : MapsInto I s a W) :
    ∃ χ : Functions p W →ₐ[A] R, IsCoordinates p hW m χ :=
  SmoothLifting.exists_isCoordinates hW m hm.over (hm.range_subset hI ha h)

/-- The coordinates of two lifts agree modulo `I`. -/
theorem IsLiftAt.sub_mem {m' : Spec (.of R) ⟶ X} (hm : IsLiftAt p I s m)
    (hm' : IsLiftAt p I s m') {χ χ' : Functions p W →ₐ[A] R} (h : IsCoordinates p hW m χ)
    (h' : IsCoordinates p hW m' χ') (x : Functions p W) :
    χ' x - χ x ∈ I.map (algebraMap A R) := by
  have h₁ := h'.comp (Ideal.Quotient.mkₐ A (I.map (algebraMap A R)))
  have h₂ := h.comp (Ideal.Quotient.mkₐ A (I.map (algebraMap A R)))
  have e : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ A (I.map (algebraMap A R))).toRingHom) ≫
      m' = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ A (I.map (algebraMap A R))).toRingHom) ≫
      m := hm'.restrict.trans hm.restrict.symm
  rw [e] at h₁
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun (h₁.unique h₂) x)

/-- A map agreeing modulo `I` with the coordinates of a lift gives a lift. -/
theorem IsLiftAt.of_sub_mem (hm : IsLiftAt p I s m) {χ ψ : Functions p W →ₐ[A] R}
    (h : IsCoordinates p hW m χ) (hψ : ∀ x, ψ x - χ x ∈ I.map (algebraMap A R)) :
    IsLiftAt p I s (point p hW ψ) := by
  refine ⟨point_comp_over hW ψ, ?_⟩
  rw [← hm.restrict, ← show point p hW χ = m from h]
  refine ((map_comp_point hW ψ (Ideal.Quotient.mkₐ A (I.map (algebraMap A R)))).trans ?_).trans
    (map_comp_point hW χ (Ideal.Quotient.mkₐ A (I.map (algebraMap A R)))).symm
  exact congrArg (point p hW) (AlgHom.ext fun x => Ideal.Quotient.eq.2 (hψ x))

/-- Where `s` maps into a formally smooth affine open it lifts. -/
theorem exists_isLiftAt (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (hs : s ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) {a : A}
    (ha : IsUnit (algebraMap A R a)) (hW : IsAffineOpen W) (h : MapsInto I s a W)
    [Algebra.FormallySmooth A (Functions p W)] :
    ∃ m : Spec (.of R) ⟶ X, IsLiftAt p I s m := by
  obtain ⟨σ, hσ⟩ := SmoothLifting.exists_isCoordinates (p := p) hW
    (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map (algebraMap A R))
      (algebraMap A R) Ideal.le_comap_map)) ≫ s)
    (by
      rw [Category.assoc, hs, ← Spec.map_comp]
      rfl)
    (range_quotientMap_comp_subset ha h)
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.exists_lift (I.map (algebraMap A R))
    ⟨2, eq_bot_iff.2 (by
      rw [pow_two]
      exact Ideal.mul_le.2 (mul_eq_zero_of_mem_map hI))⟩ σ
  refine ⟨point p hW ψ, point_comp_over hW ψ, ?_⟩
  exact ((map_comp_point hW ψ (Ideal.Quotient.mkₐ A (I.map (algebraMap A R)))).trans
    (congrArg (point p hW) hψ)).trans hσ

/-- The functions on an affine open of a scheme smooth over `A` form a smooth algebra. -/
theorem smooth_functions [Smooth p] (hW : IsAffineOpen W) : Algebra.Smooth A (Functions p W) :=
  RingHom.smooth_algebraMap.1 ((RingHom.Smooth.respectsIso.2 (p.appLE ⊤ W (le_preimage_top p W)).hom
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
    (p.smooth_appLE (isAffineOpen_top _) hW (le_preimage_top p W)) :) )

/-- The map to the algebra inverting a multiple. -/
def awayMap {a c : A} (h : a ∣ c) : Localization.Away a →ₐ[A] Localization.Away c :=
  IsLocalization.Away.liftAlgHom a (f := Algebra.ofId A (Localization.Away c))
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit c))

theorem isUnit_algebraMap_away {a c : A} (h : a ∣ c) :
    IsUnit (algebraMap A (Localization.Away c) a) :=
  isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit c)

theorem away_algHom_ext {a : A} {S : Type u} [CommRing S] [Algebra A S]
    (f g : Localization.Away a →ₐ[A] S) : f = g :=
  (IsLocalization.algHom_subsingleton (Submonoid.powers a)).elim f g

/-- An element of `I` in the algebra inverting `a * b` comes, up to a power of `b`, from one in the
algebra inverting `a`. -/
theorem exists_awayMap_eq_pow_smul {a b : A} {z : Localization.Away (a * b)}
    (hz : z ∈ I.map (algebraMap A (Localization.Away (a * b)))) :
    ∃ n : ℕ, ∃ y ∈ I.map (algebraMap A (Localization.Away a)),
      awayMap (dvd_mul_right a b) y = b ^ n • z := by
  obtain ⟨⟨i, ⟨t, n, rfl⟩⟩, ht⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (a * b)) _).1 hz
  obtain ⟨v, hv⟩ := (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away a) a n)
  have hinv : ∀ {S : Type u} [CommRing S] (f : Localization.Away a →+* S),
      f ↑v⁻¹ * f (algebraMap A _ a ^ n) = 1 := fun f => by
    rw [← map_mul, ← hv, Units.inv_mul, map_one]
  refine ⟨n, ↑v⁻¹ * algebraMap A _ i.1, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ i.2), ?_⟩
  have hu := hinv (awayMap (dvd_mul_right a b)).toRingHom
  simp only [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at hu
  simp only [map_mul, map_pow, AlgHom.commutes, Algebra.smul_def, mul_pow] at ht ⊢
  linear_combination (-(awayMap (dvd_mul_right a b) ↑v⁻¹)) * ht +
    (z * algebraMap A (Localization.Away (a * b)) b ^ n) * hu

/-- What dies on inverting `a * b` is killed by a power of `b`. -/
theorem exists_pow_smul_eq_zero {a b : A} {z : Localization.Away a}
    (hz : awayMap (dvd_mul_right a b) z = 0) : ∃ n : ℕ, b ^ n • z = 0 := by
  obtain ⟨⟨w, ⟨t, k, rfl⟩⟩, hw⟩ := IsLocalization.surj (Submonoid.powers a) z
  have h₀ : algebraMap A (Localization.Away (a * b)) w = 0 := by
    rw [← (awayMap (dvd_mul_right a b)).commutes, ← hw, map_mul, hz, zero_mul]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (a * b))
    (Localization.Away (a * b)) w).1 h₀
  refine ⟨n, ?_⟩
  have hu := (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away a) a (n + k))
  rw [← hu.mul_right_inj, mul_zero]
  have h₁ := congrArg (algebraMap A (Localization.Away a)) hn
  simp only [map_mul, map_pow, map_zero, mul_pow] at h₁ hw ⊢
  rw [Algebra.smul_def, map_pow]
  linear_combination (algebraMap A (Localization.Away a) a ^ n *
    algebraMap A (Localization.Away a) b ^ n) * hw + h₁

end AlgebraicGeometry.SmoothLifting

end
