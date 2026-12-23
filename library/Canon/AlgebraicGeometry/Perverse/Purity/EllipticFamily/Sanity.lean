import Canon.Lemmas.ComplementaryLemmas.FrobeniusCohomology.Functoriality
import Canon.Lemmas.ComplementaryLemmas.FrobeniusCohomology.TateTwist
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic

universe v₁ u₁ u v

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Module

namespace FrobeniusModule

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
  {M N : FrobeniusModule k E}

/-- The image `φ(M)` has dimension at most that of `M` and at most that of `N`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem finrank_image_le (φ : M.Hom N) :
    finrank E φ.image.V ≤ finrank E M.V ∧ finrank E φ.image.V ≤ finrank E N.V :=
  ⟨LinearMap.finrank_range_le _, Submodule.finrank_le _⟩

/-- The image of the zero map is the zero space.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem finrank_image_zero (h : M.degree = N.degree) :
    finrank E (Hom.image ⟨h, 0, fun _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩ :
      FrobeniusModule k E).V = 0 := by
  show finrank E (LinearMap.range (0 : M.V →ₗ[E] N.V)) = 0
  rw [LinearMap.range_zero, finrank_bot]

/-- The image is defined over the field of definition of the source: `M` and `N` have the same
degree.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem degree_image (φ : M.Hom N) : φ.image.degree = M.degree :=
  φ.degree_eq.symm

/-- `Q̄_ℓ(-1)` over `F_2`, the line `ℂ` with geometric Frobenius `2`. -/
noncomputable def ellipticTateTwist : FrobeniusModule (ZMod 2) ℂ where
  V := ℂ
  degree := 1
  frobenius := LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero

/-- On `Q̄_ℓ(-1)` over `F_2`, the image of the identity has Frobenius eigenvalue `2`
(weight `2`).
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem hasEigenvalue_image_id_tateTwist :
    End.HasEigenvalue (Hom.image (⟨rfl, LinearMap.id, fun _ ↦ rfl⟩ :
      ellipticTateTwist.Hom ellipticTateTwist)).frobenius.toLinearMap (2 : ℂ) := by
  let x : (Hom.image (⟨rfl, LinearMap.id, fun _ ↦ rfl⟩ :
      ellipticTateTwist.Hom ellipticTateTwist)).V :=
    ⟨(1 : ℂ), LinearMap.mem_range_self LinearMap.id (1 : ℂ)⟩
  refine End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, ?_⟩
  · exact End.mem_eigenspace_iff.mpr (Subtype.ext rfl)
  · intro h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg Subtype.val h)

/-- A morphism `φ : M → N` carried to `φ' : M' → N'` by isomorphisms `α : M ≅ M'` and
`β : N ≅ N'` (`β ∘ φ = φ' ∘ α`) has its image carried isomorphically onto that of `φ'`. -/
noncomputable def Hom.imageIso {M' N' : FrobeniusModule k E} (φ : M.Hom N) (φ' : M'.Hom N')
    (α : M.Iso M') (β : N.Iso N')
    (h : ∀ v, β.toLinearEquiv (φ.toLinearMap v) = φ'.toLinearMap (α.toLinearEquiv v)) :
    φ.image.Iso φ'.image where
  degree_eq := β.degree_eq
  toLinearEquiv := (β.toLinearEquiv.submoduleMap (LinearMap.range φ.toLinearMap)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [← LinearMap.range_comp, show (β.toLinearEquiv : N.V →ₗ[E] N'.V) ∘ₗ φ.toLinearMap =
        φ'.toLinearMap ∘ₗ (α.toLinearEquiv : M.V →ₗ[E] M'.V) from LinearMap.ext h]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)))
  map_frobenius v := Subtype.ext (β.map_frobenius v.1)

/-- `Q̄_ℓ(-1) ⊕ Q̄_ℓ(-2)` over `F_2`, the plane `ℂ²` with geometric Frobenius
`diag(2, 4)`. -/
noncomputable def ellipticTateTwistSum : FrobeniusModule (ZMod 2) ℂ where
  V := ℂ × ℂ
  degree := 1
  frobenius := (LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero).prodCongr
    (LinearEquiv.smulOfNeZero ℂ ℂ 4 (by norm_num))

/-- Instance: the projection `Q̄_ℓ(-1) ⊕ Q̄_ℓ(-2) → Q̄_ℓ(-1)` over `F_2`, from `ℂ²` with
Frobenius `diag(2, 4)` onto the line with Frobenius `2`: Frobenius-equivariant, neither the
identity nor invertible (it kills the weight-`4` summand), as `H^1_c → H^1` need not be.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
noncomputable def tateTwistProjection : ellipticTateTwistSum.Hom ellipticTateTwist :=
  ⟨rfl, LinearMap.fst ℂ ℂ ℂ, fun _ ↦ rfl⟩

/-- The projection `Q̄_ℓ(-1) ⊕ Q̄_ℓ(-2) → Q̄_ℓ(-1)` has the whole line as its image, and it is not
injective.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem range_tateTwistProjection :
    LinearMap.range tateTwistProjection.toLinearMap = ⊤ ∧
      ¬ Function.Injective tateTwistProjection.toLinearMap := by
  refine ⟨Submodule.range_fst, fun h ↦ ?_⟩
  have h01 := @h ((0, 1) : ℂ × ℂ) 0 rfl
  exact one_ne_zero (congrArg Prod.snd h01)

/-- The inverse of an isomorphism. -/
def Iso.symm (e : M.Iso N) : N.Iso M where
  degree_eq := e.degree_eq.symm
  toLinearEquiv := e.toLinearEquiv.symm
  map_frobenius v := e.toLinearEquiv.injective (by
    rw [e.map_frobenius, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- The composite of two isomorphisms. -/
def Iso.trans {P : FrobeniusModule k E} (e : M.Iso N) (e' : N.Iso P) : M.Iso P where
  degree_eq := e.degree_eq.trans e'.degree_eq
  toLinearEquiv := e.toLinearEquiv.trans e'.toLinearEquiv
  map_frobenius v := (congrArg e'.toLinearEquiv (e.map_frobenius v)).trans (e'.map_frobenius _)

end FrobeniusModule

namespace FrobeniusCohomologyWithCompactSupport

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
  (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E)

/-- For `Y` proper over `L`, forgetting supports is bijective, for every open immersion `j` of `Y`
into a scheme `Z` proper over `L`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem bijective_forgetSupports_of_isProper (L : Type u) [Field L] [Fintype L] [Algebra k L]
    {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j]
    (t : Z ⟶ Spec (CommRingCat.of L)) [IsProper t] [IsProper (j ≫ t)] (K : H.formalism.Fiber Y)
    (i : ℤ) : Function.Bijective (H.forgetSupports L j t K i).toLinearMap := by
  obtain ⟨α, h⟩ := H.exists_iso_extensionByZero L (j ≫ t) t (j ≫ t) j rfl (𝟙 Y)
    (Category.id_comp _) K i
  have h' : ⇑(H.forgetSupports L j t K i).toLinearMap = _ ∘ α.toLinearEquiv :=
    funext fun v ↦ (h v).symm
  rw [h']
  exact (ComplementaryLemmas.bijective_cohomologyMap_id H L (j ≫ t) _ i).comp α.toLinearEquiv.bijective

/-- If the exchanges of neighbouring factors of `K^{⊗n}` are the identity, then `Sym^n K ≅ K^{⊗n}`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_symmetricPower {X : Scheme.{u}} (n : ℕ) (K : H.formalism.Fiber X)
    (h : ∀ i, tensorPowSwap K n i = 𝟙 _) : Nonempty (H.symmetricPower n K ≅ tensorPow K n) := by
  obtain ⟨r, hr, -⟩ := H.existsUnique_symmetricPowerπ n K _ (𝟙 _) fun i ↦ by
    rw [h, Category.comp_id]
  refine ⟨⟨r, H.symmetricPowerπ n K, ?_, hr⟩⟩
  refine (H.existsUnique_symmetricPowerπ n K _ (H.symmetricPowerπ n K)
    (H.swap_symmetricPowerπ n K)).unique ?_ (Category.comp_id _)
  rw [← Category.assoc, hr, Category.id_comp]

/-- `Sym^0 K ≅ Q_ℓ`, the unit.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_symmetricPower_zero {X : Scheme.{u}} (K : H.formalism.Fiber X) :
    Nonempty (H.symmetricPower 0 K ≅ 𝟙_ (H.formalism.Fiber X)) :=
  H.nonempty_iso_symmetricPower 0 K fun _ ↦ rfl

/-- `Sym^1 K ≅ K`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_symmetricPower_one {X : Scheme.{u}} (K : H.formalism.Fiber X) :
    Nonempty (H.symmetricPower 1 K ≅ K) := by
  obtain ⟨e⟩ := H.nonempty_iso_symmetricPower 1 K fun i ↦ by
    cases i with
    | zero => rfl
    | succ i => exact MonoidalCategory.whiskerLeft_id _ _
  exact ⟨e ≪≫ ρ_ K⟩

/-- The sheaf `R^i f_* K` knows the cohomology of the fibres: if `R^i f_* K ≅ R^{i'} f'_* K'` on
`Y`, then at every `x : Spec L → Y` the fibres have `H^i(X_x, K) ≅ H^{i'}(X'_x, K')`, with their
geometric Frobenii. So `R^i f_*` is not the same functor for all `f` and `i`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_fibre_of_iso {X X' Y : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y) [IsProper f]
    [LocallyOfFinitePresentation f] [IsProper f'] [LocallyOfFinitePresentation f']
    (K : H.formalism.Fiber X) (K' : H.formalism.Fiber X') (i i' : ℤ)
    (e : H.higherDirectImage f K i ≅ H.higherDirectImage f' K' i') (L : Type u) [Field L]
    [Fintype L] [Algebra k L] (x : Spec (CommRingCat.of L) ⟶ Y) :
    Nonempty (FrobeniusModule.Iso
      (H.cohomology L (pullback.snd f x) ((H.formalism.inverseImage (pullback.fst f x)).obj K) i)
      (H.cohomology L (pullback.snd f' x)
        ((H.formalism.inverseImage (pullback.fst f' x)).obj K') i')) := by
  obtain ⟨a⟩ := H.higherDirectImage_stalk f K i L x
  obtain ⟨b⟩ := H.higherDirectImage_stalk f' K' i' L x
  obtain ⟨c⟩ := H.cohomology_iso L (𝟙 _) (𝟙 _) (Iso.refl _) (Category.id_comp _) _ _
    ((Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op _⟩)).app _ ≪≫
      (H.formalism.inverseImage x).mapIso e.symm) 0
  exact ⟨(a.symm.trans c).trans b⟩

/-- The coefficients `Sym^1 R^1 f_* Q_ℓ` of `k^{(1)}` know the family of elliptic curves: their
stalk at `x : Spec L → S` is `H^1` of the elliptic curve `A_x`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_ellipticSymmetricPower_one {S : Scheme.{u}} (A : Scheme.EllipticCurve S)
    (L : Type u) [Field L] [Fintype L] [Algebra k L] (x : Spec (CommRingCat.of L) ⟶ S) :
    Nonempty (FrobeniusModule.Iso
      (H.cohomology L (𝟙 _)
        ((H.formalism.inverseImage x).obj (H.ellipticSymmetricPower A 1)) 0)
      (H.cohomology L (pullback.snd A.obj.X.hom x) (𝟙_ _) 1)) := by
  have : IsProper A.obj.X.hom := A.property.1
  have : SmoothOfRelativeDimension 1 A.obj.X.hom := A.property.2.1
  have : Smooth A.obj.X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨e⟩ := H.nonempty_iso_symmetricPower_one (H.higherDirectImage A.obj.X.hom (𝟙_ _) 1)
  obtain ⟨a⟩ := H.higherDirectImage_stalk A.obj.X.hom (𝟙_ _) 1 L x
  obtain ⟨b⟩ := H.cohomology_iso L (𝟙 _) (𝟙 _) (Iso.refl _) (Category.id_comp _) _ _
    ((Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op _⟩)).app _ ≪≫
      (H.formalism.inverseImage x).mapIso e.symm) 0
  obtain ⟨c⟩ := H.cohomology_iso L (pullback.snd A.obj.X.hom x) (pullback.snd A.obj.X.hom x)
    (Iso.refl _) (Category.id_comp _) ((H.formalism.inverseImage _).obj (𝟙_ _)) (𝟙_ _)
    ((Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op _⟩)).app _ ≪≫
      Functor.Monoidal.εIso (H.formalism.inverseImage (pullback.fst A.obj.X.hom x))) 1
  exact ⟨(b.trans a).trans c⟩

/-- When `S₀` is proper over `F_q`, `k^{(n)}` is all of `H^1(S, Sym^n R^1 f_* Q_ℓ)`: they have
the same dimension.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem finrank_parabolicSymmetricPowerCohomology_of_isProper {S Z : Scheme.{u}} (j : S ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] (t : Z ⟶ Spec (CommRingCat.of k)) [IsProper t]
    [IsProper (j ≫ t)] (A : Scheme.EllipticCurve S) (n : ℕ) :
    finrank E (H.parabolicSymmetricPowerCohomology j t A n).V =
      finrank E (H.cohomology k (j ≫ t) (H.ellipticSymmetricPower A n) 1).V :=
  (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr
    (H.bijective_forgetSupports_of_isProper k j t _ 1).2)).finrank_eq

/-- `k^{(n)}` does not depend on the compactification `j : S₀ → Z`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_parabolicSymmetricPowerCohomology {S Z Z' : Scheme.{u}} (j : S ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] (t : Z ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (j' : S ⟶ Z') [IsOpenImmersion j'] [QuasiCompact j'] (t' : Z' ⟶ Spec (CommRingCat.of k))
    [IsProper t'] (h : j' ≫ t' = j ≫ t) (A : Scheme.EllipticCurve S) (n : ℕ) :
    Nonempty ((H.parabolicSymmetricPowerCohomology j t A n).Iso
      (H.parabolicSymmetricPowerCohomology j' t' A n)) := by
  obtain ⟨α, hα⟩ := H.exists_iso_extensionByZero k (j ≫ t) t t' j rfl j' h
    (H.ellipticSymmetricPower A n) 1
  have key (s : S ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
      (hs : j' ≫ t' = s) : Nonempty ((H.cohomologyMap k s t' j' hs (inv
        ((H.extensionByZeroAdjunction j').unit.app (H.ellipticSymmetricPower A n))) 1).image.Iso
      (H.parabolicSymmetricPowerCohomology j' t' A n)) := by
    subst hs
    exact ⟨rfl, LinearEquiv.refl E _, fun _ ↦ rfl⟩
  obtain ⟨β⟩ := key (j ≫ t) h
  exact ⟨(FrobeniusModule.Hom.imageIso (H.forgetSupports k j t _ 1) _ α
    ⟨rfl, LinearEquiv.refl E _, fun _ ↦ rfl⟩ fun v ↦ (hα v).symm).trans β⟩

/-- `k^{(0)}` is the image of `H^1_c(S, Q_ℓ) → H^1(S, Q_ℓ)`, as a Frobenius module: `Sym^0 K ≅ Q_ℓ`,
and forgetting supports is natural in the coefficients.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem nonempty_iso_parabolicSymmetricPowerCohomology_zero {S Z : Scheme.{u}} (j : S ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] (t : Z ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (A : Scheme.EllipticCurve S) :
    Nonempty ((H.parabolicSymmetricPowerCohomology j t A 0).Iso
      (H.forgetSupports k j t (𝟙_ (H.formalism.Fiber S)) 1).image) := by
  obtain ⟨e⟩ : Nonempty (H.ellipticSymmetricPower A 0 ≅ 𝟙_ _) :=
    H.nonempty_iso_symmetricPower_zero _
  exact ⟨FrobeniusModule.Hom.imageIso _ _
    (ComplementaryLemmas.coefficientIso H k t ((H.extensionByZero j).mapIso e) 1)
    (ComplementaryLemmas.coefficientIso H k (j ≫ t) e 1) fun v ↦
      (LinearMap.congr_fun (ComplementaryLemmas.forgetSupports_naturality H k j t e.hom 1) v).symm⟩

open ComplementaryLemmas in
/-- Instance: the formalism of Tate twists, `D(X) = {0} ∪ {Q_ℓ(n)}`, in which every scheme has the
cohomology of a point. `R^i f_*` is the identity for `i = 0` and zero otherwise,
`Sym^m Q_ℓ(n) = Q_ℓ(mn)`, and `f^*` and `j_!` are the identity. It is not the `ℓ`-adic cohomology of
general schemes.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
noncomputable def tateTwist : FrobeniusCohomologyWithCompactSupport.{0, 0} k E where
  toFrobeniusCohomology := TateTwist.cohomology k E
  higherDirectImage _ _ _ K i := Discrete.mk (TateTwist.truncate (Discrete.as K) i)
  higherDirectImage_stalk _ _ _ K i _ _ _ _ _ :=
    TateTwist.nonempty_stalkIso_truncate k E _ (Discrete.as K) i
  higherDirectImage_degree _ _ _ _ _ _ _ _ _ _ _ hj :=
    TateTwist.subsingleton_stalk k E _ fun h ↦ hj h.1
  symmetric _ := TateTwist.symmetric
  symmetricPower n K := tensorPow K n
  symmetricPowerπ _ _ := 𝟙 _
  swap_symmetricPowerπ _ _ _ := TateTwist.hom_ext _ _
  existsUnique_symmetricPowerπ _ _ _ g _ := ⟨g, Category.id_comp g, fun _ _ ↦ TateTwist.hom_ext _ _⟩
  cohomologyMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ i :=
    let e := TateTwist.stalkIso k E _ (Discrete.eq_of_hom φ) i
    ⟨e.degree_eq, e.toLinearEquiv.toLinearMap, e.map_frobenius⟩
  cohomologyMap_id _ _ _ _ _ _ _ _ _ _ := rfl
  cohomologyMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ ψ i :=
    LinearMap.ext (TateTwist.stalkIso_trans_apply k E _ (Discrete.eq_of_hom φ)
      (Discrete.eq_of_hom ψ) i)
  extensionByZero _ := TateTwist.extension
  extensionByZeroAdjunction j := TateTwist.extensionAdjunction j
  isIso_unit j := TateTwist.isIso_unit j
  exists_iso_extensionByZero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    ⟨⟨rfl, LinearEquiv.refl E _, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

open ComplementaryLemmas in
/-- In the formalism of Tate twists, the image of `H^0_c(S, Q_ℓ(n)) → H^0(S, Q_ℓ(n))` for
`S = Spec F̄_q` is a line on which the geometric Frobenius acts by `q^{-n}`.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
theorem frobenius_tateTwist (n : ℤ) :
    let M := ((tateTwist (k := k) (E := E)).forgetSupports k (𝟙 _) (𝟙 _)
      (Discrete.mk (TateTwist.twist n) : Discrete TateTwist.Coefficient) 0).image
    finrank E M.V = 1 ∧ ∀ v : M.V, M.frobenius v = ((Fintype.card k : E) ^ (-n)) • v := by
  refine ⟨(LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr
    (bijective_forgetSupports_of_isProper tateTwist k (𝟙 _) (𝟙 _) _ 0).2)).finrank_eq.trans ?_,
    fun v ↦ Subtype.ext ?_⟩
  · change finrank E (Fin (if (0 : ℤ) = 0 ∧ TateTwist.twist n ≠ 0 then 1 else 0) → E) = 1
    rw [finrank_fin_fun, if_pos ⟨rfl, WithZero.coe_ne_zero⟩]
  · change (TateTwist.scalar k E (finrank k k) (TateTwist.twist n) : E) • v.1 = _
    rw [finrank_self, TateTwist.scalar, Units.val_zpow_eq_zpow_val, Nat.cast_one, mul_one]
    rfl

end FrobeniusCohomologyWithCompactSupport
