import Canon.AlgebraicGeometry.AbelianVariety.Albanese
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

/-- The one-point `k`-scheme `Spec k` is an abelian variety (of dimension zero). -/
instance isAbelianVariety_point_albanese :IsAbelianVariety (𝟙_ (Over (Spec (.of k)))) := by
  have : GeometricallyReduced (𝟙 (Spec (.of k))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of k))) := by constructor
  have : IsAlgebraicVariety (𝟙 (Spec (.of k))) := by constructor
  have hG : IsGroupVariety (𝟙_ (Over (Spec (.of k)))) := { toIsAlgebraicVariety := this }
  have hP : IsProper (𝟙 (Spec (.of k))) := inferInstance
  have hC : ConnectedSpace (Spec (.of k)) := inferInstance
  exact { hG, hP with connectedSpace := hC }

/-- The one-point `k`-scheme `Spec k` is irreducible. -/
instance irreducibleSpace_point : IrreducibleSpace (𝟙_ (Over (Spec (.of k)))).left :=
  inferInstanceAs (IrreducibleSpace (Spec (.of k)))

/-- Degenerate case: the Albanese variety of the point is the point, via the identity. Every
pointed map from the point is the zero homomorphism.
Catalogue: nt-def-albanese-variety-2. -/
theorem isAlbaneseMap_point :
    IsAlbaneseMap (𝟙 (𝟙_ (Over (Spec (.of k))))) (𝟙 (𝟙_ (Over (Spec (.of k))))) where
  point_comp := toUnit_unique _ _
  universal B _ _ ψ hψ := by
    rw [Category.id_comp] at hψ
    subst hψ
    exact ⟨η[B], ⟨inferInstance, Category.id_comp _⟩,
      fun f hf => (Category.id_comp f).symm.trans hf.2⟩

/-- `isAlbaneseMap_point` over `ℚ`.
Catalogue: nt-def-albanese-variety-2. -/
theorem isAlbaneseMap_point_rat :
    IsAlbaneseMap (𝟙 (𝟙_ (Over (Spec (.of ℚ))))) (𝟙 (𝟙_ (Over (Spec (.of ℚ))))) :=
  isAlbaneseMap_point

/-- Non-instance: for a nonzero abelian variety `A`, the zero map `η : Spec k ⟶ A` is not an
Albanese map of the point, because `𝟙 A` and `0` both factor it.
Catalogue: nt-def-albanese-variety-2. -/
theorem not_isAlbaneseMap_eta (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (hA : 𝟙 A ≠ toUnit A ≫ η[A]) : ¬ IsAlbaneseMap (𝟙 (𝟙_ (Over (Spec (.of k))))) η[A] := by
  intro h
  obtain ⟨f, -, hf⟩ := h.universal A η[A] (Category.id_comp _)
  have h1 := hf (𝟙 A) ⟨inferInstance, Category.comp_id _⟩
  have h2 := hf (toUnit A ≫ η[A]) ⟨inferInstance, by
    rw [← Category.assoc, toUnit_unique (η[A] ≫ toUnit A) (𝟙 _), Category.id_comp]⟩
  exact hA (h1.trans h2.symm)

/-- Characterisation: a homomorphism `f : A ⟶ A` fixing an Albanese map `φ` (`f ∘ φ = φ`) is
the identity, so `(A, φ)` has no nontrivial automorphisms.
Catalogue: nt-def-albanese-variety-2. -/
theorem IsAlbaneseMap.eq_id_of_comp_eq {X A : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianVariety A] {x : 𝟙_ (Over (Spec (.of k))) ⟶ X} {φ : X ⟶ A}
    (h : IsAlbaneseMap x φ) (f : A ⟶ A) [IsMonHom f] (hf : φ ≫ f = φ) : f = 𝟙 A := by
  obtain ⟨g, -, hg⟩ := h.universal A φ h.point_comp
  exact (hg f ⟨inferInstance, hf⟩).trans (hg (𝟙 A) ⟨inferInstance, Category.comp_id _⟩).symm

/-- The Albanese variety of the point over `ℚ`: the point, with the identity.
Catalogue: nt-def-albanese-variety-2. -/
noncomputable def pointedAlbaneseVarietyPointRat :
    PointedAlbaneseVariety (𝟙_ (Over (Spec (.of ℚ)))) (𝟙 _) where
  A := 𝟙_ (Over (Spec (.of ℚ)))
  map := 𝟙 _
  isAlbaneseMap := isAlbaneseMap_point

/-- Every Albanese variety of the point is the zero abelian variety,
`𝟙 = 0 : Alb ⟶ Alb`.
Catalogue: nt-def-albanese-variety-2. -/
theorem PointedAlbaneseVariety.id_eq_zero_of_point
    (a : PointedAlbaneseVariety (𝟙_ (Over (Spec (.of k)))) (𝟙 _)) :
    𝟙 a.A = toUnit a.A ≫ η[a.A] := by
  have hmap : a.map = η[a.A] := (Category.id_comp _).symm.trans a.isAlbaneseMap.point_comp
  obtain ⟨g, -, hg⟩ := a.isAlbaneseMap.universal a.A a.map a.isAlbaneseMap.point_comp
  refine (hg (𝟙 _) ⟨inferInstance, Category.comp_id _⟩).trans
    (hg (toUnit a.A ≫ η[a.A]) ⟨inferInstance, ?_⟩).symm
  rw [hmap, ← Category.assoc, toUnit_unique (η[a.A] ≫ toUnit a.A) (𝟙 _), Category.id_comp]

/-- Degenerate case: for `C = J = Spec k` the map `C × C ⟶ J` is an Albanese difference map.
Catalogue: nt-def-albanese-variety. -/
theorem isAlbaneseDifferenceMap_point :
    IsAlbaneseDifferenceMap
      (toUnit (𝟙_ (Over (Spec (.of k))) ⊗ 𝟙_ (Over (Spec (.of k))))) where
  diagonal_comp := toUnit_unique _ _
  universal B _ _ φ hφ := by
    have hsec : toUnit (𝟙_ (Over (Spec (.of k))) ⊗ 𝟙_ (Over (Spec (.of k)))) ≫
        lift (𝟙 _) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> exact toUnit_unique _ _
    have hφ' : φ = toUnit _ ≫ η[B] := by
      rw [← Category.id_comp φ, ← hsec, Category.assoc, hφ, ← Category.assoc,
        toUnit_unique (toUnit _ ≫ toUnit _) (toUnit _)]
    refine ⟨η[B], ⟨inferInstance, hφ'.symm⟩, fun ψ hψ => ?_⟩
    have := hψ.1
    have h1 := IsMonHom.one_hom ψ
    rwa [toUnit_unique η[𝟙_ (Over (Spec (.of k)))] (𝟙 _), Category.id_comp] at h1

/-- `isAlbaneseDifferenceMap_point` over `ℚ`.
Catalogue: nt-def-albanese-variety. -/
theorem isAlbaneseDifferenceMap_point_rat :
    IsAlbaneseDifferenceMap
      (toUnit (𝟙_ (Over (Spec (.of ℚ))) ⊗ 𝟙_ (Over (Spec (.of ℚ))))) :=
  isAlbaneseDifferenceMap_point

/-- Non-instance: for a nonzero abelian variety `A`, the zero map `C × C ⟶ A` with `C = Spec k`
is not an Albanese difference map, because `𝟙 A` and `0` both factor it.
Catalogue: nt-def-albanese-variety. -/
theorem not_isAlbaneseDifferenceMap_zero (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety A] (hA : 𝟙 A ≠ toUnit A ≫ η[A]) :
    ¬ IsAlbaneseDifferenceMap
      (toUnit (𝟙_ (Over (Spec (.of k))) ⊗ 𝟙_ (Over (Spec (.of k)))) ≫ η[A]) := by
  intro h
  obtain ⟨ψ, -, hψ⟩ := h.universal A _ h.diagonal_comp
  have h1 := hψ (𝟙 A) ⟨inferInstance, Category.comp_id _⟩
  have h2 := hψ (toUnit A ≫ η[A]) ⟨inferInstance, by
    simp only [Category.assoc]
    rw [← Category.assoc η[A], toUnit_unique (η[A] ≫ toUnit A) (𝟙 _), Category.id_comp]⟩
  exact hA (h1.trans h2.symm)

/-- Test (degree prime to the characteristic, in its easiest instance): an isogeny of degree
`[k(A) : k(B)] = 1` is separable.
Catalogue: nt-def-separable-isogeny. -/
theorem IsSeparableIsogeny.of_isogenyFunctionFieldDegree_eq_one {A B : Over (Spec (.of k))}
    [GrpObj A] [GrpObj B] [IrreducibleSpace A.left] {f : A ⟶ B} (hf : IsIsogeny f)
    (h : isogenyFunctionFieldDegree f = 1) : IsSeparableIsogeny f := by
  refine { toIsIsogeny := hf, isSeparable := ?_ }
  let := (f.left.residueFieldMap (genericPoint A.left)).hom.toAlgebra
  have h1 : Module.finrank (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left)) = 1 := h
  have htop := Subalgebra.bot_eq_top_of_finrank_eq_one h1
  refine ⟨fun y => ?_⟩
  have hy : y ∈ (⊥ : Subalgebra (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left))) := htop ▸ Algebra.mem_top
  obtain ⟨x, rfl⟩ := Algebra.mem_bot.mp hy
  exact isSeparable_algebraMap x

/-- An isogeny whose degree `[k(A) : k(B)]` is finite (nonzero) and prime to the
exponential characteristic of `k` is separable. The inseparable degree of `k(A) / k(B)` is a power
of the exponential characteristic dividing the degree, hence `1`.
Catalogue: nt-def-separable-isogeny. -/
theorem IsSeparableIsogeny.of_coprime_ringExpChar {A B : Over (Spec (.of k))}
    [GrpObj A] [GrpObj B] [IrreducibleSpace A.left] {f : A ⟶ B} (hf : IsIsogeny f)
    (h0 : isogenyFunctionFieldDegree f ≠ 0)
    (hcop : Nat.Coprime (isogenyFunctionFieldDegree f) (ringExpChar k)) :
    IsSeparableIsogeny f := by
  refine { toIsIsogeny := hf, isSeparable := ?_ }
  let := (f.left.residueFieldMap (genericPoint A.left)).hom.toAlgebra
  have hd : Module.finrank (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left)) = isogenyFunctionFieldDegree f := rfl
  have : FiniteDimensional (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left)) :=
    Module.finite_of_finrank_pos (hd ▸ Nat.pos_of_ne_zero h0)
  let e : k →+* B.left.residueField (f.left (genericPoint A.left)) :=
    (B.left.Γevaluation _).hom.comp (B.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have : ExpChar (B.left.residueField (f.left (genericPoint A.left))) (ringExpChar k) :=
    expChar_of_injective_ringHom e.injective _
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow
    (B.left.residueField (f.left (genericPoint A.left)))
    (A.left.residueField (genericPoint A.left)) (ringExpChar k)
  have hmul := Field.finSepDegree_mul_finInsepDegree
    (B.left.residueField (f.left (genericPoint A.left)))
    (A.left.residueField (genericPoint A.left))
  have h1 : ringExpChar k ^ n = 1 :=
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left n hcop.symm)
      ⟨_, by rw [← hd, ← hmul, hn, mul_comm]⟩
  exact (Field.finSepDegree_eq_finrank_iff _ _).1
    (by rw [← hmul, hn, h1]; exact (_root_.mul_one _).symm)

/-- Non-instance: an isogeny whose function field extension `k(A) / k(B)` is purely inseparable
and nontrivial (a Frobenius isogeny, say) is not separable.
Catalogue: nt-def-separable-isogeny. -/
theorem not_isSeparableIsogeny_of_isPurelyInseparable {A B : Over (Spec (.of k))} [GrpObj A]
    [GrpObj B] [IrreducibleSpace A.left] {f : A ⟶ B}
    (hpi : letI := (f.left.residueFieldMap (genericPoint A.left)).hom.toAlgebra
      IsPurelyInseparable (B.left.residueField (f.left (genericPoint A.left)))
        (A.left.residueField (genericPoint A.left)))
    (hne : ¬ Function.Surjective (f.left.residueFieldMap (genericPoint A.left)).hom) :
    ¬ IsSeparableIsogeny f := by
  intro hs
  let := (f.left.residueFieldMap (genericPoint A.left)).hom.toAlgebra
  have : IsPurelyInseparable (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left)) := hpi
  have : Algebra.IsSeparable (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left)) := hs.isSeparable
  exact hne (IsPurelyInseparable.surjective_algebraMap_of_isSeparable _ _)

/-- Degenerate case: the identity of an irreducible group scheme is a separable isogeny.
Catalogue: nt-def-separable-isogeny. -/
theorem isSeparableIsogeny_id (A : Over (Spec (.of k))) [GrpObj A] [IrreducibleSpace A.left] :
    IsSeparableIsogeny (𝟙 A) :=
  IsSeparableIsogeny.of_isogenyFunctionFieldDegree_eq_one
    { isMonHom := inferInstance
      surjective := inferInstanceAs (Surjective (𝟙 A.left))
      isFinite_kernel := by
        have : IsIso (Over.Hom.left (𝟙 A)) := inferInstanceAs (IsIso (𝟙 A.left))
        infer_instance }
    (Scheme.Hom.residueDegree_id _)

/-- `isSeparableIsogeny_id` for the point over `ℚ`.
Catalogue: nt-def-separable-isogeny. -/
theorem isSeparableIsogeny_id_point_rat : IsSeparableIsogeny (𝟙 (𝟙_ (Over (Spec (.of ℚ))))) :=
  isSeparableIsogeny_id _

namespace AlbaneseGm

open LaurentPolynomial

/-- If `f : X ⟶ Y` with `X` affine is integral on global sections, then every residue field
extension `κ(x) / κ(f x)` is algebraic. Every element of `κ(x)` is a quotient of values of
global sections of `X`, and those values are integral over `κ(f x)`. -/
theorem isAlgebraic_residueFieldMap {X Y : Scheme.{0}} [IsAffine X] (f : X ⟶ Y)
    (hf : f.appTop.hom.IsIntegral) (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) := by
  let := (f.residueFieldMap x).hom.toAlgebra
  have hint (a : Γ(X, ⊤)) : _root_.IsIntegral (Y.residueField (f x)) (X.Γevaluation x a) := by
    obtain ⟨p, hp, hpa⟩ := hf a
    refine ⟨p.map (Y.Γevaluation (f x)).hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (Y.residueField (f x)) (X.residueField x)).comp
        (Y.Γevaluation (f x)).hom = (X.Γevaluation x).hom.comp f.appTop.hom := by
      ext a
      exact Scheme.Γevaluation_naturality_apply f x a
    rw [hcomp, ← Polynomial.hom_eval₂, hpa, map_zero]
  refine ⟨fun z => ?_⟩
  let hU := isAffineOpen_top X
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
  have hloc := hU.isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨s, rfl⟩ := X.residue_surjective x z
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.mk'_surjective
    (hU.primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl s
  change IsLocalization.mk' _ b c = s at hbc
  have hunit : IsUnit (algebraMap Γ(X, ⊤) (X.presheaf.stalk x) c) :=
    IsLocalization.map_units _ c
  have hs : s = algebraMap Γ(X, ⊤) _ b * (hunit.unit⁻¹ : (X.presheaf.stalk x)ˣ) := by
    rw [← hbc, IsLocalization.mk'_eq_mul_mk'_one]
    congr 1
    apply hunit.mul_left_cancel
    rw [IsUnit.mul_val_inv, IsLocalization.mk'_spec', map_one]
  have hev (a : Γ(X, ⊤)) :
      X.residue x (algebraMap Γ(X, ⊤) _ a) = X.Γevaluation x a := rfl
  have hinv : X.residue x (hunit.unit⁻¹ : (X.presheaf.stalk x)ˣ) = (X.Γevaluation x c)⁻¹ := by
    rw [← hev]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  rw [hs, map_mul, hinv, hev]
  exact ((hint b).isAlgebraic).mul ((hint c).isAlgebraic.inv)

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `ℚ`. -/
noncomputable abbrev gmRat : Over (Spec (.of ℚ)) :=
  (Spec (.of (LaurentPolynomial ℚ))).asOver (Spec (.of ℚ))

/-- `𝔾_m` is irreducible: `ℚ[T, T⁻¹]` is a domain. -/
instance irreducibleSpace_gmRat : IrreducibleSpace gmRat.left :=
  inferInstanceAs (IrreducibleSpace (Spec (.of (LaurentPolynomial ℚ))))

/-- `𝔾_m` is affine. -/
instance isAffine_gmRat : IsAffine gmRat.left :=
  inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial ℚ))))

/-- The comorphism of squaring on `𝔾_m`: the convolution square of the identity of `ℚ[T, T⁻¹]`. -/
noncomputable def sqConv : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentPolynomial ℚ) :=
  WithConv.toConv (AlgHom.id ℚ _) * WithConv.toConv (AlgHom.id ℚ _)

/-- The squaring map `x ↦ x²` of `𝔾_m` over `ℚ`. -/
noncomputable def gmSquare : gmRat ⟶ gmRat := Spec.mapMulEquiv sqConv

/-- The comorphism of squaring sends `T ^ n` to `T ^ (2 n)`. -/
theorem sqConv_T (n : ℤ) : sqConv.ofConv (T n) = T (2 * n) := by
  rw [two_mul, T_add]
  exact AddMonoidAlgebra.convMul_algHom_single_one _ _ n

/-- The comorphism of squaring is `mapDomain` along `n ↦ 2 n`. -/
theorem sqConv_eq : sqConv.ofConv =
    AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.mulLeft (2 : ℤ)) := by
  apply AddMonoidAlgebra.algHom_ext
  intro n
  change sqConv.ofConv (T n) = _
  rw [sqConv_T]
  change _ = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl
  case single_zero_left => exact Subsingleton.elim _ _

/-- The comorphism `T ↦ T²` of squaring is injective. -/
theorem injective_sqConv : Function.Injective sqConv.ofConv := by
  rw [sqConv_eq]
  exact AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ (two_ne_zero' ℤ))

/-- `ℚ[T, T⁻¹]` is integral over itself through `T ↦ T²`: `T ^ n` is a root of `X² - T ^ (2 n)`. -/
theorem isIntegral_sqConv : sqConv.ofConv.toRingHom.IsIntegral := by
  have hT (n : ℤ) : sqConv.ofConv.toRingHom.IsIntegralElem (T n) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (T n), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    have : sqConv.ofConv.toRingHom (T n) = T n ^ 2 := by
      change sqConv.ofConv (T n) = _
      rw [sqConv_T, T_pow]; norm_num
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, this, sub_self]
  have hC (a : ℚ) : sqConv.ofConv.toRingHom.IsIntegralElem (C a) := by
    have : (C a : LaurentPolynomial ℚ) = sqConv.ofConv.toRingHom (C a) := by
      change _ = sqConv.ofConv (algebraMap ℚ _ a)
      rw [AlgHom.commutes]; rfl
    rw [this]
    exact RingHom.isIntegralElem_map _
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | C_mul_T n a => exact (hC a).mul _ (hT n)

/-- The comorphism `T ↦ T²` of squaring is finite (integral and of finite type). -/
theorem finite_sqConv : sqConv.ofConv.toRingHom.Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨isIntegral_sqConv, ?_⟩
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℚ (LaurentPolynomial ℚ)) ?_
  have : sqConv.ofConv.toRingHom.comp (algebraMap ℚ (LaurentPolynomial ℚ)) =
      algebraMap ℚ (LaurentPolynomial ℚ) := sqConv.ofConv.comp_algebraMap
  rw [this]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The underlying morphism of schemes of squaring is `Spec` of `T ↦ T²`. -/
theorem gmSquare_left :
    gmSquare.left = Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom) := rfl

/-- Squaring is the square of the identity in the group `Hom(𝔾_m, 𝔾_m)`. -/
theorem gmSquare_eq : gmSquare = 𝟙 gmRat * 𝟙 gmRat := by
  have h : Spec.mapMulEquiv (WithConv.toConv (AlgHom.id ℚ (LaurentPolynomial ℚ))) = 𝟙 gmRat := by
    ext1
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [gmSquare, sqConv, map_mul, h]

/-- Squaring is a homomorphism of group schemes (`𝔾_m` is commutative). -/
instance isMonHom_gmSquare : IsMonHom gmSquare := by
  rw [gmSquare_eq]
  exact (endHomSubgroup gmRat).mul_mem (show IsMonHom (𝟙 gmRat) from inferInstance)
    (show IsMonHom (𝟙 gmRat) from inferInstance)

/-- Squaring `x ↦ x²` on `𝔾_m` over `ℚ` is an isogeny, with kernel `μ₂`. -/
theorem isIsogeny_gmSquare : IsIsogeny gmSquare where
  isMonHom := inferInstance
  surjective := by
    refine ⟨?_⟩
    rw [gmSquare_left, Spec.map_base]
    exact isIntegral_sqConv.comap_surjective injective_sqConv
  isFinite_kernel := by
    have : IsFinite (Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom)) := by
      rw [IsFinite.SpecMap_iff]
      exact finite_sqConv
    have : IsFinite gmSquare.left := this
    infer_instance

/-- Squaring is integral on global sections: `Γ(𝔾_m)` is `ℚ[T, T⁻¹]` up to the isomorphism
`ΓSpecIso`, and `T ↦ T²` is integral. -/
theorem isIntegral_gmSquare_appTop : gmSquare.left.appTop.hom.IsIntegral := by
  show (Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom)).appTop.hom.IsIntegral
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom sqConv.ofConv.toRingHom)
  have h' : (Spec.map (CommRingCat.ofHom sqConv.ofConv.toRingHom)).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom sqConv.ofConv.toRingHom ≫
        (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h', CommRingCat.hom_comp, CommRingCat.hom_comp]
  refine RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.surjective)
    (RingHom.IsIntegral.trans _ _ isIntegral_sqConv (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.surjective))

/-- Every residue field of `𝔾_m` has characteristic zero: it is a `ℚ`-algebra. -/
instance charZero_residueField_gmRat (y : gmRat.left) : CharZero (gmRat.left.residueField y) :=
  charZero_of_injective_ringHom
    ((gmRat.left.Γevaluation y).hom.comp ((Scheme.ΓSpecIso _).inv.hom.comp
      (algebraMap ℚ (LaurentPolynomial ℚ)))).injective

/-- Every element of the residue field `κ(x)` of an affine scheme `X` is a quotient
`a(x) / c(x)` of values of global sections, with `c(x) ≠ 0`. -/
theorem exists_eq_Γevaluation_mul_inv {X : Scheme.{0}} [IsAffine X] (x : X)
    (z : X.residueField x) : ∃ a c : Γ(X, ⊤), X.Γevaluation x c ≠ 0 ∧
      z = X.Γevaluation x a * (X.Γevaluation x c)⁻¹ := by
  let hU := isAffineOpen_top X
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
  have hloc := hU.isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨s, rfl⟩ := X.residue_surjective x z
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.mk'_surjective
    (hU.primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl s
  change IsLocalization.mk' _ b c = s at hbc
  have hunit : IsUnit (algebraMap Γ(X, ⊤) (X.presheaf.stalk x) c) :=
    IsLocalization.map_units _ c
  have hs : s = algebraMap Γ(X, ⊤) _ b * (hunit.unit⁻¹ : (X.presheaf.stalk x)ˣ) := by
    rw [← hbc, IsLocalization.mk'_eq_mul_mk'_one]
    congr 1
    apply hunit.mul_left_cancel
    rw [IsUnit.mul_val_inv, IsLocalization.mk'_spec', map_one]
  have hev (a : Γ(X, ⊤)) :
      X.residue x (algebraMap Γ(X, ⊤) _ a) = X.Γevaluation x a := rfl
  have hinv : X.residue x (hunit.unit⁻¹ : (X.presheaf.stalk x)ˣ) = (X.Γevaluation x c)⁻¹ := by
    rw [← hev]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  refine ⟨b, c, fun h0 => ?_, by rw [hs, map_mul, hinv, hev]⟩
  have h1 := congrArg (X.residue x) hunit.mul_val_inv
  rw [map_mul, hev, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-- Evaluation of global sections at the generic point of an integral scheme is injective. -/
theorem injective_Γevaluation_genericPoint {X : Scheme.{0}} [IsIntegral X] :
    Function.Injective (X.Γevaluation (genericPoint X)) := by
  have hg := germ_injective_of_isIntegral X (U := ⊤) (genericPoint X) trivial
  have hr : Function.Injective (X.residue (genericPoint X)).hom :=
    @RingHom.injective X.functionField _ _ _ _ _ (X.residue (genericPoint X)).hom
  exact hr.comp hg

variable (p : ℕ) [Fact p.Prime]

/-- The multiplicative group `𝔾_m = Spec 𝔽_p[T, T⁻¹]` over `𝔽_p = ZMod p`. -/
noncomputable abbrev gmZMod : Over (Spec (.of (ZMod p))) :=
  (Spec (.of (LaurentPolynomial (ZMod p)))).asOver (Spec (.of (ZMod p)))

/-- `𝔾_m` over `𝔽_p` is irreducible: `𝔽_p[T, T⁻¹]` is a domain. -/
instance irreducibleSpace_gmZMod : IrreducibleSpace (gmZMod p).left :=
  inferInstanceAs (IrreducibleSpace (Spec (.of (LaurentPolynomial (ZMod p)))))

/-- The comorphism of Frobenius on `𝔾_m`: the `p`-th convolution power of the identity. -/
noncomputable def frobConv :
    WithConv (LaurentPolynomial (ZMod p) →ₐ[ZMod p] LaurentPolynomial (ZMod p)) :=
  WithConv.toConv (AlgHom.id (ZMod p) _) ^ p

/-- The `(m + 1)`-st convolution power of the identity sends `T ^ n` to `T ^ ((m + 1) n)`. -/
theorem convPow_T (m : ℕ) (n : ℤ) :
    (WithConv.toConv (AlgHom.id (ZMod p) (LaurentPolynomial (ZMod p))) ^ (m + 1)).ofConv (T n) =
      T ((m + 1 : ℕ) * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, show (((m + 1 + 1 : ℕ) : ℤ) * n) = ((m + 1 : ℕ) : ℤ) * n + n by push_cast; ring,
      T_add, ← ih]
    exact AddMonoidAlgebra.convMul_algHom_single_one _ _ n

/-- The comorphism of Frobenius sends `T ^ n` to `T ^ (p n)`. -/
theorem frobConv_T (n : ℤ) : (frobConv p).ofConv (T n) = T (p * n) := by
  have h := convPow_T p (p - 1) n
  rwa [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at h

/-- The comorphism of Frobenius is `mapDomain` along `n ↦ p n`. -/
theorem frobConv_eq : (frobConv p).ofConv =
    AddMonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (AddMonoidHom.mulLeft (p : ℤ)) := by
  apply AddMonoidAlgebra.algHom_ext
  intro n
  change (frobConv p).ofConv (T n) = _
  rw [frobConv_T]
  change _ = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl
  case single_zero_left => exact Subsingleton.elim _ _

/-- The comorphism `T ↦ T ^ p` of Frobenius is injective. -/
theorem injective_frobConv : Function.Injective (frobConv p).ofConv := by
  rw [frobConv_eq]
  exact AddMonoidAlgebra.mapDomain_injective
    (mul_right_injective₀ (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

/-- `𝔽_p[T, T⁻¹]` is integral over itself through `T ↦ T ^ p`. -/
theorem isIntegral_frobConv : (frobConv p).ofConv.toRingHom.IsIntegral := by
  have hT (n : ℤ) : (frobConv p).ofConv.toRingHom.IsIntegralElem (T n) := by
    refine ⟨Polynomial.X ^ p - Polynomial.C (T n),
      Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, ?_⟩
    have : (frobConv p).ofConv.toRingHom (T n) = T n ^ p := by
      change (frobConv p).ofConv (T n) = _
      rw [frobConv_T, T_pow]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, this, sub_self]
  have hC (a : ZMod p) : (frobConv p).ofConv.toRingHom.IsIntegralElem (C a) := by
    have : (C a : LaurentPolynomial (ZMod p)) = (frobConv p).ofConv.toRingHom (C a) := by
      change _ = (frobConv p).ofConv (algebraMap (ZMod p) _ a)
      rw [AlgHom.commutes]; rfl
    rw [this]
    exact RingHom.isIntegralElem_map _
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | C_mul_T n a => exact (hC a).mul _ (hT n)

/-- The comorphism `T ↦ T ^ p` of Frobenius is finite. -/
theorem finite_frobConv : (frobConv p).ofConv.toRingHom.Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨isIntegral_frobConv p, ?_⟩
  refine RingHom.FiniteType.of_comp_finiteType
    (f := algebraMap (ZMod p) (LaurentPolynomial (ZMod p))) ?_
  have : (frobConv p).ofConv.toRingHom.comp (algebraMap (ZMod p) (LaurentPolynomial (ZMod p))) =
      algebraMap (ZMod p) (LaurentPolynomial (ZMod p)) := (frobConv p).ofConv.comp_algebraMap
  rw [this]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The Frobenius `x ↦ x ^ p` of `𝔾_m` over `𝔽_p`. -/
noncomputable def gmFrob : gmZMod p ⟶ gmZMod p := Spec.mapMulEquiv (frobConv p)

/-- The underlying morphism of schemes of Frobenius is `Spec` of `T ↦ T ^ p`. -/
theorem gmFrob_left :
    (gmFrob p).left = Spec.map (CommRingCat.ofHom (frobConv p).ofConv.toRingHom) := rfl

/-- Frobenius is the `p`-th power of the identity in the group `Hom(𝔾_m, 𝔾_m)`. -/
theorem gmFrob_eq : gmFrob p = 𝟙 (gmZMod p) ^ p := by
  have h : Spec.mapMulEquiv
      (WithConv.toConv (AlgHom.id (ZMod p) (LaurentPolynomial (ZMod p)))) = 𝟙 (gmZMod p) := by
    ext1
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [gmFrob, frobConv, map_pow, h]

/-- Frobenius is a homomorphism of group schemes (`𝔾_m` is commutative). -/
instance isMonHom_gmFrob : IsMonHom (gmFrob p) := by
  rw [gmFrob_eq]
  exact (endHomSubgroup (gmZMod p)).pow_mem (show IsMonHom (𝟙 (gmZMod p)) from inferInstance) p

/-- Frobenius `x ↦ x ^ p` on `𝔾_m` over `𝔽_p` is an isogeny (of degree `p`, kernel `μ_p`). -/
theorem isIsogeny_gmFrob : IsIsogeny (gmFrob p) where
  isMonHom := inferInstance
  surjective := by
    refine ⟨?_⟩
    rw [gmFrob_left, Spec.map_base]
    exact (isIntegral_frobConv p).comap_surjective (injective_frobConv p)
  isFinite_kernel := by
    have : IsFinite (Spec.map (CommRingCat.ofHom (frobConv p).ofConv.toRingHom)) := by
      rw [IsFinite.SpecMap_iff]
      exact finite_frobConv p
    have : IsFinite (gmFrob p).left := this
    infer_instance

/-- `T · (b ∘ p) ≠ a ∘ p` in `R[T, T⁻¹]` for `b ≠ 0` and `p ≥ 2`: the left side has a monomial
of exponent `≡ 1 mod p`, the right side none. -/
theorem T_mul_mapDomain_ne {R : Type*} [CommSemiring R] {q : ℕ} (hq : 2 ≤ q)
    (a b : LaurentPolynomial R) (hb : b ≠ 0) :
    T 1 * AddMonoidAlgebra.mapDomain (fun n : ℤ => (q : ℤ) * n) b ≠
      AddMonoidAlgebra.mapDomain (fun n : ℤ => (q : ℤ) * n) a := by
  have hinj : Function.Injective fun n : ℤ => (q : ℤ) * n :=
    mul_right_injective₀ (by omega)
  obtain ⟨m, hm⟩ : ∃ m, b.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (AddMonoidAlgebra.coeff_injective (Finsupp.ext h))
  have hnot : 1 + (q : ℤ) * m ∉ Set.range fun n : ℤ => (q : ℤ) * n := by
    rintro ⟨j, hj⟩
    have h1 : (q : ℤ) * (j - m) = 1 := by simp only at hj; rw [mul_sub, hj]; ring
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q) h1
    omega
  intro h
  have h1 := congrArg (fun x : LaurentPolynomial R => x.coeff (1 + q * m)) h
  simp only [T, AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_mapDomain,
    _root_.one_mul, neg_add_cancel_left, Finsupp.mapDomain_apply hinj,
    Finsupp.mapDomain_of_notMem_range _ _ hnot] at h1
  exact hm h1

/-- `𝔾_m` over `𝔽_p` is affine. -/
instance isAffine_gmZMod : IsAffine (gmZMod p).left :=
  inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial (ZMod p)))))

/-- `𝔾_m` over `𝔽_p` is integral: `𝔽_p[T, T⁻¹]` is a domain. -/
instance isIntegral_gmZMod : IsIntegral (gmZMod p).left :=
  inferInstanceAs (IsIntegral (Spec (.of (LaurentPolynomial (ZMod p)))))

/-- `𝔽_p[T, T⁻¹]` as the global sections of `𝔾_m` (the inverse of `ΓSpecIso`). -/
noncomputable def gmΓ : LaurentPolynomial (ZMod p) →+* Γ((gmZMod p).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).inv.hom

/-- `ΓSpecIso` inverts `gmΓ`. -/
theorem ΓSpecIso_hom_gmΓ (c : LaurentPolynomial (ZMod p)) :
    (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom.hom (gmΓ p c) = c := by
  change ((Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).inv ≫
    (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom).hom c = c
  rw [Iso.inv_hom_id]
  rfl

/-- `gmΓ` inverts `ΓSpecIso`. -/
theorem gmΓ_ΓSpecIso_hom (a : Γ((gmZMod p).left, ⊤)) :
    gmΓ p ((Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom.hom a) = a := by
  change ((Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom ≫
    (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).inv).hom a = a
  rw [Iso.hom_inv_id]
  rfl

/-- `gmΓ` is injective. -/
theorem gmΓ_injective : Function.Injective (gmΓ p) := fun a b h => by
  rw [← ΓSpecIso_hom_gmΓ p a, h, ΓSpecIso_hom_gmΓ]

/-- `gmΓ` is surjective. -/
theorem gmΓ_surjective : Function.Surjective (gmΓ p) := fun a =>
  ⟨(Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom.hom a, gmΓ_ΓSpecIso_hom p a⟩

/-- On global sections, Frobenius is `T ↦ T ^ p`. -/
theorem gmFrob_appTop_apply (c : LaurentPolynomial (ZMod p)) :
    (gmFrob p).left.appTop (gmΓ p c) = gmΓ p ((frobConv p).ofConv c) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (frobConv p).ofConv.toRingHom)
  have h' : (Spec.map (CommRingCat.ofHom (frobConv p).ofConv.toRingHom)).appTop =
      (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom ≫
        CommRingCat.ofHom (frobConv p).ofConv.toRingHom ≫
        (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (Spec.map (CommRingCat.ofHom (frobConv p).ofConv.toRingHom)).appTop _ = _
  rw [h']
  change ((Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).inv ≫
    (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).hom ≫
    CommRingCat.ofHom (frobConv p).ofConv.toRingHom ≫
    (Scheme.ΓSpecIso (.of (LaurentPolynomial (ZMod p)))).inv).hom c = _
  rw [Iso.inv_hom_id_assoc]
  rfl

end AlbaneseGm

/-- The squaring map `x ↦ x²` of `𝔾_m` over `ℚ` is a separable isogeny. It is an isogeny of degree
`2` with kernel `μ₂`, and its function field extension `ℚ(T) / ℚ(T²)` is algebraic (the comorphism
`T ↦ T²` is integral) in characteristic zero, hence separable. It is an isogeny of group schemes
with irreducible source, the generality the predicate is stated in, and tests the separability
clause. `𝔾_m` is affine, not an abelian variety, so it is not the source's own object.
Catalogue: nt-def-separable-isogeny. -/
theorem isSeparableIsogeny_gmSquare_albanese : IsSeparableIsogeny AlbaneseGm.gmSquare where
  toIsIsogeny := AlbaneseGm.isIsogeny_gmSquare
  isSeparable := by
    let := (AlbaneseGm.gmSquare.left.residueFieldMap
      (genericPoint AlbaneseGm.gmRat.left)).hom.toAlgebra
    have := AlbaneseGm.isAlgebraic_residueFieldMap AlbaneseGm.gmSquare.left
      AlbaneseGm.isIntegral_gmSquare_appTop (genericPoint AlbaneseGm.gmRat.left)
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField

open AlbaneseGm LaurentPolynomial in
/-- Non-instance: the Frobenius `x ↦ x ^ p` of `𝔾_m` over `𝔽_p` is an isogeny
(`AlbaneseGm.isIsogeny_gmFrob`) that is not separable. Its function field extension through
Frobenius is `𝔽_p(T) / 𝔽_p(T ^ p)`: `T ^ p` lies in the subfield, so a separable `T` would too,
and `T` is not a quotient of Laurent polynomials in `T ^ p`.
Catalogue: nt-def-separable-isogeny. -/
theorem not_isSeparableIsogeny_gmFrob_albanese (p : ℕ) [Fact p.Prime] :
    ¬ IsSeparableIsogeny (AlbaneseGm.gmFrob p) := by
  intro hs
  let g0 := genericPoint (gmZMod p).left
  let := ((gmFrob p).left.residueFieldMap g0).hom.toAlgebra
  have hsep : Algebra.IsSeparable ((gmZMod p).left.residueField ((gmFrob p).left g0))
      ((gmZMod p).left.residueField g0) :=
    hs.isSeparable
  have hnat (a : Γ((gmZMod p).left, ⊤)) :
      algebraMap ((gmZMod p).left.residueField ((gmFrob p).left g0))
        ((gmZMod p).left.residueField g0)
        ((gmZMod p).left.Γevaluation ((gmFrob p).left g0) a) =
      (gmZMod p).left.Γevaluation g0 ((gmFrob p).left.appTop a) :=
    Scheme.Γevaluation_naturality_apply _ _ _
  have : ExpChar ((gmZMod p).left.residueField ((gmFrob p).left g0)) p :=
    expChar_of_injective_ringHom (f := ((gmZMod p).left.Γevaluation ((gmFrob p).left g0)).hom.comp
      ((gmΓ p).comp (algebraMap (ZMod p) (LaurentPolynomial (ZMod p))))) (RingHom.injective _) p
  have hts : (gmZMod p).left.Γevaluation g0 (gmΓ p (T 1)) ^ p =
      algebraMap ((gmZMod p).left.residueField ((gmFrob p).left g0))
        ((gmZMod p).left.residueField g0)
        ((gmZMod p).left.Γevaluation ((gmFrob p).left g0) (gmΓ p (T 1))) := by
    refine Eq.trans ?_ (hnat _).symm
    rw [gmFrob_appTop_apply, frobConv_T, ← T_pow, map_pow, map_pow]
  have hmem : (gmZMod p).left.Γevaluation g0 (gmΓ p (T 1)) ∈
      (algebraMap ((gmZMod p).left.residueField ((gmFrob p).left g0))
        ((gmZMod p).left.residueField g0)).range := by
    have hdeg := (minpoly.natSepDegree_eq_one_iff_pow_mem p).2
      ⟨1, by rw [pow_one, hts]; exact ⟨_, rfl⟩⟩
    rwa [(Algebra.IsSeparable.isSeparable _ _).natSepDegree_eq_natDegree,
      minpoly.natDegree_eq_one_iff] at hdeg
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨a, c, hc, rfl⟩ := exists_eq_Γevaluation_mul_inv ((gmFrob p).left g0) z
  obtain ⟨a, rfl⟩ := gmΓ_surjective p a
  obtain ⟨c, rfl⟩ := gmΓ_surjective p c
  rw [map_mul, map_inv₀, hnat, hnat] at hz
  have hc' : (gmZMod p).left.Γevaluation g0 ((gmFrob p).left.appTop (gmΓ p c)) ≠ 0 := by
    rw [← hnat]; exact (map_ne_zero _).2 hc
  have h1 : (gmZMod p).left.Γevaluation g0 (gmΓ p (T 1) * (gmFrob p).left.appTop (gmΓ p c)) =
      (gmZMod p).left.Γevaluation g0 ((gmFrob p).left.appTop (gmΓ p a)) := by
    rw [map_mul, ← hz, _root_.mul_assoc, inv_mul_cancel₀ hc', _root_.mul_one]
  have h2 := injective_Γevaluation_genericPoint h1
  rw [gmFrob_appTop_apply, gmFrob_appTop_apply, ← map_mul] at h2
  have h3 := gmΓ_injective p h2
  rw [frobConv_eq, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply] at h3
  refine T_mul_mapDomain_ne (Fact.out : p.Prime).two_le a c (fun hc0 => hc ?_) h3
  rw [hc0, map_zero, map_zero]

/-- Characterisation: Finiteness I, finitely many isomorphism classes of abelian varieties
isogenous to `A`, implies condition (*) for every `ℓ`.
Catalogue: nt-def-condition-finiteness-of-abelian-varieties-isogenous-to-a-by. -/
theorem finitelyManyIsogenousOfDegreePow_of_finite (A : Over (Spec (.of k))) [GrpObj A]
    [IrreducibleSpace A.left] (ℓ : ℕ)
    (h : ∃ (n : ℕ) (B : Fin n → AbelianVarietyCat k), ∀ B' : AbelianVarietyCat k,
      (∃ f : A ⟶ B'.obj.X, IsIsogeny f) → ∃ i, Nonempty (B i ≅ B')) :
    FinitelyManyIsogenousOfDegreePow A ℓ := by
  obtain ⟨n, B, hB⟩ := h
  refine ⟨n, B, ?_⟩
  rintro B' ⟨f, m, hf, -⟩
  exact hB B' ⟨f, hf⟩

/-- Characterisation: condition (*) includes the degree-one isogenies (`ℓ⁰ = 1`). It bounds the
isomorphism classes of the `B` with an isogeny `A ⟶ B` of degree one.
Catalogue: nt-def-condition-finiteness-of-abelian-varieties-isogenous-to-a-by. -/
theorem FinitelyManyIsogenousOfDegreePow.degree_one {A : Over (Spec (.of k))} [GrpObj A]
    [IrreducibleSpace A.left] {ℓ : ℕ} (h : FinitelyManyIsogenousOfDegreePow A ℓ) :
    ∃ (n : ℕ) (B : Fin n → AbelianVarietyCat k), ∀ B' : AbelianVarietyCat k,
      (∃ f : A ⟶ B'.obj.X, IsIsogeny f ∧ isogenyFunctionFieldDegree f = 1) →
        ∃ i, Nonempty (B i ≅ B') := by
  obtain ⟨n, B, hB⟩ := h
  refine ⟨n, B, ?_⟩
  rintro B' ⟨f, hf, h1⟩
  exact hB B' ⟨f, 0, hf, by rw [pow_zero]; exact h1⟩

/-- Condition (*) holds for the zero abelian variety `Spec k` and every `ℓ`. An abelian
variety `B` receiving an isogeny from the point has its zero section `Spec k ⟶ B` surjective. That
section is a closed immersion (a section of the separated `B ⟶ Spec k`) onto the reduced `B`,
hence an isomorphism, so `B` is the point.
Catalogue: nt-def-condition-finiteness-of-abelian-varieties-isogenous-to-a-by. -/
theorem finitelyManyIsogenousOfDegreePow_point (ℓ : ℕ) :
    FinitelyManyIsogenousOfDegreePow (𝟙_ (Over (Spec (.of k)))) ℓ := by
  refine ⟨1, fun _ => ⟨⟨𝟙_ (Over (Spec (.of k)))⟩, isAbelianVariety_point_albanese⟩, ?_⟩
  rintro B' ⟨f, m, ⟨hmon, hsurj, -⟩, -⟩
  refine ⟨0, ?_⟩
  have hB : IsAbelianVariety B'.obj.X := B'.property
  have hf1 : f = η[B'.obj.X] := by
    have h1 := IsMonHom.one_hom f
    rwa [toUnit_unique η[𝟙_ (Over (Spec (.of k)))] (𝟙 _), Category.id_comp] at h1
  subst hf1
  have hsec : η[B'.obj.X].left ≫ B'.obj.X.hom = 𝟙 (Spec (.of k)) := Over.w η[B'.obj.X]
  have : IsClosedImmersion (η[B'.obj.X].left ≫ B'.obj.X.hom) := by
    have hid : IsClosedImmersion (𝟙 (Spec (.of k))) := inferInstance
    rw [hsec]; exact hid
  have := IsClosedImmersion.of_comp η[B'.obj.X].left B'.obj.X.hom
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsReduced B'.obj.X.left := self_of_isIntegral_of_geometrically
    (f := B'.obj.X.hom) GeometricallyReduced.geometrically_isReduced
  have : IsIso η[B'.obj.X].left := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso ((Over.forget (Spec (.of k))).map η[B'.obj.X]) :=
    inferInstanceAs (IsIso η[B'.obj.X].left)
  have : IsIso η[B'.obj.X] := isIso_of_reflects_iso _ (Over.forget (Spec (.of k)))
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (CommGrp.mkIso' (asIso η[B'.obj.X]))⟩

/-- `finitelyManyIsogenousOfDegreePow_point` over `ℚ` at `ℓ = 2`.
Catalogue: nt-def-condition-finiteness-of-abelian-varieties-isogenous-to-a-by. -/
theorem finitelyManyIsogenousOfDegreePow_pointRat :
    FinitelyManyIsogenousOfDegreePow (𝟙_ (Over (Spec (.of ℚ)))) 2 :=
  finitelyManyIsogenousOfDegreePow_point 2

end AlgebraicGeometry
