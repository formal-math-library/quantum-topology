import Canon.AlgebraicGeometry.Spectral.FormalGroup.Completion
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Completion.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonObj

namespace HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.Completion

variable (R : Type u) [CommRing R]

/-- The coordinate ring `R[t, t⁻¹] = R[ℤ]` of `𝔾ₘ`, the group Hopf algebra of `ℤ`. -/
abbrev GmRing : Type u := MonoidAlgebra R (Multiplicative ℤ)

/-- The multiplicative group scheme `𝔾ₘ = Spec R[ℤ]` over `Spec R`. -/
abbrev multiplicativeGroupScheme : Over (Spec (CommRingCat.of R)) :=
  (Spec (CommRingCat.of (GmRing R))).asOver (Spec (CommRingCat.of R))

variable {R}

/-- The algebra map `R[ℤ] → B`, `t ↦ v`, of a unit `v ∈ Bˣ`. -/
def unitAlgHom {B : Type u} [CommRing B] [Algebra R B] (v : Bˣ) : GmRing R →ₐ[R] B :=
  MonoidAlgebra.lift R B (Multiplicative ℤ) ((Units.coeHom B).comp (zpowersHom Bˣ v))

/-- `t^n ↦ vⁿ`. -/
theorem unitAlgHom_single {B : Type u} [CommRing B] [Algebra R B] (v : Bˣ)
    (n : Multiplicative ℤ) :
    unitAlgHom v (MonoidAlgebra.single n (1 : R)) = ((v ^ n.toAdd : Bˣ) : B) := by
  simp [unitAlgHom, MonoidAlgebra.lift_single]

/-- An algebra map out of `R[ℤ]` is determined by the image of `t`. -/
theorem algHom_ext_gm {B : Type u} [CommRing B] [Algebra R B] {φ ψ : GmRing R →ₐ[R] B}
    (h : φ (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : R)) =
      ψ (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : R))) : φ = ψ := by
  refine MonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
  exact DFunLike.congr_fun (MonoidHom.ext_mint
    (f := (φ : GmRing R →* B).comp (MonoidAlgebra.of R _))
    (g := (ψ : GmRing R →* B).comp (MonoidAlgebra.of R _)) h) n

/-- The `B`-point `Spec B → 𝔾ₘ` of a unit `v ∈ Bˣ`, corresponding to `t ↦ v`. -/
def unitPoint (B : CommAlgCat.{u} (CommRingCat.of R)) (v : Bˣ) :
    (Scheme.groupPoints (multiplicativeGroupScheme R)).obj B :=
  Spec.mapMulEquiv (R := R) (S := GmRing R) (T := B) (WithConv.toConv (unitAlgHom v))

/-- The group law of `𝔾ₘ(B)` is the product of units. -/
theorem unitPoint_mul (B : CommAlgCat.{u} (CommRingCat.of R)) (v w : Bˣ) :
    unitPoint B (v * w) = unitPoint B v * unitPoint B w := by
  have h : WithConv.toConv (unitAlgHom (R := R) (v * w)) =
      WithConv.toConv (unitAlgHom v) * WithConv.toConv (unitAlgHom w) := by
    refine WithConv.ofConv_injective (algHom_ext_gm ?_)
    refine (unitAlgHom_single _ _).trans
      (Eq.trans ?_ (MonoidAlgebra.convMul_algHom_single_one _ _ _).symm)
    simp [unitAlgHom_single]
  have := map_mul (Spec.mapMulEquiv (R := R) (S := GmRing R) (T := B))
    (WithConv.toConv (unitAlgHom v)) (WithConv.toConv (unitAlgHom w))
  rw [← h] at this
  exact this

/-- Precomposing the `Spec` of an algebra map `φ : R[ℤ] → B` with `Spec C → Spec B`
(for `f : B → C`) gives the `Spec` of `f ∘ φ`. -/
theorem map_mapMulEquiv {B C : CommAlgCat.{u} (CommRingCat.of R)} (f : B ⟶ C)
    (φ : GmRing R →ₐ[R] B) :
    ((Scheme.groupPoints (multiplicativeGroupScheme R)).map f).hom
        (Spec.mapMulEquiv (R := R) (S := GmRing R) (T := B) (WithConv.toConv φ)) =
      Spec.mapMulEquiv (R := R) (S := GmRing R) (T := C) (WithConv.toConv (f.hom.comp φ)) := by
  refine Over.OverMorphism.ext ?_
  show Spec.map (CommRingCat.ofHom (f.hom : B →+* C)) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
    Spec.map (CommRingCat.ofHom (f.hom.comp φ).toRingHom)
  rw [← Spec.map_comp]
  rfl

/-- Naturality: `f : B → C` acts on the points of `𝔾ₘ` by `v ↦ f(v)`. -/
theorem map_unitPoint {B C : CommAlgCat.{u} (CommRingCat.of R)} (f : B ⟶ C) (v : Bˣ) :
    ((Scheme.groupPoints (multiplicativeGroupScheme R)).map f).hom (unitPoint B v) =
      unitPoint C (Units.map (f.hom : B →* C) v) := by
  refine (map_mapMulEquiv f _).trans (congrArg _ (congrArg _ (algHom_ext_gm ?_)))
  simp [unitAlgHom_single]

/-- The unit `1` gives the identity point. -/
theorem unitPoint_one (B : CommAlgCat.{u} (CommRingCat.of R)) : unitPoint B 1 = 1 := by
  have h := unitPoint_mul B 1 1
  rw [_root_.mul_one] at h
  exact left_eq_mul.1 h

/-- Distinct units give distinct points. -/
theorem unitPoint_injective (B : CommAlgCat.{u} (CommRingCat.of R)) :
    Function.Injective (unitPoint (R := R) B) := by
  intro v w h
  have h' := congrArg (fun φ => φ (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : R)))
    (WithConv.toConv_injective ((Spec.mapMulEquiv (R := R) (S := GmRing R) (T := B)).injective h))
  simp only [unitAlgHom_single, toAdd_ofAdd, zpow_one] at h'
  exact Units.ext h'

/-- Every `B`-point of `𝔾ₘ` is `unitPoint B v` for the unit `v`, the image of `t`. -/
theorem exists_unitPoint (B : CommAlgCat.{u} (CommRingCat.of R))
    (g : (Scheme.groupPoints (multiplicativeGroupScheme R)).obj B) :
    ∃ v : Bˣ, unitPoint B v = g := by
  let φ : GmRing R →ₐ[R] B := ((Spec.mapMulEquiv (R := R) (S := GmRing R) (T := B)).symm g).ofConv
  refine ⟨Units.map (φ : GmRing R →* B)
    ((MonoidAlgebra.of R (Multiplicative ℤ)).toHomUnits (Multiplicative.ofAdd 1)), ?_⟩
  have hφ : unitAlgHom (Units.map (φ : GmRing R →* B)
      ((MonoidAlgebra.of R (Multiplicative ℤ)).toHomUnits (Multiplicative.ofAdd 1))) = φ := by
    refine algHom_ext_gm ?_
    simp [unitAlgHom_single]
  rw [unitPoint, hφ]
  exact (Spec.mapMulEquiv (R := R) (S := GmRing R) (T := B)).apply_symm_apply g

/-- Characterisation of `Ĝₘ(B)`: the point of a unit `v` is the identity modulo `Nil(B)` exactly
when `v - 1` is nilpotent. -/
theorem unitPoint_mem_ker_iff (B : CommAlgCat.{u} (CommRingCat.of R)) (v : Bˣ) :
    unitPoint B v ∈ ((Scheme.groupPoints (multiplicativeGroupScheme R)).map
        (Scheme.nilReduction B)).hom.ker ↔ IsNilpotent ((v : B) - 1) := by
  rw [MonoidHom.mem_ker, map_unitPoint, ← unitPoint_one, (unitPoint_injective _).eq_iff,
    Units.ext_iff, ← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  rfl

/-- For a polynomial law `F = p`, `F(x, y) = p(x, y)`. -/
theorem evalNilpotent_eq_aeval {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
    (F : FormalGroup A) (p : MvPolynomial (Fin 2) A) (hp : F.toPowerSeries = p) (x y : B) :
    F.evalNilpotent x y = MvPolynomial.aeval ![x, y] p := by
  have hsub : Function.support (fun d : Fin 2 →₀ ℕ =>
      algebraMap A B (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1)) ⊆
        ↑p.support := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    exact hd (by rw [hp, MvPolynomial.coeff_coe, h0, map_zero, zero_mul])
  rw [FormalGroup.evalNilpotent, finsum_eq_sum_of_support_subset _ hsub, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, MvPolynomial.coeff_coe, Fin.prod_univ_two]
  rfl

/-- The multiplicative law on nilpotents: `x +_F y = x + y + xy` for `F = 𝔾ₘ`. -/
theorem gm_add_val {B : Type u} [CommRing B] [Algebra R B]
    (x y : (FormalGroup.𝔾ₘ (R := R)).NilpotentPoint B) : (x + y).1 = x.1 + y.1 + x.1 * y.1 := by
  change FormalGroup.evalNilpotent _ _ _ = _
  rw [evalNilpotent_eq_aeval _ (MvPolynomial.X 0 + MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 1)
    (by simp [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X])]
  simp

/-- The point `1 + x ∈ Ĝₘ(B)` of a nilpotent `x ∈ Nil(B)`. -/
def gmFormalPoint (B : CommAlgCat.{u} (CommRingCat.of R))
    (x : (FormalGroup.𝔾ₘ (R := R)).NilpotentPoint B) :
    (Scheme.formalCompletion (multiplicativeGroupScheme R)).obj B :=
  ⟨unitPoint B x.2.isUnit_one_add.unit,
    (unitPoint_mem_ker_iff B _).2 (by simpa using x.2)⟩

/-- `x ↦ 1 + x` is a bijection `Nil(B) ≅ Ĝₘ(B)`. -/
theorem gmFormalPoint_bijective (B : CommAlgCat.{u} (CommRingCat.of R)) :
    Function.Bijective (gmFormalPoint (R := R) B) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h' := congrArg Units.val (unitPoint_injective B (congrArg Subtype.val h))
    simp only [IsUnit.unit_spec, add_right_inj] at h'
    exact Subtype.ext h'
  · obtain ⟨g, hg⟩ := z
    obtain ⟨v, rfl⟩ := exists_unitPoint B g
    refine ⟨⟨(v : B) - 1, (unitPoint_mem_ker_iff B v).1 hg⟩, Subtype.ext ?_⟩
    exact congrArg (unitPoint B) (Units.ext (add_sub_cancel 1 (v : B)))

/-- `x ↦ 1 + x` carries `x +_F y` to the product. -/
theorem gmFormalPoint_add (B : CommAlgCat.{u} (CommRingCat.of R))
    (x y : (FormalGroup.𝔾ₘ (R := R)).NilpotentPoint B) :
    gmFormalPoint B (x + y) = gmFormalPoint B x * gmFormalPoint B y := by
  refine Subtype.ext ((congrArg (unitPoint B) (Units.ext ?_)).trans (unitPoint_mul B _ _))
  simp only [IsUnit.unit_spec, Units.val_mul, gm_add_val]
  ring

/-- `x ↦ 1 + x` is natural in `B`. -/
theorem gmFormalPoint_natural {B C : CommAlgCat.{u} (CommRingCat.of R)} (f : B ⟶ C)
    (x : (FormalGroup.𝔾ₘ (R := R)).NilpotentPoint B) :
    (Scheme.formalCompletion (multiplicativeGroupScheme R)).map f (gmFormalPoint B x) =
      gmFormalPoint C (((FormalGroup.𝔾ₘ (R := R)).nilpotentPointFunctor.map f) x) := by
  refine Subtype.ext ((map_unitPoint f _).trans (congrArg (unitPoint C) (Units.ext ?_)))
  simp only [Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_coe, map_add, map_one]
  rfl

/-- `𝔾ₘ` is algebroid: the multiplicative formal group law `X + Y + XY` over `R` is identified
with the formal completion of `𝔾ₘ = Spec R[t, t⁻¹]` over `Spec R`, through the natural bijection
`Nil(B) ≅ Ĝₘ(B)`, `x ↦ 1 + x`, with `(1 + x)(1 + y) = 1 + (x + y + xy)`. -/
def gmFormalCompletionEquiv :
    Scheme.FormalCompletionEquiv (R := CommRingCat.of R)
      (FormalGroup.𝔾ₘ (R := R)).nilpotentPointFunctor (multiplicativeGroupScheme R) where
  iso := NatIso.ofComponents
    (fun B => (Equiv.ofBijective _ (gmFormalPoint_bijective (R := R) B)).toIso)
    (fun f => by ext x; exact (gmFormalPoint_natural f x).symm)
  map_add B x y := gmFormalPoint_add B x y

/-- The model over the integers: `Ĝₘ` of `𝔾ₘ = Spec ℤ[t, t⁻¹]` is the multiplicative formal
group law over `ℤ`, the standard algebroid formal group law (Hazewinkel (E.4.7)).
This is the case `R = ℤ` of `gmFormalCompletionEquiv`.
Catalogue: ht-def-algebroid-formal-group. -/
def gmFormalCompletionEquivInt :
    Scheme.FormalCompletionEquiv (R := CommRingCat.of ℤ)
      (FormalGroup.𝔾ₘ (R := ℤ)).nilpotentPointFunctor (multiplicativeGroupScheme ℤ) :=
  gmFormalCompletionEquiv

/-- Characterisation: the multiplicative formal group law over `ℤ` is algebroid, the completion of
`𝔾ₘ = Spec ℤ[t, t⁻¹]`, which is of finite type over `ℤ` (`ℤ[ℤ]` is generated by `t` and `t⁻¹`;
`Spec` of a ring map is quasi-compact).
Catalogue: ht-def-algebroid-formal-group. -/
theorem gm_isAlgebroid_int :
    FormalGroup.IsAlgebroid (R := CommRingCat.of ℤ) (FormalGroup.𝔾ₘ (R := ℤ)) := by
  refine ⟨multiplicativeGroupScheme ℤ, inferInstance, ?_, ?_, ⟨gmFormalCompletionEquivInt⟩⟩
  · show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ (GmRing ℤ))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2
      (MonoidAlgebra.finiteType_of_fg (R := ℤ) (M := Multiplicative ℤ))
  · show QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℤ (GmRing ℤ))))
    infer_instance

open MultiplicativeCohomologyTheory in
/-- Obstruction: a lift over a theory with `π₀A = 0` is trivial, `Ĝ(B) = 1` for every `B`
(`B` is then the zero ring, hence reduced). -/
theorem nontrivial_coeff_of_algebraicGroupLift {T : MultiplicativeCohomologyTheory.{u}}
    {m : TopCat.of (TopCat.infiniteComplexProjectiveSpace.{u} ×
      TopCat.infiniteComplexProjectiveSpace.{u}) ⟶ TopCat.infiniteComplexProjectiveSpace.{u}}
    {Q : T.ClassicalQuillenFormalGroup m} (L : AlgebraicGroupLift Q)
    (B : CommAlgCat.{u} (T.coeff 0)) [Nontrivial ((Scheme.formalCompletion L.group).obj B)] :
    Nontrivial (T.coeff 0) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h01 : (0 : B) = 1 := by
    rw [← map_zero (algebraMap (T.coeff 0) B), ← map_one (algebraMap (T.coeff 0) B),
      Subsingleton.elim (0 : T.coeff 0) 1]
  have : Subsingleton B := subsingleton_of_zero_eq_one h01
  have : _root_.IsReduced B := ⟨fun x _ => Subsingleton.elim x 0⟩
  exact not_subsingleton _ (Scheme.subsingleton_formalCompletion_obj_of_isReduced L.group B)

end HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.Completion
