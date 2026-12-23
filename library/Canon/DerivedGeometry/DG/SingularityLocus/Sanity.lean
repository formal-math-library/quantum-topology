import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.Differentials.Sanity
import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.DGExamples.OddQuasiSmooth
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueField
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Conditions
import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPullback
import Canon.Lemmas.DerivedGeometry.SingularSupport.OddGeneratorClass
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Tests of the singular codifferential

A map `φ : R ⟶ R'` of semifree algebras is a map `f : Z' → Z` of affine dg schemes.

* Along an identity the singular codifferential and the projection are the same isomorphism, related
  classes are equal, a point lies over itself only and a subset is the pullback of itself only.
* If `Z` is quasi-smooth, `Sing(Z)_{Z'}` is the base change of `Sing(Z)` to `Z'`, and along a
  quasi-isomorphism all three schemes are the same.
* Along a smooth map to a quasi-smooth scheme the singular codifferential is an isomorphism. So each
  class is related to exactly one, each point lies over exactly one, the pullback of a subset is its
  inverse image, and that of the zero section is the zero section.
* If `Z'` is cut out by equations in an affine space over `Z`, the singular codifferential is a
  closed embedding.
* Along a map to affine space `Sing(Z)_{Z'}` is the classical scheme of `Z'` and the singular
  codifferential is the zero section.
* Let `Z` be the derived self-intersection of the origin of a line, with functions `ℚ[ε]`,
  `|ε| = 1`; `Sing(Z)` is a line. Along `ε ↦ c ε` the singular codifferential multiplies by `c`, so
  it is a closed embedding only for `c ≠ 0`. Along `ε ↦ 0` the origin lies over every point, no
  other point lies over any, and the pullback of every non-empty subset is the origin. Along the
  projection `Z × 𝔸¹ → Z` the pullback of the origin is the zero section of `Sing(Z × 𝔸¹)`.
-/

namespace DerivedGeometry.DG.SingularityLocusSanity

open CategoryTheory CommDGAlgCat DerivedGeometry.DGModule

/-- A linear function on a module is determined by the function on its symmetric algebra. -/
theorem ι_injective {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] :
    Function.Injective (SymmetricAlgebra.ι A M) := by
  let : Module Aᵐᵒᵖ M := Module.compHom M ((RingHom.id A).fromOpposite mul_comm)
  have : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  exact Function.LeftInverse.injective
    (g := fun x => (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom A M) x).snd) fun x =>
    congrArg TrivSqZeroExt.snd (SymmetricAlgebra.lift_ι_apply _ x)

/-- A linear map is surjective if its map of symmetric algebras is. -/
theorem surjective_of_lift_surjective {A M N : Type} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] {t : M →ₗ[A] N} (h : Function.Surjective
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι A N ∘ₗ t))) : Function.Surjective t := fun y => by
  let : Module Aᵐᵒᵖ M := Module.compHom M ((RingHom.id A).fromOpposite mul_comm)
  have : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  let : Module Aᵐᵒᵖ N := Module.compHom N ((RingHom.id A).fromOpposite mul_comm)
  have : IsCentralScalar A N := ⟨fun _ _ => rfl⟩
  obtain ⟨x, hx⟩ := h (SymmetricAlgebra.ι A N y)
  have e : (TrivSqZeroExt.map t).comp (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom A M)) =
      (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom A N)).comp
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι A N ∘ₗ t)) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => by simp)
  refine ⟨(SymmetricAlgebra.lift (TrivSqZeroExt.inrHom A M) x).snd, ?_⟩
  refine (TrivSqZeroExt.snd_map t _).symm.trans (congrArg TrivSqZeroExt.snd ((AlgHom.congr_fun e
    x).trans (?_ : _ = TrivSqZeroExt.inr y)))
  rw [AlgHom.comp_apply, hx, SymmetricAlgebra.lift_ι_apply, TrivSqZeroExt.inrHom_apply]

variable {k : Type} [CommRing k] {R R' : CommDGAlgCat.{0} k}

/-- Two cycles out of the differentials that agree on the universal derivation are equal. -/
theorem cycles_ext {N : DGModule R.obj} {n : ℤ} {f g : homCycles (differentials R) N n}
    (h : ∀ a, f.1 (universalDerivation R a) = g.1 (universalDerivation R a)) : f = g := by
  refine Subtype.ext (AddMonoidHom.ext fun w => ?_)
  induction DifferentialsSanity.differentials_generated w using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨a, b, rfl⟩ := hu
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => rw [zero_smul, map_zero, map_zero]
    | add x y hx hy => rw [add_smul, map_add, map_add, hx, hy]
    | @homogeneous e a => rw [f.2.1.2 a.2, g.2.1.2 a.2, h]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | neg x _ hx => rw [map_neg, map_neg, hx]

section Maps

variable [Fact (IsSemifree R)] (φ : R ⟶ R')

/-- A linear function on `Sing(Z)`, pulled back to `Sing(Z)_{Z'}`. -/
theorem singularityProjection_ι (ξ : DegreeTwoClass R) :
    singularityProjection φ (SymmetricAlgebra.ι _ _ ξ) =
      SymmetricAlgebra.ι _ _ (pullbackClass φ ξ) := by
  let : Algebra (zeroHomology R) (SingularityRingAlong φ) :=
    ((algebraMap (zeroHomology R') (SingularityRingAlong φ)).comp
      (zeroHomologyMap φ).toRingHom).toAlgebra
  exact SymmetricAlgebra.lift_ι_apply _ ξ

/-- A function on `Z`, pulled back to `Sing(Z)_{Z'}`. -/
theorem singularityProjection_algebraMap (a : zeroHomology R) :
    singularityProjection φ (algebraMap _ _ a) = algebraMap _ _ (zeroHomologyMap φ a) := by
  let : Algebra (zeroHomology R) (SingularityRingAlong φ) :=
    ((algebraMap (zeroHomology R') (SingularityRingAlong φ)).comp
      (zeroHomologyMap φ).toRingHom).toAlgebra
  exact AlgHom.commutes _ a

theorem pullbackClass_homClass (f : homCycles (differentials R) (DGModule.self R.obj) (-1)) :
    ∃ f' : homCycles (differentials R) ((DGModule.self R'.obj).restrictScalars φ.hom) (-1),
      pullbackClass φ (homClass f) = homClass f' ∧
        ∀ w, f'.1 w = φ.hom.toAlgHom (show R.obj.carrier from f.1 w) :=
  ⟨_, rfl, fun _ => rfl⟩

variable [Fact (IsSemifree R')]

/-- A linear function on `Sing(Z')`, pulled back along the singular codifferential. -/
theorem singularCodifferential_ι (η : DegreeTwoClass R') :
    singularCodifferential φ (SymmetricAlgebra.ι _ _ η) =
      SymmetricAlgebra.ι _ _ (tangentClassMap φ η) :=
  SymmetricAlgebra.lift_ι_apply _ η

theorem tangentClassMap_homClass (g : homCycles (differentials R') (DGModule.self R'.obj) (-1)) :
    ∃ g' : homCycles (differentials R) ((DGModule.self R'.obj).restrictScalars φ.hom) (-1),
      tangentClassMap φ (homClass g) = homClass g' ∧
        ∀ w, g'.1 w = (show R'.obj.carrier from g.1 (differentialsMap φ w)) :=
  ⟨_, rfl, fun _ => rfl⟩

/-- Related classes have the same image in `H¹(f*T(Z))`. -/
theorem isRelatedClass_iff (ξ : DegreeTwoClass R) (ξ' : DegreeTwoClass R') :
    IsRelatedClass φ ξ ξ' ↔ tangentClassMap φ ξ' = pullbackClass φ ξ := by
  rw [IsRelatedClass, singularCodifferential_ι, singularityProjection_ι, ι_injective.eq_iff]

/-- The classes of two cycles are related exactly if their values at the differentials of the
elements of `R` differ by those of a boundary. -/
theorem isRelatedClass_homClass_iff (f : homCycles (differentials R) (DGModule.self R.obj) (-1))
    (g : homCycles (differentials R') (DGModule.self R'.obj) (-1)) :
    IsRelatedClass φ (homClass f) (homClass g) ↔
      ∃ h ∈ homBoundaries (differentials R) ((DGModule.self R'.obj).restrictScalars φ.hom) (-1),
        ∀ a, (show R'.obj.carrier from g.1 (universalDerivation R' (φ.hom.toAlgHom a))) =
          φ.hom.toAlgHom (show R.obj.carrier from f.1 (universalDerivation R a)) +
            (show R'.obj.carrier from h (universalDerivation R a)) := by
  obtain ⟨g', hg, hg'⟩ := tangentClassMap_homClass φ g
  obtain ⟨f', hf, hf'⟩ := pullbackClass_homClass φ f
  rw [isRelatedClass_iff, hg, hf]
  have key : ∀ a, g'.1 (universalDerivation R a) =
      (show R'.obj.carrier from g.1 (universalDerivation R' (φ.hom.toAlgHom a))) := fun a => by
    rw [hg', differentialsMap_universalDerivation]
  constructor
  · intro h
    refine ⟨(g' - f').1, (homClass_eq_zero_iff (g' - f')).1 (sub_eq_zero.2 h), fun a => ?_⟩
    rw [← key, ← hf']
    exact (add_sub_cancel (show R'.obj.carrier from f'.1 _) (g'.1 _)).symm
  · rintro ⟨h, hh, e⟩
    have : g' - f' = ⟨h, homBoundaries_le_homCycles _ hh⟩ := cycles_ext fun a => by
      refine sub_eq_iff_eq_add'.2 ((key a).trans ((e a).trans ?_))
      rw [hf']
      rfl
    exact sub_eq_zero.1 ((homClass_eq_zero_iff (g' - f')).2 (this ▸ hh))

variable {φ}

/-- The singular codifferential is a closed embedding exactly if `H¹(T(Z')) → H¹(f*T(Z))` is
surjective. -/
theorem singularCodifferential_surjective_iff : Function.Surjective (singularCodifferential φ) ↔
    Function.Surjective (tangentClassMap φ) := by
  refine ⟨surjective_of_lift_surjective, fun h x => ?_⟩
  · induction x using SymmetricAlgebra.induction with
    | algebraMap b => exact ⟨algebraMap _ _ b, AlgHom.commutes _ b⟩
    | ι ζ =>
      obtain ⟨η, rfl⟩ := h ζ
      exact ⟨_, singularCodifferential_ι φ η⟩
    | mul a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a * b, map_mul _ a b⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ a b⟩

/-- If `T(Z') → f*T(Z)` is bijective on first cohomology, the singular codifferential is an
isomorphism. -/
theorem singularCodifferential_bijective (h : Function.Bijective (tangentClassMap φ)) :
    Function.Bijective (singularCodifferential φ) := by
  let e := LinearEquiv.ofBijective (tangentClassMap φ) h
  let g : SingularityRingAlong φ →ₐ[zeroHomology R'] SingularityRing R' :=
    SymmetricAlgebra.lift (SymmetricAlgebra.ι _ _ ∘ₗ e.symm.toLinearMap)
  have hg : ∀ ζ, g (SymmetricAlgebra.ι _ _ ζ) = SymmetricAlgebra.ι _ _ (e.symm ζ) :=
    fun ζ => SymmetricAlgebra.lift_ι_apply _ ζ
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun x => ?_⟩
  · have : g.comp (singularCodifferential φ) = AlgHom.id _ _ :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun η => by
        change g (singularCodifferential φ (SymmetricAlgebra.ι _ _ η)) = SymmetricAlgebra.ι _ _ η
        rw [singularCodifferential_ι, hg]
        exact congrArg _ (e.symm_apply_apply η))
    exact AlgHom.congr_fun this x
  · have : (singularCodifferential φ).comp g = AlgHom.id _ _ :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun η => by
        change singularCodifferential φ (g (SymmetricAlgebra.ι _ _ η)) = SymmetricAlgebra.ι _ _ η
        rw [hg, singularCodifferential_ι]
        exact congrArg _ (e.apply_symm_apply η))
    exact AlgHom.congr_fun this x

omit [Fact (IsSemifree R')] in
/-- If `H₀` and the linear functions do not change, `Sing(Z)_{Z'}` is `Sing(Z)`. -/
theorem singularityProjection_bijective (h₀ : Function.Bijective (zeroHomologyMap φ))
    (h : Function.Bijective (pullbackClass φ)) : Function.Bijective (singularityProjection φ) := by
  let e₀ : zeroHomology R ≃+* zeroHomology R' :=
    RingEquiv.ofBijective (zeroHomologyMap φ).toRingHom h₀
  let e : DegreeTwoClass R ≃+ DegreeTwoClassAlong φ :=
    AddEquiv.ofBijective (pullbackClass φ).toAddMonoidHom h
  let : Algebra (zeroHomology R') (SingularityRing R) :=
    ((algebraMap (zeroHomology R) (SingularityRing R)).comp e₀.symm.toRingHom).toAlgebra
  let g : SingularityRingAlong φ →ₐ[zeroHomology R'] SingularityRing R :=
    SymmetricAlgebra.lift
      { toFun := fun ζ => SymmetricAlgebra.ι _ _ (e.symm ζ)
        map_add' := fun ζ ζ' => by rw [map_add, map_add]
        map_smul' := fun c ζ => by
          have : e.symm (c • ζ) = e₀.symm c • e.symm ζ := e.injective <| by
            refine (e.apply_symm_apply _).trans ((?_ : c • ζ = e₀ (e₀.symm c) • e (e.symm ζ)).trans
              (map_smulₛₗ (pullbackClass φ) (e₀.symm c) (e.symm ζ)).symm)
            rw [e₀.apply_symm_apply, e.apply_symm_apply]
          rw [this, map_smul, Algebra.smul_def, Algebra.smul_def]
          rfl }
  have hι : ∀ ζ, g (SymmetricAlgebra.ι _ _ ζ) = SymmetricAlgebra.ι _ _ (e.symm ζ) :=
    fun ζ => SymmetricAlgebra.lift_ι_apply _ ζ
  have hg : ∀ c, g (algebraMap _ _ c) = algebraMap _ _ (e₀.symm c) := fun c => g.commutes c
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun x => ?_⟩
  · induction x using SymmetricAlgebra.induction with
    | algebraMap a =>
      rw [singularityProjection_algebraMap, hg]
      exact congrArg _ (e₀.symm_apply_apply a)
    | ι ξ =>
      rw [singularityProjection_ι, hι]
      exact congrArg _ (e.symm_apply_apply ξ)
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  · induction x using SymmetricAlgebra.induction with
    | algebraMap a =>
      rw [hg, singularityProjection_algebraMap]
      exact congrArg _ (e₀.apply_symm_apply a)
    | ι ζ =>
      rw [hι, singularityProjection_ι]
      exact congrArg _ (e.apply_symm_apply ζ)
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- A point over another lies over the same point of the spectrum of `H₀`. -/
theorem comap_algebraMap_of_liesOver {q : PrimeSpectrum (SingularityRing R')}
    {p : PrimeSpectrum (SingularityRing R)} (h : LiesOver φ q p) :
    PrimeSpectrum.comap (algebraMap (zeroHomology R) (SingularityRing R)) p =
      PrimeSpectrum.comap (zeroHomologyMap φ).toRingHom
        (PrimeSpectrum.comap (algebraMap (zeroHomology R') (SingularityRing R')) q) := by
  obtain ⟨x, rfl, rfl⟩ := h
  refine PrimeSpectrum.ext (Ideal.ext fun a => iff_of_eq (congrArg (· ∈ x.asIdeal) ?_))
  exact (singularityProjection_algebraMap φ a).trans
    ((singularCodifferential φ).commutes (zeroHomologyMap φ a)).symm

/-- The pullback of a subset consists of the points over its points. -/
theorem isPullbackLocus_iff {N : Set (PrimeSpectrum (SingularityRing R))}
    {N' : Set (PrimeSpectrum (SingularityRing R'))} :
    IsPullbackLocus φ N N' ↔ ∀ q, q ∈ N' ↔ ∃ p ∈ N, LiesOver φ q p :=
  Set.ext_iff.trans (forall_congr' fun _ => iff_congr Iff.rfl
    ⟨fun ⟨x, hx, hq⟩ => ⟨_, hx, x, hq, rfl⟩,
      fun ⟨_, hp, x, hq, h⟩ => ⟨x, by rwa [Set.mem_preimage, h], hq⟩⟩)

end Maps

section Identity

variable [Fact (IsSemifree R)]

/-- Along an identity both maps to `H¹(f*T)` are the identity. -/
theorem tangentClassMap_id (ξ : DegreeTwoClass R) :
    tangentClassMap (𝟙 R) ξ = pullbackClass (𝟙 R) ξ := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  refine congrArg homClass (cycles_ext (k := k) (R := R) fun a => ?_)
  exact congrArg (f.1 : (differentials R).carrier →+ R.obj.carrier)
    (differentialsMap_universalDerivation (𝟙 R) a)

theorem pullbackClass_id_bijective : Function.Bijective (pullbackClass (𝟙 R)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ h => ?_, fun ζ => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    exact (homClass_eq_zero_iff f).2 ((homClass_eq_zero_iff _).1 h)
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    exact ⟨homClass ⟨f.1, f.2⟩, rfl⟩

/-- Along an identity the related classes are the equal ones. -/
theorem isRelatedClass_id_iff (ξ ξ' : DegreeTwoClass R) :
    IsRelatedClass (𝟙 R) ξ ξ' ↔ ξ = ξ' := by
  rw [isRelatedClass_iff, tangentClassMap_id, pullbackClass_id_bijective.1.eq_iff, eq_comm]

/-- Along an identity `Sing(Z)_Z` is `Sing(Z)`, and the singular codifferential and the projection
are the same isomorphism. -/
theorem singularCodifferential_id :
    Function.Bijective (singularCodifferential (𝟙 R)) ∧
      ∀ x, singularCodifferential (𝟙 R) x = singularityProjection (𝟙 R) x := by
  refine ⟨singularCodifferential_bijective ?_, fun x => ?_⟩
  · have h := pullbackClass_id_bijective (R := R)
    rwa [← show ⇑(tangentClassMap (𝟙 R)) = pullbackClass (𝟙 R) from funext tangentClassMap_id] at h
  · induction x using SymmetricAlgebra.induction with
    | algebraMap a =>
      have ha : zeroHomologyMap (𝟙 R) a = a := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl
      rw [AlgHom.commutes, singularityProjection_algebraMap, ha]
    | ι ξ => rw [singularCodifferential_ι, singularityProjection_ι, tangentClassMap_id]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Along an identity a point lies over itself only. -/
theorem liesOver_id_iff (q p : PrimeSpectrum (SingularityRing R)) :
    LiesOver (𝟙 R) q p ↔ q = p := by
  obtain ⟨hb, h⟩ := singularCodifferential_id (R := R)
  have h' : (singularCodifferential (𝟙 R)).toRingHom = singularityProjection (𝟙 R) := RingHom.ext h
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rw [h']
  · rintro rfl
    let e := RingEquiv.ofBijective (singularCodifferential (𝟙 R)) hb
    refine ⟨PrimeSpectrum.comap e.symm.toRingHom q, ?_, ?_⟩
    · refine PrimeSpectrum.ext (Ideal.ext fun x => iff_of_eq (congrArg (· ∈ q.asIdeal) ?_))
      exact e.symm_apply_apply x
    · rw [← h']
      refine PrimeSpectrum.ext (Ideal.ext fun x => iff_of_eq (congrArg (· ∈ q.asIdeal) ?_))
      exact e.symm_apply_apply x

/-- Along an identity the pullback of a subset is that subset. -/
theorem isPullbackLocus_id_iff (N N' : Set (PrimeSpectrum (SingularityRing R))) :
    IsPullbackLocus (𝟙 R) N N' ↔ N' = N := by
  simp only [isPullbackLocus_iff, liesOver_id_iff, Set.ext_iff, exists_eq_right']

end Identity

section QuasiSmooth

variable {k : Type} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A B : CommDGAlgCat.{0} k}
  [Fact (IsSemifree A)] [Fact (IsSemifree B)] [Algebra.FiniteType k A.zeroHomology]
  (hA : IsQuasiSmoothAlgebra ⟨A, Fact.out⟩)
include hA

/-- If `Z` is quasi-smooth, a map out of the functions on `Sing(Z)_{Z'}` is determined on those of
`Z'` and of `Sing(Z)`. -/
theorem singularityRingAlong_hom_ext {f : A ⟶ B} {L : Type} [CommRing L]
    {u v : SingularityRingAlong f →+* L}
    (h₁ : ∀ b, u (algebraMap (zeroHomology B) _ b) = v (algebraMap _ _ b))
    (h₂ : ∀ y, u (singularityProjection f y) = v (singularityProjection f y)) : u = v := by
  have h : ∀ ζ, u (SymmetricAlgebra.ι _ _ ζ) = v (SymmetricAlgebra.ι _ _ ζ) := fun ζ => by
    have hζ : ζ ∈ Submodule.span (zeroHomology B) (Set.range (pullbackClass f)) :=
      (span_range_pullbackClass Fact.out Fact.out hA f).ge Submodule.mem_top
    induction hζ using Submodule.span_induction with
    | mem ζ h =>
      obtain ⟨ξ, rfl⟩ := h
      rw [← singularityProjection_ι, h₂]
    | zero => rw [map_zero, map_zero, map_zero]
    | add ζ ζ' _ _ h h' => rw [map_add, map_add, map_add, h, h']
    | smul b ζ _ h => rw [map_smul, Algebra.smul_def, map_mul, map_mul, h₁, h]
  refine RingHom.ext fun x => ?_
  induction x using SymmetricAlgebra.induction with
  | algebraMap b => exact h₁ b
  | ι ζ => exact h ζ
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- If `Z` is quasi-smooth, `Sing(Z)_{Z'}` is the base change of `Sing(Z)` to `Z'`. -/
theorem isPushout_singularityProjection (f : A ⟶ B) :
    IsPushout (CommRingCat.ofHom (zeroHomologyMap f).toRingHom)
      (CommRingCat.ofHom (algebraMap (zeroHomology A) (SingularityRing A)))
      (CommRingCat.ofHom (algebraMap (zeroHomology B) (SingularityRingAlong f)))
      (CommRingCat.ofHom (singularityProjection f)) := by
  have w : CommRingCat.ofHom (zeroHomologyMap f).toRingHom ≫
      CommRingCat.ofHom (algebraMap (zeroHomology B) (SingularityRingAlong f)) =
        CommRingCat.ofHom (algebraMap (zeroHomology A) (SingularityRing A)) ≫
          CommRingCat.ofHom (singularityProjection f) :=
    CommRingCat.hom_ext (RingHom.ext fun a => (singularityProjection_algebraMap f a).symm)
  choose m h₁ h₂ using fun s : Limits.PushoutCocone
      (CommRingCat.ofHom (zeroHomologyMap f).toRingHom)
      (CommRingCat.ofHom (algebraMap (zeroHomology A) (SingularityRing A))) =>
    exists_singularityRingAlong_eval Fact.out Fact.out hA f s.inr.hom s.inl.hom
      (congrArg CommRingCat.Hom.hom s.condition)
  exact ⟨⟨w⟩, ⟨Limits.PushoutCocone.IsColimit.mk w (fun s => CommRingCat.ofHom (m s))
    (fun s => CommRingCat.hom_ext (h₂ s)) (fun s => CommRingCat.hom_ext (h₁ s))
    fun s e h₁' h₂' => CommRingCat.hom_ext (singularityRingAlong_hom_ext hA
      (RingHom.congr_fun ((congrArg CommRingCat.Hom.hom h₁').trans (h₂ s).symm))
      (RingHom.congr_fun ((congrArg CommRingCat.Hom.hom h₂').trans (h₁ s).symm)))⟩⟩

open TensorProduct in
/-- If `Z` is quasi-smooth, the functions on `Sing(Z)_{Z'}` are those on `Sing(Z)`, tensored with
those on the classical scheme of `Z'`; related classes are those with `Sing(f)*ξ' = 1 ⊗ ξ`. -/
theorem exists_tensorProduct_equiv (f : A ⟶ B) :
    letI : Algebra (zeroHomology A) (zeroHomology B) := (zeroHomologyMap f).toRingHom.toAlgebra
    ∃ e : zeroHomology B ⊗[zeroHomology A] SingularityRing A ≃+* SingularityRingAlong f,
      (∀ b x, e (b ⊗ₜ x) = algebraMap _ _ b * singularityProjection f x) ∧
        ∀ ξ ξ', IsRelatedClass f ξ ξ' ↔ singularCodifferential f (SymmetricAlgebra.ι _ _ ξ') =
          e (1 ⊗ₜ SymmetricAlgebra.ι _ _ ξ) := by
  let : Algebra (zeroHomology A) (zeroHomology B) := (zeroHomologyMap f).toRingHom.toAlgebra
  have h := CommRingCat.isPushout_tensorProduct (zeroHomology A) (zeroHomology B)
    (SingularityRing A)
  have h' := isPushout_singularityProjection hA f
  let e := h.isoIsPushout _ _ h'
  have h₁ (b x) : e.hom.hom (b ⊗ₜ x) = algebraMap _ _ b * singularityProjection f x := by
    have hb : e.hom.hom (b ⊗ₜ 1) = algebraMap _ _ b :=
      congrArg (fun g => g.hom b) (h.inl_isoIsPushout_hom _ _ h')
    have hx : e.hom.hom (1 ⊗ₜ x) = singularityProjection f x :=
      congrArg (fun g => g.hom x) (h.inr_isoIsPushout_hom _ _ h')
    rw [← hb, ← hx, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨e.commRingCatIsoToRingEquiv, h₁, fun ξ ξ' => ?_⟩
  rw [IsRelatedClass, show e.commRingCatIsoToRingEquiv _ = _ from h₁ 1 _, map_one, one_mul]

variable {f : A ⟶ B} (hf : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth)
include hf hs

/-- Along a smooth map to a quasi-smooth scheme `H¹(T(Z')) → H¹(f*T(Z))` is bijective. -/
theorem tangentClassMap_bijective_of_smooth : Function.Bijective (tangentClassMap f) := by
  have : Algebra.FiniteType k B.zeroHomology := RingHom.finiteType_algebraMap.1 (by
    rw [← (zeroHomologyMap f).comp_algebraMap]
    exact (RingHom.FiniteType.of_finitePresentation hs.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 inferInstance))
  exact tangentClassMap_bijective Fact.out Fact.out hA (isQuasiSmoothAlgebra_of_smooth hf
    (by rwa [mapZeroHomology_eq_zeroHomologyMap]) Fact.out Fact.out hA) hf hs

/-- Along a smooth map to a quasi-smooth scheme the singular codifferential is an isomorphism. -/
theorem singularCodifferential_bijective_of_smooth :
    Function.Bijective (singularCodifferential f) :=
  singularCodifferential_bijective (tangentClassMap_bijective_of_smooth hA hf hs)

/-- Along a smooth map each class is related to exactly one. -/
theorem existsUnique_isRelatedClass_of_smooth (ξ : DegreeTwoClass A) :
    ∃! ξ', IsRelatedClass f ξ ξ' := by
  simp only [isRelatedClass_iff]
  exact (tangentClassMap_bijective_of_smooth hA hf hs).existsUnique _

/-- Along a smooth map each point of `Sing(Z')` lies over exactly one point of `Sing(Z)`, and the
pullback of a subset is its inverse image. -/
theorem exists_liesOver_iff_of_smooth :
    ∃ g : C(PrimeSpectrum (SingularityRing B), PrimeSpectrum (SingularityRing A)),
      (∀ q p, LiesOver f q p ↔ g q = p) ∧ ∀ N N', IsPullbackLocus f N N' ↔ N' = g ⁻¹' N := by
  let e := RingEquiv.ofBijective (singularCodifferential f)
    (singularCodifferential_bijective_of_smooth hA hf hs)
  have h : ∀ q p, LiesOver f q p ↔
      PrimeSpectrum.comap (e.symm.toRingHom.comp (singularityProjection f)) q = p := fun q p => by
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact PrimeSpectrum.ext (Ideal.ext fun y => iff_of_eq
        (congrArg (· ∈ x.asIdeal) (e.apply_symm_apply (singularityProjection f y))))
    · rintro rfl
      exact ⟨PrimeSpectrum.comap e.symm.toRingHom q, PrimeSpectrum.ext (Ideal.ext fun y =>
        iff_of_eq (congrArg (· ∈ q.asIdeal) (e.symm_apply_apply y))), rfl⟩
  refine ⟨⟨_, PrimeSpectrum.continuous_comap _⟩, h, fun N N' => ?_⟩
  simp only [isPullbackLocus_iff, h, Set.ext_iff, exists_eq_right']
  rfl

/-- Along a smooth map a point of `Sing(Z')` is on the zero section exactly if that of `Sing(Z)`
under it is. -/
theorem mem_zeroSectionLocus_iff_of_smooth {q : PrimeSpectrum (SingularityRing B)}
    {p : PrimeSpectrum (SingularityRing A)} (h : LiesOver f q p) :
    q ∈ zeroSectionLocus B ↔ p ∈ zeroSectionLocus A := by
  obtain ⟨x, rfl, rfl⟩ := h
  constructor
  · rintro h _ ⟨ξ, rfl⟩
    obtain ⟨η, hη⟩ := (tangentClassMap_bijective_of_smooth hA hf hs).2 (pullbackClass f ξ)
    change singularityProjection f (SymmetricAlgebra.ι _ _ ξ) ∈ x.asIdeal
    rw [singularityProjection_ι, ← hη, ← singularCodifferential_ι]
    exact h ⟨η, rfl⟩
  · rintro h _ ⟨η, rfl⟩
    have hη : tangentClassMap f η ∈ Submodule.span (zeroHomology B) (Set.range (pullbackClass f)) :=
      (span_range_pullbackClass Fact.out Fact.out hA f).ge Submodule.mem_top
    change singularCodifferential f (SymmetricAlgebra.ι _ _ η) ∈ x.asIdeal
    rw [singularCodifferential_ι]
    generalize tangentClassMap f η = ζ at hη ⊢
    induction hη using Submodule.span_induction with
    | mem ζ hζ =>
      obtain ⟨ξ, rfl⟩ := hζ
      rw [← singularityProjection_ι]
      exact h ⟨ξ, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add ζ ζ' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul b ζ _ h => rw [map_smul, Algebra.smul_def]; exact x.asIdeal.mul_mem_left _ h

/-- Along a smooth map the pullback of the zero section is the zero section. -/
theorem isPullbackLocus_zeroSectionLocus_iff_of_smooth
    (N' : Set (PrimeSpectrum (SingularityRing B))) :
    IsPullbackLocus f (zeroSectionLocus A) N' ↔ N' = zeroSectionLocus B := by
  obtain ⟨g, hg, hN⟩ := exists_liesOver_iff_of_smooth hA hf hs
  rw [hN, show g ⁻¹' zeroSectionLocus A = zeroSectionLocus B from Set.ext fun q =>
    (mem_zeroSectionLocus_iff_of_smooth hA hf hs ((hg q _).2 rfl)).symm]

omit hf hs in
/-- Along a quasi-isomorphism of quasi-smooth algebras the singular codifferential and the
projection are isomorphisms: `Sing(Z)` does not depend on the semifree algebra that presents `Z`. -/
theorem bijective_of_quasiIso {f : A ⟶ B} (hf : IsHomologyBijective f) :
    Function.Bijective (singularCodifferential f) ∧
      Function.Bijective (singularityProjection f) := by
  have h₀ := bijective_zeroHomologyMap_of_isHomologyBijective hf
  refine ⟨singularCodifferential_bijective_of_smooth hA (isFlatMap_of_isHomologyBijective hf)
    (RingHom.Smooth.of_bijective h₀), ?_⟩
  have : IsIso (CommRingCat.ofHom (zeroHomologyMap f).toRingHom) :=
    (RingEquiv.ofBijective (zeroHomologyMap f).toRingHom h₀).toCommRingCatIso.isIso_hom
  have := (isPushout_singularityProjection hA f).isIso_inr_of_isIso
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (singularityProjection f))

end QuasiSmooth

section Cells

open FreeGenerators

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A : CommDGAlgCat.{0} k}
  [Fact (IsSemifree A)] [Algebra.FiniteType k A.zeroHomology]
  (hA : IsQuasiSmoothAlgebra ⟨A, Fact.out⟩) {E : CellExtension A} [Fact (IsSemifree E.total)]
  [Algebra.FiniteType k E.total.zeroHomology]

include hA in
/-- If `Z'` is given by equations in an affine space over `Z`, so that `f` is quasi-smooth, the
singular codifferential is a closed embedding. -/
theorem singularCodifferential_surjective_of_cells
    (hE : IsQuasiSmoothAlgebra ⟨E.total, Fact.out⟩) (h : ∀ i, E.degree i ≤ 1) :
    Function.Surjective (singularCodifferential E.incl) := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree A)
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing E.total.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  obtain ⟨m, y, hy⟩ := exists_surjective_classMap (A := E.total)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hA
  obtain ⟨eE, fE⟩ := (isQuasiSmoothAlgebra_iff (E.generators GA)).1 hE
  have cA := Amplitude.exists_contraction GA x hx eA fA
  have cE := Amplitude.exists_contraction (E.generators GA) y hy eE fE
  refine singularCodifferential_surjective_iff.2 fun ζ => ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective ζ
  let e : (E.generators GA).Index → E.total.zeroHomology :=
    Function.extend (E.baseIndex GA) (classValue GA (E.generators GA) c.1) 0
  have he : ∀ i, e (E.baseIndex GA i) = classValue GA (E.generators GA) c.1 i :=
    (CellExtension.baseIndex_injective E GA).extend_apply _ 0
  have he₁ : ∀ j, (E.generators GA).degree j ≠ 1 → e j = 0 := fun j hj => by
    rcases E.generators_cases GA j with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · have hi : GA.degree i ≠ 1 := hj
      exact (he i).trans (classValue_of_degree_ne GA _ E.incl c.2.1 (by omega))
    · exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => E.baseIndex_ne_cellIndex GA i l hi
  have he₂ : ∀ j, (E.generators GA).degree j = 2 → evalValues (E.generators GA) (𝟙 E.total) e
      ((E.generators GA).linearPart (E.total.obj.d ((E.generators GA).gen j))) = 0 := fun j hj => by
    rcases E.generators_cases GA j with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · rw [E.gen_baseIndex GA, ← E.incl.hom.map_d]
      refine (CellExtension.valueDerivation_incl GA (𝟙 E.total) e _).trans ?_
      rw [Category.comp_id, funext he]
      exact evalValues_classValue_linearPart_d GA _ E.incl c _
    · have hl : E.degree l = 2 := hj
      exact absurd (h l) (by omega)
  obtain ⟨g, hg⟩ := exists_homCycles_classValue (E.generators GA) (E.generators GA) (𝟙 E.total) eE
    cE e he₁ he₂
  refine ⟨homClass ⟨g.1, g.2⟩, QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
    (mem_homBoundaries_of_classValue GA (E.generators GA) E.incl eA cA _ 0 fun i hi => ?_))⟩
  refine (map_sub (E.generators GA).classZero _ _).trans ?_
  change classValue GA (E.generators GA) (AddMonoidHom.comp g.1 (differentialsMap E.incl)) i -
    classValue GA (E.generators GA) c.1 i = _
  rw [classValue_comp_differentialsMap GA (E.generators GA) E.incl ⟨g.1, g.2⟩, hg,
    ← E.gen_baseIndex GA, FreeGenerators.linearPart_gen, Finsupp.linearCombination_single, one_smul,
    he, sub_self]
  exact (evalValues_zero GA E.incl _).symm

end Cells

section ZeroSection

variable [Fact (IsSemifree R)] [Fact (IsSemifree R')] (φ : R ⟶ R')

/-- The zero section lies over the zero section, point by point. -/
theorem liesOver_zeroSection (q : PrimeSpectrum (zeroHomology R')) :
    LiesOver φ
      (PrimeSpectrum.comap
        (SymmetricAlgebra.algebraMapInv : SingularityRing R' →ₐ[_] _).toRingHom q)
      (PrimeSpectrum.comap (SymmetricAlgebra.algebraMapInv : SingularityRing R →ₐ[_] _).toRingHom
        (PrimeSpectrum.comap (zeroHomologyMap φ).toRingHom q)) := by
  let z : SingularityRingAlong φ →ₐ[zeroHomology R'] zeroHomology R' :=
    SymmetricAlgebra.algebraMapInv
  refine ⟨PrimeSpectrum.comap z.toRingHom q,
    PrimeSpectrum.ext (Ideal.ext fun y => iff_of_eq (congrArg (· ∈ q.asIdeal) ?_)),
    PrimeSpectrum.ext (Ideal.ext fun y => iff_of_eq (congrArg (· ∈ q.asIdeal) ?_))⟩
  · change z (singularCodifferential φ y) = SymmetricAlgebra.algebraMapInv y
    induction y using SymmetricAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | ι η =>
      rw [singularCodifferential_ι, SymmetricAlgebra.algebraMapInv_ι,
        SymmetricAlgebra.algebraMapInv_ι]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  · change z (singularityProjection φ y) = zeroHomologyMap φ (SymmetricAlgebra.algebraMapInv y)
    induction y using SymmetricAlgebra.induction with
    | algebraMap a => rw [singularityProjection_algebraMap, AlgHom.commutes, AlgHom.commutes]; rfl
    | ι ξ =>
      rw [singularityProjection_ι, SymmetricAlgebra.algebraMapInv_ι,
        SymmetricAlgebra.algebraMapInv_ι, map_zero]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

omit [Fact (IsSemifree R')] in
/-- A point of the zero section is that over its point of the spectrum of `H₀`. -/
theorem comap_algebraMapInv_eq {q : PrimeSpectrum (SingularityRing R)}
    (hq : q ∈ zeroSectionLocus R) :
    PrimeSpectrum.comap (SymmetricAlgebra.algebraMapInv : SingularityRing R →ₐ[_] _).toRingHom
      (PrimeSpectrum.comap (algebraMap (zeroHomology R) (SingularityRing R)) q) = q := by
  have key : ∀ x : SingularityRing R,
      x - algebraMap _ (SingularityRing R) (SymmetricAlgebra.algebraMapInv x) ∈ q.asIdeal := by
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap a => simp
    | ι ξ => simpa [SymmetricAlgebra.algebraMapInv_ι] using hq ⟨ξ, rfl⟩
    | mul a b ha hb =>
      have := add_mem (q.asIdeal.mul_mem_right b ha) (q.asIdeal.mul_mem_left
        (algebraMap _ (SingularityRing R) (SymmetricAlgebra.algebraMapInv a)) hb)
      simpa [map_mul, sub_mul, mul_sub] using this
    | add a b ha hb => simpa [map_add, add_sub_add_comm] using add_mem ha hb
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  change algebraMap _ (SingularityRing R) (SymmetricAlgebra.algebraMapInv x) ∈ q.asIdeal ↔ _
  exact ⟨fun h => by simpa using add_mem (key x) h, fun h => by simpa using sub_mem h (key x)⟩

instance (n : ℕ) : Fact (IsSemifree (polynomialDGAlgebra k n).1) :=
  ⟨(polynomialDGAlgebra k n).2⟩

variable {n : ℕ} (ψ : (polynomialDGAlgebra k n).1 ⟶ R')

/-- For a map to affine space there are no linear functions on `Sing(Z)_{Z'}`. -/
theorem subsingleton_degreeTwoClassAlong : Subsingleton (DegreeTwoClassAlong ψ) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree R')
  have h : ∀ ζ : DegreeTwoClassAlong ψ, ζ = 0 := fun ζ => by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    refine (congrArg homClass (cycles_ext (f := f) (g := 0) fun a => ?_)).trans rfl
    exact G.eq_zero_of_neg (show (0 + -1 : ℤ) < 0 by decide) (f.2.1.1
      (DifferentialsSanity.universalDerivation_mem (R := (polynomialDGAlgebra k n).1)
        (mem_degreeZeroDeg_zero a)))
  exact ⟨fun ζ ζ' => (h ζ).trans (h ζ').symm⟩

/-- For a map to affine space `Sing(Z)_{Z'}` is the classical scheme of `Z'`, and the singular
codifferential is the zero section of `Sing(Z')`. -/
theorem singularCodifferential_affineSpace :
    Function.Bijective (algebraMap (zeroHomology R') (SingularityRingAlong ψ)) ∧
      ∀ x, singularCodifferential ψ x = algebraMap _ _ (SymmetricAlgebra.algebraMapInv x) := by
  have := subsingleton_degreeTwoClassAlong ψ
  refine ⟨⟨(SymmetricAlgebra.algebraMap_leftInverse (DegreeTwoClassAlong ψ)).injective,
    fun x => ?_⟩, fun x => ?_⟩
  · induction x using SymmetricAlgebra.induction with
    | algebraMap a => exact ⟨a, rfl⟩
    | ι ζ => exact ⟨0, by rw [Subsingleton.elim ζ 0, map_zero, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a * b, map_mul _ a b⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ a b⟩
  · induction x using SymmetricAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes]; rfl
    | ι η =>
      rw [singularCodifferential_ι, SymmetricAlgebra.algebraMapInv_ι, map_zero,
        Subsingleton.elim (tangentClassMap ψ η) 0, map_zero]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- For a map to affine space only the points of the zero section lie over a point. -/
theorem exists_liesOver_affineSpace_iff (q : PrimeSpectrum (SingularityRing R')) :
    (∃ p, LiesOver ψ q p) ↔ q ∈ zeroSectionLocus R' := by
  refine ⟨?_, fun hq => ⟨_, comap_algebraMapInv_eq hq ▸ liesOver_zeroSection ψ _⟩⟩
  rintro ⟨_, x, rfl, -⟩ _ ⟨η, rfl⟩
  change singularCodifferential ψ (SymmetricAlgebra.ι _ _ η) ∈ x.asIdeal
  rw [(singularCodifferential_affineSpace ψ).2, SymmetricAlgebra.algebraMapInv_ι, map_zero]
  exact zero_mem _

end ZeroSection

section OddLine

open DGExamples OddResidueField TrivSqZeroExt

/-- The endomorphism `ε ↦ c ε` of `ℚ[ε]`, `|ε| = 1`. -/
noncomputable def scale (c : ℚ) : closedOddDual ⟶ closedOddDual :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.map (R' := ℚ) (c • LinearMap.id)
      map_mem := fun {n x} hx => by
        let y : DualNumber ℚ := x
        change TrivSqZeroExt.map (R' := ℚ) (c • LinearMap.id) y ∈ oddGrading n
        have hy : y ∈ oddGrading n := hx
        by_cases h0 : n = 0
        · subst h0
          exact mem_oddGrading_zero.2 (by simp [mem_oddGrading_zero.1 hy])
        by_cases h1 : n = 1
        · subst h1
          exact mem_oddGrading_one.2 (by simp [mem_oddGrading_one.1 hy])
        · rw [oddGrading_eq_bot h0 h1, Submodule.mem_bot] at hy ⊢
          rw [hy, map_zero]
      map_d := fun x => map_zero _ }

/-- The differential of `ε`. -/
noncomputable def dEps : (differentials closedOddDual).carrier :=
  universalDerivation closedOddDual oddVariable

theorem dEps_mem : dEps ∈ (differentials closedOddDual).deg 1 :=
  DifferentialsSanity.universalDerivation_mem oddVariable_mem

theorem universalDerivation_smul_eps (c : ℚ) :
    universalDerivation closedOddDual (algebraMap ℚ closedOddDual.obj.carrier c * oddVariable) =
      algebraMap ℚ closedOddDual.obj.carrier c • dEps := by
  rw [DifferentialsSanity.universalDerivation_mul (SetLike.algebraMap_mem_graded _ c)
      oddVariable_mem, DifferentialsSanity.universalDerivation_algebraMap, smul_zero, smul_zero,
      add_zero, dEps]

/-- The differentials of `ℚ[ε]` are generated by `dε`. -/
theorem universalDerivation_eq (a : closedOddDual.obj.carrier) :
    universalDerivation closedOddDual a =
      algebraMap ℚ closedOddDual.obj.carrier (snd (a : DualNumber ℚ)) • dEps := by
  let b : DualNumber ℚ := a
  have ha : a = algebraMap ℚ closedOddDual.obj.carrier b.fst +
      algebraMap ℚ closedOddDual.obj.carrier b.snd * oddVariable :=
    show b = algebraMap ℚ (DualNumber ℚ) b.fst +
      algebraMap ℚ (DualNumber ℚ) b.snd * (DualNumber.eps : DualNumber ℚ) by
        ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  conv_lhs => rw [ha]
  rw [map_add, DifferentialsSanity.universalDerivation_algebraMap, zero_add,
    universalDerivation_smul_eps]

/-- A cycle out of the differentials of `ℚ[ε]` is determined by its value at `dε`. -/
theorem cycles_ext_eps {N : DGModule closedOddDual.obj} {n : ℤ}
    {f g : homCycles (differentials closedOddDual) N n} (h : f.1 dEps = g.1 dEps) : f = g :=
  cycles_ext fun a => by
    rw [universalDerivation_eq, f.2.1.2 (SetLike.algebraMap_mem_graded _ _),
      g.2.1.2 (SetLike.algebraMap_mem_graded _ _), h]

section Endomorphism

variable (φ : closedOddDual ⟶ closedOddDual)

/-- Different cycles have different classes, as all differentials vanish. -/
theorem homClass_injective {f g : homCycles (differentials closedOddDual)
    ((DGModule.self closedOddDual.obj).restrictScalars φ.hom) (-1)}
    (h : homClass f = homClass g) : f = g := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree isSemifree_closedOddDual
  obtain ⟨u, -, hu⟩ := (homClass_eq_zero_iff (f - g)).1 (sub_eq_zero.2 h)
  refine sub_eq_zero.1 (Subtype.ext (hu.symm.trans (AddMonoidHom.ext fun w => ?_)))
  let v : (differentials closedOddDual).carrier →+ closedOddDual.obj.carrier := u
  change closedOddDual.obj.d (v w) -
    ((-1 + 1 : ℤ).negOnePow : ℤ) • v ((differentials closedOddDual).d w) = 0
  rw [closedOdd_d, d_differentials_closedOdd G w, map_zero, smul_zero, sub_zero]

/-- A map of algebras fixes the elements of degree zero, which are scalars. -/
theorem map_degree_zero {x : closedOddDual.obj.carrier} (hx : x ∈ closedOddDual.obj.deg 0) :
    φ.hom.toAlgHom x = x := by
  have h : x = algebraMap ℚ closedOddDual.obj.carrier (fst (x : DualNumber ℚ)) :=
    TrivSqZeroExt.ext rfl (mem_oddGrading_zero.1 hx)
  rw [h, AlgHom.commutes]

theorem pullbackClass_bijective : Function.Bijective (pullbackClass φ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ h => ?_, fun ζ => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    refine (congrArg homClass (cycles_ext_eps (f := f) (g := 0) ?_)).trans rfl
    have h₀ := congrArg (fun g => g.1 dEps) (homClass_injective φ (g := 0) h)
    exact (map_degree_zero φ (f.2.1.1 dEps_mem)).symm.trans h₀
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    let x : closedOddDual.obj.carrier := g.1 dEps
    have hx : x ∈ closedOddDual.obj.deg 0 := g.2.1.1 dEps_mem
    refine ⟨CommDGAlgCat.toZeroHomology closedOddDual ⟨x, hx, rfl⟩ • homClass derivationCycle,
      congrArg homClass (cycles_ext_eps ?_)⟩
    have h₁ : (show closedOddDual.obj.carrier from derivationCycle.1 dEps) = 1 :=
      derivationCycle_universalDerivation oddVariable rfl
    exact (congrArg (fun y => φ.hom.toAlgHom (x * y)) h₁).trans
      ((congrArg φ.hom.toAlgHom (mul_one x)).trans (map_degree_zero φ hx))

theorem zeroHomologyMap_eq (a : zeroHomology closedOddDual) : zeroHomologyMap φ a = a := by
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
  exact congrArg (CommDGAlgCat.toZeroHomology closedOddDual) (Subtype.ext (map_degree_zero φ a.2.1))

end Endomorphism

/-- A scalar acts on a class by multiplying the values. -/
theorem smul_homClass (c : ℚ)
    (f : homCycles (differentials closedOddDual) (DGModule.self closedOddDual.obj) (-1)) :
    ∃ f' : homCycles (differentials closedOddDual) (DGModule.self closedOddDual.obj) (-1),
      algebraMap ℚ closedOddDual.zeroHomology c • (homClass f : DegreeTwoClass closedOddDual) =
          homClass f' ∧ f'.1 dEps = algebraMap ℚ closedOddDual.obj.carrier c • f.1 dEps :=
  ⟨_, (congrArg (· • (homClass f : DegreeTwoClass closedOddDual))
    (AlgHom.commutes (CommDGAlgCat.toZeroHomology closedOddDual) c).symm).trans
      (mk_smul_homClass _ _ _ (algebraMap ℚ closedOddDual.zeroCycles c) f), rfl⟩

/-- Along `ε ↦ c ε` the map `T(Z') → f*T(Z)` multiplies by `c`. -/
theorem tangentClassMap_scale (c : ℚ) (ξ : DegreeTwoClass closedOddDual) :
    tangentClassMap (scale c) ξ =
      pullbackClass (scale c) (algebraMap ℚ closedOddDual.zeroHomology c • ξ) := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨f', h, hf'⟩ := smul_homClass c f
  obtain ⟨g, hg, hfg⟩ := tangentClassMap_homClass (scale c) f
  obtain ⟨g', hg', hfg'⟩ := pullbackClass_homClass (scale c) f'
  have hc : (scale c).hom.toAlgHom oddVariable =
      algebraMap ℚ closedOddDual.obj.carrier c * oddVariable := by
    change TrivSqZeroExt.map (R' := ℚ) (c • LinearMap.id) (DualNumber.eps : DualNumber ℚ) =
      algebraMap ℚ (DualNumber ℚ) c * (DualNumber.eps : DualNumber ℚ)
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  refine hg.trans (Eq.trans (congrArg _ (cycles_ext_eps ?_))
    ((congrArg (pullbackClass (scale c)) h).trans hg').symm)
  rw [hfg, hfg', map_degree_zero (scale c) (f'.2.1.1 dEps_mem), hf', dEps,
    differentialsMap_universalDerivation, hc, universalDerivation_smul_eps]
  refine (f.2.1.2 (SetLike.algebraMap_mem_graded _ c) _).trans ?_
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, dEps]

/-- Along `ε ↦ c ε` the singular codifferential multiplies linear functions by `c`. -/
theorem singularCodifferential_scale (c : ℚ) (ξ : DegreeTwoClass closedOddDual) :
    singularCodifferential (scale c) (SymmetricAlgebra.ι _ _ ξ) = singularityProjection (scale c)
      (SymmetricAlgebra.ι _ _ (algebraMap ℚ closedOddDual.zeroHomology c • ξ)) := by
  rw [singularCodifferential_ι, tangentClassMap_scale, singularityProjection_ι]

/-- Along `ε ↦ c ε` the singular codifferential is a closed embedding exactly for `c ≠ 0`. -/
theorem singularCodifferential_scale_surjective_iff (c : ℚ) :
    Function.Surjective (singularCodifferential (scale c)) ↔ c ≠ 0 := by
  have hp := pullbackClass_bijective (scale c)
  rw [singularCodifferential_surjective_iff]
  constructor
  · rintro h rfl
    have := nontrivial_zeroHomology_closedOdd
    obtain ⟨ξ, l, hl⟩ := exists_linearMap_degreeTwoClass
    obtain ⟨η, hη⟩ := h (pullbackClass (scale 0) ξ)
    rw [tangentClassMap_scale, map_zero] at hη
    rw [← hp.1 hη, map_smul, zero_smul] at hl
    exact zero_ne_one hl
  · intro hc ζ
    obtain ⟨ξ, rfl⟩ := hp.2 ζ
    refine ⟨algebraMap ℚ closedOddDual.zeroHomology c⁻¹ • ξ, ?_⟩
    rw [tangentClassMap_scale, ← mul_smul, ← map_mul, mul_inv_cancel₀ hc, map_one]
    exact congrArg _ (one_smul closedOddDual.zeroHomology ξ)

/-- Along `ε ↦ c ε` a class is related exactly to those whose `c`-fold it is. -/
theorem isRelatedClass_scale_iff (c : ℚ) (ξ ξ' : DegreeTwoClass closedOddDual) :
    IsRelatedClass (scale c) ξ ξ' ↔ algebraMap ℚ closedOddDual.zeroHomology c • ξ' = ξ := by
  rw [isRelatedClass_iff, tangentClassMap_scale, (pullbackClass_bijective _).1.eq_iff]

/-- Every class is related to itself along `ε ↦ c ε` only for `c = 1`. -/
theorem forall_isRelatedClass_scale_iff (c : ℚ) :
    (∀ ξ, IsRelatedClass (scale c) ξ ξ) ↔ c = 1 := by
  have := nontrivial_zeroHomology_closedOdd
  simp only [isRelatedClass_scale_iff]
  refine ⟨fun h => (algebraMap ℚ closedOddDual.zeroHomology).injective ?_, ?_⟩
  · obtain ⟨ξ, l, hl⟩ := exists_linearMap_degreeTwoClass
    have e := congrArg l (h ξ)
    rwa [map_smul, hl, smul_eq_mul, mul_one, ← map_one (algebraMap ℚ _)] at e
  · rintro rfl ξ
    rw [map_one]
    exact one_smul closedOddDual.zeroHomology ξ

/-- The classical scheme of `ℚ[ε]` is a point. -/
theorem subsingleton_primeSpectrum : Subsingleton (PrimeSpectrum closedOddDual.zeroHomology) := by
  refine (PrimeSpectrum.comap_injective_of_surjective (algebraMap ℚ closedOddDual.zeroHomology)
    fun a => ?_).subsingleton
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
  exact ⟨fst (a.1 : DualNumber ℚ), congrArg (CommDGAlgCat.toZeroHomology closedOddDual)
    (Subtype.ext (TrivSqZeroExt.ext rfl (mem_oddGrading_zero.1 a.2.1).symm))⟩

/-- Along `ε ↦ 0` the origin lies over every point and no other point lies over any. -/
theorem liesOver_scale_zero_iff (q p : PrimeSpectrum (SingularityRing closedOddDual)) :
    LiesOver (scale 0) q p ↔ q ∈ zeroSectionLocus closedOddDual := by
  have key : ∀ x : PrimeSpectrum (SingularityRingAlong (scale 0)),
      PrimeSpectrum.comap (singularCodifferential (scale 0)).toRingHom x ∈
        zeroSectionLocus closedOddDual := by
    rintro x _ ⟨ξ, rfl⟩
    have h : tangentClassMap (scale 0) ξ = 0 := by
      rw [tangentClassMap_scale, map_zero]
      exact (congrArg (pullbackClass (scale 0)) (zero_smul closedOddDual.zeroHomology ξ)).trans
        (map_zero _)
    change singularCodifferential (scale 0) (SymmetricAlgebra.ι _ _ ξ) ∈ x.asIdeal
    rw [singularCodifferential_ι, h, map_zero]
    exact zero_mem _
  refine ⟨fun ⟨x, hx, _⟩ => hx ▸ key x, fun hq => ?_⟩
  have hb := singularityProjection_bijective (φ := scale 0)
    (by rw [funext (zeroHomologyMap_eq (scale 0))]; exact Function.bijective_id)
    (pullbackClass_bijective (scale 0))
  let e := RingEquiv.ofBijective _ hb
  refine ⟨PrimeSpectrum.comap e.symm.toRingHom p, ?_, PrimeSpectrum.ext (Ideal.ext fun y =>
    iff_of_eq (congrArg (· ∈ p.asIdeal) (e.symm_apply_apply y)))⟩
  have := subsingleton_primeSpectrum
  rw [← comap_algebraMapInv_eq hq, ← comap_algebraMapInv_eq (key _)]
  exact congrArg _ (Subsingleton.elim _ _)

/-- Along `ε ↦ 0` the pullback of every non-empty subset is the origin. -/
theorem isPullbackLocus_scale_zero_iff
    (N N' : Set (PrimeSpectrum (SingularityRing closedOddDual))) :
    IsPullbackLocus (scale 0) N N' ↔ N' = {q ∈ zeroSectionLocus closedOddDual | N.Nonempty} := by
  simp only [isPullbackLocus_iff, liesOver_scale_zero_iff, Set.ext_iff, Set.mem_ofPred_eq]
  exact forall_congr' fun q => iff_congr Iff.rfl
    ⟨fun ⟨p, hp, hq⟩ => ⟨hq, p, hp⟩, fun ⟨hq, p, hp⟩ => ⟨p, hp, hq⟩⟩

instance : Fact (IsSemifree (adjoinVariables closedOddDual (Fin 1))) :=
  ⟨isSemifree_adjoinVariables isSemifree_closedOddDual 1⟩

/-- The projection `Z × 𝔸¹ → Z` is smooth. -/
theorem smooth_projection :
    (zeroHomologyMap (toAdjoinVariables closedOddDual (Fin 1))).toRingHom.Smooth := by
  let A := closedOddDual
  let B := adjoinVariables A (Fin 1)
  have : Algebra.Smooth A.homologyZero (MvPolynomial (Fin 1) A.homologyZero) := {}
  have h : homologyZeroMap (toAdjoinVariables A (Fin 1)) =
      (polynomialPresentation (𝟙 B)).comp (algebraMap _ (MvPolynomial (Fin 1) A.homologyZero)) :=
    RingHom.ext fun c => by
      obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
      exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  have h' : (zeroHomologyMap (toAdjoinVariables A (Fin 1))).toRingHom =
      ((zeroClassEquiv B).symm.toRingHom.comp (homologyZeroMap (toAdjoinVariables A (Fin 1)))).comp
        (zeroClassEquiv A).toRingHom :=
    RingHom.ext fun r => ((zeroClassEquiv B).symm_apply_apply _).symm.trans
      (congrArg (zeroClassEquiv B).symm (zeroClassEquiv_zeroHomologyMap _ r))
  rw [h', h]
  exact RingHom.Smooth.respectsIso.2 _ (zeroClassEquiv A) (RingHom.Smooth.respectsIso.1 _
    (zeroClassEquiv B).symm ((RingHom.smooth_algebraMap.2 this).comp
      (.of_bijective (variablesPresentation_bijective A (Fin 1)))))

/-- Along `Z × 𝔸¹ → Z` some point lies over each point of `Sing(Z)`. -/
theorem exists_liesOver_projection (p : PrimeSpectrum (SingularityRing closedOddDual)) :
    ∃ q, LiesOver (toAdjoinVariables closedOddDual (Fin 1)) q p := by
  obtain ⟨_, hA⟩ := isQuasiSmooth_closedOdd
  obtain ⟨h, hh, -⟩ := exists_desc_adjoinVariables (σ := Fin 1) (𝟙 closedOddDual) fun _ => 0
  let ev := Ideal.Quotient.mk p.asIdeal
  obtain ⟨ev', h₁, -⟩ := exists_singularityRingAlong_eval isSemifree_closedOddDual Fact.out hA
    (toAdjoinVariables closedOddDual (Fin 1)) ev
    ((ev.comp (algebraMap _ _)).comp (zeroHomologyMap h).toRingHom) (RingHom.ext fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine congrArg (fun b => ev (algebraMap _ _ (CommDGAlgCat.toZeroHomology closedOddDual b)))
        (Subtype.ext ?_)
      exact congrArg (fun g : closedOddDual ⟶ closedOddDual => g.hom.toAlgHom a.1) hh)
  refine ⟨_, PrimeSpectrum.comap ev' ⊥, rfl, PrimeSpectrum.ext ?_⟩
  change Ideal.comap (singularityProjection _) (Ideal.comap ev' ⊥) = p.asIdeal
  rw [Ideal.comap_comap, h₁]
  exact Ideal.mk_ker

/-- Along `Z × 𝔸¹ → Z` the pullback of the origin of the line `Sing(Z)` is the zero section, which
is not all of `Sing(Z × 𝔸¹)`. -/
theorem isPullbackLocus_projection_iff
    (N' : Set (PrimeSpectrum (SingularityRing (adjoinVariables closedOddDual (Fin 1))))) :
    (IsPullbackLocus (toAdjoinVariables closedOddDual (Fin 1)) (zeroSectionLocus closedOddDual) N' ↔
        N' = zeroSectionLocus _) ∧
      zeroSectionLocus (adjoinVariables closedOddDual (Fin 1)) ≠ Set.univ := by
  obtain ⟨_, hA⟩ := isQuasiSmooth_closedOdd
  have hf := isFlatMap_toAdjoinVariables closedOddDual (Fin 1)
  refine ⟨isPullbackLocus_zeroSectionLocus_iff_of_smooth hA hf smooth_projection N', fun h => ?_⟩
  obtain ⟨p, hp⟩ := exists_notMem_zeroSectionLocus_closedOdd
  obtain ⟨q, hq⟩ := exists_liesOver_projection p
  exact hp ((mem_zeroSectionLocus_iff_of_smooth hA hf smooth_projection hq).1 (h ▸ Set.mem_univ q))

end OddLine

end DerivedGeometry.DG.SingularityLocusSanity
