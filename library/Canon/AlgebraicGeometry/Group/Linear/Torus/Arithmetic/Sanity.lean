import Canon.AlgebraicGeometry.Group.Linear.Torus.Arithmetic
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Circle

open CategoryTheory IsDedekindDomain
open scoped NumberField DualNumber

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

/-- `𝔽_2ˣ` is trivial. -/
theorem units_zmod_two_eq_one : ∀ u : (ZMod 2)ˣ, u = 1 := by decide

/-- The constant group functor `R ↦ ℤ/2` on `𝔽_2`-algebras. -/
def constZModTwo : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- Every character of `constZModTwo` is trivial (it factors through `𝔽_2ˣ = 1`). -/
theorem isAnisotropic_constZModTwo : HasOnlyTrivialCharacters constZModTwo := fun χ R t =>
  (congrArg (fun g => g.hom t) (χ.naturality (CommAlgCat.ofHom (Algebra.ofId (ZMod 2) R)))).trans
    ((congrArg ((multiplicativeGroup (ZMod 2)).map (CommAlgCat.ofHom (Algebra.ofId (ZMod 2) R))).hom
      (units_zmod_two_eq_one ((χ.app (CommAlgCat.of (ZMod 2) (ZMod 2))).hom t))).trans (map_one _))

/-- The point `1 ∈ ℤ/2` of `T^a(R)` for `T = constZModTwo`. -/
def constZModTwoPoint (R : CommAlgCat.{0} (ZMod 2)) :
    (largestAnisotropicSubtorus constZModTwo).obj R :=
  (⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_iInf.2 fun χ =>
    MonoidHom.mem_ker.2 (isAnisotropic_constZModTwo χ R _)⟩ :
    ↥(⨅ χ : constZModTwo ⟶ multiplicativeGroup (ZMod 2), (χ.app R).hom.ker))

/-- `T^a` of the split torus `𝔾_m` over `ℚ` is trivial: the identity character cuts it out.
Catalogue: nt-con-largest-anisotropic-subtorus. -/
theorem largestAnisotropicSubtorus_multiplicativeGroup (R : CommAlgCat.{0} ℚ)
    (t : (largestAnisotropicSubtorus (multiplicativeGroup ℚ)).obj R) :
    ((largestAnisotropicSubtorus.ι (multiplicativeGroup ℚ)).app R).hom t = 1 := by
  obtain ⟨t, ht⟩ := t
  exact MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 ht (𝟙 _))

/-- For `T` with only trivial characters, `T^a = T`: the inclusion `T^a → T` is onto on `R`-points.
Catalogue: nt-con-largest-anisotropic-subtorus. -/
theorem largestAnisotropicSubtorus.ι_surjective_of_isAnisotropic {k : Type} [CommRing k]
    (T : CommAlgCat.{0} k ⥤ GrpCat.{0}) (hT : HasOnlyTrivialCharacters T) (R : CommAlgCat.{0} k) :
    Function.Surjective ((largestAnisotropicSubtorus.ι T).app R).hom := fun t =>
  ⟨(⟨t, Subgroup.mem_iInf.2 fun χ => MonoidHom.mem_ker.2 (hT χ R t)⟩ :
    ↥(⨅ χ : T ⟶ multiplicativeGroup k, (χ.app R).hom.ker)), rfl⟩

/-- For the character-free constant group `ℤ/2` over `𝔽_2`, `T^a` contains the non-identity point
`1 ∈ ℤ/2`, and the inclusion sends it to `1 ∈ ℤ/2`, not to the identity.
Catalogue: nt-con-largest-anisotropic-subtorus. -/
theorem largestAnisotropicSubtorus.ι_constZModTwoPoint (R : CommAlgCat.{0} (ZMod 2)) :
    ((largestAnisotropicSubtorus.ι constZModTwo).app R).hom (constZModTwoPoint R) =
      Multiplicative.ofAdd (1 : ZMod 2) ∧ Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 :=
  ⟨rfl, by decide⟩

end AlgebraicGeometry.AffineGroupScheme

namespace AlgebraicGroup

/-- `3 ∈ ℚˣ`. -/
def three : ℚˣ := Units.mk0 3 (by norm_num)

/-- `(1 + ε)² = 1` in `𝔽_2[ε]`. -/
theorem one_add_eps_mul_self : ((1 + ε : DualNumber (ZMod 2)) * (1 + ε)) = 1 := by
  ext <;> simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, DualNumber.fst_eps,
    DualNumber.snd_eps, add_zero, zero_add, smul_eq_mul, mul_one, MulOpposite.op_one, one_smul]
  decide

/-- The unit `1 + ε ∈ 𝔽_2[ε]ˣ`. -/
def onePlusEps : (DualNumber (ZMod 2))ˣ :=
  ⟨1 + ε, 1 + ε, one_add_eps_mul_self, one_add_eps_mul_self⟩

/-- `(1 + ε)² = 1` in `𝔽_2[ε]ˣ`. -/
theorem onePlusEps_sq : onePlusEps ^ 2 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, sq]; exact one_add_eps_mul_self)

/-- `[2]` on `𝔾_m(ℚ)` sends `3` to `3 · 3 = 9`.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
theorem powMap_two_three :
    ((powMap (commMultiplicativeGroup ℚ) 2).app (CommAlgCat.of ℚ ℚ)).hom three = three * three :=
  show three ^ 2 = three * three from sq three

/-- `-1 ∈ T_2(ℚ)` for `T = 𝔾_m`. -/
def negOneTorsion : (torsionBy (commMultiplicativeGroup ℚ) 2).obj (CommAlgCat.of ℚ ℚ) :=
  (⟨(-1 : ℚˣ), MonoidHom.mem_ker.2 (neg_one_sq : (-1 : ℚˣ) ^ 2 = 1)⟩ :
    ((powMap (commMultiplicativeGroup ℚ) 2).app (CommAlgCat.of ℚ ℚ)).hom.ker)

/-- `μ_2(ℚ) = 𝔾_m[2](ℚ)` contains `-1 ≠ 1`.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
theorem negOneTorsion_ne_one : negOneTorsion ≠ 1 := fun h => by
  have h' : ((-1 : ℚˣ) : ℚ) = 1 := congrArg (fun x : ((powMap (commMultiplicativeGroup ℚ) 2).app
    (CommAlgCat.of ℚ ℚ)).hom.ker => ((show ℚˣ from x.1) : ℚ)) h
  norm_num at h'

/-- `T_1 = 1`: every point of `𝔾_m[1](ℚ)` is the identity.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
theorem torsionBy_one_trivial (t : (torsionBy (commMultiplicativeGroup ℚ) 1).obj
    (CommAlgCat.of ℚ ℚ)) : t = 1 := by
  obtain ⟨t, ht⟩ := t
  exact Subtype.ext ((pow_one (show ℚˣ from t)).symm.trans (MonoidHom.mem_ker.1 ht))

/-- The point `1 + ε ∈ 𝔾_m[2](𝔽_2[ε])`. -/
def epsTorsion : (torsionBy (commMultiplicativeGroup (ZMod 2)) 2).obj
    (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2))) :=
  (⟨onePlusEps, MonoidHom.mem_ker.2 onePlusEps_sq⟩ :
    ((powMap (commMultiplicativeGroup (ZMod 2)) 2).app
      (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)))).hom.ker)

/-- `μ_2` over `𝔽_2` is not étale: `T_2(𝔽_2) = 1`, yet `T_2(𝔽_2[ε])` has the point `1 + ε ≠ 1`
(a nonzero tangent vector at `1`), the infinitesimal form of the source's non-smoothness.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
theorem torsionBy_two_zmod_two_not_etale :
    (∀ t : (torsionBy (commMultiplicativeGroup (ZMod 2)) 2).obj
      (CommAlgCat.of (ZMod 2) (ZMod 2)), t = 1) ∧ epsTorsion ≠ 1 := by
  refine ⟨fun t => ?_, fun h => ?_⟩
  · obtain ⟨t, _⟩ := t
    exact Subtype.ext
      (AlgebraicGeometry.AffineGroupScheme.units_zmod_two_eq_one (show (ZMod 2)ˣ from t))
  · have h' : TrivSqZeroExt.snd ((onePlusEps : DualNumber (ZMod 2))) =
        TrivSqZeroExt.snd (1 : DualNumber (ZMod 2)) :=
      congrArg (fun x : ((powMap (commMultiplicativeGroup (ZMod 2)) 2).app
        (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)))).hom.ker =>
          TrivSqZeroExt.snd ((show (DualNumber (ZMod 2))ˣ from x.1) : DualNumber (ZMod 2))) h
    simp [onePlusEps] at h'

/-- The inclusion `T_n → T` is injective on `R`-points, with image exactly `{t ∈ T(R) | t^n = 1}`.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
theorem torsionBy.ι_injective_range {k : Type} [CommRing k]
    (T : CommAlgCat.{0} k ⥤ CommGrpCat.{0}) (n : ℕ) (R : CommAlgCat.{0} k) :
    Function.Injective ((torsionBy.ι T n).app R).hom ∧
      Set.range ((torsionBy.ι T n).app R).hom = {t | t ^ n = 1} :=
  ⟨Subtype.val_injective, Set.ext fun t =>
    ⟨fun ⟨s, hs⟩ => hs ▸ MonoidHom.mem_ker.1 s.2, fun ht => ⟨⟨t, MonoidHom.mem_ker.2 ht⟩, rfl⟩⟩⟩

/-- The inclusion `T_2 → 𝔾_m` over `ℚ` sends the point `-1` of `μ_2(ℚ)` to `-1 ∈ ℚˣ`, not to `1`.
Catalogue: nt-con-n-torsion-subgroup-scheme-of-a-torus. -/
theorem torsionBy.ι_negOneTorsion :
    ((torsionBy.ι (commMultiplicativeGroup ℚ) 2).app (CommAlgCat.of ℚ ℚ)).hom negOneTorsion =
      (-1 : ℚˣ) :=
  rfl

/-- The sign character `a ↦ (-1)^a` of `ℤ/2`, a point of `(ℤ/2)*(ℚ)`. -/
def signCharacter : (diagonalizableDual ℚ (ZMod 2)).obj (CommAlgCat.of ℚ ℚ) :=
  AlgebraicGeometry.AffineGroupScheme.rootsOfUnity.zmodHom 2
    ⟨-1, (mem_rootsOfUnity 2 (-1)).2 neg_one_sq⟩

/-- The sign character of `ℤ/2` is a point of `(ℤ/2)* = μ_2` over `ℚ` taking the value `-1`.
Catalogue: nt-not-cartier-duality-for-diagonalizable-groups. -/
theorem signCharacter_ofAdd_one :
    (show Multiplicative (ZMod 2) →* ℚˣ from signCharacter) (Multiplicative.ofAdd 1) = -1 := by
  rw [← Int.cast_one (R := ZMod 2)]
  simp only [signCharacter, AlgebraicGeometry.AffineGroupScheme.rootsOfUnity.zmodHom,
    AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, ZMod.lift_coe, zmultiplesHom_apply,
    one_zsmul, toMul_ofMul]

/-- `ℤ* = 𝔾_m`: evaluation at `1 ∈ ℤ` identifies `ℤ*(ℚ)` with `ℚˣ`.
Catalogue: nt-not-cartier-duality-for-diagonalizable-groups. -/
theorem diagonalizableDual_int_bijective :
    Function.Bijective fun f : (diagonalizableDual ℚ ℤ).obj (CommAlgCat.of ℚ ℚ) =>
      (show Multiplicative ℤ →* ℚˣ from f) (Multiplicative.ofAdd 1) :=
  (zpowersHom ℚˣ).symm.bijective

/-- `0* = 1`: the diagonalizable group with trivial character group is trivial.
Catalogue: nt-not-cartier-duality-for-diagonalizable-groups. -/
theorem diagonalizableDual_punit_subsingleton :
    Subsingleton ((diagonalizableDual ℚ PUnit).obj (CommAlgCat.of ℚ ℚ)) :=
  ⟨fun f g => MonoidHom.ext fun x => by
    rw [Subsingleton.elim x 1]
    exact (map_one (show Multiplicative PUnit →* ℚˣ from f)).trans
      (map_one (show Multiplicative PUnit →* ℚˣ from g)).symm⟩

end AlgebraicGroup

namespace NumberField

variable {K k : Type} [Field K] [NumberField K] [CommRing k]
  (M : Rep.{0} k (SeparableClosure K ≃ₐ[K] SeparableClosure K)) [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul k M]
  (hM : Continuous fun p : (SeparableClosure K ≃ₐ[K] SeparableClosure K) × M => M.ρ p.1 p.2)

/-- In degree `0` localisation at a finite place is the inclusion `M^{G_K} → M^{G_v}`, so it is
injective. -/
theorem localization_zero_injective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective (ContinuousCohomology.localization M hM
      (fun v : HeightOneSpectrum (𝓞 K) => galoisRestriction (v.adicCompletion K)) v 0).hom := by
  refine (ModuleCat.mono_iff_injective _).1 ?_
  let ι := galoisRestriction (K := K) (v.adicCompletion K)
  let f := ContinuousCohomology.inhomogeneousCochainsMap (Rep.res ι.toMonoidHom M)
    (by exact hM.comp ((map_continuous ι).prodMap continuous_id)) hM ι (𝟙 _) continuous_id
  have hf : Mono (f.f 0) := (ModuleCat.mono_iff_injective _).2 fun x y h =>
    ContinuousMap.ext fun g => by
      rw [Subsingleton.elim g (ι ∘ finZeroElim)]
      exact congrArg (fun z : C(Fin 0 → (SeparableClosure (v.adicCompletion K)
        ≃ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)), M) => z finZeroElim) h
  have hc : Mono (HomologicalComplex.cyclesMap f 0) := mono_of_mono_fac
    (HomologicalComplex.cyclesMap_i f 0)
  have hπ (C : CochainComplex (ModuleCat k) ℕ) : IsIso (C.homologyπ 0) :=
    C.isIso_homologyπ 0 0 CochainComplex.prev_nat_zero (C.shape 0 0 (by simp))
  have := hπ (ContinuousCohomology.inhomogeneousCochains M hM)
  have := hπ (ContinuousCohomology.inhomogeneousCochains (Rep.res ι.toMonoidHom M)
    (by exact hM.comp ((map_continuous ι).prodMap continuous_id)))
  change Mono (HomologicalComplex.homologyMap f 0)
  rw [← (IsIso.inv_comp_eq _).2 (HomologicalComplex.homologyπ_naturality f 0).symm]
  infer_instance

/-- A number field has a finite place: `𝓞 K` is not a field, so a maximal ideal is nonzero. -/
theorem nonempty_heightOneSpectrum : Nonempty (HeightOneSpectrum (𝓞 K)) :=
  let ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
  ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩⟩

/-- A class lies in `Ш^r(K,M)` iff it dies at every finite AND every archimedean place.
Catalogue: nt-def-tate-shafarevich-group-5. -/
theorem mem_tateShafarevich_iff (r : ℕ) (x : ContinuousCohomology.inhomogeneousCohomology M hM r) :
    x ∈ tateShafarevich M hM r ↔
      (∀ v : HeightOneSpectrum (𝓞 K), (ContinuousCohomology.localization M hM
          (fun v : HeightOneSpectrum (𝓞 K) => galoisRestriction (v.adicCompletion K)) v r).hom
            x = 0) ∧
        ∀ w : InfinitePlace K, (ContinuousCohomology.archLocalization M hM
          (fun w : InfinitePlace K => (galoisRestriction w.Completion).toMonoidHom) w r).hom
            x = 0 :=
  LinearMap.mem_ker.trans (Prod.ext_iff.trans (and_congr funext_iff funext_iff))

/-- `Ш^0(K,M) = 0`: an element of `M^{G_K}` that vanishes in `M^{G_v}` for one finite place is zero.
Catalogue: nt-def-tate-shafarevich-group-5. -/
theorem tateShafarevich_zero : tateShafarevich M hM 0 = ⊥ := by
  obtain ⟨v⟩ := nonempty_heightOneSpectrum (K := K)
  exact eq_bot_iff.2 fun x hx => localization_zero_injective M hM v
    ((((mem_tateShafarevich_iff M hM 0 x).1 hx).1 v).trans (map_zero _).symm)

end NumberField

/-- Mathlib's `Circle` is `U_1 = {z ∈ ℂ | |z| = 1}`: its image in `ℂ` is exactly the unit circle.
Catalogue: nt-def-circle-group. -/
theorem circle_range_coe : Set.range ((↑) : Circle → ℂ) = {z : ℂ | ‖z‖ = 1} :=
  Set.ext fun z => ⟨fun ⟨c, hc⟩ => hc ▸ Circle.norm_coe c, fun hz =>
    ⟨(⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Submonoid.unitSphere ℂ), rfl⟩⟩

