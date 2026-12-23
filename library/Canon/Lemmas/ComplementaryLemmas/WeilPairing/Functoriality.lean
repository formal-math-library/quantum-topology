import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Rational

/-!
# Galois equivariance and transposes for the Weil pairing

The Weil pairing `e` of an abelian variety and its dual satisfies `e(σx, σy) = σ e(x, y)` for
automorphisms `σ` of the algebraic closure, and `e(x, g(y)) = e(f(x), y)` for a homomorphism `f`
with transpose `g`.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.rootsMap`: the map of the limits of roots of unity.
* `ComplementaryLemmas.WeilPairing.rationalPairing_smul_smul`: Galois equivariance.
* `ComplementaryLemmas.WeilPairing.rationalPairing_transpose`: transposes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Scheme
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A A' B B' : Over (Spec (CommRingCat.of K))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj A'] [IsAbelianVariety A'] [GrpObj B] [GrpObj B']
  {P : RigidifiedLineBundle η[A] B} {P' : RigidifiedLineBundle η[A'] B'}

omit [IsAbelianVariety A] [GrpObj B] in
theorem pointClass_comp {S S' : Over (Spec (CommRingCat.of K))} (g : S' ⟶ S) (b : S ⟶ B) :
    pointClass P (g ≫ b) = LineClass.along (A ◁ g) (pointClass P b) := by
  rw [pointClass, pointClass, along_classAt, whiskerLeft_fst, whiskerLeft_snd_assoc]

omit [IsAbelianVariety A] [IsAbelianVariety A'] [GrpObj B] [GrpObj B'] in
/-- The inverse image under `f` of the line bundle of a point is the line bundle of its image under
the transpose of `f`. -/
theorem pointClass_transpose {f : A ⟶ A'} {g : B' ⟶ B}
    (hfg : Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ B').left).obj P'.bundle.1))
    {S : Over (Spec (CommRingCat.of K))} (b : S ⟶ B') :
    pointClass P (b ≫ g) = LineClass.along (f ▷ S) (pointClass P' b) := by
  have h : LineClass.along (A ◁ g) (LineClass.mk P.bundle.1 P.bundle.2) =
      LineClass.along (f ▷ B') (LineClass.mk P'.bundle.1 P'.bundle.2) :=
    (LineClass.mk_eq_mk_iff (hL := P.bundle.2.pullback _) (hM := P'.bundle.2.pullback _)).2 hfg
  have h' := congrArg (LineClass.along (A ◁ b)) h
  rw [LineClass.along_along, LineClass.along_along] at h'
  rw [pointClass, pointClass, classAt, classAt, LineClass.along_along]
  refine Eq.trans ?_ (h'.trans ?_) <;> congr 1 <;> ext1 <;> simp

variable [IsAbelianVariety B] [IsAbelianVariety B'] [IsCommMonObj A] [IsCommMonObj A']
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw) (hP' : IsDualAbelianVariety A' B' P')
  (hT' : P'.IsTensorLaw)

/-- **Galois equivariance** of the Weil pairing. -/
theorem dualValue_galois (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    {x : geometricPointOver K ⟶ A} {y : geometricPointOver K ⟶ B} {n : ℕ} (hx : x ^ n = 1)
    (hy : y ^ n = 1) (hσx : (geometricPointOver.galoisHom σ ≫ x) ^ n = 1)
    (hσy : (geometricPointOver.galoisHom σ ≫ y) ^ n = 1) :
    dualValue hP hT hσx hσy = Units.map σ (dualValue hP hT hx hy) := by
  have hc := along_power_pointClass hP hT hy
  have hc' := along_power_pointClass hP hT hσy
  rw [dualValue, value_congr rfl rfl hσx hσx (pointClass_comp _ y) hc'
    (by rw [← pointClass_comp, hc']), value_comp hasBaseFunctions_geometricPoint
      hasBaseFunctions_geometricPoint _ hx hσx hc]
  refine Units.ext ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K))) _

/-- **Transposes**: `e(x, g(y)) = e(f(x), y)` if `g` is the transpose of the homomorphism `f`. -/
theorem dualValue_transpose {f : A ⟶ A'} [IsMonHom f] {g : B' ⟶ B}
    (hfg : Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ B').left).obj P'.bundle.1))
    {x : geometricPointOver K ⟶ A} {y : geometricPointOver K ⟶ B'} {n : ℕ} (hx : x ^ n = 1)
    (hy : y ^ n = 1) (hfx : (x ≫ f) ^ n = 1) (hgy : (y ≫ g) ^ n = 1) :
    dualValue hP hT hx hgy = dualValue hP' hT' hfx hy := by
  have hc := along_power_pointClass hP' hT' hy
  have hc' := along_power_pointClass hP hT hgy
  rw [dualValue, dualValue, value_congr rfl rfl hx hx (pointClass_transpose hfg y) hc'
    (by rw [← pointClass_transpose hfg, hc']), value_hom hasBaseFunctions_geometricPoint
      hasBaseFunctions_geometricPoint f hx hfx hc]

/-- The map of the limits of the groups of roots of unity given by a homomorphism. -/
def rootsMap {M N : Type*} [CommMonoid M] [CommMonoid N] (φ : M →* N) :
    rootsOfUnityLimit M →* rootsOfUnityLimit N :=
  MonoidHom.mk' (fun ζ => ⟨fun n => Units.map φ (ζ.1 n), fun n => (mem_rootsOfUnity _ _).2 (by
      rw [← map_pow, (mem_rootsOfUnity _ _).1 (ζ.2.1 n), map_one]),
    fun n m => by rw [← map_pow, ζ.2.2]⟩)
    fun ζ ξ => Subtype.ext (funext fun n => map_mul (Units.map φ) (ζ.1 n) (ξ.1 n))

variable [IsCommMonObj B] [IsCommMonObj B']

theorem tatePairing_smul_smul (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : adelicTateModule A) (y : adelicTateModule B) :
    tatePairing hP hT (σ • x) (σ • y) =
      rootsMap (σ : AlgebraicClosure K →* AlgebraicClosure K) (tatePairing hP hT x y) :=
  Subtype.ext (funext fun n => dualValue_galois hP hT σ (adelicTateModule_pow_eq_one x n)
    (adelicTateModule_pow_eq_one y n) (adelicTateModule_pow_eq_one (σ • x) n)
    (adelicTateModule_pow_eq_one (σ • y) n))

/-- **Galois equivariance**: `e(σx, σy) = σ e(x, y)`. -/
theorem rationalPairing_smul_smul (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : rationalAdelicTateModule A) (y : rationalAdelicTateModule B) :
    rationalPairing hP hT (σ • x) (σ • y) =
      (MonoidHom.toAdditive (rootsMap (σ : AlgebraicClosure K →* AlgebraicClosure K))
        ).toIntLinearMap.baseChange ℚ (rationalPairing hP hT x y) := by
  have h : (rationalPairing hP hT).compl₁₂
      (rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom (adelicTateModule A) σ))
      (rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom (adelicTateModule B) σ)) =
    (rationalPairing hP hT).compr₂ ((MonoidHom.toAdditive
      (rootsMap (σ : AlgebraicClosure K →* AlgebraicClosure K))).toIntLinearMap.baseChange ℚ) :=
    rational_bilinear_ext fun m n => by
      change rationalPairing hP hT (1 ⊗ₜ .ofMul (σ • m.toMul)) (1 ⊗ₜ .ofMul (σ • n.toMul)) =
        LinearMap.baseChange ℚ _ (rationalPairing hP hT (1 ⊗ₜ .ofMul m.toMul) (1 ⊗ₜ .ofMul n.toMul))
      rw [rationalPairing_tmul_tmul, rationalPairing_tmul_tmul, tatePairing_smul_smul]
      rfl
  exact LinearMap.congr_fun₂ h x y

theorem tatePairing_transpose {f : A ⟶ A'} [IsMonHom f] {g : B' ⟶ B} [IsMonHom g]
    (hfg : Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ B').left).obj P'.bundle.1))
    (x : adelicTateModule A) (y : adelicTateModule B') :
    tatePairing hP hT x (adelicTateModule.map (IsMonHom.monoidHom g (geometricPointOver K)) y) =
      tatePairing hP' hT'
        (adelicTateModule.map (IsMonHom.monoidHom f (geometricPointOver K)) x) y :=
  Subtype.ext (funext fun n => dualValue_transpose hP hT hP' hT' hfg
    (adelicTateModule_pow_eq_one x n) (adelicTateModule_pow_eq_one y n)
    (adelicTateModule_pow_eq_one (adelicTateModule.map (IsMonHom.monoidHom f _) x) n)
    (adelicTateModule_pow_eq_one (adelicTateModule.map (IsMonHom.monoidHom g _) y) n))

/-- **Transposes**: `e(x, g(y)) = e(f(x), y)` if `g` is the transpose of the homomorphism `f`. -/
theorem rationalPairing_transpose {f : A ⟶ A'} [IsMonHom f] {g : B' ⟶ B} [IsMonHom g]
    (hfg : Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ B').left).obj P'.bundle.1))
    (x : rationalAdelicTateModule A) (y : rationalAdelicTateModule B') :
    rationalPairing hP hT x (rationalAdelicTateModule.map (adelicTateModule.map
        (IsMonHom.monoidHom g (geometricPointOver K))) y) =
      rationalPairing hP' hT' (rationalAdelicTateModule.map (adelicTateModule.map
        (IsMonHom.monoidHom f (geometricPointOver K))) x) y := by
  have h : (rationalPairing hP hT).compl₂ (rationalAdelicTateModule.map (adelicTateModule.map
      (IsMonHom.monoidHom g (geometricPointOver K)))) =
    (rationalPairing hP' hT').comp (rationalAdelicTateModule.map (adelicTateModule.map
      (IsMonHom.monoidHom f (geometricPointOver K)))) :=
    rational_bilinear_ext fun m n => by
      change rationalPairing hP hT (1 ⊗ₜ .ofMul m.toMul) (1 ⊗ₜ .ofMul (adelicTateModule.map
        (IsMonHom.monoidHom g (geometricPointOver K)) n.toMul)) = rationalPairing hP' hT'
          (1 ⊗ₜ .ofMul (adelicTateModule.map (IsMonHom.monoidHom f (geometricPointOver K)) m.toMul))
            (1 ⊗ₜ .ofMul n.toMul)
      rw [rationalPairing_tmul_tmul, rationalPairing_tmul_tmul,
        tatePairing_transpose hP hT hP' hT' hfg]
  exact LinearMap.congr_fun₂ h x y

end ComplementaryLemmas.WeilPairing
