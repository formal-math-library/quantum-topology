import Canon.AlgebraicGeometry.Spectral.CotangentComplex
import Canon.AlgebraicGeometry.Spectral.CotangentComplex.Witnesses.NerveDerivations
import Canon.AlgebraicGeometry.Spectral.CotangentComplex.Witnesses.PointTangentBundle
import Canon.Lemmas.ComplementaryLemmas.CotangentComplex.Sequences
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Tests for cotangent complexes and good bimodules

* Rational modules: the unit ideal, the zero ideal, localisations, `ℤ/2` at `2`.
* Cotangent complexes of ordinary functors on rings: `Spec A` has the differentials `B ⊗_A Ω_A` at
  `A ⟶ B`; the functor of finite sequences of elements has none.
* Good bimodules: good ones are weakly good, `Λ` gives `Map_Λ(X, Y)`, and all bimodules are good
  over the zero ring.
-/

namespace CategoryTheory

open Limits

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [HasShift C ℤ]

/-- Every object is `R`-rational: completion at the unit ideal is zero.
Catalogue: ht-def-i-rational-module-or-complex. -/
theorem isIdealRational_top (M : C) : IsIdealRational (⊤ : Ideal R) M := by
  rintro N ⟨n, hn⟩ k f
  have h : 𝟙 N = 0 := by simpa using hn 1 (by rw [Ideal.top_pow]; trivial)
  rw [← Category.id_comp f, h, zero_comp]

/-- An object is `0`-rational iff it is zero: completion at the zero ideal is the identity.
Catalogue: ht-def-i-rational-module-or-complex. -/
theorem isIdealRational_bot_iff [∀ k : ℤ, (shiftFunctor C k).PreservesZeroMorphisms] (M : C) :
    IsIdealRational (⊥ : Ideal R) M ↔ IsZero M := by
  constructor
  · intro h
    have hM : IsAnnihilatedByIdealPow (⊥ : Ideal R) M := ⟨1, fun x hx => by
      rw [pow_one, Ideal.mem_bot] at hx
      rw [hx, zero_smul]⟩
    have e := Iso.inv_hom_id_app (shiftFunctorZero C ℤ) M
    rw [h M hM 0 ((shiftFunctorZero C ℤ).inv.app M), zero_comp] at e
    exact (IsZero.iff_id_eq_zero M).2 e.symm
  · intro hM N _ k f
    exact ((shiftFunctor C k).map_isZero hM).eq_of_tgt _ _

/-- If some `x ∈ I` acts invertibly on `M` (e.g. `M = M'[1/x]`), then `M` is `I`-rational.
Catalogue: ht-def-i-rational-module-or-complex. -/
theorem isIdealRational_of_isIso_smul [∀ k : ℤ, (shiftFunctor C k).Linear R] {I : Ideal R}
    {M : C} {x : R} (hx : x ∈ I) (h : IsIso (x • 𝟙 M)) : IsIdealRational I M := by
  rintro N ⟨n, hn⟩ k f
  have hk : IsIso (x • 𝟙 (M⟦k⟧)) := by
    rw [← Functor.map_id, ← Functor.map_smul]
    infer_instance
  have key : ∀ (m : ℕ) (g : N ⟶ M⟦k⟧), x ^ m • g = 0 → g = 0 := by
    intro m
    induction m with
    | zero => intro g hg; simpa using hg
    | succ m ih =>
      intro g hg
      have hxg : x • g = 0 := ih _ (by rw [smul_smul, ← pow_succ]; exact hg)
      rw [← cancel_mono (x • 𝟙 (M⟦k⟧)), zero_comp, Linear.comp_smul, Category.comp_id, hxg]
  apply key n f
  rw [← Category.id_comp f, ← Linear.smul_comp, hn _ (Ideal.pow_mem_pow hx n), zero_comp]

/-- A nonzero object annihilated by a power of `I` (e.g. `A/I`) is not `I`-rational.
Catalogue: ht-def-i-rational-module-or-complex. -/
theorem not_isIdealRational_of_isAnnihilatedByIdealPow {I : Ideal R} {M : C}
    (hM : IsAnnihilatedByIdealPow I M) (h0 : ¬ IsZero M) : ¬ IsIdealRational I M := by
  intro h
  have e := Iso.inv_hom_id_app (shiftFunctorZero C ℤ) M
  rw [h M hM 0 ((shiftFunctorZero C ℤ).inv.app M), zero_comp] at e
  exact h0 ((IsZero.iff_id_eq_zero M).2 e.symm)

end CategoryTheory

namespace IdealRationalExample

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

/-- The complex `ℤ/2` concentrated in degree `0`, an object of `D(ℤ)`. -/
noncomputable abbrev zmodTwo : DerivedCategory (ModuleCat.{0} ℤ) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))

/-- In `D(ℤ)`, `ℤ/2` is not `(2)`-rational: it is annihilated by `2` and nonzero (its
`2`-completion is itself).
Catalogue: ht-def-i-rational-module-or-complex. -/
theorem not_isIdealRational_zmodTwo :
    ¬ IsIdealRational (Ideal.span {(2 : ℤ)}) zmodTwo := by
  refine not_isIdealRational_of_isAnnihilatedByIdealPow ⟨1, fun x hx => ?_⟩ fun h => ?_
  · rw [pow_one, Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have h2 : (2 * c) • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq, ModuleCat.hom_zero, LinearMap.zero_apply]
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul,
        zero_mul]
    change (2 * c) • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ZMod 2))) = 0
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_smul, h2,
      CategoryTheory.Functor.map_zero]
  · have h1 := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
      (h.eq_of_src ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map
        (𝟙 (ModuleCat.of ℤ (ZMod 2)))) ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map 0))
    have h3 : (𝟙 (ModuleCat.of ℤ (ZMod 2)) : _ ⟶ _).hom (1 : ZMod 2) =
        (0 : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2)).hom 1 := by rw [h1]
    exact absurd h3 (by decide)

end IdealRationalExample

namespace ComplementaryLemmas.CotangentComplex

open CategoryTheory Opposite CommRingCat.ModulePair ElementArrows NerveDerivations InfinityCat
open TensorProduct

noncomputable section

variable {A B : CommRingCat.{0}} (η : A ⟶ B)

/-- The differentials `B ⊗_A Ω_A` of `Spec A` at the point `η : A ⟶ B`. -/
def differentials : ModuleCat.{0} B :=
  letI := η.hom.toAlgebra
  ModuleCat.of B (B ⊗[A] KaehlerDifferential ℤ A)

/-- The differential `da = 1 ⊗ da`. -/
def differential (a : A) : differentials η :=
  letI := η.hom.toAlgebra
  (1 : B) ⊗ₜ[A] KaehlerDifferential.D ℤ A a

/-- `d(a + b) = da + db`. -/
theorem differential_add (a b : A) :
    differential η (a + b) = differential η a + differential η b := by
  let _ := η.hom.toAlgebra
  exact (congrArg _ (map_add _ a b)).trans (TensorProduct.tmul_add _ _ _)

/-- `d(ab) = a db + b da`. -/
theorem differential_mul (a b : A) :
    differential η (a * b) = η.hom a • differential η b + η.hom b • differential η a := by
  let _ := η.hom.toAlgebra
  refine (congrArg _ ((KaehlerDifferential.D ℤ A).leibniz a b)).trans
    ((TensorProduct.tmul_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · exact (TensorProduct.tmul_smul _ _ _).trans (algebraMap_smul B a _).symm
  · exact (TensorProduct.tmul_smul _ _ _).trans (algebraMap_smul B b _).symm

/-- `d0 = 0`. -/
theorem differential_zero : differential η 0 = 0 := by
  simpa using differential_add η 0 0

/-- `d1 = 0`. -/
theorem differential_one : differential η 1 = 0 := by
  simpa using differential_mul η 1 1

/-- The universal derivation `a ↦ (η(a), da)`. -/
def universalDerivation : A ⟶ sqZeroExt ⟨B, differentials η⟩ :=
  letI := TrivSqZeroExt.commRingOfModuleCat (differentials η)
  CommRingCat.ofHom (show A →+* TrivSqZeroExt B (differentials η) from
    { toFun a := (η.hom a, differential η a)
      map_one' := TrivSqZeroExt.ext (map_one η.hom) (differential_one η)
      map_mul' a b := TrivSqZeroExt.ext (map_mul η.hom a b) (differential_mul η a b)
      map_zero' := TrivSqZeroExt.ext (map_zero η.hom) (differential_zero η)
      map_add' a b := TrivSqZeroExt.ext (map_add η.hom a b) (differential_add η a b) })

/-- Every derivation of `A` with values in a `B`-module comes from one map on `B ⊗_A Ω_A`. -/
theorem existsUnique_linear {N : Type} [AddCommGroup N] [Module B N] (D : A → N)
    (ha : ∀ a b, D (a + b) = D a + D b) (hm : ∀ a b, D (a * b) = η.hom a • D b + η.hom b • D a) :
    ∃! f : differentials η →ₗ[B] N, ∀ a, f (differential η a) = D a := by
  let _ := η.hom.toAlgebra
  let _ : Module A N := Module.compHom N η.hom
  have : IsScalarTower A B N := ⟨fun a b n => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let d : Derivation ℤ A N := Derivation.mk' (AddMonoidHom.mk' D ha).toIntLinearMap hm
  have hd {l : KaehlerDifferential ℤ A →ₗ[A] N} (a : A) :
      LinearMap.liftBaseChange B l (differential η a) = l (KaehlerDifferential.D ℤ A a) :=
    (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul B _)
  refine ⟨LinearMap.liftBaseChange B d.liftKaehlerDifferential, fun a => (hd a).trans
    (d.liftKaehlerDifferential_comp_D a), fun f hf => ?_⟩
  obtain ⟨l, rfl⟩ := (LinearMap.liftBaseChangeEquiv B).surjective f
  refine congrArg (LinearMap.liftBaseChange B) (Derivation.liftKaehlerDifferential_unique _ _
    (Derivation.ext fun a => ?_))
  exact ((hd a).symm.trans (hf a)).trans (d.liftKaehlerDifferential_comp_D a).symm

/-- The functor `Spec A`, `B ↦ Hom(A, B)`, has a cotangent complex, which at `η : A ⟶ B` is
`B ⊗_A Ω_A`. -/
theorem hasConnectiveCotangentComplex_coyoneda (A : CommRingCat.{0}) : HasConnectiveCotangentComplex
    (transformationArrow sqZeroExtFst.{0})
    (nerveMap (CategoryOfElements.π (coyoneda.obj (op A)))) := by
  refine hasConnectiveCotangentComplex fun ⟨B, (η : A ⟶ B)⟩ => ⟨⟨⟨B, differentials η⟩,
    universalDerivation η⟩, rfl, ?_⟩
  intro ⟨Y, (z : A ⟶ sqZeroExt Y)⟩ ⟨(g : B ⟶ Y.base), hg⟩
  let ζ (a : A) : TrivSqZeroExt Y.base (fiberModule Y) := z.hom a
  have hz (a : A) : g.hom (η.hom a) = (ζ a).fst := congrArg (fun f : A ⟶ Y.base => f.hom a) hg
  obtain ⟨f, hf, hu⟩ := existsUnique_linear η
    (N := (ModuleCat.restrictScalars g.hom).obj (fiberModule Y)) (fun a => (ζ a).snd)
    (fun a b => congrArg TrivSqZeroExt.snd (map_add z.hom a b)) (fun a b => by
      refine (congrArg TrivSqZeroExt.snd (map_mul z.hom a b)).trans ?_
      change (ζ a).fst • (ζ b).snd + (ζ b).fst • (ζ a).snd =
        g.hom (η.hom a) • (ζ b).snd + g.hom (η.hom b) • (ζ a).snd
      rw [hz, hz])
  let k : differentials η ⟶ (ModuleCat.restrictScalars g.hom).obj (fiberModule Y) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g.hom).obj (fiberModule Y)) f
  refine ⟨⟨⟨g, k⟩, CommRingCat.hom_ext (RingHom.ext fun a =>
    TrivSqZeroExt.ext (hz a) (hf a))⟩, Subtype.ext rfl, ?_⟩
  rintro ⟨⟨(g' : B ⟶ Y.base), (f' : differentials η ⟶
    (ModuleCat.restrictScalars g'.hom).obj (fiberModule Y))⟩, hf'⟩ hφ'
  obtain rfl : g' = g := congrArg Subtype.val hφ'
  have h : f' = k := ModuleCat.hom_ext (hu _ fun a => congrArg (fun k : A ⟶ sqZeroExt Y =>
    TrivSqZeroExt.snd (show TrivSqZeroExt Y.base (fiberModule Y) from k.hom a)) hf')
  subst h
  rfl

/-- The functor of finite sequences has no cotangent complex: its derivations at `0` with values in
`N` are the finite sequences in `N`, and none of them is universal, since the module `N = ℤ` has
sequences of every length. -/
theorem not_hasConnectiveCotangentComplex_sequences : ¬ HasConnectiveCotangentComplex
    (transformationArrow sqZeroExtFst.{0}) (nerveMap (CategoryOfElements.π sequences)) := by
  intro h
  let Z : CommRingCat.{0} := CommRingCat.of ℤ
  let o : sequences.obj Z := (0 : ℕ →₀ Z)
  obtain ⟨d, hd, hu⟩ := h.exists_isUniversalDerivation (nerveEquiv.symm (sequences.elementsMk Z o))
  obtain ⟨s, rfl⟩ := ((isIso_iff_bijective _).1 (inferInstance :
      IsIso ((ofElements sqZeroExtFst sequences).app _))).2 d
  obtain ⟨⟨⟨B, L⟩, u⟩, rfl⟩ := nerveEquiv.symm.surjective s
  replace hd := nerveEquiv.symm.injective ((point_derivation _).symm.trans hd)
  replace hu := isUniversalDerivation_iff.1 hu
  obtain rfl : B = Z := congrArg Sigma.fst hd
  change ℕ →₀ TrivSqZeroExt Z (fiberModule ⟨Z, L⟩) at u
  have h₀ : Finsupp.mapRange TrivSqZeroExt.fst TrivSqZeroExt.fst_zero u = 0 :=
    eq_of_heq (Sigma.mk.inj hd).2
  obtain ⟨k, hk⟩ := u.support.exists_notMem
  let N : ModuleCat.{0} Z := ModuleCat.of Z Z
  let v : ℕ →₀ TrivSqZeroExt Z (fiberModule ⟨Z, N⟩) := Finsupp.single k (0, (1 : Z))
  have hv : Finsupp.mapRange TrivSqZeroExt.fst TrivSqZeroExt.fst_zero v = 0 :=
    (Finsupp.mapRange_single (hf := TrivSqZeroExt.fst_zero)).trans (Finsupp.single_zero k)
  obtain ⟨φ, -, -⟩ := hu ⟨⟨Z, N⟩, v⟩ (congrArg (Sigma.mk Z) (h₀.trans hv.symm))
  have hφ : (sqZeroExtFunctor.map φ.1).hom (u k) = v k :=
    congrArg (fun w : ℕ →₀ TrivSqZeroExt Z (fiberModule ⟨Z, N⟩) => w k) φ.2
  rw [Finsupp.notMem_support_iff.1 hk] at hφ
  have hk : v k = (0, (1 : Z)) := Finsupp.single_eq_same
  exact zero_ne_one (α := ℤ) (congrArg TrivSqZeroExt.snd
    ((map_zero (sqZeroExtFunctor.map φ.1).hom).symm.trans (hφ.trans hk)))

end

end ComplementaryLemmas.CotangentComplex

namespace AlgebraicGeometry.Spectral.BimoduleContext

open CategoryTheory Simplicial

universe w u

variable (K : BimoduleContext.{w, u}) (X Y : K.algebras ⟶ K.modules)

/-- A good bimodule is weakly good.
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
theorem IsGood.isWeaklyGood {M : K.Bimodule} (h : K.IsGood X Y M) : K.IsWeaklyGood X Y M :=
  h.1

/-- For the bimodule `Λ`, whose functor is the identity, `Z_Λ = Map_Λ(X, Y)`.
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
theorem isWeaklyGood_id_iff (h : SSet.PreservesSmallColimits.{w} (𝟙 K.modules)) :
    K.IsWeaklyGood X Y ⟨𝟙 _, h⟩ ↔ ComplementaryLemmas.CotangentComplex.HasConnectiveCotangentComplex
      K.squareZero (SSet.relativeMappingSpace.proj X Y) := by
  unfold IsWeaklyGood
  rw [mappingProj, Category.comp_id]

/-- Weak goodness depends on `M` only through `M ⊗_Λ X`.
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
theorem isWeaklyGood_congr {M M' : K.Bimodule} (h : X ≫ M.1 = X ≫ M'.1) :
    K.IsWeaklyGood X Y M ↔ K.IsWeaklyGood X Y M' := by
  unfold IsWeaklyGood
  rw [mappingProj, h]

/-- Over the zero ring and for `Λ = 0` every bimodule is good.
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
theorem isGood_zeroRing (h : SSet.IsPresentable.{w} (Δ[0] : SSet.{u}))
    (F G : (Δ[0] : SSet.{u}) ⟶ Δ[0])
    (M : (ComplementaryLemmas.PointTangentBundle.zeroRing.{w} Δ[0] h).Bimodule) :
    (ComplementaryLemmas.PointTangentBundle.zeroRing.{w} Δ[0] h).IsGood F G M :=
  ComplementaryLemmas.PointTangentBundle.isGood_zeroRing h F G M

end AlgebraicGeometry.Spectral.BimoduleContext
