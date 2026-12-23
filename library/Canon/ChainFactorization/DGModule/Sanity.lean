/-
Tests and examples for modules over dg symmetric monoidal categories.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.ChainFactorization.DGModule
import Canon.Lemmas.CategoryTheory.Linear.KoszulDG
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarFlat
import Canon.Lemmas.ChainFactorization.DerivedExtension.Universality
import Canon.Lemmas.ChainFactorization.HomologySplit
import Canon.Lemmas.ChainFactorization.OnePointModules
import Canon.Models.ChainFactorization.OddLineTheory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Modules over dg symmetric monoidal categories: tests

The examples live over the Koszul category of an element `c` of a commutative ring, with one
object whose endomorphisms are `R[ε]`, `|ε| = 1`, `dε = c`: its regular module, and, for `c = 0`,
the modules on which `ε` acts by zero.
-/

namespace ChainFactorization.DGModuleSanity

universe w v v' u u₁ u₂ v₁ v₂ v₃

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

noncomputable section

section Generalities

variable {R : Type w} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'}
  [AddCommGroup N] [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}

/-- The identity is a quasi-isomorphism. -/
theorem isHomologyIso_id : IsHomologyIso dM dM LinearMap.id :=
  ⟨rfl, fun _ _ h => h, fun z hz => ⟨z, hz, 0, by simp⟩⟩

/-- An isomorphism of complexes is a quasi-isomorphism. -/
theorem isHomologyIso_of_linearEquiv (e : M ≃ₗ[R] N) (h : ∀ x, e (dM x) = dN (e x)) :
    IsHomologyIso dM dN e.toLinearMap := by
  refine ⟨LinearMap.ext h, fun x _ hx => ?_, fun z hz => ⟨e.symm z, ?_, 0, by simp⟩⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨e.symm y, e.injective (by rw [h, e.apply_symm_apply]; exact hy)⟩
  · exact e.injective (by rw [h, e.apply_symm_apply, hz, map_zero])

/-- **A quasi-isomorphism is a chain map**: on the acyclic complex `ℚ → ℚ` a map is none if it
doubles one of the two terms only. -/
theorem not_isHomologyIso_double :
    ¬ IsHomologyIso (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
      (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) (((2 : ℚ) • LinearMap.id).prodMap .id) := by
  intro h
  have := congrArg Prod.fst (LinearMap.congr_fun h.1 (0, 1))
  norm_num at this

/-- Without differentials the quasi-isomorphisms are the bijections. -/
theorem isHomologyIso_zero_iff (f : M →ₗ[R] N) :
    IsHomologyIso (0 : M →ₗ[R] M) (0 : N →ₗ[R] N) f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨-, hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun z => ?_⟩
    · obtain ⟨y, hy⟩ := hi x rfl ⟨0, by simp [hx]⟩
      exact hy.symm.trans rfl
    · obtain ⟨x, -, y, hy⟩ := hs z rfl
      exact ⟨x, (sub_eq_zero.1 hy.symm).symm⟩
  · rintro ⟨hi, hs⟩
    refine ⟨by simp, fun x _ hx => ?_, fun z _ => ?_⟩
    · obtain ⟨y, hy⟩ := hx
      exact ⟨0, (hi (by simpa using hy)).trans rfl⟩
    · obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, rfl, 0, by simp⟩

/-- For a chain map, being a quasi-isomorphism is bijectivity of the induced map of the quotients
of cycles by boundaries. -/
theorem isHomologyIso_iff_bijective {f : M →ₗ[R] N}
    (hf : f ∘ₗ dM = dN ∘ₗ f) :
    IsHomologyIso dM dN f ↔
      ∃ F : (LinearMap.ker dM ⧸ (LinearMap.range dM).comap (LinearMap.ker dM).subtype) →ₗ[R]
          (LinearMap.ker dN ⧸ (LinearMap.range dN).comap (LinearMap.ker dN).subtype),
        Function.Bijective F ∧
          ∀ (x : LinearMap.ker dM) (y : LinearMap.ker dN), (y : N) = f x →
            F (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  have hk : ∀ x : LinearMap.ker dM, f x ∈ LinearMap.ker dN := fun x => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← hf, LinearMap.comp_apply,
      LinearMap.mem_ker.1 x.2, map_zero]
  let g : LinearMap.ker dM →ₗ[R] LinearMap.ker dN :=
    (f ∘ₗ (LinearMap.ker dM).subtype).codRestrict _ hk
  have hg : (LinearMap.range dM).comap (LinearMap.ker dM).subtype ≤
      ((LinearMap.range dN).comap (LinearMap.ker dN).subtype).comap g := by
    rintro x ⟨y, hy⟩
    exact ⟨f y, by rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, hy]; rfl⟩
  let bM := (LinearMap.range dM).comap (LinearMap.ker dM).subtype
  let bN := (LinearMap.range dN).comap (LinearMap.ker dN).subtype
  let F := Submodule.mapQ bM bN g hg
  constructor
  · rintro ⟨-, hi, hs⟩
    refine ⟨F, ⟨(injective_iff_map_eq_zero F).2 fun q => ?_, fun q => ?_⟩, fun x y hy => ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      intro h
      exact (Submodule.Quotient.mk_eq_zero bM).2
        (hi x (LinearMap.mem_ker.1 x.2) ((Submodule.Quotient.mk_eq_zero bN (x := g x)).1 h))
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, hx, h⟩ := hs z (LinearMap.mem_ker.1 z.2)
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩,
        ((Submodule.Quotient.eq bN (x := z) (y := g ⟨x, hx⟩)).2 h).symm⟩
    · exact congrArg Submodule.Quotient.mk (Subtype.ext hy.symm)
  · rintro ⟨G, ⟨hi, hs⟩, hG⟩
    refine ⟨hf, fun x hx h => ?_, fun z hz => ?_⟩
    · have : G (Submodule.Quotient.mk ⟨x, hx⟩) = G 0 := by
        rw [hG ⟨x, hx⟩ (g ⟨x, hx⟩) rfl, map_zero]
        exact (Submodule.Quotient.mk_eq_zero bN).2 h
      exact (Submodule.Quotient.mk_eq_zero bM (x := ⟨x, hx⟩)).1 (hi this)
    · obtain ⟨q, hq⟩ := hs (Submodule.Quotient.mk ⟨z, hz⟩)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [hG x (g x) rfl] at hq
      exact ⟨x, LinearMap.mem_ker.1 x.2,
        (Submodule.Quotient.eq bN (x := ⟨z, hz⟩) (y := g x)).1 hq.symm⟩

/-- A map of complexes is a quasi-isomorphism exactly when it gives one of Mathlib's from the short
complex `M ⟶ M ⟶ M` of the differential of `M` to that of `N`. -/
theorem isHomologyIso_iff_quasiIso {N : Type v} [AddCommGroup N] [Module R N]
    {dN : N →ₗ[R] N} (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) {f : M →ₗ[R] N}
    (hf : f ∘ₗ dM = dN ∘ₗ f) :
    IsHomologyIso dM dN f ↔ ShortComplex.QuasiIso
      (ShortComplex.Hom.mk (S₁ := ModuleCat.shortComplexOfCompEqZero dM dM hM)
        (S₂ := ModuleCat.shortComplexOfCompEqZero dN dN hN) (ModuleCat.ofHom f)
        (ModuleCat.ofHom f) (ModuleCat.ofHom f) (ModuleCat.hom_ext hf.symm)
        (ModuleCat.hom_ext hf.symm)) := by
  let S₁ := ModuleCat.shortComplexOfCompEqZero dM dM hM
  let S₂ := ModuleCat.shortComplexOfCompEqZero dN dN hN
  let γ : ShortComplex.LeftHomologyMapData (ShortComplex.Hom.mk (S₁ := S₁) (S₂ := S₂)
      (ModuleCat.ofHom f) (ModuleCat.ofHom f) (ModuleCat.ofHom f) (ModuleCat.hom_ext hf.symm)
        (ModuleCat.hom_ext hf.symm)) S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData :=
    default
  let g : LinearMap.ker dM → LinearMap.ker dN := γ.φK.hom
  let F : (LinearMap.ker dM ⧸ LinearMap.range S₁.moduleCatToCycles) →ₗ[R]
    (LinearMap.ker dN ⧸ LinearMap.range S₂.moduleCatToCycles) := γ.φH.hom
  have hK : ∀ x, (g x : N) = f x := fun x => congrArg (fun g => g.hom x) γ.commi
  have hH : ∀ x, F (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) := fun x =>
    congrArg (fun g => g.hom x) γ.commπ
  have h₁ : ∀ x : LinearMap.ker dM, (Submodule.Quotient.mk x :
      LinearMap.ker dM ⧸ LinearMap.range S₁.moduleCatToCycles) = 0 ↔
      (x : M) ∈ LinearMap.range dM := fun x => (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have h₂ : ∀ x : LinearMap.ker dN, (Submodule.Quotient.mk x :
      LinearMap.ker dN ⧸ LinearMap.range S₂.moduleCatToCycles) = 0 ↔
      (x : N) ∈ LinearMap.range dN := fun x => (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have h₃ : ∀ z x, F (Submodule.Quotient.mk x) = Submodule.Quotient.mk z ↔
      (z : N) - f x ∈ LinearMap.range dN := fun z x => by
    rw [eq_comm, ← sub_eq_zero, hH, ← Submodule.Quotient.mk_sub, h₂, ← hK]
    rfl
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  change _ ↔ Function.Bijective F
  constructor
  · rintro ⟨-, hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero F).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [hH, h₂, hK] at hq
      exact (h₁ x).2 (hi x x.2 hq)
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, hx, h⟩ := hs z z.2
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, (h₃ z ⟨x, hx⟩).2 h⟩
  · rintro ⟨hi, hs⟩
    refine ⟨hf, fun x hx h => ?_, fun z hz => ?_⟩
    · refine (h₁ ⟨x, hx⟩).1 (hi ?_)
      rw [map_zero, hH, h₂, hK]
      exact h
    · obtain ⟨q, hq⟩ := hs (Submodule.Quotient.mk ⟨z, hz⟩)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨x, x.2, (h₃ ⟨z, hz⟩ x).1 hq⟩

variable {ι : Type u} {κ : Type u₂} (F : ComplexFamily.{w, v₃} R ι)
  (G : ComplexFamily.{w, v₃} R κ)

/-- The differential of a tensor product squares to zero. -/
theorem tensorD_tensorD (a : ι) (b : κ) (z : F.obj a ⊗[R] G.obj b) :
    tensorD F G a b (tensorD F G a b z) = 0 := by
  let := F.decomposition a
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp [hz, hz']
  | tmul x y =>
    induction x using DirectSum.Decomposition.inductionOn (ℳ := F.deg a) with
    | zero => simp
    | add x x' hx hx' => simp [TensorProduct.add_tmul, hx, hx']
    | @homogeneous n g =>
      obtain ⟨g, hg⟩ := g
      simp only [tensorD_tmul F G hg, Units.smul_def, map_add, map_zsmul,
        tensorD_tmul F G (F.d_mem hg), F.d_d, G.d_d, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, smul_zero, add_zero, Int.negOnePow_sub, Int.negOnePow_one,
        Units.val_neg, mul_neg, mul_one, neg_smul]
      abel

/-- The `n`th homology is Mathlib's homology of the part in degrees `n + 1`, `n` and below. -/
theorem homology_iso_shortComplex (a : ι) (n : ℤ) :
    Nonempty (homology F a n ≅ (ShortComplex.moduleCatMk
      (((F.d a).comp (F.deg a (n + 1)).subtype).codRestrict (F.deg a n)
        fun x => by simpa using F.d_mem x.2)
      ((F.d a).comp (F.deg a n).subtype)
      (LinearMap.ext fun x => F.d_d x.1)).homology) := by
  set S := ShortComplex.moduleCatMk
      (((F.d a).comp (F.deg a (n + 1)).subtype).codRestrict (F.deg a n)
        fun x => by simpa using F.d_mem x.2)
      ((F.d a).comp (F.deg a n).subtype)
      (LinearMap.ext fun x => F.d_d x.1) with hS
  let e : cycles F a n ≃ₗ[R] LinearMap.ker S.g.hom :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨(Submodule.Quotient.equiv _ _ e ?_).toModuleIso ≪≫ S.moduleCatHomologyIso.symm⟩
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    exact ⟨⟨z, hz⟩, Subtype.ext (Subtype.ext hzx)⟩
  · rintro ⟨⟨z, hz⟩, rfl⟩
    exact ⟨e.symm _, ⟨z, hz, rfl⟩, e.apply_symm_apply _⟩

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]

/-- The pairing of every module commutes with the differentials, so that being h-split asks only
for bijectivity on homology. -/
theorem μ_comp_tensorD (E : LeftModule.{w, v₁, u₁, v₃} R A) (a a' : A) :
    E.μ a a' ∘ₗ tensorD E.toComplexFamily E.toComplexFamily a a' =
      E.d (tensorObj a a') ∘ₗ E.μ a a' := by
  let := E.decomposition a
  refine TensorProduct.ext' fun x y => ?_
  induction x using DirectSum.Decomposition.inductionOn (ℳ := E.deg a) with
  | zero => simp
  | add x x' hx hx' =>
    simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hx hx' ⊢
    rw [hx, hx']
  | @homogeneous n g =>
    obtain ⟨g, hg⟩ := g
    simp only [LinearMap.comp_apply, tensorD_tmul _ _ hg, Units.smul_def, map_add, map_zsmul,
      E.d_μ y hg]

/-- Identities are quasi-isomorphisms of modules. -/
theorem quasiIso_id (E : LeftModule.{w, v₁, u₁, v₃} R A) : quasiIso (𝟙 E) :=
  fun _ => isHomologyIso_id

/-- Quasi-isomorphisms of modules compose. -/
theorem quasiIso_comp {E E' E'' : LeftModule.{w, v₁, u₁, v₃} R A} {φ : E ⟶ E'} {ψ : E' ⟶ E''}
    (hφ : quasiIso φ) (hψ : quasiIso ψ) : quasiIso (φ ≫ ψ) :=
  fun a => (hφ a).comp (hψ a)

/-- Restriction along the identity functor gives the same complexes, actions and pairings. -/
theorem restrict_id_obj (E : LeftModule.{w, v₁, u₁, v₃} R A) (a a' : A) (φ : a ⟶ a')
    (x : E.obj a) (z : E.obj a ⊗[R] E.obj a') :
    ((restrict (DGSymmetricMonoidalFunctor.id R A)).obj E).act φ x = E.act φ x ∧
      ((restrict (DGSymmetricMonoidalFunctor.id R A)).obj E).d a x = E.d a x ∧
      ((restrict (DGSymmetricMonoidalFunctor.id R A)).obj E).μ a a' z = E.μ a a' z :=
  ⟨rfl, rfl, E.act_id _⟩

/-- The identity, as a map from a module to its restriction along the identity functor. -/
def toRestrictId (E : LeftModule.{w, v₁, u₁, v₃} R A) :
    E ⟶ (restrict (DGSymmetricMonoidalFunctor.id R A)).obj E :=
  { app := fun _ => LinearMap.id
    app_mem := fun h => h
    d_app := fun _ => rfl
    app_act := fun _ _ => rfl
    app_μ := fun _ _ => (E.act_id _).symm }

/-- A module is its own push-forward along the identity functor. -/
theorem isPushforward_id (E : LeftModule.{w, v₁, u₁, v₃} R A) :
    IsPushforward (DGSymmetricMonoidalFunctor.id R A) E (toRestrictId E) := by
  intro E'
  refine ⟨fun g g' h => LeftModule.Hom.ext (funext fun a =>
    congrArg (fun k : E ⟶ (restrict (DGSymmetricMonoidalFunctor.id R A)).obj E' => k.app a) h),
    fun h => ⟨?_, ?_⟩⟩
  · exact
      { app := fun a => h.app a
        app_mem := fun m => h.app_mem m
        d_app := fun x => h.d_app x
        app_act := fun φ x => h.app_act φ x
        app_μ := fun x y => (h.app_μ x y).trans (E'.act_id _) }
  · exact LeftModule.Hom.ext rfl

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B] (f : DGSymmetricMonoidalFunctor R A B)

/-- Restriction along a functor has the values at the images, morphisms acting through it. -/
theorem restrict_obj_values (E : LeftModule.{w, v₂, u₂, v₃} R B) (a a' : A) (φ : a ⟶ a')
    (x : E.obj (f.obj a)) :
    ((restrict f).obj E).obj a = E.obj (f.obj a) ∧
      ((restrict f).obj E).act φ x = E.act (f.map φ) x :=
  ⟨rfl, rfl⟩

/-- A push-forward is unique up to an isomorphism under the module. -/
theorem isPushforward_unique {N : LeftModule.{w, v₁, u₁, v₃} R A}
    {E E' : LeftModule.{w, v₂, u₂, v₃} R B} {η : N ⟶ (restrict f).obj E}
    {η' : N ⟶ (restrict f).obj E'} (h : IsPushforward f E η) (h' : IsPushforward f E' η') :
    ∃ e : E ≅ E', η ≫ (restrict f).map e.hom = η' := by
  obtain ⟨g, hg : η ≫ (restrict f).map g = η'⟩ := (h E').2 η'
  obtain ⟨g', hg' : η' ≫ (restrict f).map g' = η⟩ := (h' E).2 η
  refine ⟨⟨g, g', (h E).1 ?_, (h' E').1 ?_⟩, hg⟩
  · show η ≫ (restrict f).map (g ≫ g') = η ≫ (restrict f).map (𝟙 E)
    rw [Functor.map_comp, ← Category.assoc, hg, hg', CategoryTheory.Functor.map_id, Category.comp_id]
  · show η' ≫ (restrict f).map (g' ≫ g) = η' ≫ (restrict f).map (𝟙 E')
    rw [Functor.map_comp, ← Category.assoc, hg', hg, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The push-forwards of a module are the universal arrows from it to restriction. -/
theorem isPushforward_iff_isUniversal {N : LeftModule.{w, v₁, u₁, v₃} R A}
    (E : LeftModule.{w, v₂, u₂, v₃} R B) (η : N ⟶ (restrict f).obj E) :
    IsPushforward f E η ↔ Nonempty (StructuredArrow.mk η).IsUniversal := by
  constructor
  · intro h
    exact ⟨Limits.IsInitial.ofUniqueHom
      (fun X => StructuredArrow.homMk ((h X.right).2 X.hom).choose ((h X.right).2 X.hom).choose_spec)
      fun X m => StructuredArrow.hom_ext _ _ ((h X.right).1
        ((StructuredArrow.w m).trans ((h X.right).2 X.hom).choose_spec.symm))⟩
  · rintro ⟨h⟩ E'
    exact ⟨fun g g' hg => h.hom_ext hg, fun k => ⟨h.desc (StructuredArrow.mk k), h.fac _⟩⟩

end Generalities

section Field

variable {R : Type w} [Field R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- Over a field a module is h-split exactly when its homology is split: the maps
`H (M a) ⊗ H (M a') → H (M (a ⊗ a'))` of the pairings are bijective. -/
theorem isHSplit_iff_homology_split (E : LeftModule.{w, v₁, u₁, v₃} R A) :
    IsHSplit E ↔ ∀ a a' : A, ∃ Φ : totalHomology (E.d a) ⊗[R] totalHomology (E.d a') →ₗ[R]
        totalHomology (E.d (tensorObj a a')),
      Function.Bijective Φ ∧ ∀ (x : LinearMap.ker (E.d a)) (y : LinearMap.ker (E.d a'))
        (z : LinearMap.ker (E.d (tensorObj a a'))),
        (z : E.obj (tensorObj a a')) = E.μ a a' ((x : E.obj a) ⊗ₜ (y : E.obj a')) →
          Φ (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y) = Submodule.Quotient.mk z := by
  refine forall₂_congr fun a a' => ?_
  obtain ⟨i, i', hi, hi', hci, hci', hK⟩ :=
    exists_kunneth E.toComplexFamily E.toComplexFamily a a'
  let F := E.μ a a' ∘ₗ TensorProduct.map i i'
  have hμ : ∀ t, E.μ a a' (tensorD E.toComplexFamily E.toComplexFamily a a' t) =
      E.d (tensorObj a a') (E.μ a a' t) := LinearMap.congr_fun (μ_comp_tensorD E a a')
  have hF : ∀ t, F t ∈ LinearMap.ker (E.d (tensorObj a a')) := fun t => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hμ,
      show tensorD E.toComplexFamily E.toComplexFamily a a' (TensorProduct.map i i' t) = 0 from
        (LinearMap.congr_fun hK.1 t).symm.trans (map_zero (TensorProduct.map i i')), map_zero]
  let B := (LinearMap.range (E.d (tensorObj a a'))).comap
    (LinearMap.ker (E.d (tensorObj a a'))).subtype
  let Φ := B.mkQ ∘ₗ F.codRestrict _ hF
  have hΦ : ∀ (x : LinearMap.ker (E.d a)) (y : LinearMap.ker (E.d a'))
      (z : LinearMap.ker (E.d (tensorObj a a'))),
      (z : E.obj (tensorObj a a')) = E.μ a a' ((x : E.obj a) ⊗ₜ (y : E.obj a')) →
        Φ (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y) = Submodule.Quotient.mk z := by
    intro x y z hz
    obtain ⟨u, hu⟩ := hi x
    obtain ⟨v, hv⟩ := hi' y
    refine (Submodule.Quotient.eq B).2 ?_
    refine ⟨-E.μ a a' (u ⊗ₜ (y : E.obj a') + degreeSign E.toComplexFamily a
      (i (Submodule.Quotient.mk x)) ⊗ₜ v), ?_⟩
    rw [map_neg, ← hμ, map_add]
    simp only [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mem_ker.1 y.2, TensorProduct.tmul_zero, add_zero, degreeSign_degreeSign,
      show E.d a (degreeSign E.toComplexFamily a (i (Submodule.Quotient.mk x))) = 0 from
        neg_eq_zero.1 (by rw [← degreeSign_d, hci, map_zero]), TensorProduct.zero_tmul, zero_add]
    show _ = E.μ a a' (i _ ⊗ₜ i' _) - (z : E.obj (tensorObj a a'))
    rw [hz, ← hu, ← hv, ← map_sub, ← map_neg]
    congr 1
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  have hiff : IsHomologyIso 0 (E.d (tensorObj a a')) F ↔ Function.Bijective Φ := by
    constructor
    · rintro ⟨-, hin, hsur⟩
      refine ⟨(injective_iff_map_eq_zero Φ).2 fun t ht => ?_, fun q => ?_⟩
      · obtain ⟨r, hr⟩ := hin t rfl ((Submodule.Quotient.mk_eq_zero B).1 ht)
        exact hr.symm.trans rfl
      · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨t, -, h⟩ := hsur z (LinearMap.mem_ker.1 z.2)
        exact ⟨t, ((Submodule.Quotient.eq B (x := z)
          (y := F.codRestrict _ hF t)).2 h).symm⟩
    · intro hb
      refine ⟨LinearMap.ext fun t => (map_zero F).trans (LinearMap.mem_ker.1 (hF t)).symm,
        fun t _ ht => ⟨0, ?_⟩, fun z hz => ?_⟩
      · rw [LinearMap.zero_apply]
        exact hb.1 ((map_zero Φ).trans ((Submodule.Quotient.mk_eq_zero B
          (x := F.codRestrict _ hF t)).2 ht).symm)
      · obtain ⟨t, ht⟩ := hb.2 (Submodule.Quotient.mk ⟨z, hz⟩)
        exact ⟨t, rfl, (Submodule.Quotient.eq B (x := (⟨z, hz⟩ : LinearMap.ker _))
          (y := F.codRestrict _ hF t)).1 ht.symm⟩
  constructor
  · intro h
    exact ⟨Φ, hiff.1 (hK.comp h), hΦ⟩
  · rintro ⟨Ψ, hb, hΨ⟩
    refine IsHomologyIso.of_comp_right (μ_comp_tensorD E a a') hK (hiff.2 ?_)
    have e : Φ = Ψ := TensorProduct.ext' fun p q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ p
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hz : E.μ a a' ((x : E.obj a) ⊗ₜ (y : E.obj a')) ∈
          LinearMap.ker (E.d (tensorObj a a')) := by
        rw [LinearMap.mem_ker, ← hμ]
        simp [tensorD, LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 y.2]
      exact (hΦ x y ⟨_, hz⟩ rfl).trans (hΨ x y ⟨_, hz⟩ rfl).symm
    rwa [e]

end Field

section Coend

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- A right module, without its pairing, is a contravariant dg functor. -/
def ofRightModule (P : RightModule.{w, v₁, u₁, v₃} R A) :
    ContravariantFunctor.{w, u₁, v₁, v₃} R A where
  toComplexFamily := P.toComplexFamily
  act := P.act
  act_mem := P.act_mem
  d_act := P.d_act
  act_id := P.act_id
  act_comp := P.act_comp

/-- The contravariant hom functor into `b`. -/
def homInto (b : A) : ContravariantFunctor.{w, u₁, v₁, v₁} R A where
  obj a := ModuleCat.of R (a ⟶ b)
  deg a := homDeg a b
  decomposition a := ChainDGCategory.decomposition a b
  d a := ChainDGCategory.d a b
  d_mem h := ChainDGCategory.d_mem h
  d_d x := ChainDGCategory.d_d x
  act {a a'} := Linear.comp (S := R) a a' b
  act_mem hφ hx := comp_mem hφ hx
  d_act φ := fun hx => d_comp φ hx
  act_id x := Category.id_comp x
  act_comp φ ψ x := Category.assoc φ ψ x

/-- A flat module is flat in the sense of right modules: tensoring with it takes a
quasi-isomorphism of right modules to a quasi-isomorphism. -/
theorem isFlat_rightModule {N : LeftModule.{w, v₁, u₁, v₃} R A} (hN : IsFlat N)
    {P Q : RightModule.{w, v₁, u₁, v₃} R A} (φ : RightModule.Hom P Q)
    (h : ∀ a, IsHomologyIso (P.d a) (Q.d a) (φ.app a)) :
    IsHomologyIso (coendD (ofRightModule P) N) (coendD (ofRightModule Q) N)
      (coendMap N (P := ofRightModule P) (Q := ofRightModule Q)
        { app := φ.app, app_mem := φ.app_mem, d_app := φ.d_app, app_act := φ.app_act }) :=
  hN _ _ _ h

/-- The pairing is a datum of its own: every contravariant dg functor is that of a right module,
for instance with the zero pairing. -/
theorem exists_ofRightModule_eq (P : ContravariantFunctor.{w, u₁, v₁, v₃} R A) :
    ∃ M : RightModule.{w, v₁, u₁, v₃} R A, ofRightModule M = P :=
  ⟨{ P with
      μ := fun _ _ => 0
      μ_mem := fun _ _ => zero_mem _
      d_μ := fun _ _ => by simp
      μ_act := fun _ _ _ _ => by simp
      μ_assoc := fun _ _ _ => by simp
      μ_braiding := fun _ _ => by simp }, rfl⟩

/-- The maps of right modules, which are the monoidal natural transformations, are the
transformations of their contravariant dg functors that keep the pairings. -/
theorem exists_rightModuleHom_iff {P Q : RightModule.{w, v₁, u₁, v₃} R A}
    (g : ContravariantFunctor.Hom (ofRightModule P) (ofRightModule Q)) :
    (∃ φ : RightModule.Hom P Q, φ.app = g.app) ↔ ∀ (a a' : A) (x : P.obj a) (y : P.obj a'),
      g.app (tensorObj a a') (P.μ a a' (x ⊗ₜ y)) = Q.μ a a' (g.app a x ⊗ₜ g.app a' y) :=
  ⟨fun ⟨φ, h⟩ _ _ x y => h ▸ φ.app_μ x y,
    fun h => ⟨{ app := g.app
                app_mem := g.app_mem
                d_app := g.d_app
                app_act := g.app_act
                app_μ := h _ _ }, rfl⟩⟩

/-- A module whose values are zero is flat. -/
theorem isFlat_of_subsingleton (N : LeftModule.{w, v₁, u₁, v₃} R A)
    [∀ a, Subsingleton (N.obj a)] : IsFlat N := by
  have h (P : ContravariantFunctor.{w, u₁, v₁, v₃} R A) (z z' : coendModule P N) : z = z' := by
    have (a : A) : Subsingleton (P.obj a ⊗[R] N.obj a) := inferInstance
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective _ z'
    exact congrArg _ (DFinsupp.ext fun a => Subsingleton.elim _ _)
  exact fun P Q g _ => ⟨LinearMap.ext fun _ => h Q _ _, fun x _ _ => ⟨0, h P _ _⟩,
    fun z _ => ⟨0, map_zero _, 0, h Q _ _⟩⟩

open scoped Classical in
/-- Yoneda: tensoring over `A` with the hom functor into `b` gives the value at `b`, with its
differential. -/
theorem coendTensor_homInto (N : LeftModule.{w, v₁, u₁, v₁} R A) (b : A) :
    ∃ e : coendModule (homInto b) N ≃ₗ[R] N.obj b,
      (∀ (a : A) (φ : a ⟶ b) (y : N.obj a),
        e (Submodule.Quotient.mk
          (DirectSum.lof R A (fun c => (homInto (R := R) b).obj c ⊗[R] N.obj c) a (φ ⊗ₜ y))) =
            N.act φ y) ∧
      (∀ z, e ((coendTensor (homInto b) N).d ⟨⟩ z) = N.d b (e z)) ∧
      ∀ (n : ℤ) z, z ∈ (coendTensor (homInto b) N).deg ⟨⟩ n → e z ∈ N.deg b n := by
  let P := homInto (R := R) b
  let act : ∀ a : A, P.obj a →ₗ[R] N.obj a →ₗ[R] N.obj b := fun a => N.act (a := a) (a' := b)
  let one : P.obj b := (𝟙 b : b ⟶ b)
  let T := fun c => P.obj c ⊗[R] N.obj c
  let F : (DirectSum A T) →ₗ[R] N.obj b :=
    DirectSum.toModule R A _ fun a => TensorProduct.lift (act a)
  have hFv : ∀ (a : A) (x : P.obj a) (y : N.obj a),
      F (DirectSum.lof R A T a (x ⊗ₜ y)) = act a x y :=
    fun a x y => by simp only [F, T, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  have hF : coendRelations P N ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, c, φ, x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (hFv _ _ _).trans ((N.act_comp φ x y).trans (hFv _ _ _).symm)
  let G : N.obj b →ₗ[R] coendModule P N :=
    (coendRelations P N).mkQ ∘ₗ DirectSum.lof R A T b ∘ₗ TensorProduct.mk R _ _ one
  let F' := (coendRelations P N).liftQ F hF
  have hFG : F' ∘ₗ G = LinearMap.id := LinearMap.ext fun y => (hFv b one y).trans (N.act_id y)
  have hGF : G ∘ₗ F' = LinearMap.id := by
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun a =>
      TensorProduct.ext' fun φ y => ?_)
    show Submodule.Quotient.mk (DirectSum.lof R A T b (one ⊗ₜ F (DirectSum.lof R A T a (φ ⊗ₜ y)))) =
      Submodule.Quotient.mk (DirectSum.lof R A T a (φ ⊗ₜ y))
    rw [hFv]
    have h : DirectSum.lof R A T a (φ ⊗ₜ y) - DirectSum.lof R A T b (one ⊗ₜ act a φ y) ∈
        coendRelations P N := by
      refine Submodule.subset_span ⟨a, b, φ, one, y, ?_⟩
      rw [show P.act φ one = φ from Category.comp_id φ]
      rfl
    exact ((Submodule.Quotient.eq (coendRelations P N)).2 h).symm
  refine ⟨LinearEquiv.ofLinearMap F' G hFG hGF, hFv, fun z => ?_, fun n z hz => ?_⟩
  swap
  · refine (Submodule.span_le.2 ?_ : coendDeg P N n ≤ (N.deg b n).comap F') hz
    rintro _ ⟨a, p, q, x, y, hx, hy, rfl, rfl⟩
    show F' (coendClass P N a x y) ∈ N.deg b (p + q)
    rw [coendClass_apply, Submodule.mkQ_apply]
    erw [Submodule.liftQ_apply, hFv]
    rw [add_comm]
    exact N.act_mem hx hy
  show (F' ∘ₗ coendD P N) z = (N.d b ∘ₗ F') z
  refine LinearMap.congr_fun (Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun a =>
    TensorProduct.ext' fun φ y => ?_)) z
  show F (sumD P N (DirectSum.lof R A T a (φ ⊗ₜ y))) = N.d b (F (DirectSum.lof R A T a (φ ⊗ₜ y)))
  let := P.decomposition a
  simp only [sumD, T, DirectSum.toModule_lof, LinearMap.comp_apply, hFv]
  induction φ using DirectSum.Decomposition.inductionOn (ℳ := P.deg a) with
  | zero => simp
  | add φ φ' hφ hφ' =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply] at hφ hφ' ⊢
    rw [hφ, hφ']
  | @homogeneous n g =>
    obtain ⟨g, hg⟩ := g
    simp only [tensorD_tmul P.toComplexFamily N.toComplexFamily hg, Units.smul_def, map_add,
      map_zsmul]
    erw [hFv, hFv, N.d_act y (show (g : a ⟶ b) ∈ homDeg a b n from hg)]
    rfl

/-- The universal property of the tensor product over `A`: chain maps `F a : P a ⊗ N a → C` to one
complex, with `F (x φ ⊗ y) = F (x ⊗ φ y)` for all morphisms `φ`, come from exactly one linear map
`P ⊗_A N → C`, which is a chain map and keeps degrees. -/
theorem existsUnique_coendTensor_desc (P : ContravariantFunctor.{w, u₁, v₁, v₃} R A)
    (N : LeftModule.{w, v₁, u₁, v₃} R A) (C : ComplexFamily.{w, v} R PUnit.{1})
    (F : ∀ a : A, P.obj a ⊗[R] N.obj a →ₗ[R] C.obj ⟨⟩)
    (hF : ∀ {a b : A} (φ : a ⟶ b) (x : P.obj b) (y : N.obj a),
      F a (P.act φ x ⊗ₜ y) = F b (x ⊗ₜ N.act φ y))
    (hdeg : ∀ {a : A} {p q : ℤ} {x : P.obj a} {y : N.obj a}, x ∈ P.deg a p → y ∈ N.deg a q →
      F a (x ⊗ₜ y) ∈ C.deg ⟨⟩ (p + q))
    (hd : ∀ a : A, F a ∘ₗ tensorD P.toComplexFamily N.toComplexFamily a a = C.d ⟨⟩ ∘ₗ F a) :
    ∃ g : coendModule P N →ₗ[R] C.obj ⟨⟩,
      ((∀ n z, z ∈ (coendTensor P N).deg ⟨⟩ n → g z ∈ C.deg ⟨⟩ n) ∧
        ∀ z, g ((coendTensor P N).d ⟨⟩ z) = C.d ⟨⟩ (g z)) ∧
      ∀ g' : coendModule P N →ₗ[R] C.obj ⟨⟩,
        (∀ (a : A) x y, g' (coendClass P N a x y) = F a (x ⊗ₜ y)) ↔ g' = g := by
  classical
  let g : coendModule P N →ₗ[R] C.obj ⟨⟩ := (coendRelations P N).liftQ
    (DirectSum.toModule R A (C.obj ⟨⟩) F) (Submodule.span_le.2 (by
      rintro _ ⟨a, b, φ, x, y, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof,
        DirectSum.toModule_lof, hF, sub_self]))
  have hg : ∀ (a : A) x y, g (coendClass P N a x y) = F a (x ⊗ₜ y) := fun a x y => by
    rw [coendClass_apply]
    exact DirectSum.toModule_lof R a _
  refine ⟨g, ⟨fun n z hz => ?_, fun z => ?_⟩, fun g' => ⟨fun h => ?_, fun h => h ▸ hg⟩⟩
  · refine (Submodule.span_le.2 ?_ : coendDeg P N n ≤ (C.deg ⟨⟩ n).comap g) hz
    rintro _ ⟨a, p, q, x, y, hx, hy, rfl, rfl⟩
    show g (coendClass P N a x y) ∈ C.deg ⟨⟩ (p + q)
    rw [hg]
    exact hdeg hx hy
  · refine coend_induction P N (C := fun z => g (coendD P N z) = C.d ⟨⟩ (g z)) (by simp)
      (fun {a p q x y} hx _ => ?_) (fun z w hz hw => by rw [map_add, map_add, hz, hw, map_add,
        map_add]) z
    rw [coendD_coendClass P N hx, map_add, Units.smul_def, map_zsmul, hg, hg, hg,
      ← LinearMap.comp_apply, ← hd, LinearMap.comp_apply,
      tensorD_tmul P.toComplexFamily N.toComplexFamily hx, map_add, Units.smul_def, map_zsmul]
  · refine LinearMap.ext fun z => ?_
    refine coend_induction P N (C := fun z => g' z = g z) (by simp)
      (fun _ _ => by rw [h, hg]) (fun z w hz hw => by rw [map_add, map_add, hz, hw]) z

end Coend

section PushforwardValues

open DerivedExtension

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f) (M : LeftModule.{u, u, u, u} R A)
include s

/-- Along a functor with invertible comparison maps every module has a push-forward. -/
theorem exists_isPushforward :
    ∃ (E : LeftModule.{u, u, u, u} R B) (η : M ⟶ (restrict f).obj E), IsPushforward f E η :=
  ⟨_, _, isPushforward_inducedModule s M⟩

/-- The push-forward is `B ⊗_A M`: its value at `b` is the tensor product over `A` of
`a ↦ B (f a, b)` with `M`, the class of `g ⊗ x` going to the image of `η x` under `g`. -/
theorem isPushforward_values {E : LeftModule.{u, u, u, u} R B} {η : M ⟶ (restrict f).obj E}
    (h : IsPushforward f E η) (b : B) :
    ∃ e : coendModule (homFunctor f b) M →ₗ[R] E.obj b, Function.Bijective e ∧
      (∀ z, e (coendD (homFunctor f b) M z) = E.d b (e z)) ∧
        ∀ (a : A) (g : f.obj a ⟶ b) (x : M.obj a),
          e (coendClass (homFunctor f b) M a g x) = E.act g (η.app a x) := by
  let φ := (pushforwardIso s h).hom
  refine ⟨LeftModule.Hom.app φ b ∘ₗ coendToInduced f M b,
    Function.Bijective.comp (g := ⇑(LeftModule.Hom.app φ b)) (f := ⇑(coendToInduced f M b)) ?_
    (bijective_coendToInduced M b), fun z => ?_, fun a g x => ?_⟩
  · refine Function.bijective_iff_has_inverse.2
      ⟨LeftModule.Hom.app (pushforwardIso s h).inv b, fun x => ?_, fun y => ?_⟩
    · exact LinearMap.congr_fun (congrFun (congrArg LeftModule.Hom.app
        (pushforwardIso s h).hom_inv_id) b) x
    · exact LinearMap.congr_fun (congrFun (congrArg LeftModule.Hom.app
        (pushforwardIso s h).inv_hom_id) b) y
  · exact (congrArg (LeftModule.Hom.app φ b) (coendToInduced_coendD M b z)).trans (φ.d_app _)
  · have hη := LinearMap.congr_fun
      (congrFun (congrArg LeftModule.Hom.app (inducedEta_pushforwardIso s h)) a) x
    exact ((congrArg (LeftModule.Hom.app φ b) ((coendToInduced_class M b a g x).trans
      (inducedClass_eq_act_unit (RelMorphisms.top R A) M g x))).trans (φ.app_act g _)).trans
      (congrArg (E.act g) hη)

end PushforwardValues

section DerivedValues

open DerivedExtension

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)
include s

/-- Over a field of characteristic zero, with finitely many symmetries out of each object, derived
push-forwards exist and do not depend on the resolution: two of them are joined by
quasi-isomorphisms `E ← E₁ → E₀ ← E₂ → E'`. -/
theorem isDerivedPushforward_unique [HasFiniteSymm R A] [CharZero R]
    {N P P' : LeftModule.{u, u, u, u} R A} {p : P ⟶ N} {p' : P' ⟶ N}
    {E E' : LeftModule.{u, u, u, u} R B} {η : P ⟶ (restrict f).obj E}
    {η' : P' ⟶ (restrict f).obj E'} (h : IsDerivedPushforward f p E η)
    (h' : IsDerivedPushforward f p' E' η') :
    ∃ (E₁ E₀ E₂ : LeftModule.{u, u, u, u} R B) (u₁ : E₁ ⟶ E) (v₁ : E₁ ⟶ E₀) (u₂ : E₂ ⟶ E')
      (v₂ : E₂ ⟶ E₀), quasiIso u₁ ∧ quasiIso v₁ ∧ quasiIso u₂ ∧ quasiIso v₂ := by
  let Q := barFlatResolution R A
  refine ⟨_, _, _, pushforwardMap s (Q.ε.app P) ≫ (pushforwardIso s h.2.2).hom,
    pushforwardMap s (Q.functor.map p),
    pushforwardMap s (Q.ε.app P') ≫ (pushforwardIso s h'.2.2).hom,
    pushforwardMap s (Q.functor.map p'), ?_, ?_, ?_, ?_⟩
  · exact DerivedExtension.quasiIso_comp
      (quasiIso_pushforwardMap s (Q.isFlat P) h.1 (Q.quasiIso_ε P)) (quasiIso_of_isIso _)
  · exact quasiIso_pushforwardMap s (Q.isFlat P) (Q.isFlat N) (Q.quasiIso_map h.2.1)
  · exact DerivedExtension.quasiIso_comp
      (quasiIso_pushforwardMap s (Q.isFlat P') h'.1 (Q.quasiIso_ε P')) (quasiIso_of_isIso _)
  · exact quasiIso_pushforwardMap s (Q.isFlat P') (Q.isFlat N) (Q.quasiIso_map h'.2.1)

/-- The bar resolution gives a derived push-forward of every module. -/
theorem exists_isDerivedPushforward [HasFiniteSymm R A] [CharZero R]
    (N : LeftModule.{u, u, u, u} R A) :
    ∃ (P : LeftModule.{u, u, u, u} R A) (p : P ⟶ N) (E : LeftModule.{u, u, u, u} R B)
      (η : P ⟶ (restrict f).obj E), IsDerivedPushforward f p E η := by
  let Q := barFlatResolution R A
  obtain ⟨E, η, h⟩ := exists_isPushforward s (Q.functor.obj N)
  exact ⟨_, Q.ε.app N, E, η, Q.isFlat N, Q.quasiIso_ε N, h⟩

end DerivedValues

section Transformations

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A]

/-- The identity is a transformation of contravariant dg functors. -/
theorem exists_hom_id (P : ContravariantFunctor.{w, u₁, v₁, v₃} R A) :
    ∃ g : ContravariantFunctor.Hom P P, ∀ a, g.app a = LinearMap.id :=
  ⟨{ app := fun _ => LinearMap.id
     app_mem := fun h => h
     d_app := fun _ => rfl
     app_act := fun _ _ => rfl }, fun _ => rfl⟩

/-- Transformations of contravariant dg functors compose. -/
theorem exists_hom_comp {P Q S : ContravariantFunctor.{w, u₁, v₁, v₃} R A}
    (g : ContravariantFunctor.Hom P Q) (k : ContravariantFunctor.Hom Q S) :
    ∃ gk : ContravariantFunctor.Hom P S, ∀ a, gk.app a = k.app a ∘ₗ g.app a :=
  ⟨{ app := fun a => k.app a ∘ₗ g.app a
     app_mem := fun h => k.app_mem (g.app_mem h)
     d_app := fun x => by rw [LinearMap.comp_apply, g.d_app, k.d_app, LinearMap.comp_apply]
     app_act := fun φ x => by
       rw [LinearMap.comp_apply, g.app_act, k.app_act, LinearMap.comp_apply] }, fun _ => rfl⟩

/-- Yoneda: a transformation out of the functor `a ↦ A (a, b)` is given by its value at `1_b`. -/
theorem hom_homInto_eq {b : A} (Q : ContravariantFunctor.{w, u₁, v₁, v₁} R A)
    (g : ContravariantFunctor.Hom (homInto b) Q) (a : A) (φ : a ⟶ b) :
    g.app a φ = Q.act φ (g.app b (𝟙 b : b ⟶ b)) :=
  (congrArg (g.app a) (Category.comp_id φ).symm).trans (g.app_act φ _)

/-- Yoneda: the transformations out of `a ↦ A (a, b)` take at `1_b` exactly the cycles of degree
zero of the value at `b`. -/
theorem exists_hom_homInto_iff {b : A} (Q : ContravariantFunctor.{w, u₁, v₁, v₁} R A)
    (v : Q.obj b) :
    (∃ g : ContravariantFunctor.Hom (homInto b) Q, g.app b (𝟙 b : b ⟶ b) = v) ↔
      v ∈ Q.deg b 0 ∧ Q.d b v = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.app_mem (ChainDGCategory.id_mem b), (g.d_app _).symm.trans ?_⟩
    have h := ChainDGCategory.d_comp (𝟙 b) (ChainDGCategory.id_mem b)
    rw [Category.id_comp, Category.id_comp, Category.comp_id, Int.negOnePow_zero, one_smul] at h
    exact (congrArg (g.app b) (left_eq_add.1 h)).trans (map_zero _)
  · rintro ⟨h0, hd⟩
    refine ⟨{ app := fun a => (Q.act (a := a) (a' := b)).flip v
              app_mem := fun {a p φ} hφ => ?_
              d_app := fun {a} φ => ?_
              app_act := fun φ x => Q.act_comp φ x v }, Q.act_id v⟩
    · show Q.act φ v ∈ Q.deg a p
      exact add_zero p ▸ Q.act_mem hφ h0
    · show Q.act (ChainDGCategory.d a b φ) v = Q.d a (Q.act φ v)
      rw [Q.d_act φ h0, hd, map_zero, zero_add, Int.negOnePow_zero, one_smul]

/-- The degree sign, which twists the action by a sign, is no transformation of the functor
`a ↦ A (a, b)` to itself where some differential does not vanish mod `2`. -/
theorem hom_ne_degreeSign (P : ContravariantFunctor.{w, u₁, v₁, v₃} R A) {a : A} {x : P.obj a}
    (hx : 2 • P.d a x ≠ 0) (g : ContravariantFunctor.Hom P P) :
    g.app a ≠ degreeSign P.toComplexFamily a := by
  intro h
  have key := degreeSign_d P.toComplexFamily a
  have h1 : P.d a (degreeSign P.toComplexFamily a x) =
      -P.d a (degreeSign P.toComplexFamily a x) :=
    ((g.d_app x).trans (by rw [h])).symm.trans ((by rw [h]; exact key x))
  have h2 := congrArg (fun z => degreeSign P.toComplexFamily a z) h1
  simp only [key, map_neg, degreeSign_degreeSign, neg_neg] at h2
  refine hx ?_
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.1 h2.symm

end Transformations

section Koszul

variable {R : Type u} [CommRing R]

/-- A module concentrated in degree zero, and the zero differential. -/
def degZero (S : Type u) [AddCommGroup S] [Module R S] (n : ℤ) : Submodule R S :=
  if n = 0 then ⊤ else ⊥

variable (R) in
/-- The decomposition of a module concentrated in degree zero. -/
@[instance_reducible]
def decompDegZero (S : Type u) [AddCommGroup S] [Module R S] :
    DirectSum.Decomposition (degZero (R := R) S) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun n => ↥(degZero (R := R) S n)) 0).comp
      ((LinearMap.id (R := R) (M := S)).codRestrict _ fun _ => by simp [degZero]).toAddMonoidHom)
    (AddMonoidHom.ext fun x => by simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      by_cases hi : i = 0
      · subst hi
        simp
        rfl
      · obtain rfl : y = 0 := by simpa [degZero, hi] using hy
        simp
        exact (map_zero _).symm)

/-- Elements of nonzero degree of a module in degree zero vanish. -/
theorem eq_zero_or_degree {S : Type u} [AddCommGroup S] [Module R S] {p : ℤ} {x : S}
    (hx : x ∈ degZero (R := R) S p) : p = 0 ∨ x = 0 :=
  or_iff_not_imp_left.2 fun hp => by simpa [degZero, hp] using hx

/-- Scalars of degree zero of the Koszul category act in degree zero only. -/
theorem fst_smul_mem {S : Type u} [AddCommGroup S] [Module R S] {p q : ℤ} {φ : R × R} {x : S}
    (hφ : φ ∈ KoszulDG.deg R p) (hx : x ∈ degZero (R := R) S q) :
    φ.1 • x ∈ degZero (R := R) S (q + p) := by
  by_cases hp : p = 0
  · subst hp
    rw [add_zero]
    exact Submodule.smul_mem _ _ hx
  · rw [(KoszulDG.mem_deg.1 hφ).1 hp, zero_smul]
    exact zero_mem _

/-- An algebra in degree zero on which `ε` acts by zero, as a module of the Koszul category of
`0`, paired by multiplication. -/
def zeroAction (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S] :
    LeftModule.{u, u, 0, u} R (KoszulDG (0 : R)) where
  obj _ := ModuleCat.of R S
  deg _ := degZero S
  decomposition _ := decompDegZero R S
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {_ _} := (LinearMap.lsmul R S) ∘ₗ LinearMap.fst R R R
  act_mem hφ hx := fst_smul_mem hφ hx
  d_act {a a' p φ} x _ := by
    show (0 : S) = (0 * φ.2) • (show S from x) + p.negOnePow • (φ.1 • (0 : S))
    simp
  act_id x := one_smul R x
  act_comp φ ψ x := by
    show (φ.1 * ψ.1) • x = ψ.1 • φ.1 • x
    rw [smul_smul, _root_.mul_comm]
  μ _ _ := LinearMap.mul' R S
  μ_mem {_ _ p q x y} hx hy := by
    rcases eq_zero_or_degree hx with rfl | rfl
    · rcases eq_zero_or_degree hy with rfl | rfl
      · simp [degZero]
      · simp
    · simp
  d_μ y hx := by simp
  μ_act {a b a' b' p q} φ {ψ x} y hx hψ := by
    rcases eq_zero_or_degree hx with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
      show φ.1 • x * ψ.1 • y = (φ.1 * ψ.1) • (x * y)
      rw [smul_mul_smul_comm]
    · simp
  μ_assoc x y z := by
    show (1 : R) • (x * y * z) = x * (y * z)
    rw [one_smul, _root_.mul_assoc]
  μ_braiding {_ _ p q x y} hx hy := by
    rcases eq_zero_or_degree hx with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
      show (1 : R) • (x * y) = y * x
      rw [one_smul, _root_.mul_comm]
    · simp

/-- The regular module of the Koszul category. -/
def regular (c : R) : LeftModule.{u, u, 0, u} R (KoszulDG c) where
  obj _ := ModuleCat.of R (R × R)
  deg _ := KoszulDG.deg R
  decomposition _ := KoszulDG.decomposition R
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d x := KoszulDG.diff_diff c x
  act {_ _} := (Linear.comp (S := R) (KoszulDG.star : KoszulDG c) .star .star).flip
  act_mem hf hm := KoszulDG.mul_mem hm hf
  d_act m hf := KoszulDG.leibniz_right c m hf
  act_id m := KoszulDG.mul_one m
  act_comp f g m := (KoszulDG.mul_assoc m f g).symm
  μ _ _ := TensorProduct.lift (Linear.comp (S := R) (KoszulDG.star : KoszulDG c) .star .star)
  μ_mem hm hm' := KoszulDG.mul_mem hm hm'
  d_μ m' hm := KoszulDG.leibniz_left c m' hm
  μ_act f := fun m' hm hg => KoszulDG.interchange _ f hm hg
  μ_assoc m m' m'' := (KoszulDG.mul_one _).trans (KoszulDG.mul_assoc m m' m'')
  μ_braiding hm hm' := by
    have h := KoszulDG.comm_sign hm hm'
    rw [KoszulDG.one_mul] at h
    exact h

/-- The homology in degree zero of the regular module is `R ⧸ (c)`. -/
theorem regular_homology_zero (c : R) :
    Nonempty (homology (regular c).toComplexFamily KoszulDG.star 0 ≃ₗ[R]
      (R ⧸ Ideal.span {c})) := by
  let Z := cycles (regular c).toComplexFamily KoszulDG.star 0
  let π : Z →ₗ[R] R ⧸ Ideal.span {c} :=
    (Ideal.Quotient.mkₐ R (Ideal.span {c})).toLinearMap ∘ₗ LinearMap.fst R R R ∘ₗ Z.subtype
  have hπ : Function.Surjective π := fun q => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨⟨((r, 0) : R × R), KoszulDG.scalar_mem_deg r, ?_⟩, rfl⟩
    show KoszulDG.diff c (r, 0) = 0
    simp
  have hk : LinearMap.ker π = boundaries (regular c).toComplexFamily KoszulDG.star 0 := by
    ext ⟨x, hx, hd⟩
    change (Ideal.Quotient.mk (Ideal.span {c}) x.1 = 0) ↔
      x ∈ (KoszulDG.deg R (0 + 1)).map (KoszulDG.diff c)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨(0, r), KoszulDG.eps_mem_deg r,
        Prod.ext hr.symm ((KoszulDG.mem_deg.1 hx).2 (by decide)).symm⟩
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.2, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (π.quotKerEquivOfSurjective hπ)⟩

/-- When `c` is not a zero divisor the homology in degree one of the regular module vanishes. -/
theorem regular_homology_one {c : R} (hc : IsRegular c) :
    Subsingleton (homology (regular c).toComplexFamily KoszulDG.star 1) := by
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨⟨x, hx, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show x ∈ (KoszulDG.deg R (1 + 1)).map (KoszulDG.diff c)
  have h : (c * x.2, (0 : R)) = (0 : R × R) := hd
  have h2 : x.2 = 0 := hc.left (by simpa using congrArg Prod.fst h)
  exact ⟨0, zero_mem _, by
    rw [map_zero]
    exact Prod.ext ((KoszulDG.mem_deg.1 hx).1 (by decide)).symm h2.symm⟩

/-- The endomorphisms in the Koszul category of `1` have no homology in degrees zero and one. -/
theorem diagonal_homology_eq_zero :
    Subsingleton (homology (Bimodule.diagonal ℚ (KoszulDG (1 : ℚ))).toComplexFamily
        (KoszulDG.star, KoszulDG.star) 0) ∧
      Subsingleton (homology (Bimodule.diagonal ℚ (KoszulDG (1 : ℚ))).toComplexFamily
        (KoszulDG.star, KoszulDG.star) 1) := by
  refine ⟨subsingleton_of_forall_eq 0 fun q => ?_, subsingleton_of_forall_eq 0 fun q => ?_⟩
  · obtain ⟨⟨x, hx, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine ⟨((0 : ℚ), (show ℚ × ℚ from x).1), KoszulDG.eps_mem_deg _, Prod.ext ?_ ?_⟩
    · exact _root_.one_mul _
    · exact ((KoszulDG.mem_deg.1 hx).2 (by decide)).symm
  · obtain ⟨⟨x, hx, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    have h : ((1 : ℚ) * (show ℚ × ℚ from x).2, (0 : ℚ)) = (0 : ℚ × ℚ) := hd
    exact Prod.ext ((KoszulDG.mem_deg.1 hx).1 (by decide)).symm
      (show (0 : ℚ) = _ by simpa using (congrArg Prod.fst h).symm)

/-- A transformation of contravariant functors induces maps of the homogeneous cycles, so of the
homology in each degree. -/
theorem hom_maps_cycles :
    ∀ (P Q : ContravariantFunctor.{0, 0, 0, 0} ℚ (KoszulDG (0 : ℚ)))
      (g : ContravariantFunctor.Hom P Q) (a : KoszulDG (0 : ℚ)) (n : ℤ) (x : P.obj a),
      x ∈ P.deg a n → P.d a x = 0 → g.app a x ∈ Q.deg a n ∧ Q.d a (g.app a x) = 0 :=
  fun _ _ g _ _ _ hx hd => ⟨g.app_mem hx, by rw [← g.d_app, hd, map_zero]⟩

/-- The ground ring is h-split. -/
theorem isHSplit_trivial : IsHSplit (zeroAction R R) := by
  intro a a'
  have h : tensorD (zeroAction R R).toComplexFamily (zeroAction R R).toComplexFamily a a' = 0 := by
    refine TensorProduct.ext' fun x y => ?_
    show (0 : (zeroAction R R).obj a) ⊗ₜ[R] y +
      degreeSign (zeroAction R R).toComplexFamily a x ⊗ₜ[R] (0 : (zeroAction R R).obj a') = 0
    rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  rw [h]
  refine (isHomologyIso_zero_iff _).2 ?_
  have e : (zeroAction R R).μ a a' = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun x y => rfl
  rw [e]
  exact (TensorProduct.lid R R).bijective

/-- The ground ring is unital up to homology. -/
theorem hasUnitHomology_trivial :
    HasUnitHomology (zeroAction R R) KoszulDG.star := by
  refine ⟨(1 : R), ?_, (isHomologyIso_zero_iff _).2 ?_⟩
  · show (1 : R) ∈ degZero (R := R) R 0
    rw [degZero, if_pos rfl]
    exact Submodule.mem_top
  · exact ⟨fun x y h => by
        have h' : x * (1 : R) = y * 1 := h
        simpa using h',
      fun x => ⟨x, show (show R from x) * 1 = _ from mul_one _⟩⟩

/-- The zero module of the same category. -/
theorem isHSplit_not_isUnital [Nontrivial R] :
    IsHSplit (zeroAction R PUnit) ∧
      ¬ HasUnitHomology (zeroAction R PUnit) KoszulDG.star := by
  have : ∀ a, Subsingleton ((zeroAction R PUnit).obj a) := fun _ =>
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  constructor
  · intro a a'
    have : ∀ z : (zeroAction R PUnit).obj a ⊗[R] (zeroAction R PUnit).obj a', z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [show x = 0 from Subsingleton.elim _ _, TensorProduct.zero_tmul]
      | add z z' hz hz' => rw [hz, hz', add_zero]
    exact ⟨LinearMap.ext fun _ => Subsingleton.elim _ _, fun x _ _ => ⟨0, by simp [this x]⟩,
      fun z _ => ⟨0, map_zero _, 0, Subsingleton.elim _ _⟩⟩
  · rintro ⟨x, -, -, hi, -⟩
    obtain ⟨r, hr⟩ := hi 1 rfl ⟨0, Subsingleton.elim _ _⟩
    exact zero_ne_one hr

/-- The regular module for `c = 0` is not h-split: in homology `ε ⊗ 1` and `1 ⊗ ε` have the
same product. -/
theorem not_isHSplit_regular : ¬ IsHSplit (regular (0 : ℚ)) := by
  intro h
  obtain ⟨-, hi, -⟩ := h KoszulDG.star KoszulDG.star
  let M := regular (0 : ℚ)
  let e : M.obj .star := ((0 : ℚ), (1 : ℚ))
  let o : M.obj .star := ((1 : ℚ), (0 : ℚ))
  have hd : ∀ x : M.obj .star, M.d .star x = 0 := fun x => Prod.ext (zero_mul _) rfl
  have hzero : tensorD M.toComplexFamily M.toComplexFamily .star .star = 0 :=
    TensorProduct.ext' fun x y => by simp [tensorD, hd]
  obtain ⟨w, hw⟩ := hi (e ⊗ₜ o - o ⊗ₜ e) (by rw [hzero]; rfl) ⟨0, by
    rw [map_zero, map_sub]
    show (0 : ℚ × ℚ) = KoszulDG.mul (0, 1) (1, 0) - KoszulDG.mul (1, 0) (0, 1)
    rw [show KoszulDG.mul ((0 : ℚ), (1 : ℚ)) ((1 : ℚ), (0 : ℚ)) = KoszulDG.mul (1, 0) (0, 1) from
      KoszulDG.mul_comm _ _]
    exact (sub_self _).symm⟩
  rw [hzero, LinearMap.zero_apply] at hw
  let L₀ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ := TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun x y : ℚ × ℚ => x.2 * y.1) (fun a b c => by simp [add_mul]) (fun r a b => by simp; ring)
    (fun a b c => by simp [mul_add]) (fun r a b => by simp; ring))
  have : L₀ (e ⊗ₜ o) = L₀ (o ⊗ₜ e) := congrArg L₀ (sub_eq_zero.1 hw.symm)
  change (1 : ℚ) * 1 = 0 * 0 at this
  norm_num at this

/-- For an invertible `c` the regular module has no homology, so it is h-split, and its pairing is
no isomorphism: it kills `ε ⊗ ε`. -/
theorem isHSplit_regular_of_isUnit [Nontrivial R] {c : R} (hc : IsUnit c) :
    IsHSplit (regular c) ∧
      ¬ Function.Injective ((regular c).μ KoszulDG.star KoszulDG.star) := by
  obtain ⟨b, hb⟩ := hc.exists_left_inv
  let M := regular c
  -- multiplication by `b ε` contracts the regular module
  let s (a : KoszulDG c) : M.obj a →ₗ[R] M.obj a :=
    Linear.comp (S := R) (KoszulDG.star : KoszulDG c) .star .star (0, b)
  have hs (a : KoszulDG c) (x : M.obj a) : M.d a (s a x) + s a (M.d a x) = x := by
    change ((c * (0 * (show R × R from x).2 + b * (show R × R from x).1) +
      0 * (c * (show R × R from x).2), 0 + (0 * 0 + b * (c * (show R × R from x).2))) : R × R) = x
    exact Prod.ext (by linear_combination (show R × R from x).1 * hb)
      (by linear_combination (show R × R from x).2 * hb)
  refine ⟨fun a a' => ⟨μ_comp_tensorD M a a', fun x hx _ => ?_,
    fun z hz => ⟨0, map_zero _, s _ z, ?_⟩⟩, fun h => ?_⟩
  · let D := tensorD M.toComplexFamily M.toComplexFamily a a'
    let H := TensorProduct.map (s a) (LinearMap.id : M.obj a' →ₗ[R] M.obj a')
    have hDH : D ∘ₗ H + H ∘ₗ D = LinearMap.id := by
      refine TensorProduct.ext' fun y y' => ?_
      let := M.decomposition a
      induction y using DirectSum.Decomposition.inductionOn (ℳ := M.deg a) with
      | zero => simp
      | add y z hy hz => rw [TensorProduct.add_tmul, map_add, hy, hz, map_add]
      | @homogeneous n g =>
        obtain ⟨g, hg⟩ := g
        have hsg : s a g ∈ M.deg a (1 + n) := KoszulDG.mul_mem (KoszulDG.eps_mem_deg b) hg
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, H, D,
          TensorProduct.map_tmul, tensorD_tmul _ _ hg, tensorD_tmul _ _ hsg, map_add,
          Units.smul_def, map_zsmul, Int.negOnePow_add, Int.negOnePow_one]
        conv_rhs => rw [← hs a g, TensorProduct.add_tmul]
        simp only [Units.val_neg, neg_mul, one_mul, neg_smul]
        abel
    exact ⟨H x, by
      have e := LinearMap.congr_fun hDH x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
      rwa [show D x = 0 from hx, map_zero, add_zero] at e⟩
  · have e := hs _ z
    rw [hz, map_zero, add_zero] at e
    rwa [map_zero, sub_zero]
  · let e : M.obj .star := ((0 : R), (1 : R))
    have h0 : e ⊗ₜ[R] e = 0 := h <| (show KoszulDG.mul ((0 : R), (1 : R)) (0, 1) = 0 by
      simp [KoszulDG.mul]).trans (map_zero _).symm
    have h1 : (1 : R) * 1 = 0 := congrArg ((TensorProduct.lid R R).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.snd R R R) (LinearMap.snd R R R) :) h0
    exact one_ne_zero ((_root_.mul_one (1 : R)).symm.trans h1)

/-- The tensor product over `A` with the regular module of a Koszul category gives back the
contravariant functor, with its differential. -/
theorem coendTensor_regular (c : R) (P : ContravariantFunctor.{u, 0, u, u} R (KoszulDG c)) :
    ∃ e : coendModule P (regular c) ≃ₗ[R] P.obj .star,
      (∀ (x : P.obj .star) (y : (regular c).obj .star),
        e (coendClass P (regular c) .star x y) = P.act y x) ∧
        ∀ z, e ((coendTensor P (regular c)).d ⟨⟩ z) = P.d .star (e z) := by
  classical
  let T := fun a => P.obj a ⊗[R] (regular c).obj a
  let one : (regular c).obj .star := ((1 : R), (0 : R))
  let ev : ∀ a, P.obj a →ₗ[R] (regular c).obj a →ₗ[R] P.obj .star :=
    fun a => (P.act (a := (KoszulDG.star : KoszulDG c)) (a' := a)).flip
  let F : (DirectSum (KoszulDG c) T) →ₗ[R] P.obj .star :=
    DirectSum.toModule R (KoszulDG c) _ fun a => TensorProduct.lift (ev a)
  have hFv : ∀ (a : KoszulDG c) (x : P.obj a) (y : (regular c).obj a),
      F (DirectSum.lof R (KoszulDG c) T a (x ⊗ₜ y)) = ev a x y :=
    fun a x y => by simp only [F, T, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  have hF : coendRelations P (regular c) ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨⟩, ⟨⟩, φ, x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (hFv _ _ _).trans
      ((P.act_comp (y : (KoszulDG.star : KoszulDG c) ⟶ .star) φ x).symm.trans (hFv _ _ _).symm)
  let G : P.obj .star →ₗ[R] coendModule P (regular c) :=
    (coendRelations P (regular c)).mkQ ∘ₗ DirectSum.lof R (KoszulDG c) T .star ∘ₗ
      (TensorProduct.mk R _ _).flip one
  let F' := (coendRelations P (regular c)).liftQ F hF
  have hFG : F' ∘ₗ G = LinearMap.id :=
    LinearMap.ext fun x => (hFv .star x one).trans (P.act_id x)
  have hGF : G ∘ₗ F' = LinearMap.id := by
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R ?_)
    rintro ⟨⟩
    refine TensorProduct.ext' fun x y => ?_
    show Submodule.Quotient.mk (DirectSum.lof R (KoszulDG c) T .star
        (F (DirectSum.lof R (KoszulDG c) T .star (x ⊗ₜ y)) ⊗ₜ one)) =
      Submodule.Quotient.mk (DirectSum.lof R (KoszulDG c) T .star (x ⊗ₜ y))
    rw [hFv]
    refine (Submodule.Quotient.eq (coendRelations P (regular c))).2 (Submodule.subset_span
      ⟨.star, .star, y, x, one, ?_⟩)
    rw [show (regular c).act (a := .star) (a' := .star) y one = y from KoszulDG.one_mul y]
    rfl
  refine ⟨LinearEquiv.ofLinearMap F' G hFG hGF, fun x y => ?_, fun z => ?_⟩
  · rw [coendClass_apply]
    exact hFv _ x y
  show (F' ∘ₗ coendD P (regular c)) z = (P.d .star ∘ₗ F') z
  refine LinearMap.congr_fun (Submodule.linearMap_qext _ (DirectSum.linearMap_ext R ?_)) z
  rintro ⟨⟩
  refine TensorProduct.ext' fun x y => ?_
  show F (sumD P (regular c) (DirectSum.lof R (KoszulDG c) T .star (x ⊗ₜ y))) =
    P.d .star (F (DirectSum.lof R (KoszulDG c) T .star (x ⊗ₜ y)))
  let := P.decomposition .star
  simp only [sumD, T, DirectSum.toModule_lof, LinearMap.comp_apply, hFv]
  induction x using DirectSum.Decomposition.inductionOn (ℳ := P.deg .star) with
  | zero => simp
  | add x x' hx hx' =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply] at hx hx' ⊢
    rw [hx, hx']
  | @homogeneous n k =>
    obtain ⟨k, hk⟩ := k
    simp only [tensorD_tmul P.toComplexFamily (regular c).toComplexFamily hk, Units.smul_def,
      map_add, map_zsmul]
    erw [hFv, hFv, P.d_act (show (KoszulDG.star : KoszulDG c) ⟶ .star from y) hk]
    rfl

/-- The regular module of the Koszul category is flat. -/
theorem isFlat_regular (c : R) : IsFlat (regular c) := by
  classical
  intro P Q g hg
  obtain ⟨eP, hP, hdP⟩ := coendTensor_regular c P
  obtain ⟨eQ, hQ, hdQ⟩ := coendTensor_regular c Q
  have hsq : coendMap (regular c) g =
      eQ.symm.toLinearMap ∘ₗ g.app .star ∘ₗ eP.toLinearMap := by
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R ?_)
    rintro ⟨⟩
    refine TensorProduct.ext' fun x y => eQ.injective ?_
    show eQ (Submodule.Quotient.mk (sumMap (regular c) g (DirectSum.lof R (KoszulDG c)
        (fun a => P.obj a ⊗[R] (regular c).obj a) .star (x ⊗ₜ y)))) =
      eQ (eQ.symm (g.app .star (eP (Submodule.Quotient.mk (DirectSum.lof R (KoszulDG c)
        (fun a => P.obj a ⊗[R] (regular c).obj a) .star (x ⊗ₜ y))))))
    rw [eQ.apply_symm_apply]
    simp only [sumMap, DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    exact (hQ _ y).trans ((g.app_act _ x).symm.trans (congrArg _ (hP x y).symm))
  rw [hsq]
  exact ((isHomologyIso_of_linearEquiv eP hdP).comp (hg _)).comp
    (isHomologyIso_of_linearEquiv eQ.symm fun z => eQ.injective ((eQ.apply_symm_apply _).trans
      ((hdQ _).trans (congrArg _ (eQ.apply_symm_apply z))).symm))

/-- A module over a Koszul category is its own derived push-forward along the identity. -/
theorem isDerivedPushforward_regular (c : R) :
    IsDerivedPushforward (DGSymmetricMonoidalFunctor.id R (KoszulDG c))
      (𝟙 (regular c)) (regular c) (toRestrictId (regular c)) :=
  ⟨isFlat_regular c, quasiIso_id _, isPushforward_id _⟩

/-- An endomorphism that is zero everywhere is no quasi-isomorphism of a module with homology. -/
theorem not_quasiIso_zero_regular :
    ∀ φ : regular (0 : ℚ) ⟶ regular (0 : ℚ), (∀ a, φ.app a = 0) → ¬ quasiIso φ := by
  intro φ h0 h
  obtain ⟨w, hw⟩ := (h KoszulDG.star).2.1 (((1 : ℚ), (0 : ℚ)) : (regular (0 : ℚ)).obj .star)
    (Prod.ext (zero_mul _) rfl) ⟨0, by rw [map_zero, h0]; rfl⟩
  have h1 : (0 : ℚ) * (show ℚ × ℚ from w).2 = 1 := congrArg Prod.fst hw
  norm_num at h1

/-- The quotient `R ⧸ (c)` in degree zero, with `ε` acting by zero: a module of the Koszul category
of `c`, as the differential `c` of `ε` acts by zero on it. -/
def quotientModule (c : R) : LeftModule.{u, u, 0, u} R (KoszulDG c) where
  obj _ := ModuleCat.of R (R ⧸ Ideal.span {c})
  deg _ := degZero (R ⧸ Ideal.span {c})
  decomposition _ := decompDegZero R (R ⧸ Ideal.span {c})
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {_ _} := (LinearMap.lsmul R (R ⧸ Ideal.span {c})) ∘ₗ LinearMap.fst R R R
  act_mem hφ hx := fst_smul_mem hφ hx
  d_act {a a' p φ} x _ := (show ∀ y : R ⧸ Ideal.span {c},
      (0 : R ⧸ Ideal.span {c}) = (c * φ.2) • y + p.negOnePow • (φ.1 • (0 : R ⧸ Ideal.span {c}))
      from fun y => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (dvd_mul_right c φ.2)]
    simp) x
  act_id x := one_smul R x
  act_comp φ ψ x := by
    show (φ.1 * ψ.1) • x = ψ.1 • φ.1 • x
    rw [smul_smul, _root_.mul_comm]
  μ _ _ := LinearMap.mul' R (R ⧸ Ideal.span {c})
  μ_mem {_ _ p q x y} hx hy := by
    rcases eq_zero_or_degree hx with rfl | rfl
    · rcases eq_zero_or_degree hy with rfl | rfl
      · simp [degZero]
      · simp
    · simp
  d_μ y hx := by simp
  μ_act {a b a' b' p q} φ {ψ x} y hx hψ := by
    rcases eq_zero_or_degree hx with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
      show φ.1 • x * ψ.1 • y = (φ.1 * ψ.1) • (x * y)
      rw [smul_mul_smul_comm]
    · simp
  μ_assoc x y z := by
    show (1 : R) • (x * y * z) = x * (y * z)
    rw [one_smul, _root_.mul_assoc]
  μ_braiding {_ _ p q x y} hx hy := by
    rcases eq_zero_or_degree hx with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
      show (1 : R) • (x * y) = y * x
      rw [one_smul, _root_.mul_comm]
    · simp

/-- The projection `R[ε] ⟶ R ⧸ (c)`. -/
def projection (c : R) : regular c ⟶ quotientModule c :=
  { app := fun _ => (Ideal.Quotient.mkₐ R (Ideal.span {c})).toLinearMap ∘ₗ LinearMap.fst R R R
    app_mem := fun {_ p x} hx => by
      show Ideal.Quotient.mk (Ideal.span {c}) (show R × R from x).1 ∈
        degZero (R := R) (R ⧸ Ideal.span {c}) p
      by_cases hp : p = 0
      · rw [degZero, if_pos hp]; exact Submodule.mem_top
      · rw [(KoszulDG.mem_deg.1 (show (show R × R from x) ∈ KoszulDG.deg R p from hx)).1 hp,
          map_zero]
        exact zero_mem _
    d_app := fun x => (show ∀ r : R, Ideal.Quotient.mk (Ideal.span {c}) (c * r) = 0 from
      fun r => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (dvd_mul_right c r)) (show R × R from x).2
    app_act := fun φ x => (show ∀ r s : R, Ideal.Quotient.mk (Ideal.span {c}) (s * r) =
        r • Ideal.Quotient.mk (Ideal.span {c}) s from fun r s => by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, _root_.mul_comm])
      (show R × R from φ).1 (show R × R from x).1
    app_μ := fun x y => (show ∀ r s : R, Ideal.Quotient.mk (Ideal.span {c}) (r * s) =
        Ideal.Quotient.mk (Ideal.span {c}) r * Ideal.Quotient.mk (Ideal.span {c}) s from
      fun r s => map_mul _ r s) (show R × R from x).1 (show R × R from y).1 }

/-- When `c` is not a zero divisor the projection is a quasi-isomorphism. -/
theorem quasiIso_projection {c : R} (hc : IsRegular c) : quasiIso (projection c) := by
  intro a
  refine ⟨LinearMap.ext fun x => (projection c).d_app x, fun x hx hr => ?_, fun z _ => ?_⟩
  · obtain ⟨y, hy⟩ := hr
    have h : (c * (show R × R from x).2, (0 : R)) = (0 : R × R) := hx
    have h2 : (show R × R from x).2 = 0 := hc.left (by simpa using congrArg Prod.fst h)
    obtain ⟨r, hr⟩ := (Ideal.Quotient.eq_zero_iff_dvd c _).1
      (show Ideal.Quotient.mk (Ideal.span {c}) (show R × R from x).1 = 0 from hy.symm)
    exact ⟨((0 : R), r), Prod.ext hr.symm h2.symm⟩
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (show R ⧸ Ideal.span {c} from z)
    exact ⟨((r, 0) : R × R), (show KoszulDG.diff c (r, 0) = 0 by simp), 0, by
      rw [map_zero]
      exact (sub_eq_zero.2 hr.symm).symm⟩

/-- The regular module is the derived push-forward of `R ⧸ (c)` along the identity, by a
resolution which is no isomorphism. -/
theorem isDerivedPushforward_quotient [Nontrivial R] {c : R} (hc : IsRegular c) :
    IsDerivedPushforward (DGSymmetricMonoidalFunctor.id R (KoszulDG c))
        (projection c) (regular c) (toRestrictId (regular c)) ∧
      ¬ Function.Injective ((projection c).app KoszulDG.star) := by
  refine ⟨⟨isFlat_regular c, quasiIso_projection hc, isPushforward_id _⟩, fun h => ?_⟩
  have e : ((0 : R), (1 : R)) = (0 : R × R) :=
    h ((map_zero (Ideal.Quotient.mk (Ideal.span {c}))).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd e)

/-- The zero morphism between two modules of a Koszul category. -/
def zeroHom {c : R} (M N : LeftModule.{u, u, 0, u} R (KoszulDG c)) : M ⟶ N :=
  { app := fun _ => 0
    app_mem := fun _ => zero_mem _
    d_app := fun _ => by simp
    app_act := fun _ _ => by simp
    app_μ := fun _ _ => by simp }

/-- A morphism through which others factor at most once exhibits no push-forward unless they all
factor: the identity of the ground ring does not factor through the zero module. -/
theorem not_isPushforward_toZero :
    ¬ IsPushforward (DGSymmetricMonoidalFunctor.id ℚ (KoszulDG (0 : ℚ))) (zeroAction ℚ PUnit)
      (zeroHom (zeroAction ℚ ℚ) (zeroAction ℚ PUnit) ≫ toRestrictId (zeroAction ℚ PUnit)) :=
  fun h => by
    obtain ⟨g, hg⟩ := (h (zeroAction ℚ ℚ)).2 (toRestrictId (zeroAction ℚ ℚ))
    have e : g.app KoszulDG.star PUnit.unit = (1 : ℚ) :=
      congrArg (fun k : zeroAction ℚ ℚ ⟶ (restrict (DGSymmetricMonoidalFunctor.id ℚ
        (KoszulDG (0 : ℚ)))).obj (zeroAction ℚ ℚ) => k.app KoszulDG.star (1 : ℚ)) hg
    exact zero_ne_one (show (0 : ℚ) = 1 from (map_zero (g.app KoszulDG.star)).symm.trans e)

/-- A morphism through which all others factor exhibits no push-forward unless they factor once:
two endomorphisms of the ground ring agree on the zero module. -/
theorem not_isPushforward_fromZero :
    ¬ IsPushforward (DGSymmetricMonoidalFunctor.id ℚ (KoszulDG (0 : ℚ))) (zeroAction ℚ ℚ)
      (zeroHom (zeroAction ℚ PUnit) (zeroAction ℚ ℚ) ≫ toRestrictId (zeroAction ℚ ℚ)) :=
  fun h => by
    have e := (h (zeroAction ℚ ℚ)).1 (a₁ := 𝟙 (zeroAction ℚ ℚ)) (a₂ := zeroHom _ _)
      (LeftModule.Hom.ext (funext fun _ => LinearMap.ext fun _ => rfl))
    exact one_ne_zero (show (1 : ℚ) = 0 from
      congrArg (fun k : zeroAction ℚ ℚ ⟶ zeroAction ℚ ℚ => k.app KoszulDG.star (1 : ℚ)) e)

/-- A derived push-forward needs the resolution to be a quasi-isomorphism: the zero module is flat
and is its own push-forward, but it resolves the ground ring by none. -/
theorem not_isDerivedPushforward_fromZero :
    ¬ IsDerivedPushforward (DGSymmetricMonoidalFunctor.id ℚ (KoszulDG (0 : ℚ)))
      (zeroHom (zeroAction ℚ PUnit) (zeroAction ℚ ℚ)) (zeroAction ℚ PUnit)
      (toRestrictId (zeroAction ℚ PUnit)) := by
  rintro ⟨-, h, -⟩
  obtain ⟨x, -, y, hy⟩ := (h KoszulDG.star).2.2 (1 : ℚ) rfl
  have e : (0 : ℚ) = 1 - 0 := hy
  rw [sub_zero] at e
  exact zero_ne_one e

/-- The complex `R ⟶ R` of multiplication by `c`, with `ε` acting by zero. -/
def twoStep (c : R) : ContravariantFunctor.{u, 0, u, u} R (KoszulDG (0 : R)) where
  obj _ := ModuleCat.of R (R × R)
  deg _ := KoszulDG.deg R
  decomposition _ := KoszulDG.decomposition R
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d x := KoszulDG.diff_diff c x
  act {_ _} := (LinearMap.lsmul R (R × R)) ∘ₗ LinearMap.fst R R R
  act_mem {_ _ p q φ x} hφ hx := by
    change φ.1 • x ∈ KoszulDG.deg R (p + q)
    by_cases hp : p = 0
    · subst hp
      rw [zero_add]
      exact Submodule.smul_mem _ _ hx
    · rw [(KoszulDG.mem_deg.1 hφ).1 hp, zero_smul]
      exact zero_mem _
  d_act {a a' q} φ {x} hx := by
    show KoszulDG.diff c (φ.1 • (show R × R from x)) =
      φ.1 • KoszulDG.diff c x + q.negOnePow • ((0 * φ.2) • (show R × R from x))
    rw [map_smul, zero_mul, zero_smul, smul_zero, add_zero]
  act_id x := one_smul R x
  act_comp φ ψ x := mul_smul φ.1 ψ.1 x

/-- The module `R ⧸ (c)`, as a contravariant functor. -/
def cyclic (c : R) : ContravariantFunctor.{u, 0, u, u} R (KoszulDG (0 : R)) where
  toComplexFamily := (zeroAction R (R ⧸ Ideal.span {c})).toComplexFamily
  act {_ _} := (LinearMap.lsmul R (R ⧸ Ideal.span {c})) ∘ₗ LinearMap.fst R R R
  act_mem {_ _ p q φ x} hφ hx := by
    rw [add_comm]
    exact fst_smul_mem hφ hx
  d_act {a a' q} φ {x} hx := by
    show (0 : R ⧸ Ideal.span {c}) = φ.1 • (0 : R ⧸ Ideal.span {c}) +
      q.negOnePow • ((0 * φ.2) • (show R ⧸ Ideal.span {c} from x))
    rw [zero_mul, zero_smul, smul_zero, smul_zero, add_zero]
  act_id x := one_smul R x
  act_comp φ ψ x := mul_smul φ.1 ψ.1 x

/-- The resolution `(R ⟶ R) ⟶ R ⧸ (c)`. -/
def resolve (c : R) : ContravariantFunctor.Hom (twoStep c) (cyclic c) where
  app _ := (Ideal.Quotient.mkₐ R (Ideal.span {c})).toLinearMap ∘ₗ LinearMap.fst R R R
  app_mem {_ p x} hx := by
    show Ideal.Quotient.mk (Ideal.span {c}) (show R × R from x).1 ∈
      degZero (R := R) (R ⧸ Ideal.span {c}) p
    by_cases hp : p = 0
    · subst hp
      rw [degZero, if_pos rfl]
      exact Submodule.mem_top
    · rw [(KoszulDG.mem_deg.1 hx).1 hp, map_zero]
      exact zero_mem _
  d_app x := by
    show Ideal.Quotient.mk (Ideal.span {c}) (c * (show R × R from x).2) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  app_act φ x := by
    show Ideal.Quotient.mk (Ideal.span {c}) (φ.1 * (show R × R from x).1) =
      φ.1 • Ideal.Quotient.mk (Ideal.span {c}) (show R × R from x).1
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]

/-- When `c` is regular and not a unit, `R ⧸ (c)` is not flat: its tensor product with its own
resolution has homology in degree one. -/
theorem not_isFlat_cyclic {c : R} (hc : IsRegular c) (hu : ¬ IsUnit c) :
    ¬ IsFlat (zeroAction R (R ⧸ Ideal.span {c})) := by
  classical
  intro h
  let S := R ⧸ Ideal.span {c}
  have hq : ∀ a, IsHomologyIso ((twoStep c).d a) ((cyclic c).d a) ((resolve c).app a) := by
    intro a
    refine ⟨LinearMap.ext fun x => (resolve c).d_app x, fun x hx hr => ?_, fun z _ => ?_⟩
    · obtain ⟨y, hy⟩ := hr
      have hx' : (c * (show R × R from x).2, (0 : R)) = (0 : R × R) := hx
      have h2 : (show R × R from x).2 = 0 := hc.left (by simpa using congrArg Prod.fst hx')
      have h1 : Ideal.Quotient.mk (Ideal.span {c}) (show R × R from x).1 = 0 := hy.symm.trans rfl
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      exact ⟨(0, k), Prod.ext (show c * k = _ from hk.symm) h2.symm⟩
    · obtain ⟨n, hn⟩ := Ideal.Quotient.mk_surjective (show S from z)
      refine ⟨(n, 0), ?_, 0, ?_⟩
      · show KoszulDG.diff c ((n, 0) : R × R) = 0
        simp
      · rw [map_zero]
        show (0 : S) = (show S from z) - Ideal.Quotient.mk (Ideal.span {c}) n
        rw [hn, sub_self]
  obtain ⟨-, hi, -⟩ := h (twoStep c) (cyclic c) (resolve c) hq
  let N := zeroAction R S
  let T := fun a => (twoStep c).obj a ⊗[R] N.obj a
  let e : (twoStep c).obj .star := ((0 : R), (1 : R))
  let one : (twoStep c).obj .star := ((1 : R), (0 : R))
  let o : N.obj .star := (1 : S)
  let z : coendModule (twoStep c) N :=
    Submodule.Quotient.mk (DirectSum.lof R (KoszulDG (0 : R)) T .star (e ⊗ₜ o))
  let pairing : ∀ a, (twoStep c).obj a →ₗ[R] N.obj a →ₗ[R] S :=
    fun _ => (LinearMap.lsmul R S) ∘ₗ LinearMap.snd R R R
  let L : (DirectSum (KoszulDG (0 : R)) T) →ₗ[R] S :=
    DirectSum.toModule R _ _ fun a => TensorProduct.lift (pairing a)
  have hLv : ∀ (a : KoszulDG (0 : R)) (x : (twoStep c).obj a) (y : N.obj a),
      L (DirectSum.lof R (KoszulDG (0 : R)) T a (x ⊗ₜ y)) = pairing a x y :=
    fun a x y => by simp only [L, T, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  have hL : coendRelations (twoStep c) N ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, φ, x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine (hLv _ _ _).trans (Eq.trans ?_ (hLv _ _ _).symm)
    show (φ.1 * (show R × R from x).2) • (show S from y) =
      (show R × R from x).2 • (φ.1 • (show S from y))
    rw [smul_smul, _root_.mul_comm]
  have he : e ∈ (twoStep c).deg .star 1 := KoszulDG.eps_mem_deg 1
  have h1 : (twoStep c).d .star e = c • one := by
    show (c * 1, (0 : R)) = c • (((1 : R), (0 : R)) : R × R)
    simp
  have h2 : c • o = 0 := by
    show c • (1 : S) = 0
    rw [Algebra.smul_def, _root_.mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hdz : tensorD (twoStep c).toComplexFamily N.toComplexFamily .star .star (e ⊗ₜ o) = 0 := by
    rw [tensorD_tmul (twoStep c).toComplexFamily N.toComplexFamily he, h1,
      TensorProduct.smul_tmul, h2, TensorProduct.tmul_zero, zero_add,
      show N.d .star o = 0 from rfl, TensorProduct.tmul_zero, smul_zero]
  obtain ⟨w, hw⟩ := hi z
    (by
      show Submodule.Quotient.mk (sumD (twoStep c) N
        (DirectSum.lof R (KoszulDG (0 : R)) T .star (e ⊗ₜ o))) = 0
      simp only [sumD, T, DirectSum.toModule_lof, LinearMap.comp_apply, hdz, map_zero,
        Submodule.Quotient.mk_zero])
    ⟨0, by
      rw [map_zero]
      show 0 = Submodule.Quotient.mk (sumMap N (resolve c)
        (DirectSum.lof R (KoszulDG (0 : R)) T .star (e ⊗ₜ o)))
      simp only [sumMap, T, DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul]
      rw [show (resolve c).app .star e = 0 from map_zero (Ideal.Quotient.mk (Ideal.span {c})),
        TensorProduct.zero_tmul, map_zero, Submodule.Quotient.mk_zero]⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hzero : L ∘ₗ sumD (twoStep c) N = 0 := by
    refine DirectSum.linearMap_ext R fun a => TensorProduct.ext' fun x y => ?_
    show L (sumD (twoStep c) N (DirectSum.lof R (KoszulDG (0 : R)) T a (x ⊗ₜ y))) = 0
    simp only [sumD, T, DirectSum.toModule_lof, LinearMap.comp_apply, tensorD,
      LinearMap.add_apply, TensorProduct.map_tmul, map_add, LinearMap.id_apply, hLv]
    show (0 : R) • (show S from y) +
      (show R × R from degreeSign (twoStep c).toComplexFamily a x).2 • (0 : S) = 0
    rw [zero_smul, smul_zero, add_zero]
  have key := congrArg ((coendRelations (twoStep c) N).liftQ L hL) hw
  change L (sumD (twoStep c) N w) = L (DirectSum.lof R (KoszulDG (0 : R)) T .star (e ⊗ₜ o)) at key
  rw [show L (sumD (twoStep c) N w) = 0 from LinearMap.congr_fun hzero w, hLv] at key
  change (0 : S) = (1 : R) • (1 : S) at key
  rw [one_smul] at key
  refine hu (Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 ?_))
  exact Ideal.Quotient.eq_zero_iff_mem.1 key.symm

/-- Over the integers `ℤ ⧸ (2)` is not flat. -/
theorem not_isFlat_two : ¬ IsFlat (zeroAction ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
  not_isFlat_cyclic (IsRegular.of_ne_zero two_ne_zero) (by decide)

/-- A derived push-forward needs the resolution to be flat: `ℤ ⧸ (2)` resolves itself by a
quasi-isomorphism, and is its own push-forward, yet it is no derived push-forward of itself. -/
theorem not_isDerivedPushforward_two :
    ¬ IsDerivedPushforward (DGSymmetricMonoidalFunctor.id ℤ (KoszulDG (0 : ℤ)))
      (𝟙 (zeroAction ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))) (zeroAction ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))
      (toRestrictId (zeroAction ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))) :=
  fun h => not_isFlat_two h.1

/-- The functor to the category with one object that sends `ε` to zero. -/
def collapse : DGSymmetricMonoidalFunctor ℚ (KoszulDG (0 : ℚ)) OnePoint where
  obj _ := OnePoint.pt
  map f := (show ℚ × ℚ from f).1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem {_ _ n f} h := OnePoint.mem_deg.2
    (or_iff_not_imp_left.2 (KoszulDG.mem_deg.1 (show
      (show ℚ × ℚ from f) ∈ KoszulDG.deg ℚ n from h)).1)
  map_d f := (show ∀ r : ℚ, 0 * r = 0 from zero_mul) (show ℚ × ℚ from f).2
  μ _ _ := (1 : ℚ)
  μ_mem _ _ := ⟨OnePoint.mem_deg.2 (Or.inl rfl), rfl⟩
  μ_natural f g := (show ∀ a b : ℚ, a * b * 1 = 1 * (a * b) from fun a b => by ring)
    (show ℚ × ℚ from f).1 (show ℚ × ℚ from g).1
  associativity _ _ _ := (show (1 : ℚ) * 1 * (1 * 1) = 1 * (1 * 1 * 1) by norm_num)
  symmetry _ _ := (show (1 : ℚ) * 1 = 1 * 1 from rfl)

/-- The quotient map `ℚ[ε] ⟶ ℚ`, into the restriction of the regular module. -/
def collapseUnit : regular (0 : ℚ) ⟶ (restrict collapse).obj OnePoint.regular :=
  { app := fun _ => LinearMap.fst ℚ ℚ ℚ
    app_mem := fun {_ p x} hx => OnePoint.mem_deg.2 (or_iff_not_imp_left.2
      (KoszulDG.mem_deg.1 (show (show ℚ × ℚ from x) ∈ KoszulDG.deg ℚ p from hx)).1)
    d_app := fun x => (show ∀ r : ℚ, 0 * r = 0 from zero_mul) (show ℚ × ℚ from x).2
    app_act := fun φ x => (show ∀ a b : ℚ, b * a = a * b from fun _ _ => mul_comm _ _)
      (show ℚ × ℚ from φ).1 (show ℚ × ℚ from x).1
    app_μ := fun x y => (show ∀ a b : ℚ, a * b = 1 * (a * b) from fun _ _ => (one_mul _).symm)
      (show ℚ × ℚ from x).1 (show ℚ × ℚ from y).1 }

/-- Along the functor that sends `ε` to zero, the derived push-forward of `ℚ[ε]` is `ℚ`. -/
theorem isDerivedPushforward_collapse :
    IsDerivedPushforward collapse (𝟙 (regular (0 : ℚ))) OnePoint.regular collapseUnit := by
  refine ⟨isFlat_regular 0, quasiIso_id _, fun E' => ⟨fun g g' h => ?_, fun φ => ?_⟩⟩
  · refine LeftModule.Hom.ext (funext fun _ => LinearMap.ext fun (r : ℚ) => ?_)
    exact congrArg (fun k : regular (0 : ℚ) ⟶ (restrict collapse).obj E' =>
      k.app KoszulDG.star ((r, 0) : ℚ × ℚ)) h
  · let incl : ℚ → (regular (0 : ℚ)).obj KoszulDG.star := fun r => ((r, 0) : ℚ × ℚ)
    refine ⟨{ app := fun _ => φ.app KoszulDG.star ∘ₗ LinearMap.inl ℚ ℚ ℚ
              app_mem := fun {_ p r} hr => φ.app_mem (x := incl r) ?_
              d_app := fun r => ?_
              app_act := fun f r => ?_
              app_μ := fun r s => ?_ }, ?_⟩
    · exact KoszulDG.mem_deg.2 ⟨(OnePoint.mem_deg.1
        (show (show ℚ from r) ∈ OnePoint.deg p from hr)).resolve_left, fun _ => rfl⟩
    · refine Eq.trans ?_ (φ.d_app (incl r))
      exact congrArg (φ.app KoszulDG.star) (Prod.ext (zero_mul _).symm rfl)
    · refine Eq.trans ?_ (φ.app_act (a := KoszulDG.star) (a' := KoszulDG.star) (incl f) (incl r))
      exact congrArg (φ.app KoszulDG.star) ((show ∀ u v : ℚ, ((u * v, 0) : ℚ × ℚ) =
        KoszulDG.mul (v, 0) (u, 0) from fun u v => by simp [KoszulDG.mul, mul_comm]) f r)
    · refine Eq.trans ?_ ((φ.app_μ (incl r) (incl s)).trans ?_)
      · exact congrArg (φ.app KoszulDG.star) ((show ∀ u v : ℚ, ((u * v, 0) : ℚ × ℚ) =
          KoszulDG.mul (u, 0) (v, 0) from fun u v => by simp [KoszulDG.mul]) r s)
      · exact E'.act_id _
    · refine LeftModule.Hom.ext (funext fun _ => LinearMap.ext fun x => ?_)
      let x₀ : ℚ × ℚ := x
      have act_one : ∀ y : ℚ × ℚ, φ.app KoszulDG.star y =
          E'.act (a := OnePoint.pt) (a' := OnePoint.pt) y.1 (φ.app KoszulDG.star (incl 1)) :=
        fun y => Eq.trans (congrArg (φ.app KoszulDG.star) (KoszulDG.one_mul y).symm)
          (φ.app_act (a := KoszulDG.star) (a' := KoszulDG.star) y (incl 1))
      exact ((act_one (x₀.1, 0)).trans (act_one x₀).symm)

end Koszul

section Exterior

open scoped AddMonoidAlgebra

/-- The map of Laurent polynomials that takes an even power `T ^ n` to `T ^ (n + s)` and an odd one
to zero. -/
def evenStep (s : ℤ) : ℚ[ℤ] →ₗ[ℚ] ℚ[ℤ] :=
  Finsupp.linearCombination ℚ (fun n : ℤ => if Even n then AddMonoidAlgebra.single (n + s) (1 : ℚ)
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The value of the map on a monomial. -/
theorem evenStep_single (s n : ℤ) (r : ℚ) : evenStep s (AddMonoidAlgebra.single n r) =
    if Even n then AddMonoidAlgebra.single (n + s) r else 0 := by
  by_cases h : Even n <;> simp [evenStep, h]

/-- A step to the odd powers has no step after it. -/
theorem evenStep_evenStep (s : ℤ) {t : ℤ} (ht : Odd t) (x : ℚ[ℤ]) :
    evenStep s (evenStep t x) = 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single n r =>
    rw [evenStep_single]
    split_ifs with h
    · rw [evenStep_single, if_neg (Int.not_even_iff_odd.2 (h.add_odd ht))]
    · exact map_zero _

/-- A step by `s` raises the degree by `s`. -/
theorem evenStep_mem {s n : ℤ} {x : ℚ[ℤ]} (hx : x ∈ AddMonoidAlgebra.grade ℚ n) :
    evenStep s x ∈ AddMonoidAlgebra.grade ℚ (n + s) := by
  rw [AddMonoidAlgebra.grade_eq_lsingle_range] at hx
  obtain ⟨r, rfl⟩ := hx
  change evenStep s (AddMonoidAlgebra.single n r) ∈ _
  rw [evenStep_single]
  split_ifs
  · exact AddMonoidAlgebra.single_mem_grade _ _
  · exact zero_mem _

/-- Multiplication by `T` contracts the differential that takes an even power to the one before. -/
theorem evenStep_homotopy (x : ℚ[ℤ]) :
    evenStep (-1) (AddMonoidAlgebra.single 1 1 * x) +
      AddMonoidAlgebra.single 1 1 * evenStep (-1) x = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, map_add, map_add, mul_add, add_add_add_comm, hx, hy]
  | single n r =>
    rw [AddMonoidAlgebra.single_mul_single, evenStep_single, evenStep_single]
    by_cases h : Even n
    · rw [if_neg (by rw [Int.not_even_iff_odd]; exact Odd.add_even odd_one h), if_pos h]
      simp
    · rw [if_pos (odd_one.add_odd (Int.not_even_iff_odd.1 h)), if_neg h]
      simp

/-- An acyclic dg module over `ℚ[ε]`: the powers of `T`, each in the degree of its exponent; `ε`
takes an even power to the next one and the differential takes it to the one before. -/
def ladder : ContravariantFunctor.{0, 0, 0, 0} ℚ (KoszulDG (0 : ℚ)) where
  obj _ := ModuleCat.of ℚ ℚ[ℤ]
  deg _ := AddMonoidAlgebra.grade ℚ
  decomposition _ := inferInstance
  d _ := evenStep (-1)
  d_mem hx := evenStep_mem hx
  d_d x := evenStep_evenStep _ (by decide) x
  act {_ _} := (LinearMap.fst ℚ ℚ ℚ).smulRight (LinearMap.id (M := ℚ[ℤ])) +
    (LinearMap.snd ℚ ℚ ℚ).smulRight (evenStep 1)
  act_mem {_ _ p q φ x} hφ hx := by
    change φ.1 • (show ℚ[ℤ] from x) + φ.2 • evenStep 1 x ∈ AddMonoidAlgebra.grade ℚ (p + q)
    obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ | h :=
      KoszulDG.deg_cases (show (show ℚ × ℚ from φ) ∈ KoszulDG.deg ℚ p from hφ)
    · rw [h, zero_smul, add_zero, zero_add]
      exact Submodule.smul_mem _ _ hx
    · rw [h, zero_smul, zero_add, add_comm 1 q]
      exact Submodule.smul_mem _ _ (evenStep_mem hx)
    · rw [h, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul, add_zero]
      exact zero_mem _
  d_act {a a' q} φ {x} hx := by
    change evenStep (-1) (φ.1 • (show ℚ[ℤ] from x) + φ.2 • evenStep 1 x) =
      φ.1 • evenStep (-1) x + φ.2 • evenStep 1 (evenStep (-1) x) +
        q.negOnePow • ((0 * φ.2) • (show ℚ[ℤ] from x) + (0 : ℚ) • evenStep 1 x)
    rw [map_add, map_smul, map_smul, evenStep_evenStep _ (by decide),
      evenStep_evenStep _ (by decide)]
    simp
  act_id x := by
    change (1 : ℚ) • (show ℚ[ℤ] from x) + (0 : ℚ) • evenStep 1 x = x
    rw [one_smul, zero_smul, add_zero]
  act_comp φ ψ x := by
    change (φ.1 * ψ.1) • (show ℚ[ℤ] from x) + (φ.1 * ψ.2 + φ.2 * ψ.1) • evenStep 1 x =
      φ.1 • (ψ.1 • (show ℚ[ℤ] from x) + ψ.2 • evenStep 1 x) +
        φ.2 • evenStep 1 (ψ.1 • (show ℚ[ℤ] from x) + ψ.2 • evenStep 1 x)
    rw [map_add, map_smul, map_smul, evenStep_evenStep _ (by decide)]
    module


/-- The constant coefficient of a Laurent polynomial. -/
def constantCoeff : ℚ[ℤ] →ₗ[ℚ] ℚ :=
  Finsupp.lapply (0 : ℤ) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- A step to the odd powers has no constant coefficient. -/
theorem constantCoeff_evenStep {s : ℤ} (hs : Odd s) (x : ℚ[ℤ]) :
    constantCoeff (evenStep s x) = 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single n r =>
    rw [evenStep_single]
    split_ifs with h
    · have h0 : n + s ≠ 0 := fun e => Int.not_even_iff_odd.2 (h.add_odd hs) (e ▸ Even.zero)
      simp [constantCoeff, h0]
    · exact map_zero _

/-- **A module that is free over the ground ring need not be flat over the category**: tensoring an
acyclic module over `ℚ[ε]` with `ℚ`, on which `ε` acts by zero, can leave homology. -/
theorem not_isFlat_trivial : ¬ IsFlat (zeroAction ℚ ℚ) := by
  classical
  intro h
  let N := zeroAction ℚ ℚ
  let g : ContravariantFunctor.Hom ladder ladder :=
    { app := fun _ => 0
      app_mem := fun _ => zero_mem _
      d_app := fun _ => by simp
      app_act := fun _ _ => by simp }
  have acyclic : ∀ x : ℚ[ℤ], evenStep (-1) x = 0 → x ∈ LinearMap.range (evenStep (-1)) :=
    fun x hx => ⟨AddMonoidAlgebra.single 1 1 * x, by
      have := evenStep_homotopy x
      rwa [hx, mul_zero, add_zero] at this⟩
  obtain ⟨-, -, hs⟩ := h ladder ladder g fun a =>
    ⟨by simp [g], fun x hx _ => acyclic x hx, fun z hz => ⟨0, map_zero _, by
      rw [map_zero, sub_zero]
      exact acyclic z hz⟩⟩
  let pairing : ∀ a, ladder.obj a →ₗ[ℚ] N.obj a →ₗ[ℚ] ℚ :=
    fun _ => (LinearMap.lsmul ℚ ℚ) ∘ₗ constantCoeff
  let L : (DirectSum (KoszulDG (0 : ℚ)) fun a => ladder.obj a ⊗[ℚ] N.obj a) →ₗ[ℚ] ℚ :=
    DirectSum.toModule ℚ _ _ fun a => TensorProduct.lift (pairing a)
  have hL : coendRelations ladder N ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, φ, x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, L, DirectSum.toModule_lof,
      TensorProduct.lift.tmul]
    exact (show ∀ (f : ℚ × ℚ) (x : ℚ[ℤ]) (y : ℚ),
      constantCoeff (f.1 • x + f.2 • evenStep 1 x) • y = constantCoeff x • (f.1 • y) from
      fun f x y => by
        rw [map_add, map_smul, map_smul, constantCoeff_evenStep odd_one, smul_zero, add_zero,
          smul_assoc, smul_comm]) φ x y
  let Λ : coendModule ladder N →ₗ[ℚ] ℚ := (coendRelations ladder N).liftQ L hL
  have hΛ : ∀ (a) (x : ladder.obj a) (y : N.obj a),
      Λ (coendClass ladder N a x y) = pairing a x y := fun a x y => by
    rw [coendClass_apply]
    simp only [Λ, Submodule.mkQ_apply, Submodule.liftQ_apply, L, DirectSum.toModule_lof,
      TensorProduct.lift.tmul]
  have hd : ∀ w, Λ (coendD ladder N w) = 0 := fun w =>
    coend_induction ladder N (C := fun w => Λ (coendD ladder N w) = 0) (by simp)
      (fun {a p q x y} hx _ => by
        rw [coendD_coendClass ladder N hx, show N.d a y = 0 from rfl, map_zero, smul_zero, add_zero,
          hΛ]
        exact (show ∀ (x : ℚ[ℤ]) (y : ℚ), constantCoeff (evenStep (-1) x) • y = 0 from fun x y => by
          rw [constantCoeff_evenStep (by decide), zero_smul]) x y)
      (fun z w hz hw => by rw [map_add, map_add, hz, hw, add_zero]) w
  have hg : ∀ w, coendMap N g w = 0 := fun w =>
    coend_induction ladder N (C := fun w => coendMap N g w = 0) (by simp)
      (fun {a p q x y} _ _ => by
        rw [coendClass_apply]
        change (coendRelations ladder N).mkQ (sumMap N g _) = 0
        simp [sumMap, g])
      (fun z w hz hw => by rw [map_add, hz, hw, add_zero]) w
  let o : N.obj .star := (1 : ℚ)
  let e : ∀ n : ℤ, ladder.obj .star := fun n => AddMonoidAlgebra.single n (1 : ℚ)
  let ε : (KoszulDG.star : KoszulDG (0 : ℚ)) ⟶ .star := ((0 : ℚ), (1 : ℚ))
  have hz : coendD ladder N (coendClass ladder N .star (e 0) o) = 0 := by
    have h1 : ladder.d .star (e 0) = ladder.act ε (e (-2)) := by
      change evenStep (-1) (AddMonoidAlgebra.single 0 1) =
        (0 : ℚ) • AddMonoidAlgebra.single (-2) 1 +
          (1 : ℚ) • evenStep 1 (AddMonoidAlgebra.single (-2) 1)
      rw [evenStep_single, evenStep_single, if_pos (by decide), if_pos (by decide)]
      simp
    rw [coendD_coendClass ladder N (p := 0) (AddMonoidAlgebra.single_mem_grade _ _), h1,
      coendClass_act, show N.act ε o = 0 from zero_mul (1 : ℚ), show N.d .star o = 0 from rfl,
      map_zero, map_zero, smul_zero, add_zero]
  obtain ⟨x, -, w, hw⟩ := hs _ hz
  have key := congrArg Λ hw
  rw [hd, hg, sub_zero, hΛ] at key
  change (0 : ℚ) = constantCoeff (AddMonoidAlgebra.single 0 1) • (1 : ℚ) at key
  simp [constantCoeff] at key

end Exterior

section OddLineTests

open scoped CategoryTheory.OddLineModel.OddPow

/-- An h-split module on infinitely many objects: its value at the object `n` is `ℚ` in degree `n`
alone, so the values at `m` and `n` multiply to that at `m + n`. -/
theorem isHSplit_powers_value :
    IsHSplit OddLineTheory.powers ∧ ∀ (a : CategoryTheory.OddLineModel.OddPow) (p : ℤ),
      OddLineTheory.powers.deg a p = if p = a.n then ⊤ else ⊥ :=
  ⟨OddLineTheory.isHSplit_powers, fun _ _ => rfl⟩

/-- Unital up to homology asks the ground ring in degree zero: the first power of an odd line is
`ℚ` in degree one. -/
theorem not_hasUnitHomology_oddLine :
    ¬ HasUnitHomology OddLineTheory.powers (⟨1⟩ : CategoryTheory.OddLineModel.OddPow) :=
  fun h => one_ne_zero ((OddLineTheory.isUnital_powers_iff _).1 h)

end OddLineTests

end

end ChainFactorization.DGModuleSanity
