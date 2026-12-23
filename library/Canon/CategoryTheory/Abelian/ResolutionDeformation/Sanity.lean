import Canon.CategoryTheory.Abelian.ResolutionDeformation
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

universe v v' u u'

open CategoryTheory Limits ZeroObject HomotopicalAlgebra
open scoped HomologicalComplex.quasiIsoHomotopical

namespace HomologicalComplex.quasiIsoHomotopical

/-- Every chain homotopy equivalence is a weak equivalence of the homotopical category of
complexes (the weak equivalences are not just the isomorphisms).
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
theorem weakEquivalence_of_homotopyEquivalence {C : Type u} [Category.{v} C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L)
    (hf : HomologicalComplex.homotopyEquivalences C c f) :
    weakEquivalences (HomologicalComplex C c) f :=
  homotopyEquivalences_le_quasiIso C c f hf

/-- The zero map `0 ⟶ ℤ[0]` in `Ch_{≥0}(Ab)` is not a weak equivalence (`H_0` is `0` vs `ℤ`).
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
theorem not_weakEquivalence_zero_single_int :
    ¬ weakEquivalences (ChainComplex (ModuleCat.{0} ℤ) ℕ)
      (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℕ) ⟶
        (ChainComplex.single₀ _).obj (ModuleCat.of ℤ ℤ)) := by
  intro h
  have hq : QuasiIso (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℕ) ⟶
      (ChainComplex.single₀ _).obj (ModuleCat.of ℤ ℤ)) := h
  have hi : IsIso (HomologicalComplex.homologyMap (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℕ) ⟶
      (ChainComplex.single₀ _).obj (ModuleCat.of ℤ ℤ)) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 0).1 (hq.quasiIsoAt 0)
  rw [HomologicalComplex.homologyMap_zero] at hi
  have key : ∀ {X Y : ModuleCat.{0} ℤ}, IsIso (0 : X ⟶ Y) → IsZero Y := fun {X Y} _ =>
    (IsZero.iff_id_eq_zero Y).2 (by rw [← IsIso.inv_hom_id (0 : X ⟶ Y), comp_zero])
  have hz := key hi
  have hZ : IsZero (ModuleCat.of ℤ ℤ) := hz.of_iso
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).symm
  have : Subsingleton ℤ := (ModuleCat.isZero_iff_subsingleton).1 hZ
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)

end HomologicalComplex.quasiIsoHomotopical

/-- `ℤ/2` is not a projective abelian group: a section of `ℤ ↠ ℤ/2` would send `1` to an
element `x` of `ℤ` with `2x = 0`.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
theorem not_projective_zmod_two : ¬ Projective (ModuleCat.of ℤ (ZMod 2)) := by
  intro hP
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have : Epi f := (ModuleCat.epi_iff_surjective f).2 fun y => by
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := 2) y
    exact ⟨x, hx⟩
  have hg := Projective.factorThru_comp (𝟙 (ModuleCat.of ℤ (ZMod 2))) f
  set g := Projective.factorThru (𝟙 (ModuleCat.of ℤ (ZMod 2))) f
  obtain ⟨x, hx⟩ : ∃ x : ℤ, g.hom (1 : ZMod 2) = x := ⟨_, rfl⟩
  have h1 : ((x : ℤ) : ZMod 2) = 1 := by
    rw [← hx]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) 1
  have h2 : (2 : ℤ) • g.hom (1 : ZMod 2) = 0 := by
    rw [← map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  have h3 : (2 : ℤ) * x = 0 := by
    rw [← hx]
    exact h2
  rw [show x = 0 by omega, Int.cast_zero] at h1
  exact absurd h1 (by decide)

/-- `ℤ` is not an injective abelian group: an extension of `𝟙` along `2 : ℤ ↪ ℤ` would send `2`
to `1`.
Catalogue: ht-con-taking-injective-resolutions-as-a-right-deformation-on-cocha. -/
theorem not_injective_int : ¬ Injective (ModuleCat.of ℤ ℤ) := by
  intro hI
  let φ : ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun x => 2 * x
      map_add' := fun x y => mul_add 2 x y
      map_smul' := fun r x => by
        simp only [smul_eq_mul, RingHom.id_apply]
        exact mul_left_comm 2 r x }
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom φ
  have : Mono f := (ModuleCat.mono_iff_injective f).2 fun a b h =>
    mul_right_injective₀ (show (2 : ℤ) ≠ 0 by decide) h
  have hg := Injective.comp_factorThru (𝟙 (ModuleCat.of ℤ ℤ)) f
  set g := Injective.factorThru (𝟙 (ModuleCat.of ℤ ℤ)) f
  have h1 : g.hom (2 * 1) = 1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) 1
  rw [← smul_eq_mul, map_smul, smul_eq_mul] at h1
  obtain ⟨x, hx⟩ : ∃ x : ℤ, g.hom 1 = x := ⟨_, rfl⟩
  have h2 : (2 : ℤ) * x = 1 := by
    rw [← hx]
    exact h1
  omega

namespace HomotopicalAlgebra.ProjectiveResolutionDeformation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A functorial choice of projective resolutions resolves every object in Mathlib's sense: `Q`
applied to `A[0]`, with `q`, is a `ProjectiveResolution A`.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
theorem nonempty_projectiveResolution (P : ProjectiveResolutionDeformation C) (A : C) :
    Nonempty (ProjectiveResolution A) :=
  ⟨{ complex := P.functor.obj ((ChainComplex.single₀ C).obj A)
     projective := P.projective _
     π := P.ι.app _
     quasiIso := P.weakEquivalence_ι_app _ }⟩

/-- Non-instance: in `Ch_{≥0}(Ab)` the resolution map `q` at `ℤ/2[0]` is never an isomorphism,
so the identity left deformation is not a functorial projective resolution.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
theorem not_isIso_ι_app_single_zmod_two (P : ProjectiveResolutionDeformation (ModuleCat.{0} ℤ)) :
    ¬ IsIso (P.ι.app ((ChainComplex.single₀ _).obj (ModuleCat.of ℤ (ZMod 2)))) := by
  intro h
  exact not_projective_zmod_two (Projective.of_iso
    ((HomologicalComplex.eval _ _ 0).mapIso (@asIso _ _ _ _ _ h)) (P.projective _ 0))

/-- Degenerate case: over a field every module is projective, so the identity left deformation
of `Ch_{≥0}(Vect_K)` is a functorial projective resolution.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
theorem nonempty_of_field (K : Type) [Field K] :
    Nonempty (ProjectiveResolutionDeformation (ModuleCat.{0} K)) :=
  ⟨{ functor := 𝟭 _
     ι := 𝟙 _
     weakEquivalence_ι_app := fun X => (weakEquivalences _).id_mem X
     projective := fun X n => ModuleCat.projective_of_free (Module.Free.chooseBasis K (X.X n)) }⟩

end HomotopicalAlgebra.ProjectiveResolutionDeformation

namespace HomotopicalAlgebra.InjectiveResolutionDeformation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A functorial choice of injective resolutions resolves every object in Mathlib's sense: `R`
applied to `A[0]`, with `r`, is an `InjectiveResolution A`.
Catalogue: ht-con-taking-injective-resolutions-as-a-right-deformation-on-cocha. -/
theorem nonempty_injectiveResolution (I : InjectiveResolutionDeformation C) (A : C) :
    Nonempty (InjectiveResolution A) :=
  ⟨{ cocomplex := I.functor.obj ((CochainComplex.single₀ C).obj A)
     injective := I.injective _
     ι := I.ι.app _
     quasiIso := I.weakEquivalence_ι_app _ }⟩

/-- Non-instance: in `Ch^{≥0}(Ab)` the resolution map `r` at `ℤ[0]` is never an isomorphism,
so the identity right deformation is not a functorial injective resolution.
Catalogue: ht-con-taking-injective-resolutions-as-a-right-deformation-on-cocha. -/
theorem not_isIso_ι_app_single_int (I : InjectiveResolutionDeformation (ModuleCat.{0} ℤ)) :
    ¬ IsIso (I.ι.app ((CochainComplex.single₀ _).obj (ModuleCat.of ℤ ℤ))) := by
  intro h
  exact not_injective_int (Injective.of_iso
    ((HomologicalComplex.eval _ _ 0).mapIso (@asIso _ _ _ _ _ h)).symm (I.injective _ 0))

/-- Degenerate case: over a field every module is injective (a field is a semisimple ring), so
the identity right deformation of `Ch^{≥0}(Vect_K)` is a functorial injective resolution.
Catalogue: ht-con-taking-injective-resolutions-as-a-right-deformation-on-cocha. -/
theorem nonempty_of_field (K : Type) [Field K] :
    Nonempty (InjectiveResolutionDeformation (ModuleCat.{0} K)) :=
  ⟨{ functor := 𝟭 _
     ι := 𝟙 _
     weakEquivalence_ι_app := fun X => (weakEquivalences _).id_mem X
     injective := fun X n =>
       have := Module.injective_of_isSemisimpleRing K (X.X n)
       Module.injective_object_of_injective_module K (X.X n) }⟩

end HomotopicalAlgebra.InjectiveResolutionDeformation

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Agreement with Mathlib: `L_n F (A)` computed with any functorial projective resolution is
isomorphic to Mathlib's `(F.leftDerived n).obj A`.
Catalogue: ht-con-left-derived-functor-classical-homological-algebra-sense. -/
theorem nonempty_classicalLeftDerived_obj_iso_leftDerived [HasProjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (P : ProjectiveResolutionDeformation C) (n : ℕ) (A : C) :
    Nonempty ((F.classicalLeftDerived P n).obj A ≅ (F.leftDerived n).obj A) :=
  ⟨(ProjectiveResolution.isoLeftDerivedObj
    { complex := P.functor.obj ((ChainComplex.single₀ C).obj A)
      projective := P.projective _
      π := P.ι.app _
      quasiIso := P.weakEquivalence_ι_app _ } F n).symm⟩

/-- The classical left derived functors of the identity vanish in positive degrees:
`L_{n+1}(𝟭)(A) = 0`.
Catalogue: ht-con-left-derived-functor-classical-homological-algebra-sense. -/
theorem isZero_classicalLeftDerived_id_succ (P : ProjectiveResolutionDeformation C) (n : ℕ)
    (A : C) : IsZero (((𝟭 C).classicalLeftDerived P (n + 1)).obj A) := by
  have hq : QuasiIso (P.ι.app ((ChainComplex.single₀ C).obj A)) := P.weakEquivalence_ι_app _
  have := hq.quasiIsoAt (n + 1)
  exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0 A
      (n + 1) (by omega))
    ((HomologicalComplex.homologyFunctor C _ (n + 1)).mapIso
      ((Functor.mapHomologicalComplexIdIso C _).app _) ≪≫
      isoOfQuasiIsoAt (P.ι.app _) (n + 1))

/-- The zeroth classical left derived functor of the identity is the identity on objects:
`L_0(𝟭)(A) ≅ A`.
Catalogue: ht-con-left-derived-functor-classical-homological-algebra-sense. -/
theorem nonempty_classicalLeftDerived_id_zero (P : ProjectiveResolutionDeformation C) (A : C) :
    Nonempty (((𝟭 C).classicalLeftDerived P 0).obj A ≅ A) := by
  have hq : QuasiIso (P.ι.app ((ChainComplex.single₀ C).obj A)) := P.weakEquivalence_ι_app _
  have := hq.quasiIsoAt 0
  exact ⟨(HomologicalComplex.homologyFunctor C _ 0).mapIso
      ((Functor.mapHomologicalComplexIdIso C _).app _) ≪≫
      isoOfQuasiIsoAt (P.ι.app _) 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 A⟩

end CategoryTheory.Functor

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ)

/-- `τ_{≥0} K` has the cycles `Z_0 K` in degree `0`.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
theorem nonempty_truncGE_zero_X_zero_iso_cycles : Nonempty ((K.truncGE 0).X 0 ≅ K.cycles 0) :=
  ⟨HomologicalComplex.truncLEXIsoCycles K (ComplexShape.embeddingDownIntGE 0) (i := 0)
    (by simp) (ComplexShape.Embedding.boundaryLE _ (k' := -1)
      (by simp only [ComplexShape.embeddingDownIntGE_f, ComplexShape.down_Rel]; omega)
      (fun i => by simp only [ComplexShape.embeddingDownIntGE_f]; omega))⟩

/-- `τ_{≥0} K` vanishes in degree `-1`.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
theorem isZero_truncGE_zero_X_neg_one : IsZero ((K.truncGE 0).X (-1)) :=
  HomologicalComplex.isZero_X_of_isStrictlySupported _ (ComplexShape.embeddingDownIntGE 0) (-1)
    (fun i => by simp only [ComplexShape.embeddingDownIntGE_f]; omega)

/-- The inclusion `τ_{≥0} K ⟶ K` induces an isomorphism on `H_0`.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
theorem quasiIsoAt_ιTruncLE_truncGE_zero :
    QuasiIsoAt (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingDownIntGE 0) :
      K.truncGE 0 ⟶ K) 0 :=
  HomologicalComplex.quasiIsoAt_ιTruncLE K _ (j := 0) (by simp)

/-- `τ_{≤0} K` has `K_0 / B_0` (the opcycles) in degree `0`.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
theorem nonempty_truncLE_zero_X_zero_iso_opcycles :
    Nonempty ((K.truncLE 0).X 0 ≅ K.opcycles 0) :=
  ⟨HomologicalComplex.truncGEXIsoOpcycles K (ComplexShape.embeddingDownIntLE 0) (i := 0)
    (by simp) (ComplexShape.Embedding.boundaryGE _ (i' := 1)
      (by simp only [ComplexShape.embeddingDownIntLE_f, ComplexShape.down_Rel]; omega)
      (fun i => by simp only [ComplexShape.embeddingDownIntLE_f]; omega))⟩

/-- `τ_{≤0} K` vanishes in degree `1`.
Catalogue: ht-con-truncation-of-a-chain-complex-2. -/
theorem isZero_truncLE_zero_X_one : IsZero ((K.truncLE 0).X 1) :=
  HomologicalComplex.isZero_X_of_isStrictlySupported _ (ComplexShape.embeddingDownIntLE 0) 1
    (fun i => by simp only [ComplexShape.embeddingDownIntLE_f]; omega)

end ChainComplex

namespace HomotopicalAlgebra.ResolutionDeformationPrep

noncomputable section

namespace FreeResolution

variable {R : Type} [Ring R]

/-- A stage of the free resolution over a module `M`: a set of generators, their images in `M`
and a submodule of cycles of the free module on the generators. -/
structure Stage (M : ModuleCat.{0} R) where
  /-- The generators. -/
  G : Type
  /-- The image in `M` of each generator. -/
  e : G → M
  /-- The cycles. -/
  Z : Submodule R (G →₀ R)

/-- The generators of the stage after `s` over `N`, along `δ : N ⟶ M`: the pairs `(y, z)` with
`z` a cycle of `s` and `δ y = e z`. -/
abbrev Stage.Gen {M N : ModuleCat.{0} R} (δ : N ⟶ M) (s : Stage M) : Type :=
  {p : N × s.Z // δ p.1 = Finsupp.linearCombination R s.e p.2.1}

/-- The differential of a stage built from `s`: a generator `(y, z)` goes to `z`. -/
def Stage.nextD {M N : ModuleCat.{0} R} (δ : N ⟶ M) (s : Stage M) :
    (s.Gen δ →₀ R) →ₗ[R] (s.G →₀ R) :=
  Finsupp.linearCombination R (fun p => p.1.2.1)

/-- The next stage over `N`, along `δ : N ⟶ M`. -/
abbrev Stage.next {M N : ModuleCat.{0} R} (δ : N ⟶ M) (s : Stage M) : Stage N where
  G := s.Gen δ
  e p := p.1.1
  Z := LinearMap.ker (s.nextD δ)

variable (K : ChainComplex (ModuleCat.{0} R) ℕ)

/-- The stages of the resolution of `K`. -/
abbrev stage (n : ℕ) : Stage (K.X n) :=
  Nat.rec (motive := fun n => Stage (K.X n)) ⟨K.X 0, id, ⊤⟩
    (fun n s => s.next (K.d (n + 1) n)) n

/-- The differential `Q_{n+1} ⟶ Q_n`. -/
def d (n : ℕ) :
    ModuleCat.of R ((stage K (n + 1)).G →₀ R) ⟶ ModuleCat.of R ((stage K n).G →₀ R) :=
  ModuleCat.ofHom ((stage K n).nextD (K.d (n + 1) n))

lemma mem_Z_succ (n : ℕ) (x : (stage K (n + 1)).G →₀ R) :
    x ∈ (stage K (n + 1)).Z ↔ (d K n).hom x = 0 := Iff.rfl

lemma d_single (n : ℕ) (p : (stage K (n + 1)).G) :
    (d K n).hom (Finsupp.single p 1) = p.1.2.1 := by
  exact (Finsupp.linearCombination_single R 1 p).trans (one_smul R _)

/-- The complex `Q K`. -/
abbrev complex : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R ((stage K n).G →₀ R)) (d K) (fun n => by
    ext1
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      Finsupp.lsingle_apply, LinearMap.zero_apply]
    rw [d_single]
    exact p.1.2.2)

lemma complex_d (n : ℕ) : (complex K).d (n + 1) n = d K n :=
  ChainComplex.of_d (fun n => ModuleCat.of R ((stage K n).G →₀ R)) (d K) n

/-- The augmentation `q : Q K ⟶ K`. -/
def augment : complex K ⟶ K :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (Finsupp.linearCombination R (stage K n).e))
    (fun n => by
      rw [complex_d]
      ext1
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
      change K.d (n + 1) n (Finsupp.linearCombination R _ (Finsupp.single p 1)) =
        Finsupp.linearCombination R (stage K n).e ((d K n).hom (Finsupp.single p 1))
      rw [d_single]
      exact ((congrArg _ ((Finsupp.linearCombination_single R 1 p).trans
        (one_smul R _))).trans p.2))

lemma augment_f_single (n : ℕ) (g : (stage K n).G) :
    ((augment K).f n).hom (Finsupp.single g 1) = (stage K n).e g := by
  exact (Finsupp.linearCombination_single R 1 g).trans (one_smul R _)

/-- A map of stages over `φ`: a map of generators compatible with the images and the cycles. -/
structure StageHom {M N : ModuleCat.{0} R} (φ : M ⟶ N) (s : Stage M) (t : Stage N) where
  /-- The map of generators. -/
  g : s.G → t.G
  e_g (x : s.G) : t.e (g x) = φ (s.e x)
  Z_le (x : s.G →₀ R) (hx : x ∈ s.Z) : Finsupp.mapDomain g x ∈ t.Z

variable {M N M' N' : ModuleCat.{0} R} {φ : M ⟶ N} {φ' : M' ⟶ N'}
  {δ : M' ⟶ M} {δ' : N' ⟶ N} {s : Stage M} {t : Stage N}

/-- The generator map of the next stages. -/
def StageHom.nextG (comm : φ' ≫ δ' = δ ≫ φ) (h : StageHom φ s t) :
    s.Gen δ → t.Gen δ' := fun p =>
  ⟨(φ' p.1.1, ⟨Finsupp.mapDomain h.g p.1.2.1, h.Z_le _ p.1.2.2⟩), by
    change δ' (φ' p.1.1) = _
    rw [← ConcreteCategory.comp_apply, comm, ConcreteCategory.comp_apply, p.2,
      Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    exact congrArg (fun v => Finsupp.linearCombination R v _) (funext fun x => (h.e_g x).symm)⟩

lemma StageHom.nextD_mapDomain (comm : φ' ≫ δ' = δ ≫ φ) (h : StageHom φ s t)
    (x : s.Gen δ →₀ R) :
    t.nextD δ' (Finsupp.mapDomain (h.nextG comm) x) = Finsupp.mapDomain h.g (s.nextD δ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add, Finsupp.mapDomain_add]
  | single a b =>
    rw [Finsupp.mapDomain_single]
    simp only [Stage.nextD, Finsupp.linearCombination_single, Finsupp.mapDomain_smul]
    rfl

/-- The map of the next stages. -/
def StageHom.next (comm : φ' ≫ δ' = δ ≫ φ) (h : StageHom φ s t) :
    StageHom φ' (s.next δ) (t.next δ') where
  g := h.nextG comm
  e_g _ := rfl
  Z_le x hx := by
    change t.nextD δ' _ = 0
    rw [h.nextD_mapDomain comm]
    change s.nextD δ x = 0 at hx
    rw [hx, Finsupp.mapDomain_zero]

variable {K} {L L' : ChainComplex (ModuleCat.{0} R) ℕ}

/-- The maps of stages induced by a chain map. -/
def stageMap (f : K ⟶ L) (n : ℕ) : StageHom (f.f n) (stage K n) (stage L n) :=
  Nat.rec (motive := fun n => StageHom (f.f n) (stage K n) (stage L n))
    ⟨fun x => f.f 0 x, fun _ => rfl, fun _ _ => Submodule.mem_top⟩
    (fun n h => h.next (f.comm (n + 1) n)) n

lemma stageMap_succ_g (f : K ⟶ L) (n : ℕ) :
    (stageMap f (n + 1)).g = (stageMap f n).nextG (f.comm (n + 1) n) := rfl

lemma stageMap_id (n : ℕ) : (stageMap (𝟙 K) n).g = id := by
  induction n with
  | zero => funext x; rfl
  | succ n ih =>
    funext p
    rw [stageMap_succ_g]
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    change Finsupp.mapDomain (stageMap (𝟙 K) n).g p.1.2.1 = p.1.2.1
    rw [ih, Finsupp.mapDomain_id]

lemma stageMap_comp (f : K ⟶ L) (f' : L ⟶ L') (n : ℕ) :
    (stageMap (f ≫ f') n).g = (stageMap f' n).g ∘ (stageMap f n).g := by
  induction n with
  | zero => funext x; rfl
  | succ n ih =>
    funext p
    rw [stageMap_succ_g, stageMap_succ_g, stageMap_succ_g]
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    change Finsupp.mapDomain (stageMap (f ≫ f') n).g p.1.2.1 =
      Finsupp.mapDomain (stageMap f' n).g (Finsupp.mapDomain (stageMap f n).g p.1.2.1)
    rw [ih, Finsupp.mapDomain_comp]

/-- The chain map `Q f : Q K ⟶ Q L`. -/
def complexMap (f : K ⟶ L) : complex K ⟶ complex L :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (Finsupp.lmapDomain R R (stageMap f n).g))
    (fun n => by
      rw [complex_d, complex_d]
      ext1
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
      exact (stageMap f n).nextD_mapDomain (f.comm (n + 1) n) _)

/-- The functor `Q`. -/
def functor : ChainComplex (ModuleCat.{0} R) ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ where
  obj := complex
  map := complexMap
  map_id K := by
    ext n : 2
    change Finsupp.lmapDomain R R (stageMap (𝟙 K) n).g = LinearMap.id
    rw [stageMap_id, Finsupp.lmapDomain_id]
  map_comp f f' := by
    ext n : 2
    change Finsupp.lmapDomain R R (stageMap (f ≫ f') n).g =
      Finsupp.lmapDomain R R (stageMap f' n).g ∘ₗ Finsupp.lmapDomain R R (stageMap f n).g
    rw [stageMap_comp, Finsupp.lmapDomain_comp]

/-- The natural augmentation `q : Q ⟹ 𝟭`. -/
def augmentNat : functor (R := R) ⟶ 𝟭 _ where
  app := augment
  naturality K L f := by
    ext n : 2
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change ((augment L).f n).hom (Finsupp.mapDomain _ (Finsupp.single x 1)) =
      f.f n (((augment K).f n).hom (Finsupp.single x 1))
    rw [Finsupp.mapDomain_single, augment_f_single, augment_f_single]
    exact (stageMap f n).e_g x

/-- The free module on the elements of `A`, covering `A`. -/
abbrev cover (A : ModuleCat.{0} R) : ModuleCat.{0} R := ModuleCat.of R (A →₀ R)

/-- The projection of `cover A` onto `A`. -/
def coverπ (A : ModuleCat.{0} R) : cover A ⟶ A :=
  ModuleCat.ofHom (Finsupp.linearCombination R id)

instance (A : ModuleCat.{0} R) : Epi (coverπ A) :=
  (ModuleCat.epi_iff_surjective _).2 fun a =>
    ⟨Finsupp.single a 1, (Finsupp.linearCombination_single R 1 a).trans (one_smul R a)⟩

lemma coverπ_single (A : ModuleCat.{0} R) (a : A) : (coverπ A).hom (Finsupp.single a 1) = a :=
  (Finsupp.linearCombination_single R 1 a).trans (one_smul R a)

lemma next_down (j : ℕ) : (ComplexShape.down ℕ).next j = j - 1 := by
  cases j with
  | zero => exact ChainComplex.next_nat_zero
  | succ m => exact ChainComplex.next_nat_succ m

lemma mem_Z_of {j : ℕ} (x : (stage K j).G →₀ R) (h : ((complex K).d j (j - 1)).hom x = 0) :
    x ∈ (stage K j).Z := by
  cases j with
  | zero => exact Submodule.mem_top
  | succ m =>
    rw [Nat.add_sub_cancel, complex_d] at h
    exact h

variable (K) in
lemma mono_homologyMap_augment (j : ℕ) :
    Mono (HomologicalComplex.homologyMap (augment K) j) := by
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ (j + 1) j (j - 1)
    (ChainComplex.prev ℕ j) (next_down j)]
  intro A x₂ hx₂ y₁ fac
  have hZ (a : A) : x₂ a ∈ (stage K j).Z := by
    refine mem_Z_of (x₂ a) ?_
    have := ConcreteCategory.congr_hom hx₂ a
    simpa using this
  have hd (a : A) : K.d (j + 1) j (y₁ a) = Finsupp.linearCombination R (stage K j).e (x₂ a) :=
    (ConcreteCategory.congr_hom fac a).symm
  let gen (a : A) : (stage K (j + 1)).G := ⟨(y₁ a, ⟨x₂ a, hZ a⟩), hd a⟩
  refine ⟨cover A, coverπ A, inferInstance,
    ModuleCat.ofHom (Finsupp.linearCombination R fun a => Finsupp.single (gen a) 1), ?_⟩
  rw [complex_d]
  ext1
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  change x₂ ((coverπ A).hom (Finsupp.single a 1)) =
    (d K j).hom (Finsupp.linearCombination R _ (Finsupp.single a 1))
  rw [coverπ_single, Finsupp.linearCombination_single, one_smul, d_single]

variable (K) in
lemma epi_homologyMap_augment (j : ℕ) :
    Epi (HomologicalComplex.homologyMap (augment K) j) := by
  rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ (j + 1) j (j - 1)
    (ChainComplex.prev ℕ j) (next_down j)]
  intro A y₂ hy₂
  cases j with
  | zero =>
    refine ⟨cover A, coverπ A, inferInstance,
      ModuleCat.ofHom (Finsupp.linearCombination R fun a =>
        Finsupp.single (y₂ a : (stage K 0).G) 1),
      by rw [(complex K).shape 0 (0 - 1) (by simp), Limits.comp_zero], 0, ?_⟩
    rw [Limits.zero_comp, add_zero]
    ext1
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change y₂ ((coverπ A).hom (Finsupp.single a 1)) =
      ((augment K).f 0).hom (Finsupp.linearCombination R _ (Finsupp.single a 1))
    rw [coverπ_single, Finsupp.linearCombination_single, one_smul, augment_f_single]
    rfl
  | succ m =>
    have hd (a : A) : K.d (m + 1) m (y₂ a) =
        Finsupp.linearCombination R (stage K m).e
          ((0 : (stage K m).Z) : (stage K m).G →₀ R) := by
      have := ConcreteCategory.congr_hom hy₂ a
      simpa using this
    let gen (a : A) : (stage K (m + 1)).G := ⟨(y₂ a, 0), hd a⟩
    refine ⟨cover A, coverπ A, inferInstance,
      ModuleCat.ofHom (Finsupp.linearCombination R fun a => Finsupp.single (gen a) 1), ?_, 0, ?_⟩
    · rw [Nat.add_sub_cancel, complex_d]
      ext1
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change (d K m).hom (Finsupp.linearCombination R _ (Finsupp.single a 1)) = 0
      rw [Finsupp.linearCombination_single, one_smul, d_single]
      rfl
    · rw [Limits.zero_comp, add_zero]
      ext1
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change y₂ ((coverπ A).hom (Finsupp.single a 1)) =
        ((augment K).f (m + 1)).hom (Finsupp.linearCombination R _ (Finsupp.single a 1))
      rw [coverπ_single, Finsupp.linearCombination_single, one_smul, augment_f_single]

variable (K) in
lemma quasiIso_augment : QuasiIso (augment K) where
  quasiIsoAt j := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := mono_homologyMap_augment K j
    have := epi_homologyMap_augment K j
    exact isIso_of_mono_of_epi _

end FreeResolution

namespace CofreeResolution

open FreeResolution

/-- The circle `ℚ/ℤ`, an injective cogenerator of abelian groups. -/
abbrev T : Type := AddCircle (1 : ℚ)

instance : Module.Injective ℤ T := (Module.Baer.of_divisible T).injective

/-- An additive map between `ℤ`-modules, as a `ℤ`-linear map for the given module structures. -/
def toLin {M N : Type} [AddCommGroup M] {_ : Module ℤ M} [AddCommGroup N] {_ : Module ℤ N}
    (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' n x := by simpa using map_intCast_smul f ℤ ℤ n x

/-- Characters separate a point from a submodule. -/
lemma exists_char {M : Type} [AddCommGroup M] [Module ℤ M] (S : Submodule ℤ M) {x : M}
    (hx : x ∉ S) : ∃ χ : M →ₗ[ℤ] T, (∀ y ∈ S, χ y = 0) ∧ χ x ≠ 0 := by
  have h0 : S.mkQ x ≠ 0 := by rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h0
  refine ⟨toLin (c.comp S.mkQ.toAddMonoidHom), fun y hy => ?_, hc⟩
  change c (S.mkQ y) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hy, map_zero]

/-- A stage of the cofree resolution over a module `M`: a set of cogenerators, their characters
of `M`, and a submodule of admissible characters of the product of circles on the cogenerators
(those killing the boundaries). -/
structure Stage (M : ModuleCat.{0} ℤ) where
  /-- The cogenerators. -/
  G : Type
  /-- The character of `M` of each cogenerator. -/
  c : G → (M →ₗ[ℤ] T)
  /-- The admissible characters. -/
  Z : Submodule ℤ ((G → T) →ₗ[ℤ] T)

/-- The coaugmentation of a stage: `y ↦ (g ↦ c g y)`. -/
def Stage.r {M : ModuleCat.{0} ℤ} (s : Stage M) : M →ₗ[ℤ] (s.G → T) := LinearMap.pi s.c

/-- The cogenerators of the stage after `s` over `N`, along `δ : M ⟶ N`: the pairs `(α, β)` of
a character `α` of `N` and an admissible `β` with `α ∘ δ = β ∘ r`. -/
abbrev Stage.Gen {M N : ModuleCat.{0} ℤ} (δ : M ⟶ N) (s : Stage M) : Type :=
  {p : (N →ₗ[ℤ] T) × s.Z // p.1 ∘ₗ δ.hom = (p.2 : (s.G → T) →ₗ[ℤ] T) ∘ₗ s.r}

/-- The differential of the next stage: `x ↦ ((α, β) ↦ β x)`. -/
def Stage.nextD {M N : ModuleCat.{0} ℤ} (δ : M ⟶ N) (s : Stage M) :
    (s.G → T) →ₗ[ℤ] (s.Gen δ → T) :=
  LinearMap.pi fun p => (p.1.2 : (s.G → T) →ₗ[ℤ] T)

/-- The characters killing the image of `f`. -/
def annihilator {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) : Submodule ℤ (B →ₗ[ℤ] T) where
  carrier := {χ | χ ∘ₗ f = 0}
  zero_mem' := LinearMap.zero_comp f
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [LinearMap.add_comp, ha, hb, add_zero]
  smul_mem' n a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [LinearMap.smul_comp, ha, smul_zero]

lemma mem_annihilator {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (χ : B →ₗ[ℤ] T) : χ ∈ annihilator f ↔ ∀ a, χ (f a) = 0 :=
  ⟨fun h a => LinearMap.congr_fun h a, fun h => LinearMap.ext h⟩

/-- The next stage over `N`, along `δ : M ⟶ N`. -/
abbrev Stage.next {M N : ModuleCat.{0} ℤ} (δ : M ⟶ N) (s : Stage M) : Stage N where
  G := s.Gen δ
  c p := p.1.1
  Z := annihilator (s.nextD δ)

variable (K : CochainComplex (ModuleCat.{0} ℤ) ℕ)

/-- The stages of the resolution of `K`. -/
abbrev stage (n : ℕ) : Stage (K.X n) :=
  Nat.rec (motive := fun n => Stage (K.X n)) ⟨K.X 0 →ₗ[ℤ] T, id, ⊤⟩
    (fun n s => s.next (K.d n (n + 1))) n

/-- The differential `R^n ⟶ R^{n+1}`. -/
def d (n : ℕ) :
    ModuleCat.of ℤ ((stage K n).G → T) ⟶ ModuleCat.of ℤ ((stage K (n + 1)).G → T) :=
  ModuleCat.ofHom ((stage K n).nextD (K.d n (n + 1)))

lemma d_apply (n : ℕ) (x : (stage K n).G → T) (p : (stage K (n + 1)).G) :
    (d K n).hom x p = (p.1.2 : ((stage K n).G → T) →ₗ[ℤ] T) x := rfl

/-- The complex `R K`. -/
abbrev complex : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ ((stage K n).G → T)) (d K) (fun n => by
    ext x p
    exact LinearMap.congr_fun p.1.2.2 x)

lemma complex_d (n : ℕ) : (complex K).d n (n + 1) = d K n :=
  CochainComplex.of_d (fun n => ModuleCat.of ℤ ((stage K n).G → T)) (d K) n

/-- The coaugmentation `r : K ⟶ R K`. -/
def coaugment : K ⟶ complex K :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (stage K n).r) (fun n => by
    rw [complex_d]
    ext y p
    exact (LinearMap.congr_fun p.2 y).symm)

lemma coaugment_apply (n : ℕ) (y : K.X n) (g : (stage K n).G) :
    ((coaugment K).f n).hom y g = (stage K n).c g y := rfl

/-- A map of stages over `φ`: a map of cogenerators (contravariant) compatible with the
characters and the admissible characters. -/
structure StageHom {M N : ModuleCat.{0} ℤ} (φ : M ⟶ N) (s : Stage M) (t : Stage N) where
  /-- The map of cogenerators. -/
  h : t.G → s.G
  c_h (g : t.G) : s.c (h g) = t.c g ∘ₗ φ.hom
  Z_le (β) (hβ : β ∈ t.Z) : β ∘ₗ LinearMap.funLeft ℤ T h ∈ s.Z

variable {M N M' N' : ModuleCat.{0} ℤ} {φ : M ⟶ N} {φ' : M' ⟶ N'}
  {δ : M ⟶ M'} {δ' : N ⟶ N'} {s : Stage M} {t : Stage N}

lemma StageHom.funLeft_r (hh : StageHom φ s t) :
    LinearMap.funLeft ℤ T hh.h ∘ₗ s.r = t.r ∘ₗ φ.hom := by
  ext y g
  exact LinearMap.congr_fun (hh.c_h g) y

/-- The cogenerator map of the next stages. -/
def StageHom.nextH (comm : φ ≫ δ' = δ ≫ φ') (hh : StageHom φ s t) :
    t.Gen δ' → s.Gen δ := fun p =>
  ⟨(p.1.1 ∘ₗ φ'.hom,
      ⟨(p.1.2 : (t.G → T) →ₗ[ℤ] T) ∘ₗ LinearMap.funLeft ℤ T hh.h,
        hh.Z_le _ p.1.2.2⟩), by
    change p.1.1 ∘ₗ φ'.hom ∘ₗ δ.hom = (p.1.2 : (t.G → T) →ₗ[ℤ] T) ∘ₗ
      (LinearMap.funLeft ℤ T hh.h ∘ₗ s.r)
    rw [hh.funLeft_r, ← ModuleCat.hom_comp, ← comm, ModuleCat.hom_comp,
      ← LinearMap.comp_assoc, p.2, LinearMap.comp_assoc]⟩

lemma StageHom.funLeft_nextD (comm : φ ≫ δ' = δ ≫ φ') (hh : StageHom φ s t) :
    LinearMap.funLeft ℤ T (hh.nextH comm) ∘ₗ s.nextD δ =
      t.nextD δ' ∘ₗ LinearMap.funLeft ℤ T hh.h := by
  ext x p
  rfl

/-- The map of the next stages. -/
def StageHom.next (comm : φ ≫ δ' = δ ≫ φ') (hh : StageHom φ s t) :
    StageHom φ' (s.next δ) (t.next δ') where
  h := hh.nextH comm
  c_h _ := rfl
  Z_le β hβ := by
    change _ ∘ₗ _ = 0 at hβ
    change _ ∘ₗ _ = 0
    rw [LinearMap.comp_assoc, hh.funLeft_nextD comm, ← LinearMap.comp_assoc, hβ,
      LinearMap.zero_comp]

variable {K} {L L' : CochainComplex (ModuleCat.{0} ℤ) ℕ}

/-- The maps of stages induced by a cochain map. -/
def stageMap (f : K ⟶ L) (n : ℕ) : StageHom (f.f n) (stage K n) (stage L n) :=
  Nat.rec (motive := fun n => StageHom (f.f n) (stage K n) (stage L n))
    ⟨fun α => α ∘ₗ (f.f 0).hom, fun _ => rfl, fun _ _ => Submodule.mem_top⟩
    (fun n hh => hh.next (f.comm n (n + 1))) n

lemma stageMap_succ_h (f : K ⟶ L) (n : ℕ) :
    (stageMap f (n + 1)).h = (stageMap f n).nextH (f.comm n (n + 1)) := rfl

lemma stageMap_id (n : ℕ) : (stageMap (𝟙 K) n).h = id := by
  induction n with
  | zero => funext x; exact LinearMap.ext fun _ => rfl
  | succ n ih =>
    funext p
    rw [stageMap_succ_h]
    refine Subtype.ext (Prod.ext (LinearMap.ext fun _ => rfl) (Subtype.ext ?_))
    change (p.1.2 : ((stage K n).G → T) →ₗ[ℤ] T) ∘ₗ
      LinearMap.funLeft ℤ T (stageMap (𝟙 K) n).h = p.1.2
    rw [ih]
    exact LinearMap.ext fun _ => rfl

lemma stageMap_comp (f : K ⟶ L) (f' : L ⟶ L') (n : ℕ) :
    (stageMap (f ≫ f') n).h = (stageMap f n).h ∘ (stageMap f' n).h := by
  induction n with
  | zero => funext x; exact LinearMap.ext fun _ => rfl
  | succ n ih =>
    funext (p : (stage L' n).Gen (L'.d n (n + 1)))
    rw [stageMap_succ_h, stageMap_succ_h, stageMap_succ_h]
    refine Subtype.ext (Prod.ext (LinearMap.ext fun y => ?_) (Subtype.ext ?_))
    · change p.1.1 (f'.f (n + 1) (f.f (n + 1) y)) = p.1.1 (f'.f (n + 1) (f.f (n + 1) y))
      rfl
    · change (p.1.2 : ((stage L' n).G → T) →ₗ[ℤ] T) ∘ₗ
        LinearMap.funLeft ℤ T (stageMap (f ≫ f') n).h =
        ((p.1.2 : ((stage L' n).G → T) →ₗ[ℤ] T) ∘ₗ
          LinearMap.funLeft ℤ T (stageMap f' n).h) ∘ₗ LinearMap.funLeft ℤ T (stageMap f n).h
      rw [ih, LinearMap.funLeft_comp, LinearMap.comp_assoc]

/-- The cochain map `R f : R K ⟶ R L`. -/
def complexMap (f : K ⟶ L) : complex K ⟶ complex L :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.funLeft ℤ T (stageMap f n).h))
    (fun n => by
      rw [complex_d, complex_d]
      ext x p
      rfl)

/-- The functor `R`. -/
def functor :
    CochainComplex (ModuleCat.{0} ℤ) ℕ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj := complex
  map := complexMap
  map_id K := by
    ext n : 2
    change LinearMap.funLeft ℤ T (stageMap (𝟙 K) n).h = LinearMap.id
    rw [stageMap_id]
    exact LinearMap.ext fun _ => rfl
  map_comp f f' := by
    ext n : 2
    change LinearMap.funLeft ℤ T (stageMap (f ≫ f') n).h =
      LinearMap.funLeft ℤ T (stageMap f' n).h ∘ₗ LinearMap.funLeft ℤ T (stageMap f n).h
    rw [stageMap_comp, LinearMap.funLeft_comp]

/-- The natural coaugmentation `r : 𝟭 ⟹ R`. -/
def coaugmentNat : 𝟭 _ ⟶ functor where
  app := coaugment
  naturality K L f := by
    ext n : 2
    exact ((stageMap f n).funLeft_r).symm

variable (K) in
/-- The cocycle `w` of `R^j` lies in `r(Z^j K) + B` when every character killing `B` is
admissible. -/
lemma mem_sup_of_d_eq_zero (j : ℕ) (w : (stage K j).G → T) (hw : (d K j).hom w = 0)
    (B : Submodule ℤ ((stage K j).G → T))
    (hB : ∀ β : ((stage K j).G → T) →ₗ[ℤ] T, (∀ x ∈ B, β x = 0) →
      β ∈ (stage K j).Z) :
    w ∈ (LinearMap.ker (K.d j (j + 1)).hom).map (stage K j).r ⊔ B := by
  by_contra hn
  obtain ⟨β, hβS, hβw⟩ := exists_char _ hn
  have hβZ := hB β fun x hx => hβS x (Submodule.mem_sup_right hx)
  let D := LinearMap.ker (K.d j (j + 1)).hom
  have hker : D ≤ LinearMap.ker (β ∘ₗ (stage K j).r) := fun y hy =>
    hβS _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hy))
  have hi : Function.Injective (D.liftQ (K.d j (j + 1)).hom le_rfl) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := D.mkQ_surjective a
    obtain ⟨b, rfl⟩ := D.mkQ_surjective b
    change (K.d j (j + 1)).hom a = (K.d j (j + 1)).hom b at hab
    exact (Submodule.Quotient.eq D).2 (by rw [LinearMap.mem_ker, map_sub, hab, sub_self])
  obtain ⟨α, hα⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible T)
    (D.liftQ (K.d j (j + 1)).hom le_rfl).toAddMonoidHom hi
    (D.liftQ (β ∘ₗ (stage K j).r) hker).toAddMonoidHom
  let p : (stage K (j + 1)).G := ⟨(toLin α, ⟨β, hβZ⟩), by
    ext y
    exact DFunLike.congr_fun hα (D.mkQ y)⟩
  exact hβw (congrFun hw p)

variable (K) in
lemma lc_single_one {α M : Type} [AddCommGroup M] [inst : Module ℤ M] (v : α → M) (a : α) :
    Finsupp.linearCombination ℤ v (Finsupp.single a 1) = v a :=
  (Finsupp.linearCombination_single ℤ 1 a).trans
    (@MulAction.one_smul ℤ M _ inst.toDistribMulAction.toMulAction (v a))

variable (K) in
lemma mono_homologyMap_coaugment (j : ℕ) :
    Mono (HomologicalComplex.homologyMap (coaugment K) j) := by
  cases j with
  | zero =>
    rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ 0 0 1
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)]
    intro A x₂ _ y₁ fac
    refine ⟨A, 𝟙 A, inferInstance, 0, ?_⟩
    rw [Limits.zero_comp, Category.id_comp]
    rw [(complex K).shape 0 0 (by simp), Limits.comp_zero] at fac
    ext a
    change x₂ a = 0
    refine CharacterModule.eq_zero_of_character_apply fun c => ?_
    exact congrFun (ConcreteCategory.congr_hom fac a) (toLin c)
  | succ m =>
    rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ m (m + 1) (m + 2)
      (CochainComplex.prev_nat_succ m) (CochainComplex.next ℕ (m + 1))]
    intro A x₂ _ y₁ fac
    rw [complex_d] at fac
    have key (a : A) : x₂ a ∈ LinearMap.range (K.d m (m + 1)).hom := by
      by_contra hn
      obtain ⟨α, hα, hαx⟩ := exists_char _ hn
      let p : (stage K (m + 1)).G := ⟨(α, 0), by
        ext y
        exact hα _ ⟨y, rfl⟩⟩
      exact hαx (congrFun (ConcreteCategory.congr_hom fac a) p)
    choose z hz using key
    refine ⟨cover A, coverπ A, inferInstance,
      ModuleCat.ofHom (Finsupp.linearCombination ℤ z), ?_⟩
    ext1
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change x₂ ((coverπ A).hom (Finsupp.single a 1)) =
      K.d m (m + 1) (Finsupp.linearCombination ℤ z (Finsupp.single a 1))
    rw [coverπ_single, lc_single_one]
    exact (hz a).symm

variable (K) in
lemma epi_homologyMap_coaugment (j : ℕ) :
    Epi (HomologicalComplex.homologyMap (coaugment K) j) := by
  cases j with
  | zero =>
    rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ 0 0 1
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)]
    intro A y₂ hy₂
    rw [complex_d] at hy₂
    have key (a : A) := mem_sup_of_d_eq_zero K 0 (y₂ a) (ConcreteCategory.congr_hom hy₂ a) ⊥
      fun _ _ => Submodule.mem_top
    simp only [sup_bot_eq, Submodule.mem_map] at key
    choose y hyker hyr using key
    refine ⟨cover A, coverπ A, inferInstance, ModuleCat.ofHom (Finsupp.linearCombination ℤ y),
      ?_, 0, ?_⟩
    · ext1
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change K.d 0 (0 + 1) (Finsupp.linearCombination ℤ y (Finsupp.single a 1)) = 0
      rw [lc_single_one]
      exact hyker a
    · rw [Limits.zero_comp, add_zero]
      ext1
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change y₂ ((coverπ A).hom (Finsupp.single a 1)) =
        (stage K 0).r (Finsupp.linearCombination ℤ y (Finsupp.single a 1))
      rw [coverπ_single, lc_single_one]
      exact (hyr a).symm
  | succ m =>
    rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ m (m + 1) (m + 2)
      (CochainComplex.prev_nat_succ m) (CochainComplex.next ℕ (m + 1))]
    intro A y₂ hy₂
    rw [complex_d] at hy₂
    have key (a : A) := mem_sup_of_d_eq_zero K (m + 1) (y₂ a)
      (ConcreteCategory.congr_hom hy₂ a) (LinearMap.range (d K m).hom)
      fun β hβ => (mem_annihilator _ _).2 fun z => hβ _ ⟨z, rfl⟩
    choose u hu v hv huv using fun a => Submodule.mem_sup.1 (key a)
    choose y hyker hyr using fun a => Submodule.mem_map.1 (hu a)
    choose x hx using fun a => LinearMap.mem_range.1 (hv a)
    refine ⟨cover A, coverπ A, inferInstance, ModuleCat.ofHom (Finsupp.linearCombination ℤ y),
      ?_, ModuleCat.ofHom (Finsupp.linearCombination ℤ x), ?_⟩
    · ext1
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change K.d (m + 1) (m + 1 + 1) (Finsupp.linearCombination ℤ y (Finsupp.single a 1)) = 0
      rw [lc_single_one]
      exact hyker a
    · rw [complex_d]
      ext1
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change y₂ ((coverπ A).hom (Finsupp.single a 1)) =
        (stage K (m + 1)).r (Finsupp.linearCombination ℤ y (Finsupp.single a 1)) +
          (d K m).hom (Finsupp.linearCombination ℤ x (Finsupp.single a 1))
      rw [coverπ_single, lc_single_one,
        lc_single_one, hyr a, hx a, huv a]

variable (K) in
lemma quasiIso_coaugment : QuasiIso (coaugment K) where
  quasiIsoAt j := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := mono_homologyMap_coaugment K j
    have := epi_homologyMap_coaugment K j
    exact isIso_of_mono_of_epi _

end CofreeResolution

end

end HomotopicalAlgebra.ResolutionDeformationPrep

namespace HomotopicalAlgebra

/-- Riehl's left deformation of `Ch_{≥0}(Ab)` by projective resolutions (Categorical Homotopy
Theory, §2.3), over `ℤ`: the functorial free resolution `Q`, with `Q_0 K` free on `K_0` and
`Q_{n+1} K` free on the pairs `(y, z)` of `y ∈ K_{n+1}` and a cycle `z` of `Q_n K` with
`d y = q z`, and the natural quasi-isomorphism `q : Q ⟹ 𝟭`. Every `Q K` is degreewise free. Its
augmentation is not an isomorphism at `ℤ/2[0]` (`not_isIso_ι_app_single_zmod_two`), so this is
not the identity deformation.
Catalogue: ht-con-taking-projective-resolutions-as-a-left-deformation-on-chain. -/
noncomputable def projectiveResolutionDeformationInt_prepWitness :
    ProjectiveResolutionDeformation (ModuleCat.{0} ℤ) where
  functor := ResolutionDeformationPrep.FreeResolution.functor
  ι := ResolutionDeformationPrep.FreeResolution.augmentNat
  weakEquivalence_ι_app K := ResolutionDeformationPrep.FreeResolution.quasiIso_augment K
  projective _ _ := ModuleCat.projective_of_free Finsupp.basisSingleOne

/-- Riehl's right deformation of `Ch^{≥0}(Ab)` by injective resolutions (Categorical Homotopy
Theory, §2.3, dual of the projective case), over `ℤ`: the functorial cofree resolution by
products of circles `ℚ/ℤ`. `R^0 K` is the product of `ℚ/ℤ` over the characters of `K^0`, and
`R^{n+1} K` the product over the pairs `(α, β)` of a character `α` of `K^{n+1}` and a character
`β` of `R^n K` killing the coboundaries with `α ∘ d = β ∘ r`. Its coaugmentation is not an
isomorphism at `ℤ[0]` (`not_isIso_ι_app_single_int`), so this is not the identity deformation.
Catalogue: ht-con-taking-injective-resolutions-as-a-right-deformation-on-cocha. -/
noncomputable def injectiveResolutionDeformationInt_prepWitness :
    InjectiveResolutionDeformation (ModuleCat.{0} ℤ) where
  functor := ResolutionDeformationPrep.CofreeResolution.functor
  ι := ResolutionDeformationPrep.CofreeResolution.coaugmentNat
  weakEquivalence_ι_app K := ResolutionDeformationPrep.CofreeResolution.quasiIso_coaugment K
  injective K n := Module.injective_object_of_injective_module ℤ
    ((ResolutionDeformationPrep.CofreeResolution.stage K n).G →
      ResolutionDeformationPrep.CofreeResolution.T)

end HomotopicalAlgebra

