/-
Tensoring over a dg category preserves quasi-isomorphisms of flat modules.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.FreeResolution
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor

/-!
# Tensoring with a contravariant functor on flat modules

Over a field, the tensor product over `A` with any contravariant dg functor `B` takes
quasi-isomorphisms between flat left modules to quasi-isomorphisms.  For the totalised resolution
of `B` by free functors this holds on all left modules, and flatness compares it with `B`.

* `ChainFactorization.DerivedExtension.isHomologyIso_coendMapRight`.
-/

universe u v v'

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct DirectSum Classical

section DirectSum

variable {R : Type u} [CommRing R] {ι : Type v} {M N : ι → Type v'} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {dM : ∀ i, M i →ₗ[R] M i} {dN : ∀ i, N i →ₗ[R] N i} {f : ∀ i, M i →ₗ[R] N i}

/-- A direct sum of quasi-isomorphisms is a quasi-isomorphism. -/
theorem isHomologyIso_lmap (h : ∀ i, IsHomologyIso (dM i) (dN i) (f i)) :
    IsHomologyIso (DirectSum.lmap dM) (DirectSum.lmap dN) (DirectSum.lmap f) := by
  refine ⟨DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_, fun x hx ⟨w, hw⟩ => ?_,
    fun z hz => ?_⟩
  · simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
    exact congrArg _ (LinearMap.congr_fun (h i).1 x)
  · have hi : ∀ i, ∃ a, dM i a = x i := fun i =>
      (h i).2.1 (x i) (by rw [← DirectSum.lmap_apply dM, hx]; rfl)
        ⟨w i, by rw [← DirectSum.lmap_apply dN, hw, DirectSum.lmap_apply]⟩
    choose a ha using hi
    refine ⟨DFinsupp.mk x.support fun i => a i, DFinsupp.ext fun i => ?_⟩
    by_cases hs : i ∈ x.support
    · simp [hs, ha]
    · simp [hs, DFinsupp.notMem_support_iff.1 hs]
  · have hi : ∀ i, ∃ b, dM i b = 0 ∧ ∃ c, dN i c = z i - f i b := fun i =>
      (h i).2.2 (z i) (by rw [← DirectSum.lmap_apply dN, hz]; rfl)
    choose b hb c hc using hi
    refine ⟨DFinsupp.mk z.support fun i => b i, DFinsupp.ext fun i => ?_,
      DFinsupp.mk z.support fun i => c i, DFinsupp.ext fun i => ?_⟩
    · by_cases hs : i ∈ z.support <;> simp [hs, hb]
    · by_cases hs : i ∈ z.support
      · simp [hs, hc]
      · simp [hs, DFinsupp.notMem_support_iff.1 hs]

end DirectSum

variable {R : Type u} {A : Type u} [Category.{u} A] [Preadditive A]

section Ring

variable [CommRing R] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  (B : ContravariantFunctor.{u, u, u, u} R A) (N : LeftModule.{u, u, u, u} R A)

/-- The tensor products over `A` of the levels of the resolution of `B` with `N`. -/
@[reducible]
def coendFaces : FaceComplex.{u, u} R where
  obj n := ModuleCat.of R (coendModule (freeLevel B (n + 1)) N)
  d n := coendD (freeLevel B (n + 1)) N
  face n i := coendMap N (freeFace B (n + 1) i)
  d_d n x := (coendTensor (freeLevel B (n + 1)) N).d_d (a := PUnit.unit) x
  d_face n i x := coendD_coendMap (freeFace B (n + 1) i) x
  face_face n {i j} h x := by
    refine LinearMap.congr_fun (coend_hom_ext
      (f := coendMap N (freeFace B (n + 1) i) ∘ₗ coendMap N (freeFace B (n + 1 + 1) j.succ))
      (g := coendMap N (freeFace B (n + 1) j) ∘ₗ coendMap N (freeFace B (n + 1 + 1) i.castSucc))
      fun a p t _ y => ?_) x
    simp only [LinearMap.comp_apply, coendMap_coendClass, freeFace_freeFace B (n + 1) h a t]

/-- The inclusion of a level. -/
def coendLof (n : ℕ) : coendModule (freeLevel B (n + 1)) N →ₗ[R] (coendFaces B N).Total :=
  DirectSum.lof R ℕ (fun m => (coendFaces B N).obj m) n

/-- The classes of pairs of a level. -/
def levelClass (a : A) :
    (resolutionFaces B a).Total →ₗ[R] N.obj a →ₗ[R] (coendFaces B N).Total :=
  DirectSum.toModule R ℕ _ fun n =>
    LinearMap.llcomp R (N.obj a) (coendModule (freeLevel B (n + 1)) N) (coendFaces B N).Total
      (coendLof B N n) ∘ₗ coendClass (freeLevel B (n + 1)) N a

theorem levelClass_lof {a : A} (n : ℕ) (x : (freeLevel B (n + 1)).obj a) (y : N.obj a) :
    levelClass B N a (resolutionLof B a n x) y =
      coendLof B N n (coendClass (freeLevel B (n + 1)) N a x y) := by
  simp [levelClass, resolutionLof]

theorem levelClass_act {a b : A} (φ : a ⟶ b) (t : (resolutionFaces B b).Total) (y : N.obj a) :
    levelClass B N a (resolutionAct B a b φ t) y = levelClass B N b t (N.act φ y) :=
  LinearMap.congr_fun (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x => by
    show levelClass B N a (resolutionAct B a b φ (resolutionLof B b n x)) y =
      levelClass B N b (resolutionLof B b n x) (N.act φ y)
    rw [resolutionAct_lof, levelClass_lof, levelClass_lof, coendClass_act] :
    (levelClass B N a).flip y ∘ₗ resolutionAct B a b φ = (levelClass B N b).flip (N.act φ y)) t

/-- The tensor product with the totalisation, level by level. -/
def coendSplit : coendModule (resolution B) N →ₗ[R] (coendFaces B N).Total :=
  coendDesc (P := resolution B) (levelClass B N) fun φ t y => levelClass_act B N φ t y

/-- A level inside the tensor product with the totalisation. -/
def coendJoin : (coendFaces B N).Total →ₗ[R] coendModule (resolution B) N :=
  DirectSum.toModule R ℕ _ fun n => coendDesc (P := freeLevel B (n + 1))
    (fun a => coendClass (resolution B) N a ∘ₗ resolutionLof B a n) fun {a b} φ x y => by
      show coendClass (resolution B) N a (resolutionLof B a n ((freeLevel B (n + 1)).act φ x)) y = _
      rw [← resolutionAct_lof]
      exact coendClass_act (resolution B) N φ (resolutionLof B b n x) y

theorem coendJoin_lof {a : A} (n : ℕ) (x : (freeLevel B (n + 1)).obj a) (y : N.obj a) :
    coendJoin B N (coendLof B N n (coendClass (freeLevel B (n + 1)) N a x y)) =
      coendClass (resolution B) N a (resolutionLof B a n x) y := by
  simp [coendJoin, coendLof]
  refine (coendDesc_coendClass (P := freeLevel B (n + 1))
    (fun a => coendClass (resolution B) N a ∘ₗ resolutionLof B a n) (fun {b c} φ u v => ?_) a x y).trans rfl
  show coendClass (resolution B) N b (resolutionLof B b n ((freeLevel B (n + 1)).act φ u)) v = _
  rw [← resolutionAct_lof]
  exact coendClass_act (resolution B) N φ (resolutionLof B c n u) v

theorem coendSplit_lof {a : A} (n : ℕ) (x : (freeLevel B (n + 1)).obj a) (y : N.obj a) :
    coendSplit B N (coendClass (resolution B) N a (resolutionLof B a n x) y) =
      coendLof B N n (coendClass (freeLevel B (n + 1)) N a x y) :=
  (coendDesc_coendClass (P := resolution B) (levelClass B N)
    (fun φ t y => levelClass_act B N φ t y) a _ y).trans (levelClass_lof B N n x y)

/-- Linear maps out of the levels that agree on classes of pairs agree. -/
theorem coendFaces_hom_ext {T : Type*} [AddCommMonoid T] [Module R T]
    {f g : (coendFaces B N).Total →ₗ[R] T}
    (h : ∀ (n : ℕ) (a : A) (p : ℤ) (x : (freeLevel B (n + 1)).obj a),
      x ∈ (freeLevel B (n + 1)).deg a p → ∀ y,
        f (coendLof B N n (coendClass (freeLevel B (n + 1)) N a x y)) =
          g (coendLof B N n (coendClass (freeLevel B (n + 1)) N a x y))) : f = g :=
  DirectSum.linearMap_ext _ fun n => coend_hom_ext fun a p x hx y => h n a p x hx y

theorem bijective_coendJoin : Function.Bijective (coendJoin B N) := by
  refine Function.bijective_iff_has_inverse.2 ⟨coendSplit B N, fun t => ?_, fun z => ?_⟩
  · exact LinearMap.congr_fun (coendFaces_hom_ext B N (f := coendSplit B N ∘ₗ coendJoin B N)
      (g := LinearMap.id) fun n a p x _ y => by
        rw [LinearMap.comp_apply, coendJoin_lof, coendSplit_lof]; rfl) t
  · refine LinearMap.congr_fun (coend_hom_ext (f := coendJoin B N ∘ₗ coendSplit B N)
      (g := LinearMap.id) fun a p t _ y => ?_) z
    exact LinearMap.congr_fun (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x => by
      show coendJoin B N (coendSplit B N (coendClass (resolution B) N a (resolutionLof B a n x) y))
        = coendClass (resolution B) N a (resolutionLof B a n x) y
      rw [coendSplit_lof, coendJoin_lof] :
      coendJoin B N ∘ₗ coendSplit B N ∘ₗ (coendClass (resolution B) N a).flip y =
        (coendClass (resolution B) N a).flip y) t

/-- The inclusion of the levels commutes with the differentials. -/
theorem coendJoin_totalD :
    coendJoin B N ∘ₗ (coendFaces B N).totalD = coendD (resolution B) N ∘ₗ coendJoin B N := by
  refine coendFaces_hom_ext B N fun n a p x hx y => ?_
  have hmem : resolutionLof B a n x ∈ (resolution B).deg a (p + n) :=
    lof_mem_resolution B hx rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coendJoin_lof,
    coendD_coendClass (resolution B) N hmem]
  show coendJoin B N ((coendFaces B N).totalD (DirectSum.lof R ℕ _ n _)) =
    coendClass (resolution B) N a ((resolutionFaces B a).totalD (resolutionLof B a n x)) y + _
  rw [FaceComplex.totalD_lof, totalD_resolutionLof]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R]
  rw [show DirectSum.lof R ℕ (fun m => (coendFaces B N).obj m) n = coendLof B N n from rfl]
  rw [show (coendFaces B N).d n (coendClass (freeLevel B (n + 1)) N a x y) = _ from
    coendD_coendClass (freeLevel B (n + 1)) N hx y]
  simp only [map_add, map_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul R, coendJoin_lof]
  have hb : coendJoin B N ((coendFaces B N).boundary n (coendClass (freeLevel B (n + 1)) N a x y)) =
      coendClass (resolution B) N a ((resolutionFaces B a).boundary n x) y := by
    rcases n with _ | n
    · simp [FaceComplex.boundary]
    · rw [FaceComplex.boundary_succ, boundary_resolution_succ,
        show DirectSum.lof R ℕ (fun m => (coendFaces B N).obj m) n = coendLof B N n from rfl]
      simp only [coendMap_coendClass, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, coendJoin_lof]
  rw [hb, Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul, sign_eq_koszul]
  module

variable {N} in
/-- For a flat module the levels resolve the tensor product with `B`. -/
theorem isHomologyIso_coendMap_resolutionAugment (hN : IsFlat N) :
    IsHomologyIso (coendFaces B N).totalD (coendD B N)
      (coendMap N (resolutionAugment B) ∘ₗ coendJoin B N) :=
  (IsHomologyIso.of_bijective (coendJoin_totalD B N) (bijective_coendJoin B N)).comp
    (hN _ _ (resolutionAugment B) (isHomologyIso_resolutionAugment B))

variable {N} {N' : LeftModule.{u, u, u, u} R A} (φ : N ⟶ N')

/-- A morphism of left modules gives a map of the levels. -/
def coendFacesMap : FaceComplex.Hom (coendFaces B N) (coendFaces B N') where
  app n := coendMapRight (freeLevel B (n + 1)) φ
  app_d n x := (coendD_coendMapRight (freeLevel B (n + 1)) φ x).symm
  app_face n i x := (coendMap_coendMapRight (freeFace B (n + 1) i) φ x).symm

theorem coendMapRight_square (t : (coendFaces B N).Total) :
    coendMap N' (resolutionAugment B) (coendJoin B N' (FaceComplex.totalMap (coendFacesMap B φ) t)) =
      coendMapRight B φ (coendMap N (resolutionAugment B) (coendJoin B N t)) := by
  refine LinearMap.congr_fun (coendFaces_hom_ext B N
    (f := coendMap N' (resolutionAugment B) ∘ₗ coendJoin B N' ∘ₗ
      FaceComplex.totalMap (coendFacesMap B φ))
    (g := coendMapRight B φ ∘ₗ coendMap N (resolutionAugment B) ∘ₗ coendJoin B N)
    fun n a p x _ y => ?_) t
  simp only [LinearMap.comp_apply]
  rw [coendJoin_lof, show FaceComplex.totalMap (coendFacesMap B φ) (coendLof B N n _) = _ from
    FaceComplex.totalMap_lof (coendFacesMap B φ) n _]
  show coendMap N' (resolutionAugment B) (coendJoin B N' (coendLof B N' n
    (coendMapRight (freeLevel B (n + 1)) φ _))) = _
  rw [coendMapRight_coendClass, coendJoin_lof, coendMap_coendClass, coendMap_coendClass,
    coendMapRight_coendClass]

end Ring

variable [Field R] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  {N N' : LeftModule.{u, u, u, u} R A} (φ : N ⟶ N')

/-- Tensoring a free functor with a quasi-isomorphism of left modules gives one. -/
theorem isHomologyIso_coendMapRight_free (hφ : quasiIso φ) (M : ComplexFamily.{u, u} R A) :
    IsHomologyIso (coendD (free M) N) (coendD (free M) N') (coendMapRight (free M) φ) := by
  refine IsHomologyIso.conj (coendFreeEquiv M N) (coendFreeEquiv M N') (coendFreeHom_coendD M N)
    (coendFreeHom_coendD M N') (fun z => ?_)
    (isHomologyIso_lmap
      (dM := fun x => TensorProduct.map (M.d x) LinearMap.id +
        TensorProduct.map (GComplex.ofFamily M x).sign (N.d x))
      (dN := fun x => TensorProduct.map (M.d x) LinearMap.id +
        TensorProduct.map (GComplex.ofFamily M x).sign (N'.d x))
      (f := fun x => TensorProduct.map LinearMap.id (φ.app x)) fun x =>
      (hφ x).id_tensorMap (εA := (GComplex.ofFamily M x).sign) (LinearMap.ext M.d_d)
        (LinearMap.ext N.d_d) (LinearMap.ext N'.d_d) (LinearMap.ext fun m => ?_)
        (LinearMap.ext fun m => (GComplex.ofFamily M x).sign_sign m))
  · refine LinearMap.congr_fun (coend_hom_ext
      (f := coendFreeHom M N' ∘ₗ coendMapRight (free M) φ)
      (g := (DirectSum.lmap fun x => TensorProduct.map LinearMap.id (φ.app x)) ∘ₗ coendFreeHom M N)
      fun a p t _ y => ?_) z
    refine LinearMap.congr_fun (free_hom_ext M
      (f := coendFreeHom M N' ∘ₗ coendMapRight (free M) φ ∘ₗ (coendClass (free M) N a).flip y)
      (f' := (DirectSum.lmap fun x => TensorProduct.map LinearMap.id (φ.app x)) ∘ₗ
        coendFreeHom M N ∘ₗ (coendClass (free M) N a).flip y) fun x p q m g _ _ => ?_) t
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [coendMapRight_coendClass]
    refine (coendFreeHom_coendClass M N' m g _).trans ?_
    rw [coendFreeHom_coendClass, ← φ.app_act]
    simp [pairGen]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    exact add_eq_zero_iff_eq_neg.2 ((GComplex.ofFamily M x).d_sign m)

/-- **Tensoring over `A` preserves quasi-isomorphisms of flat modules.** -/
theorem isHomologyIso_coendMapRight (hN : IsFlat N) (hN' : IsFlat N') (hφ : quasiIso φ)
    (B : ContravariantFunctor.{u, u, u, u} R A) :
    IsHomologyIso (coendD B N) (coendD B N') (coendMapRight B φ) := by
  have hT := FaceComplex.isHomologyIso_totalMap (coendFacesMap B φ) fun n =>
    isHomologyIso_coendMapRight_free φ hφ (freeLevel B n).toComplexFamily
  refine IsHomologyIso.of_comp_right
    (LinearMap.ext fun z => (coendD_coendMapRight B φ z).symm)
    (isHomologyIso_coendMap_resolutionAugment B hN) ?_
  convert hT.comp (isHomologyIso_coendMap_resolutionAugment B hN') using 1
  exact LinearMap.ext fun t => (coendMapRight_square B φ t).symm

end ChainFactorization.DerivedExtension
