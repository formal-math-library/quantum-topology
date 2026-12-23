import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism
import Canon.AlgebraicGeometry.Frobenius.Absolute
import Canon.AlgebraicGeometry.FundamentalGroup.PartialFrobenius
import Canon.NumberTheory.EllipticCurve.Endomorphism
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Topology.KrullDimension

open CategoryTheory Limits
open scoped TensorProduct
universe u v
namespace CategoryTheory.Endofunctor
variable {C : Type u} [Category.{v} C] (T : C ⥤ C)

/-- Pairs `(A, u : T A ≅ A)`; the morphisms `(A₁, u₁) → (A₂, u₂)` are the `f` with
`f u₁ = u₂ T(f)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
abbrev InvertibleAlgebra : Type _ := ObjectProperty.FullSubcategory fun X : Algebra T => IsIso X.str

/-- The iterate `T^n`, with `T^{n+1} = T^n ⋙ T`, i.e. `T^{n+1} A = T (T^n A)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
def pow : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => pow n ⋙ T
variable {T}

/-- `u_n : T^n A → A`, `u_0 = id`, `u_{n+1} = u ∘ T(u_n)`; so `u_s = u ∘ T(u) ∘ ⋯ ∘ T^{s-1}(u)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
def Algebra.powStr (X : Algebra T) : (n : ℕ) → (pow T n).obj X.a ⟶ X.a
  | 0 => 𝟙 X.a
  | n + 1 => T.map (X.powStr n) ≫ X.str

/-- The Frobenius element `π_A = u ∘ Φ_A ∈ End(A)` of `(A, u)`, for `Φ : 𝟭 ⟶ T`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
def InvertibleAlgebra.frob (Φ : 𝟭 C ⟶ T) (X : InvertibleAlgebra T) : X.obj.a ⟶ X.obj.a :=
  Φ.app X.obj.a ≫ X.obj.str

/-- Base change `(A, u) ↦ (A, u ∘ T(u) ∘ ⋯ ∘ T^{s-1}(u))` to invertible `T^s`-algebras (for
`T = σ^r`: from `k_r` to `k_{rs}`), the identity on morphisms.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
def InvertibleAlgebra.baseChange (s : ℕ) : InvertibleAlgebra T ⥤ InvertibleAlgebra (pow T s) where
  obj X := ⟨⟨X.obj.a, X.obj.powStr s⟩, by
    show IsIso (X.obj.powStr s)
    induction s with
    | zero => exact inferInstanceAs (IsIso (𝟙 X.obj.a))
    | succ n ih =>
      have := ih; have : IsIso X.obj.str := X.property; show IsIso (T.map _ ≫ _); infer_instance⟩
  map {X Y} f := ObjectProperty.homMk
    { f := f.hom.f
      h := by
        show (pow T s).map f.hom.f ≫ Y.obj.powStr s = X.obj.powStr s ≫ f.hom.f
        induction s with
        | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
        | succ n ih =>
          show T.map ((pow T n).map f.hom.f) ≫ T.map (Y.obj.powStr n) ≫ Y.obj.str =
            (T.map (X.obj.powStr n) ≫ X.obj.str) ≫ f.hom.f
          rw [← T.map_comp_assoc, ih, T.map_comp_assoc, f.hom.h, Category.assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (T) in
/-- Weil restriction from `T^s` to `T` (for `T = σ^r`: from `k_{rs}` to `k_r`), a right adjoint of
base change; the source's model is `(∏_{i<s} T^i A, (a_i) ↦ (u a_{s-1}, a_0, …, a_{s-2}))`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-weil-restriction-of-scalars-4. -/
structure InvertibleAlgebra.WeilRestriction (s : ℕ) where
  /-- The restriction functor. -/
  functor : InvertibleAlgebra (pow T s) ⥤ InvertibleAlgebra T
  /-- Base change is left adjoint to it. -/
  adj : InvertibleAlgebra.baseChange s ⊣ functor

/-- The iterated transformation `Φ_s : 𝟭 ⟶ T^s`, `Φ_0 = 𝟙`, `Φ_{s+1} = Φ(T^s) ∘ Φ_s` (for
`T = σ^r`: the relative `p^{rs}`-Frobenius).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
def powNatTrans (Φ : 𝟭 C ⟶ T) : (s : ℕ) → (𝟭 C ⟶ pow T s)
  | 0 => 𝟙 _
  | s + 1 => powNatTrans Φ s ≫ (Functor.rightUnitor (pow T s)).inv ≫ Functor.whiskerLeft _ Φ

/-- Transport of invertible algebras along `e : T ≅ T'`: `(A, u) ↦ (A, u ∘ e⁻¹_A)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
def InvertibleAlgebra.mapIso {T' : C ⥤ C} (e : T ≅ T') :
    InvertibleAlgebra T ⥤ InvertibleAlgebra T' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Algebra.functorOfNatTrans e.inv) fun X => by
    have : IsIso X.obj.str := X.property
    change IsIso (e.inv.app X.obj.a ≫ X.obj.str)
    infer_instance

end CategoryTheory.Endofunctor

namespace AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj
variable {K : Type u} [Field K] {R : Type v} [CommRing R]

/-- Base change `f ↦ τf : Hom(A, B) → Hom(A^τ, B^τ)` along a ring endomorphism `τ` of `K`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable def HomGroup.baseChange (τ : K →+* K) (A B : Over (Spec (.of K))) [GrpObj A]
    [GrpObj B] [IsCommMonObj B] :
    HomGroup A B →ₗ[ℤ]
      HomGroup (AlgebraicGeometry.baseChange τ A) (AlgebraicGeometry.baseChange τ B) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun f => HomGroup.mk (baseChangeMap τ f.hom)
      map_zero' := HomGroup.ext (Functor.map_one (X := A) (M := B) (Over.pullback _))
      map_add' := fun f g => HomGroup.ext (Functor.map_mul (Over.pullback _) f.hom g.hom) }

/-- The twist `A^τ = A ⊗_{K,τ} K` of an abelian variety along a ring endomorphism `τ` of `K`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable abbrev IsogenyCategory.twistObj (τ : K →+* K) (A : IsogenyCategory K R) :
    IsogenyCategory K R where
  toOver := AlgebraicGeometry.baseChange τ A.toOver
  isProper := inferInstanceAs
    (IsProper (pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom τ))))
  geometricallyIntegral := inferInstanceAs
    (GeometricallyIntegral (pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom τ))))

/-- The twist functor `A ↦ A^τ`, `r ⊗ f ↦ r ⊗ τf`, on abelian varieties up to `R`-isogeny.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable abbrev IsogenyCategory.twist (τ : K →+* K) :
    IsogenyCategory K R ⥤ IsogenyCategory K R where
  obj := IsogenyCategory.twistObj τ
  map {A B} f := LinearMap.lTensor R (HomGroup.baseChange τ A.toOver B.toOver) f
  map_id A := by
    change LinearMap.lTensor R (HomGroup.baseChange τ A.toOver A.toOver)
      ((1 : R) ⊗ₜ HomGroup.mk (𝟙 A.toOver)) = (1 : R) ⊗ₜ HomGroup.mk (𝟙 (twistObj τ A).toOver)
    rw [LinearMap.lTensor_tmul]
    exact congrArg _ (HomGroup.ext (CategoryTheory.Functor.map_id (Over.pullback _) A.toOver))
  map_comp {A B C} (f : R ⊗[ℤ] HomGroup A.toOver B.toOver)
      (g : R ⊗[ℤ] HomGroup B.toOver C.toOver) := by
    change LinearMap.lTensor R (HomGroup.baseChange τ A.toOver C.toOver) (compR g f) =
      IsogenyCategory.compR (A := twistObj τ A) (B := twistObj τ B) (C := twistObj τ C)
        (LinearMap.lTensor R (HomGroup.baseChange τ B.toOver C.toOver) g)
        (LinearMap.lTensor R (HomGroup.baseChange τ A.toOver B.toOver) f)
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => induction g using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul s b =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, IsogenyCategory.compR_tmul]
        erw [IsogenyCategory.compR_tmul]
        rw [LinearMap.lTensor_tmul]
        exact congrArg _ (HomGroup.ext ((Over.pullback _).map_comp a.hom b.hom))

/-- A natural transformation `α : 𝟭 ⟶ G` into a product-preserving functor is monoidal, so each
component `A ⟶ G A` at a monoid object `A` is a monoid homomorphism.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
private theorem isMonHom_app_of_id {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (G : C ⥤ C) [G.Monoidal] (α : 𝟭 C ⟶ G) (A : C) [MonObj A] :
    IsMonHom (M := A) (N := G.obj A) (α.app A) := by
  have hα := NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ α
  have hu := hα.unit
  have ht := hα.tensor A A
  have n1 := α.naturality η[A]
  have n2 := α.naturality μ[A]
  simp only [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.id_μ, Category.id_comp,
    Functor.id_map] at hu ht n1 n2
  constructor
  · change η[A] ≫ α.app A = _
    rw [n1, hu]
    rfl
  · change μ[A] ≫ α.app A = _
    rw [n2, ht, Category.assoc]
    rfl

/-- A natural transformation `α : F ⋙ G ⟶ H` of product-preserving functors is monoidal, so each
component `G (F A) ⟶ H A` at a monoid object `A` is a monoid homomorphism.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
private theorem isMonHom_app_of_comp {C D E : Type*} [Category C]
    [Category D] [Category E] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [CartesianMonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.Monoidal] [G.Monoidal]
    [H.Monoidal] (α : F ⋙ G ⟶ H) (A : C) [MonObj A] :
    IsMonHom (M := G.obj (F.obj A)) (N := H.obj A) (α.app A) := by
  have hα := NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ α
  have hu := hα.unit
  have ht := hα.tensor A A
  have n1 := α.naturality η[A]
  have n2 := α.naturality μ[A]
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
    Category.assoc] at hu ht n1 n2
  constructor
  · change (Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map η[A])) ≫
      α.app A = Functor.LaxMonoidal.ε H ≫ H.map η[A]
    rw [G.map_comp, Category.assoc, Category.assoc, n1, reassoc_of% hu]
  · change (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A])) ≫
      α.app A = (α.app A ⊗ₘ α.app A) ≫ Functor.LaxMonoidal.μ H A A ≫ H.map μ[A]
    rw [G.map_comp, Category.assoc, Category.assoc, n2, reassoc_of% ht]

/-- An isomorphism `e : A ≅ B` of group schemes gives the `R`-isogeny `1 ⊗ e`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable def IsogenyCategory.isoMk {A B : IsogenyCategory K R} (e : A.toOver ≅ B.toOver)
    [IsMonHom e.hom] : A ≅ B where
  hom := (1 : R) ⊗ₜ HomGroup.mk e.hom
  inv := (1 : R) ⊗ₜ HomGroup.mk e.inv
  hom_inv_id := by
    change compR ((1 : R) ⊗ₜ HomGroup.mk e.inv) ((1 : R) ⊗ₜ HomGroup.mk e.hom) =
      (1 : R) ⊗ₜ HomGroup.mk (𝟙 A.toOver)
    rw [compR_tmul, _root_.mul_one]
    exact congrArg _ (HomGroup.ext e.hom_inv_id)
  inv_hom_id := by
    change compR ((1 : R) ⊗ₜ HomGroup.mk e.hom) ((1 : R) ⊗ₜ HomGroup.mk e.inv) =
      (1 : R) ⊗ₜ HomGroup.mk (𝟙 B.toOver)
    rw [compR_tmul, _root_.mul_one]
    exact congrArg _ (HomGroup.ext e.inv_hom_id)

section Pasting
variable {L M : Type u} [Field L] [Field M]

/-- Pullback pasting `(A^τ)^{τ'} ≅ A^{τ''}` for `τ' ∘ τ = τ''`, natural in `A`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
noncomputable def baseChangeCompIso (τ : K →+* L) (τ' : L →+* M) (τ'' : K →+* M)
    (h : τ'.comp τ = τ'') :
    Over.pullback (Spec.map (CommRingCat.ofHom τ)) ⋙ Over.pullback (Spec.map (CommRingCat.ofHom τ'))
      ≅ Over.pullback (Spec.map (CommRingCat.ofHom τ'')) :=
  have hs : Spec.map (CommRingCat.ofHom τ') ≫ Spec.map (CommRingCat.ofHom τ) =
      Spec.map (CommRingCat.ofHom τ'') := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  NatIso.ofComponents (fun A => Over.isoMk (pullbackLeftPullbackSndIso A.hom _ _ ≪≫
    pullback.congrHom rfl hs) (by
      simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc, Functor.comp_obj,
        Over.pullback_obj_hom, Over.pullback_obj_left, pullback.lift_snd,
        pullbackLeftPullbackSndIso_hom_snd, Category.comp_id])) (by
      intro A B f
      ext : 1
      apply pullback.hom_ext <;>
      simp only [Functor.comp_map, Over.comp_left, Over.isoMk_hom_left, Iso.trans_hom,
        Over.pullback_map_left, Category.assoc, pullback.congrHom_hom, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc,
        pullbackLeftPullbackSndIso_hom_fst, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_hom_fst_assoc,
        Category.comp_id, Functor.comp_obj, Over.pullback_obj_left, Over.pullback_obj_hom])

/-- `A ≅ A^τ` for `τ = id`, natural in `A`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
noncomputable def baseChangeIdIso (τ : K →+* K) (h : τ = RingHom.id K) :
    𝟭 (Over (Spec (.of K))) ≅ Over.pullback (Spec.map (CommRingCat.ofHom τ)) :=
  have hs : Spec.map (CommRingCat.ofHom τ) = 𝟙 _ := by
    subst h; rw [CommRingCat.ofHom_id, Spec.map_id]
  NatIso.ofComponents (fun A => Over.isoMk
    { hom := pullback.lift (𝟙 _) A.hom (by rw [hs, Category.id_comp, Category.comp_id])
      inv := pullback.fst _ _
      hom_inv_id := pullback.lift_fst _ _ _
      inv_hom_id := pullback.hom_ext
        (by erw [Category.assoc, pullback.lift_fst, Category.comp_id]) (by
        rw [Category.assoc, pullback.lift_snd, pullback.condition, hs, Category.comp_id,
          Category.id_comp]) }
    (pullback.lift_snd _ _ _)) (by
      intro A B f
      ext : 1
      apply pullback.hom_ext
      · simp only [Functor.id_map, Over.comp_left, Over.isoMk_hom_left, Over.pullback_map_left,
          Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
          Category.id_comp, Functor.id_obj, Over.pullback_obj_left]
      · simp only [Functor.id_map, Over.comp_left, Over.isoMk_hom_left, Over.pullback_map_left,
          Category.assoc, pullback.lift_snd, Functor.id_obj, Over.pullback_obj_left]
        exact Over.w f)

end Pasting

/-- `σ ⋙ σ' ≅ σ''` for `τ' ∘ τ = τ''` on abelian varieties up to `R`-isogeny (pullback pasting).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
noncomputable def IsogenyCategory.twistCompIso (τ τ' τ'' : K →+* K) (h : τ'.comp τ = τ'') :
    twist (R := R) τ ⋙ twist τ' ≅ twist τ'' :=
  NatIso.ofComponents (fun A =>
    @isoMk K _ R _ ((twist τ ⋙ twist τ').obj A) ((twist τ'').obj A)
      ((baseChangeCompIso τ τ' τ'' h).app A.toOver)
      (isMonHom_app_of_comp _ _ _ (baseChangeCompIso τ τ' τ'' h).hom A.toOver)) (by
    intro A B f
    change compR (A := (twist τ ⋙ twist τ').obj A) (B := (twist τ ⋙ twist τ').obj B)
      (C := (twist τ'').obj B) ((1 : R) ⊗ₜ[ℤ] _) (LinearMap.lTensor R
        (HomGroup.baseChange τ' _ _) (LinearMap.lTensor R (HomGroup.baseChange τ _ _) f)) =
      compR (A := (twist τ ⋙ twist τ').obj A) (B := (twist τ'').obj A) (C := (twist τ'').obj B)
        (LinearMap.lTensor R (HomGroup.baseChange τ'' _ _) f) ((1 : R) ⊗ₜ[ℤ] _)
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul c g =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, compR_tmul,
        compR_tmul, _root_.one_mul, _root_.mul_one]
      exact congrArg _ (HomGroup.ext ((baseChangeCompIso τ τ' τ'' h).hom.naturality g.hom)))

/-- `𝟭 ≅ σ` for `τ = id` on abelian varieties up to `R`-isogeny.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
noncomputable def IsogenyCategory.twistIdIso (τ : K →+* K) (h : τ = RingHom.id K) :
    𝟭 (IsogenyCategory K R) ≅ twist τ :=
  NatIso.ofComponents (fun A =>
    @isoMk K _ R _ A ((twist τ).obj A) ((baseChangeIdIso τ h).app A.toOver)
      (isMonHom_app_of_id _ (baseChangeIdIso τ h).hom A.toOver)) (by
    intro A B f
    change compR (A := A) (B := B) (C := (twist τ).obj B) ((1 : R) ⊗ₜ[ℤ] _) f =
      compR (A := A) (B := (twist τ).obj A) (C := (twist τ).obj B)
        (LinearMap.lTensor R (HomGroup.baseChange τ _ _) f) ((1 : R) ⊗ₜ[ℤ] _)
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul c g =>
      rw [LinearMap.lTensor_tmul, compR_tmul, compR_tmul, _root_.one_mul, _root_.mul_one]
      exact congrArg _ (HomGroup.ext ((baseChangeIdIso τ h).hom.naturality g.hom)))

/-- The dimension of an abelian variety up to isogeny: the Krull dimension of its underlying
space.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable def IsogenyCategory.dim (A : IsogenyCategory K R) : WithBot ℕ∞ :=
  topologicalKrullDim A.toOver.left

section Frobenius
variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
/-- `p = 0` on `X` if it is so on a scheme receiving a morphism from `X`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
private theorem Scheme.natCast_eq_zero_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (p : Γ(Y, ⊤)) = 0) :
    (p : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast f.appTop.hom p, h, map_zero]

variable {p}

omit hp in
/-- `p = 0` on every scheme over a field of characteristic `p`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
private theorem natCast_left_eq_zero [CharP K p] (A : Over (Spec (.of K))) :
    (p : Γ(A.left, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom p A.hom (by
    rw [← map_natCast (Scheme.ΓSpecIso (.of K)).inv.hom p, CharP.cast_eq_zero, map_zero])

variable (p)

/-- The relative `q`-Frobenius `F_{A/K} : A → A^{(q)} = A ×_{σ^r} K`, `q = p^r`, over `K`: Canon's
relative `q`-power Frobenius `Scheme.relativeFrobenius p A.hom _ r` (components `F_A^r` and the
structure map), read in `A ×_{σ^r} K` through `Spec (x ↦ x^{p^r}) = F_{Spec K}^r`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
noncomputable def relativeFrobenius [CharP K p] (r : ℕ) (A : Over (Spec (.of K))) :
    A ⟶ baseChange (iterateFrobenius K p r) A :=
  have hK : (p : Γ(Spec (.of K), ⊤)) = 0 := natCast_left_eq_zero (Over.mk (𝟙 _))
  have hS : Spec.map (CommRingCat.ofHom (frobenius K p)) =
      (Spec (.of K)).absoluteFrobenius p hK := by
    apply ext_of_isAffine
    rw [← cancel_mono (Scheme.ΓSpecIso (.of K)).hom, Scheme.ΓSpecIso_naturality]
    ext s
    change frobenius K p ((Scheme.ΓSpecIso (.of K)).hom s) =
      (Scheme.ΓSpecIso (.of K)).hom (((Spec (.of K)).absoluteFrobenius p hK).app ⊤ s)
    rw [frobenius_def]
    exact (map_pow (Scheme.ΓSpecIso (.of K)).hom.hom s p).symm
  have hSn (n : ℕ) : Spec.map (CommRingCat.ofHom (iterateFrobenius K p n)) =
      (End.of ((Spec (.of K)).absoluteFrobenius p hK) ^ n : _ ⟶ _) := by
    induction n with
    | zero => rw [iterateFrobenius_zero, CommRingCat.ofHom_id, Spec.map_id, pow_zero]; rfl
    | succ n ih =>
      have e : CommRingCat.ofHom (iterateFrobenius K p (n + 1)) =
          CommRingCat.ofHom (frobenius K p) ≫ CommRingCat.ofHom (iterateFrobenius K p n) := by
        ext x
        change x ^ p ^ (n + 1) = (x ^ p) ^ p ^ n
        rw [← pow_mul, pow_succ']
      rw [e, Spec.map_comp, ih, hS, pow_succ', End.mul_def]
  Over.homMk (Scheme.relativeFrobenius p A.hom hK r ≫ (pullback.congrHom rfl (hSn r)).inv) (by
    simp only [Over.pullback_obj_left, Over.pullback_obj_hom, Category.assoc,
      pullback.congrHom_inv, pullback.lift_snd, Category.comp_id, Scheme.relativeFrobenius])

/-- The relative Frobenius as a natural transformation `𝟭 ⟶ σ^r` on schemes over `K`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
noncomputable def relativeFrobeniusNatTrans [CharP K p] (r : ℕ) :
    𝟭 (Over (Spec (.of K))) ⟶ Over.pullback (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r)))
    where
  app A := relativeFrobenius p r A
  naturality A B g := by
    have hF {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
        f ≫ Y.absoluteFrobenius p hY = X.absoluteFrobenius p hX ≫ f := by
      refine Scheme.Hom.ext rfl fun U => ?_
      erw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      ext s
      change f.app U ((Y.absoluteFrobenius p hY).app U s) =
        (X.absoluteFrobenius p hX).app (f ⁻¹ᵁ U) (f.app U s)
      exact map_pow (f.app U).hom s p
    have hFn {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
        (n : ℕ) : f ≫ (End.of (Y.absoluteFrobenius p hY) ^ n : Y ⟶ Y) =
          (End.of (X.absoluteFrobenius p hX) ^ n : X ⟶ X) ≫ f := by
      induction n with
      | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
      | succ n ih =>
        rw [pow_succ', pow_succ', End.mul_def, End.mul_def, reassoc_of% ih, hF f hX hY,
          Category.assoc]
    ext : 1
    apply pullback.hom_ext
    · simp only [relativeFrobenius, Scheme.relativeFrobenius, Functor.id_map, Over.comp_left,
        Over.homMk_left, Category.assoc, pullback.congrHom_inv, Functor.id_obj,
        Over.pullback_obj_left, Over.pullback_map_left, pullback.lift_fst_assoc,
        pullback.lift_fst, Category.comp_id]
      exact hFn g.left _ _ r
    · simp only [relativeFrobenius, Scheme.relativeFrobenius, Functor.id_map, Over.comp_left,
        Over.homMk_left, Category.assoc, pullback.congrHom_inv, Functor.id_obj,
        Over.pullback_obj_left, Over.pullback_map_left, pullback.lift_snd, Category.comp_id]
      exact Over.w g

/-- The relative Frobenius `Φ_r : 𝟭 ⟶ σ^r` on abelian varieties over `K` up to `R`-isogeny,
`Φ_r(A) = 1 ⊗ F_{A/K}`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
noncomputable def IsogenyCategory.relativeFrobenius [CharP K p] (r : ℕ) :
    𝟭 (IsogenyCategory K R) ⟶ twist (iterateFrobenius K p r) where
  app A :=
    haveI : IsMonHom (AlgebraicGeometry.relativeFrobenius p r A.toOver) :=
      isMonHom_app_of_id _ (relativeFrobeniusNatTrans p r) A.toOver
    (1 : R) ⊗ₜ[ℤ] HomGroup.mk (AlgebraicGeometry.relativeFrobenius p r A.toOver)
  naturality A B f := by
    change compR (A := A) (B := B) (C := (twist (iterateFrobenius K p r)).obj B)
        ((1 : R) ⊗ₜ[ℤ] _) f =
      compR (A := A) (B := (twist (iterateFrobenius K p r)).obj A)
        (C := (twist (iterateFrobenius K p r)).obj B)
        (LinearMap.lTensor R (HomGroup.baseChange _ A.toOver B.toOver) f) ((1 : R) ⊗ₜ[ℤ] _)
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul c g =>
      rw [LinearMap.lTensor_tmul, compR_tmul, compR_tmul, _root_.one_mul, _root_.mul_one]
      exact congrArg _ (HomGroup.ext ((relativeFrobeniusNatTrans p r).naturality g.hom))

/-- `(σ^r)^s ≅ σ^{rs}`: the `s`-th power of the twist along `x ↦ x^{p^r}` is the twist along
`x ↦ x^{p^{rs}}` (pullback pasting).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
noncomputable def IsogenyCategory.powTwistIso [CharP K p] (r : ℕ) : (s : ℕ) →
    Endofunctor.pow (twist (R := R) (iterateFrobenius K p r)) s ≅
      twist (iterateFrobenius K p (r * s))
  | 0 => twistIdIso _ (iterateFrobenius_zero K p)
  | s + 1 => Functor.isoWhiskerRight (powTwistIso r s) _ ≪≫ twistCompIso _ _ _ (by
      rw [← iterateFrobenius_add, Nat.mul_succ, Nat.add_comm])

end Frobenius

variable (p : ℕ) [Fact p.Prime]
set_option hygiene false in
local notation "𝔽ₚᵃ" => AlgebraicClosure (ZMod p)
set_option hygiene false in
local notation "ℤ₍ₚ₎" => Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- A virtual abelian variety over `k_r`, up to prime-to-`p` isogeny: `(A, u)`, `A` over
`𝔽ₚᵃ` up to prime-to-`p` isogeny (`Hom = ℤ₍ₚ₎ ⊗ Hom`), `u : σ^r(A) → A` a prime-to-`p` isogeny,
`σ^r` the twist along `x ↦ x^{p^r}`. In the code this is an invertible algebra for the twist
by the `r`-th iterated Frobenius on the isogeny category over `ℤ₍ₚ₎`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
abbrev VirtualAbelianVariety (r : ℕ+) : Type _ :=
  Endofunctor.InvertibleAlgebra (IsogenyCategory.twist (R := ℤ₍ₚ₎) (iterateFrobenius 𝔽ₚᵃ p r))

/-- `dim (A, u) = dim A`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable abbrev VirtualAbelianVariety.dim {r : ℕ+} (X : VirtualAbelianVariety p r) :
    WithBot ℕ∞ :=
  X.obj.a.dim

/-- The Frobenius element `π_A = u ∘ Φ_r ∈ End(A)` of a virtual abelian variety `(A, u)`, `Φ_r`
the relative `p^r`-Frobenius.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
noncomputable abbrev VirtualAbelianVariety.frobenius {r : ℕ+} (X : VirtualAbelianVariety p r) :
    X.obj.a ⟶ X.obj.a :=
  Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X

/-- Base change from `k_r` to `k_{rs}`: `(A, u) ↦ (A, u ∘ σ^r(u) ∘ ⋯ ∘ σ^{r(s-1)}(u))`, read in
`VirtualAbelianVariety p (r s)` through `(σ^r)^s ≅ σ^{rs}`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (opening paragraph).
Catalogue: nt-con-base-change-functor-on-virtual-abelian-varieties. -/
noncomputable def VirtualAbelianVariety.baseChange (r s : ℕ+) :
    VirtualAbelianVariety p r ⥤ VirtualAbelianVariety p (r * s) :=
  Endofunctor.InvertibleAlgebra.baseChange s ⋙
    Endofunctor.InvertibleAlgebra.mapIso (IsogenyCategory.powTwistIso p r s)

/-- `A₀ ⊗_{k_r} 𝔽ₚᵃ` along an embedding `k_r → 𝔽ₚᵃ`, as an abelian variety over `𝔽ₚᵃ` up to
prime-to-`p` isogeny.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable abbrev ofModel {k : Type} [Field k] (emb : k →+* 𝔽ₚᵃ) (A₀ : IsogenyCategory k ℤ₍ₚ₎) :
    IsogenyCategory 𝔽ₚᵃ ℤ₍ₚ₎ where
  toOver := baseChange emb A₀.toOver
  isProper := inferInstanceAs
    (IsProper (pullback.snd A₀.toOver.hom (Spec.map (CommRingCat.ofHom emb))))
  geometricallyIntegral := inferInstanceAs
    (GeometricallyIntegral (pullback.snd A₀.toOver.hom (Spec.map (CommRingCat.ofHom emb))))

/-- The canonical descent isomorphism `σ^r(A₀ ⊗ 𝔽ₚᵃ) ≅ A₀ ⊗ 𝔽ₚᵃ` of `A₀` over a field `k_r` with
`p^r` elements (pullback pasting, as `σ^r ∘ emb = emb`).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable def canonicalDescent (r : ℕ+) {k : Type} [Field k] [Fintype k]
    (hk : Fintype.card k = p ^ (r : ℕ)) (emb : k →+* 𝔽ₚᵃ) (A₀ : Over (Spec (.of k))) :
    baseChange (iterateFrobenius 𝔽ₚᵃ p r) (baseChange emb A₀) ≅ baseChange emb A₀ :=
  have h : (iterateFrobenius 𝔽ₚᵃ p r).comp emb = emb := RingHom.ext fun x => by
    rw [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hk, FiniteField.pow_card]
  (baseChangeCompIso emb _ emb h).app A₀

/-- The virtual abelian variety `(A₀ ⊗ 𝔽ₚᵃ, u)` of an abelian variety `A₀` over `k_r`, `u` the
canonical descent isomorphism.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-virtual-abelian-variety-over-a-finite-field-up-to-prime-to-p. -/
noncomputable def virtualOfModel (r : ℕ+) {k : Type} [Field k] [Fintype k]
    (hk : Fintype.card k = p ^ (r : ℕ)) (emb : k →+* 𝔽ₚᵃ) (A₀ : IsogenyCategory k ℤ₍ₚ₎) :
    VirtualAbelianVariety p r :=
  have h : (iterateFrobenius 𝔽ₚᵃ p r).comp emb = emb := RingHom.ext fun x => by
    rw [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hk, FiniteField.pow_card]
  haveI : IsMonHom (canonicalDescent p r hk emb A₀.toOver).hom :=
    isMonHom_app_of_comp _ _ _ (baseChangeCompIso emb _ emb h).hom A₀.toOver
  ⟨⟨ofModel p emb A₀, (IsogenyCategory.isoMk (A := (IsogenyCategory.twist
    (iterateFrobenius 𝔽ₚᵃ p r)).obj (ofModel p emb A₀)) (B := ofModel p emb A₀)
      (canonicalDescent p r hk emb A₀.toOver)).hom⟩, inferInstance⟩

/-- The `q`-power Frobenius endomorphism of `A₀` over `k_r`, `q = p^r`: `F_{A₀/k_r}` followed by
`A₀^{(q)} = A₀` (as `x ↦ x^q` is the identity of `k_r`).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-frobenius-endomorphism-3. -/
noncomputable def frobModel (r : ℕ+) {k : Type} [Field k] [Fintype k] [CharP k p]
    (hk : Fintype.card k = p ^ (r : ℕ)) (A₀ : Over (Spec (.of k))) : A₀ ⟶ A₀ :=
  have h : iterateFrobenius k p r = RingHom.id k :=
    RingHom.ext fun x => by rw [iterateFrobenius_def, ← hk, FiniteField.pow_card]; rfl
  relativeFrobenius p r A₀ ≫ (baseChangeIdIso _ h).inv.app A₀

section Tate
variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- `T_ℓ(f) : T_ℓ A → T_ℓ B`, `(x_n) ↦ (f ∘ x_n)`, a `ℤ_ℓ`-linear map.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def tateModuleMap {A B : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A] [GrpObj B]
    [IsCommMonObj B] (f : A ⟶ B) [IsMonHom f] :
    Additive (tateModule A ℓ) →ₗ[ℤ_[ℓ]] Additive (tateModule B ℓ) where
  toFun x := Additive.ofMul ⟨fun n => (Additive.toMul x).1 n ≫ f, by
    change (Additive.toMul x).1 0 ≫ f = 1; rw [(Additive.toMul x).2.1, MonObj.one_comp],
    fun n => by
      change ((Additive.toMul x).1 (n + 1) ≫ f) ^ ℓ = (Additive.toMul x).1 n ≫ f
      rw [← MonObj.pow_comp, (Additive.toMul x).2.2]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => MonObj.mul_comp _ _ f)
  map_smul' _ _ := Subtype.ext (funext fun _ => MonObj.pow_comp _ _ f)

/-- `Hom(A, B) → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)`, additive.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def tateModuleHom (A B : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] [GrpObj B]
    [IsCommMonObj B] :
    HomGroup A B →+ (Additive (tateModule A ℓ) →ₗ[ℤ_[ℓ]] Additive (tateModule B ℓ)) where
  toFun g := tateModuleMap ℓ g.hom
  map_zero' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => MonObj.comp_one _)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (funext fun _ => MonObj.comp_mul _ _ _)

/-- The rational Tate module `V_ℓ A = ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓ A` (`H_ℓ(A, ℚ_ℓ)`), `T_ℓ A` the Canon
`tateModule`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
abbrev IsogenyCategory.rationalTateModule (A : IsogenyCategory k R) : Type u :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] Additive (tateModule A.toOver ℓ)

/-- `ℤ₍ₚ₎ ⊆ ℚ → ℚ_ℓ`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def localizationToPadic : ℤ₍ₚ₎ →+* ℚ_[ℓ] :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom ℚ_[ℓ])
    fun y => IsUnit.mk0 _ (by
      have hy : (y : ℤ) ≠ 0 := fun h => y.2 (h ▸ Ideal.zero_mem _)
      rw [eq_intCast]; exact_mod_cast hy)

/-- The `ℚ_ℓ`-linear action `c ⊗ f ↦ c · (1 ⊗ T_ℓ f)` of `Hom = ℤ₍ₚ₎ ⊗ Hom(A, B)` on `V_ℓ`,
for a prime `ℓ ≠ p`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def IsogenyCategory.tateAction (_hℓ : ℓ ≠ p) {A B : IsogenyCategory k ℤ₍ₚ₎} :
    (A ⟶ B) →ₗ[ℤ] (A.rationalTateModule ℓ →ₗ[ℚ_[ℓ]] B.rationalTateModule ℓ) :=
  let F := (LinearMap.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] _ _).toAddMonoidHom.comp
    (tateModuleHom ℓ A.toOver B.toOver)
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun c g => localizationToPadic p ℓ c • F g)
    (fun _ _ _ => by rw [map_add, add_smul]) (fun _ _ _ => by rw [map_zsmul, smul_assoc])
    (fun _ _ _ => by rw [map_add, smul_add]) (fun _ _ _ => by rw [map_zsmul, smul_comm]))

/-- The action of `π_A` on `V_ℓ A` (`ℓ ≠ p`) of a virtual abelian variety `(A, u)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable abbrev VirtualAbelianVariety.tateFrobenius (hℓ : ℓ ≠ p) {r : ℕ+}
    (X : VirtualAbelianVariety p r) : Module.End ℚ_[ℓ] (X.obj.a.rationalTateModule ℓ) :=
  IsogenyCategory.tateAction p ℓ hℓ (VirtualAbelianVariety.frobenius p X)

/-- The prime-to-`p` Tate module `T^p A = ∏_{ℓ ≠ p} T_ℓ A`: the systems `(x_m)` of the adelic Tate
module `T_f A` with `x_{p^i} = 1` for every `i`, i.e. the kernel of `T_f A → T_p A`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def primeToPTateModule (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] :
    Subgroup (adelicTateModule A) where
  carrier := {x | ∀ i : ℕ, x.1 (⟨p, (Fact.out : p.Prime).pos⟩ ^ i) = 1}
  mul_mem' {x y} hx hy i := by
    change x.1 _ * y.1 _ = 1
    rw [hx i, hy i, _root_.mul_one]
  one_mem' _ := rfl
  inv_mem' {x} hx i := by
    change (x.1 _)⁻¹ = 1
    rw [hx i, inv_one]

/-- `T^p(f) : T^p A → T^p B`, `(x_m) ↦ (f ∘ x_m)`, for a homomorphism `f : A → B`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def primeToPTateModuleMap {A B : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
    [GrpObj B] [IsCommMonObj B] (f : A ⟶ B) [IsMonHom f] :
    primeToPTateModule p A →* primeToPTateModule p B where
  toFun x := ⟨adelicTateModule.map
      { toFun := fun y => y ≫ f, map_one' := MonObj.one_comp f,
        map_mul' := fun y z => MonObj.mul_comp y z f } x.1, fun i => by
    change x.1.1 _ ≫ f = 1
    rw [x.2 i, MonObj.one_comp]⟩
  map_one' := Subtype.ext (Subtype.ext (funext fun _ => MonObj.one_comp f))
  map_mul' _ _ := Subtype.ext (Subtype.ext (funext fun _ => MonObj.mul_comp _ _ f))

/-- `Hom(A, B) → Hom_ℤ(T^p A, T^p B)`, additive.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def primeToPTateModuleHom (A B : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]
    [GrpObj B] [IsCommMonObj B] :
    HomGroup A B →+
      (Additive (primeToPTateModule p A) →ₗ[ℤ] Additive (primeToPTateModule p B)) where
  toFun g := (MonoidHom.toAdditive (primeToPTateModuleMap p g.hom)).toIntLinearMap
  map_zero' := LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun m =>
    MonObj.comp_one ((Additive.toMul x).1.1 m)))
  map_add' g h := LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun m =>
    MonObj.comp_mul ((Additive.toMul x).1.1 m) g.hom h.hom))

/-- The prime-to-`p` adelic Tate module `H_1(A, 𝔸_f^p) = ℚ ⊗_ℤ T^p A` (`= 𝔸_f^p ⊗_{Ẑ^p} T^p A`),
as a `ℚ`-module. A `def`, with its group and `ℚ`-module structures declared once below, so that
instance search does not re-derive them through the group-object structure of `A` at every use.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
def IsogenyCategory.rationalPrimeToPTateModule (A : IsogenyCategory k R) : Type u :=
  ℚ ⊗[ℤ] Additive (primeToPTateModule p A.toOver)

/-- The additive group of `H_1(A, 𝔸_f^p) = ℚ ⊗_ℤ T^p A`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable instance IsogenyCategory.rationalPrimeToPTateModule.instAddCommGroup
    (A : IsogenyCategory k R) : AddCommGroup (A.rationalPrimeToPTateModule p) :=
  TensorProduct.addCommGroup

/-- The `ℚ`-vector space structure of `H_1(A, 𝔸_f^p) = ℚ ⊗_ℤ T^p A`, through the left factor.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable instance IsogenyCategory.rationalPrimeToPTateModule.instModule
    (A : IsogenyCategory k R) : Module ℚ (A.rationalPrimeToPTateModule p) :=
  TensorProduct.leftModule

/-- `ℤ₍ₚ₎ ⊆ ℚ`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def localizationToRat : ℤ₍ₚ₎ →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom ℚ)
    fun y => IsUnit.mk0 _ (by
      have hy : (y : ℤ) ≠ 0 := fun h => y.2 (h ▸ Ideal.zero_mem _)
      rw [eq_intCast]; exact_mod_cast hy)

/-- The `ℚ`-linear action `c ⊗ f ↦ c · (1 ⊗ T^p f)` of `Hom = ℤ₍ₚ₎ ⊗ Hom(A, B)` on
`H_1(·, 𝔸_f^p)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable def IsogenyCategory.primeToPTateAction {A B : IsogenyCategory k ℤ₍ₚ₎} :
    (A ⟶ B) →ₗ[ℤ]
      (A.rationalPrimeToPTateModule p →ₗ[ℚ] B.rationalPrimeToPTateModule p) :=
  let F : HomGroup A.toOver B.toOver →+
      (A.rationalPrimeToPTateModule p →ₗ[ℚ] B.rationalPrimeToPTateModule p) :=
    (LinearMap.baseChangeHom ℤ ℚ _ _).toAddMonoidHom.comp
      (primeToPTateModuleHom p A.toOver B.toOver)
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun c g => localizationToRat p c • F g)
    (fun _ _ _ => by simp only [map_add, add_smul])
    (fun _ _ _ => by simp only [map_zsmul, smul_assoc])
    (fun _ _ _ => by simp only [map_add, smul_add])
    (fun _ _ _ => by simp only [map_zsmul]; exact smul_comm _ _ _))

/-- The action of `π_A` on `H_1(A, 𝔸_f^p)` of a virtual abelian variety `(A, u)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (p. 403).
Catalogue: nt-con-tate-module-4. -/
noncomputable abbrev VirtualAbelianVariety.primeToPTateFrobenius {r : ℕ+}
    (X : VirtualAbelianVariety p r) :
    Module.End ℚ (X.obj.a.rationalPrimeToPTateModule p) :=
  IsogenyCategory.primeToPTateAction p (VirtualAbelianVariety.frobenius p X)

end Tate

end AlgebraicGeometry
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- `e` is a Weil pairing for `(π, c)`: nondegenerate, alternating, `e(πv, πw) = c e(v, w)` (the
`ℚ_ℓ(1)`-valued form on `H_ℓ` induced by a `c`-polarization, `ℚ_ℓ(1)` trivialised).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.1).
Catalogue: nt-con-weil-pairing. -/
def LinearMap.BilinForm.IsWeilPairing (π : Module.End F V) (c : F) (e : LinearMap.BilinForm F V) :
    Prop := e.IsAlt ∧ e.Nondegenerate ∧ ∀ v w, e (π v) (π w) = c * e v w

/-- `e` is a crystalline pairing for a `σ`-linear `Φ`: nondegenerate, alternating, with
`e(Φv, Φw) = c' σ(e(v, w))` (on `H` over `L_r`; the source adds `Nm_{L_r/ℚ_p} c' = c⁻¹`).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.1).
Catalogue: nt-con-p-adic-crystalline-alternating-pairing-on-h-induced-by-a-c-p. -/
def LinearMap.BilinForm.IsCrystallinePairing (σ : F →+* F) (Φ : V →ₛₗ[σ] V) (c' : F)
    (e : LinearMap.BilinForm F V) : Prop :=
  e.IsAlt ∧ e.Nondegenerate ∧ ∀ v w, e (Φ v) (Φ w) = c' * σ (e v w)
