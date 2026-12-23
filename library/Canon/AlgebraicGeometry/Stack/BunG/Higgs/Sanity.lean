import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct AlgebraicGeometry
  Matrix.GeneralLinearGroup

namespace HiggsSanity

/-- A left adjoint between categories with zero morphisms preserves zero objects. -/
theorem isZero_obj_of_adjunction {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} (hX : IsZero X) :
    IsZero (F.obj X) := by
  have := adj.isLeftAdjoint
  exact F.map_isZero hX

/-- `P ⊗ 0 = 0` for presheaves of modules. -/
theorem isZero_tensorObj {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (P N : _root_.PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (hN : IsZero N) :
    IsZero (P ⊗ N) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hN.eq_of_src (𝟙 N) 0]
  ext X : 1
  simp
  rfl

/-- `M ⊗ 0 = 0`: the twist really tensors with `Ω`. Fails if `M ⊗ Ω` ignores `Ω` (a Higgs field
`M → M` instead of `M → M ⊗ Ω`).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem isZero_tensorRight_obj {Y : Scheme.{u}} (M N : Y.Modules) (hN : IsZero N) :
    IsZero ((Scheme.Modules.sheafTensorRight N).obj M) := by
  let := Presheaf.isLocallyInjective_of_injective (Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ _ _ h => h
  let := Presheaf.isLocallySurjective_of_surjective (J := Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ x => ⟨x, rfl⟩
  have hN' : IsZero ((Scheme.Modules.toPresheafOfModules Y).obj N) := Functor.map_isZero _ hN
  have hT := isZero_tensorObj (R := Y.presheaf) ((Scheme.Modules.toPresheafOfModules Y).obj M)
    ((Scheme.Modules.toPresheafOfModules Y).obj N) hN'
  dsimp only [Scheme.Modules.sheafTensorRight, Functor.comp_obj]
  exact isZero_obj_of_adjunction
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)) hT

/-- With `Ω = 0` every Higgs field vanishes. Fails if the Higgs field is an endomorphism of `M`.
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem field_eq_zero_of_isZero {Y : Scheme.{u}} {Ω : Y.Modules} {n : ℕ} (hΩ : IsZero Ω)
    (E : HiggsPair Y Ω n) : E.field = 0 :=
  (isZero_tensorRight_obj E.bundle Ω hΩ).eq_of_tgt _ _

/-- The trivial bundle `𝒪_Y^n`. -/
abbrev freeMod (Y : Scheme.{u}) (n : ℕ) : Y.Modules :=
  SheafOfModules.free.{u} (R := Y.ringCatSheaf) (ULift.{u} (Fin n))

/-- `𝒪_Y^n` is a vector bundle of rank `n`. Fails if the rank is miscounted.
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem isLocallyFreeOfRank_free (Y : Scheme.{u}) (n : ℕ) :
    Scheme.Modules.IsLocallyFreeOfRank n (freeMod Y n) :=
  ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).localGeneratorsData,
    inferInstance, fun _ => ⟨Equiv.ulift⟩⟩

section Moduli

variable {X S : Scheme.{u}} (p : X ⟶ S) (Ω : X.Modules) (n : ℕ)

/-- The fibre of `T^*Bun_n` over `T` is a groupoid. Fails if it is the category of Higgs pairs
with all (non-invertible) morphisms.
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem nonempty_groupoid_fibre (T : Over S) :
    Nonempty (Groupoid.{u} (HiggsModuli.Fibre p Ω n T)) :=
  ⟨inferInstance⟩

variable {p Ω n} in
/-- Exclusion: with `Ω = 0` every point of `T^*Bun_n` has zero Higgs field, over every `T`. Fails if
the field is twisted by anything but `pr_X^* Ω` (for instance by `𝒪`, or not at all).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem HiggsModuli.field_eq_zero_of_isZero (hΩ : IsZero Ω) (E : HiggsModuli p Ω n) :
    E.pair.field = 0 :=
  (isZero_tensorRight_obj _ _ (isZero_obj_of_adjunction
    (Scheme.Modules.pullbackPushforwardAdjunction _) hΩ)).eq_of_tgt _ _

variable {p Ω n} in
/-- Every point `(T, M)` of `Bun_n` lifts to `T^*Bun_n` (zero Higgs field) over the projection
`T^*Bun_n → Bun_n`. Fails if `T^*Bun_n` is not built over all of `Bun_n` (another rank, another
base, or bundles on `X` rather than on `X ×_S T`).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem exists_toBunVect_eq (b : BunVect p n) : ∃ E : HiggsModuli p Ω n, E.toBunVect = b :=
  ⟨⟨b, (0 : (b.obj.obj.fiber : ((Over.pullback p).obj b.obj.obj.base).left.Modules) ⟶ _)⟩, rfl⟩

end Moduli

/-- The trivial bundle `𝒪_Y^n` with the zero Higgs field. -/
def zeroPair (Y : Scheme.{u}) (Ω : Y.Modules) (n : ℕ) : HiggsPair Y Ω n where
  bundle := freeMod Y n
  isLocallyFreeOfRank := isLocallyFreeOfRank_free Y n
  field := 0

/-- The point `Spec ℂ`. -/
abbrev pt : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The trivial rank-`2` bundle on a point with the zero Higgs field (degenerate: `X` a point).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem nonempty_higgsPair_pt : Nonempty (HiggsPair pt (SheafOfModules.unit pt.ringCatSheaf) 2) :=
  ⟨zeroPair _ _ _⟩

/-- The identity morphism of the zero Higgs pair on a point (degenerate: the identity map).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem nonempty_higgsPairHom_pt :
    Nonempty (HiggsPair.Hom (zeroPair pt (SheafOfModules.unit pt.ringCatSheaf) 2)
      (zeroPair pt (SheafOfModules.unit pt.ringCatSheaf) 2)) :=
  ⟨⟨𝟙 _, by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]⟩⟩

/-- A point of `T^*Bun_2` for `X = S = Spec ℂ` over `T = S`: the zero Higgs field on `𝒪^2`
(degenerate: `X` a point).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem nonempty_higgsModuli_pt :
    Nonempty (HiggsModuli (𝟙 pt) (SheafOfModules.unit pt.ringCatSheaf) 2) :=
  (exists_toBunVect_eq (Ω := SheafOfModules.unit pt.ringCatSheaf)
    ⟨⟨⟨Over.mk (𝟙 pt), freeMod _ 2⟩⟩, isLocallyFreeOfRank_free _ 2⟩).nonempty

/-- Exclusion: on `Spec ℂ` no Higgs pair of rank `1` has the zero module as its bundle (a local
frame `𝒪_U ≅ M|_U` on a nonempty open `U` would force `Γ(U, 𝒪) = 0`). Fails if the bundle of a
Higgs pair need not be locally free of rank `n` (any `𝒪_Y`-module, for instance `0`).
Catalogue: rt-def-higgs-bundle-moduli. -/
theorem not_isZero_bundle_pt (E : HiggsPair pt (SheafOfModules.unit pt.ringCatSheaf) 1) :
    ¬ IsZero E.bundle := by
  intro hM
  obtain ⟨q, hq, hI⟩ := E.isLocallyFreeOfRank
  obtain ⟨x⟩ : Nonempty pt := inferInstance
  obtain ⟨V, -, ⟨i, ⟨g⟩⟩, hxV⟩ := q.coversTop ⊤ x trivial
  have h1 : IsZero (E.bundle.over (q.X i)) := by
    rw [IsZero.iff_id_eq_zero]
    have h := congrArg (SheafOfModules.overFunctor _ (q.X i)).map (hM.eq_of_src (𝟙 E.bundle) 0)
    exact ((SheafOfModules.overFunctor _ (q.X i)).map_id E.bundle).symm.trans (h.trans rfl)
  have := hq.isIso i
  have h2 := h1.of_iso (asIso (q.generators i).π)
  obtain ⟨j⟩ : Nonempty (q.generators i).I := ⟨(hI i).some.symm 0⟩
  have h3 : IsZero (SheafOfModules.unit (pt.ringCatSheaf.over (q.X i))) := by
    set N := SheafOfModules.unit (pt.ringCatSheaf.over (q.X i))
    let r : SheafOfModules.free (q.generators i).I ⟶ N :=
      N.freeHomEquiv.symm fun _ => N.unitHomEquiv (𝟙 N)
    have hr : SheafOfModules.ιFree j ≫ r = 𝟙 N := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      simp [r]
    rw [IsZero.iff_id_eq_zero]
    exact hr.symm.trans ((congrArg (· ≫ r) (h2.eq_of_tgt (SheafOfModules.ιFree j) 0)).trans
      zero_comp)
  have h4 := congrArg (fun φ => φ.val.app (Opposite.op (Over.mk (𝟙 (q.X i)))))
    (h3.eq_of_src (𝟙 _) 0)
  have : Nonempty (q.X i) := ⟨⟨x, g.le hxV⟩⟩
  have h5 : (1 : Γ(pt, q.X i)) = 0 := congrArg (fun φ => φ.hom (1 : Γ(pt, q.X i))) h4
  exact one_ne_zero h5

/-- On `GL_1`, the entry of `g⁻¹` is regular (it is `det⁻¹`). Fails if the coordinate ring is
that of matrices (no `det⁻¹`).
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem inv_entry_mem_regularFunctions :
    (fun g : GL (Fin 1) ℂ => ((g⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ∈
      regularFunctions 1 := by
  have : (fun g : GL (Fin 1) ℂ => ((g⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
      fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ).det⁻¹ := by
    funext g
    have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0)
      (congrArg Units.val (inv_mul_cancel g))
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq] at h
    rw [Matrix.det_fin_one, eq_inv_of_mul_eq_one_left h]
  rw [this]
  exact Algebra.subset_adjoin (Or.inr rfl)

/-- The trivial subgroup of `GL_n(ℂ)` is algebraic, cut out by `g_ij - δ_ij`. Fails if the zero
set is taken of the wrong functions.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem isAlgebraicSubgroup_bot (n : ℕ) : IsAlgebraicSubgroup n ⊥ := by
  refine ⟨Set.range fun ij : Fin n × Fin n =>
    (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) -
      algebraMap ℂ _ ((1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2), ?_, ?_⟩
  · rintro _ ⟨ij, rfl⟩
    exact sub_mem (Algebra.subset_adjoin (Or.inl ⟨ij, rfl⟩))
      (Subalgebra.algebraMap_mem (S := regularFunctions n) _)
  · ext g
    simp only [Subgroup.coe_bot, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.forall_mem_range,
      Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero,
      Prod.forall]
    constructor
    · rintro rfl i j; rfl
    · intro h; exact Matrix.GeneralLinearGroup.ext fun i j => h i j

/-- An algebraic subgroup is Zariski-closed: a point at which every regular function vanishing
on `G` vanishes lies in `G`. Fails if ⸢algebraic⸣ only asks `G` to lie in some zero set.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem mem_of_isAlgebraicSubgroup {n : ℕ} {G : Subgroup (GL (Fin n) ℂ)}
    (hG : IsAlgebraicSubgroup n G) (g : GL (Fin n) ℂ)
    (hg : ∀ φ ∈ regularFunctions n, (∀ h ∈ G, φ h = 0) → φ g = 0) : g ∈ G := by
  obtain ⟨I, hI, hGI⟩ := hG
  have hh : ∀ h ∈ G, ∀ φ ∈ I, φ h = 0 := fun h hh => by
    have : h ∈ (G : Set (GL (Fin n) ℂ)) := hh
    rw [hGI] at this
    exact this
  have : g ∈ (G : Set (GL (Fin n) ℂ)) := by
    rw [hGI]
    exact fun φ hφ => hg φ (hI hφ) fun h hh' => hh h hh' φ hφ
  exact this

/-- Matrix coefficients of an algebraic representation are regular. Fails if every
finite-dimensional representation counts as algebraic.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem coeff_mem_regularFunctions {n : ℕ} (V : (IsAlgebraicRep n).FullSubcategory) (v : V.obj.V)
    (ℓ : Module.Dual ℂ V.obj.V) : (fun g => ℓ (V.obj.ρ g v)) ∈ regularFunctions n :=
  V.property.2 v ℓ

/-- The unipotent `u = [[1, 1], [0, 1]]` in `GL₂(ℂ)`. -/
def unip : GL (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- In `ℂ²`, `u e₁ = e₀ + e₁`. Fails for the trivial action, for `g ↦ gᵀ` (which gives
`e₁`) and for `g ↦ g⁻¹` (which gives `e₁ - e₀`).
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem stdAlgRep_unip : (stdAlgRep 2).obj.ρ unip (Pi.single 1 1) = ![1, 1] := by
  change stdRep 2 unip (Pi.single 1 1) = ![1, 1]
  ext i
  fin_cases i <;>
    simp [stdRep, unip, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `ℂ ⊗ W ⊆ ℂ ⊗ V` is `W` under `ℂ ⊗ V ≅ V`. -/
theorem map_lid_baseChange (W : Submodule ℂ V) :
    (W.baseChange ℂ).map (TensorProduct.lid ℂ V).toLinearMap = W := by
  rw [Submodule.baseChange, ← LinearMap.range_comp]
  have : (TensorProduct.lid ℂ V).toLinearMap ∘ₗ W.subtype.baseChange ℂ =
      W.subtype ∘ₗ (TensorProduct.lid ℂ W).toLinearMap := by
    ext w; simp
  rw [this, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- A subspace `K = W` of `V` is, under `b = (ℂ ⊗ V ≅ V)⁻¹`, the subspace `ℂ ⊗ W`. -/
theorem map_lid_symm {K W : Submodule ℂ V} (h : K = W) :
    K.map (TensorProduct.lid ℂ V).symm.toLinearMap = W.baseChange ℂ :=
  (Submodule.map_symm_eq_iff _).2 (h ▸ map_lid_baseChange K)

/-- The converse of `map_lid_symm`. -/
theorem eq_of_map_lid_symm {K W : Submodule ℂ V}
    (h : K.map (TensorProduct.lid ℂ V).symm.toLinearMap = W.baseChange ℂ) : W = K := by
  have := (Submodule.map_symm_eq_iff _).1 h
  rwa [map_lid_baseChange] at this

/-- `φ_A(A ⊗ U) = A ⊗ φ(U)`. -/
theorem map_baseChange_submodule {A : Type} [CommRing A] [Algebra ℂ A] {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (φ : V →ₗ[ℂ] W)
    (U : Submodule ℂ V) :
    (U.baseChange A).map (φ.baseChange A) = (U.map φ).baseChange A := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext t
  simp

/-- Lifts are carried along isomorphisms of algebraic representations: for `φ : V ≅ W`, if
`U ⊆ V` is, under `b_V`, the fibre of a sub-object of `P ×^{GL_n} V`, then `φ(U) ⊆ W` is, under
`b_W`, the fibre of a sub-object of `P ×^{GL_n} W`. So which subspaces `IsMonodromyIn` lifts
depends on `V` only up to isomorphism. Fails if the frame `b` need not be natural in `V` (then
`b_W` is unrelated to `b_V`).
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem exists_sub_map_iso {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A : Type}
    [CommRing A] [Algebra ℂ A] {n : ℕ} (E : FramedHiggsBundle 𝒞 A n)
    {V W : (IsAlgebraicRep n).FullSubcategory} (φ : V ≅ W) (U : Submodule ℂ V.obj.V)
    (h : ∃ (F : 𝒞) (i : F ⟶ E.assoc.obj V), Mono i ∧
      (LinearMap.range (E.fibre.map i).hom).map (E.frame V).toLinearMap = U.baseChange A) :
    ∃ (F : 𝒞) (i : F ⟶ E.assoc.obj W), Mono i ∧
      (LinearMap.range (E.fibre.map i).hom).map (E.frame W).toLinearMap =
        (U.map ((IsAlgebraicRep n).ι.map φ.hom).hom.toLinearMap).baseChange A := by
  obtain ⟨F, i, hi, hU⟩ := h
  refine ⟨F, i ≫ E.assoc.map φ.hom, inferInstance, ?_⟩
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.range_comp, ← Submodule.map_comp,
    E.frame_natural φ.hom, Submodule.map_comp, hU, map_baseChange_submodule]

/-- A Higgs vector space `(V, θ)`. -/
structure HiggsVect where
  /-- The vector space. -/
  V : ModuleCat.{0} ℂ
  /-- The Higgs field, the coefficient of `dt`. -/
  θ : V ⟶ V

namespace HiggsVect

/-- A map of Higgs vector spaces. -/
@[ext]
structure Hom (X Y : HiggsVect) where
  /-- The linear map. -/
  hom : X.V ⟶ Y.V
  comm : X.θ ≫ hom = hom ≫ Y.θ

/-- The category of Higgs vector spaces. -/
instance : Category HiggsVect where
  Hom := Hom
  id X := ⟨𝟙 _, by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩

/-- Maps are determined by their linear maps. -/
@[ext]
theorem hom_ext {X Y : HiggsVect} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The underlying space. -/
def forget : HiggsVect ⥤ ModuleCat.{0} ℂ where
  obj X := X.V
  map f := f.hom

instance : forget.Faithful := ⟨fun h => Hom.ext h⟩

/-- A linear isomorphism intertwining the fields. -/
def isoMk {X Y : HiggsVect} (e : X.V ≅ Y.V) (h : X.θ ≫ e.hom = e.hom ≫ Y.θ) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- `X ◁ f`. -/
def whiskerLeftHom (X : HiggsVect) {Y₁ Y₂ : HiggsVect} (f : Y₁ ⟶ Y₂) :
    HiggsVect.mk (X.V ⊗ Y₁.V) (X.θ ▷ Y₁.V + X.V ◁ Y₁.θ) ⟶
      HiggsVect.mk (X.V ⊗ Y₂.V) (X.θ ▷ Y₂.V + X.V ◁ Y₂.θ) :=
  ⟨X.V ◁ f.hom, by
    rw [Preadditive.add_comp, Preadditive.comp_add, whisker_exchange, ← whiskerLeft_comp,
      ← whiskerLeft_comp, f.comm]⟩

/-- `f ▷ Y`. -/
def whiskerRightHom {X₁ X₂ : HiggsVect} (f : X₁ ⟶ X₂) (Y : HiggsVect) :
    HiggsVect.mk (X₁.V ⊗ Y.V) (X₁.θ ▷ Y.V + X₁.V ◁ Y.θ) ⟶
      HiggsVect.mk (X₂.V ⊗ Y.V) (X₂.θ ▷ Y.V + X₂.V ◁ Y.θ) :=
  ⟨f.hom ▷ Y.V, by
    rw [Preadditive.add_comp, Preadditive.comp_add, ← comp_whiskerRight, ← comp_whiskerRight,
      f.comm, whisker_exchange]⟩

/-- The tensor structure `(V, θ) ⊗ (W, θ') = (V ⊗ W, θ ⊗ 1 + 1 ⊗ θ')`, unit `(ℂ, 0)`. -/
instance : MonoidalCategoryStruct HiggsVect where
  tensorObj X Y := ⟨X.V ⊗ Y.V, X.θ ▷ Y.V + X.V ◁ Y.θ⟩
  whiskerLeft := whiskerLeftHom
  whiskerRight := whiskerRightHom
  tensorHom f g := whiskerRightHom f _ ≫ whiskerLeftHom _ g
  tensorUnit := ⟨𝟙_ _, 0⟩
  associator X Y Z := isoMk (α_ X.V Y.V Z.V) (by
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add,
      associator_naturality_left, associator_naturality_middle, associator_naturality_right,
      add_assoc])
  leftUnitor X := isoMk (λ_ X.V) (by
    rw [MonoidalPreadditive.zero_whiskerRight, zero_add, leftUnitor_naturality])
  rightUnitor X := isoMk (ρ_ X.V) (by
    rw [MonoidalPreadditive.whiskerLeft_zero, add_zero, rightUnitor_naturality])

/-- The tactic for the equations of `inducingData`. -/
local macro "ind_tac" : tactic => `(tactic| first
  | rfl
  | (simp only [forget, Iso.refl_hom, Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
      Category.id_comp, Category.comp_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.tensorHom_def]; done)
  | (simp only [forget, Iso.refl_hom, Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
      Category.id_comp, Category.comp_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.tensorHom_def]; rfl))

/-- The forgetful functor preserves the tensor structure on the nose. -/
def inducingData : Monoidal.InducingFunctorData forget where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by ind_tac
  whiskerRight_eq _ _ := by ind_tac
  tensorHom_eq _ _ := by ind_tac
  εIso := Iso.refl _
  associator_eq _ _ _ :=
    ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The monoidal category of Higgs vector spaces. -/
instance : MonoidalCategory HiggsVect := Monoidal.induced forget inducingData

/-- The forgetful functor is monoidal. -/
instance : forget.Monoidal := Monoidal.fromInducedMonoidal forget inducingData

end HiggsVect

/-- A family `θ_V` of endomorphisms of the algebraic representations, natural, with
`θ_{V ⊗ W} = θ_V ⊗ 1 + 1 ⊗ θ_W` and `θ_ℂ = 0`. -/
structure HiggsFamily (n : ℕ) where
  /-- The endomorphism `θ_V`. -/
  θ (V : (IsAlgebraicRep n).FullSubcategory) : V.obj.V →ₗ[ℂ] V.obj.V
  natural {V W : (IsAlgebraicRep n).FullSubcategory} (φ : V ⟶ W) (v : V.obj.V) :
    φ.hom.hom (θ V v) = θ W (φ.hom.hom v)
  tensor (V W : (IsAlgebraicRep n).FullSubcategory) (v : V.obj.V) (w : W.obj.V) :
    θ (V ⊗ W) (v ⊗ₜ w) = θ V v ⊗ₜ w + v ⊗ₜ θ W w
  unit (c : ℂ) : θ (𝟙_ _) c = 0

namespace HiggsFamily

variable {n : ℕ} (F : HiggsFamily n)

/-- `V ↦ (V, θ_V)`. -/
def functor : (IsAlgebraicRep n).FullSubcategory ⥤ HiggsVect where
  obj V := ⟨ModuleCat.of ℂ V.obj.V, ModuleCat.ofHom (F.θ V)⟩
  map φ := ⟨ModuleCat.ofHom φ.hom.hom.toLinearMap, by ext v; exact F.natural φ v⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `V ↦ (V, θ_V)` is a tensor functor, with identity structure maps. -/
def coreMonoidal : F.functor.CoreMonoidal where
  εIso := HiggsVect.isoMk (Iso.refl _)
    (ModuleCat.hom_ext (LinearMap.ext fun c => (F.unit c).symm))
  μIso V W := HiggsVect.isoMk (Iso.refl _) (by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun v w => ?_)
    exact (F.tensor V W v w).symm)
  μIso_hom_natural_left _ _ := HiggsVect.hom_ext rfl
  μIso_hom_natural_right _ _ := HiggsVect.hom_ext rfl
  associativity _ _ _ := HiggsVect.hom_ext (by
    refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
  left_unitality _ := HiggsVect.hom_ext (by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  right_unitality _ := HiggsVect.hom_ext (by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- The framed Higgs bundle `V ↦ (V, θ_V)` on a point, `σ^*` the underlying space,
`b = 1 ⊗ -`. -/
def framed : FramedHiggsBundle HiggsVect ℂ n where
  fibre := HiggsVect.forget
  fibreMonoidal := inferInstance
  assoc := F.functor
  assocMonoidal := F.coreMonoidal.toMonoidal
  frame V := (TensorProduct.lid ℂ V.obj.V).symm
  frame_natural φ := LinearMap.ext fun _ => rfl
  frame_tensor V W x y := by
    change (1 : ℂ) ⊗ₜ[ℂ] ((x : V.obj.V) ⊗ₜ[ℂ] (y : W.obj.V)) =
      (AlgebraTensorModule.distribBaseChange ℂ ℂ V.obj.V W.obj.V).symm
        (((1 : ℂ) ⊗ₜ[ℂ] (x : V.obj.V)) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] (y : W.obj.V)))
    erw [AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul]
    rfl
  frame_unit := rfl

end HiggsFamily

/-- `θ_V = 0`. -/
def zeroFamily (n : ℕ) : HiggsFamily n where
  θ _ := 0
  natural _ _ := map_zero _
  tensor _ _ _ _ := by simp
  unit _ := rfl

/-- The framed Higgs bundle on a point with zero Higgs field: `P ×^{GL_n} V = (V, 0)`. -/
def pointModel (n : ℕ) : FramedHiggsBundle HiggsVect ℂ n := (zeroFamily n).framed

/-- The framed Higgs bundle of rank `2` on a point with zero field (degenerate: `X = S` a point).
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem nonempty_framedHiggsBundle_pt : Nonempty (FramedHiggsBundle HiggsVect ℂ 2) :=
  ⟨pointModel 2⟩

/-- `E = P ×^{GL_n} ℂ^n` has rank `n` (on a point, `E = ℂ²` for `n = 2`). Fails if `E` is
associated to another representation.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem finrank_higgsBundle_pointModel :
    Module.finrank ℂ (pointModel 2).higgsBundle.V = 2 := by
  show Module.finrank ℂ (Fin 2 → ℂ) = 2
  simp

/-- The sub-Higgs space `W ⊆ V` of a `θ`-stable subspace, with its inclusion. -/
def subHiggs {X : HiggsVect} (W : Submodule ℂ X.V) (hW : ∀ w ∈ W, X.θ.hom w ∈ W) :
    HiggsVect.mk (ModuleCat.of ℂ W) (ModuleCat.ofHom (X.θ.hom.restrict hW)) ⟶ X :=
  ⟨ModuleCat.ofHom W.subtype, by ext; rfl⟩

/-- That inclusion is a monomorphism. -/
theorem mono_subHiggs {X : HiggsVect} (W : Submodule ℂ X.V) (hW : ∀ w ∈ W, X.θ.hom w ∈ W) :
    Mono (subHiggs W hW) :=
  HiggsVect.forget.mono_of_mono_map
    ((ModuleCat.mono_iff_injective (f := ModuleCat.ofHom W.subtype)).2 W.injective_subtype)

/-- A `θ`-stable subspace is the fibre of a sub-object. -/
theorem exists_sub {n : ℕ} (F : HiggsFamily n) (V : (IsAlgebraicRep n).FullSubcategory)
    (W : Submodule ℂ V.obj.V) (hW : ∀ w ∈ W, F.θ V w ∈ W) :
    ∃ (P : HiggsVect) (i : P ⟶ F.framed.assoc.obj V), Mono i ∧
      (LinearMap.range (F.framed.fibre.map i).hom).map (F.framed.frame V).toLinearMap =
        W.baseChange ℂ :=
  ⟨_, subHiggs (X := F.functor.obj V) W hW, mono_subHiggs _ _,
    map_lid_symm (Submodule.range_subtype W)⟩

/-- On a point with zero field, the monodromy group is trivial (every subspace is a fibre of a
sub-object). Fails if `Mono` is a supremum rather than an intersection.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem pointModel_monodromyGroup (n : ℕ) : (pointModel n).monodromyGroup = ⊥ :=
  le_bot_iff.mp (sInf_le ⟨isAlgebraicSubgroup_bot n, fun V W _ =>
    exists_sub (zeroFamily n) V W fun _ _ => zero_mem _⟩)

/-- `ρ_V(-1)² = 1` on a representation of `GL₁(ℂ)`. -/
theorem rho_negOne_sq (V : (IsAlgebraicRep 1).FullSubcategory) (v : V.obj.V) :
    V.obj.ρ (-1) (V.obj.ρ (-1) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, neg_one_mul, neg_neg, map_one, Module.End.one_apply]

/-- `2 - ρ_V(-1)` on a representation of `GL₁(ℂ)`. -/
def twistLin (V : (IsAlgebraicRep 1).FullSubcategory) : V.obj.V →ₗ[ℂ] V.obj.V :=
  (2 : ℂ) • LinearMap.id - V.obj.ρ (-1)

/-- `(2 + ρ_V(-1)) / 3`, the inverse of `2 - ρ_V(-1)`. -/
def twistInv (V : (IsAlgebraicRep 1).FullSubcategory) : V.obj.V →ₗ[ℂ] V.obj.V :=
  (3 : ℂ)⁻¹ • ((2 : ℂ) • LinearMap.id + V.obj.ρ (-1))

/-- `(2 - r)(2 + r) / 3 = 1` when `r² = 1`. -/
theorem twistLin_twistInv (V : (IsAlgebraicRep 1).FullSubcategory) (v : V.obj.V) :
    twistLin V (twistInv V v) = v := by
  simp only [twistLin, twistInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, rho_negOne_sq]
  module

/-- `(2 + r)(2 - r) / 3 = 1` when `r² = 1`. -/
theorem twistInv_twistLin (V : (IsAlgebraicRep 1).FullSubcategory) (v : V.obj.V) :
    twistInv V (twistLin V v) = v := by
  simp only [twistLin, twistInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_sub, rho_negOne_sq]
  module

/-- The frame `b_V = (ℂ ⊗ V ≅ V)⁻¹ ∘ (2 - ρ_V(-1))` on the point model of `GL₁`. -/
def twistFrame (V : (IsAlgebraicRep 1).FullSubcategory) :
    HiggsVect.forget.obj ((zeroFamily 1).functor.obj V) ≃ₗ[ℂ] ℂ ⊗[ℂ] V.obj.V :=
  ({ twistLin V with
      invFun := twistInv V
      left_inv := twistInv_twistLin V
      right_inv := twistLin_twistInv V } : V.obj.V ≃ₗ[ℂ] V.obj.V).trans
    (TensorProduct.lid ℂ V.obj.V).symm

/-- Exclusion: the point model of `GL₁` (`σ^*` the forgetful tensor functor,
`P ×^{GL₁} V = (V, 0)`) is not a framed Higgs bundle with the frame
`b_V = (ℂ ⊗ V ≅ V)⁻¹ ∘ (2 - ρ_V(-1))`, which is natural and unital but sends `e₀ ⊗ e₀` to
`1 ⊗ e₀ ⊗ e₀` and not to `b(e₀) ⊗ b(e₀) = 9 (1 ⊗ e₀ ⊗ e₀)`. Fails if the frame need not be
compatible with `⊗`.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem not_exists_framedHiggsBundle_twist :
    ¬ ∃ E : FramedHiggsBundle HiggsVect ℂ 1, E.fibre = HiggsVect.forget ∧
      E.assoc = (zeroFamily 1).functor ∧
      HEq E.fibreMonoidal (inferInstance : HiggsVect.forget.Monoidal) ∧
      HEq E.assocMonoidal (zeroFamily 1).coreMonoidal.toMonoidal ∧ HEq E.frame twistFrame := by
  rintro ⟨E, hf, ha, hfm, ham, hb⟩
  cases E with
  | mk fibre fm assoc am frame _ ht _ =>
  dsimp only at hf ha hfm ham hb
  subst hf ha
  cases eq_of_heq hfm
  cases eq_of_heq ham
  cases eq_of_heq hb
  have hρ : stdRep 1 (-1) (Pi.single 0 1) = -Pi.single 0 1 := by
    ext i
    fin_cases i
    simp [stdRep]
  have h := ht (stdAlgRep 1) (stdAlgRep 1) (Pi.single 0 1) (Pi.single 0 1)
  change (1 : ℂ) ⊗ₜ[ℂ] twistLin (stdAlgRep 1 ⊗ stdAlgRep 1)
      ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) =
    (AlgebraTensorModule.distribBaseChange ℂ ℂ (Fin 1 → ℂ) (Fin 1 → ℂ)).symm
      (((1 : ℂ) ⊗ₜ[ℂ] twistLin (stdAlgRep 1) (Pi.single 0 1)) ⊗ₜ[ℂ]
        ((1 : ℂ) ⊗ₜ[ℂ] twistLin (stdAlgRep 1) (Pi.single 0 1))) at h
  erw [AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul] at h
  have h' := (TensorProduct.lid ℂ ((Fin 1 → ℂ) ⊗[ℂ] (Fin 1 → ℂ))).symm.injective h
  change (2 : ℂ) • ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) -
      stdRep 1 (-1) (Pi.single 0 1) ⊗ₜ[ℂ] stdRep 1 (-1) (Pi.single 0 1) =
    ((2 : ℂ) • (Pi.single 0 1 : Fin 1 → ℂ) - stdRep 1 (-1) (Pi.single 0 1)) ⊗ₜ[ℂ]
      ((2 : ℂ) • (Pi.single 0 1 : Fin 1 → ℂ) - stdRep 1 (-1) (Pi.single 0 1)) at h'
  rw [hρ] at h'
  have h'' := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₂ (LinearMap.proj 0) ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) h'
  norm_num at h''

/-- The unipotent curve `u_s = [[1, s], [0, 1]]` in `GL₂(ℂ)`. -/
def unipCurve (s : ℂ) : GL (Fin 2) ℂ :=
  ⟨!![1, s; 0, 1], !![1, -s; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- `u_0 = 1`. -/
theorem unipCurve_zero : unipCurve 0 = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [unipCurve]

/-- Regular functions are differentiable along `u_s`. -/
theorem differentiable_regular {f : GL (Fin 2) ℂ → ℂ} (hf : f ∈ regularFunctions 2) :
    Differentiable ℂ fun s => f (unipCurve s) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | hx
    · fin_cases i <;> fin_cases j <;> simp [unipCurve] <;> fun_prop
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have : (fun s => ((unipCurve s : Matrix (Fin 2) (Fin 2) ℂ)).det⁻¹) = fun _ => 1 := by
        funext s; simp [unipCurve, Matrix.det_fin_two]
      exact this ▸ differentiable_const _
  | algebraMap r => exact differentiable_const r
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-- Vectors of a finite-dimensional space are separated by linear forms. -/
theorem eq_of_dual {V : Type} [AddCommGroup V] [Module ℂ V] {x y : V}
    (h : ∀ ℓ : Module.Dual ℂ V, ℓ x = ℓ y) : x = y :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by
    rw [map_sub, h, sub_self])

/-- `θ_V v`, in a basis of `V`. -/
def derivVec (V : (IsAlgebraicRep 2).FullSubcategory) (v : V.obj.V) : V.obj.V :=
  haveI := V.property.1
  ∑ i, deriv (fun s => (Module.finBasis ℂ V.obj.V).coord i (V.obj.ρ (unipCurve s) v)) 0 •
    Module.finBasis ℂ V.obj.V i

/-- `ℓ(θ_V v) = d/ds ℓ(ρ_V(u_s) v) |_{s = 0}`. -/
theorem hasDerivAt_derivVec (V : (IsAlgebraicRep 2).FullSubcategory) (v : V.obj.V)
    (ℓ : Module.Dual ℂ V.obj.V) :
    HasDerivAt (fun s => ℓ (V.obj.ρ (unipCurve s) v)) (ℓ (derivVec V v)) 0 := by
  have := V.property.1
  let b := Module.finBasis ℂ V.obj.V
  have h : (fun s => ℓ (V.obj.ρ (unipCurve s) v)) =
      fun s => ∑ i, b.coord i (V.obj.ρ (unipCurve s) v) * ℓ (b i) := by
    funext s
    conv_lhs => rw [← b.sum_repr (V.obj.ρ (unipCurve s) v)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [h]
  simp only [derivVec, map_sum, map_smul, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ =>
    ((differentiable_regular (V.property.2 v (b.coord i)) 0).hasDerivAt).mul_const _

/-- `θ_V` as a linear map. -/
def derivLin (V : (IsAlgebraicRep 2).FullSubcategory) : V.obj.V →ₗ[ℂ] V.obj.V where
  toFun := derivVec V
  map_add' v w := eq_of_dual fun ℓ => by
    have e : (fun s => ℓ (V.obj.ρ (unipCurve s) (v + w))) =
        fun s => ℓ (V.obj.ρ (unipCurve s) v) + ℓ (V.obj.ρ (unipCurve s) w) :=
      funext fun s => by rw [map_add, map_add]
    rw [map_add]
    exact (e ▸ hasDerivAt_derivVec V (v + w) ℓ).unique
      ((hasDerivAt_derivVec V v ℓ).add (hasDerivAt_derivVec V w ℓ))
  map_smul' c v := eq_of_dual fun ℓ => by
    have e : (fun s => ℓ (V.obj.ρ (unipCurve s) (c • v))) =
        fun s => c * ℓ (V.obj.ρ (unipCurve s) v) :=
      funext fun s => by rw [map_smul, map_smul, smul_eq_mul]
    rw [RingHom.id_apply, map_smul, smul_eq_mul]
    exact (e ▸ hasDerivAt_derivVec V (c • v) ℓ).unique
      ((hasDerivAt_derivVec V v ℓ).const_mul c)

/-- `θ_V` is characterised by `ℓ(θ_V v) = d/ds ℓ(ρ_V(u_s) v) |_{s = 0}`. -/
theorem derivLin_eq {V : (IsAlgebraicRep 2).FullSubcategory} {v x : V.obj.V}
    (h : ∀ ℓ : Module.Dual ℂ V.obj.V, HasDerivAt (fun s => ℓ (V.obj.ρ (unipCurve s) v)) (ℓ x) 0) :
    derivLin V v = x :=
  eq_of_dual fun ℓ => (hasDerivAt_derivVec V v ℓ).unique (h ℓ)

/-- `ℓ(x ⊗ y)` in bases of `V` and `W`. -/
theorem dual_tmul_expand {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (ℓ : Module.Dual ℂ (V ⊗[ℂ] W)) (x : V) (y : W) :
    ℓ (x ⊗ₜ y) = ∑ i, ∑ j, (Module.finBasis ℂ V).coord i x * (Module.finBasis ℂ W).coord j y *
      ℓ (Module.finBasis ℂ V i ⊗ₜ Module.finBasis ℂ W j) := by
  conv_lhs => rw [← (Module.finBasis ℂ V).sum_repr x, ← (Module.finBasis ℂ W).sum_repr y]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul]
  rw [Finset.sum_comm]

/-- The family `θ_V = dρ_V(e₀₁)`. -/
def nilFamily : HiggsFamily 2 where
  θ := derivLin
  natural {V W} φ v := (derivLin_eq fun ℓ => by
    have e : (fun s => (ℓ ∘ₗ φ.hom.hom.toLinearMap) (V.obj.ρ (unipCurve s) v)) =
        fun s => ℓ (W.obj.ρ (unipCurve s) (φ.hom.hom v)) :=
      funext fun s => congrArg ℓ (Rep.hom_comm_apply φ.hom _ v)
    exact e ▸ hasDerivAt_derivVec V v _).symm
  tensor V W v w := derivLin_eq fun ℓ => by
    have := V.property.1
    have := W.property.1
    let bV := Module.finBasis ℂ V.obj.V
    let bW := Module.finBasis ℂ W.obj.V
    have e : (fun s => ℓ ((V ⊗ W).obj.ρ (unipCurve s) (v ⊗ₜ w))) = fun s => ∑ i, ∑ j,
        bV.coord i (V.obj.ρ (unipCurve s) v) * bW.coord j (W.obj.ρ (unipCurve s) w) *
          ℓ (bV i ⊗ₜ bW j) :=
      funext fun s => dual_tmul_expand ℓ _ _
    have h0 (U : (IsAlgebraicRep 2).FullSubcategory) (u : U.obj.V) :
        U.obj.ρ (unipCurve 0) u = u := by
      rw [unipCurve_zero, map_one, Module.End.one_apply]
    rw [e, map_add, dual_tmul_expand ℓ (derivLin V v) w, dual_tmul_expand ℓ v (derivLin W w),
      ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have := ((hasDerivAt_derivVec V v (bV.coord i)).mul
      (hasDerivAt_derivVec W w (bW.coord j))).mul_const (ℓ (bV i ⊗ₜ bW j))
    rw [h0, h0] at this
    refine this.congr_deriv ?_
    rw [add_mul]
    rfl
  unit c := derivLin_eq fun ℓ => by
    simpa using hasDerivAt_const (0 : ℂ) (ℓ c)

/-- The framed Higgs bundle on a point with `θ_V = dρ_V(e₀₁)`. -/
def nilModel : FramedHiggsBundle HiggsVect ℂ 2 := nilFamily.framed

/-- `e₀₁ e₁ = e₀` on `ℂ²`. -/
theorem nilFamily_std : nilFamily.θ (stdAlgRep 2) (Pi.single 1 1) = Pi.single 0 1 :=
  derivLin_eq fun ℓ => by
    have e : (fun s => ℓ ((stdAlgRep 2).obj.ρ (unipCurve s) (Pi.single 1 1))) =
        fun s => s * ℓ (Pi.single 0 1) + ℓ (Pi.single 1 1) := by
      funext s
      have : (stdAlgRep 2).obj.ρ (unipCurve s) (Pi.single 1 1) =
          s • Pi.single 0 1 + Pi.single 1 1 := by
        change stdRep 2 (unipCurve s) (Pi.single 1 1) =
          (s • Pi.single 0 1 + Pi.single 1 1 : Fin 2 → ℂ)
        ext i
        fin_cases i <;>
          simp [stdRep, unipCurve, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
            Pi.single_apply]
      rw [this]
      exact (ℓ.map_add (s • Pi.single 0 1) (Pi.single 1 1)).trans
        (congrArg (· + _) (ℓ.map_smul s _))
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (ℓ (Pi.single 0 1))).add_const
      (ℓ (Pi.single 1 1))

/-- The Higgs field of `E = P ×^{GL₂} ℂ²` of the nilpotent model is not zero (it is `e₀₁`). Fails if
`θ_V` is zero on every representation.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem nilModel_higgsBundle_θ_ne_zero : nilModel.higgsBundle.θ ≠ 0 := fun h => by
  have h1 := congrArg (fun f => f.hom (Pi.single 1 1 : Fin 2 → ℂ)) h
  change nilFamily.θ (stdAlgRep 2) (Pi.single 1 1) = 0 at h1
  rw [nilFamily_std] at h1
  have h2 : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 = 0 := congrFun h1 0
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

/-- The framed Higgs bundle of rank `2` on a point with Higgs field `e₀₁ ≠ 0` and nontrivial
monodromy.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem nonempty_framedHiggsBundle_nil : Nonempty (FramedHiggsBundle HiggsVect ℂ 2) :=
  ⟨nilModel⟩

/-- The nilpotent model has monodromy in `GL₂(ℂ)`: every `GL₂`-stable subspace is `θ`-stable,
hence a fibre of a sub-object. Fails if every subspace (not only the `G`-stable ones) must be a
fibre.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem nilModel_isMonodromyIn_top : nilModel.IsMonodromyIn ⊤ := by
  intro V W hW
  have := V.property.1
  refine exists_sub nilFamily V W fun w hw => by_contra fun hθ => ?_
  obtain ⟨ℓ, hℓ, hℓW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hθ inferInstance
  have h0 : (fun s => ℓ (V.obj.ρ (unipCurve s) w)) = fun _ => 0 := funext fun s =>
    (Submodule.eq_bot_iff _).1 hℓW _ (Submodule.mem_map_of_mem (hW _ trivial w hw))
  exact hℓ ((hasDerivAt_derivVec V w ℓ).unique (h0 ▸ hasDerivAt_const _ _))

/-- Non-instance: the nilpotent model does not have trivial monodromy: the line `ℂ e₁ ⊆ ℂ²` is not
`e₀₁`-stable, so not the fibre of a sub-object. Fails if the action on `ℂ²` is trivial.
Catalogue: rt-def-monodromy-framed-higgs-bundle-contained-subgroup-monodromy-g. -/
theorem nilModel_not_isMonodromyIn_bot : ¬ nilModel.IsMonodromyIn ⊥ := by
  intro h
  obtain ⟨F, i, -, hi⟩ := h (stdAlgRep 2) (Submodule.span ℂ {Pi.single 1 1}) (by
    intro g hg w hw
    rw [Subgroup.mem_bot] at hg
    subst hg
    simpa using hw)
  have hW : Submodule.span ℂ {(Pi.single 1 1 : Fin 2 → ℂ)} =
      LinearMap.range (HiggsVect.Hom.hom i).hom :=
    eq_of_map_lid_symm hi
  obtain ⟨x, hx⟩ : Pi.single 1 1 ∈ LinearMap.range (HiggsVect.Hom.hom i).hom :=
    hW ▸ Submodule.mem_span_singleton_self _
  have hc := congrArg (fun f => f.hom x) i.comm
  change (HiggsVect.Hom.hom i).hom (F.θ.hom x) =
    nilFamily.θ (stdAlgRep 2) ((HiggsVect.Hom.hom i).hom x) at hc
  rw [hx, nilFamily_std] at hc
  have hy : (Pi.single 0 1 : Fin 2 → ℂ) ∈ Submodule.span ℂ {(Pi.single 1 1 : Fin 2 → ℂ)} :=
    hW ▸ ⟨_, hc⟩
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 hy
  simpa using congrFun hc' 0

end HiggsSanity
