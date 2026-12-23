import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

universe w v u₁

open CategoryTheory Bicategory Limits

namespace CategoryTheory.CalabiYauSanity

/-- The category of `K`-vector spaces as an object of `Vect₂`. -/
abbrev vectK (K : Type) [Field K] : LinearAbelianCategory.{0, 0} K := ⟨ModuleCat.{0} K⟩

/-- `vectK K` as an object of `Cat` induced on linear abelian categories. -/
abbrev vectObj (K : Type) [Field K] :
    InducedBicategory Cat.{0, 1} fun C : LinearAbelianCategory.{0, 0} K => Cat.of C.carrier :=
  vectK K

/-- The constant functor `ModuleCat K ⥤ ModuleCat K` at `K`, as a 1-cell of `Cat`. -/
abbrev constK (K : Type) [Field K] : vectObj K ⟶ vectObj K :=
  InducedBicategory.mkHom ((Functor.const (ModuleCat.{0} K)).obj (ModuleCat.of K K)).toCatHom

/-- The functor `V ↦ K² ⊗ V` on `ModuleCat K`, as a 1-cell of `Cat`. -/
abbrev tensorK2 (K : Type) [Field K] : vectObj K ⟶ vectObj K :=
  InducedBicategory.mkHom (MonoidalCategory.tensorLeft (ModuleCat.of K (K × K))).toCatHom

/-- The linear abelian category underlying an object of `Vect₂`. -/
abbrev lac {K : Type w} [Field K] (C : LinAbCat.{w, v} K) : LinearAbelianCategory.{w, v} K := C.as

/-- The functor underlying a 1-cell of `Vect₂`. -/
abbrev linFun {K : Type w} [Field K] {C D : LinAbCat.{w, v} K} (F : C ⟶ D) :
    (lac C).carrier ⥤ (lac D).carrier :=
  F.1.hom.toFunctor

/-- The 1-cell `g : ⋆ ⟶ ⋆` of the delooping `BG`. -/
abbrev loc {G : Type u₁} [Group G] (g : G) :
    (⟨SingleObj.star G⟩ : LocallyDiscrete (SingleObj G)) ⟶ ⟨SingleObj.star G⟩ :=
  Quiver.Hom.toLoc (show SingleObj.star G ⟶ SingleObj.star G from g)

/-- A non-instance: the constant functor at the nonzero object `K` is not a 1-cell of `Vect₂`
(it sends the zero morphism to an identity, so it is not additive). -/
theorem constK_not_mem (K : Type) [Field K] :
    ¬ (LinearAbelianCategory.linearFunctors K).mem (constK K) := by
  rintro ⟨hA, -⟩
  have h := hA.map_add (f := (0 : ModuleCat.of K K ⟶ ModuleCat.of K K)) (g := 0)
  change 𝟙 (ModuleCat.of K K) = 𝟙 (ModuleCat.of K K) + 𝟙 (ModuleCat.of K K) at h
  have h2 : 𝟙 (ModuleCat.of K K) = 0 := by
    calc 𝟙 (ModuleCat.of K K) = (𝟙 _ + 𝟙 _) - 𝟙 _ := by abel
      _ = 𝟙 _ - 𝟙 _ := by rw [← h]
      _ = 0 := sub_self _
  have h3 := congrArg (fun f : ModuleCat.of K K ⟶ ModuleCat.of K K => f.hom (1 : K)) h2
  simp at h3

/-- A positive instance other than the identity: tensoring with `K²`, `V ↦ K² ⊗ V`, is an additive
`K`-linear functor `ModuleCat K ⥤ ModuleCat K`, hence a 1-cell of `Vect₂`. -/
theorem tensorK2_mem (K : Type) [Field K] :
    (LinearAbelianCategory.linearFunctors K).mem (tensorK2 K) :=
  ⟨inferInstanceAs (MonoidalCategory.tensorLeft (ModuleCat.of K (K × K))).Additive,
    inferInstanceAs ((MonoidalCategory.tensorLeft (ModuleCat.of K (K × K))).Linear K)⟩

/-- In a 2-representation the action of `g` is an equivalence: `ρ(g) ∘ ρ(g⁻¹) ≅ id`
(`ρ(g⁻¹) ∘ ρ(g)` in diagrammatic order), through the invertible compositor and unitor. -/
theorem twoRep_map_comp_inv {K : Type w} [Field K] {G : Type u₁} [Group G]
    (ρ : TwoRep.{w, v} K G) (g : G) :
    Nonempty (ρ.map (loc g) ≫ ρ.map (loc g⁻¹) ≅ 𝟙 (ρ.obj ⟨SingleObj.star G⟩)) := by
  have h : loc g ≫ loc g⁻¹ = 𝟙 _ :=
    congrArg (fun x : G => Quiver.Hom.toLoc (show SingleObj.star G ⟶ SingleObj.star G from x))
      (inv_mul_cancel g)
  exact ⟨(ρ.mapComp _ _).symm ≪≫ ρ.map₂Iso (eqToIso h) ≪≫ ρ.mapId _⟩

/-- Trivial group: a 2-representation of the trivial group acts by (a functor isomorphic to) the
identity. -/
theorem twoRep_unit {K : Type w} [Field K] (ρ : TwoRep.{w, v} K Unit) (g : Unit) :
    Nonempty (ρ.map (loc g) ≅ 𝟙 (ρ.obj ⟨SingleObj.star Unit⟩)) :=
  ⟨ρ.mapId _⟩

variable {K : Type w} [Field K]

/-- The trace of a nonzero object is a nonzero functional (non-degeneracy at `f = 𝟙`). -/
theorem trace_ne_zero_of_not_isZero (C : CalabiYauCategory.{w, v} K) (X : C.carrier)
    (hX : ¬ IsZero X) : C.trace X ≠ 0 := by
  intro h
  apply hX
  rw [IsZero.iff_id_eq_zero]
  exact (C.nondegenerate X X).1 (𝟙 X) fun g => by simp [h]

/-- Over an algebraically closed field, a simple object has nonzero dimension `tr(𝟙_X) ≠ 0`
(Schur's lemma: `End(X) = K`, so a zero `tr(𝟙_X)` would make `𝟙_X` pair to zero with everything). -/
theorem trace_id_ne_zero_of_simple [IsAlgClosed K] (C : CalabiYauCategory.{w, v} K)
    (X : C.carrier) [Simple X] : C.trace X (𝟙 X) ≠ 0 := by
  intro h0
  have := C.finiteDimensional_hom X X
  apply id_nonzero X
  refine (C.nondegenerate X X).1 (𝟙 X) fun g => ?_
  obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id K g
  simp [h0]

/-- Traces are invariant under conjugation by an isomorphism: `tr_Y(e f e⁻¹) = tr_X(f)`. -/
theorem trace_conj (C : CalabiYauCategory.{w, v} K) {X Y : C.carrier} (e : X ≅ Y) (f : X ⟶ X) :
    C.trace Y (e.inv ≫ f ≫ e.hom) = C.trace X f := by
  rw [C.trace_comp_comm]
  simp

/-- Morphisms of `FGModuleCat K` as linear maps. -/
def fdHomLin {X Y : FGModuleCat.{w} K} : (X ⟶ Y) ≃ₗ[K] (X →ₗ[K] Y) :=
  InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv

lemma fdHomLin_apply {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) : fdHomLin f = f.hom.hom := rfl

@[simp] lemma fdHomLin_id (X : FGModuleCat.{w} K) : fdHomLin (𝟙 X) = LinearMap.id := rfl

@[simp] lemma fdHomLin_comp {X Y Z : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fdHomLin (f ≫ g) = fdHomLin g ∘ₗ fdHomLin f := rfl

/-- The ordinary trace on `End(X)` in `FGModuleCat K`. -/
noncomputable def fdTrace (X : FGModuleCat.{w} K) : (X ⟶ X) →ₗ[K] K :=
  LinearMap.trace K X ∘ₗ fdHomLin.toLinearMap

lemma fdTrace_comp_comm {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ X) :
    fdTrace X (f ≫ g) = fdTrace Y (g ≫ f) := by
  simp only [fdTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, fdHomLin_comp]
  exact LinearMap.trace_comp_comm' _ _

lemma fdTrace_sep {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) (h : ∀ g : Y ⟶ X, fdTrace X (f ≫ g) = 0) :
    f = 0 := by
  by_contra hf
  have : fdHomLin f ≠ 0 := fun h0 => hf (fdHomLin.injective (by rw [h0, map_zero]))
  obtain ⟨v, hv⟩ := not_forall.mp fun h' => this (LinearMap.ext h')
  obtain ⟨ψ, hψ⟩ := not_forall.mp fun h' => hv ((Module.forall_dual_apply_eq_zero_iff K _).mp h')
  apply hψ
  have := h (fdHomLin.symm (ψ.smulRight v))
  simp only [fdTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, fdHomLin_comp,
    LinearEquiv.apply_symm_apply] at this
  rw [← this]
  have e : ψ.smulRight v ∘ₗ fdHomLin f = (ψ ∘ₗ fdHomLin f).smulRight v := by ext; simp
  rw [e, LinearMap.trace_smulRight]
  rfl

/-- The line `K`. -/
abbrev fdUnit : FGModuleCat.{w} K := FGModuleCat.of K (ULift.{w} K)

/-- The map `K ⟶ X`, `c ↦ c • v`. -/
noncomputable def fdPt {X : FGModuleCat.{w} K} (v : X) : (fdUnit : FGModuleCat.{w} K) ⟶ X :=
  fdHomLin.symm (LinearMap.toSpanSingleton K X v ∘ₗ ULift.moduleEquiv.toLinearMap)

@[simp] lemma fdHomLin_fdPt {X : FGModuleCat.{w} K} (v : X) (c : ULift.{w} K) :
    fdHomLin (fdPt v) c = c.down • v := by
  simp [fdPt]

lemma injective_of_mono {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) [Mono f] :
    Function.Injective (fdHomLin f) := by
  intro a b h
  have : fdPt a = fdPt b := by
    rw [← cancel_mono f]
    apply fdHomLin.injective
    ext c
    rw [fdHomLin_comp, fdHomLin_comp, LinearMap.comp_apply, LinearMap.comp_apply, fdHomLin_fdPt,
      fdHomLin_fdPt, map_smul, map_smul, h]
  have h1 := congrArg (fun t => fdHomLin t (ULift.up 1)) this
  rw [fdHomLin_fdPt, fdHomLin_fdPt] at h1
  simpa using h1

lemma isIso_of_bijective {X Y : FGModuleCat.{w} K} (f : X ⟶ Y)
    (hf : Function.Bijective (fdHomLin f)) : IsIso f := by
  let e := LinearEquiv.ofBijective (fdHomLin f) hf
  refine ⟨fdHomLin.symm e.symm.toLinearMap, fdHomLin.injective ?_, fdHomLin.injective ?_⟩
  · ext x
    rw [fdHomLin_comp, LinearEquiv.apply_symm_apply, fdHomLin_id]
    exact e.symm_apply_apply x
  · ext x
    rw [fdHomLin_comp, LinearEquiv.apply_symm_apply, fdHomLin_id]
    exact e.apply_symm_apply x

lemma exists_ne_zero {X : FGModuleCat.{w} K} (hX : ¬ IsZero X) : ∃ v : X, v ≠ 0 := by
  by_contra h
  push Not at h
  exact hX ((IsZero.iff_id_eq_zero X).mpr (fdHomLin.injective (LinearMap.ext fun v => by
    simp [h v])))

/-- The line `K` is a simple object of `FGModuleCat K`. -/
instance simple_fdUnit : Simple (fdUnit : FGModuleCat.{w} K) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h := IsIso.inv_hom_id (0 : Y ⟶ fdUnit)
      rw [Limits.comp_zero] at h
      have := congrArg (fun t => fdHomLin t (ULift.up (1 : K))) h
      simp only [map_zero, fdHomLin_id, LinearMap.zero_apply, LinearMap.id_apply] at this
      exact zero_ne_one (congrArg ULift.down this)
    · intro hf
      refine isIso_of_bijective f ⟨injective_of_mono f, fun c => ?_⟩
      have : fdHomLin f ≠ 0 := fun h0 => hf (fdHomLin.injective (by rw [h0, map_zero]))
      obtain ⟨y, hy⟩ := not_forall.mp fun h' => this (LinearMap.ext h')
      have hy' : (fdHomLin f y).down ≠ 0 := fun h => hy (ULift.ext _ _ h)
      refine ⟨(c.down / (fdHomLin f y).down) • y, ULift.ext _ _ ?_⟩
      simp [div_mul_cancel₀ _ hy']

lemma mono_of_injective {X Y : FGModuleCat.{w} K} (f : X ⟶ Y)
    (hf : Function.Injective (fdHomLin f)) : Mono f :=
  ⟨fun g h e => fdHomLin.injective (LinearMap.ext fun y => hf (by
    simpa using congrArg (fun t => fdHomLin t y) e))⟩

/-- The bicone exhibiting `X` as `⨁_{i < dim X} K` through a basis. -/
noncomputable def basisBicone (X : FGModuleCat.{w} K) :
    Bicone fun _ : Fin (Module.finrank K X) => (fdUnit : FGModuleCat.{w} K) where
  pt := X
  π i := fdHomLin.symm (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (Module.finBasis K X).coord i)
  ι i := fdPt (Module.finBasis K X i)
  ι_π j j' := by
    split_ifs with h
    · subst h
      apply fdHomLin.injective
      ext c
      rw [fdHomLin_comp, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
        fdHomLin_fdPt]
      simp only [eqToHom_refl, fdHomLin_id, LinearMap.id_apply]
      simp
    · apply fdHomLin.injective
      ext c
      rw [fdHomLin_comp, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
        fdHomLin_fdPt]
      simp [h]

lemma sum_coord_pt (X : FGModuleCat.{w} K) :
    ∑ j, fdHomLin.symm (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (Module.finBasis K X).coord j) ≫
      fdPt (Module.finBasis K X j) = 𝟙 X := by
  apply fdHomLin.injective
  ext x
  rw [map_sum, LinearMap.sum_apply, fdHomLin_id, LinearMap.id_apply]
  conv_rhs => rw [← (Module.finBasis K X).sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fdHomLin_comp, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, fdHomLin_fdPt]
  simp

lemma nondegenerate_of (tr : ∀ X : FGModuleCat.{w} K, (X ⟶ X) →ₗ[K] K)
    (hcomm : ∀ {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hsep : ∀ {X Y : FGModuleCat.{w} K} (f : X ⟶ Y), (∀ g, tr X (f ≫ g) = 0) → f = 0)
    (X Y : FGModuleCat.{w} K) : ((Linear.comp X Y X).compr₂ (tr X)).Nondegenerate :=
  ⟨fun f hf => hsep f fun g => hf g,
    fun g hg => hsep g fun f => (hcomm f g).symm.trans (hg f)⟩

variable (K) in
/-- `Vect^fd = FGModuleCat K` with the ordinary trace `LinearMap.trace`. -/
noncomputable def vectFd : CalabiYauCategory.{w, w} K where
  carrier := FGModuleCat.{w} K
  finiteDimensional_hom X Y := inferInstanceAs (Module.Finite K (X ⟶ Y))
  semisimple X := ⟨_, _, basisBicone X, fun _ => simple_fdUnit,
    ⟨isBilimitOfTotal _ (sum_coord_pt X)⟩, ⟨Iso.refl _⟩⟩
  finite_simple := ⟨1, fun _ => fdUnit, fun X hX => by
    obtain ⟨v, hv⟩ := exists_ne_zero (Simple.not_isZero X)
    have : Mono (fdPt v) := mono_of_injective _ fun c d h => ULift.ext _ _
      (smul_left_injective K hv (by rwa [fdHomLin_fdPt, fdHomLin_fdPt] at h))
    have : IsIso (fdPt v) := isIso_of_mono_of_nonzero fun h0 => hv (by
      have h1 := congrArg (fun t => fdHomLin t (ULift.up 1)) h0
      rw [fdHomLin_fdPt] at h1
      simpa using h1)
    exact ⟨0, ⟨(asIso (fdPt v)).symm⟩⟩⟩
  trace := fdTrace
  trace_comp_comm := fdTrace_comp_comm
  trace_biprod f g := by
    rw [biprod.map_eq, map_add, fdTrace_comp_comm biprod.fst, fdTrace_comp_comm biprod.snd]
    simp
  nondegenerate := nondegenerate_of fdTrace fdTrace_comp_comm fun f h => fdTrace_sep f h

/-- Existence: `Vect^fd` (finite-dimensional vector spaces, `FGModuleCat K`) with the ordinary
trace is a Calabi–Yau category, so the eight fields are jointly satisfiable over every field. -/
theorem calabiYauCategory_nonempty (K : Type w) [Field K] :
    Nonempty (CalabiYauCategory.{w, w} K) :=
  ⟨vectFd K⟩

/-- A Calabi–Yau functor preserves the pairings: `⟨F f, F g⟩ = ⟨f, g⟩`. -/
theorem IsCalabiYauFunctor.pairing {C D : CalabiYauCategory.{w, v} K} {F : C.carrier ⥤ D.carrier}
    (hF : CalabiYauCategory.IsCalabiYauFunctor C D F) {X Y : C.carrier} (f : X ⟶ Y) (g : Y ⟶ X) :
    D.trace (F.obj X) (F.map f ≫ F.map g) = C.trace X (f ≫ g) := by
  obtain ⟨_, _, h⟩ := hF
  rw [← F.map_comp]
  exact h X (f ≫ g)

/-- A Calabi–Yau functor is faithful (non-degeneracy of the pairings of the source). -/
theorem IsCalabiYauFunctor.faithful {C D : CalabiYauCategory.{w, v} K} {F : C.carrier ⥤ D.carrier}
    (hF : CalabiYauCategory.IsCalabiYauFunctor C D F) : F.Faithful := by
  obtain ⟨_, _, h⟩ := hF
  refine ⟨fun {X Y} f f' hff => sub_eq_zero.mp ((C.nondegenerate X Y).1 (f - f') fun g => ?_)⟩
  have hz : F.map (f - f') = 0 := by rw [F.map_sub, hff, sub_self]
  change C.trace X ((f - f') ≫ g) = 0
  rw [← h X, F.map_comp, hz, zero_comp, map_zero]

/-- Every 1-cell of `CY` has a faithful underlying functor. -/
theorem calabiYauCat_functor_faithful {C D : CalabiYauCat.{w, v} K} (F : C ⟶ D) :
    (CalabiYauCat.Hom.functor F).Faithful :=
  IsCalabiYauFunctor.faithful F.2

/-- Dimensions multiply under `⊠`: `tr(𝟙_{X ⊠ Y}) = tr(𝟙_X) · tr(𝟙_Y)`. -/
theorem DeligneSymmetricMonoidal.trace_id_tensor [IsAlgClosed K]
    (M : CalabiYauCat.DeligneSymmetricMonoidal.{w, v} K) (C D : CalabiYauCat.{w, v} K)
    (X : C.cat.carrier) (Y : D.cat.carrier) :
    (M.toTensorAssociator.tensorObj C D).cat.trace _ (𝟙 (((M.deligne C D).tensor.obj X).obj Y)) =
      C.cat.trace X (𝟙 X) * D.cat.trace Y (𝟙 Y) := by
  simpa using M.trace_tensor C D (𝟙 X) (𝟙 Y)

/-- If `X` and `Y` have nonzero dimensions then `X ⊠ Y` is a nonzero object. -/
theorem DeligneSymmetricMonoidal.not_isZero_tensor [IsAlgClosed K]
    (M : CalabiYauCat.DeligneSymmetricMonoidal.{w, v} K) (C D : CalabiYauCat.{w, v} K)
    (X : C.cat.carrier) (Y : D.cat.carrier) (h : C.cat.trace X (𝟙 X) * D.cat.trace Y (𝟙 Y) ≠ 0) :
    ¬ IsZero (((M.deligne C D).tensor.obj X).obj Y) := by
  intro hZ
  apply h
  rw [← DeligneSymmetricMonoidal.trace_id_tensor M C D X Y, (IsZero.iff_id_eq_zero _).mp hZ,
    map_zero]

/-- `Vect_ℚ`, the category of rational vector spaces, as an object of `Vect₂` (the source's
objects are the linear abelian categories, §4.2). -/
def vectRat : LinearAbelianCategory.{0, 0} ℚ := ⟨ModuleCat.{0} ℚ⟩

/-- Model: `Vect^fd_ℚ`, finite-dimensional rational vector spaces, a second object of `Vect₂`
(the source's fully dualizable objects, §4.2). -/
def fdVectRat : LinearAbelianCategory.{0, 0} ℚ := ⟨FGModuleCat.{0} ℚ⟩

/-- `vectRat` is the helper `vectK` at `K = ℚ`. -/
theorem vectRat_eq : vectRat = vectK ℚ := rfl

/-- The carrier of `vectRat` is `ModuleCat ℚ` itself. -/
theorem vectRat_carrier : vectRat.carrier = ModuleCat.{0} ℚ := rfl

/-- Rank-2 test: in the carrier of `vectRat` the object `ℚ²` is the biproduct `ℚ ⊞ ℚ`. -/
theorem ratSq_iso_biprod :
    Nonempty ((ModuleCat.of ℚ (ℚ × ℚ) : ModuleCat.{0} ℚ) ≅ ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) :=
  ⟨(ModuleCat.biprodIsoProd (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).symm⟩

/-- `Vect^fd_ℚ` with the ordinary trace `LinearMap.trace`, a Calabi–Yau category over `ℚ`
(the structure `vectFd` at `K = ℚ`). -/
noncomputable def vectFdRat : CalabiYauCategory.{0, 0} ℚ := vectFd ℚ

/-- The trace of an identity is the dimension. -/
lemma fdTrace_id (X : FGModuleCat.{w} K) : fdTrace X (𝟙 X) = Module.finrank K X := by
  simp only [fdTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, fdHomLin_id, LinearMap.trace_id]

/-- The rank-2 object `ℚ²` of `Vect^fd_ℚ`. -/
abbrev fdRatSq : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (ℚ × ℚ)

/-- `dim ℚ² = 2`. -/
theorem finrank_fdRatSq : Module.finrank ℚ fdRatSq = 2 := by
  show Module.finrank ℚ (ℚ × ℚ) = 2
  simp [Module.finrank_prod, Module.finrank_self]

/-- Rank-2 test: the trace of the identity of `ℚ²` in `vectFdRat` is `2`. -/
theorem vectFdRat_trace_id : vectFdRat.trace fdRatSq (𝟙 fdRatSq) = 2 := by
  change fdTrace fdRatSq (𝟙 fdRatSq) = 2
  rw [fdTrace_id, finrank_fdRatSq]
  norm_num

/-- The swap `σ : (x, y) ↦ (y, x)` on `ℚ²`. -/
def fdSwap : fdRatSq ⟶ fdRatSq := FGModuleCat.ofHom (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

lemma fdSwap_comp_fdSwap : fdSwap ≫ fdSwap = 𝟙 fdRatSq := by
  apply fdHomLin.injective
  ext <;> rfl

/-- Rank-2 test of the pairing: `⟨σ, σ⟩ = tr(σ ∘ σ) = tr(𝟙) = 2`. -/
theorem vectFdRat_pairing_swap : vectFdRat.trace fdRatSq (fdSwap ≫ fdSwap) = 2 := by
  change fdTrace fdRatSq (fdSwap ≫ fdSwap) = 2
  rw [fdSwap_comp_fdSwap, fdTrace_id, finrank_fdRatSq]
  norm_num

/-- Rank-2 test of non-degeneracy: the swap is a nonzero endomorphism of `ℚ²` (it pairs with
itself to `2 ≠ 0`). -/
theorem fdSwap_ne_zero : fdSwap ≠ 0 := by
  intro h
  have h2 : fdTrace fdRatSq (fdSwap ≫ fdSwap) = 2 := vectFdRat_pairing_swap
  rw [h, zero_comp, map_zero] at h2
  exact two_ne_zero h2.symm

/-- The basis vectors `(1, 0)` and `(0, 1)` of `ℚ²`. -/
abbrev e₁ : ℚ × ℚ := (1, 0)

/-- The basis vector `(0, 1)` of `ℚ²`. -/
abbrev e₂ : ℚ × ℚ := (0, 1)

/-- Rank-2 test: `ℚ²` is not a simple object of `Vect^fd_ℚ` (the inclusion of the first axis is a
nonzero mono that is not an isomorphism), so the semisimple decomposition of `vectFdRat` is not
trivial on `ℚ²`. -/
theorem not_simple_fdRatSq : ¬ Simple fdRatSq := by
  intro hS
  have hv : e₁ ≠ 0 := by simp [e₁]
  have hmono : Mono (fdPt (X := fdRatSq) e₁) := mono_of_injective _ fun c d h =>
    ULift.ext _ _ (smul_left_injective ℚ hv (by rwa [fdHomLin_fdPt, fdHomLin_fdPt] at h))
  have hne : fdPt (X := fdRatSq) e₁ ≠ 0 := fun h0 => hv (by
    have h1 := congrArg (fun t => fdHomLin t (ULift.up 1)) h0
    rw [fdHomLin_fdPt] at h1
    simp at h1)
  have hiso : IsIso (fdPt (X := fdRatSq) e₁) := isIso_of_mono_of_nonzero hne
  have h := congrArg (fun t => fdHomLin t e₂) (IsIso.inv_hom_id (fdPt (X := fdRatSq) e₁))
  simp only [fdHomLin_comp, LinearMap.comp_apply, fdHomLin_id, LinearMap.id_apply,
    fdHomLin_fdPt] at h
  have h3 : (fdHomLin (inv (fdPt (X := fdRatSq) e₁)) e₂).down • e₁ = e₂ := h
  have h2 := congrArg (fun v : ℚ × ℚ => v.2) h3
  simp [e₁, e₂] at h2

end CategoryTheory.CalabiYauSanity
