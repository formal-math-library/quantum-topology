import Canon.CategoryTheory.Abelian.Subobject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi

namespace CategoryTheory.AbelianSubobject.Sanity

open Limits

universe v u

variable {K : Type u} [Field K] {V W : Type v} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The inclusion of a subspace is a monomorphism of `ModuleCat`. -/
instance mono_ofHom_subtype (U : Submodule K V) : Mono (ModuleCat.ofHom U.subtype) :=
  (ModuleCat.mono_iff_injective _).mpr U.injective_subtype

/-- A linear map is a monomorphism of vector spaces exactly when its kernel (null space) is zero;
in particular an injective linear map is a monomorphism. Catalogue: qt-def-monomorphism-2. -/
theorem mono_ofHom_iff_ker_eq_bot (f : V →ₗ[K] W) :
    Mono (ModuleCat.ofHom f) ↔ LinearMap.ker f = ⊥ := by
  rw [ModuleCat.mono_iff_injective, LinearMap.ker_eq_bot]
  rfl

/-- The null space of a linear map `f`, with its inclusion, is a kernel of `f` in `Vec_k`.
Catalogue: qt-def-kernel-categorical. -/
theorem kernelFork_ker_isLimit (f : V →ₗ[K] W) :
    Nonempty (IsLimit (KernelFork.ofι (f := ModuleCat.ofHom f)
      (ModuleCat.ofHom (LinearMap.ker f).subtype) (by ext x; simp))) :=
  ⟨ModuleCat.kernelIsLimit (ModuleCat.ofHom f)⟩

/-- The quotient `W / im f`, with the quotient map, is a cokernel of `f` in `Vec_k`.
Catalogue: qt-def-cokernel-categorical. -/
theorem cokernelCofork_range_isColimit (f : V →ₗ[K] W) :
    Nonempty (IsColimit (CokernelCofork.ofπ (f := ModuleCat.ofHom f)
      (ModuleCat.ofHom (LinearMap.range f).mkQ) (by ext x; simp))) :=
  ⟨ModuleCat.cokernelIsColimit (ModuleCat.ofHom f)⟩

/-- The image subobject of a linear map is its range, under Mathlib's identification of
subobjects of a module with submodules. Catalogue: qt-def-image-of-a-morphism-categorical. -/
theorem subobjectModule_imageSubobject {M N : ModuleCat.{v} K} (f : M ⟶ N) :
    ModuleCat.subobjectModule N (imageSubobject f) = LinearMap.range f.hom := by
  change LinearMap.range (imageSubobject f).arrow.hom = _
  conv_rhs => rw [← imageSubobject_arrow_comp f]
  rw [ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance))]

/-- The kernel subobject of a linear map is its null space. -/
theorem subobjectModule_kernelSubobject {M N : ModuleCat.{v} K} (g : M ⟶ N) :
    ModuleCat.subobjectModule M (kernelSubobject g) = LinearMap.ker g.hom := by
  change LinearMap.range (kernelSubobject g).arrow.hom = _
  rw [← kernelSubobject_arrow, ← ModuleCat.kernelIsoKer_hom_ker_subtype g, ← Category.assoc,
    ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance)),
    ModuleCat.hom_ofHom, Submodule.range_subtype]

/-- A linear subspace `U ⊂ V` with its inclusion is a subobject of `V`, and the subobject it
defines is `U` again. Catalogue: qt-def-subobject-3. -/
theorem subobjectModule_mk_subtype (U : Submodule K V) :
    ModuleCat.subobjectModule (ModuleCat.of K V) (Subobject.mk (ModuleCat.ofHom U.subtype)) =
      U := by
  rw [← imageSubobject_mono, subobjectModule_imageSubobject, ModuleCat.hom_ofHom,
    Submodule.range_subtype]

/-- The quotient map `V → V/U` is a quotient object of `V`. Catalogue: qt-def-quotient-object. -/
theorem exists_quotientObject_mkQ (U : Submodule K V) :
    ∃ P : QuotientObject (ModuleCat.of K V), Under.mk P.π = Under.mk (ModuleCat.ofHom U.mkQ) :=
  haveI : Epi (ModuleCat.ofHom U.mkQ) := (ModuleCat.epi_iff_surjective _).mpr U.mkQ_surjective
  ⟨{ obj := _, π := ModuleCat.ofHom U.mkQ }, rfl⟩

/-- A quotient object whose projection is zero is the zero object (so `K --0--> K` is not a
quotient object of `K`). Catalogue: qt-def-quotient-object. -/
theorem isZero_of_quotientObject_π_eq_zero {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    {Y : D} (P : QuotientObject Y) (h : P.π = 0) : IsZero P.obj :=
  haveI := P.epi
  IsZero.of_epi_eq_zero P.π h

/-- A quotient object of a zero object is zero. Catalogue: qt-def-quotient-object. -/
theorem isZero_quotientObject {D : Type u} [Category.{v} D] [HasZeroMorphisms D] {Y : D}
    (P : QuotientObject Y) (hY : IsZero Y) : IsZero P.obj :=
  haveI := P.epi
  hY.of_epi P.π

/-- The subobject `X ⊂ Y` composed with the projection `Y → Y/X` is zero.
Catalogue: qt-def-quotient-by-a-subobject. -/
theorem arrow_comp_quotient_hom {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    [HasCokernels D] {Y : D} (X : MonoOver Y) : X.arrow ≫ X.quotient.π = 0 :=
  cokernel.condition X.arrow

/-- For a subspace `U ⊂ V`, the quotient `V/U` in the categorical sense is the quotient vector
space, compatibly with the projections. Catalogue: qt-def-quotient-by-a-subobject. -/
theorem quotient_mk_subtype (U : Submodule K V) :
    ∃ e : (MonoOver.mk (ModuleCat.ofHom U.subtype)).quotient.obj ≅ ModuleCat.of K (V ⧸ U),
      (MonoOver.mk (ModuleCat.ofHom U.subtype)).quotient.π ≫ e.hom =
        ModuleCat.ofHom U.mkQ := by
  refine ⟨ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom U.subtype) ≪≫
    (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype U)).toModuleIso, ?_⟩
  change cokernel.π (ModuleCat.ofHom U.subtype) ≫ (_ ≪≫ _).hom = _
  rw [Iso.trans_hom, ← Category.assoc, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  ext x
  rfl

/-- A subquotient whose subobject is zero is zero. Catalogue: qt-def-subquotient. -/
theorem isZero_subquotient_of_isZero_sub {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    {Y : D} (S : Subquotient Y) (h : IsZero (S.sub : D)) : IsZero S.quot.obj :=
  isZero_quotientObject S.quot h

/-- Every subquotient of a zero object is zero. Catalogue: qt-def-subquotient. -/
theorem isZero_subquotient {D : Type u} [Category.{v} D] [HasZeroMorphisms D] {Y : D}
    (S : Subquotient Y) (hY : IsZero Y) : IsZero S.quot.obj :=
  isZero_subquotient_of_isZero_sub S (hY.of_mono S.sub.arrow)

/-- The plane `z = 0` in `ℚ³`. -/
def planeZ : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj 2)

/-- The line `x = z = 0` (the `y`-axis) inside the plane `planeZ`. -/
def axisY : Submodule ℚ planeZ := LinearMap.ker ((LinearMap.proj 0).comp planeZ.subtype)

/-- The subquotient `planeZ / axisY` of `ℚ³`: the plane `z = 0` as a subobject of `ℚ³`,
with its quotient by the `y`-axis (a line) as quotient object. Catalogue: qt-def-subquotient. -/
noncomputable def planeModAxis : Subquotient (ModuleCat.of ℚ (Fin 3 → ℚ)) where
  sub := MonoOver.mk (ModuleCat.ofHom planeZ.subtype)
  quot :=
    { obj := ModuleCat.of ℚ (planeZ ⧸ axisY), π := ModuleCat.ofHom axisY.mkQ
      epi := (ModuleCat.epi_iff_surjective _).mpr axisY.mkQ_surjective }

/-- In `Vec_k`, `U --f--> V --g--> W` is exact exactly when `range f = ker g`.
Catalogue: qt-def-exact-sequence. -/
theorem exactPair_iff_range_eq_ker {M N P : ModuleCat.{v} K} (f : M ⟶ N) (g : N ⟶ P) :
    ExactPair f g ↔ LinearMap.range f.hom = LinearMap.ker g.hom := by
  rw [ExactPair, ← (ModuleCat.subobjectModule N).injective.eq_iff,
    subobjectModule_imageSubobject, subobjectModule_kernelSubobject]

/-- `K --0--> K --0--> K` is not exact. Catalogue: qt-def-exact-sequence. -/
theorem not_exactPair_zero_zero :
    ¬ ExactPair (0 : ModuleCat.of K K ⟶ ModuleCat.of K K)
      (0 : ModuleCat.of K K ⟶ ModuleCat.of K K) := by
  rw [exactPair_iff_range_eq_ker, ModuleCat.hom_zero, LinearMap.range_zero, LinearMap.ker_zero]
  exact bot_ne_top

/-- `K --id--> K --id--> K` is not exact. Catalogue: qt-def-exact-sequence. -/
theorem not_exactPair_id_id : ¬ ExactPair (𝟙 (ModuleCat.of K K)) (𝟙 _) := by
  rw [exactPair_iff_range_eq_ker, ModuleCat.hom_id, LinearMap.range_id, LinearMap.ker_id]
  exact top_ne_bot

/-- `K --id--> K --0--> K` is exact. Catalogue: qt-def-exact-sequence. -/
theorem exactPair_id_zero :
    ExactPair (𝟙 (ModuleCat.of K K)) (0 : ModuleCat.of K K ⟶ ModuleCat.of K K) := by
  rw [exactPair_iff_range_eq_ker, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.range_id,
    LinearMap.ker_zero]

/-- `K --0--> K --id--> K` is exact. Catalogue: qt-def-exact-sequence. -/
theorem exactPair_zero_id :
    ExactPair (0 : ModuleCat.of K K ⟶ ModuleCat.of K K) (𝟙 (ModuleCat.of K K)) := by
  rw [exactPair_iff_range_eq_ker, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.range_zero,
    LinearMap.ker_id]

/-- The bi-infinite sequence `⋯ → K → K → ⋯` whose map in degree `i` is `id` for even `i` and `0`
for odd `i` is exact. Catalogue: qt-def-exact-sequence. -/
theorem exactSequence_alternating :
    ExactSequence (X := fun _ : ℤ => ModuleCat.of K K)
      fun i => if i % 2 = 0 then 𝟙 _ else 0 := by
  intro i
  beta_reduce
  split_ifs <;> first | omega | exact exactPair_id_zero (K := K) |
    exact exactPair_zero_id (K := K)

/-- The same sequence with the map in degree `-4` replaced by `0` is not exact (it fails at the
object in degree `-4`). Catalogue: qt-def-exact-sequence. -/
theorem not_exactSequence_defect :
    ¬ ExactSequence (X := fun _ : ℤ => ModuleCat.of K K)
      fun i => if i % 2 = 0 ∧ i ≠ -4 then 𝟙 _ else 0 := by
  intro h
  have h5 := h (-5)
  beta_reduce at h5
  split_ifs at h5 <;> first | omega | exact not_exactPair_zero_zero (K := K) h5

/-- A two-arrow sequence `X --f--> Y --g--> Z` is exact exactly when `(f, g)` is exact at `Y`.
Catalogue: qt-def-exact-sequence. -/
theorem mk₂_exactSequence_iff {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasImages D]
    [HasKernels D] {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ComposableArrows.mk₂ f g).ExactSequence ↔ ExactPair f g := by
  constructor
  · intro h
    exact h 0 (by omega)
  · intro h i hi
    obtain rfl : i = 0 := by omega
    exact h

/-- The finite sequence `K --0--> K --0--> K` is not exact. Catalogue: qt-def-exact-sequence. -/
theorem not_mk₂_zero_zero_exactSequence :
    ¬ (ComposableArrows.mk₂ (0 : ModuleCat.of K K ⟶ ModuleCat.of K K)
      (0 : ModuleCat.of K K ⟶ ModuleCat.of K K)).ExactSequence :=
  fun h => not_exactPair_zero_zero (K := K) ((mk₂_exactSequence_iff _ _).mp h)

/-- The projection `ℚ³ → ℚ²` forgetting the last coordinate, `v ↦ v ∘ Fin.castSucc`. -/
def projPlane : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.funLeft ℚ ℚ Fin.castSucc

/-- The projection `ℚ³ → ℚ²` is surjective. -/
theorem projPlane_surjective : Function.Surjective projPlane :=
  LinearMap.funLeft_surjective_of_injective ℚ ℚ _ (Fin.castSucc_injective 2)

/-- The projection `ℚ³ ↠ ℚ²` killing the last coordinate is a quotient object of `ℚ³`: a genuine
quotient (its kernel is the `z`-axis, so it is neither `ℚ³` itself nor `0`).
Catalogue: qt-def-quotient-object. -/
noncomputable def projQuotient : QuotientObject (ModuleCat.of ℚ (Fin 3 → ℚ)) where
  obj := ModuleCat.of ℚ (Fin 2 → ℚ)
  π := ModuleCat.ofHom projPlane
  epi := (ModuleCat.epi_iff_surjective _).mpr projPlane_surjective

/-- The quotient object `projQuotient` is two-dimensional (so it is not zero, and the
projection from the three-dimensional `ℚ³` is not an isomorphism).
Catalogue: qt-def-quotient-object. -/
theorem finrank_projQuotient_obj : Module.finrank ℚ projQuotient.obj = 2 := by
  change Module.finrank ℚ (Fin 2 → ℚ) = 2
  exact Module.finrank_fin_fun ℚ

/-- The kernel of the projection `ℚ³ ↠ ℚ²` is not zero (it contains the third basis
vector), so `projQuotient` is a proper quotient. Catalogue: qt-def-quotient-object. -/
theorem ker_projPlane_ne_bot : LinearMap.ker projPlane ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨Pi.single 2 1, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    ext i
    fin_cases i <;> simp [projPlane, LinearMap.funLeft_apply]
  · intro h
    have h2 := congrFun h 2
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2

/-- The coordinate `x` on the plane `z = 0`, a surjective functional whose kernel is the
`y`-axis `axisY` (by definition). -/
def projX : planeZ →ₗ[ℚ] ℚ := (LinearMap.proj 0).comp planeZ.subtype

/-- The coordinate `x` is surjective on the plane `z = 0`. -/
theorem projX_surjective : Function.Surjective projX := by
  intro t
  refine ⟨⟨Pi.single 0 t, ?_⟩, ?_⟩
  · simp [planeZ]
  · simp [projX]

/-- The subquotient `planeModAxis` is one-dimensional: `planeZ / axisY ≅ ℚ` by the
coordinate `x`. Catalogue: qt-def-subquotient. -/
theorem finrank_planeModAxis : Module.finrank ℚ (planeZ ⧸ axisY) = 1 :=
  (LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective projX projX_surjective)).trans
    (Module.finrank_self ℚ)

/-- The subquotient object of `planeModAxis` is the quotient space `planeZ / axisY`
(definitionally). Catalogue: qt-def-subquotient. -/
theorem planeModAxis_quot_obj : planeModAxis.quot.obj = ModuleCat.of ℚ (planeZ ⧸ axisY) := rfl

/-- The subobject step of `planeModAxis` is proper: the plane `z = 0` is not all of `ℚ³`.
Catalogue: qt-def-subquotient. -/
theorem planeZ_ne_top : planeZ ≠ ⊤ := by
  intro h
  have hm := Submodule.eq_top_iff'.mp h (Pi.single 2 1)
  rw [planeZ, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hm
  exact one_ne_zero hm

/-- The second basis vector `(0, 1, 0)` lies in the plane `z = 0`. -/
theorem single_one_mem_planeZ : Pi.single (1 : Fin 3) (1 : ℚ) ∈ planeZ := by
  rw [planeZ, LinearMap.mem_ker, LinearMap.proj_apply]
  exact Pi.single_eq_of_ne (by decide) 1

/-- The quotient step of `planeModAxis` is proper: the `y`-axis is not zero, so the
quotient `planeZ → planeZ / axisY` is not an isomorphism. Catalogue: qt-def-subquotient. -/
theorem axisY_ne_bot : axisY ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨⟨Pi.single 1 1, single_one_mem_planeZ⟩, ?_, ?_⟩
  · rw [axisY, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply]
    show Pi.single (1 : Fin 3) (1 : ℚ) 0 = 0
    exact Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1) 1
  · rw [Ne, Submodule.mk_eq_zero]
    intro h
    have h1 := congrFun h 1
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1

/-- Extension by zero `ℚ³ → ℚ⁴` along `Fin.castSucc` is a monomorphism of `ModuleCat`. -/
instance mono_ofHom_extendByZero :
    Mono (ModuleCat.ofHom (Function.ExtendByZero.linearMap ℚ (Fin.castSucc : Fin 3 → Fin 4))) :=
  (ModuleCat.mono_iff_injective _).mpr (Function.extend_injective (Fin.castSucc_injective 3) 0)

/-- The rank-two subquotient `ℚ⁴ ⊇ ℚ³ ↠ ℚ²` of `ℚ⁴`: the hyperplane `w = 0` (extension by zero
along `Fin.castSucc`) as a subobject, with the projection `projQuotient` killing the `z`-axis as
its quotient object. Catalogue: qt-def-subquotient. -/
noncomputable def hyperModLine : Subquotient (ModuleCat.of ℚ (Fin 4 → ℚ)) where
  sub := MonoOver.mk (ModuleCat.ofHom (Function.ExtendByZero.linearMap ℚ Fin.castSucc))
  quot := projQuotient

/-- The subobject of `hyperModLine` is three-dimensional (a proper, non-zero subobject of
the four-dimensional `ℚ⁴`). Catalogue: qt-def-subquotient. -/
theorem finrank_hyperModLine_sub : Module.finrank ℚ hyperModLine.sub.obj.left = 3 := by
  change Module.finrank ℚ (Fin 3 → ℚ) = 3
  exact Module.finrank_fin_fun ℚ

/-- The subquotient object of `hyperModLine` is two-dimensional (a proper, non-zero
quotient of its three-dimensional subobject). Catalogue: qt-def-subquotient. -/
theorem finrank_hyperModLine_quot_obj : Module.finrank ℚ hyperModLine.quot.obj = 2 :=
  finrank_projQuotient_obj

/-- Agreement with EGNO's definition: in an abelian category a morphism is a monomorphism exactly
when its kernel is zero (`Ker(f) = 0`). Catalogue: qt-def-monomorphism-2. -/
theorem mono_iff_isZero_kernel_agreement {D : Type u} [Category.{v} D] [Abelian D] {X Y : D}
    (f : X ⟶ Y) : Mono f ↔ IsZero (kernel f) :=
  Preadditive.mono_iff_isZero_kernel f

/-- Agreement with EGNO's definition: `k : K ⟶ X` with `k ≫ f = 0` is a kernel of `f` (its
kernel fork is a limit) exactly when every `k' : K' ⟶ X` with `k' ≫ f = 0` factors as `ℓ ≫ k`
through a unique `ℓ : K' ⟶ K`. Catalogue: qt-def-kernel-categorical. -/
theorem kernelFork_ofι_isLimit_iff {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    {X Y K : D} {f : X ⟶ Y} (k : K ⟶ X) (w : k ≫ f = 0) :
    Nonempty (IsLimit (KernelFork.ofι k w)) ↔
      ∀ (K' : D) (k' : K' ⟶ X), k' ≫ f = 0 → ∃! ℓ : K' ⟶ K, ℓ ≫ k = k' := by
  constructor
  · rintro ⟨h⟩ K' k' hk
    obtain ⟨ℓ, hℓ⟩ := KernelFork.IsLimit.lift' h k' hk
    refine ⟨ℓ, hℓ, fun m hm => Fork.IsLimit.hom_ext h ?_⟩
    change m ≫ k = ℓ ≫ k
    exact hm.trans hℓ.symm
  · intro H
    choose ℓ hℓ huniq using H
    exact ⟨KernelFork.IsLimit.ofι _ _ (fun k' hk => ℓ _ k' hk) (fun k' hk => hℓ _ k' hk)
      (fun k' hk m hm => huniq _ k' hk m hm)⟩

/-- Agreement with EGNO's definition: `c : Y ⟶ Cc` with `f ≫ c = 0` is a cokernel of `f` (its
cokernel cofork is a colimit) exactly when every `c' : Y ⟶ C'` with `f ≫ c' = 0` factors as
`c ≫ ℓ` through a unique `ℓ : Cc ⟶ C'`. Catalogue: qt-def-cokernel-categorical. -/
theorem cokernelCofork_ofπ_isColimit_iff {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    {X Y Cc : D} {f : X ⟶ Y} (c : Y ⟶ Cc) (w : f ≫ c = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ c w)) ↔
      ∀ (C' : D) (c' : Y ⟶ C'), f ≫ c' = 0 → ∃! ℓ : Cc ⟶ C', c ≫ ℓ = c' := by
  constructor
  · rintro ⟨h⟩ C' c' hc
    obtain ⟨ℓ, hℓ⟩ := CokernelCofork.IsColimit.desc' h c' hc
    refine ⟨ℓ, hℓ, fun m hm => Cofork.IsColimit.hom_ext h ?_⟩
    change c ≫ m = c ≫ ℓ
    exact hm.trans hℓ.symm
  · intro H
    choose ℓ hℓ huniq using H
    exact ⟨CokernelCofork.IsColimit.ofπ _ _ (fun c' hc => ℓ _ c' hc) (fun c' hc => hℓ _ c' hc)
      (fun c' hc m hm => huniq _ c' hc m hm)⟩

/-- Agreement with EGNO's definition: in an abelian category the image `Im(φ)` of `φ : X ⟶ Y` is
the object `I = Ker(Y ⟶ Coker φ)` of the canonical decomposition, compatibly with the inclusions
into `Y`. Catalogue: qt-def-image-of-a-morphism-categorical. -/
theorem exists_image_iso_kernel_cokernel_π {D : Type u} [Category.{v} D] [Abelian D] {X Y : D}
    (φ : X ⟶ Y) :
    ∃ e : image φ ≅ kernel (cokernel.π φ), e.hom ≫ kernel.ι (cokernel.π φ) = image.ι φ :=
  ⟨(Abelian.imageIsoImage φ).symm, by
    rw [Iso.symm_hom, Iso.inv_comp_eq, Abelian.imageIsoImage_hom_comp_image_ι]⟩

/-- Agreement with EGNO's definition: a morphism `i : X ⟶ Y` underlies an object of `MonoOver Y`
(a subobject of `Y` as a datum) exactly when it is a monomorphism. Catalogue: qt-def-subobject-3. -/
theorem exists_monoOver_obj_eq_iff_mono {D : Type u} [Category.{v} D] {X Y : D} (i : X ⟶ Y) :
    (∃ A : MonoOver Y, A.obj = Over.mk i) ↔ Mono i := by
  constructor
  · rintro ⟨A, hA⟩
    have h : Mono A.obj.hom := A.property
    rw [hA] at h
    exact h
  · intro _
    exact ⟨MonoOver.mk i, rfl⟩

end CategoryTheory.AbelianSubobject.Sanity
