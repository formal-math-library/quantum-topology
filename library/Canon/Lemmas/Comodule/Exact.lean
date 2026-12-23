/-
Kernels and cokernels of maps of finite-dimensional comodules; exactness and dimension.
-/
import Canon.Comodule.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Balanced
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Kernels and cokernels of comodule maps

Let `A` be a coalgebra over a field `k`. The kernel of a map of finite-dimensional right
`A`-comodules is a subcomodule and its cokernel is a quotient comodule; so monomorphisms are
the injective maps, epimorphisms the surjective maps, a bijective map is an isomorphism, and
the dimension is additive on short exact sequences.

* `FDComod.ofInjective`, `FDComod.ofSurjective`: the comodule structure on a vector space `Y`
  with a coaction that an injective map `Y → M`, or a surjective map `M → Y`, intertwines with
  the coaction of a comodule `M`.
* `FDComod.kernel f`, `FDComod.kernelι f`, `FDComod.kernelLift`, `FDComod.kernelIsLimit`: the
  kernel of a comodule map, on the subspace `LinearMap.ker f`, with its universal property.
* `FDComod.cokernel f`, `FDComod.cokernelπ f`, `FDComod.cokernelDesc`,
  `FDComod.cokernelIsColimit`: the cokernel, on the quotient by `LinearMap.range f`.
* `FDComod.mono_iff_injective`, `FDComod.epi_iff_surjective`,
  `FDComod.isIso_iff_bijective_toLinearMap`, `FDComod.instBalanced`.
* `FDComod.range_eq_ker_of_shortExact`, `FDComod.finrank_of_shortExact`.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (P : Type*) [AddCommMonoid P] [Module k P]

/-- Over a field, tensoring an injective linear map with a module gives an injective map. -/
theorem rTensor_injective {i : V →ₗ[k] W} (hi : Function.Injective i) :
    Function.Injective (i.rTensor P) := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  refine Function.LeftInverse.injective (g := r.rTensor P) fun x => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
    LinearMap.id_apply]

/-- Over a field, the kernel of `f ⊗ id` is the image of `ker f ⊗ P`. -/
theorem mem_range_rTensor_subtype_ker (f : V →ₗ[k] W) {w : V ⊗[k] P}
    (hw : f.rTensor P w = 0) : w ∈ LinearMap.range ((LinearMap.ker f).subtype.rTensor P) := by
  obtain ⟨p, hp⟩ := (LinearMap.ker f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker f).ker_subtype
  have hinj : LinearMap.ker (f.prod p) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have h1 : f m = 0 := congrArg Prod.fst hm
    have h2 : p m = 0 := congrArg Prod.snd hm
    have h3 : p ((LinearMap.ker f).subtype ⟨m, h1⟩) = ⟨m, h1⟩ := LinearMap.congr_fun hp ⟨m, h1⟩
    have h4 : (⟨m, h1⟩ : LinearMap.ker f) = 0 := h3.symm.trans h2
    exact congrArg Subtype.val h4
  obtain ⟨h, hh⟩ := (f.prod p).exists_leftInverse_of_injective hinj
  have hsum : (h ∘ₗ LinearMap.inl k W (LinearMap.ker f)) ∘ₗ f +
      (LinearMap.ker f).subtype ∘ₗ p = LinearMap.id := by
    ext m
    have h1 : h (f m, p m) = m := LinearMap.congr_fun hh m
    have h2 : h (0, p m) = (p m : V) := by
      have h3 : h (f (p m : V), p ((LinearMap.ker f).subtype (p m))) = (p m : V) :=
        LinearMap.congr_fun hh (p m : V)
      have h4 : p ((LinearMap.ker f).subtype (p m)) = p m := LinearMap.congr_fun hp (p m)
      have h5 : f (p m : V) = 0 := (p m).2
      rw [h4, h5] at h3
      exact h3
    have h6 : ((f m, p m) : W × LinearMap.ker f) = (f m, 0) + (0, p m) := by simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      Submodule.subtype_apply, LinearMap.id_apply]
    rw [← h2, ← map_add, ← h6, h1]
  have hw2 : w = (h ∘ₗ LinearMap.inl k W (LinearMap.ker f)).rTensor P (f.rTensor P w) +
      (LinearMap.ker f).subtype.rTensor P (p.rTensor P w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, ← LinearMap.add_apply, ← LinearMap.rTensor_add, hsum,
      LinearMap.rTensor_id, LinearMap.id_apply]
  rw [hw, map_zero, zero_add] at hw2
  exact ⟨p.rTensor P w, hw2.symm⟩

/-- Tensoring with a map on the left and with a map on the right commute. -/
theorem rTensor_lTensor_apply {Q : Type*} [AddCommMonoid Q] [Module k Q] (f : V →ₗ[k] W)
    (g : P →ₗ[k] Q) (x : V ⊗[k] P) :
    f.rTensor Q (g.lTensor V x) = g.lTensor W (f.rTensor P x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

end LinearAlgebra

section Intertwine

variable {P : Type u} [AddCommGroup P] [Module k P] (δ : P →ₗ[k] P ⊗[k] A)

/-- A linear map `δ : P → P ⊗ A` is coassociative on the image of a linear map `i` from a
comodule `M` that intertwines the coaction of `M` with `δ`. -/
theorem coassoc_comp_of_comm (M : FDComod k A) (i : M →ₗ[k] P)
    (hi : δ ∘ₗ i = i.rTensor A ∘ₗ M.coact) :
    ((TensorProduct.assoc k P A A).toLinearMap ∘ₗ δ.rTensor A ∘ₗ δ) ∘ₗ i =
      ((Coalgebra.comul (R := k) (A := A)).lTensor P ∘ₗ δ) ∘ₗ i := by
  have h1 : (TensorProduct.assoc k P A A).toLinearMap ∘ₗ (i.rTensor A).rTensor A =
      i.rTensor (A ⊗[k] A) ∘ₗ (TensorProduct.assoc k M A A).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro m a b
    rfl
  have h2 : δ.rTensor A ∘ₗ i.rTensor A = (i.rTensor A).rTensor A ∘ₗ M.coact.rTensor A := by
    rw [← LinearMap.rTensor_comp, hi, LinearMap.rTensor_comp]
  have h3 : i.rTensor (A ⊗[k] A) ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor M =
      (Coalgebra.comul (R := k) (A := A)).lTensor P ∘ₗ i.rTensor A := by
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  ext m
  have e1 : δ (i m) = i.rTensor A (M.coact m) := LinearMap.congr_fun hi m
  have e2 : δ.rTensor A (i.rTensor A (M.coact m)) =
      (i.rTensor A).rTensor A (M.coact.rTensor A (M.coact m)) :=
    LinearMap.congr_fun h2 (M.coact m)
  have e3 : TensorProduct.assoc k P A A ((i.rTensor A).rTensor A (M.coact.rTensor A (M.coact m))) =
      i.rTensor (A ⊗[k] A) (TensorProduct.assoc k M A A (M.coact.rTensor A (M.coact m))) :=
    LinearMap.congr_fun h1 (M.coact.rTensor A (M.coact m))
  have e4 : i.rTensor (A ⊗[k] A) ((Coalgebra.comul (R := k) (A := A)).lTensor M (M.coact m)) =
      (Coalgebra.comul (R := k) (A := A)).lTensor P (i.rTensor A (M.coact m)) :=
    LinearMap.congr_fun h3 (M.coact m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [e1, e2, e3, M.coassoc_apply, e4]

/-- A linear map `δ : P → P ⊗ A` is counital on the image of a linear map `i` from a comodule
`M` that intertwines the coaction of `M` with `δ`. -/
theorem counit_comp_of_comm (M : FDComod k A) (i : M →ₗ[k] P)
    (hi : δ ∘ₗ i = i.rTensor A ∘ₗ M.coact) :
    ((Coalgebra.counit (R := k) (A := A)).lTensor P ∘ₗ δ) ∘ₗ i =
      (TensorProduct.mk k P k).flip 1 ∘ₗ i := by
  have h1 : (TensorProduct.mk k P k).flip 1 ∘ₗ i =
      i.rTensor k ∘ₗ (TensorProduct.mk k M k).flip 1 := by
    ext m
    rfl
  rw [LinearMap.comp_assoc, hi, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_assoc, M.counit, h1]

end Intertwine

section SubQuotient

variable (M : FDComod k A) {Y : Type u} [AddCommGroup Y] [Module k Y] [Module.Finite k Y]

/-- A vector space `Y` with an injective linear map `i` into a comodule `M` and a linear map
`c : Y → Y ⊗ A` that `i` intertwines with the coaction of `M` is a comodule with coaction
`c`: a subcomodule of `M`. -/
def ofInjective (i : Y →ₗ[k] M) (hi : Function.Injective i) (c : Y →ₗ[k] Y ⊗[k] A)
    (hc : i.rTensor A ∘ₗ c = M.coact ∘ₗ i) : FDComod k A where
  carrier := Y
  coact := c
  coassoc := by
    have hc' : ∀ y, i.rTensor A (c y) = M.coact (i y) := fun y => LinearMap.congr_fun hc y
    have h1 : i.rTensor (A ⊗[k] A) ∘ₗ (TensorProduct.assoc k Y A A).toLinearMap =
        (TensorProduct.assoc k M A A).toLinearMap ∘ₗ (i.rTensor A).rTensor A := by
      apply TensorProduct.ext_threefold
      intro y a b
      rfl
    refine LinearMap.ext fun y => rTensor_injective (A ⊗[k] A) hi ?_
    change i.rTensor (A ⊗[k] A) (TensorProduct.assoc k Y A A (c.rTensor A (c y))) =
      i.rTensor (A ⊗[k] A) ((Coalgebra.comul (R := k) (A := A)).lTensor Y (c y))
    have h2 : i.rTensor (A ⊗[k] A) (TensorProduct.assoc k Y A A (c.rTensor A (c y))) =
        TensorProduct.assoc k M A A ((i.rTensor A).rTensor A (c.rTensor A (c y))) :=
      LinearMap.congr_fun h1 (c.rTensor A (c y))
    rw [h2, ← LinearMap.rTensor_comp_apply, hc, LinearMap.rTensor_comp_apply, hc',
      M.coassoc_apply, rTensor_lTensor_apply, hc']
  counit := by
    have hc' : ∀ y, i.rTensor A (c y) = M.coact (i y) := fun y => LinearMap.congr_fun hc y
    refine LinearMap.ext fun y => rTensor_injective k hi ?_
    change i.rTensor k ((Coalgebra.counit (R := k) (A := A)).lTensor Y (c y)) =
      i y ⊗ₜ[k] (1 : k)
    rw [rTensor_lTensor_apply, hc', M.counit_apply]

/-- The inclusion of a subcomodule is a comodule map. -/
def ofInjectiveι (i : Y →ₗ[k] M) (hi : Function.Injective i) (c : Y →ₗ[k] Y ⊗[k] A)
    (hc : i.rTensor A ∘ₗ c = M.coact ∘ₗ i) : ofInjective M i hi c hc ⟶ M :=
  ofHom i hc.symm

/-- A vector space `Y` with a surjective linear map `p` from a comodule `M` and a linear map
`c : Y → Y ⊗ A` that `p` intertwines with the coaction of `M` is a comodule with coaction
`c`: a quotient comodule of `M`. -/
def ofSurjective (p : M →ₗ[k] Y) (hp : Function.Surjective p) (c : Y →ₗ[k] Y ⊗[k] A)
    (hc : c ∘ₗ p = p.rTensor A ∘ₗ M.coact) : FDComod k A where
  carrier := Y
  coact := c
  coassoc := (LinearMap.cancel_right hp).1 (coassoc_comp_of_comm c M p hc)
  counit := (LinearMap.cancel_right hp).1 (counit_comp_of_comm c M p hc)

/-- The projection onto a quotient comodule is a comodule map. -/
def ofSurjectiveπ (p : M →ₗ[k] Y) (hp : Function.Surjective p) (c : Y →ₗ[k] Y ⊗[k] A)
    (hc : c ∘ₗ p = p.rTensor A ∘ₗ M.coact) : M ⟶ ofSurjective M p hp c hc :=
  ofHom p hc

end SubQuotient

section Kernel

variable {M N : FDComod k A} (f : M ⟶ N)

/-- The coaction of a comodule maps the kernel of a comodule map `f` into the image of
`ker f ⊗ A`. -/
theorem coact_mem_range_rTensor_ker (v : LinearMap.ker (Hom.toLinearMap f)) :
    M.coact v ∈
      LinearMap.range ((LinearMap.ker (Hom.toLinearMap f)).subtype.rTensor A) := by
  refine mem_range_rTensor_subtype_ker A (Hom.toLinearMap f) ?_
  rw [← Hom.comm_apply, LinearMap.mem_ker.1 v.2, map_zero]

/-- The coaction on the kernel of a comodule map: the restriction of the coaction of the
source. -/
noncomputable def kernelCoact :
    LinearMap.ker (Hom.toLinearMap f) →ₗ[k] LinearMap.ker (Hom.toLinearMap f) ⊗[k] A :=
  (LinearEquiv.ofInjective ((LinearMap.ker (Hom.toLinearMap f)).subtype.rTensor A)
      (rTensor_injective A Subtype.val_injective)).symm.toLinearMap ∘ₗ
    (M.coact ∘ₗ (LinearMap.ker (Hom.toLinearMap f)).subtype).codRestrict
      (LinearMap.range ((LinearMap.ker (Hom.toLinearMap f)).subtype.rTensor A))
      (coact_mem_range_rTensor_ker f)

/-- The coaction on the kernel, read in the source, is the coaction of the source. -/
theorem rTensor_subtype_kernelCoact :
    (LinearMap.ker (Hom.toLinearMap f)).subtype.rTensor A ∘ₗ kernelCoact f =
      M.coact ∘ₗ (LinearMap.ker (Hom.toLinearMap f)).subtype := by
  refine LinearMap.ext fun v => ?_
  exact congrArg Subtype.val (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective ((LinearMap.ker (Hom.toLinearMap f)).subtype.rTensor A)
      (rTensor_injective A Subtype.val_injective))
    ((M.coact ∘ₗ (LinearMap.ker (Hom.toLinearMap f)).subtype).codRestrict
      (LinearMap.range ((LinearMap.ker (Hom.toLinearMap f)).subtype.rTensor A))
      (coact_mem_range_rTensor_ker f) v))

/-- The kernel of a map of comodules `f : M ⟶ N`: the subspace `LinearMap.ker f` of `M` with
the restricted coaction. -/
noncomputable def kernel : FDComod k A :=
  ofInjective M (LinearMap.ker (Hom.toLinearMap f)).subtype Subtype.val_injective
    (kernelCoact f) (rTensor_subtype_kernelCoact f)

/-- The inclusion of the kernel. -/
noncomputable def kernelι : kernel f ⟶ M :=
  ofInjectiveι M _ _ _ _

/-- The inclusion of the kernel is the inclusion of the subspace. -/
theorem toLinearMap_kernelι :
    Hom.toLinearMap (kernelι f) = (LinearMap.ker (Hom.toLinearMap f)).subtype := rfl

/-- The inclusion of the kernel is injective. -/
theorem kernelι_injective : Function.Injective (Hom.toLinearMap (kernelι f)) :=
  Subtype.val_injective

/-- The image of the inclusion of the kernel of `f` is the kernel of the linear map `f`. -/
theorem range_kernelι :
    LinearMap.range (Hom.toLinearMap (kernelι f)) = LinearMap.ker (Hom.toLinearMap f) :=
  Submodule.range_subtype _

/-- The inclusion of the kernel of `f` followed by `f` is zero. -/
theorem kernelι_comp : kernelι f ≫ f = 0 :=
  hom_ext (LinearMap.ext fun v => LinearMap.mem_ker.1 v.2)

/-- If `g ≫ f = 0` then `f` vanishes on the values of `g`. -/
theorem toLinearMap_apply_eq_zero_of_comp {P : FDComod k A} (g : P ⟶ M) (hg : g ≫ f = 0)
    (v : P) : Hom.toLinearMap f (Hom.toLinearMap g v) = 0 :=
  LinearMap.congr_fun (congrArg Hom.toLinearMap hg) v

/-- A comodule map `g` into `M` with `g ≫ f = 0` factors through the kernel of `f`. -/
noncomputable def kernelLift {P : FDComod k A} (g : P ⟶ M) (hg : g ≫ f = 0) : P ⟶ kernel f :=
  ofHom ((Hom.toLinearMap g).codRestrict (LinearMap.ker (Hom.toLinearMap f)) fun v =>
      LinearMap.mem_ker.2 (toLinearMap_apply_eq_zero_of_comp f g hg v)) (by
    have hl : (LinearMap.ker (Hom.toLinearMap f)).subtype ∘ₗ
        (Hom.toLinearMap g).codRestrict (LinearMap.ker (Hom.toLinearMap f)) (fun v =>
          LinearMap.mem_ker.2 (toLinearMap_apply_eq_zero_of_comp f g hg v)) =
        Hom.toLinearMap g := LinearMap.subtype_comp_codRestrict _ _ _
    change kernelCoact f ∘ₗ _ = LinearMap.rTensor A _ ∘ₗ P.coact
    refine (LinearMap.cancel_left (rTensor_injective A
      (i := (LinearMap.ker (Hom.toLinearMap f)).subtype) Subtype.val_injective)).1 ?_
    rw [← LinearMap.comp_assoc, rTensor_subtype_kernelCoact, LinearMap.comp_assoc, hl,
      ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hl]
    exact Hom.comm g)

/-- The factorisation through the kernel followed by the inclusion is the given map. -/
theorem kernelLift_ι {P : FDComod k A} (g : P ⟶ M) (hg : g ≫ f = 0) :
    kernelLift f g hg ≫ kernelι f = g :=
  hom_ext (LinearMap.subtype_comp_codRestrict _ _ _)

end Kernel

section Cokernel

variable {M N : FDComod k A} (f : M ⟶ N)

/-- The coaction of the target of a comodule map `f`, followed by the projection modulo the
image of `f`, vanishes on the image of `f`. -/
theorem range_le_ker_rTensor_mkQ_comp_coact :
    LinearMap.range (Hom.toLinearMap f) ≤
      LinearMap.ker ((LinearMap.range (Hom.toLinearMap f)).mkQ.rTensor A ∘ₗ N.coact) := by
  rintro _ ⟨m, rfl⟩
  have h : (LinearMap.range (Hom.toLinearMap f)).mkQ ∘ₗ Hom.toLinearMap f = 0 :=
    LinearMap.range_mkQ_comp _
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Hom.comm_apply, ← LinearMap.rTensor_comp_apply, h,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- The coaction on the cokernel of a comodule map: induced by the coaction of the target. -/
noncomputable def cokernelCoact :
    (N ⧸ LinearMap.range (Hom.toLinearMap f)) →ₗ[k]
      (N ⧸ LinearMap.range (Hom.toLinearMap f)) ⊗[k] A :=
  (LinearMap.range (Hom.toLinearMap f)).liftQ _ (range_le_ker_rTensor_mkQ_comp_coact f)

/-- The coaction on the cokernel after the projection is the projection after the coaction of the
target. -/
theorem cokernelCoact_comp_mkQ :
    cokernelCoact f ∘ₗ (LinearMap.range (Hom.toLinearMap f)).mkQ =
      (LinearMap.range (Hom.toLinearMap f)).mkQ.rTensor A ∘ₗ N.coact :=
  Submodule.liftQ_mkQ _ _ _

/-- The cokernel of a map of comodules `f : M ⟶ N`: the quotient of `N` by the subspace
`LinearMap.range f` with the induced coaction. -/
noncomputable def cokernel : FDComod k A :=
  ofSurjective N (LinearMap.range (Hom.toLinearMap f)).mkQ (Submodule.mkQ_surjective _)
    (cokernelCoact f) (cokernelCoact_comp_mkQ f)

/-- The projection onto the cokernel. -/
noncomputable def cokernelπ : N ⟶ cokernel f :=
  ofSurjectiveπ N _ _ _ _

/-- The projection onto the cokernel is the projection onto the quotient space. -/
theorem toLinearMap_cokernelπ :
    Hom.toLinearMap (cokernelπ f) = (LinearMap.range (Hom.toLinearMap f)).mkQ := rfl

/-- The projection onto the cokernel is surjective. -/
theorem cokernelπ_surjective : Function.Surjective (Hom.toLinearMap (cokernelπ f)) :=
  Submodule.mkQ_surjective _

/-- The kernel of the projection onto the cokernel of `f` is the image of the linear map
`f`. -/
theorem ker_cokernelπ :
    LinearMap.ker (Hom.toLinearMap (cokernelπ f)) = LinearMap.range (Hom.toLinearMap f) :=
  Submodule.ker_mkQ _

/-- A comodule map `f` followed by the projection onto its cokernel is zero. -/
theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  hom_ext (LinearMap.range_mkQ_comp _)

/-- If `f ≫ g = 0` then the image of `f` lies in the kernel of `g`. -/
theorem range_le_ker_of_comp {P : FDComod k A} (g : N ⟶ P) (hg : f ≫ g = 0) :
    LinearMap.range (Hom.toLinearMap f) ≤ LinearMap.ker (Hom.toLinearMap g) := by
  rintro _ ⟨m, rfl⟩
  exact LinearMap.mem_ker.2 (LinearMap.congr_fun (congrArg Hom.toLinearMap hg) m)

/-- A comodule map `g` out of `N` with `f ≫ g = 0` factors through the cokernel of `f`. -/
noncomputable def cokernelDesc {P : FDComod k A} (g : N ⟶ P) (hg : f ≫ g = 0) :
    cokernel f ⟶ P :=
  ofHom ((LinearMap.range (Hom.toLinearMap f)).liftQ (Hom.toLinearMap g)
      (range_le_ker_of_comp f g hg)) (by
    have hd : (LinearMap.range (Hom.toLinearMap f)).liftQ (Hom.toLinearMap g)
        (range_le_ker_of_comp f g hg) ∘ₗ (LinearMap.range (Hom.toLinearMap f)).mkQ =
        Hom.toLinearMap g := Submodule.liftQ_mkQ _ _ _
    change P.coact ∘ₗ _ = LinearMap.rTensor A _ ∘ₗ cokernelCoact f
    refine (LinearMap.cancel_right (Submodule.mkQ_surjective
      (LinearMap.range (Hom.toLinearMap f)))).1 ?_
    rw [LinearMap.comp_assoc, hd, LinearMap.comp_assoc, cokernelCoact_comp_mkQ,
      ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hd]
    exact Hom.comm g)

/-- The projection onto the cokernel followed by the factorisation is the given map. -/
theorem cokernelπ_desc {P : FDComod k A} (g : N ⟶ P) (hg : f ≫ g = 0) :
    cokernelπ f ≫ cokernelDesc f g hg = g :=
  hom_ext (Submodule.liftQ_mkQ _ _ _)

end Cokernel

section MonoEpi

variable {M N : FDComod k A}

/-- An injective map of comodules is a monomorphism. -/
theorem mono_of_injective {f : M ⟶ N} (h : Function.Injective (Hom.toLinearMap f)) : Mono f :=
  ⟨fun _ _ hg => hom_ext (LinearMap.ext fun v =>
    h (LinearMap.congr_fun (congrArg Hom.toLinearMap hg) v))⟩

/-- A monomorphism of comodules is injective. -/
theorem injective_of_mono (f : M ⟶ N) [Mono f] : Function.Injective (Hom.toLinearMap f) := by
  have h : kernelι f = 0 := (cancel_mono f).1 (by rw [kernelι_comp, Limits.zero_comp])
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  exact LinearMap.congr_fun (congrArg Hom.toLinearMap h) ⟨v, LinearMap.mem_ker.2 hv⟩

/-- A map of comodules is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective (f : M ⟶ N) : Mono f ↔ Function.Injective (Hom.toLinearMap f) :=
  ⟨fun _ => injective_of_mono f, mono_of_injective⟩

/-- A surjective map of comodules is an epimorphism. -/
theorem epi_of_surjective {f : M ⟶ N} (h : Function.Surjective (Hom.toLinearMap f)) : Epi f :=
  ⟨fun _ _ hg => hom_ext ((LinearMap.cancel_right h).1 (congrArg Hom.toLinearMap hg))⟩

/-- An epimorphism of comodules is surjective. -/
theorem surjective_of_epi (f : M ⟶ N) [Epi f] : Function.Surjective (Hom.toLinearMap f) := by
  have h : cokernelπ f = 0 := (cancel_epi f).1 (by rw [comp_cokernelπ, Limits.comp_zero])
  rw [← LinearMap.range_eq_top, ← ker_cokernelπ, h]
  exact LinearMap.ker_zero

/-- A map of comodules is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective (f : M ⟶ N) : Epi f ↔ Function.Surjective (Hom.toLinearMap f) :=
  ⟨fun _ => surjective_of_epi f, epi_of_surjective⟩

/-- A bijective map of comodules is an isomorphism: its inverse commutes with the
coactions. -/
noncomputable def isoOfBijective (f : M ⟶ N) (h : Function.Bijective (Hom.toLinearMap f)) :
    M ≅ N where
  hom := f
  inv := ofHom (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm.toLinearMap (by
    have he : (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm.toLinearMap ∘ₗ
        Hom.toLinearMap f = LinearMap.id :=
      LinearMap.ext fun v => (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm_apply_apply v
    refine (LinearMap.cancel_right h.2).1 ?_
    rw [LinearMap.comp_assoc, he, LinearMap.comp_id, LinearMap.comp_assoc, Hom.comm f,
      ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, he, LinearMap.rTensor_id,
      LinearMap.id_comp])
  hom_inv_id := hom_ext (LinearMap.ext fun v =>
    (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v =>
    (LinearEquiv.ofBijective (Hom.toLinearMap f) h).apply_symm_apply v)

/-- A map of comodules is an isomorphism exactly when it is bijective. -/
theorem isIso_iff_bijective_toLinearMap (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective (Hom.toLinearMap f) := by
  constructor
  · intro hf
    refine ⟨fun v w hvw => ?_, fun w => ⟨Hom.toLinearMap (inv f) w, ?_⟩⟩
    · have h1 := LinearMap.congr_fun (congrArg Hom.toLinearMap (IsIso.hom_inv_id f))
      have h2 := congrArg (Hom.toLinearMap (inv f)) hvw
      exact (h1 v).symm.trans (h2.trans (h1 w))
    · exact LinearMap.congr_fun (congrArg Hom.toLinearMap (IsIso.inv_hom_id f)) w
  · intro h
    exact (isoOfBijective f h).isIso_hom

/-- In the category of comodules a map that is a monomorphism and an epimorphism is an
isomorphism. -/
instance instBalanced : Balanced (FDComod k A) where
  isIso_of_mono_of_epi f _ _ :=
    (isIso_iff_bijective_toLinearMap f).2 ⟨injective_of_mono f, surjective_of_epi f⟩

end MonoEpi

section Limits

variable {M N : FDComod k A} (f : M ⟶ N)

/-- The kernel comodule is a kernel of `f` in the category of comodules. -/
noncomputable def kernelIsLimit :
    Limits.IsLimit (Limits.KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  Limits.KernelFork.IsLimit.ofι _ _ (fun g hg => kernelLift f g hg)
    (fun g hg => kernelLift_ι f g hg) (fun g hg b hb => by
      have := mono_of_injective (kernelι_injective f)
      exact (cancel_mono (kernelι f)).1 (hb.trans (kernelLift_ι f g hg).symm))

/-- The cokernel comodule is a cokernel of `f` in the category of comodules. -/
noncomputable def cokernelIsColimit :
    Limits.IsColimit (Limits.CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
  Limits.CokernelCofork.IsColimit.ofπ _ _ (fun g hg => cokernelDesc f g hg)
    (fun g hg => cokernelπ_desc f g hg) (fun g hg b hb => by
      have := epi_of_surjective (cokernelπ_surjective f)
      exact (cancel_epi (cokernelπ f)).1 (hb.trans (cokernelπ_desc f g hg).symm))

/-- The category of finite-dimensional comodules has kernels. -/
instance instHasKernels : Limits.HasKernels (FDComod k A) :=
  ⟨fun f => ⟨⟨⟨_, kernelIsLimit f⟩⟩⟩⟩

/-- The category of finite-dimensional comodules has cokernels. -/
instance instHasCokernels : Limits.HasCokernels (FDComod k A) :=
  ⟨fun f => ⟨⟨⟨_, cokernelIsColimit f⟩⟩⟩⟩

end Limits

section ShortExact

/-- For a short exact sequence of comodules, the subspaces `LinearMap.range f` and
`LinearMap.ker g` of the middle term coincide. -/
theorem range_eq_ker_of_shortExact {S : ShortComplex (FDComod k A)} (hS : S.ShortExact) :
    LinearMap.range (Hom.toLinearMap S.f) = LinearMap.ker (Hom.toLinearMap S.g) := by
  have := hS.mono_f
  refine le_antisymm (range_le_ker_of_comp S.f S.g S.zero) fun v hv => ?_
  have h := hS.exact.lift_f (kernelι S.g) (kernelι_comp S.g)
  exact ⟨Hom.toLinearMap (hS.exact.lift (kernelι S.g) (kernelι_comp S.g)) ⟨v, hv⟩,
    LinearMap.congr_fun (congrArg Hom.toLinearMap h) ⟨v, hv⟩⟩

/-- The dimension is additive on short exact sequences of comodules. -/
theorem finrank_of_shortExact {S : ShortComplex (FDComod k A)} (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have := hS.mono_f
  have := hS.epi_g
  have h := LinearMap.finrank_range_add_finrank_ker (Hom.toLinearMap S.g)
  have h1 : Module.finrank k (LinearMap.range (Hom.toLinearMap S.g)) = Module.finrank k S.X₃ := by
    rw [LinearMap.range_eq_top.2 (surjective_of_epi S.g), finrank_top]
  have h2 : Module.finrank k (LinearMap.ker (Hom.toLinearMap S.g)) = Module.finrank k S.X₁ := by
    rw [← range_eq_ker_of_shortExact hS]
    exact LinearMap.finrank_range_of_inj (injective_of_mono S.f)
  rw [← h, h1, h2, add_comm]

end ShortExact

end FDComod
