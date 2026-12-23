/-
Tests for quasi-coherent sheaves on a stack given by its category of points.
-/
import Canon.CharacterStack.QCoh
import Canon.Published5.EquivariantEquivalence
import Canon.Published5.EquivariantModule.Sanity
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests for quasi-coherent sheaves on a stack

* the structure sheaf is a quasi-coherent sheaf on every stack (`structureSheaf`);
* restriction along a morphism of points identifies linear maps out of the module over the
  target with semilinear maps out of the module over the source (`bijective_comp_map`); the
  image of a restriction map spans the target (`span_range_map`); restriction preserves
  freeness of rank one (`bijective_smul_map`), and need not be injective
  (`exists_map_not_injective`);
* the universal property that the definition asks of a restriction map says that the map
  from the extension of scalars, Mathlib's `ModuleCat.extendScalars`, is an isomorphism
  (`isIso_extendScalars_iff_existsUnique`), so the module over the target of a morphism of
  points is the extension of scalars of the module over the source (`isIso_extendScalars`), and a
  family of modules with restriction maps is a quasi-coherent sheaf exactly if all these maps are
  isomorphisms (`exists_linearEquiv_iff_isIso`);
* quasi-coherent sheaves are sheaves for the fpqc topology: along a faithfully flat algebra map,
  the elements that agree on the overlap come from unique elements (`existsUnique_map_eq`);
* an endomorphism of the structure sheaf of `Spec k` is determined by its scalar at `k`
  (`structureSheaf_end_ext`);
* the quotient of the structure sheaf of `Spec k` by the nilpotent functions, which is
  compatible with all algebra maps but not with extension of scalars, is not a quasi-coherent
  sheaf (`not_exists_section_annihilator_nilpotent`), and neither are the differentials
  `R ↦ Ω[R⁄k]` (`not_exists_linearEquiv_kaehlerDifferential`);
* on an affine scheme `Spec A`, a quasi-coherent sheaf has an `A`-module of global sections,
  which is `A` for the structure sheaf (`globalSections_structureSheaf`), and the morphisms of
  quasi-coherent sheaves are the `A`-linear maps between the global sections
  (`faithful_globalSections`, `full_globalSections`);
* every `A`-module `V` is the module of global sections of a quasi-coherent sheaf on `Spec A`,
  whose module over a point `A → R` is `R ⊗[A] V` (`ofModule`, `ofModule_map_tmul`,
  `nonempty_globalSections_ofModule_iso`), so that the quasi-coherent sheaves on `Spec A` are
  the `A`-modules (`essSurj_globalSections`, `isEquivalence_globalSections`), and their
  modules of global sections need not be finitely generated
  (`exists_not_finite_globalSections`);
* on a point with automorphisms, one object over `k` with automorphism group `Γ`
  (`pointWithAut`), the quasi-coherent sheaves are the representations of `Γ` on `k`-modules
  (`ofRepresentation`, `ofRepresentation_map`, `exists_representation`); so the restriction
  along a morphism of points is not determined by the algebra map under it
  (`exists_map_ne_self`);
* on the classifying stack of an affine group scheme, the quasi-coherent sheaves are the
  representations of the group scheme (`nonempty_equivalence_comod`).
-/

namespace CategoryTheory.BasedCategory.QCoh

universe u v w

section General

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}

/-- The structure sheaf of `𝒳`: the module over a point `x` is the algebra `𝒳.p.obj x` itself,
and the restriction along a morphism of points is the algebra map under it. -/
def structureSheaf (𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)) : QCoh 𝒳 where
  module x := ModuleCat.of (𝒳.p.obj x) (𝒳.p.obj x)
  map φ := (𝒳.p.map φ).hom.toRingHom.toSemilinearMap
  map_id x m := by
    change (𝒳.p.map (𝟙 x)).hom m = m
    rw [𝒳.p.map_id]
    rfl
  map_comp φ ψ m := by
    change (𝒳.p.map (φ ≫ ψ)).hom m = (𝒳.p.map ψ).hom ((𝒳.p.map φ).hom m)
    rw [𝒳.p.map_comp]
    rfl
  cartesian {x y} φ P g := by
    refine ⟨LinearMap.toSpanSingleton _ P (g 1), fun r => ?_, fun h hh => ?_⟩
    · have h1 := g.map_smulₛₗ r (1 : 𝒳.p.obj x)
      rw [smul_eq_mul, mul_one] at h1
      rw [h1]
      rfl
    · refine LinearMap.ext fun s => ?_
      have h1 : h 1 = g 1 := by
        have h3 := hh 1
        rwa [show ((𝒳.p.map φ).hom.toRingHom.toSemilinearMap 1 : 𝒳.p.obj y) = 1 from
          map_one (𝒳.p.map φ).hom] at h3
      have h2 : h s = s • h 1 := by rw [← h.map_smul, smul_eq_mul, mul_one]
      rw [h2, LinearMap.toSpanSingleton_apply, h1]

/-- Restriction along a morphism `φ : x ⟶ y` of points identifies the linear maps from the
module over `y` to a module `P` with the maps from the module over `x` to `P` that are
semilinear along the algebra map under `φ`. -/
theorem bijective_comp_map (F : QCoh 𝒳) {x y : 𝒳.obj} (φ : x ⟶ y)
    (P : ModuleCat.{u} (𝒳.p.obj y)) :
    Function.Bijective fun h : F.module y →ₗ[𝒳.p.obj y] P =>
      (h.comp (F.map φ) : F.module x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] P) := by
  refine ⟨fun h h' hh => ?_, fun g => ?_⟩
  · obtain ⟨h₀, -, huniq⟩ := F.cartesian φ P (h.comp (F.map φ))
    rw [huniq h fun _ => rfl, huniq h' fun m => (LinearMap.congr_fun hh m).symm]
  · obtain ⟨h, hh, -⟩ := F.cartesian φ P g
    exact ⟨h, LinearMap.ext hh⟩

/-- The image of a restriction map of a quasi-coherent sheaf spans the module over the
target. -/
theorem span_range_map (F : QCoh 𝒳) {x y : 𝒳.obj} (φ : x ⟶ y) :
    Submodule.span (𝒳.p.obj y) (Set.range (F.map φ)) = ⊤ := by
  obtain ⟨h, -, huniq⟩ := F.cartesian φ
    (ModuleCat.of _ (F.module y ⧸ Submodule.span (𝒳.p.obj y) (Set.range (F.map φ)))) 0
  have h1 := huniq (Submodule.span (𝒳.p.obj y) (Set.range (F.map φ))).mkQ fun m =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨m, rfl⟩)
  have h2 := huniq 0 fun m => rfl
  rw [← Submodule.ker_mkQ (Submodule.span (𝒳.p.obj y) (Set.range (F.map φ))), h1, ← h2,
    LinearMap.ker_zero]

/-- Restriction preserves freeness of rank one: if the module over `x` is free on the
element `m`, then the module over `y` is free on the restriction of `m`. -/
theorem bijective_smul_map (F : QCoh 𝒳) {x y : 𝒳.obj} (φ : x ⟶ y) (m : F.module x)
    (hm : Function.Bijective fun r : 𝒳.p.obj x => r • m) :
    Function.Bijective fun s : 𝒳.p.obj y => s • F.map φ m := by
  let e : (𝒳.p.obj x) ≃ₗ[𝒳.p.obj x] F.module x :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ m) hm
  have he : ∀ m' : F.module x, e.symm m' • m = m' := fun m' => e.apply_symm_apply m'
  let g : F.module x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] 𝒳.p.obj y :=
    (𝒳.p.map φ).hom.toRingHom.toSemilinearMap.comp e.symm.toLinearMap
  have hg : g m = 1 := by
    have h1 : e.symm m = 1 := e.injective (by rw [e.apply_symm_apply]; exact (one_smul _ m).symm)
    change (𝒳.p.map φ).hom (e.symm m) = 1
    rw [h1, map_one]
  obtain ⟨h, hh, -⟩ := F.cartesian φ (ModuleCat.of (𝒳.p.obj y) (𝒳.p.obj y)) g
  refine ⟨fun s s' hs => ?_, fun n => ?_⟩
  · have h1 := congrArg h hs
    simp only [map_smul, hh, hg, smul_eq_mul, mul_one] at h1
    exact h1
  · have hn : n ∈ Submodule.span (𝒳.p.obj y) {F.map φ m} := by
      have hle : Submodule.span (𝒳.p.obj y) (Set.range (F.map φ)) ≤
          Submodule.span (𝒳.p.obj y) {F.map φ m} := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨m', rfl⟩
        rw [← he m', (F.map φ).map_smulₛₗ]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact hle (by rw [span_range_map]; trivial)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨s, hs⟩

/-- A map `t : M → N` that is semilinear along a ring map `f : R → S` has the universal property
of the extension of scalars exactly if the map `S ⊗[R] M → N` that corresponds to it, for
Mathlib's extension of scalars, is an isomorphism.  So the condition `cartesian` is the
condition `B ⊗_A F(u) ≅ F(v)` on the sheaf. -/
theorem isIso_extendScalars_iff_existsUnique {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) (t : M →ₛₗ[f] N) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm
        (ModuleCat.semilinearMapAddEquiv f M N t)) ↔
      ∀ (P : ModuleCat.{u} S) (g : M →ₛₗ[f] P), ∃! h : N →ₗ[S] P, ∀ m : M, h (t m) = g m := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun P => ?_
  have key : ∀ h : N ⟶ P,
      (ModuleCat.semilinearMapAddEquiv f M P).symm
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _
          (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm
            (ModuleCat.semilinearMapAddEquiv f M N t) ≫ h)) =
        (h.hom.comp t : M →ₛₗ[f] P) := by
    intro h
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    rfl
  rw [← Function.Bijective.of_comp_iff' ((ModuleCat.semilinearMapAddEquiv f M P).symm.bijective.comp
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M P).bijective),
    Function.bijective_iff_existsUnique]
  refine forall_congr' fun g => ⟨?_, ?_⟩
  · rintro ⟨h, hh, huniq⟩
    exact ⟨h.hom, fun m => LinearMap.congr_fun ((key h).symm.trans hh) m, fun h' hh' =>
      congrArg ModuleCat.Hom.hom
        (huniq (ModuleCat.ofHom h') ((key _).trans (LinearMap.ext hh')))⟩
  · rintro ⟨h, hh, huniq⟩
    exact ⟨ModuleCat.ofHom h, (key _).trans (LinearMap.ext hh), fun h' hh' =>
      ModuleCat.hom_ext (huniq h'.hom fun m => LinearMap.congr_fun ((key h').symm.trans hh') m)⟩

/-- The module of a quasi-coherent sheaf over the target of a morphism of points is the
extension of scalars of the module over the source, for Mathlib's extension of scalars of
modules: the restriction map corresponds under the adjunction between extension and
restriction of scalars to an isomorphism. -/
theorem isIso_extendScalars (F : QCoh 𝒳) {x y : 𝒳.obj} (φ : x ⟶ y) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj (𝒳.p.map φ).hom.toRingHom).homEquiv
      (F.module x) (F.module y)).symm
        (ModuleCat.semilinearMapAddEquiv (𝒳.p.map φ).hom.toRingHom (F.module x) (F.module y)
          (F.map φ))) :=
  (isIso_extendScalars_iff_existsUnique _ _ _ _).2 (F.cartesian φ)

/-- The definition on a stack in its usual words: modules `M x` over all points `x`, with
restriction maps `r` that respect identities and composition, are a quasi-coherent sheaf exactly if
for every morphism of points, over an algebra map `A → B`, the map `B ⊗[A] M x → M y` that belongs
to `r` is an isomorphism. -/
theorem exists_linearEquiv_iff_isIso (M : ∀ x : 𝒳.obj, ModuleCat.{u} (𝒳.p.obj x))
    (r : ∀ {x y : 𝒳.obj} (φ : x ⟶ y), M x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] M y)
    (hid : ∀ (x : 𝒳.obj) (m : M x), r (𝟙 x) m = m)
    (hcomp : ∀ {x y z : 𝒳.obj} (φ : x ⟶ y) (ψ : y ⟶ z) (m : M x), r (φ ≫ ψ) m = r ψ (r φ m)) :
    (∃ (F : QCoh 𝒳) (e : ∀ x, F.module x ≃ₗ[𝒳.p.obj x] M x),
        ∀ {x y : 𝒳.obj} (φ : x ⟶ y) (m : F.module x), e y (F.map φ m) = r φ (e x m)) ↔
      ∀ {x y : 𝒳.obj} (φ : x ⟶ y),
        IsIso (((ModuleCat.extendRestrictScalarsAdj (𝒳.p.map φ).hom.toRingHom).homEquiv
          (M x) (M y)).symm
            (ModuleCat.semilinearMapAddEquiv (𝒳.p.map φ).hom.toRingHom (M x) (M y) (r φ))) := by
  simp only [isIso_extendScalars_iff_existsUnique]
  refine ⟨fun ⟨F, e, he⟩ x y φ P g => ?_, fun h => ⟨⟨M, r, hid, hcomp, h⟩, fun x => .refl _ _,
    fun φ m => rfl⟩⟩
  obtain ⟨h, hh, hu⟩ := F.cartesian φ P (g.comp (e x).toLinearMap)
  refine ⟨h.comp (e y).symm.toLinearMap, fun m => ?_, fun h' hh' => LinearMap.ext fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := (e x).surjective m
    rw [← he]
    exact (congrArg h ((e y).symm_apply_apply _)).trans (hh m)
  · rw [← hu (h'.comp (e y).toLinearMap) fun m => (congrArg h' (he φ m)).trans (hh' _)]
    simp

open TensorProduct in
/-- A quasi-coherent sheaf is a sheaf for the fpqc topology. Let `φ : x ⟶ y` be a morphism of
points over a faithfully flat algebra map `A → B`, and let `ψ₁` and `ψ₂` be the two morphisms to a
point over `B ⊗[A] B`.  Then the elements of the module over `y` with the same image under `ψ₁` and
`ψ₂` are the images of unique elements of the module over `x`. -/
theorem existsUnique_map_eq (F : QCoh 𝒳) {x y z : 𝒳.obj} (φ : x ⟶ y) {ψ₁ ψ₂ : y ⟶ z}
    (hφ : (𝒳.p.map φ).hom.toRingHom.FaithfullyFlat) (hψ : φ ≫ ψ₁ = φ ≫ ψ₂)
    (hz : IsPushout (𝒳.p.map φ) (𝒳.p.map φ) (𝒳.p.map ψ₁) (𝒳.p.map ψ₂)) {n : F.module y}
    (hn : F.map ψ₁ n = F.map ψ₂ n) : ∃! m : F.module x, F.map φ m = n := by
  let f := (𝒳.p.map φ).hom
  let _ : Algebra (𝒳.p.obj x) (𝒳.p.obj y) := f.toRingHom.toAlgebra
  let _ : Module (𝒳.p.obj x) (F.module y) := Module.compHom _ f.toRingHom
  have : IsScalarTower k (𝒳.p.obj x) (𝒳.p.obj y) := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : IsScalarTower (𝒳.p.obj x) (𝒳.p.obj y) (F.module y) := ⟨fun a b n => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have : Module.FaithfullyFlat (𝒳.p.obj x) (𝒳.p.obj y) := hφ
  let r : F.module x →ₗ[𝒳.p.obj x] F.module y :=
    { toFun := F.map φ
      map_add' := map_add _
      map_smul' := (F.map φ).map_smulₛₗ }
  have hr : Function.Injective r := by
    obtain ⟨h, hh, -⟩ := F.cartesian φ (ModuleCat.of _ (𝒳.p.obj y ⊗[𝒳.p.obj x] F.module x))
      { toFun := fun m => 1 ⊗ₜ m
        map_add' := TensorProduct.tmul_add _
        map_smul' := fun a m => by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
          rfl }
    exact fun m m' e => Module.FaithfullyFlat.tensorProduct_mk_injective (A := 𝒳.p.obj x)
      (B := 𝒳.p.obj y) _ ((hh m).symm.trans ((congrArg h e).trans (hh m')))
  refine existsUnique_of_exists_of_unique ?_ fun m m' h h' => hr (h.trans h'.symm)
  let d := hz.desc (W := CommAlgCat.of k (𝒳.p.obj y ⊗[𝒳.p.obj x] 𝒳.p.obj y))
    (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k))
    (by ext a; exact Algebra.TensorProduct.tmul_one_eq_one_tmul a)
  let act : 𝒳.p.obj y ⊗[𝒳.p.obj x] 𝒳.p.obj y →ₐ[𝒳.p.obj x]
      Module.End (𝒳.p.obj x) (𝒳.p.obj y ⊗[𝒳.p.obj x] F.module y) :=
    Algebra.TensorProduct.lift (Algebra.lsmul _ _ _)
      ((Module.End.lTensorAlgHom _ _ _).comp (Algebra.lsmul _ _ _)) fun b b' =>
        TensorProduct.ext' fun c n => rfl
  have hact (b b' c : 𝒳.p.obj y) (n : F.module y) :
      act (b ⊗ₜ b') (c ⊗ₜ n) = (b * c) ⊗ₜ (b' • n) :=
    LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ _ _ b b') (c ⊗ₜ n)
  let _ : Module (𝒳.p.obj z) (𝒳.p.obj y ⊗[𝒳.p.obj x] F.module y) :=
    Module.compHom _ (act.toRingHom.comp d.hom.toRingHom)
  have h₁ (b : 𝒳.p.obj y) : d.hom ((𝒳.p.map ψ₁).hom b) = b ⊗ₜ 1 :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hz.inl_desc _ _ _)) b
  have h₂ (b : 𝒳.p.obj y) : d.hom ((𝒳.p.map ψ₂).hom b) = 1 ⊗ₜ b :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hz.inr_desc _ _ _)) b
  obtain ⟨θ, hθ, -⟩ := F.cartesian ψ₂ (ModuleCat.of _ (𝒳.p.obj y ⊗[𝒳.p.obj x] F.module y))
    { toFun := fun n => 1 ⊗ₜ n
      map_add' := TensorProduct.tmul_add _
      map_smul' := fun b n => by
        show _ = act (d.hom ((𝒳.p.map ψ₂).hom b)) (1 ⊗ₜ n)
        rw [h₂, hact, one_mul] }
  let q := (LinearMap.range r).mkQ.lTensor (𝒳.p.obj y)
  have hq (b : 𝒳.p.obj y) (t : 𝒳.p.obj y ⊗[𝒳.p.obj x] F.module y) :
      q (act (b ⊗ₜ 1) t) = b • q t := by
    induction t with
    | zero => simp
    | add t t' h h' => rw [map_add, map_add, map_add, h, h', smul_add]
    | tmul c n => rw [hact, one_smul]; rfl
  have key (n : F.module y) : q (θ (F.map ψ₁ n)) = 0 := by
    have hn : n ∈ Submodule.span (𝒳.p.obj y) (Set.range (F.map φ)) := by
      rw [span_range_map]
      trivial
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨m, rfl⟩ := hn
      rw [← F.map_comp, hψ, F.map_comp, hθ]
      exact (congrArg (1 ⊗ₜ ·) ((Submodule.Quotient.mk_eq_zero (LinearMap.range r)).2
        (LinearMap.mem_range_self r m))).trans (TensorProduct.tmul_zero _ _)
    | zero => rw [map_zero, map_zero]; exact map_zero q
    | add n n' _ _ h h' =>
      rw [map_add, map_add]
      exact (map_add q _ _).trans (by rw [h, h', add_zero])
    | smul b n _ h =>
      rw [LinearMap.map_smulₛₗ, LinearMap.map_smul]
      refine (congrArg (fun t => q (act t (θ (F.map ψ₁ n)))) (h₁ b)).trans ?_
      rw [hq, h, smul_zero]
  have h0 := key n
  rw [hn, hθ] at h0
  have h1 : (LinearMap.range r).mkQ n = 0 :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := 𝒳.p.obj x) (B := 𝒳.p.obj y) _
      (h0.trans (TensorProduct.tmul_zero _ _).symm)
  exact (Submodule.Quotient.mk_eq_zero _).1 h1

end General

section Point

variable (k : Type u) [Field k]

/-- The point `Spec k`, as a category of points: the category of commutative `k`-algebras
over itself. -/
abbrev point : BasedCategory.{u, u + 1} (CommAlgCat.{u} k) where
  obj := CommAlgCat.{u} k
  p := { obj := fun R => R, map := fun f => f }

/-- The quotient of the structure sheaf of `Spec k` by the nilpotent functions is not a
quasi-coherent sheaf: there is no quasi-coherent sheaf on `Spec k` with a section that
generates the module over every point and is annihilated exactly by the nilpotent elements. -/
theorem not_exists_section_annihilator_nilpotent :
    ¬ ∃ (F : QCoh (point k)) (s : ∀ R : (point k).obj, F.module R),
        (∀ {R S : (point k).obj} (f : R ⟶ S), F.map f (s R) = s S) ∧
        ∀ R : (point k).obj, (∀ m : F.module R, ∃ r : (point k).p.obj R, r • s R = m) ∧
          ∀ r : (point k).p.obj R, r • s R = 0 ↔ IsNilpotent r := by
  rintro ⟨F, s, hs, h⟩
  have hk : Function.Bijective fun r : (point k).p.obj (CommAlgCat.of k k) =>
      r • s (CommAlgCat.of k k) := by
    refine ⟨fun r r' hr => ?_, fun m => (h _).1 m⟩
    have h1 : (r - r') • s (CommAlgCat.of k k) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 hr
    have h2 : IsNilpotent (r - r' : k) := ((h _).2 _).1 h1
    exact sub_eq_zero.1 h2.eq_zero
  have hb := bijective_smul_map F
    (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k)) : CommAlgCat.of k k ⟶ CommAlgCat.of k (DualNumber k))
    (s _) hk
  rw [hs] at hb
  have h3 : (DualNumber.eps : DualNumber k) • s (CommAlgCat.of k (DualNumber k)) = 0 :=
    ((h (CommAlgCat.of k (DualNumber k))).2 _).2 ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h4 := hb.1 (h3.trans (zero_smul _ _).symm)
  have h5 := congrArg TrivSqZeroExt.snd h4
  rw [DualNumber.snd_eps] at h5
  exact one_ne_zero h5

/-- A restriction map of a quasi-coherent sheaf need not be injective: the structure sheaf of
`Spec k` and the algebra map from the dual numbers to `k` that sends `ε` to zero. -/
theorem exists_map_not_injective :
    ∃ (F : QCoh (point k)) (R S : (point k).obj) (f : R ⟶ S), ¬ Function.Injective (F.map f) := by
  refine ⟨structureSheaf (point k), CommAlgCat.of k (DualNumber k), CommAlgCat.of k k,
    CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k), fun h => ?_⟩
  have h1 : (DualNumber.eps : DualNumber k) = 0 := h (by
    change TrivSqZeroExt.fst (DualNumber.eps : DualNumber k) = TrivSqZeroExt.fst (0 : DualNumber k)
    rw [DualNumber.fst_eps, TrivSqZeroExt.fst_zero])
  have h5 := congrArg TrivSqZeroExt.snd h1
  rw [DualNumber.snd_eps] at h5
  exact one_ne_zero h5

/-- An endomorphism of the structure sheaf of `Spec k` is multiplication by a scalar: two that
agree on the module over `k` are equal. -/
theorem structureSheaf_end_ext (α β : structureSheaf (point k) ⟶ structureSheaf (point k))
    (h : α.1 (CommAlgCat.of k k) = β.1 (CommAlgCat.of k k)) : α = β := by
  refine Subtype.ext (funext fun R => ?_)
  refine (bijective_comp_map (structureSheaf (point k))
    (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R) _).1 ?_
  refine LinearMap.ext fun r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, α.2, β.2, h]

end Point

section Differentials

variable (k : Type u) [Field k]

open scoped Polynomial KaehlerDifferential

/-- The differentials `R ↦ Ω[R⁄k]` are not a quasi-coherent sheaf on `Spec k`: no
quasi-coherent sheaf has the module of differentials of `R` over `k` as its module over every
point `R`.  The differentials of `k` vanish and those of `k[X]` do not, while the module of a
quasi-coherent sheaf over `k[X]` is spanned by the image of its module over `k`. -/
theorem not_exists_linearEquiv_kaehlerDifferential :
    ¬ ∃ F : QCoh (point k), ∀ R : (point k).obj,
        Nonempty (F.module R ≃ₗ[(point k).p.obj R] Ω[(point k).p.obj R⁄k]) := by
  rintro ⟨F, hF⟩
  obtain ⟨e₀⟩ := hF (CommAlgCat.of k k)
  obtain ⟨e₁⟩ := hF (CommAlgCat.of k k[X])
  have h0 : Subsingleton (F.module (CommAlgCat.of k k)) :=
    haveI : Subsingleton Ω[k⁄k] :=
      KaehlerDifferential.subsingleton_of_surjective k k Function.surjective_id
    e₀.toEquiv.subsingleton
  have hspan := span_range_map F
    (CommAlgCat.ofHom (Algebra.ofId k k[X]) : CommAlgCat.of k k ⟶ CommAlgCat.of k k[X])
  have hrange : Set.range (F.map
      (CommAlgCat.ofHom (Algebra.ofId k k[X]) : CommAlgCat.of k k ⟶ CommAlgCat.of k k[X])) ⊆
        {0} := by
    rintro _ ⟨m, rfl⟩
    rw [Subsingleton.elim m 0, map_zero]
    rfl
  have htop : (⊤ : Submodule k[X] (F.module (CommAlgCat.of k k[X]))) = ⊥ := by
    rw [← hspan, eq_bot_iff]
    exact (Submodule.span_mono hrange).trans (by rw [Submodule.span_singleton_eq_bot.2 rfl])
  have h1 : Subsingleton (F.module (CommAlgCat.of k k[X])) :=
    (Submodule.subsingleton_iff k[X]).1 (subsingleton_of_bot_eq_top htop.symm)
  have h2 : Subsingleton k[X] :=
    (e₁.trans (KaehlerDifferential.polynomialEquiv k)).symm.toEquiv.subsingleton
  exact not_subsingleton k[X] h2

end Differentials

section BaseChange

open TensorProduct

variable {A R S T : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
  [Algebra A R] [Algebra A S] [Algebra A T] (V : Type u) [AddCommGroup V] [Module A V]

/-- The map `r ⊗ v ↦ f r ⊗ v` from `R ⊗[A] V` to `S ⊗[A] V`, semilinear along a map
`f : R → S` of `A`-algebras. -/
noncomputable def baseChangeMap (f : R →+* S)
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A S a) : R ⊗[A] V →ₛₗ[f] S ⊗[A] V where
  toFun := LinearMap.rTensor V
    ({ toFun := f
       map_add' := f.map_add
       map_smul' := fun a r => by
        rw [Algebra.smul_def, f.map_mul, hf, RingHom.id_apply, Algebra.smul_def] } : R →ₗ[A] S)
  map_add' := map_add _
  map_smul' r m := by
    induction m using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul r' v =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul']
      change f (r * r') ⊗ₜ[A] v = (f r * f r') ⊗ₜ[A] v
      rw [f.map_mul]
    | add m₁ m₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

theorem baseChangeMap_tmul (f : R →+* S) (hf : ∀ a, f (algebraMap A R a) = algebraMap A S a)
    (r : R) (v : V) : baseChangeMap V f hf (r ⊗ₜ[A] v) = f r ⊗ₜ[A] v :=
  rfl

theorem baseChangeMap_of_forall_eq (f : R →+* R)
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A R a) (h : ∀ r, f r = r) (m : R ⊗[A] V) :
    baseChangeMap V f hf m = m := by
  induction m using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul r v => rw [baseChangeMap_tmul, h]
  | add m₁ m₂ h₁ h₂ => rw [map_add, h₁, h₂]

theorem baseChangeMap_comp (f : R →+* S) (g : S →+* T) (e : R →+* T)
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A S a)
    (hg : ∀ a, g (algebraMap A S a) = algebraMap A T a)
    (he : ∀ a, e (algebraMap A R a) = algebraMap A T a) (h : ∀ r, e r = g (f r))
    (m : R ⊗[A] V) :
    baseChangeMap V e he m = baseChangeMap V g hg (baseChangeMap V f hf m) := by
  induction m using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul r v => rw [baseChangeMap_tmul, baseChangeMap_tmul, baseChangeMap_tmul, h]
  | add m₁ m₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, map_add]

/-- The universal property of the extension of scalars `S ⊗[A] V` of `R ⊗[A] V` along a map
`f : R → S` of `A`-algebras. -/
theorem existsUnique_baseChangeMap (f : R →+* S)
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A S a) (P : Type u) [AddCommGroup P]
    [Module S P] (g : R ⊗[A] V →ₛₗ[f] P) :
    ∃! h : S ⊗[A] V →ₗ[S] P, ∀ m, h (baseChangeMap V f hf m) = g m := by
  let _ : Module A P := Module.compHom P (algebraMap A S)
  have : IsScalarTower A S P := ⟨fun a s p => by
    change (a • s) • p = algebraMap A S a • (s • p)
    rw [Algebra.smul_def, mul_smul]⟩
  let l : V →ₗ[A] P :=
    { toFun := fun v => g (1 ⊗ₜ[A] v)
      map_add' := fun v w => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun a v => by
        have h1 : (1 : R) ⊗ₜ[A] (a • v) = algebraMap A R a • ((1 : R) ⊗ₜ[A] v) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [h1, g.map_smulₛₗ, hf]
        rfl }
  refine ⟨l.liftBaseChange S, fun m => ?_, fun h' hh' => ?_⟩
  · induction m using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul r v =>
      rw [baseChangeMap_tmul, LinearMap.liftBaseChange_tmul]
      change f r • g (1 ⊗ₜ[A] v) = g (r ⊗ₜ[A] v)
      rw [← g.map_smulₛₗ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add m₁ m₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  · refine LinearMap.ext fun m => ?_
    induction m using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul s v =>
      rw [LinearMap.liftBaseChange_tmul]
      have h1 : s ⊗ₜ[A] v = s • ((1 : S) ⊗ₜ[A] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 := hh' ((1 : R) ⊗ₜ[A] v)
      rw [baseChangeMap_tmul, f.map_one] at h2
      rw [h1, h'.map_smul, h2]
      rfl
    | add m₁ m₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

end BaseChange

section Affine

variable {k : Type u} [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The affine scheme `Spec A` of a commutative `k`-algebra `A`, as a category of points: a
point with values in `R` is an algebra map `A → R`, and the points form the category of
commutative `k`-algebras under `A`. -/
abbrev affine : BasedCategory.{u, u + 1} (CommAlgCat.{u} k) where
  obj := Under (CommAlgCat.of k A)
  p :=
    { obj := fun x => x.right
      map := fun {x y : Under (CommAlgCat.of k A)} (f : x ⟶ y) => f.right }

/-- The universal point of `Spec A`: the identity of `A`. -/
abbrev universalPoint : (affine (k := k) A).obj :=
  Under.mk (𝟙 (CommAlgCat.of k A))

/-- Every point of `Spec A` receives a morphism from the universal point. -/
def fromUniversal (x : (affine (k := k) A).obj) : universalPoint A ⟶ x :=
  Under.homMk x.hom

theorem fromUniversal_universalPoint :
    fromUniversal A (universalPoint (k := k) A) = 𝟙 (universalPoint A) :=
  rfl

theorem fromUniversal_comp {x y : (affine (k := k) A).obj} (ψ : x ⟶ y) :
    fromUniversal A x ≫ ψ = fromUniversal A y := by
  ext1
  exact Under.w ψ

/-- The global sections of a quasi-coherent sheaf on `Spec A`: its module over the universal
point, a module over `A`. -/
def globalSections : QCoh (affine (k := k) A) ⥤ ModuleCat.{u} A where
  obj F := F.module (universalPoint A)
  map α := ModuleCat.ofHom (α.1 (universalPoint A))

/-- The global sections of the structure sheaf of `Spec A` are `A`. -/
theorem globalSections_structureSheaf :
    (globalSections A).obj (structureSheaf (affine (k := k) A)) = ModuleCat.of A A :=
  rfl

/-- A morphism of quasi-coherent sheaves on `Spec A` is determined by its map on global
sections. -/
theorem faithful_globalSections : (globalSections (k := k) A).Faithful where
  map_injective {F G} α β h := by
    apply Subtype.ext
    funext x
    have hu : α.1 (universalPoint A) = β.1 (universalPoint A) :=
      congrArg ModuleCat.Hom.hom h
    apply (bijective_comp_map F (fromUniversal A x) (G.module x)).1
    refine LinearMap.ext fun m => ?_
    change α.1 x (F.map (fromUniversal A x) m) = β.1 x (F.map (fromUniversal A x) m)
    rw [α.2, β.2, hu]

/-- Every linear map between the global sections of two quasi-coherent sheaves on `Spec A`
comes from a morphism of sheaves. -/
theorem full_globalSections : (globalSections (k := k) A).Full where
  map_surjective {F G} t := by
    let t' : F.module (universalPoint A) →ₗ[(affine (k := k) A).p.obj (universalPoint A)]
      G.module (universalPoint A) := t.hom
    have hex : ∀ x : (affine (k := k) A).obj,
        ∃ h : F.module x →ₗ[(affine (k := k) A).p.obj x] G.module x,
          ∀ m, h (F.map (fromUniversal A x) m) = G.map (fromUniversal A x) (t' m) := fun x =>
      (F.cartesian (fromUniversal A x) (G.module x)
        ((G.map (fromUniversal A x)).comp t')).exists
    choose α hα using hex
    have hu : α (universalPoint A) = t' := by
      refine LinearMap.ext fun m => ?_
      have h1 := hα (universalPoint A) m
      rw [fromUniversal_universalPoint, F.map_id, G.map_id] at h1
      exact h1
    refine ⟨⟨α, fun {x y} ψ m => ?_⟩, ModuleCat.hom_ext hu⟩
    have key : ((α y).comp (F.map ψ) :
        F.module x →ₛₗ[((affine (k := k) A).p.map ψ).hom.toRingHom] G.module y) =
          (G.map ψ).comp (α x) := by
      refine LinearMap.ext_on (span_range_map F (fromUniversal A x)) ?_
      rintro _ ⟨m', rfl⟩
      change α y (F.map ψ (F.map (fromUniversal A x) m')) =
        G.map ψ (α x (F.map (fromUniversal A x) m'))
      rw [← F.map_comp, hα x m', ← G.map_comp]
      have h2 := hα y m'
      rw [← fromUniversal_comp A ψ] at h2
      exact h2
    exact LinearMap.congr_fun key m

open TensorProduct in
/-- The quasi-coherent sheaf on `Spec A` of an `A`-module `V`: its module over a point
`A → R` is `R ⊗[A] V`, and the restriction along a morphism of points over `f : R → S` is
`r ⊗ v ↦ f r ⊗ v`. -/
noncomputable def ofModule (V : ModuleCat.{u} A) : QCoh (affine (k := k) A) where
  module x :=
    letI : Algebra A x.right := x.hom.hom.toRingHom.toAlgebra
    ModuleCat.of x.right (x.right ⊗[A] V)
  map {x y} φ :=
    letI : Algebra A x.right := x.hom.hom.toRingHom.toAlgebra
    letI : Algebra A y.right := y.hom.hom.toRingHom.toAlgebra
    baseChangeMap V φ.right.hom.toRingHom fun a =>
      congrArg (fun f : CommAlgCat.of k A ⟶ y.right => f.hom a) (Under.w φ)
  map_id x m :=
    letI : Algebra A x.right := x.hom.hom.toRingHom.toAlgebra
    baseChangeMap_of_forall_eq V _ _ (fun _ => rfl) m
  map_comp {x y z} _ _ m :=
    letI : Algebra A x.right := x.hom.hom.toRingHom.toAlgebra
    letI : Algebra A y.right := y.hom.hom.toRingHom.toAlgebra
    letI : Algebra A z.right := z.hom.hom.toRingHom.toAlgebra
    baseChangeMap_comp V _ _ _ _ _ _ (fun _ => rfl) m
  cartesian {x y} _ P g :=
    letI : Algebra A x.right := x.hom.hom.toRingHom.toAlgebra
    letI : Algebra A y.right := y.hom.hom.toRingHom.toAlgebra
    existsUnique_baseChangeMap V _ _ P g

open TensorProduct in
/-- The restriction maps of the sheaf of a module: along a morphism of points over
`f : R → S` the element `r ⊗ v` of `R ⊗[A] V` goes to `f r ⊗ v`. -/
theorem ofModule_map_tmul (V : ModuleCat.{u} A) {x y : (affine (k := k) A).obj} (φ : x ⟶ y)
    (r : x.right) (v : V) :
    letI : Algebra A x.right := x.hom.hom.toRingHom.toAlgebra
    letI : Algebra A y.right := y.hom.hom.toRingHom.toAlgebra
    (ofModule A V).map φ (r ⊗ₜ[A] v) = (φ.right.hom r ⊗ₜ[A] v : y.right ⊗[A] V) :=
  rfl

/-- The global sections of the sheaf of an `A`-module `V` are `V`. -/
theorem nonempty_globalSections_ofModule_iso (V : ModuleCat.{u} A) :
    Nonempty ((globalSections (k := k) A).obj (ofModule A V) ≅ V) :=
  ⟨(TensorProduct.lid A V).toModuleIso⟩

/-- Every `A`-module is the module of global sections of a quasi-coherent sheaf on
`Spec A`. -/
theorem essSurj_globalSections : (globalSections (k := k) A).EssSurj :=
  ⟨fun V => ⟨ofModule A V, nonempty_globalSections_ofModule_iso A V⟩⟩

/-- The quasi-coherent sheaves on `Spec A` are the `A`-modules: taking global sections is an
equivalence of categories. -/
theorem isEquivalence_globalSections : (globalSections (k := k) A).IsEquivalence where
  faithful := faithful_globalSections A
  full := full_globalSections A
  essSurj := essSurj_globalSections A

/-- Over a nontrivial algebra, a quasi-coherent sheaf on `Spec A` need not have a finitely
generated module of global sections: the sheaf of the free module on countably many generators
does not. -/
theorem exists_not_finite_globalSections [Nontrivial A] :
    ∃ F : QCoh (affine (k := k) A), ¬ Module.Finite A ((globalSections (k := k) A).obj F) := by
  obtain ⟨e⟩ := nonempty_globalSections_ofModule_iso (k := k) A (ModuleCat.of A (ℕ →₀ A))
  refine ⟨ofModule A (ModuleCat.of A (ℕ →₀ A)), fun h => ?_⟩
  have h' : Module.Finite A (ℕ →₀ A) := Module.Finite.equiv e.toLinearEquiv
  rcases Module.finite_finsupp_self_iff.1 h' with h'' | h''
  · exact not_subsingleton A h''
  · exact not_finite ℕ

end Affine

section Automorphisms

variable (k : Type u) [CommRing k] (Γ : Type u) [Group Γ]

/-- A point with values in `k` with automorphisms, as a category of points: one object over
`k`, whose automorphisms are the elements of the group `Γ`, all over the identity of `k`. -/
abbrev pointWithAut : BasedCategory.{u, 0} (CommAlgCat.{u} k) where
  obj := SingleObj Γ
  p := { obj := fun _ => CommAlgCat.of k k, map := fun _ => 𝟙 _ }

variable {k Γ}

/-- The quasi-coherent sheaf on a point with automorphism group `Γ` given by a representation
`ρ` of `Γ` on a `k`-module `V`: the module over the point is `V`, and the restriction along
the automorphism `g` is `ρ g`. -/
def ofRepresentation (V : ModuleCat.{u} k) (ρ : Γ →* Module.End k V) :
    QCoh (pointWithAut k Γ) where
  module _ := V
  map {_ _} (g : Γ) :=
    { toFun := ρ g
      map_add' := (ρ g).map_add
      map_smul' := (ρ g).map_smul }
  map_id _ m := by
    change ρ 1 m = m
    rw [map_one]
    rfl
  map_comp (φ ψ : Γ) m := by
    change ρ (ψ * φ) m = ρ ψ (ρ φ m)
    rw [map_mul]
    rfl
  cartesian (φ : Γ) P g := by
    have h1 : ∀ v : V, ρ φ⁻¹ (ρ φ v) = v := fun v => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have h2 : ∀ v : V, ρ φ (ρ φ⁻¹ v) = v := fun v => by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    refine ⟨{ toFun := fun v => g (ρ φ⁻¹ v)
              map_add' := fun v w => by rw [map_add, map_add]
              map_smul' := fun c v => by
                rw [map_smul, g.map_smulₛₗ]
                rfl }, fun m => congrArg g (h1 m), fun h hh => LinearMap.ext fun v => ?_⟩
    exact (congrArg h (h2 v)).symm.trans (hh (ρ φ⁻¹ v))

/-- The restriction maps of the sheaf of a representation are the operators of the
representation. -/
theorem ofRepresentation_map (V : ModuleCat.{u} k) (ρ : Γ →* Module.End k V) (g : Γ) (v : V) :
    (ofRepresentation V ρ).map (x := SingleObj.star Γ) (y := SingleObj.star Γ) g v = ρ g v :=
  rfl

/-- Every quasi-coherent sheaf on a point with automorphism group `Γ` is the sheaf of a
representation of `Γ`: its restriction maps along the automorphisms are linear and form a
representation on the module over the point. -/
theorem exists_representation (F : QCoh (pointWithAut k Γ)) :
    ∃ ρ : Γ →* Module.End k (F.module (SingleObj.star Γ)), ∀ (g : Γ)
      (m : F.module (SingleObj.star Γ)),
        F.map (x := SingleObj.star Γ) (y := SingleObj.star Γ) g m = ρ g m := by
  refine ⟨{ toFun := fun g =>
              { toFun := F.map (x := SingleObj.star Γ) (y := SingleObj.star Γ) g
                map_add' := map_add _
                map_smul' := fun c m =>
                  (F.map (x := SingleObj.star Γ) (y := SingleObj.star Γ) g).map_smulₛₗ c m }
            map_one' := LinearMap.ext fun m => F.map_id (SingleObj.star Γ) m
            map_mul' := fun g h => LinearMap.ext fun m =>
              F.map_comp (x := SingleObj.star Γ) (y := SingleObj.star Γ)
                (z := SingleObj.star Γ) h g m }, fun _ _ => rfl⟩

/-- The restriction map of a quasi-coherent sheaf along a morphism of points is not determined
by the algebra map under it: on the rational point with two automorphisms, the sheaf of the
sign representation on `ℚ` restricts by `-1` along the automorphism other than the identity,
which lies over the identity of `ℚ`. -/
theorem exists_map_ne_self :
    ∃ (F : QCoh (pointWithAut ℚ ℤˣ)) (g : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ)
      (m : F.module (SingleObj.star ℤˣ)),
        (pointWithAut ℚ ℤˣ).p.map g = 𝟙 _ ∧ F.map g m ≠ m := by
  refine ⟨ofRepresentation (ModuleCat.of ℚ ℚ)
    (((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp (Int.castRingHom ℚ).toMonoidHom).comp
      (Units.coeHom ℤ)), (-1 : ℤˣ), (1 : ℚ), rfl, fun h => ?_⟩
  have h1 : ((-1 : ℤˣ) : ℤ) = -1 := rfl
  have h2 : (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = 1 := h
  rw [h1] at h2
  norm_num at h2

end Automorphisms

section Stack

variable (k H Γ : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Group Γ]

/-- On the classifying stack of an affine group scheme, which is the quotient stack
`[Hom(Γ, G) / G]` for the group `Γ` with one element, the quasi-coherent sheaves are the
representations of the group scheme. -/
theorem nonempty_equivalence_comod [Subsingleton Γ] :
    Nonempty ((Published5.HomQuotientStack k H Γ).QCoh ≌ Comod.{u, u, u} k H) :=
  have := Published5.EquivariantModule.isEquivalence_forget k H Γ
  ⟨Published5.EquivariantModule.equivalenceQCoh.symm.trans
    (Published5.EquivariantModule.forget k H Γ).asEquivalence⟩

end Stack

end CategoryTheory.BasedCategory.QCoh
