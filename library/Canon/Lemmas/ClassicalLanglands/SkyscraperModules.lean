import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Skyscraper sheaves of modules with value a local ring

For a point `x` of a scheme, the skyscraper module with value the local ring at `x`, and the
evaluation map to it from the structure sheaf, which is an epimorphism if `x` is closed. Also,
vanishing of the first right derived functor on a kernel makes a left exact functor keep an
epimorphism surjective.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X)

/-- The abelian groups of the skyscraper module at `x` with value the local ring at `x`. -/
noncomputable def skyscraperAb : X.Opensᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (PLift (x ∈ U.unop) → X.presheaf.stalk x)
  map i := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun s h ↦ s ⟨i.unop.le h.down⟩) fun _ _ ↦ rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable instance skyscraperModule (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((skyscraperAb x).obj U) where
  smul a s h := X.presheaf.germ U.unop x h.down a * s h
  one_smul s := funext fun h ↦ by
    show X.presheaf.germ U.unop x h.down (1 : Γ(X, U.unop)) * s h = s h
    simp
  mul_smul a b s := funext fun h ↦ by
    exact (congrArg (· * s h) (map_mul (X.presheaf.germ U.unop x h.down).hom a b)).trans
      (mul_assoc _ _ _)
  smul_zero a := funext fun h ↦ mul_zero _
  smul_add a s t := funext fun h ↦ mul_add _ _ _
  add_smul a b s := funext fun h ↦ by
    exact (congrArg (· * s h) (map_add (X.presheaf.germ U.unop x h.down).hom a b)).trans
      (add_mul _ _ _)
  zero_smul s := funext fun h ↦ by
    show X.presheaf.germ U.unop x h.down (0 : Γ(X, U.unop)) * s h = 0
    simp

/-- The skyscraper module at `x` with value the local ring at `x`. -/
noncomputable def skyscraper : X.Modules where
  val := PresheafOfModules.ofPresheaf (skyscraperAb x) fun U V i a s ↦ funext fun h ↦ by
    show X.presheaf.germ U.unop x _ a * s _ =
      X.presheaf.germ V.unop x h.down (X.presheaf.map i a) * s _
    exact congrArg (· * _)
      (TopCat.Presheaf.germ_res_apply' X.presheaf i x h.down (show Γ(X, U.unop) from a)).symm
  isSheaf := by
    change TopCat.Presheaf.IsSheaf (C := Ab.{u}) (skyscraperAb x)
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    refine ⟨fun h ↦ sf (Opens.mem_iSup.1 h.down).choose ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩,
      fun i ↦ funext fun h ↦ ?_, fun t ht ↦ funext fun h ↦ ?_⟩
    · have hm : x ∈ iSup U := Opens.mem_iSup.2 ⟨i, h.down⟩
      exact congr_fun (hsf (Opens.mem_iSup.1 hm).choose i)
        ⟨⟨(Opens.mem_iSup.1 hm).choose_spec, h.down⟩⟩
    · exact congr_fun (ht (Opens.mem_iSup.1 h.down).choose) ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩

/-- The evaluation of a function at `x` in the skyscraper module. -/
noncomputable def toSkyscraper :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ skyscraper x where
  val := PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun (a : Γ(X, U.unop)) h ↦ X.presheaf.germ U.unop x h.down a)
          fun a b ↦ funext fun h ↦ map_add _ _ _)
      naturality := fun U V i ↦ by
        ext (a : Γ(X, U.unop))
        exact funext fun h ↦ TopCat.Presheaf.germ_res_apply' X.presheaf i x h.down a }
    fun U a b ↦ funext fun h ↦ map_mul (X.presheaf.germ U.unop x h.down).hom a b

/-- For a closed point, the evaluation map to the skyscraper module is an epimorphism. -/
theorem epi_toSkyscraper (hx : IsClosed ({x} : Set X)) : Epi (toSkyscraper x) := by
  have : (toAbSheaf (X := X)).Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
  suffices h : Epi (toAbSheaf.map (toSkyscraper x)) from toAbSheaf.epi_of_epi_map h
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).1 ?_
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U (t : PLift (x ∈ U) → X.presheaf.stalk x) y hy
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨V, hV, a, ha⟩ := X.presheaf.exists_germ_eq (t ⟨hy⟩)
    refine ⟨U ⊓ V, inf_le_left, ⟨X.presheaf.map (homOfLE inf_le_right).op a, ?_⟩, hy, hV⟩
    funext h
    exact (TopCat.Presheaf.germ_res_apply' X.presheaf _ _ _ _).trans ha
  · refine ⟨U ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩, inf_le_left, ⟨0, ?_⟩, hy, hyx⟩
    funext h
    exact absurd rfl h.down.2

section

variable {C : Type*} [Category C] [Abelian C] [EnoughInjectives C]

/-- If the first right derived functor of a left exact functor vanishes on the kernel of an
epimorphism, the functor maps it to a surjection. -/
theorem surjective_map_of_isZero_rightDerived_one {R : Type u} [Ring R]
    (G : C ⥤ ModuleCat.{u} R) [G.Additive] [PreservesFiniteLimits G] {M N : C} (p : M ⟶ N) [Epi p]
    (h : IsZero ((G.rightDerived 1).obj (kernel p))) : Function.Surjective (G.map p) := by
  let I := injectiveResolution (kernel p)
  let ι₀ : kernel p ⟶ I.cocomplex.X 0 := I.ι.f 0
  have : Mono ι₀ := inferInstanceAs (Mono (I.ι.f 0))
  let g : M ⟶ I.cocomplex.X 0 := Injective.factorThru ι₀ (kernel.ι p)
  have hg : kernel.ι p ≫ g = ι₀ := Injective.comp_factorThru _ _
  let K : ShortComplex C := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hK : K.Exact := K.exact_of_f_is_kernel (kernelIsKernel p)
  have hk : kernel.ι p ≫ (g ≫ I.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, hg]
    exact I.ι_f_zero_comp_complex_d
  obtain ⟨c, hc⟩ : ∃ c : N ⟶ I.cocomplex.X 1, p ≫ c = g ≫ I.cocomplex.d 0 1 :=
    have : Epi K.g := ‹Epi p›
    ⟨hK.desc _ hk, hK.g_desc _ hk⟩
  have hc2 : c ≫ I.cocomplex.d 1 2 = 0 := by
    rw [← cancel_epi p, ← Category.assoc, hc]
    simp
  let S := ShortComplex.mk (biprod.lift g p) (biprod.desc (I.cocomplex.d 0 1) (-c))
    (by simp [hc])
  have hm : Mono S.f := Preadditive.mono_of_cancel_zero _ fun {T} t ht ↦ by
    have h1 : t ≫ g = 0 := by simpa [S] using ht =≫ biprod.fst
    have h2 : t ≫ p = 0 := by simpa [S] using ht =≫ biprod.snd
    have h3 : kernel.lift p t h2 ≫ ι₀ = 0 := by
      rw [← hg, kernel.lift_ι_assoc, h1]
    rw [← kernel.lift_ι p t h2, zero_of_comp_mono ι₀ h3, zero_comp]
  have hS : S.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T y hy
    obtain ⟨T', π, hπ, a, ha⟩ := surjective_up_to_refinements_of_epi p (y ≫ biprod.snd)
    have hy' : (y ≫ biprod.fst) ≫ I.cocomplex.d 0 1 = (y ≫ biprod.snd) ≫ c := by
      simpa [S, biprod.desc_eq, sub_eq_zero, ← sub_eq_add_neg] using hy
    have h0 : (π ≫ y ≫ biprod.fst - a ≫ g) ≫ I.cocomplex.d 0 1 = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hy', Category.assoc a g, ← hc,
        ← Category.assoc a p, ← ha]
      simp
    obtain ⟨T'', π', hπ', b, hb⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).1 I.exact₀ _ h0
    change T'' ⟶ kernel p at b
    refine ⟨T'', π' ≫ π, inferInstance, π' ≫ a + b ≫ kernel.ι p, ?_⟩
    have hb' : π' ≫ π ≫ y ≫ biprod.fst = π' ≫ a ≫ g + b ≫ ι₀ := by
      rw [← sub_eq_iff_eq_add', ← Preadditive.comp_sub]
      exact hb
    apply biprod.hom_ext
    · simpa [S, hg] using hb'
    · simp [S, ← ha]
  have hGS := hS.map_of_mono_of_preservesKernel G hm inferInstance
  have hGI : IsZero (((G.mapHomologicalComplex _).obj I.cocomplex).homology 1) :=
    h.of_iso (I.isoRightDerivedObj G 1).symm
  have hex : (((G.mapHomologicalComplex _).obj I.cocomplex).sc' 0 1 2).Exact := by
    rw [← HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact hGI
  intro m
  obtain ⟨(i : G.obj (I.cocomplex.X 0)), hi⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (G.map c m) (by
    change G.map (I.cocomplex.d 1 2) (G.map c m) = 0
    rw [← ConcreteCategory.comp_apply, ← G.map_comp, hc2, G.map_zero]
    rfl)
  let v : G.obj (I.cocomplex.X 0 ⊞ N) := G.map biprod.inl i + G.map biprod.inr m
  have hi' : G.map (I.cocomplex.d 0 1) i = G.map c m := hi
  have hv : G.map (biprod.desc (I.cocomplex.d 0 1) (-c)) v = 0 := by
    simp only [v, map_add]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp,
      ← G.map_comp, biprod.inl_desc, biprod.inr_desc, G.map_neg, hi']
    exact add_neg_cancel _
  obtain ⟨(a : G.obj M), (ha : G.map (biprod.lift g p) a = v)⟩ :=
    (ShortComplex.moduleCat_exact_iff _).1 hGS v hv
  refine ⟨a, ?_⟩
  have h2 : G.map biprod.snd (G.map (biprod.lift g p) a) = G.map biprod.snd v :=
    congrArg (G.map biprod.snd) ha
  simp only [v, map_add] at h2
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← G.map_comp, ← G.map_comp, ← G.map_comp] at h2
  simpa using h2

end

end AlgebraicGeometry.Scheme.Modules
