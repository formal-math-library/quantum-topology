import Canon.Lemmas.ComplementaryLemmas.FlatCohomology.FirstDerived
import Mathlib.Algebra.Homology.Refinements

/-!
# Exactness of the first right derived functor

Let `F` be a left exact functor and `0 → A → B → C → 0` an exact sequence.

* `epi_map_of_isZero_rightDerived_one`: if `R¹F(A) = 0`, then `F(B) → F(C)` is an epimorphism.
* `epi_rightDerived_one_map`: if `R¹F(C) = 0`, then `R¹F(A) → R¹F(B)` is an epimorphism.
-/

open CategoryTheory Limits

namespace ComplementaryLemmas

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive]

/-- If `R¹F` vanishes on `X`, then `F` of an injective resolution of `X` is exact in degree `1`. -/
theorem exists_comp_eq_of_isZero_rightDerived_one {X : C} (I : InjectiveResolution X)
    (h : IsZero ((F.rightDerived 1).obj X)) {T : D} (y : T ⟶ F.obj (I.cocomplex.X 1))
    (hy : y ≫ F.map (I.cocomplex.d 1 2) = 0) : ∃ (T' : D) (π : T' ⟶ T) (_ : Epi π)
      (x : T' ⟶ F.obj (I.cocomplex.X 0)), π ≫ y = x ≫ F.map (I.cocomplex.d 0 1) :=
  (HomologicalComplex.exactAt_iff_exact_up_to_refinements
    ((F.mapHomologicalComplex _).obj I.cocomplex) 0 1 2 (by simp) (by simp)).1
      ((ShortComplex.exact_iff_isZero_homology _).2 (h.of_iso (I.isoRightDerivedObj F 1).symm)) y hy

variable [PreservesFiniteLimits F] {S : ShortComplex C} (hS : S.ShortExact)

include hS

/-- Let `0 → A → B → C → 0` be exact. If `R¹F` vanishes on `A`, then `F(B) → F(C)` is an
epimorphism. -/
theorem epi_map_of_isZero_rightDerived_one (h : IsZero ((F.rightDerived 1).obj S.X₁)) :
    Epi (F.map S.g) := by
  have := hS.mono_f
  have := hS.epi_g
  let I := injectiveResolution S.X₁
  let ι : S.X₁ ⟶ I.cocomplex.X 0 := I.ι.f 0
  have hmono : Mono ι := inferInstanceAs (Mono (I.ι.f 0))
  have hw : ι ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
  have hι : (ShortComplex.mk ι (I.cocomplex.d 0 1) hw).Exact := I.exact₀
  let φ : S.X₂ ⟶ I.cocomplex.X 0 := Injective.factorThru ι S.f
  have hφ : S.f ≫ φ = ι := Injective.comp_factorThru _ _
  let ψ : S.X₃ ⟶ I.cocomplex.X 1 := hS.exact.desc (φ ≫ I.cocomplex.d 0 1) (by
    rw [reassoc_of% hφ, hw])
  have hψ : S.g ≫ ψ = φ ≫ I.cocomplex.d 0 1 := hS.exact.g_desc _ _
  have hψd : ψ ≫ I.cocomplex.d 1 2 = 0 := by
    rw [← cancel_epi S.g, reassoc_of% hψ, HomologicalComplex.d_comp_d, comp_zero, comp_zero]
  have hsq := (isPullback_of_shortExact hS hι hφ hψ).map F
  rw [epi_iff_surjective_up_to_refinements]
  intro T y
  obtain ⟨T', π, hπ, x, hx⟩ := exists_comp_eq_of_isZero_rightDerived_one F I h (y ≫ F.map ψ) (by
    rw [Category.assoc, ← F.map_comp, hψd, F.map_zero, comp_zero])
  exact ⟨T', π, hπ, hsq.lift (π ≫ y) x (by rw [Category.assoc, hx]), (hsq.lift_fst _ _ _).symm⟩

omit [HasInjectiveResolutions C] in
/-- Let `0 → A → B → C → 0` and `0 → B → J₀ → J₁ → J₂` be exact. Then `J₀ / A` is an extension of
the kernel of `J₁ → J₂` by `C`. -/
theorem exists_shortExact_cokernel {J₀ J₁ J₂ : C} {κ : S.X₂ ⟶ J₀} [Mono κ] {d : J₀ ⟶ J₁}
    {d' : J₁ ⟶ J₂} {w : κ ≫ d = 0} (h : (ShortComplex.mk κ d w).Exact) {w' : d ≫ d' = 0}
    (h' : (ShortComplex.mk d d' w').Exact) {i : S.X₁ ⟶ J₀} (hi : S.f ≫ κ = i) :
    ∃ (r : S.X₃ ⟶ cokernel i) (q : cokernel i ⟶ kernel d') (hrq : r ≫ q = 0),
      (ShortComplex.mk r q hrq).ShortExact ∧ cokernel.π i ≫ q ≫ kernel.ι d' = d := by
  have := hS.mono_f
  have := hS.epi_g
  have : Mono i := hi ▸ mono_comp _ _
  let r : S.X₃ ⟶ cokernel i := hS.exact.desc (κ ≫ cokernel.π i) (by
    rw [reassoc_of% hi, cokernel.condition])
  have hr : S.g ≫ r = κ ≫ cokernel.π i := hS.exact.g_desc _ _
  let q : cokernel i ⟶ kernel d' := cokernel.desc i (kernel.lift _ d w') (by
    rw [← cancel_mono (kernel.ι d'), Category.assoc, kernel.lift_ι, ← hi, Category.assoc, w,
      comp_zero, zero_comp])
  have hq : cokernel.π i ≫ q ≫ kernel.ι d' = d := by
    rw [cokernel.π_desc_assoc, kernel.lift_ι]
  have hrq : r ≫ q = 0 := by
    rw [← cancel_epi S.g, ← cancel_mono (kernel.ι d')]
    simp only [Category.assoc, reassoc_of% hr, hq, w, comp_zero, zero_comp]
  have hmono : Mono r := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} z hz => ?_
    obtain ⟨T', π, hπ, z', hz'⟩ := surjective_up_to_refinements_of_epi S.g z
    have h1 : (z' ≫ κ) ≫ cokernel.π i = 0 := by
      rw [Category.assoc, ← hr, ← reassoc_of% hz', hz, comp_zero]
    have h2 := (ShortComplex.exact_cokernel i).lift_f _ h1
    rw [← cancel_epi π, hz', comp_zero, ← (cancel_mono κ).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hi).trans h2)), Category.assoc, S.zero, comp_zero]
  have hepi : Epi q := by
    refine (epi_iff_surjective_up_to_refinements _).2 fun T y => ?_
    obtain ⟨T', π, hπ, x, hx⟩ := h'.exact_up_to_refinements (y ≫ kernel.ι d') (by simp)
    refine ⟨T', π, hπ, x ≫ cokernel.π i, ?_⟩
    rw [← cancel_mono (kernel.ι d'), Category.assoc, Category.assoc, Category.assoc, hq]
    exact hx
  refine ⟨r, q, hrq, ⟨(ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T z hz => ?_⟩, hq⟩
  obtain ⟨T', π, hπ, z', hz'⟩ := surjective_up_to_refinements_of_epi (cokernel.π i) z
  have h1 : z' ≫ d = 0 := by
    rw [← hq, ← reassoc_of% hz', reassoc_of% (show z ≫ q = 0 from hz), zero_comp, comp_zero]
  refine ⟨T', π, hπ, h.lift z' h1 ≫ S.g, ?_⟩
  rw [hz', Category.assoc]
  change _ = _ ≫ S.g ≫ r
  rw [hr, reassoc_of% (h.lift_f z' h1)]

/-- Let `0 → A → B → C → 0` be exact. If `R¹F` vanishes on `C`, then `R¹F(A) → R¹F(B)` is an
epimorphism. -/
theorem epi_rightDerived_one_map (h : IsZero ((F.rightDerived 1).obj S.X₃)) :
    Epi ((F.rightDerived 1).map S.f) := by
  have := hS.mono_f
  have := hS.epi_g
  let I := injectiveResolution S.X₁
  let J := injectiveResolution S.X₂
  let ι : S.X₁ ⟶ I.cocomplex.X 0 := I.ι.f 0
  let κ : S.X₂ ⟶ J.cocomplex.X 0 := J.ι.f 0
  have hκ : Mono κ := inferInstanceAs (Mono (J.ι.f 0))
  let a : I.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc S.f J I
  have ha : ι ≫ a.f 0 = S.f ≫ κ := InjectiveResolution.desc_commutes_zero _ _ _
  have hι : ι ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
  have hκd : κ ≫ J.cocomplex.d 0 1 = 0 := J.ι_f_zero_comp_complex_d
  obtain ⟨i, hi⟩ : ∃ i, S.f ≫ κ = i := ⟨_, rfl⟩
  obtain ⟨r, q, hrq, hT, hd⟩ :=
    exists_shortExact_cokernel hS (w := hκd) J.exact₀ (J.exact_succ 0) hi
  have hepi := epi_map_of_isZero_rightDerived_one F hT h
  -- A map `b : J⁰ → I⁰` under `A`.
  have : Mono i := hi ▸ mono_comp _ _
  let b : J.cocomplex.X 0 ⟶ I.cocomplex.X 0 := Injective.factorThru ι i
  have hb : i ≫ b = ι := Injective.comp_factorThru _ _
  let b' : cokernel i ⟶ I.cocomplex.X 1 := cokernel.desc _ (b ≫ I.cocomplex.d 0 1) (by
    rw [reassoc_of% hb, hι])
  have hb' : cokernel.π i ≫ b' = b ≫ I.cocomplex.d 0 1 := cokernel.π_desc _ _ _
  let c : cokernel i ⟶ J.cocomplex.X 0 := cokernel.desc _ (𝟙 _ - b ≫ a.f 0) (by
    rw [Preadditive.comp_sub, reassoc_of% hb, ha, hi, Category.comp_id, sub_self])
  have hc : cokernel.π i ≫ c = 𝟙 _ - b ≫ a.f 0 := cokernel.π_desc _ _ _
  have hq : q ≫ kernel.ι _ = b' ≫ a.f 1 + c ≫ J.cocomplex.d 0 1 := by
    rw [← cancel_epi (cokernel.π i), Preadditive.comp_add, reassoc_of% hb', reassoc_of% hc]
    simp [hd]
  have hb'd : b' ≫ I.cocomplex.d 1 2 = 0 := by
    rw [← cancel_epi (cokernel.π i), reassoc_of% hb', I.cocomplex.d_comp_d, comp_zero, comp_zero]
  have key {T : D} (y : T ⟶ F.obj (J.cocomplex.X 1)) (hy : y ≫ F.map (J.cocomplex.d 1 2) = 0) :
      ∃ (T' : D) (π : T' ⟶ T) (_ : Epi π) (x : T' ⟶ F.obj (I.cocomplex.X 1))
        (_ : x ≫ F.map (I.cocomplex.d 1 2) = 0) (z : T' ⟶ F.obj (J.cocomplex.X 0)),
          π ≫ y = x ≫ F.map (a.f 1) + z ≫ F.map (J.cocomplex.d 0 1) := by
    obtain ⟨T', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi (F.map q)
      (kernel.lift _ y hy ≫ (PreservesKernel.iso F (J.cocomplex.d 1 2)).inv)
    refine ⟨T', π, hπ, x ≫ F.map b', ?_, x ≫ F.map c, ?_⟩
    · rw [Category.assoc, ← F.map_comp, hb'd, F.map_zero, comp_zero]
    · have h1 := hx =≫ F.map (kernel.ι (J.cocomplex.d 1 2))
      simp only [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι, ← F.map_comp, hq] at h1
      rw [h1, F.map_add, Preadditive.comp_add, F.map_comp, F.map_comp, Category.assoc,
        Category.assoc]
  have hepi' : Epi ((F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ 1).map a) :=
    (HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ 0 1 2 (by simp) (by simp)).2
      fun _ y hy => key y hy
  have h2 : (F.rightDerived 1).map S.f = (I.isoRightDerivedObj F 1).hom ≫
      (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ 1).map a ≫
        (J.isoRightDerivedObj F 1).inv := by
    rw [← Category.assoc, ← InjectiveResolution.isoRightDerivedObj_hom_naturality S.f I J a ha F 1,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h2]
  infer_instance

end ComplementaryLemmas
