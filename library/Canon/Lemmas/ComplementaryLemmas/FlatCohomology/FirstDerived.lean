import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Sections that do not lift give classes in degree one

Let `0 → N → M → Q → 0` be an exact sequence of abelian sheaves. If a section of `Q` over `U`
does not lift to `M`, then the first right derived functor of the sections of `N` over `U` is not
zero.
-/

open CategoryTheory Limits

universe w v u

namespace ComplementaryLemmas

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A] {S : ShortComplex A} {I₀ I₁ : A}
  {ι : S.X₁ ⟶ I₀} {d : I₀ ⟶ I₁} {w : ι ≫ d = 0}

/-- Let `0 → N → M → Q → 0` and `0 → N → I₀ → I₁` be exact. A map `M → I₀` under `N` makes `M`
the fibre product of `Q` and `I₀` over `I₁`. -/
theorem isPullback_of_shortExact (hS : S.ShortExact) [Mono ι]
    (hι : (ShortComplex.mk ι d w).Exact) {φ : S.X₂ ⟶ I₀} (hφ : S.f ≫ φ = ι) {ψ : S.X₃ ⟶ I₁}
    (hψ : S.g ≫ ψ = φ ≫ d) : IsPullback S.g φ ψ d := by
  have := hS.mono_f
  have := hS.epi_g
  have hmono : Mono (pullback.lift (f := ψ) (g := d) S.g φ hψ) := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} z hz => ?_
    have hg : z ≫ S.g = 0 := by
      rw [← pullback.lift_fst (f := ψ) (g := d) S.g φ hψ, reassoc_of% hz, zero_comp]
    have hl : z ≫ φ = 0 := by
      rw [← pullback.lift_snd (f := ψ) (g := d) S.g φ hψ, reassoc_of% hz, zero_comp]
    rw [← hS.exact.lift_f z hg] at hl ⊢
    rw [Category.assoc, hφ] at hl
    rw [zero_of_comp_mono ι hl, zero_comp]
  have hepi : Epi (pullback.lift (f := ψ) (g := d) S.g φ hψ) := by
    refine (epi_iff_surjective_up_to_refinements _).2 fun T y => ?_
    obtain ⟨T', π, hπ, m, hm⟩ :=
      surjective_up_to_refinements_of_epi S.g (y ≫ pullback.fst ψ d)
    have h0 : (m ≫ φ - π ≫ y ≫ pullback.snd ψ d) ≫ d = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← hψ, ← Category.assoc m, ← hm]
      simp only [Category.assoc, pullback.condition, sub_self]
    refine ⟨T', π, hπ, m - hι.lift _ h0 ≫ S.f, ?_⟩
    have h1 : hι.lift _ h0 ≫ ι = _ := hι.lift_f _ h0
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, Preadditive.sub_comp, S.zero, comp_zero,
        sub_zero, hm]
    · simp only [Category.assoc, pullback.lift_snd, Preadditive.sub_comp, hφ, h1, sub_sub_cancel]
  have := isIso_of_mono_of_epi (pullback.lift (f := ψ) (g := d) S.g φ hψ)
  exact IsPullback.of_iso_pullback ⟨hψ⟩ (asIso (pullback.lift (f := ψ) (g := d) S.g φ hψ))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Abelian

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- A sequence `0 → N → M → Q → 0` of abelian sheaves is exact if `0 → N(U) → M(U) → Q(U)` is exact
for every `U` and sections of `Q` come locally from sections of `M`. -/
theorem shortExact_of_sections [HasSheafify J AddCommGrpCat.{w}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hinj : ∀ U, Function.Injective (S.f.hom.app U))
    (hex : ∀ U x, S.g.hom.app U x = 0 → ∃ y, S.f.hom.app U y = x)
    [Sheaf.IsLocallySurjective S.g] : S.ShortExact where
  mono_f := Preadditive.mono_of_cancel_zero _ fun {T} z hz => by
    ext U t
    refine hinj U ?_
    rw [← ConcreteCategory.comp_apply]
    exact (ConcreteCategory.congr_hom (congr_app ((sheafToPresheaf J _).congr_map hz) U) t).trans
      (map_zero _).symm
  epi_g := Sheaf.epi_of_isLocallySurjective _
  exact := by
    refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T k hk => ?_
    have hl (U : Cᵒᵖ) (t : T.obj.obj U) : ∃ y, S.f.hom.app U y = k.hom.app U t := hex U _
      (ConcreteCategory.congr_hom (congr_app ((sheafToPresheaf J _).congr_map hk) U) t)
    choose l hl using hl
    refine ⟨T, 𝟙 T, inferInstance, ⟨{
      app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (l U) fun a b => hinj U (by
        simp only [hl, map_add]))
      naturality U V f := ?_ }⟩, ?_⟩
    · ext t
      refine hinj V ?_
      have h1 := ConcreteCategory.congr_hom (k.hom.naturality f) t
      have h2 := ConcreteCategory.congr_hom (S.f.hom.naturality f) (l U t)
      simp only [ConcreteCategory.comp_apply] at h1 h2
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, AddMonoidHom.mk'_apply]
      rw [hl, h1, h2, hl]
    · ext U t
      exact (hl U t).symm

variable [HasSheafify J AddCommGrpCat.{w}] [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]

/-- Let `0 → N → M → Q → 0` be an exact sequence of abelian sheaves. If the first right derived
functor of the sections of `N` over `U` is zero, then every section of `Q` over `U` comes from a
section of `M`. -/
theorem surjective_of_isZero_rightDerived_one {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (U : Cᵒᵖ)
    (h : IsZero ((((sheafToPresheaf J AddCommGrpCat.{w}).rightDerived 1).obj S.X₁).obj U)) :
    Function.Surjective (S.g.hom.app U) := by
  have := hS.mono_f
  have := hS.epi_g
  intro s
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
  have hsq := isPullback_of_shortExact hS hι hφ hψ
  -- The complex of sections over `U` is exact in degree one.
  let F := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U
  have hex : (ShortComplex.mk (F.map (I.cocomplex.d 0 1)) (F.map (I.cocomplex.d 1 2)) (by
      rw [← F.map_comp, HomologicalComplex.d_comp_d, F.map_zero])).Exact := by
    let K := ((sheafToPresheaf J AddCommGrpCat.{w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex
    have h1 : IsZero ((K.homology 1).obj U) :=
      h.of_iso (((evaluation _ _).obj U).mapIso
        (I.isoRightDerivedObj (sheafToPresheaf J AddCommGrpCat.{w}) 1)).symm
    have h2 : (((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K |>.ExactAt 1 := by
      refine (ShortComplex.exact_iff_isZero_homology _).2 ?_
      exact h1.of_iso ((K.sc 1).mapHomologyIso ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U))
    exact (HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)).1 h2
  obtain ⟨i, hi⟩ := (ShortComplex.ab_exact_iff _).1 hex (ψ.hom.app U s) (by
    have := congrArg (fun f => f.hom.app U s) hψd
    exact this)
  obtain ⟨m, hm, -⟩ := Types.exists_of_isPullback
    ((hsq.map F).map (forget AddCommGrpCat.{w})) s i hi.symm
  exact ⟨m, hm⟩

end ComplementaryLemmas
