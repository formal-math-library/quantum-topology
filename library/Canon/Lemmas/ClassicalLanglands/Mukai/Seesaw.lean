import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.SectionsModel
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.Mukai.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Mukai.SectionLocus
import Canon.Lemmas.RingTheory.ConstantFibreRank
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# The seesaw theorem

A line bundle on a flat family of schemes whose only functions are constants, proper over a
reduced Noetherian Jacobson base, which is trivial on every closed fibre and along a section, is
trivial (Mumford, Abelian varieties, §5, Corollary 6 with §10; Milne, Abelian varieties, §5).
That the only functions on the fibres are constants need only be known for one proper scheme over
a field to hold for all its base changes.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_baseToSections_of_isPullback`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_forall_fibre`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits ModuleCat
open scoped ChangeOfRings TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Invertible modules on a scheme are coherent. -/
theorem IsInvertible.coherent {X : Scheme.{u}} {M : X.Modules} (hM : M.IsInvertible) :
    Modules.coherent M :=
  ⟨hM.isQuasicoherent, fun _ hU ↦
    have := hM.invertible_sections hU
    inferInstance⟩

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

/-- An invertible module on a flat scheme is flat over the base. -/
theorem IsInvertible.isFlatOverSpec [Flat f] {M : X.Modules} (hM : M.IsInvertible) :
    IsFlatOverSpec f M := by
  have := hM.isQuasicoherent
  refine isFlatOver_of_flat_sections f fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, hU, hxU, ?_⟩
  let := sectionsModuleOver f M U
  let : Algebra A Γ(X, U) := (baseToSections f U).hom.toAlgebra
  have : IsScalarTower A Γ(X, U) Γ(M, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hflat : (baseToSections f U).hom.Flat := by
    have h := f.flat_appLE (isAffineOpen_top (Spec A)) hU le_top
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)) h
  have : Module.Flat A Γ(X, U) := hflat
  have := hM.invertible_sections hU
  exact Module.Flat.trans A Γ(X, U) Γ(M, U)

/-- The constants of the base pull back to constants. -/
theorem appLE_baseToSections {A' : CommRingCat.{u}} {X' : Scheme.{u}} {φ : A ⟶ A'}
    (f' : X' ⟶ Spec A') (g : X' ⟶ X) (h : g ≫ f = f' ≫ Spec.map φ) {U : X.Opens} {V : X'.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (a : A) :
    g.appLE U V hV (baseToSections f U a) = baseToSections f' V (φ a) := by
  have e : (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appLE ⊤ ⊤ le_top =
      φ ≫ (Scheme.ΓSpecIso A').inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.appTop, Scheme.Hom.appLE]
    simp
  rw [baseToSections_eq_appLE, baseToSections_eq_appLE, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, reassoc_of% e.symm]
  simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE, h]

/-- The functions on the spectrum are the elements of the ring. -/
theorem baseToSections_id_apply (a : A) :
    baseToSections (𝟙 (Spec A)) ⊤ a = (Scheme.ΓSpecIso A).inv a := by
  simp [baseToSections]

/-- **Constants**: if the only functions on a proper scheme over a field are constants, the same
holds for all its changes of base. -/
theorem bijective_baseToSections_of_isPullback {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsProper f] (hf : Function.Bijective (baseToSections f ⊤)) {A' : CommRingCat.{u}}
    {φ : CommRingCat.of k ⟶ A'} {X' : Scheme.{u}} {f' : X' ⟶ Spec A'} {g : X' ⟶ X}
    (H : IsPullback g f' f (Spec.map φ)) :
    Function.Bijective (baseToSections f' ⊤) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hO : IsInvertible O := isInvertible_unit X
  have := hO.isQuasicoherent
  have hflat : IsFlatOverSpec f O := isFlatOver_of_flat_sections f fun x ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let := sectionsModuleOver f O U
    exact ⟨U, hU, hxU, Module.Flat.of_projective (R := k) (M := Γ(O, U))⟩
  obtain ⟨K₀, K₁, d, hK₀, -, e, he, hbc⟩ := exists_sectionsModel f hO.coherent hflat
  have := hK₀.2
  let one₁ : Γ(O, ⊤) := (show Γ(O, ⊤) from (1 : Γ(X, ⊤)))
  obtain ⟨e', he', hee'⟩ := hbc φ f' g H
  let := φ.hom.toAlgebra
  let u := (pullbackUnitIso g).hom
  let x₁ : LinearMap.ker d.hom := e.symm one₁
  have hex₁ : e x₁ = one₁ := e.apply_symm_apply _
  have hx₁ : ((1 : A') ⊗ₜ[k, φ.hom] x₁.1) ∈ LinearMap.ker ((extendScalars φ.hom).map d).hom := by
    rw [LinearMap.mem_ker]
    exact (ExtendScalars.map_tmul _ _ _ _).trans (by
      rw [show d x₁.1 = 0 from LinearMap.mem_ker.1 x₁.2, TensorProduct.tmul_zero])
  let z : LinearMap.ker ((extendScalars φ.hom).map d).hom := ⟨_, hx₁⟩
  have hz : ∀ a : A', u.app ⊤ (e' (a • z)) = baseToSections f' ⊤ a := fun a ↦ by
    have h1 : u.app ⊤ (e' z) = (1 : Γ(X', ⊤)) := by
      rw [hee', hex₁]
      have h := (congr(Hom.app $((Adjunction.homEquiv_unit _ _ _ _).symm.trans
        (homEquiv_pullbackUnitIso g)) ⊤ (1 : Γ(X, ⊤)))).trans (map_one (g.app ⊤).hom)
      refine (ConcreteCategory.congr_hom (u.mapPresheaf.naturality
        (homOfLE (le_top : (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤)).op) _).trans ?_
      exact (congrArg _ h).trans (map_one (X'.presheaf.map _).hom)
    rw [he', Hom.app_smul, h1]
    exact mul_one (baseToSections f' ⊤ a)
  have hu : Function.Bijective (u.app ⊤) := ConcreteCategory.bijective_of_isIso _
  have hspan : ∀ w : LinearMap.ker ((extendScalars φ.hom).map d).hom, ∃ a : A', a • z = w := by
    intro w
    have hex : Function.Exact ((LinearMap.ker d.hom).subtype.baseChange A') (d.hom.baseChange A') :=
      Module.Flat.lTensor_exact A' (LinearMap.exact_subtype_ker_map d.hom)
    obtain ⟨y, hy⟩ := (hex w.1).1 (LinearMap.mem_ker.1 w.2)
    have hy' : ∃ a : A', y = a ⊗ₜ x₁ := by
      clear hy
      induction y with
      | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
      | tmul a x =>
        obtain ⟨c, hc⟩ := hf.2 (e x)
        have : x = c • x₁ := e.injective (by
          rw [he, hex₁, ← hc]
          exact (mul_one (baseToSections f ⊤ c)).symm)
        exact ⟨c • a, by rw [this, TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
      | add y y' h h' =>
        obtain ⟨a, rfl⟩ := h
        obtain ⟨b, rfl⟩ := h'
        exact ⟨a + b, (TensorProduct.add_tmul _ _ _).symm⟩
    obtain ⟨a, rfl⟩ := hy'
    refine ⟨a, Subtype.ext ?_⟩
    rw [← hy, LinearMap.baseChange_tmul]
    exact (TensorProduct.smul_tmul' a (1 : A') x₁.1).trans (by rw [smul_eq_mul, mul_one]; rfl)
  have hx₀ : x₁.1 ≠ 0 := fun h0 ↦ by
    have hz0 : (1 : Γ(X, ⊤)) = 0 :=
      hex₁.symm.trans ((congrArg e (Subtype.ext h0 : x₁ = 0)).trans (map_zero e))
    exact one_ne_zero (hf.1 ((map_one (baseToSections f ⊤).hom).trans
      (hz0.trans (map_zero (baseToSections f ⊤).hom).symm)))
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hx₀
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · rw [← hz, ← hz] at hab
    have h0 := congrArg Subtype.val (e'.injective (hu.1 hab))
    have h : (TensorProduct.rid k A') (ψ.baseChange A' (a • ((1 : A') ⊗ₜ[k] x₁.1))) =
        (TensorProduct.rid k A') (ψ.baseChange A' (b • ((1 : A') ⊗ₜ[k] x₁.1))) :=
      congrArg (fun w ↦ (TensorProduct.rid k A') (ψ.baseChange A' w)) h0
    simpa [TensorProduct.smul_tmul', hψ] using h
  · obtain ⟨w, hw⟩ := (hu.comp e'.bijective).2 y
    obtain ⟨a, rfl⟩ := hspan w
    exact ⟨a, (hz a).symm.trans hw⟩

variable {f}

/-- Two ways of pulling a section back to the same scheme vanish together. -/
theorem pullbackSection_pullbackSection_eq_zero_iff {P S T : Scheme.{u}} {a : S ⟶ P} {g : P ⟶ X}
    {b : S ⟶ T} {e : T ⟶ X} (h : a ≫ g = b ≫ e) (M : X.Modules) (m : Γ(M, ⊤)) :
    pullbackSectionHom a ((pullback g).obj M) (le_top : (⊤ : S.Opens) ≤ a ⁻¹ᵁ ⊤)
        (pullbackSectionHom g M (le_top : (⊤ : P.Opens) ≤ g ⁻¹ᵁ ⊤) m) = 0 ↔
      pullbackSectionHom b ((pullback e).obj M) (le_top : (⊤ : S.Opens) ≤ b ⁻¹ᵁ ⊤)
        (pullbackSectionHom e M (le_top : (⊤ : T.Opens) ≤ e ⁻¹ᵁ ⊤) m) = 0 := by
  have hcongr : ∀ {q q' : S ⟶ X} (_ : q = q'),
      pullbackSectionHom q M (le_top : (⊤ : S.Opens) ≤ q ⁻¹ᵁ ⊤) m = 0 ↔
        pullbackSectionHom q' M (le_top : (⊤ : S.Opens) ≤ q' ⁻¹ᵁ ⊤) m = 0 := by
    rintro q q' rfl
    exact Iff.rfl
  have hcomp : ∀ {P' : Scheme.{u}} (a : S ⟶ P') (g : P' ⟶ X),
      pullbackSectionHom a ((pullback g).obj M) (le_top : (⊤ : S.Opens) ≤ a ⁻¹ᵁ ⊤)
          (pullbackSectionHom g M (le_top : (⊤ : P'.Opens) ≤ g ⁻¹ᵁ ⊤) m) = 0 ↔
        pullbackSectionHom (a ≫ g) M (le_top : (⊤ : S.Opens) ≤ (a ≫ g) ⁻¹ᵁ ⊤) m = 0 := by
    intro P' a g
    rw [← pullbackComp_hom_pullbackSection a g M (le_top : (⊤ : P'.Opens) ≤ g ⁻¹ᵁ ⊤)
      (le_top : (⊤ : S.Opens) ≤ a ⁻¹ᵁ ⊤) m]
    exact (map_eq_zero_iff (((pullbackComp a g).hom.app M).app ⊤).hom
      (ConcreteCategory.bijective_of_isIso (((pullbackComp a g).hom.app M).app ⊤)).1).symm
  exact (hcomp a g).trans ((hcongr h).trans (hcomp b e).symm)

/-- **The seesaw theorem**: an invertible module on a flat proper family over a reduced Noetherian
Jacobson base, trivial along a section and on every closed fibre, is trivial if the only functions
on the closed fibres are the constants. -/
theorem nonempty_iso_unit_of_forall_fibre [IsNoetherianRing A] [_root_.IsReduced A]
    [IsJacobsonRing A] [IsProper f] [Flat f]
    {M : X.Modules} (hM : M.IsInvertible) (e : Spec A ⟶ X) (he : e ≫ f = 𝟙 _)
    (τ : (pullback e).obj M ≅ SheafOfModules.unit (Spec A).ringCatSheaf)
    (hfib : ∀ (K : Type u) [Field K] (φ : A ⟶ .of K), Function.Surjective φ →
      ∀ {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of K)) (g : X' ⟶ X),
        IsPullback g f' f (Spec.map φ) →
          Function.Bijective (baseToSections f' ⊤) ∧
            Nonempty ((pullback g).obj M ≅ SheafOfModules.unit X'.ringCatSheaf)) :
    Nonempty (M ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨K₀, K₁, d, hK₀, hK₁, e₀, he₀, hbc⟩ :=
    exists_sectionsModel f hM.coherent (hM.isFlatOverSpec f)
  have := hK₀.1; have := hK₀.2; have := hK₁.1; have := hK₁.2
  -- the kernels over the quotient fields are lines
  have hmax : ∀ (K : Type u) [Field K] [Algebra A K], Function.Surjective (algebraMap A K) →
      Module.finrank K (LinearMap.ker (d.hom.baseChange K)) = 1 := fun K _ inst hsurj ↦ by
    have hinst : inst = (algebraMap A K).toAlgebra := Algebra.algebra_ext _ _ fun _ ↦ rfl
    suffices H : letI := (algebraMap A K).toAlgebra
        Module.finrank K (LinearMap.ker (d.hom.baseChange K)) = 1 by
      convert H using 0
      rw [hinst]
    let φ : A ⟶ .of K := CommRingCat.ofHom (algebraMap A K)
    obtain ⟨hc, ⟨θ⟩⟩ := hfib K φ hsurj _ _ (IsPullback.of_hasPullback f (Spec.map φ))
    obtain ⟨e', he', -⟩ := hbc φ _ _ (IsPullback.of_hasPullback f (Spec.map φ))
    let γ := θ.inv.app ⊤ (1 : Γ(Limits.pullback f (Spec.map φ), ⊤))
    let L : K →ₗ[K] LinearMap.ker ((extendScalars φ.hom).map d).hom :=
      LinearMap.toSpanSingleton K _ (e'.symm γ)
    have hL : ∀ a : K, e' (L a) = baseToSections (pullback.snd f (Spec.map φ)) ⊤ a • γ :=
      fun a ↦ (he' a _).trans (congrArg (_ • ·) (e'.apply_symm_apply γ))
    have hbij : Function.Bijective L := by
      refine (e'.bijective.of_comp_iff' L).1 ?_
      rw [show ⇑e' ∘ ⇑L = _ from funext hL]
      have := (isGenerator_of_iso_unit θ) ⊤ le_rfl
      simp only [res_self] at this
      exact this.comp hc
    exact (LinearEquiv.ofBijective L hbij).finrank_eq.symm.trans (Module.finrank_self K)
  -- so at every prime some vector is killed
  have hzero : ∀ q : PrimeSpectrum A,
      ¬ Function.Injective (d.hom.baseChange q.asIdeal.ResidueField) := fun q hq ↦ by
    obtain ⟨m, hm, hmc⟩ := nonempty_inter_closedPoints (X := PrimeSpectrum A)
      ⟨q, hq⟩ (d.hom.isOpen_setOf_injective_baseChange_residueField).isLocallyClosed
    have : m.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).1 hmc
    have h1 := hmax m.asIdeal.ResidueField m.asIdeal.algebraMap_residueField_surjective
    rw [LinearMap.ker_eq_bot.2 hm, finrank_bot] at h1
    exact zero_ne_one h1
  -- so the kernels come from the kernel of `d`
  obtain ⟨G, hG⟩ : ∃ G : K₁ →ₗ[A] K₀, d.hom ∘ₗ G ∘ₗ d.hom = d.hom := by
    refine LinearMap.exists_comp_comp_eq_of_finrank_ker_eq d.hom 1 fun K _ _ ↦
      d.hom.finrank_ker_baseChange_eq (fun F _ _ ↦ ?_) hmax K
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
    intro hF
    have := (RingHom.ker_isPrime (algebraMap A F))
    let q : PrimeSpectrum A := ⟨RingHom.ker (algebraMap A F), this⟩
    let ι : q.asIdeal.ResidueField →ₐ[A] F :=
      Ideal.ResidueField.liftₐ q.asIdeal (Algebra.ofId A F) le_rfl
        fun x hx ↦ isUnit_iff_ne_zero.2 hx
    refine hzero q fun x y hxy ↦ Module.Flat.rTensor_preserves_injective_linearMap (M := K₀)
      ι.toLinearMap ι.toRingHom.injective (hF ?_)
    have hcomm : ∀ z, d.hom.baseChange F (ι.toLinearMap.rTensor K₀ z) =
        ι.toLinearMap.rTensor K₁ (d.hom.baseChange q.asIdeal.ResidueField z) := fun z ↦ by
      induction z with
      | zero => simp
      | tmul a b => simp
      | add _ _ h h' => simp [h, h']
    rw [hcomm, hcomm, hxy]
  -- the value along the section
  let one' : Γ(Spec A, ⊤) := 1
  let ev : LinearMap.ker d.hom →ₗ[A] A :=
    { toFun := fun x ↦ (Scheme.ΓSpecIso A).hom
        (τ.hom.app ⊤ (pullbackSectionHom e M (le_top : (⊤ : (Spec A).Opens) ≤ e ⁻¹ᵁ ⊤) (e₀ x)))
      map_add' := fun x y ↦ by
        rw [map_add, map_add, map_add]
        exact map_add (Scheme.ΓSpecIso A).hom.hom _ _
      map_smul' := fun a x ↦ by
        rw [he₀, pullbackSection_smul, Hom.app_smul,
          appLE_baseToSections f (𝟙 (Spec A)) e (φ := 𝟙 A) (by simp [he]) _ a,
          CommRingCat.id_apply, baseToSections_id_apply]
        refine (map_mul (Scheme.ΓSpecIso A).hom.hom _ _).trans ?_
        rw [RingHom.id_apply, smul_eq_mul]
        exact congrArg (· * _) (Iso.inv_hom_id_apply (Scheme.ΓSpecIso A) a) }
  have hev : ∀ x, pullbackSectionHom e M (le_top : (⊤ : (Spec A).Opens) ≤ e ⁻¹ᵁ ⊤) (e₀ x) =
      (Scheme.ΓSpecIso A).inv (ev x) • τ.inv.app ⊤ one' := fun x ↦ by
    refine (ConcreteCategory.bijective_of_isIso (τ.hom.app ⊤)).1 ?_
    rw [Hom.app_smul]
    refine Eq.trans ?_ (congrArg₂ (fun r t : Γ(Spec A, ⊤) ↦ r * t) rfl
      (congr(Hom.app $(τ.inv_hom_id) ⊤ one')).symm)
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso A) _).symm.trans (mul_one _).symm
  -- pulled back to the point of a fibre on the section
  have hpoint : ∀ (K : Type u) [Field K] (φ : A ⟶ .of K) {X' : Scheme.{u}}
      (f' : X' ⟶ Spec (.of K)) (g : X' ⟶ X) (H : IsPullback g f' f (Spec.map φ))
      (eK : Spec (.of K) ⟶ X') (_ : eK ≫ g = Spec.map φ ≫ e) (x : LinearMap.ker d.hom),
      pullbackSectionHom eK ((pullback g).obj M) (le_top : (⊤ : (Spec (.of K)).Opens) ≤ eK ⁻¹ᵁ ⊤)
          (pullbackSectionHom g M (le_top : (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤) (e₀ x)) = 0 ↔
        φ (ev x) = 0 := by
    intro K _ φ X' f' g H eK heK x
    rw [pullbackSection_pullbackSection_eq_zero_iff heK, hev, pullbackSection_smul,
      ← baseToSections_id_apply (A := A) (ev x),
      appLE_baseToSections (𝟙 (Spec A)) (𝟙 (Spec (.of K))) (Spec.map φ) (φ := φ) (by simp) _ _,
      baseToSections_id_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero, zero_smul]⟩
    by_contra hne
    have hu : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (φ (ev x))) :=
      (Ne.isUnit hne).map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    exact pullbackSection_inv_one_ne_zero (Spec.map φ) τ (hu.smul_eq_zero.1 h)
  -- a section with value one
  obtain ⟨x, hx⟩ : ∃ x, ev x = 1 := by
    suffices LinearMap.range ev = ⊤ from LinearMap.range_eq_top.1 this 1
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (LinearMap.range ev) hne
    let := Ideal.Quotient.field m
    let φ : A ⟶ .of (A ⧸ m) := CommRingCat.ofHom (Ideal.Quotient.mk m)
    let H := IsPullback.of_hasPullback f (Spec.map φ)
    let eK := H.lift (Spec.map φ ≫ e) (𝟙 _) (by rw [Category.assoc, he]; simp)
    have heK : eK ≫ pullback.fst f (Spec.map φ) = Spec.map φ ≫ e := H.lift_fst _ _ _
    obtain ⟨-, ⟨θ⟩⟩ := hfib _ φ Ideal.Quotient.mk_surjective _ _ H
    obtain ⟨e', he', hee'⟩ := hbc φ _ _ H
    let := φ.hom.toAlgebra
    let w := e'.symm (θ.inv.app ⊤ (1 : Γ(Limits.pullback f (Spec.map φ), ⊤)))
    obtain ⟨y, hy⟩ :=
      d.hom.exists_baseChange_subtype_eq_of_comp_comp_eq hG (A ⧸ m) (LinearMap.mem_ker.1 w.2)
    refine pullbackSection_inv_one_ne_zero eK θ ?_
    rw [← e'.apply_symm_apply (θ.inv.app ⊤ (1 : Γ(Limits.pullback f (Spec.map φ), ⊤)))]
    suffices ∀ y : (A ⧸ m) ⊗[A] LinearMap.ker d.hom, ∀ v : LinearMap.ker
        ((extendScalars φ.hom).map d).hom,
        (LinearMap.ker d.hom).subtype.baseChange (A ⧸ m) y = v.1 →
          pullbackSectionHom eK _ (le_top : (⊤ : (Spec (.of (A ⧸ m))).Opens) ≤ eK ⁻¹ᵁ ⊤) (e' v) = 0
      from this y w hy
    intro y
    induction y with
    | zero =>
      intro v hv
      rw [show v = 0 from Subtype.ext (hv.symm.trans (map_zero _)), map_zero, map_zero]
    | tmul a x' =>
      intro v hv
      have hmem : ((1 : (CommRingCat.of (A ⧸ m))) ⊗ₜ[A, φ.hom] x'.1) ∈
          LinearMap.ker ((extendScalars φ.hom).map d).hom := by
        rw [LinearMap.mem_ker]
        exact (ExtendScalars.map_tmul _ _ _ _).trans (by
          rw [show d x'.1 = 0 from LinearMap.mem_ker.1 x'.2, TensorProduct.tmul_zero])
      have hva : v = a • ⟨_, hmem⟩ := Subtype.ext (by
        rw [← hv, LinearMap.baseChange_tmul]
        exact (((TensorProduct.smul_tmul' a (1 : A ⧸ m) x'.1)).trans
          (by rw [smul_eq_mul, mul_one]; rfl)).symm)
      rw [hva, he', pullbackSection_smul, hee', (hpoint _ φ _ _ H eK heK x').2
        (Ideal.Quotient.eq_zero_iff_mem.2 (hle ⟨x', rfl⟩)), smul_zero]
    | add y y' h h' =>
      intro v hv
      have hk : ∀ y, (LinearMap.ker d.hom).subtype.baseChange (A ⧸ m) y ∈
          LinearMap.ker ((extendScalars φ.hom).map d).hom := fun y ↦ LinearMap.mem_ker.2
        ((LinearMap.lTensor_comp_apply (A ⧸ m) d.hom _ y).symm.trans
          (by rw [LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]; rfl))
      rw [show v = ⟨_, hk y⟩ + ⟨_, hk y'⟩ from Subtype.ext (hv.symm.trans (map_add _ y y')),
        map_add, map_add, h _ rfl, h' _ rfl, add_zero]
  -- it generates near every point, as it does near the closed ones
  refine nonempty_iso_unit_of_forall_isGenerator (e₀ x) fun p₀ ↦ ?_
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨p, hmem, hpc⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := {p₀}))
    ⟨p₀, subset_closure rfl⟩
  have hp₀p : p₀ ⤳ p := specializes_iff_mem_closure.2 hmem
  suffices ∃ (U : X.Opens) (_ : p ∈ U), IsGenerator M (M.res (le_top (a := U)) (e₀ x)) by
    obtain ⟨U, hU, hgen⟩ := this
    exact ⟨U, hp₀p.mem_open U.2 hU, hgen⟩
  let m := (f p).asIdeal
  have : m.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 (by
    simpa using f.isClosedMap _ hpc)
  let := Ideal.Quotient.field m
  let K : Type u := A ⧸ m
  let φ : A ⟶ .of K := CommRingCat.ofHom (Ideal.Quotient.mk m)
  let H := IsPullback.of_hasPullback f (Spec.map φ)
  let eK := H.lift (Spec.map φ ≫ e) (𝟙 _) (by rw [Category.assoc, he]; simp)
  have heK : eK ≫ pullback.fst f (Spec.map φ) = Spec.map φ ≫ e := H.lift_fst _ _ _
  obtain ⟨hc, ⟨θ⟩⟩ := hfib _ φ Ideal.Quotient.mk_surjective _ _ H
  obtain ⟨q, hq⟩ : p ∈ Set.range (pullback.fst f (Spec.map φ)) := by
    rw [Scheme.Pullback.range_fst]
    exact (range_comap_of_surjective K (Ideal.Quotient.mk m)
      Ideal.Quotient.mk_surjective).symm.subset
        ((PrimeSpectrum.mem_zeroLocus _ _).2 Ideal.mk_ker.le)
  have hgen := isGenerator_of_iso_unit θ
  obtain ⟨c, hcs⟩ := (hgen ⊤ le_rfl).2
    (pullbackSectionHom (pullback.fst f (Spec.map φ)) M le_top (e₀ x))
  simp only [res_self] at hcs
  obtain ⟨a, rfl⟩ := hc.2 c
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_smul] at hcs
    refine one_ne_zero (α := K) ((map_one φ.hom).symm.trans ?_)
    rw [← hx]
    exact (hpoint _ φ _ _ H eK heK x).1 (by rw [← hcs, map_zero])
  rw [← hq]
  refine hM.exists_isGenerator_of_pullbackSection (x := q) (W := ⊤) _ (e₀ x) trivial fun V hV ↦ ?_
  have hu : IsUnit (((Limits.pullback f (Spec.map φ)).presheaf.map (homOfLE hV).op).hom
      (baseToSections (pullback.snd f (Spec.map φ)) ⊤ a)) :=
    ((Ne.isUnit ha).map _).map _
  simp only [← hcs, res_smul, smul_smul]
  exact (hgen V hV).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu)

end AlgebraicGeometry.Scheme.Modules
