import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Quasi-coherent modules: exactness of sections on affine opens and closure properties

Sections over an open are left exact; sections over an affine open are exact on quasi-coherent
modules; kernels, cokernels, images and finite products of quasi-coherent modules are
quasi-coherent.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Sections over `U`, as a functor to abelian groups. -/
abbrev openSectionsFunctor (U : X.Opens) : X.Modules ⥤ Ab :=
  toPresheaf X ⋙ (evaluation _ _).obj (op U)

instance (U : X.Opens) : PreservesLimitsOfSize.{u, u} (openSectionsFunctor U) :=
  have : PreservesLimitsOfSize.{u, u} ((evaluation X.Opensᵒᵖ Ab).obj (op U)) :=
    ⟨fun {_} _ ↦ inferInstance⟩
  comp_preservesLimits _ _

instance (U : X.Opens) : PreservesFiniteLimits (openSectionsFunctor U) :=
  PreservesLimitsOfSize.preservesFiniteLimits _

instance (U : X.Opens) : (openSectionsFunctor U).Additive where
  map_add := rfl

lemma res_app {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    N.res h (φ.app U x) = φ.app V (M.res h x) :=
  congr($(φ.mapPresheaf.naturality (homOfLE h).op) x).symm

lemma app_injective_of_mono {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (U : X.Opens) :
    Function.Injective (φ.app U) :=
  (AddCommGrpCat.mono_iff_injective ((openSectionsFunctor U).map φ)).mp inferInstance

/-- Sections are left exact. -/
lemma exists_app_eq_of_exact {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f] (U : X.Opens)
    (x : Γ(S.X₂, U)) (hx : S.g.app U x = 0) : ∃ y : Γ(S.X₁, U), S.f.app U y = x := by
  have := hS.map_of_mono_of_preservesKernel (openSectionsFunctor U) ‹_› inferInstance
  exact (ShortComplex.ab_exact_iff _).mp this x hx

variable {M N : X.Modules}

/-- A subobject of a quasi-coherent module cut out by a map to a quasi-coherent module is
quasi-coherent. -/
theorem isQuasicoherent_of_exact_of_mono {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f]
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] : S.X₁.IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_isLocalizingOn _).mpr fun U hU ↦
    ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · obtain ⟨n, t, ht⟩ := (isLocalizingOn_of_isAffineOpen hU).exists_lift f (S.f.app _ s)
    obtain ⟨m, hm⟩ := (isLocalizingOn_of_isAffineOpen (M := S.X₃) hU).exists_torsion f (S.g.app U t)
      (by
        rw [res_app, ht, Hom.app_smul, ← ConcreteCategory.comp_apply, ← Hom.comp_app, S.zero]
        simp)
    obtain ⟨y, hy⟩ := exists_app_eq_of_exact hS U (f ^ m • t) (by rw [Hom.app_smul, hm])
    refine ⟨m + n, y, app_injective_of_mono S.f _ ?_⟩
    rw [← res_app, hy, res_smul, ht, Hom.app_smul, pow_add, mul_smul, map_pow]
  · obtain ⟨n, hn⟩ := (isLocalizingOn_of_isAffineOpen hU).exists_torsion f (S.f.app U t)
      (by rw [res_app, ht, map_zero])
    exact ⟨n, app_injective_of_mono S.f _ (by rw [Hom.app_smul, hn, map_zero])⟩

/-- The kernel of a map of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_kernel (φ : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel φ).IsQuasicoherent :=
  have : (ShortComplex.mk _ _ (kernel.condition φ)).X₂.IsQuasicoherent := ‹M.IsQuasicoherent›
  have : (ShortComplex.mk _ _ (kernel.condition φ)).X₃.IsQuasicoherent := ‹N.IsQuasicoherent›
  isQuasicoherent_of_exact_of_mono
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (kernel.condition φ))
      (kernelIsKernel φ))

section Affine

variable {U : X.Opens} (hU : IsAffineOpen U)

lemma exists_app_top_eq_of_epi {R : CommRingCat.{u}} {P Q : (Spec R).Modules} (φ : P ⟶ Q) [Epi φ]
    [P.IsQuasicoherent] [Q.IsQuasicoherent] : Function.Surjective (φ.app ⊤) := by
  let ψ := moduleSpecΓFunctor.map φ
  let a := fromTildeΓNatTrans.app P
  let b := fromTildeΓNatTrans.app Q
  have ha : IsIso a := isIso_fromTildeΓ_of_isQuasicoherent P
  have hb : IsIso b := isIso_fromTildeΓ_of_isQuasicoherent Q
  have hnat : (tilde.functor R).map ψ ≫ b = a ≫ φ := fromTildeΓNatTrans.naturality φ
  have : Epi ((tilde.functor R).map ψ) := by
    have h : (tilde.functor R).map ψ = (a ≫ φ) ≫ inv b := by
      rw [← hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h]
    exact epi_comp' (epi_comp' inferInstance inferInstance) inferInstance
  have : Epi ψ := (tilde.functor R).epi_of_epi_map this
  exact (ModuleCat.epi_iff_surjective ψ).mp this

include hU in
/-- Sections over an affine open preserve epimorphisms of quasi-coherent modules. -/
theorem app_surjective_of_epi (φ : M ⟶ N) [Epi φ] [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Surjective (φ.app U) := by
  intro x
  have htop : hU.fromSpec ''ᵁ ⊤ = U := by simp
  obtain ⟨y, hy⟩ := exists_app_top_eq_of_epi ((restrictFunctor hU.fromSpec).map φ)
    ((N.restrictAppIso hU.fromSpec ⊤).inv (N.res htop.le x))
  let y' : Γ(M, hU.fromSpec ''ᵁ ⊤) := y
  refine ⟨M.res htop.ge y', res_injective_of_le htop.le htop.ge ?_⟩
  have hy' : φ.app _ y' = N.res htop.le x := hy
  rw [res_app, res_res, res_self, hy']

include hU in
/-- Sections over an affine open are exact in the middle on quasi-coherent modules. -/
theorem exists_app_eq_of_exact_of_isAffineOpen {S : ShortComplex X.Modules} (hS : S.Exact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (x : Γ(S.X₂, U)) (hx : S.g.app U x = 0) : ∃ y : Γ(S.X₁, U), S.f.app U y = x := by
  let K := kernel S.g
  have : K.IsQuasicoherent := isQuasicoherent_kernel S.g
  let p : S.X₁ ⟶ K := kernel.lift S.g S.f S.zero
  have : Epi p := hS.epi_kernelLift
  obtain ⟨k, hk⟩ := exists_app_eq_of_exact
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (kernel.condition S.g))
      (kernelIsKernel S.g)) U x hx
  obtain ⟨y, hy⟩ := app_surjective_of_epi hU p k
  refine ⟨y, ?_⟩
  rw [← kernel.lift_ι S.g S.f S.zero, Hom.comp_app, ConcreteCategory.comp_apply]
  exact (congr((kernel.ι S.g).app U $hy)).trans hk

/-- The cokernel of a map of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_cokernel (φ : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (cokernel φ).IsQuasicoherent := by
  have h (V : X.Opens) (hV : IsAffineOpen V) :
      ((cokernel φ).restrict hV.fromSpec).IsQuasicoherent := by
    let R := restrictFunctor hV.fromSpec
    have : R.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint R
    let φ' := R.map φ
    let ψ := moduleSpecΓFunctor.map φ'
    have : IsIso (fromTildeΓNatTrans.app (R.obj M)) :=
      isIso_fromTildeΓ_of_isQuasicoherent (M.restrict hV.fromSpec)
    have : IsIso (fromTildeΓNatTrans.app (R.obj N)) :=
      isIso_fromTildeΓ_of_isQuasicoherent (N.restrict hV.fromSpec)
    let e : R.obj (cokernel φ) ≅ (tilde.functor _).obj (cokernel ψ) :=
      PreservesCokernel.iso R φ ≪≫
        (cokernel.mapIso ((tilde.functor _).map ψ) φ' (asIso (fromTildeΓNatTrans.app (R.obj M)))
          (asIso (fromTildeΓNatTrans.app (R.obj N))) (fromTildeΓNatTrans.naturality φ')).symm ≪≫
        (PreservesCokernel.iso (tilde.functor _) ψ).symm
    exact (SheafOfModules.isQuasicoherent.{u} (Spec Γ(X, V)).ringCatSheaf).prop_of_iso e.symm
      (inferInstance : ((tilde.functor _).obj (cokernel ψ)).IsQuasicoherent)
  have (V : X.affineOpens) := h V.1 V.2
  exact isQuasicoherent_of_affineOpens _ (fun V : X.affineOpens ↦ V.1) (fun V ↦ V.2)
    (iSup_affineOpens_eq_top X)

end Affine

/-- The image of a map of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_image (φ : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (Abelian.image φ).IsQuasicoherent :=
  have := isQuasicoherent_cokernel φ
  isQuasicoherent_kernel (cokernel.π φ)

/-- A finite product of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_pi {ι : Type u} [Finite ι] (P : ι → X.Modules)
    [∀ i, (P i).IsQuasicoherent] : (∏ᶜ P).IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_isLocalizingOn _).mpr fun U hU ↦ ?_
  let F (V : X.Opens) := Concrete.productEquiv (fun i ↦ Γ(P i, V))
  let e (V : X.Opens) : Γ(∏ᶜ P, V) ≅ ∏ᶜ fun i ↦ Γ(P i, V) :=
    PreservesProduct.iso (openSectionsFunctor V) P
  have he (V : X.Opens) (x : Γ(∏ᶜ P, V)) (i : ι) : F V ((e V).hom x) i = (Pi.π P i).app V x := by
    simp only [F, Concrete.productEquiv_apply_apply]
    rw [← ConcreteCategory.comp_apply]
    exact congr($(piComparison_comp_π (openSectionsFunctor V) P i) x)
  have hext (V : X.Opens) (x y : Γ(∏ᶜ P, V))
      (h : ∀ i, (Pi.π P i).app V x = (Pi.π P i).app V y) : x = y := by
    apply (ConcreteCategory.bijective_of_isIso (e V).hom).injective
    apply (F V).injective
    funext i
    rw [he, he, h]
  refine ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · choose n t ht using fun i ↦ (isLocalizingOn_of_isAffineOpen (M := P i) hU).exists_lift f
      ((Pi.π P i).app _ s)
    let N := ⨆ i, n i
    let y := (e U).inv ((F U).symm fun i ↦ f ^ (N - n i) • t i)
    have hy (i : ι) : (Pi.π P i).app U y = f ^ (N - n i) • t i := by
      rw [← he, Iso.inv_hom_id_apply, Equiv.apply_symm_apply]
    refine ⟨N, y, hext _ _ _ fun i ↦ ?_⟩
    have hni : n i ≤ N := le_ciSup (Finite.bddAbove_range _) _
    rw [← res_app, hy, res_smul, ht, Hom.app_smul, ← mul_smul, map_pow, ← pow_add,
      Nat.sub_add_cancel hni]
  · choose n hn using fun i ↦ (isLocalizingOn_of_isAffineOpen (M := P i) hU).exists_torsion f
      ((Pi.π P i).app U t) (by rw [res_app, ht, map_zero])
    refine ⟨⨆ i, n i, hext _ _ _ fun i ↦ ?_⟩
    have hni : n i ≤ ⨆ i, n i := le_ciSup (Finite.bddAbove_range _) _
    rw [Hom.app_smul, map_zero, ← Nat.sub_add_cancel hni, pow_add, mul_smul, hn, smul_zero]

end AlgebraicGeometry.Scheme.Modules
