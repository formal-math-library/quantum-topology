import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Sections of quasi-coherent modules over basic open sets

For a quasi-coherent module `M` on a scheme and a quasi-compact, quasi-separated open set `U`,
sections of `M` over `D(f) ⊆ U` are the sections over `U` with `f` inverted. The statement is
kept in elementwise form (`Scheme.Modules.IsLocalizingOn`), so that it passes to submodules.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- Restriction of sections of a module along `V ≤ U`. -/
abbrev res {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op x

variable {M}

lemma res_res {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(M, U)) :
    M.res h' (M.res h x) = M.res (h'.trans h) x := by
  rw [res, res, res, ← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp]

@[simp]
lemma res_self {U : X.Opens} (x : Γ(M, U)) : M.res le_rfl x = x := by
  simp [res]

lemma res_smul {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) (x : Γ(M, U)) :
    M.res h (r • x) = X.presheaf.map (homOfLE h).op r • M.res h x :=
  M.map_smul (homOfLE h) r x

lemma res_injective_of_le {U V : X.Opens} (h : V ≤ U) (h' : U ≤ V) :
    Function.Injective (M.res h) := fun x y e ↦ by
  simpa [res_res] using congr(M.res h' $e)

variable (M) in
/-- Sections of `M` over each `D(f)`, `f` a function on `U`, are the sections over `U` with
`f` inverted. -/
structure IsLocalizingOn (U : X.Opens) : Prop where
  exists_lift (f : Γ(X, U)) (s : Γ(M, X.basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(M, U)), M.res (X.basicOpen_le f) t =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • s
  exists_torsion (f : Γ(X, U)) (t : Γ(M, U)) :
    M.res (X.basicOpen_le f) t = 0 → ∃ n : ℕ, f ^ n • t = 0

section Spec

variable {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent] {f : R}
  {D : (Spec R).Opens}

/-- Sections of a quasi-coherent module on `Spec R` over `D(f)` extend after multiplication by a
power of `f`. -/
lemma exists_res_eq_pow_smul (hD : D = PrimeSpectrum.basicOpen f) (s : Γ(N, D)) :
    ∃ (n : ℕ) (t : Γ(N, (⊤ : (Spec R).Opens))), N.res le_top t = f ^ n • s := by
  subst hD
  have hN : IsLocalizing (modulesSpecToSheaf.obj N) :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance
  let φ := ((modulesSpecToSheaf.obj N).obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom
  have : IsLocalizedModule (Submonoid.powers f) φ := hN f
  obtain ⟨⟨t, _, n, rfl⟩, ht⟩ := IsLocalizedModule.surj (Submonoid.powers f) φ s
  exact ⟨n, t, ht.symm⟩

/-- A section of a quasi-coherent module on `Spec R` that vanishes on `D(f)` is killed by a power
of `f`. -/
lemma exists_pow_smul_eq_zero (hD : D = PrimeSpectrum.basicOpen f) {t : Γ(N, (⊤ : (Spec R).Opens))}
    (ht : N.res (le_top : D ≤ ⊤) t = 0) : ∃ n : ℕ, f ^ n • t = 0 := by
  subst hD
  have hN : IsLocalizing (modulesSpecToSheaf.obj N) :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance
  let φ := ((modulesSpecToSheaf.obj N).obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom
  have : IsLocalizedModule (Submonoid.powers f) φ := hN f
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) φ (m := t)).mp ht
  exact ⟨n, hn⟩

end Spec

section Affine

variable {U : X.Opens} (hU : IsAffineOpen U)

/-- Functions on `U` pulled back to an open of `Spec Γ(X, U)` are their restrictions. -/
lemma appIso_inv_fromSpec (V : (Spec Γ(X, U)).Opens) (r : Γ(X, U)) (h : hU.fromSpec ''ᵁ V ≤ U) :
    (hU.fromSpec.appIso V).inv
        ((Spec Γ(X, U)).presheaf.map V.leTop.op ((Scheme.ΓSpecIso Γ(X, U)).inv r)) =
      X.presheaf.map (homOfLE h).op r := by
  apply (ConcreteCategory.bijective_of_isIso (hU.fromSpec.appIso V).hom).injective
  rw [Iso.inv_hom_id_apply, hU.fromSpec.appIso_hom', ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE, hU.fromSpec_app_self]
  simp [← Functor.map_comp]
  rfl

lemma restrictAppIso_hom_smul_fromSpec (V : (Spec Γ(X, U)).Opens) (r : Γ(X, U))
    (h : hU.fromSpec ''ᵁ V ≤ U) (x : Γ(M.restrict hU.fromSpec, V)) :
    dsimp% (M.restrictAppIso hU.fromSpec V).hom (r • x) =
      X.presheaf.map (homOfLE h).op r • (M.restrictAppIso hU.fromSpec V).hom x := by
  rw [Scheme.Modules.smul_Spec_def, ← appIso_inv_fromSpec hU V r h]
  exact smul_restrictAppIso_hom_apply _ _ _ _ _

include hU in
/-- A quasi-coherent module is localizing on every affine open set. -/
theorem isLocalizingOn_of_isAffineOpen [M.IsQuasicoherent] : M.IsLocalizingOn U := by
  let N := M.restrict hU.fromSpec
  have htop : hU.fromSpec ''ᵁ ⊤ = U := by simp
  let e (V : (Spec Γ(X, U)).Opens) := M.restrictAppIso hU.fromSpec V
  have hsmul (V : (Spec Γ(X, U)).Opens) (r : Γ(X, U)) (h : hU.fromSpec ''ᵁ V ≤ U) (x : Γ(N, V)) :
      (e V).hom (r • x) = X.presheaf.map (homOfLE h).op r • (e V).hom x :=
    restrictAppIso_hom_smul_fromSpec hU V r h x
  refine ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  all_goals
    let D : (Spec Γ(X, U)).Opens := PrimeSpectrum.basicOpen f
    have hD : hU.fromSpec ''ᵁ D = X.basicOpen f := hU.fromSpec_image_basicOpen f
    have hρ (x : Γ(N, (⊤ : (Spec Γ(X, U)).Opens))) :
        (e D).hom (N.res le_top x) = M.res (Scheme.Hom.image_mono _ le_top) ((e ⊤).hom x) :=
      map_restrictAppIso_hom_apply _ _ _ _
  · obtain ⟨n, t', h₁⟩ := exists_res_eq_pow_smul N (rfl : D = _) ((e D).inv (M.res hD.le s) :)
    have h₂ := congr((e D).hom $h₁.symm)
    rw [hsmul D _ (hD.le.trans (X.basicOpen_le f)), hρ, Iso.inv_hom_id_apply] at h₂
    refine ⟨n, M.res htop.ge ((e ⊤).hom t'), res_injective_of_le hD.le hD.ge ?_⟩
    rw [res_res, res_res, res_smul, ← h₂]
    simp only [← map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
  · let t' : Γ(N, (⊤ : (Spec Γ(X, U)).Opens)) := (e ⊤).inv (M.res htop.le t)
    have h₁ : N.res (le_top : D ≤ ⊤) t' = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (e D).hom).injective
      rw [map_zero, hρ, Iso.inv_hom_id_apply, res_res, ← res_res (X.basicOpen_le f) hD.le, ht]
      simp [res]
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero N (rfl : D = _) h₁
    refine ⟨n, res_injective_of_le htop.le htop.ge ?_⟩
    have h₂ := (hsmul ⊤ (f ^ n) htop.le t').symm.trans ((congrArg (e ⊤).hom hn).trans (map_zero _))
    rw [Iso.inv_hom_id_apply] at h₂
    rw [res_smul, h₂]
    simp [res]

end Affine

end AlgebraicGeometry.Scheme.Modules
