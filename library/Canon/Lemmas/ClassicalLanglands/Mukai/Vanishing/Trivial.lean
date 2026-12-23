import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Line bundles with sections in both directions

On an integral scheme, universally closed over a field, if the tensor product of two line bundles
is trivial and both have a non-zero global section, each of them is trivial.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [IsIntegral X] {L L' : X.Modules}

/-- A section of a line bundle on an integral scheme vanishing on a non-empty open is zero. -/
theorem eq_zero_of_res_eq_zero_of_nonempty (hL : L.IsInvertible) {W : X.Opens} [Nonempty W]
    (s : Γ(L, ⊤)) (h : L.res (le_top : W ≤ ⊤) s = 0) : s = 0 := by
  choose U hxU g hg using hL.exists_isGenerator
  let F : TopCat.Sheaf Ab X := ⟨_, L.isSheaf⟩
  refine F.eq_of_locally_eq' U ⊤ (fun x ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxU x⟩) s 0 fun x ↦ ?_
  refine Eq.trans ?_ (map_zero _).symm
  obtain ⟨f, hf⟩ := (hg x (U x) le_rfl).2 (L.res (le_top : U x ≤ ⊤) s)
  have : Nonempty (W ⊓ U x : X.Opens) := by
    obtain ⟨⟨w, hw⟩⟩ := ‹Nonempty W›
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter W.isOpen (U x).isOpen ⟨w, hw⟩ ⟨x, hxU x⟩
    exact ⟨⟨z, hz⟩⟩
  have hf₀ : f = 0 := by
    apply map_injective_of_isIntegral X (homOfLE (inf_le_right : W ⊓ U x ≤ U x))
    rw [map_zero]
    apply (hg x (W ⊓ U x) inf_le_right).1
    refine Eq.trans ?_ (zero_smul Γ(X, W ⊓ U x) _).symm
    have e := congrArg (L.res (inf_le_right : W ⊓ U x ≤ U x)) hf
    rw [res_smul, res_res, res_res, ← res_res (le_top : W ≤ ⊤) inf_le_left, h] at e
    exact e.trans (map_zero _)
  exact hf.symm.trans ((congrArg (fun r : Γ(X, U x) ↦ r • L.res le_rfl (g x)) hf₀).trans
    (zero_smul Γ(X, U x) _))

variable {k : Type u} [Field k] (c : X ⟶ Spec (.of k)) [UniversallyClosed c]

include c in
/-- **Trivial line bundles.** If `L ⊗ L'` is trivial and both factors have non-zero global
sections, then `L` is trivial. -/
theorem nonempty_iso_unit_of_tensorObj_iso_unit (hL : L.IsInvertible) (hL' : L'.IsInvertible)
    (e : tensorObj L L' ≅ SheafOfModules.unit X.ringCatSheaf) {s : Γ(L, ⊤)} (hs : s ≠ 0)
    {t : Γ(L', ⊤)} (ht : t ≠ 0) : Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  let := (isField_of_universallyClosed k c).toField
  let a : Γ(X, ⊤) := e.hom.app ⊤ (tensorProductSection L L' ⊤ (s ⊗ₜ t))
  have ha : a ≠ 0 := by
    intro ha
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨U, hxU, g, hg⟩ := hL.exists_isGenerator x
    obtain ⟨U', hxU', g', hg'⟩ := hL'.exists_isGenerator x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ ((U ⊓ U' : X.Opens) : Set X) from ⟨hxU, hxU'⟩) (U ⊓ U').isOpen
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have hV₁ : V ≤ U := fun y hy ↦ (hVU hy).1
    have hV₂ : V ≤ U' := fun y hy ↦ (hVU hy).2
    have := hL.isQuasicoherent
    have := hL'.isQuasicoherent
    have : IsIso (e.hom.app ⊤) := inferInstance
    have h₀ : tensorProductSection L L' ⊤ (s ⊗ₜ t) = 0 :=
      (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1 (ha.trans (map_zero _).symm)
    have h₁ : L.res (le_top : V ≤ ⊤) s ⊗ₜ[Γ(X, V)] L'.res (le_top : V ≤ ⊤) t = 0 := by
      apply (bijective_tensorProductSection L L' hV).1
      rw [← res_tensorProductSection_tmul, h₀, map_zero]
      exact map_zero _
    obtain ⟨f, hf⟩ := (hg V hV₁).2 (L.res (le_top : V ≤ ⊤) s)
    obtain ⟨f', hf'⟩ := (hg' V hV₂).2 (L'.res (le_top : V ≤ ⊤) t)
    let φ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, V) _ (L.res hV₁ g)) (hg V hV₁)
    let φ' := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, V) _ (L'.res hV₂ g'))
      (hg' V hV₂)
    have e₁ : TensorProduct.congr φ φ' (f ⊗ₜ f') = 0 := by
      rw [TensorProduct.congr_tmul]
      exact (congrArg₂ (· ⊗ₜ ·) hf hf').trans h₁
    have e₂ : f * f' = 0 := by
      have := congrArg (TensorProduct.lid Γ(X, V) Γ(X, V))
        ((TensorProduct.congr φ φ').injective (e₁.trans (map_zero _).symm))
      simpa using this
    rcases mul_eq_zero.1 e₂ with rfl | rfl
    · exact hs (eq_zero_of_res_eq_zero_of_nonempty hL (W := V) s (hf.symm.trans (zero_smul _ _)))
    · exact ht (eq_zero_of_res_eq_zero_of_nonempty hL' (W := V) t (hf'.symm.trans (zero_smul _ _)))
  refine ⟨(IsGenerator.exists_iso_unit (isGenerator_of_locally (z := s) fun x ↦ ?_)).choose⟩
  obtain ⟨U, hxU, g, hg⟩ := hL.exists_isGenerator x
  refine ⟨U, hxU, ?_⟩
  obtain ⟨f, hf⟩ := (hg U le_rfl).2 (L.res (le_top : U ≤ ⊤) s)
  dsimp only at hf
  rw [res_self] at hf
  have hu : IsUnit f := by
    refine isUnit_of_mul_isUnit_left (y := e.hom.app U (tensorProductSection L L' U
      (g ⊗ₜ L'.res (le_top : U ≤ ⊤) t))) ?_
    refine Eq.subst (motive := IsUnit) ?_ ((Ne.isUnit ha).map
      (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom)
    refine (res_app e.hom (le_top : U ≤ ⊤) _).trans ?_
    rw [res_tensorProductSection_tmul, ← hf, ← smul_tmul', tensorProductSection_smul]
    exact Hom.app_smul e.hom f _
  intro V hV
  rw [← hf, res_smul]
  simp only [smul_smul]
  exact (hg V hV).comp (IsUnit.isUnit_iff_mulRight_bijective.1 (hu.map _))

end AlgebraicGeometry.Scheme.Modules
