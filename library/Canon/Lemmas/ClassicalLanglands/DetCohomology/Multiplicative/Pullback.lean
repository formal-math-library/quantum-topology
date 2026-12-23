import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Inverse images of short exact sequences with locally split end

A short exact sequence of quasi-coherent modules whose last term has projective sections on
affine opens splits on affine opens, so its inverse image along any morphism is short exact.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N M' N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module S M']
  [AddCommGroup N'] [Module S N'] {u : M →+ M'} {v : N →+ N'}

/-- The base change of a map with a retraction is injective. -/
theorem injective_of_retraction (hu : φ.IsBaseChangeMap u) (hv : φ.IsBaseChangeMap v)
    (a : M →ₗ[R] N) (r : N →ₗ[R] M) (hr : ∀ x, r (a x) = x) (b : M' →ₗ[S] N')
    (hb : ∀ x, b (u x) = v (a x)) : Function.Injective b := by
  obtain ⟨r', hr', -⟩ := hv.existsUnique M' (u.comp r.toAddMonoidHom) fun c x => by
    simp [hu.map_smul]
  have h : r'.comp b = LinearMap.id := hu.hom_ext fun x => by
    simp [hb, hr', hr]
  exact Function.LeftInverse.injective (g := r') (LinearMap.congr_fun h)

end RingHom.IsBaseChangeMap

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The inverse image of a short exact sequence of quasi-coherent modules is short exact if the
last term has projective sections on affine opens. -/
theorem shortExact_map_pullback [(pullback g).PreservesZeroMorphisms]
    {T : ShortComplex Y.Modules} (hT : T.ShortExact) [T.X₁.IsQuasicoherent]
    [T.X₂.IsQuasicoherent] [T.X₃.IsQuasicoherent]
    (hproj : ∀ U : Y.affineOpens, Module.Projective Γ(Y, U.1) Γ(T.X₃, U.1)) :
    (T.map (pullback g)).ShortExact := by
  have := hT.mono_f
  have := hT.epi_g
  have : PreservesColimitsOfSize.{0, 0} (pullback g) :=
    (pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  have : Epi (T.map (pullback g)).g := inferInstanceAs (Epi ((pullback g).map T.g))
  have hex : (T.map (pullback g)).Exact :=
    hT.exact.map_of_epi_of_preservesCokernel _ inferInstance inferInstance
  refine { exact := hex, mono_f := ?_, epi_g := inferInstance }
  refine Preadditive.mono_of_cancel_zero _ fun {P} ψ hψ ↦ hom_ext _ _ fun V ↦ ?_
  ext s
  choose W hW hW₁ using fun x : V ↦ show ∃ W : X.Opens, IsAffineOpen W ∧ x.1 ∈ W ∧ W ≤ V ∧
      ∃ U : Y.Opens, IsAffineOpen U ∧ W ≤ g ⁻¹ᵁ U by
    obtain ⟨U, hU, hxU, -⟩ :=
      Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens (show g x.1 ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (show x.1 ∈ V ⊓ g ⁻¹ᵁ U from ⟨x.2, hxU⟩)
    exact ⟨W, hW, hxW, hle.trans inf_le_left, U, hU, hle.trans inf_le_right⟩
  let F : TopCat.Sheaf Ab X := ⟨_, ((pullback g).obj T.X₁).isSheaf⟩
  refine F.eq_of_locally_eq' W V (fun x ↦ homOfLE (hW₁ x).2.1)
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW₁ ⟨x, hx⟩).1⟩) _ _ fun x ↦ ?_
  obtain ⟨U, hU, hWU⟩ := (hW₁ x).2.2
  refine (res_app ψ (hW₁ x).2.1 s).trans (Eq.trans ?_ (res_app (0 : P ⟶ _) (hW₁ x).2.1 s).symm)
  let a : Γ(T.X₁, U) →ₗ[Γ(Y, U)] Γ(T.X₂, U) :=
    { toFun := T.f.app U, map_add' := map_add _, map_smul' := Hom.app_smul _ }
  let c : Γ(T.X₂, U) →ₗ[Γ(Y, U)] Γ(T.X₃, U) :=
    { toFun := T.g.app U, map_add' := map_add _, map_smul' := Hom.app_smul _ }
  let b : Γ((pullback g).obj T.X₁, W x) →ₗ[Γ(X, W x)] Γ((pullback g).obj T.X₂, W x) :=
    { toFun := ((pullback g).map T.f).app (W x)
      map_add' := map_add _
      map_smul' := Hom.app_smul _ }
  have := hproj ⟨U, hU⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property c LinearMap.id
    (app_surjective_of_epi hU T.g)
  have hac : Function.Exact a c := fun y =>
    ⟨fun hy => exists_app_eq_of_exact hT.exact U y hy, by
      rintro ⟨z, rfl⟩
      exact congr(($(T.zero)).app U z)⟩
  have htfae := Function.Exact.split_tfae hac (app_injective_of_mono T.f U)
    (app_surjective_of_epi hU T.g)
  have h01 : (∃ l, c ∘ₗ l = LinearMap.id) ↔ ∃ l, l ∘ₗ a = LinearMap.id := htfae.out 0 1
  obtain ⟨r, hr⟩ := h01.1 ⟨σ, hσ⟩
  have hinj : Function.Injective b :=
    RingHom.IsBaseChangeMap.injective_of_retraction
      (isBaseChangeMap_pullbackSection g T.X₁ hU (hW x) hWU)
      (isBaseChangeMap_pullbackSection g T.X₂ hU (hW x) hWU)
      a r (LinearMap.congr_fun hr) b fun m ↦ pullbackSection_naturality T.f hWU m
  apply hinj
  exact congr(($hψ).app (W x) (P.res (hW₁ x).2.1 s)).trans (map_zero b).symm

end AlgebraicGeometry.Scheme.Modules
