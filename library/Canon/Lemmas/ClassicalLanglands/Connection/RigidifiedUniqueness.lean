import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.ProductFunctions

/-!
# Rigidified invertible modules have no automorphisms

On `A × T`, for an abelian variety `A`, two isomorphisms of invertible modules which agree along a
section of the second projection are equal: their quotient is a function of `T`, equal to `1`.

## Main results

* `ClassicalLanglands.iso_eq_of_pullback_map_eq`: the rigidity.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]

omit [GrpObj A] in
/-- Along a section of the projection, a function pulled back from `T` is that function. -/
theorem appLE_pullGlobal (σ : T ⟶ A ⊗ T) (hσ : σ ≫ snd A T = 𝟙 T) {V : (A ⊗ T).left.Opens}
    {W : T.left.Opens} (h : W ≤ σ.left ⁻¹ᵁ V) (c : Γ(T.left, ⊤)) :
    σ.left.appLE V W h (pullGlobal V c) =
      T.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op c := by
  change ((snd A T).left.appLE ⊤ V _ ≫ σ.left.appLE V W h) c = _
  rw [Scheme.Hom.appLE_comp_appLE]
  have e : ∀ (q : T.left ⟶ T.left) (_ : q = 𝟙 _) (hq : W ≤ q ⁻¹ᵁ ⊤),
      q.appLE ⊤ W hq c = T.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op c := by
    rintro q rfl hq
    simp [Scheme.Hom.appLE]
  exact e _ (by rw [← Over.comp_left, hσ, Over.id_left]) _

/-- Isomorphisms of invertible modules on `A × T` agreeing along a section of the projection are
equal. -/
theorem iso_eq_of_pullback_map_eq [IsAlgClosed k] [IsAbelianVariety A]
    {N N' : (A ⊗ T).left.Modules} (hN : Scheme.Modules.IsInvertible N) (σ : T ⟶ A ⊗ T)
    (hσ : σ ≫ snd A T = 𝟙 T) {φ ψ : N ≅ N'}
    (h : (Scheme.Modules.pullback σ.left).map φ.hom = (Scheme.Modules.pullback σ.left).map ψ.hom) :
    φ = ψ := by
  let θ : N ⟶ N := φ.hom ≫ ψ.inv
  have hθ : (Scheme.Modules.pullback σ.left).map θ = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_comp, h, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  obtain ⟨f, hf⟩ := Scheme.Modules.exists_eq_smul_of_linear (a := fun W => (θ.app W).hom) hN
    (fun i s => (ConcreteCategory.congr_hom (θ.mapPresheaf.naturality (homOfLE i).op) s).symm)
    (fun W r s => Scheme.Modules.Hom.app_smul θ r s)
  obtain ⟨c, hc⟩ := IsAbelianVariety.bijective_app_snd (A := A) T ⊤ |>.2 f
  rw [Scheme.Hom.app_eq_appLE] at hc
  have hc1 : c = 1 := by
    choose U hxU e he using fun x => hN.exists_isGenerator (σ.left x)
    refine T.left.sheaf.eq_of_locally_eq' (fun x => σ.left ⁻¹ᵁ U x) ⊤ (fun x => homOfLE le_top)
      (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) c 1 fun x => ?_
    change T.left.presheaf.map (homOfLE (le_top : σ.left ⁻¹ᵁ U x ≤ ⊤)).op c =
      T.left.presheaf.map (homOfLE (le_top : σ.left ⁻¹ᵁ U x ≤ ⊤)).op 1
    rw [map_one]
    have hg := (he x).pullbackSection σ.left hN.isQuasicoherent
    refine (hg (σ.left ⁻¹ᵁ U x) le_rfl).1 ?_
    simp only [Scheme.Modules.res_self]
    have e₁ := Scheme.Modules.pullbackSection_naturality (f := σ.left) θ
      (le_refl (σ.left ⁻¹ᵁ U x)) (e x)
    rw [hθ, show θ.app (U x) (e x) = _ from hf (U x) (e x), ← hc,
      Scheme.Modules.pullbackSection_smul] at e₁
    rw [one_smul]
    refine Eq.trans ?_ e₁.symm
    congr 1
    have e₂ := appLE_pullGlobal σ hσ (le_refl (σ.left ⁻¹ᵁ U x)) c
    refine e₂.symm.trans (congrArg _ ?_)
    exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (snd A T).left _
      (homOfLE (le_top : U x ≤ ⊤)).op) c).symm
  have hid : θ = 𝟙 N := by
    ext W s
    refine (hf W s).trans ?_
    rw [← hc, hc1, map_one, map_one, one_smul]
    rfl
  exact Iso.ext ((cancel_mono ψ.inv).1 (hid.trans ψ.hom_inv_id.symm))

end ClassicalLanglands

end
