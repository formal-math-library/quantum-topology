/-
Effective descent of affine schemes along a faithfully flat morphism of affine schemes.
-/
import Canon.Lemmas.AffineGroup.Torsor.Effective
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Effective descent of affine schemes over an affine base

Let `π : W ⟶ V` be a faithfully flat morphism of affine schemes and `X` an affine scheme over `W`.
A descent datum on `X` is a map `q : W ×[V] X ⟶ X`, carrying a point over `w'` to a point over
`w`, that is over the first projection, is the identity on the diagonal and is transitive. Then
`X` is the base change of an affine scheme over `V` on which `q` becomes the identity.

## Main results

* `AlgebraicGeometry.exists_isPullback_of_transport`.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- Descent of affine schemes along a faithfully flat morphism of affine schemes is effective. -/
theorem exists_isPullback_of_transport {V W X : Scheme.{u}} [IsAffine V] [IsAffine W] [IsAffine X]
    {π : W ⟶ V} [Flat π] [Surjective π] (p : X ⟶ W) (q : pullback π (p ≫ π) ⟶ X)
    (hproj : q ≫ p = pullback.fst _ _)
    (hunit : pullback.lift p (𝟙 X) (Category.id_comp _).symm ≫ q = 𝟙 X)
    (htrans : ∀ {Z : Scheme.{u}} (w : Z ⟶ W) (wx : Z ⟶ pullback π (p ≫ π))
      (h : w ≫ π = (wx ≫ q) ≫ p ≫ π) (h' : w ≫ π = (wx ≫ pullback.snd _ _) ≫ p ≫ π),
      pullback.lift w (wx ≫ q) h ≫ q = pullback.lift w (wx ≫ pullback.snd _ _) h' ≫ q) :
    ∃ (X₀ : Scheme.{u}) (p₀ : X₀ ⟶ V) (c : X ⟶ X₀), IsAffine X₀ ∧ IsPullback c p p₀ π ∧
      q ≫ c = pullback.snd _ _ ≫ c := by
  let _ : Algebra Γ(V, ⊤) Γ(W, ⊤) := π.appTop.hom.toAlgebra
  let _ : Algebra Γ(W, ⊤) Γ(X, ⊤) := p.appTop.hom.toAlgebra
  let _ : Algebra Γ(V, ⊤) Γ(X, ⊤) := (p ≫ π).appTop.hom.toAlgebra
  have : IsScalarTower Γ(V, ⊤) Γ(W, ⊤) Γ(X, ⊤) := .of_algebraMap_eq' rfl
  let inl : Γ(W, ⊤) ⟶ CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let inr : Γ(X, ⊤) ⟶ CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hT : IsPullback (Spec.map inl ≫ W.isoSpec.inv) (Spec.map inr ≫ X.isoSpec.inv) π (p ≫ π) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct Γ(V, ⊤) Γ(W, ⊤) Γ(X, ⊤))).of_iso (Iso.refl _)
      W.isoSpec.symm X.isoSpec.symm V.isoSpec.symm (Category.id_comp _).symm
      (Category.id_comp _).symm (Scheme.isoSpec_inv_naturality π)
      (Scheme.isoSpec_inv_naturality (p ≫ π))
  set e := hT.isoPullback
  have hfst : e.hom ≫ pullback.fst _ _ = Spec.map inl ≫ W.isoSpec.inv := hT.isoPullback_hom_fst
  have hsnd : e.hom ≫ pullback.snd _ _ = Spec.map inr ≫ X.isoSpec.inv := hT.isoPullback_hom_snd
  obtain ⟨θ₀, hθ₀⟩ := Spec.map_surjective (e.hom ≫ q ≫ X.isoSpec.hom)
  have hq : e.hom ≫ q = Spec.map θ₀ ≫ X.isoSpec.inv := by simp [hθ₀]
  have hp : p.appTop ≫ θ₀ = inl := Spec.map_injective <| (cancel_mono W.isoSpec.inv).1 <| by
    rw [Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality, ← reassoc_of% hq, hproj,
      hfst]
  let θ : Γ(X, ⊤) →ₐ[Γ(W, ⊤)] Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤) :=
    { θ₀.hom with commutes' := fun r ↦ congr($(hp).hom r) }
  have hθ : Algebra.IsDescentDatum θ := by
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · let m : CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤)) ⟶ Γ(X, ⊤) :=
        CommRingCat.ofHom (Algebra.TensorProduct.lift (Algebra.ofId Γ(W, ⊤) Γ(X, ⊤))
          (AlgHom.id Γ(V, ⊤) Γ(X, ⊤)) fun _ _ ↦ Commute.all _ _).toRingHom
      have hl : inl ≫ m = p.appTop := by ext r; simp [inl, m, Algebra.ofId_apply]; rfl
      have hr : inr ≫ m = 𝟙 _ := by ext r; simp [inr, m]
      have hm : Spec.map m ≫ e.hom =
          X.isoSpec.inv ≫ pullback.lift p (𝟙 X) (Category.id_comp _).symm := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, hfst, ← Spec.map_comp_assoc, hl, Category.assoc,
            pullback.lift_fst, Scheme.isoSpec_inv_naturality]
        · rw [Category.assoc, hsnd, ← Spec.map_comp_assoc, hr, Category.assoc,
            pullback.lift_snd]
          simp
      have : θ₀ ≫ m = 𝟙 _ := Spec.map_injective <| (cancel_mono X.isoSpec.inv).1 <| by
        rw [Spec.map_comp, Category.assoc, ← hq, reassoc_of% hm, hunit]
        simp
      exact congr($(this).hom a)
    · let incl : Γ(W, ⊤) ⟶ CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤))) :=
        CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
      let incr : CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤)) ⟶
          CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤))) :=
        CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
      let Φ : CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤)) ⟶
          CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤))) :=
        CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id Γ(V, ⊤) Γ(W, ⊤))
          (θ.restrictScalars Γ(V, ⊤))).toRingHom
      let Ψ : CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤)) ⟶
          CommRingCat.of (Γ(W, ⊤) ⊗[Γ(V, ⊤)] (Γ(W, ⊤) ⊗[Γ(V, ⊤)] Γ(X, ⊤))) :=
        CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id Γ(V, ⊤) Γ(W, ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(V, ⊤)) (A := Γ(W, ⊤)))).toRingHom
      have hlΦ : inl ≫ Φ = incl := by ext r; simp [inl, Φ, incl]
      have hrΦ : inr ≫ Φ = θ₀ ≫ incr := by ext r; simp [inr, Φ, incr]; rfl
      have hlΨ : inl ≫ Ψ = incl := by ext r; simp [inl, Ψ, incl]
      have hrΨ : inr ≫ Ψ = inr ≫ incr := by ext r; simp [inr, Ψ, incr]
      let w := Spec.map incl ≫ W.isoSpec.inv
      let wx := Spec.map incr ≫ e.hom
      have h₁ : Spec.map Φ ≫ e.hom ≫ pullback.fst _ _ = w := by
        rw [hfst, ← Spec.map_comp_assoc, hlΦ]
      have h₂ : Spec.map Φ ≫ e.hom ≫ pullback.snd _ _ = wx ≫ q := by
        rw [hsnd, ← Spec.map_comp_assoc, hrΦ, Spec.map_comp, Category.assoc, ← hq,
          Category.assoc]
      have h₃ : Spec.map Ψ ≫ e.hom ≫ pullback.fst _ _ = w := by
        rw [hfst, ← Spec.map_comp_assoc, hlΨ]
      have h₄ : Spec.map Ψ ≫ e.hom ≫ pullback.snd _ _ = wx ≫ pullback.snd _ _ := by
        rw [hsnd, ← Spec.map_comp_assoc, hrΨ, Spec.map_comp, Category.assoc, ← hsnd,
          Category.assoc]
      have hw : w ≫ π = (wx ≫ q) ≫ p ≫ π := by
        rw [← h₁, ← h₂]; simp only [Category.assoc, pullback.condition]
      have hw' : w ≫ π = (wx ≫ pullback.snd _ _) ≫ p ≫ π := by
        rw [← h₃, ← h₄]; simp only [Category.assoc, pullback.condition]
      have hΦ : Spec.map Φ ≫ e.hom = pullback.lift w (wx ≫ q) hw :=
        pullback.hom_ext (by rw [Category.assoc, h₁, pullback.lift_fst])
          (by rw [Category.assoc, h₂, pullback.lift_snd])
      have hΨ : Spec.map Ψ ≫ e.hom = pullback.lift w (wx ≫ pullback.snd _ _) hw' :=
        pullback.hom_ext (by rw [Category.assoc, h₃, pullback.lift_fst])
          (by rw [Category.assoc, h₄, pullback.lift_snd])
      have : θ₀ ≫ Φ = θ₀ ≫ Ψ := Spec.map_injective <| (cancel_mono X.isoSpec.inv).1 <| by
        rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ← hq, reassoc_of% hΦ,
          reassoc_of% hΨ, htrans]
      exact congr($(this).hom a)
  have : Module.FaithfullyFlat Γ(V, ⊤) Γ(W, ⊤) := by
    have hf : π.appTop.hom.FaithfullyFlat := by
      rw [← flat_and_surjective_SpecMap_iff]
      have : Spec.map π.appTop = W.isoSpec.inv ≫ π ≫ V.isoSpec.hom := by
        rw [← Scheme.isoSpec_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [this]
      exact ⟨inferInstance, inferInstance⟩
    exact hf
  let B := Algebra.descended θ
  let val : CommRingCat.of B ⟶ Γ(X, ⊤) := CommRingCat.ofHom B.val.toRingHom
  have hB : IsPushout π.appTop (CommRingCat.ofHom (algebraMap Γ(V, ⊤) B)) p.appTop val := by
    let ε := (AlgEquiv.ofBijective _ hθ.bijective_lift).toRingEquiv.toCommRingCatIso
    refine (CommRingCat.isPushout_tensorProduct Γ(V, ⊤) Γ(W, ⊤) B).of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ε ?_ ?_ ?_ ?_
    · simp; rfl
    · simp
    · ext r; simp [ε, Algebra.ofId_apply]; rfl
    · ext b; simp [ε, val]
  have hinr : val ≫ θ₀ = val ≫ inr := by ext b; exact b.2
  refine ⟨Spec (.of B), Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) B)) ≫ V.isoSpec.inv,
    X.isoSpec.hom ≫ Spec.map val, inferInstance, ?_, ?_⟩
  · exact (isPullback_SpecMap_of_isPushout _ _ _ _ hB.flip).of_iso X.isoSpec.symm (Iso.refl _)
      W.isoSpec.symm V.isoSpec.symm (by simp) (by simp [Scheme.isoSpec_inv_naturality])
      (by simp) (Scheme.isoSpec_inv_naturality π)
  · rw [← cancel_epi e.hom, reassoc_of% hq, reassoc_of% hsnd, Iso.inv_hom_id_assoc,
      ← Spec.map_comp, ← Spec.map_comp, hinr]

end AlgebraicGeometry
