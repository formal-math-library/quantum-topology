/-
Lifting points of a chart affine and smooth over the stack of bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.FiniteUnion

/-!
# Lifting points of a smooth chart

If the morphism of a scheme to the stack of bundles is affine and smooth, then a bundle over a
nilpotent thickening of an affine scheme lifts every map of its restriction into the chart.

## Main results

* `ClassicalLanglands.BunG.exists_lift_of_isSchematicAt`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- **Lifting along nilpotent thickenings**: a bundle over a thickening of an affine scheme lifts
every map of its restriction into a chart affine and smooth over the stack. -/
theorem exists_lift_of_isSchematicAt {x : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hx : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) x) {T T₀ : Type u} [CommRing T]
    [Algebra k T] [CommRing T₀] [Algebra k T₀] (g : T →ₐ[k] T₀) (hg : Function.Surjective g)
    (hg' : IsNilpotent (RingHom.ker g))
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of T)).asOver (Spec (.of k)))}
    {Q₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of T₀)).asOver (Spec (.of k)))}
    (r : (⟨_, Q₀⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ⟨_, Q⟩)
    (hr : r.base = algHomEquivSpec g)
    (f₀ : (⟨_, Q₀⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ x) :
    ∃ f : (⟨_, Q⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ x, r ≫ f = f₀ := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  obtain ⟨d, φ, ψ, ⟨hd⟩, haff, hsm⟩ := hx ⟨_, Q⟩
  obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hd f₀ r
  replace hl₁ : l ≫ φ = f₀ := hl₁
  replace hl₂ : l ≫ ψ = r := hl₂
  let ψb : d.base.left ⟶ Spec (CommRingCat.of T) := (p.map ψ).left
  have : IsAffineHom ψb := haff
  have : Smooth ψb := hsm
  have : IsAffine d.base.left := isAffine_of_isAffineHom ψb
  let σ := d.base.left.isoSpec
  let lb : Spec (CommRingCat.of T₀) ⟶ d.base.left := l.base.left
  have hlb : lb ≫ ψb = Spec.map (CommRingCat.ofHom g.toRingHom) :=
    congrArg (·.left) ((congrArg Bun.Hom.base hl₂).trans hr)
  let a : CommRingCat.of T ⟶ Γ(d.base.left, ⊤) := Spec.preimage (σ.inv ≫ ψb)
  let b : Γ(d.base.left, ⊤) ⟶ CommRingCat.of T₀ := Spec.preimage (lb ≫ σ.hom)
  have hab : a ≫ b = CommRingCat.ofHom g.toRingHom := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc, σ.hom_inv_id_assoc,
      hlb])
  have ha : Smooth (Spec.map a) := by
    rw [Spec.map_preimage]
    infer_instance
  let := a.hom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : Algebra.Smooth T Γ(d.base.left, ⊤) :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 ha)
  let b' : Γ(d.base.left, ⊤) →ₐ[T] T₀ :=
    ⟨b.hom, fun t ↦ congrArg (fun v : CommRingCat.of T ⟶ CommRingCat.of T₀ ↦ v.hom t) hab⟩
  let s' : Γ(d.base.left, ⊤) →ₐ[T] T :=
    Algebra.FormallySmooth.liftOfSurjective b' (Algebra.ofId T T₀) hg hg'
  have hs₁ : a ≫ CommRingCat.ofHom s'.toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext s'.commutes)
  have hs₂ : CommRingCat.ofHom s'.toRingHom ≫ CommRingCat.ofHom g.toRingHom = b :=
    CommRingCat.hom_ext (RingHom.ext fun y ↦
      Algebra.FormallySmooth.liftOfSurjective_apply b' (Algebra.ofId T T₀) hg hg' y)
  let s : Spec (CommRingCat.of T) ⟶ d.base.left :=
    Spec.map (CommRingCat.ofHom s'.toRingHom) ≫ σ.inv
  have hsψ : s ≫ ψb = 𝟙 _ := by
    rw [Category.assoc, ← Spec.map_preimage (σ.inv ≫ ψb), ← Spec.map_comp, hs₁, Spec.map_id]
  let sB : (Spec (.of T)).asOver (Spec (.of k)) ⟶ d.base := Over.homMk s (by
    refine Eq.trans (congrArg (s ≫ ·) (Over.w (p.map ψ)).symm) ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hsψ).trans (Category.id_comp _)))
  obtain ⟨χ, hχ₁, hχ₂⟩ := (Functor.IsFiberedInGroupoids.existsUnique_lift (p := p) ψ (𝟙 _) sB
    (Over.OverMorphism.ext hsψ)).exists
  refine ⟨χ ≫ φ, ?_⟩
  have : r ≫ χ = l := by
    refine Functor.IsFiberedInGroupoids.hom_ext (p := p) ψ (Over.OverMorphism.ext ?_) ?_
    · rw [Functor.map_comp, Over.comp_left, hχ₁]
      change r.base.left ≫ s = lb
      refine (congrArg (· ≫ s) (congrArg (·.left) hr)).trans ?_
      change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom s'.toRingHom) ≫ σ.inv = lb
      rw [← Spec.map_comp_assoc, hs₂, Spec.map_preimage, Category.assoc, σ.hom_inv_id,
        Category.comp_id]
    · rw [Category.assoc, hχ₂, Category.comp_id, hl₂]
  rw [← Category.assoc, this, hl₁]

end ClassicalLanglands.BunG
