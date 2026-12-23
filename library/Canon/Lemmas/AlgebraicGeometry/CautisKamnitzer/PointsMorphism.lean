/-
Morphisms of schemes over `ℂ` from natural maps of points.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Mathlib.AlgebraicGeometry.Cover.Open

/-!
# Morphisms from natural maps of points

A family of maps between the points of two schemes over `ℂ` in all `ℂ`-algebras, compatible with
the maps of algebras, comes from a unique morphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace AlgebraicGeometry

variable {Y Y' : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}

/-- Two morphisms with equal composites with all affine points are equal. -/
theorem eq_of_forall_spec_comp_eq {π π' : Y ⟶ Y'}
    (h : ∀ (R : CommRingCat.{0}) (t : Spec R ⟶ Y), t ≫ π = t ≫ π') : π = π' :=
  Y.affineCover.hom_ext _ _ fun _ => h _ _

theorem complexAlgebraPoints_eq_of_algebra_eq {R : Type} [CommRing R]
    (T : ∀ (A : Type) [CommRing A] [Algebra ℂ A], complexAlgebraPoints p A → complexAlgebraPoints p' A)
    (i j : Algebra ℂ R) (hij : i = j) (g : @complexAlgebraPoints Y p R _ i) (g' : @complexAlgebraPoints Y p R _ j)
    (e : g.1 = g'.1) : (@T R _ i g).1 = (@T R _ j g').1 := by
  subst hij
  rw [Subtype.ext e]

/-- A natural map of points comes from a morphism over `ℂ`. -/
theorem exists_hom_of_natural
    (T : ∀ (A : Type) [CommRing A] [Algebra ℂ A], complexAlgebraPoints p A → complexAlgebraPoints p' A)
    (hT : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
      (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p B),
      g'.1 = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.1 →
        (T B g').1 = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (T A g).1) :
    ∃ π : Y ⟶ Y', π ≫ p' = p ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A), (T A g).1 = g.1 ≫ π := by
  let alg (R : CommRingCat.{0}) (t : Spec R ⟶ Y) : Algebra ℂ R :=
    (Spec.preimage (t ≫ p)).hom.toAlgebra
  have hmem (R : CommRingCat.{0}) (t : Spec R ⟶ Y) :
      t ≫ p = Spec.map (CommRingCat.ofHom (@algebraMap ℂ R _ _ (alg R t))) := by
    change t ≫ p = Spec.map (CommRingCat.ofHom (Spec.preimage (t ≫ p)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let F (R : CommRingCat.{0}) (t : Spec R ⟶ Y) : Spec R ⟶ Y' :=
    (@T R _ (alg R t) ⟨t, hmem R t⟩).1
  have hnat {R S : CommRingCat.{0}} (φ : R ⟶ S) (t : Spec R ⟶ Y) :
      F S (Spec.map φ ≫ t) = Spec.map φ ≫ F R t := by
    let := alg R t
    let := alg S (Spec.map φ ≫ t)
    let f : R →ₐ[ℂ] S :=
      { φ.hom with
        commutes' := fun r => by
          have h : Spec.preimage ((Spec.map φ ≫ t) ≫ p) = Spec.preimage (t ≫ p) ≫ φ :=
            Spec.map_injective (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage,
              Category.assoc])
          exact (congrArg (fun ψ : CommRingCat.of ℂ ⟶ S => ψ.hom r) h).symm }
    exact hT R S f ⟨t, hmem R t⟩ ⟨Spec.map φ ≫ t, hmem S _⟩ rfl
  have hF (A : Type) [CommRing A] [i : Algebra ℂ A] (g : complexAlgebraPoints p A) :
      (T A g).1 = F (.of A) g.1 := by
    refine complexAlgebraPoints_eq_of_algebra_eq T i (alg (.of A) g.1)
      (Algebra.algebra_ext _ _ fun r => ?_)
      g ⟨g.1, hmem _ _⟩ rfl
    have h : Spec.preimage (g.1 ≫ p) = CommRingCat.ofHom (algebraMap ℂ A) :=
      Spec.map_injective (by rw [Spec.map_preimage]; exact g.2)
    exact (congrArg (fun ψ : CommRingCat.of ℂ ⟶ CommRingCat.of A => ψ.hom r) h).symm
  let 𝒰 := Y.affineCover
  -- maps out of affine schemes into two charts with the same image in `Y`
  have hcompat {R : CommRingCat.{0}} (i j : 𝒰.I₀) (a : Spec R ⟶ 𝒰.X i) (b : Spec R ⟶ 𝒰.X j)
      (h : a ≫ 𝒰.f i = b ≫ 𝒰.f j) : a ≫ F _ (𝒰.f i) = b ≫ F _ (𝒰.f j) := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
    exact (hnat φ (𝒰.f i)).symm.trans ((congrArg (F R) h).trans (hnat ψ (𝒰.f j)))
  let π : Y ⟶ Y' := 𝒰.glueMorphisms (fun i => F _ (𝒰.f i)) fun i j =>
    eq_of_forall_spec_comp_eq fun R t => by
      refine (Category.assoc _ _ _).symm.trans ((hcompat i j _ _ ?_).trans (Category.assoc _ _ _))
      exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)
  have hι (i : 𝒰.I₀) : 𝒰.f i ≫ π = F _ (𝒰.f i) := 𝒰.ι_glueMorphisms _ _ i
  have hπ (R : CommRingCat.{0}) (t : Spec R ⟶ Y) : F R t = t ≫ π := by
    refine Scheme.Cover.hom_ext (𝒰.pullback₁ t) _ _ fun i => eq_of_forall_spec_comp_eq fun S s => ?_
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ (𝒰.pullback₁ t).f i)
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (s ≫ pullback.snd t (𝒰.f i))
    have h : Spec.map φ ≫ t = Spec.map ψ ≫ 𝒰.f i :=
      (congrArg (· ≫ t) hφ).trans ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
        pullback.condition).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ 𝒰.f i) hψ.symm))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F R t) hφ.symm).trans
      ((hnat φ t).symm.trans ((congrArg (F S) h).trans ((hnat ψ _).trans
        ((congrArg (Spec.map ψ ≫ ·) (hι i).symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ π) h.symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (· ≫ (t ≫ π)) hφ).trans (Category.assoc _ _ _))))))))))
  refine ⟨π, 𝒰.hom_ext _ _ fun i => ?_, fun A _ _ g => (hF A g).trans (hπ _ g.1)⟩
  rw [← Category.assoc, hι]
  exact (@T _ _ (alg _ (𝒰.f i)) ⟨𝒰.f i, hmem _ (𝒰.f i)⟩).2.trans (hmem _ (𝒰.f i)).symm

/-- Morphisms over `ℂ` with equal effect on all points are equal. -/
theorem eq_of_forall_complexAlgebraPoints {π π' : Y ⟶ Y'}
    (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A), g.1 ≫ π = g.1 ≫ π') :
    π = π' :=
  eq_of_forall_spec_comp_eq fun R t => by
    let := (Spec.preimage (t ≫ p)).hom.toAlgebra
    exact h R ⟨t, by
      change t ≫ p = Spec.map (CommRingCat.ofHom (Spec.preimage (t ≫ p)).hom)
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩

end AlgebraicGeometry
