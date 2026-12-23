import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Spectra of algebras as schemes over the spectrum of the base ring

For a commutative ring `k` and a commutative `k`-algebra `A`, the spectrum of `A` is a scheme
over `Spec k`, with structure morphism `Spec.map` of the algebra map.  Morphisms over `Spec k`
between such spectra are the `k`-algebra maps in the other direction; in particular isomorphisms
over `Spec k` are the isomorphisms of `k`-algebras, and the sections of the structure morphism
are the `k`-algebra maps to `k`.

## Main results

* `AlgebraicGeometry.SpecOver.isoOfAlgEquiv`: an isomorphism of `k`-algebras gives an
  isomorphism of the spectra over `Spec k`.
* `AlgebraicGeometry.SpecOver.nonempty_algEquiv_of_iso`: the converse.
* `AlgebraicGeometry.SpecOver.sectionEquiv`: the sections of `Spec A → Spec k` correspond to the
  `k`-algebra maps `A → k`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.SpecOver

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The morphism `Spec A ⟶ Spec B` over `Spec k` given by a `k`-algebra map `B → A`. -/
noncomputable def homOfAlgHom (f : B →ₐ[k] A) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (f : B →+* A))) (by
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap])

/-- An isomorphism of `k`-algebras gives an isomorphism of their spectra over `Spec k`. -/
noncomputable def isoOfAlgEquiv (e : A ≃ₐ[k] B) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) where
  hom := homOfAlgHom (e.symm : B →ₐ[k] A)
  inv := homOfAlgHom (e : A →ₐ[k] B)
  hom_inv_id := by
    ext1
    simp only [homOfAlgHom, Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 2
    ext x
    simp
  inv_hom_id := by
    ext1
    simp only [homOfAlgHom, Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 2
    ext x
    simp

/-- The `k`-algebra map `B → A` of a morphism `Spec A ⟶ Spec B` over `Spec k`. -/
noncomputable def algHomOfHom
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))) : B →ₐ[k] A :=
  { (Spec.preimage f.left).hom with
    commutes' := fun r => by
      have h := Over.w f
      dsimp only [Over.mk_left, Over.mk_hom] at h
      rw [← Spec.map_preimage f.left, ← Spec.map_comp, Spec.map_inj] at h
      exact congrArg (fun g => g.hom r) h }

theorem homOfAlgHom_algHomOfHom
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))) :
    homOfAlgHom (algHomOfHom f) = f := by
  ext1
  simp only [homOfAlgHom, Over.homMk_left]
  exact Spec.map_preimage f.left

theorem algHomOfHom_homOfAlgHom (f : B →ₐ[k] A) : algHomOfHom (homOfAlgHom f) = f := by
  ext x
  show (Spec.preimage (Spec.map (CommRingCat.ofHom (f : B →+* A)))).hom x = f x
  rw [Spec.preimage_map]
  rfl

/-- Morphisms over `Spec k` between the spectra of two `k`-algebras correspond to the
`k`-algebra maps in the other direction. -/
noncomputable def homEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))) ≃ (B →ₐ[k] A) where
  toFun := algHomOfHom
  invFun := homOfAlgHom
  left_inv := homOfAlgHom_algHomOfHom
  right_inv := algHomOfHom_homOfAlgHom

theorem homOfAlgHom_comp {C : Type u} [CommRing C] [Algebra k C] (f : B →ₐ[k] A)
    (g : C →ₐ[k] B) : homOfAlgHom (f.comp g) = homOfAlgHom f ≫ homOfAlgHom g := by
  ext1
  simp only [homOfAlgHom, Over.comp_left, Over.homMk_left]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem homOfAlgHom_id : homOfAlgHom (AlgHom.id k A) = 𝟙 _ := by
  ext1
  simp only [homOfAlgHom, Over.id_left, Over.homMk_left, Over.mk_left]
  rw [← Spec.map_id]
  rfl

/-- An isomorphism over `Spec k` of the spectra of two `k`-algebras comes from an isomorphism
of `k`-algebras. -/
theorem nonempty_algEquiv_of_iso
    (i : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))) : Nonempty (A ≃ₐ[k] B) := by
  refine ⟨AlgEquiv.ofAlgHom (algHomOfHom i.inv) (algHomOfHom i.hom) ?_ ?_⟩
  · apply homEquiv.symm.injective
    show homOfAlgHom _ = homOfAlgHom _
    rw [homOfAlgHom_comp, homOfAlgHom_algHomOfHom, homOfAlgHom_algHomOfHom, homOfAlgHom_id,
      i.inv_hom_id]
  · apply homEquiv.symm.injective
    show homOfAlgHom _ = homOfAlgHom _
    rw [homOfAlgHom_comp, homOfAlgHom_algHomOfHom, homOfAlgHom_algHomOfHom, homOfAlgHom_id,
      i.hom_inv_id]

/-- The spectra of two `k`-algebras are isomorphic over `Spec k` exactly when the algebras are
isomorphic. -/
theorem nonempty_iso_iff :
    Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))) ↔ Nonempty (A ≃ₐ[k] B) :=
  ⟨fun ⟨i⟩ => nonempty_algEquiv_of_iso i, fun ⟨e⟩ => ⟨isoOfAlgEquiv e⟩⟩

/-- The sections of the structure morphism `Spec A ⟶ Spec k` correspond to the `k`-algebra maps
from `A` to `k`. -/
noncomputable def sectionEquiv :
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ≃ (A →ₐ[k] k) where
  toFun s :=
    { (Spec.preimage s.left).hom with
      commutes' := fun r => by
        have h := Over.w s
        dsimp only [Over.mk_left, Over.mk_hom] at h
        rw [← Spec.map_preimage s.left, ← Spec.map_comp] at h
        have h' := Spec.map_injective (h.trans (Spec.map_id _).symm)
        exact congrArg (fun g => g.hom r) h' }
  invFun f := Over.homMk (Spec.map (CommRingCat.ofHom (f : A →+* k))) (by
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap, ← Spec.map_id]
    rfl)
  left_inv s := by
    ext1
    simp only [Over.homMk_left]
    exact Spec.map_preimage s.left
  right_inv f := by
    ext x
    show (Spec.preimage (Spec.map (CommRingCat.ofHom (f : A →+* k)))).hom x = f x
    rw [Spec.preimage_map]
    rfl

end AlgebraicGeometry.SpecOver
