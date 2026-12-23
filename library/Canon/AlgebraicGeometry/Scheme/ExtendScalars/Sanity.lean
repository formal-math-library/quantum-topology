import Canon.AlgebraicGeometry.Scheme.ExtendScalars
import Canon.AlgebraicGeometry.Scheme.FunctorOfPoints
import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for `AlgebraicGeometry.Scheme.valuedPoints` and `AlgebraicGeometry.Scheme.extendScalars`

The `K`-valued points of an affine scheme `Spec A` over `F` are the homomorphisms of `F`-algebras
`A → K`; those of the affine line are the elements of `K`; the point `Spec F` has exactly one
`K`-valued point, and `Spec ℂ` has no `ℝ`-valued point. Extension of scalars sends `Spec A` to
`Spec (A ⊗_F K)` and `Spec F` to `Spec K`, does nothing for `K = F`, and is transitive. The
`L`-valued points of `G_K` are the `L`-valued points of `G`, so that the extension of `Spec ℂ`
from `ℝ` to `ℂ` has exactly two `ℂ`-valued points.
-/

namespace AlgebraicGeometry.Scheme.valuedPoints

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

section Affine

variable {F : Type u} [Field F] (A K : Type u) [CommRing A] [Algebra F A] [CommRing K]
  [Algebra F K]

/-- The homomorphism of `F`-algebras `A → K` of a `K`-valued point of `Spec A`. -/
noncomputable def toAlgHom
    (a : valuedPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F A)))) K) : A →ₐ[F] K :=
  { toRingHom := (Spec.preimage a.left).hom
    commutes' := fun r => by
      have h : Spec.map (CommRingCat.ofHom (algebraMap F A) ≫ Spec.preimage a.left) =
          Spec.map (CommRingCat.ofHom (algebraMap F K)) := by
        rw [Spec.map_comp, Spec.map_preimage]
        exact Over.w a
      exact congrArg (fun f : CommRingCat.of F ⟶ CommRingCat.of K => f.hom r)
        (Spec.map_injective h) }

/-- The `K`-valued point `Spec φ` of `Spec A` given by a homomorphism of `F`-algebras
`φ : A → K`. -/
noncomputable def ofAlgHom (φ : A →ₐ[F] K) :
    valuedPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F A)))) K :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => φ.commutes r))

/-- The `K`-valued points of the affine scheme `Spec A` over `F` are the homomorphisms of
`F`-algebras `A → K`. -/
noncomputable def algHomEquiv :
    valuedPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F A)))) K ≃ (A →ₐ[F] K) where
  toFun := toAlgHom A K
  invFun := ofAlgHom A K
  left_inv a := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (Spec.preimage a.left).hom) = a.left
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  right_inv φ := by
    apply AlgHom.ext
    intro x
    show (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom x = φ x
    rw [Spec.preimage_map]
    rfl

/-- The underlying morphism of schemes of the point of a homomorphism `φ` is `Spec φ`. -/
theorem algHomEquiv_symm_left (φ : A →ₐ[F] K) :
    ((algHomEquiv A K).symm φ).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

end Affine

section General

variable {F : Type u} [Field F]

/-- A `K`-valued point is a morphism of schemes `Spec K ⟶ G` whose composite with the structure
morphism of `G` is the morphism `Spec K ⟶ Spec F` of the algebra map. -/
theorem left_comp_hom (G : Over (Spec (.of F))) (K : Type u) [CommRing K] [Algebra F K]
    (a : valuedPoints G K) :
    a.left ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap F K)) :=
  Over.w a

/-- Two `K`-valued points with the same underlying morphism of schemes are equal. -/
theorem ext_left (G : Over (Spec (.of F))) (K : Type u) [CommRing K] [Algebra F K]
    (a b : valuedPoints G K) (h : a.left = b.left) : a = b :=
  Over.OverMorphism.ext h

/-- The point `Spec F` has a `K`-valued point for every `K`. -/
theorem nonempty_point (K : Type u) [CommRing K] [Algebra F K] :
    Nonempty (valuedPoints (Over.mk (𝟙 (Spec (.of F)))) K) :=
  ⟨Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap F K))) (Category.comp_id _)⟩

/-- The point `Spec F` has at most one `K`-valued point. -/
theorem subsingleton_point (K : Type u) [CommRing K] [Algebra F K] :
    Subsingleton (valuedPoints (Over.mk (𝟙 (Spec (.of F)))) K) := by
  refine ⟨fun a b => ext_left _ K a b ?_⟩
  have ha : a.left ≫ 𝟙 _ = _ := left_comp_hom (Over.mk (𝟙 (Spec (.of F)))) K a
  have hb : b.left ≫ 𝟙 _ = _ := left_comp_hom (Over.mk (𝟙 (Spec (.of F)))) K b
  rw [Category.comp_id] at ha hb
  rw [ha, hb]

/-- The `K`-valued points of `G` are the value at `Spec K` of the functor of points of `G`. -/
theorem eq_functorOfPointsOver (G : Over (Spec (.of F))) (K : Type u) [CommRing K] [Algebra F K] :
    valuedPoints G K = (functorOfPointsOver G).obj
      (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))))) :=
  rfl

end General

section Examples

open Polynomial

/-- The `K`-valued points of the affine line `Spec F[X]` are the elements of `K`: a point is
sent to the image of the coordinate `X`. -/
noncomputable def affineLineEquiv {F : Type u} [Field F] (K : Type u) [CommRing K] [Algebra F K] :
    valuedPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F F[X])))) K ≃ K :=
  (algHomEquiv F[X] K).trans
    { toFun := fun φ => φ X
      invFun := fun r => aeval r
      left_inv := fun _ => Polynomial.algHom_ext (aeval_X _)
      right_inv := fun r => aeval_X r }

/-- The point of the affine line with coordinate `r` is `Spec` of the evaluation at `r`. -/
theorem affineLineEquiv_symm_left {F : Type u} [Field F] (K : Type u) [CommRing K] [Algebra F K]
    (r : K) :
    ((affineLineEquiv (F := F) K).symm r).left =
      Spec.map (CommRingCat.ofHom (aeval (R := F) r).toRingHom) :=
  rfl

/-- The scheme `Spec ℂ` over `ℝ` has no `ℝ`-valued point: there is no homomorphism of
`ℝ`-algebras from `ℂ` to `ℝ`. -/
theorem isEmpty_real_spec_complex :
    IsEmpty (valuedPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) ℝ) := by
  refine ⟨fun a => ?_⟩
  have h : algHomEquiv ℂ ℝ a Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  nlinarith [sq_nonneg (algHomEquiv ℂ ℝ a Complex.I)]

/-- The scheme `Spec ℂ` over `ℝ` has exactly two `ℂ`-valued points, given by the identity and by
complex conjugation. -/
theorem card_complex_spec_complex :
    Nat.card (valuedPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) ℂ) = 2 := by
  rw [Nat.card_congr (algHomEquiv ℂ ℂ), Nat.card_eq_two_iff]
  refine ⟨AlgHom.id ℝ ℂ, Complex.conjAe, fun h => ?_, ?_⟩
  · have h1 : Complex.I = (starRingEnd ℂ) Complex.I :=
      congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f Complex.I) h
    rw [Complex.conj_I] at h1
    have h2 := congrArg Complex.im h1
    norm_num at h2
  · ext f
    simpa using Complex.real_algHom_eq_id_or_conj f

end Examples

end AlgebraicGeometry.Scheme.valuedPoints

namespace AlgebraicGeometry.Scheme.extendScalars

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

section General

variable (F K : Type u) [Field F] [CommRing K] [Algebra F K]

/-- The underlying scheme of `G_K` is the fibre product of `G` and `Spec K` over `Spec F`. -/
theorem obj_left (G : Over (Spec (.of F))) : ((extendScalars F K).obj G).left =
    pullback G.hom (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
  rfl

/-- The structure morphism of `G_K` is the second projection of the fibre product. -/
theorem obj_hom (G : Over (Spec (.of F))) : ((extendScalars F K).obj G).hom =
    pullback.snd G.hom (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
  rfl

/-- The morphism induced on the extensions of scalars lies over the given morphism. -/
theorem map_left_fst {G H : Over (Spec (.of F))} (g : G ⟶ H) :
    ((extendScalars F K).map g).left ≫
        pullback.fst H.hom (Spec.map (CommRingCat.ofHom (algebraMap F K))) =
      pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap F K))) ≫ g.left :=
  pullback.lift_fst _ _ _

/-- For an affine scheme `Spec A` over `F`, the scheme `(Spec A)_K` is `Spec (A ⊗_F K)`, a scheme
over `K` through the homomorphism `K → A ⊗_F K`. -/
theorem nonempty_iso_spec (A : Type u) [CommRing A] [Algebra F A] :
    Nonempty ((extendScalars F K).obj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F A)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[F] A ⊗[F] K).toRingHom))) :=
  ⟨Over.isoMk (pullbackSpecIso F A K) (by
    change (pullbackSpecIso F A K).hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[F] A ⊗[F] K).toRingHom) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap F A)))
        (Spec.map (CommRingCat.ofHom (algebraMap F K)))
    rw [← cancel_epi (pullbackSpecIso F A K).inv]
    simp)⟩

/-- The extension of scalars of the point `Spec F` is the point `Spec K`. -/
theorem nonempty_iso_point :
    Nonempty ((extendScalars F K).obj (Over.mk (𝟙 (Spec (.of F)))) ≅
      Over.mk (𝟙 (Spec (.of K)))) :=
  ⟨Over.isoMk (@asIso _ _ _ _ (pullback.snd (𝟙 (Spec (.of F)))
    (Spec.map (CommRingCat.ofHom (algebraMap F K))))
      (pullback_snd_iso_of_left_iso _ _)) (by
      change pullback.snd _ _ ≫ 𝟙 _ = pullback.snd _ _
      exact Category.comp_id _)⟩

/-- Extending the scalars from `F` to `F` does nothing. -/
theorem nonempty_iso_self (G : Over (Spec (.of F))) :
    Nonempty ((extendScalars F F).obj G ≅ G) := by
  have key : ∀ f : Spec (.of F) ⟶ Spec (.of F), f = 𝟙 _ →
      Nonempty ((Over.pullback f).obj G ≅ G) := by
    rintro f rfl
    exact ⟨Over.pullbackId.app G⟩
  exact key _ (Spec.map_id _)

end General

section Tower

variable (F K L : Type u) [Field F] [Field K] [Algebra F K] [CommRing L] [Algebra F L]
  [Algebra K L] [IsScalarTower F K L]

/-- For a tower `F → K → L` the morphism `Spec L ⟶ Spec F` factors through `Spec K`. -/
theorem spec_map_comp : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap F K)) =
      Spec.map (CommRingCat.ofHom (algebraMap F L)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- Extension of scalars is transitive: `(G_K)_L` is `G_L`. -/
theorem nonempty_iso_comp (G : Over (Spec (.of F))) :
    Nonempty ((extendScalars K L).obj ((extendScalars F K).obj G) ≅ (extendScalars F L).obj G) := by
  have key : ∀ f : Spec (.of L) ⟶ Spec (.of F),
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap F K)) = f →
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F K)))).obj G) ≅
          (Over.pullback f).obj G) := by
    rintro f rfl
    exact ⟨((Over.pullbackComp _ _).app G).symm⟩
  exact key _ (spec_map_comp F K L)

/-- The `L`-valued points of `G_K` are the `L`-valued points of `G`: a point of `G_K` is sent to
its composite with the first projection `G_K ⟶ G`. -/
noncomputable def valuedPointsEquiv (G : Over (Spec (.of F))) :
    valuedPoints ((extendScalars F K).obj G) L ≃ valuedPoints G L :=
  show (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F K)))).obj G) ≃
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F L))) ⟶ G) from
  { toFun := fun a => Over.homMk (a.left ≫ pullback.fst _ _) (by
      have h : a.left ≫ pullback.snd G.hom (Spec.map (CommRingCat.ofHom (algebraMap F K))) =
          Spec.map (CommRingCat.ofHom (algebraMap K L)) := Over.w a
      show (a.left ≫ pullback.fst _ _) ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap F L))
      rw [Category.assoc, pullback.condition, reassoc_of% h, spec_map_comp])
    invFun := fun b => Over.homMk
      (pullback.lift b.left (Spec.map (CommRingCat.ofHom (algebraMap K L))) (by
        have h : b.left ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap F L)) := Over.w b
        rw [h, spec_map_comp])) (pullback.lift_snd _ _ _)
    left_inv := fun a => by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · exact (pullback.lift_snd _ _ _).trans (Over.w a).symm
    right_inv := fun b => by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _ }

end Tower

/-- The extension of scalars of `Spec ℂ` from `ℝ` to `ℂ` has exactly two `ℂ`-valued points. -/
theorem card_complex :
    Nat.card (valuedPoints ((extendScalars ℝ ℂ).obj
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))))) ℂ) = 2 := by
  rw [Nat.card_congr (valuedPointsEquiv ℝ ℂ ℂ _)]
  exact valuedPoints.card_complex_spec_complex

end AlgebraicGeometry.Scheme.extendScalars
