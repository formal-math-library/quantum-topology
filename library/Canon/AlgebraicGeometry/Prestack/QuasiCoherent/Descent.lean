import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

universe w v u
open CategoryTheory Limits Opposite Pseudofunctor.LocallyDiscreteOpToCat

namespace AlgebraicGeometry
namespace AffineCoverDescentData

variable {S S' : Scheme.{u}} (f : S' ⟶ S) [IsAffine S'] [IsAffineHom f]

/-- `S' ×_S S'`, affine since `f` is affine, with its two projections to `S'`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
noncomputable def fst : AffineScheme.of (pullback f f) ⟶ AffineScheme.of S' :=
  AffineScheme.ofHom (pullback.fst f f)

/-- The second projection `S' ×_S S' → S'`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
noncomputable def snd : AffineScheme.of (pullback f f) ⟶ AffineScheme.of S' :=
  AffineScheme.ofHom (pullback.snd f f)

/-- `S' ×_S S' ×_S S'` is affine (a fibre product of affine schemes).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
instance isAffine_triple : IsAffine (pullback (pullback.snd f f) (pullback.fst f f)) :=
  Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine _ _

/-- `p₁₂ : S' ×_S S' ×_S S' = (S' ×_S S') ×_{S'} (S' ×_S S') → S' ×_S S'`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
noncomputable def p₁₂ : AffineScheme.of (pullback (pullback.snd f f) (pullback.fst f f)) ⟶
    AffineScheme.of (pullback f f) := AffineScheme.ofHom (pullback.fst _ _)

/-- The projection `p₂₃` of the triple product.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
noncomputable def p₂₃ : AffineScheme.of (pullback (pullback.snd f f) (pullback.fst f f)) ⟶
    AffineScheme.of (pullback f f) := AffineScheme.ofHom (pullback.snd _ _)

/-- The projection `p₁₃` of the triple product.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
noncomputable def p₁₃ : AffineScheme.of (pullback (pullback.snd f f) (pullback.fst f f)) ⟶
    AffineScheme.of (pullback f f) :=
  AffineScheme.ofHom (pullback.lift (pullback.fst _ _ ≫ pullback.fst f f)
    (pullback.snd _ _ ≫ pullback.snd f f) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        pullback.condition, Category.assoc, pullback.condition]))
end AffineCoverDescentData

open AffineCoverDescentData in
/-- `QCoh_S⊗C` via descent along a flat surjective affine `f : S' → S`, `S'` affine: `X ∈ F(S')`
(`F : S' ↦ QCoh_{S'}⊗C`) with `φ : p₁^* X → p₂^* X` on `S' ×_S S'`, `Δ^* φ = id`, and the cocycle
condition `p₂₃^* φ ∘ p₁₂^* φ = p₁₃^* φ` on `S' ×_S S' ×_S S'`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
structure AffineCoverDescentData (F : Pseudofunctor (LocallyDiscrete AffineScheme.{u}ᵒᵖ) Cat.{v, w})
    {S S' : Scheme.{u}} (f : S' ⟶ S) [IsAffine S'] [IsAffineHom f] [Flat f] [Surjective f] where
  /-- The object `X` of `QCoh_{S'}⊗C`. -/
  obj : F.obj (.mk (op (AffineScheme.of S')))
  /-- The gluing map `φ : p₁^* X → p₂^* X`. -/
  hom : (F.map (fst f).op.toLoc).toFunctor.obj obj ⟶ (F.map (snd f).op.toLoc).toFunctor.obj obj
  pullHom_diagonal : pullHom hom (AffineScheme.ofHom (pullback.diagonal f)) (𝟙 _) (𝟙 _)
    (congrArg AffineScheme.ofHom (pullback.diagonal_fst f))
    (congrArg AffineScheme.ofHom (pullback.diagonal_snd f)) = 𝟙 _
  cocycle : pullHom hom (p₁₂ f) (p₁₂ f ≫ fst f) (p₁₂ f ≫ snd f) rfl rfl ≫
      pullHom hom (p₂₃ f) (p₁₂ f ≫ snd f) (p₂₃ f ≫ snd f)
        (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
          (Y := S')) (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f))).symm
        rfl =
    pullHom hom (p₁₃ f) (p₁₂ f ≫ fst f) (p₂₃ f ≫ snd f)
      (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.lift_fst (pullback.fst _ _ ≫ pullback.fst f f)
          (pullback.snd _ _ ≫ pullback.snd f f) _))
      (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.lift_snd (pullback.fst _ _ ≫ pullback.fst f f)
          (pullback.snd _ _ ≫ pullback.snd f f) _))

namespace AffineCoverDescentData
variable {F : Pseudofunctor (LocallyDiscrete AffineScheme.{u}ᵒᵖ) Cat.{v, w}} {S S' : Scheme.{u}}
  {f : S' ⟶ S} [IsAffine S'] [IsAffineHom f] [Flat f] [Surjective f]

/-- A morphism of descent data: `h : X → X'` in `QCoh_{S'}⊗C` with `φ' ∘ p₁^* h = p₂^* h ∘ φ`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
@[ext]
structure Hom (D₁ D₂ : AffineCoverDescentData F f) where
  /-- The underlying morphism in `QCoh_{S'}⊗C`. -/
  hom : D₁.obj ⟶ D₂.obj
  comm : (F.map (fst f).op.toLoc).toFunctor.map hom ≫ D₂.hom =
    D₁.hom ≫ (F.map (snd f).op.toLoc).toFunctor.map hom

/-- The category `QCoh_S⊗C` of descent data.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.5, prose.
Catalogue: rt-def-qcoh-s-c-separated-scheme-s-via-descent. -/
instance : Category (AffineCoverDescentData F f) where
  Hom := Hom
  id D := ⟨𝟙 _, by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp a b := ⟨a.hom ≫ b.hom, by rw [CategoryTheory.Functor.map_comp, Category.assoc, b.comm,
    reassoc_of% a.comm, CategoryTheory.Functor.map_comp]⟩
  id_comp g := Hom.ext (Category.id_comp g.hom)
  comp_id g := Hom.ext (Category.comp_id g.hom)
  assoc a b c := Hom.ext (Category.assoc a.hom b.hom c.hom)
end AffineCoverDescentData

end AlgebraicGeometry
