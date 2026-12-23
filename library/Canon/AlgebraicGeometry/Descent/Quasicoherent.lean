import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Sites.Descent.DescentData

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- A descent datum `(F', φ)` along `f` on `𝒪_X`-modules is a descent datum on a quasi-coherent
module when `F'` is a quasi-coherent `𝒪_X`-module.
Original citation: Poonen, Rational Points on Varieties, §4.2.1.
See more: Stacks Project, Tag 023B; Anschütz, Lecture notes on étale cohomology, Definition 7.3;
Lurie, Higher Algebra.
Catalogue: nt-def-descent-datum-2. -/
def IsQuasicoherentDescentDatum
    (D : (pseudofunctor.comp Bicategory.Adj.forget₁).DescentData (fun _ : Unit ↦ f)) : Prop :=
  SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (D.obj ())

end Scheme.Modules

namespace Scheme

variable {S S' : Scheme.{u}} (p : S' ⟶ S)

namespace OverDescentDatum

/-- The face `p₁₂ : S' ×_S S' ×_S S' → S' ×_S S'`, the triple product being realised as
`(S' ×_S S') ×_{S'} (S' ×_S S')`.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: Stacks Project, Tag 023V; González-Avilés, Some remarks on descent data, arXiv:1701.03688.
Catalogue: nt-def-descent-datum-3. -/
noncomputable abbrev pr₀₁ : pullback (pullback.snd p p) (pullback.fst p p) ⟶ pullback p p :=
  pullback.fst _ _

/-- The face `p₂₃ : S' ×_S S' ×_S S' → S' ×_S S'`.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: Stacks Project, Tag 023V; González-Avilés, Some remarks on descent data, arXiv:1701.03688.
Catalogue: nt-def-descent-datum-3. -/
noncomputable abbrev pr₁₂ : pullback (pullback.snd p p) (pullback.fst p p) ⟶ pullback p p :=
  pullback.snd _ _

/-- The face `p₁₃ : S' ×_S S' ×_S S' → S' ×_S S'`.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: Stacks Project, Tag 023V; González-Avilés, Some remarks on descent data, arXiv:1701.03688.
Catalogue: nt-def-descent-datum-3. -/
noncomputable abbrev pr₀₂ : pullback (pullback.snd p p) (pullback.fst p p) ⟶ pullback p p :=
  pullback.lift (pr₀₁ p ≫ pullback.fst p p) (pr₁₂ p ≫ pullback.snd p p) (by
    simp only [Category.assoc, pullback.condition (f := p) (g := p)]
    rw [pullback.condition_assoc (f := pullback.snd p p) (g := pullback.fst p p),
      pullback.condition (f := p) (g := p)])

end OverDescentDatum

open OverDescentDatum (pr₀₁ pr₁₂ pr₀₂)

/-- The base change `g^*φ : q₁^*X' → q₂^*X'` of a morphism `φ : p₁^*X' → p₂^*X'` of
`S' ×_S S'`-schemes along `g : T → S' ×_S S'`, where `q_i = p_i ∘ g`.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: González-Avilés, Some remarks on descent data, arXiv:1701.03688; Stacks Project, Tag 023V.
Catalogue: nt-def-descent-datum-3. -/
noncomputable def OverDescentDatum.pullHom {X' : Over S'} {T : Scheme.{u}}
    (φ : (Over.pullback (pullback.fst p p)).obj X' ⟶ (Over.pullback (pullback.snd p p)).obj X')
    (g : T ⟶ pullback p p) (q₁ q₂ : T ⟶ S') (hq₁ : g ≫ pullback.fst p p = q₁)
    (hq₂ : g ≫ pullback.snd p p = q₂) : pullback X'.hom q₁ ⟶ pullback X'.hom q₂ :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
      (by rw [pullback.condition, Category.assoc, hq₁]) ≫ φ.left ≫ pullback.fst _ _)
    (pullback.snd _ _) (by
      have hφ : φ.left ≫ pullback.snd X'.hom (pullback.snd p p) =
          pullback.snd X'.hom (pullback.fst p p) := Over.w φ
      simp only [Category.assoc, pullback.condition, reassoc_of% hφ, pullback.lift_snd_assoc, hq₂])

/-- A descent datum on an `S'`-scheme `X'` along `p : S' → S`: an isomorphism
`φ : p₁^*X' ≅ p₂^*X'` of `S' ×_S S'`-schemes with `p₁₃^*φ = p₂₃^*φ ∘ p₁₂^*φ` on
`S' ×_S S' ×_S S'`, written diagrammatically as `pr₀₁^*φ ≫ pr₁₂^*φ = pr₀₂^*φ`.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: Stacks Project, Tag 023V; González-Avilés, Some remarks on descent data, arXiv:1701.03688.
Catalogue: nt-def-descent-datum-3. -/
structure OverDescentDatum (X' : Over S') where
  /-- The gluing isomorphism `φ : p₁^*X' ≅ p₂^*X'` over `S' ×_S S'`. -/
  iso : (Over.pullback (pullback.fst p p)).obj X' ≅ (Over.pullback (pullback.snd p p)).obj X'
  /-- The cocycle condition on `S' ×_S S' ×_S S'`. -/
  cocycle :
    OverDescentDatum.pullHom p iso.hom (pr₀₁ p) (pr₀₁ p ≫ pullback.fst p p)
        (pr₀₁ p ≫ pullback.snd p p) rfl rfl ≫
      OverDescentDatum.pullHom p iso.hom (pr₁₂ p) (pr₀₁ p ≫ pullback.snd p p)
        (pr₁₂ p ≫ pullback.snd p p)
        (pullback.condition (f := pullback.snd p p) (g := pullback.fst p p)).symm rfl =
    OverDescentDatum.pullHom p iso.hom (pr₀₂ p) (pr₀₁ p ≫ pullback.fst p p)
      (pr₁₂ p ≫ pullback.snd p p) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

namespace OverDescentDatum

variable {p}

/-- The canonical isomorphism `φ_X : p₁^*(p^*X) ≅ (p ∘ p₁)^*X = (p ∘ p₂)^*X ≅ p₂^*(p^*X)` of
`S' ×_S S'`-schemes, for an `S`-scheme `X`.
Poonen takes `p` fpqc (§4.3); that hypothesis is dropped here: `p` is any morphism of schemes.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: González-Avilés, Some remarks on descent data, arXiv:1701.03688; Stacks Project, Tag 023V.
Catalogue: nt-def-effective-descent-datum. -/
noncomputable def canonicalIso (X : Over S) :
    (Over.pullback (pullback.fst p p)).obj ((Over.pullback p).obj X) ≅
      (Over.pullback (pullback.snd p p)).obj ((Over.pullback p).obj X) :=
  Over.isoMk (pullbackLeftPullbackSndIso X.hom p (pullback.fst p p) ≪≫
    pullback.congrHom rfl (pullback.condition (f := p) (g := p)) ≪≫
    (pullbackLeftPullbackSndIso X.hom p (pullback.snd p p)).symm) (by
      simp only [Over.pullback_obj_hom, Over.pullback_obj_left, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd, pullback.congrHom_hom]
      rw [pullback.map, pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd])

variable {X' : Over S'}

/-- A witness of effectivity of a descent datum `(X', φ)`: an `S`-scheme `X` and an isomorphism
`α : p^*X ≅ X'` of `S'`-schemes carrying `φ_X` to `φ`, i.e. `p₁^*α ≫ φ = φ_X ≫ p₂^*α`.
As for `canonicalIso`, `p` is any morphism, not only an fpqc one. Not claimed: that such a witness
is unique up to unique isomorphism (Poonen, Theorem 4.3.5(i), for fpqc `p`).
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: González-Avilés, Some remarks on descent data, arXiv:1701.03688; Stacks Project, Tag 023V.
Catalogue: nt-def-effective-descent-datum. -/
structure Effectivity (D : OverDescentDatum p X') where
  /-- The descended `S`-scheme `X`. -/
  base : Over S
  /-- The isomorphism `α : p^*X ≅ X'` of `S'`-schemes. -/
  iso : (Over.pullback p).obj base ≅ X'
  /-- `α` is an isomorphism of descent data `(p^*X, φ_X) ≅ (X', φ)`. -/
  comm : (Over.pullback (pullback.fst p p)).map iso.hom ≫ D.iso.hom =
    (canonicalIso base).hom ≫ (Over.pullback (pullback.snd p p)).map iso.hom

/-- A descent datum `(X', φ)` is effective if `(X', φ) ≅ (p^*X, φ_X)` for some `S`-scheme `X`.
As for `canonicalIso`, `p` is any morphism, not only an fpqc one. Not claimed: Poonen's
effectivity criterion (Theorem 4.3.5(iii), for fpqc `p` between affine schemes).
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: González-Avilés, Some remarks on descent data, arXiv:1701.03688; Stacks Project, Tag 023V.
Catalogue: nt-def-effective-descent-datum. -/
def IsEffective (D : OverDescentDatum p X') : Prop :=
  Nonempty D.Effectivity

/-- An open subscheme `U' ⊆ X'` is stable under `φ` if `φ` restricts to an isomorphism
`p₁^*U' ≅ p₂^*U'`, i.e. `φ⁻¹(p₂^*U') = p₁^*U'` as open subschemes of `p₁^*X'`.
Original citation: Poonen, Rational Points on Varieties, §4.3.1.
See more: Stacks Project, Tag 023U.
Catalogue: nt-def-open-subscheme-stable-under-a-descent-datum. -/
def IsStable (D : OverDescentDatum p X') (U : X'.left.Opens) : Prop :=
  D.iso.hom.left ⁻¹ᵁ pullback.fst X'.hom (pullback.snd p p) ⁻¹ᵁ U =
    pullback.fst X'.hom (pullback.fst p p) ⁻¹ᵁ U

end OverDescentDatum

end Scheme

end AlgebraicGeometry
