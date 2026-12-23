import Canon.AlgebraicGeometry.Adic.AffinoidSpace
import Canon.CategoryTheory.Sites.ProfiniteGSet
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section

open CategoryTheory Limits Opposite

universe u v w

namespace CategoryTheory.ProObject

variable {C : Type w} [Category.{v} C]
variable (C) in
/-- The embedding `c ↦ Hom(c, -)` of `C` into `pro-C` (constant diagrams).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-tale-and-finite-tale-morphisms-of-pro-objects. -/
def of : C ⥤ ProObject C :=
  ObjectProperty.lift _ coyoneda.rightOp fun c =>
    ⟨Discrete PUnit, inferInstance, inferInstance, (Functor.const _).obj c,
      { app := fun _ => 𝟙 _ },
      ⟨{ lift := fun s => s.π.app ⟨⟨⟩⟩
         fac := fun _ ⟨⟨⟩⟩ => Category.comp_id _
         uniq := fun _ m hm => (Category.comp_id m).symm.trans (hm ⟨⟨⟩⟩) }⟩⟩

/-- `g : U → V` is induced by `W`: `U = U₀ ×_{V₀} V` for some `h : U₀ → V₀` in `W`, `V → V₀`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-tale-and-finite-tale-morphisms-of-pro-objects. -/
def inducedBy (W : MorphismProperty C) : MorphismProperty (ProObject C) := fun U V g =>
  ∃ (U₀ V₀ : C) (h : U₀ ⟶ V₀) (u : U ⟶ (of C).obj U₀) (v : V ⟶ (of C).obj V₀),
    W h ∧ IsPullback u g ((of C).map h) v

end CategoryTheory.ProObject

namespace AffinoidAlgebra

variable {k : Type u} [NormedField k] [IsUltrametricDist k] [IsNonarchimedeanField k]
  {A : Type u} [CommRing A] [TopologicalSpace A] [Algebra k A] (P : AffinoidAlgebra k A)
  (hP : P.IsTopologicallyFiniteType)

/-- `X = Spa(A, A⁺)` itself, as an object of `X_ét` (`X` of tft).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-pro-tale-site-2. -/
def EtaleOver.self : P.EtaleOver where
  B := A
  Q := P
  φ := AlgHom.id k A
  isEtale := ⟨hP, hP, continuous_id, fun _ _ _ _ _ _ _ _ χ ψ hχ _ h =>
    ⟨χ, ⟨hχ, ((AlgHom.comp_id ψ).symm.trans h).symm, AlgHom.comp_id χ⟩,
      fun θ hθ => (AlgHom.comp_id θ).symm.trans hθ.2.2⟩⟩

variable {P} in
/-- The structure map `U → X`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-pro-tale-site-2. -/
def EtaleOver.toSelf (U : P.EtaleOver) : U ⟶ EtaleOver.self P hP :=
  EtaleOver.Hom.mk { U.φ.toRingHom with commutes' := fun _ => rfl } U.isEtale.2.2.1

/-- `X_fét`: the `U ∈ X_ét` finite étale over `X` (`𝒪_U(U)` a finite `A`-module), all maps over `X`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3, p. 13.
Catalogue: nt-not-finite-tale-site. -/
abbrev FiniteEtaleOver : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun U : P.EtaleOver => Module.Finite A U.B

variable {P} {C : Type w} [Category.{u} C] (ι : C ⥤ P.EtaleOver)

/-- `|U| = lim_{U → c} |c|` (`U ∈ pro-C`) with the limit topology: families `x_e ∈ Spa(ι c)`,
`e = (U → c)`, with `|f(a)(x_e)| ≤ |f(b)(x_e)| ↔ |a(x_{e'})| ≤ |b(x_{e'})|` for `f : e → e'`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3, p. 13.
Catalogue: nt-not-underlying-topological-space-of-a-pro-object. -/
abbrev proSpa (U : ProObject C) : Type (max w u) :=
  {x : ∀ e : U.obj.unop.Elements, Spa (ι.obj e.1).Q.toHuberPair //
    ∀ ⦃e e' : U.obj.unop.Elements⦄ (f : e ⟶ e') (a b : (ι.obj e'.1).B),
      (x e').1.vle a b ↔ (x e).1.vle (EtaleOver.Hom.toAlgHom (ι.map f.1) a)
        (EtaleOver.Hom.toAlgHom (ι.map f.1) b)}

/-- The map `|g| : |U| → |V|`, `(x_e)_e ↦ (x_{e ∘ g})_e`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3, p. 13.
Catalogue: nt-not-underlying-topological-space-of-a-pro-object. -/
def proSpa.map {U V : ProObject C} (g : U ⟶ V) (x : proSpa ι U) : proSpa ι V :=
  ⟨fun e => x.1 ⟨e.1, g.hom.unop.app e.1 e.2⟩, fun e e' f =>
    x.2 (e := ⟨e.1, g.hom.unop.app e.1 e.2⟩) (e' := ⟨e'.1, g.hom.unop.app e'.1 e'.2⟩)
      ⟨f.1, (NatTrans.naturality_apply g.hom.unop f.1 e.2).symm.trans (congrArg _ f.2)⟩⟩

/-- `U ↦ |U|` as a functor to sets.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3, p. 13.
Catalogue: nt-not-underlying-topological-space-of-a-pro-object. -/
def proSpaFunctor : ProObject C ⥤ Type (max w u) where
  obj := proSpa ι
  map g := TypeCat.ofHom (proSpa.map ι g)

variable (P)

/-- The coverings of `X_profét`: `fᵢ : Uᵢ → U` in `pro-X_fét`, `|fᵢ|` open, `|U| = ⋃ᵢ fᵢ(|Uᵢ|)`.
The site `X_profét` is `pro-X_fét` with the topology `.toGrothendieck` they generate.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.3.
Catalogue: nt-def-pro-finite-tale-site. -/
def proFiniteEtalePrecoverage : Precoverage (ProObject (FiniteEtaleOver P)) :=
  Types.jointlySurjectivePrecoverage.comap (proSpaFunctor (ObjectProperty.ι _)) ⊓
    MorphismProperty.precoverage fun _ _ f => IsOpenMap (proSpa.map (ObjectProperty.ι _) f)

/-- Étale morphisms of `pro-X_ét`: base changes of morphisms `U₀ → V₀` of `X_ét` along `V → V₀`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-tale-and-finite-tale-morphisms-of-pro-objects. -/
def etaleProMorphisms : MorphismProperty (ProObject P.EtaleOver) := ProObject.inducedBy ⊤

/-- Finite étale morphisms of `pro-X_ét`: base changes of `U₀ → V₀` in `X_ét` with `𝒪(U₀)` finite
over `𝒪(V₀)`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-tale-and-finite-tale-morphisms-of-pro-objects. -/
def finiteEtaleProMorphisms : MorphismProperty (ProObject P.EtaleOver) :=
  ProObject.inducedBy fun _ _ f => (EtaleOver.Hom.toAlgHom f).Finite

variable {P} in
/-- A pro-étale presentation of `g : U → V`: `U = lim Uᵢ` cofiltered, `Uᵢ → V` étale, `Uᵢ → Uⱼ`
finite étale and surjective on `|·|` for `i → j → i₀` (`i > j` large).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-pro-tale-morphism. -/
structure ProEtalePresentation {U V : ProObject P.EtaleOver} (g : U ⟶ V) where
  /-- The index category. -/
  I : Type u
  [cat : SmallCategory I]
  [isCofiltered : IsCofiltered I]
  /-- The diagram `i ↦ Uᵢ`. -/
  D : I ⥤ ProObject P.EtaleOver
  /-- The projections `U → Uᵢ`. -/
  π : (Functor.const I).obj U ⟶ D
  /-- `U = lim Uᵢ`. -/
  isLimit : IsLimit (Cone.mk U π)
  /-- The maps `Uᵢ → V`. -/
  q : D ⟶ (Functor.const I).obj V
  /-- `U → Uᵢ → V` is `g`, and `Uᵢ → V` is étale. -/
  etale : ∀ i, π.app i ≫ q.app i = g ∧ etaleProMorphisms P (q.app i)
  /-- `Uᵢ → Uⱼ` is finite étale and surjective for `i → j → i₀`. -/
  transition : ∃ i₀ : I, ∀ ⦃i j : I⦄ (t : i ⟶ j), Nonempty (j ⟶ i₀) →
    finiteEtaleProMorphisms P (D.map t) ∧ Function.Surjective (proSpa.map (𝟭 _) (D.map t))

/-- Pro-étale morphisms of `pro-X_ét`: those admitting a pro-étale presentation.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-pro-tale-morphism. -/
def proEtaleMorphisms : MorphismProperty (ProObject P.EtaleOver) :=
  fun _ _ g => Nonempty (ProEtalePresentation g)

/-- The underlying category of `X_proét`: the `U ∈ pro-X_ét` pro-étale over `X`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-pro-tale-site-2. -/
abbrev ProEtaleSite : Type (u + 1) := ObjectProperty.FullSubcategory fun U =>
  ∃ g : U ⟶ (ProObject.of _).obj (EtaleOver.self P hP), proEtaleMorphisms P g

/-- The coverings of `X_proét`: pro-étale `fᵢ : Uᵢ → U` with `|U| = ⋃ᵢ fᵢ(|Uᵢ|)`. The site
`X_proét` is `ProEtaleSite P hP` with the topology `.toGrothendieck` they generate.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 3.9.
Catalogue: nt-def-pro-tale-site-2. -/
def proEtalePrecoverage : Precoverage (ProEtaleSite P hP) :=
  Types.jointlySurjectivePrecoverage.comap (ObjectProperty.ι _ ⋙ proSpaFunctor (𝟭 _)) ⊓
    MorphismProperty.precoverage fun _ _ f => proEtaleMorphisms P f.hom

/-- `ν : X_proét → X_ét`, given by its underlying functor `U ↦ U` (constant pro-objects).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3, p. 19.
Catalogue: nt-not-the-natural-projection-from-the-pro-tale-site-to-the-tale-si. -/
def toProEtale : P.EtaleOver ⥤ ProEtaleSite P hP :=
  ObjectProperty.lift _ (ProObject.of _) fun U =>
    ⟨(ProObject.of _).map (EtaleOver.toSelf hP U), ⟨{
      I := Discrete PUnit, π := 𝟙 _
      D := (Functor.const _).obj ((ProObject.of _).obj U)
      isLimit := { lift := fun s => s.π.app ⟨⟨⟩⟩, fac := fun _ ⟨⟨⟩⟩ => Category.comp_id _,
                   uniq := fun _ m hm => (Category.comp_id m).symm.trans (hm ⟨⟨⟩⟩) }
      q := { app := fun _ => (ProObject.of _).map (EtaleOver.toSelf hP U) }
      etale := fun _ => ⟨Category.id_comp _,
        ⟨U, _, EtaleOver.toSelf hP U, 𝟙 _, 𝟙 _, trivial, IsPullback.of_id_fst⟩⟩
      transition := ⟨⟨⟨⟩⟩, fun _ _ _ _ => ⟨⟨U, U, 𝟙 U, 𝟙 _, 𝟙 _, AlgHom.Finite.id _ _, by
        simp only [Functor.const_obj_map]; exact IsPullback.of_id_fst⟩,
        fun x => ⟨x, rfl⟩⟩⟩ }⟩⟩

end AffinoidAlgebra
