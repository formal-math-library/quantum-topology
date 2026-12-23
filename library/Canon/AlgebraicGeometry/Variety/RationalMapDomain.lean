import Canon.AlgebraicGeometry.Morphisms.Smooth
import Canon.AlgebraicGeometry.Variety.RationalMap

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}}

/-- The domain of definition of a rational map `f : X ⤏ Y` of `S`-schemes: the union of the
domains `U` of the pairs `(U, φ)` in the class of `f` with `φ : U → Y` an `S`-morphism. It is an
open subscheme of `X`, and it is empty when `f` is not an `S`-rational map.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Debarre, Introduction to Mori theory, 5.17; Stacks Project, Tag 01RR; Ranganathan, Eight
Weeks of Algebraic Geometry, Definition 8.2; [EGA I, 7.2.1].
Catalogue: nt-def-domain-of-definition. -/
def Scheme.RationalMap.domainOver (S : Scheme.{u}) [X.Over S] [Y.Over S] (f : X ⤏ Y) :
    X.Opens :=
  sSup { Scheme.PartialMap.domain g |
    (g : X.PartialMap Y) (_ : g.IsOver S) (_ : g.toRationalMap = f) }

/-- An open `U` of a scheme `X` is schematically (scheme-theoretically) dense if for every open
`V ⊆ X` the restriction `Γ(X, V) → Γ(X, U ∩ V)` is injective, i.e. `𝒪_X → j_* 𝒪_U` is injective.
Equivalently, the scheme-theoretic closure of `U ∩ V` in `V` is `V` for every open `V`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Definition 29.7.1 and Lemmas
29.7.5–29.7.6; Tonini, Stacks of ramified Galois covers, arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
def Scheme.IsSchematicallyDense (X : Scheme.{u}) (U : X.Opens) : Prop :=
  ∀ V : X.Opens, Function.Injective (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)

/-- A pair `(U, φ)` representing a pseudo-morphism of `S`-schemes `X ⇢ Y`: a schematically dense
open `U ⊆ X` and an `S`-morphism `φ : U → Y`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Definition 29.7.1 and Lemmas
29.7.5–29.7.6; Tonini, Stacks of ramified Galois covers, arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
structure Scheme.PseudoPartialMap (S X Y : Scheme.{u}) [X.Over S] [Y.Over S] where
  /-- The domain `U` of the pair. -/
  domain : X.Opens
  isSchematicallyDense_domain : X.IsSchematicallyDense domain
  /-- The morphism `φ : U → Y`. -/
  hom : domain.toScheme ⟶ Y
  hom_comp_over : hom ≫ Y ↘ S = domain.ι ≫ X ↘ S

namespace Scheme.PseudoPartialMap

variable [X.Over S] [Y.Over S]

/-- Two pairs `(U, φ)` and `(V, ψ)` are equivalent if `φ` and `ψ` agree on a schematically dense
open `W ⊆ U ∩ V`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Definition 29.7.1 and Lemmas
29.7.5–29.7.6; Tonini, Stacks of ramified Galois covers, arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
def Equiv (f g : PseudoPartialMap S X Y) : Prop :=
  ∃ (W : X.Opens) (_ : X.IsSchematicallyDense W) (hf : W ≤ f.domain) (hg : W ≤ g.domain),
    X.homOfLE hf ≫ f.hom = X.homOfLE hg ≫ g.hom

/-- Agreement on a schematically dense open is an equivalence relation on pairs: schematically
dense opens are closed under finite intersection.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Definition 29.7.1 and Lemmas
29.7.5–29.7.6; Tonini, Stacks of ramified Galois covers, arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
instance setoid : Setoid (PseudoPartialMap S X Y) where
  r := Equiv
  iseqv := by
    have res : ∀ {A B C : X.Opens} (h₁ : B ≤ A) (h₂ : C ≤ B) (s : Γ(X, A)),
        X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op s) =
          X.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
      intro A B C h₁ h₂ s
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl
    have inf : ∀ {W₁ W₂ : X.Opens}, X.IsSchematicallyDense W₁ → X.IsSchematicallyDense W₂ →
        X.IsSchematicallyDense (W₁ ⊓ W₂) := by
      intro W₁ W₂ h₁ h₂ V s t hst
      have hle : W₁ ⊓ (W₂ ⊓ V) ≤ W₁ ⊓ W₂ ⊓ V := (inf_assoc _ _ _).ge
      have h := congrArg (X.presheaf.map (homOfLE hle).op) hst
      rw [res, res] at h
      exact h₂ V (h₁ (W₂ ⊓ V) (by rw [res, res]; exact h))
    refine ⟨fun f ↦ ⟨f.domain, f.isSchematicallyDense_domain, le_rfl, le_rfl, rfl⟩,
      fun ⟨W, hW, hf, hg, e⟩ ↦ ⟨W, hW, hg, hf, e.symm⟩, ?_⟩
    rintro f g h ⟨W₁, hW₁, hf₁, hg₁, e₁⟩ ⟨W₂, hW₂, hg₂, hh₂, e₂⟩
    refine ⟨W₁ ⊓ W₂, inf hW₁ hW₂, inf_le_left.trans hf₁, inf_le_right.trans hh₂, ?_⟩
    rw [← X.homOfLE_homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) hf₁, Category.assoc, e₁,
      X.homOfLE_homOfLE_assoc, ← X.homOfLE_homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) hg₂,
      Category.assoc, e₂, X.homOfLE_homOfLE_assoc]

end Scheme.PseudoPartialMap

/-- A pseudo-morphism `X ⇢ Y` of `S`-schemes: an equivalence class of pairs `(U, φ)` with `U ⊆ X`
a schematically dense open and `φ : U → Y` an `S`-morphism, two pairs being equivalent when they
agree on a schematically dense open. It is Poonen's Definition 3.6.1 with ⸢dense⸣ replaced by
⸢scheme-theoretically dense⸣, and no reducedness is assumed.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX.
Catalogue: nt-def-pseudo-morphism. -/
def Scheme.PseudoMorphism (S X Y : Scheme.{u}) [X.Over S] [Y.Over S] : Type u :=
  Quotient (Scheme.PseudoPartialMap.setoid (S := S) (X := X) (Y := Y))

/-- A Néron (lft-)model of a `K`-scheme `x : X ⟶ Spec K`, where `K` is the fraction field of `R`:
a smooth `R`-scheme `N`, an isomorphism `N_K = N ×_R K ≅ X` over `K`, and the Néron mapping
property. For every smooth `R`-scheme `T`, every `K`-morphism `h : T_K ⟶ X` is `g_K` for a unique
`R`-morphism `g : T ⟶ N`, i.e. `N(T) → X(T_K)` is a bijection. No finite type condition is
imposed.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definitions 2.1–2.2.
Catalogue: nt-def-n-ron-model-3. -/
structure NeronModel (R K : Type u) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of K)) where
  /-- The model `N`. -/
  model : Scheme.{u}
  /-- The structure morphism `N ⟶ Spec R`. -/
  toBase : model ⟶ Spec (.of R)
  smooth : Smooth toBase
  /-- The identification of the generic fibre `N_K` with `X`. -/
  genericFibreIso : pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ X
  genericFibreIso_hom_comp : genericFibreIso.hom ≫ x = pullback.snd _ _
  existsUnique_extension (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) (_ : Smooth t)
    (h : pullback t (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ X)
    (_ : h ≫ x = pullback.snd _ _) :
    ∃! g : T ⟶ model, ∃ w : g ≫ toBase = t,
      pullback.map _ _ _ _ g (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w])
          (by rw [Category.comp_id, Category.id_comp]) ≫
        genericFibreIso.hom = h

end AlgebraicGeometry
