import Canon.AlgebraicGeometry.Stack.Representable
import Canon.AlgebraicGeometry.Morphisms.FunctorOfPoints
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe w v u₁ u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w, v} B] {X Y : B}

/-- An endomorphism of `X` over `Y` along `q : X ⟶ Y`: a 1-morphism `f : X ⟶ X` with a
2-isomorphism `ψ : q ≅ f ≫ q` (Goerss's pair `(f, ψ)`, where `f ≫ q` is `qf`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
structure EndOver (q : X ⟶ Y) where
  /-- The 1-morphism `f : X ⟶ X`. -/
  hom : X ⟶ X
  /-- The 2-isomorphism `ψ : q ≅ f ≫ q`. -/
  iso : q ≅ hom ≫ q

namespace EndOver

/-- Pairs `(f, ψ)`, `(f', ψ')` are equivalent if some `φ : f ≅ f'` carries `ψ` to `ψ'`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
instance setoid (q : X ⟶ Y) : Setoid (EndOver q) where
  r e e' := ∃ φ : e.hom ≅ e'.hom, e.iso.hom ≫ φ.hom ▷ q = e'.iso.hom
  iseqv := ⟨fun _ => ⟨Iso.refl _, by simp⟩, fun ⟨φ, h⟩ => ⟨φ.symm, by simp [← h]⟩,
    fun ⟨φ, h⟩ ⟨φ', h'⟩ => ⟨φ ≪≫ φ', by simp [← h, ← h']⟩⟩

variable {q : X ⟶ Y}

/-- Goerss's composite `(g, ψ)(f, φ) = (gf, (f^*ψ)φ)`: `a.mul b` is `a` after `b`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
def mul (a b : EndOver q) : EndOver q :=
  ⟨b.hom ≫ a.hom, b.iso ≪≫ whiskerLeftIso b.hom a.iso ≪≫ (α_ _ _ _).symm⟩

/-- The unit pair `(id, λ⁻¹)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
def one : EndOver q := ⟨𝟙 X, (λ_ q).symm⟩

end EndOver

/-- The monoid of equivalence classes of pairs `(f, ψ)` over `Y`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
abbrev EndOverClass (q : X ⟶ Y) : Type (max v w) := _root_.Quotient (EndOver.setoid q)

/-- The composition law of Goerss 7.17 on classes.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
instance (q : X ⟶ Y) : Monoid (EndOverClass q) where
  mul := Quotient.map₂ EndOver.mul fun a a' ⟨φ, h⟩ b b' ⟨χ, k⟩ =>
    ⟨whiskerRightIso χ a.hom ≪≫ whiskerLeftIso b'.hom φ, by
      simp only [EndOver.mul, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom, ← h, ← k, whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc]
      bicategory⟩
  one := ⟦EndOver.one⟧
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact _root_.Quotient.sound ⟨(α_ _ _ _).symm, by
      simp only [EndOver.mul, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]; bicategory⟩
  one_mul := by
    rintro ⟨a⟩
    exact _root_.Quotient.sound ⟨ρ_ _, by
      simp only [EndOver.mul, EndOver.one, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
      bicategory⟩
  mul_one := by
    rintro ⟨a⟩
    exact _root_.Quotient.sound ⟨λ_ _, by
      simp only [EndOver.mul, EndOver.one, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
      bicategory⟩

/-- `Aut_Y(X)`: the group of classes of pairs `(f, ψ)`, `f : X ⟶ X`, `ψ : q ≅ f ≫ q`, up to
`φ : f ≅ f'` carrying `ψ` to `ψ'`, that are invertible (`f` an equivalence).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.17.
Catalogue: ht-def-aut-y-x-automorphisms-of-a-morphism-of-categories-fibered-in. -/
abbrev AutOver (q : X ⟶ Y) : Type (max v w) := (EndOverClass q)ˣ

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

open scoped Pseudofunctor.StrongTrans

variable {S : Scheme.{u}} {X Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u'}}

/-- On the fibre over `T`, the functor `X(T) → (X ×_Y X)(T)`, `x ↦ (x, f(x), ψ_x)`, of a pair
`(f, ψ)` over `Y`; `(X ×_Y X)(T)` is `Comma q_T q_T`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.21.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
def shearComponent (q : X ⟶ Y) (e : EndOver q) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    X.obj T ⥤ Comma (q.app T).toFunctor (q.app T).toFunctor where
  obj x := ⟨x, (e.hom.app T).toFunctor.obj x, (e.iso.hom.as.app T).toNatTrans.app x⟩
  map u := ⟨u, (e.hom.app T).toFunctor.map u, (e.iso.hom.as.app T).toNatTrans.naturality u⟩

/-- The restriction along `h` of an object `(x, y, q(x) → q(y))` of `X ×_Y X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.21.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
def _root_.ComplementaryLemmas.restrictSelfFibre (q : X ⟶ Y) {T T' : LocallyDiscrete (Over S)ᵒᵖ}
    (h : T ⟶ T') (A : Comma (q.app T).toFunctor (q.app T).toFunctor) :
    Comma (q.app T').toFunctor (q.app T').toFunctor :=
  ⟨(X.map h).toFunctor.obj A.left, (X.map h).toFunctor.obj A.right,
    (q.naturality h).hom.toNatTrans.app A.left ≫ (Y.map h).toFunctor.map A.hom ≫
      (q.naturality h).inv.toNatTrans.app A.right⟩

/-- A translation function of `q` for a topology on `Aut_Y(X)`: it sends a `T`-point
`(x, y, q(x) ≅ q(y))` of `X ×_Y X` to the continuous map `γ : T → Aut_Y(X)` with `y = γ(x)`. These
continuous maps are the `T`-points of the group scheme that belongs to a topological group with a
basis of compact open sets, such as a finite or a profinite group.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.21.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
structure _root_.ComplementaryLemmas.TranslationFunction (q : X ⟶ Y) [TopologicalSpace (AutOver q)] where
  /-- The map `T → Aut_Y(X)` of a `T`-point of `X ×_Y X`; isomorphic points have the same map. -/
  translation (T : LocallyDiscrete (Over S)ᵒᵖ) :
    Comma (q.app T).toFunctor (q.app T).toFunctor ⥤ Discrete C(T.as.unop.left, AutOver q)
  /-- The translation function commutes with restriction. -/
  translation_restrict {T T' : LocallyDiscrete (Over S)ᵒᵖ} (h : T ⟶ T')
      (A : Comma (q.app T).toFunctor (q.app T).toFunctor) :
    ((translation T').obj (ComplementaryLemmas.restrictSelfFibre q h A)).as =
      ((translation T).obj A).as.comp h.as.unop.left.base.hom
  /-- The point `(x, g(x))` has the constant map `g`. -/
  translation_shear (g : AutOver q) (T : LocallyDiscrete (Over S)ᵒᵖ) (x : X.obj T) :
    ((translation T).obj ((shearComponent q (g : EndOverClass q).out T).obj x)).as = .const _ g

/-- A morphism `q : X → Y` of stacks is Galois: it is representable and faithfully flat, and the map
`X × Aut_Y(X) → X ×_Y X`, `(x, g) ↦ (x, g(x))`, is an equivalence.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 7.21.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
structure IsGalois (q : X ⟶ Y) : Prop where
  /-- `q` is representable and faithfully flat. -/
  faithfullyFlat : StrongTrans.IsRepresentableWith q @FaithfullyFlat
  /-- The shear is an equivalence. -/
  isEquivalence_shear : ∃ (_ : TopologicalSpace (AutOver q)) (_ : IsTopologicalGroup (AutOver q))
    (_ : LocallyCompactSpace (AutOver q)) (_ : T2Space (AutOver q))
    (_ : TotallyDisconnectedSpace (AutOver q)) (d : ComplementaryLemmas.TranslationFunction q),
    ∀ T, ((Comma.fst _ _).prod' (d.translation T)).IsEquivalence

end CategoryTheory.Pseudofunctor.StrongTrans

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The map `Aut_S(X) ×_S X → X ×_S X`, `(φ, x) ↦ (x, φ(x))`. Its source is the disjoint union of
copies of `X`, one for each automorphism `φ` of `X` over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 89-90, unnumbered.
Catalogue: ht-def-galois-covering-finite-tale-galois-morphism. -/
noncomputable def _root_.ComplementaryLemmas.autShear (p : X ⟶ S) :
    (∐ fun _ : Aut (Over.mk p) => X) ⟶ pullback p p :=
  Sigma.desc fun φ => pullback.lift (𝟙 X) φ.hom.left (by simpa using (Over.w φ.hom).symm)

/-- A finite étale `p : X ⟶ S` is Galois: the map `Aut_S(X) ×_S X → X ×_S X`,
`(φ, x) ↦ (x, φ(x))`, is an isomorphism, where `Aut_S(X)` is the group of all automorphisms of `X`
over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 89-90, unnumbered.
Catalogue: ht-def-galois-covering-finite-tale-galois-morphism. -/
structure IsGaloisFiniteEtale (p : X ⟶ S) : Prop where
  /-- `p` is finite. -/
  isFinite : IsFinite p
  /-- `p` is étale. -/
  etale : Etale p
  /-- The shear is an isomorphism. -/
  isIso_shear : IsIso (ComplementaryLemmas.autShear p)

/-- `X = lim X_k` over a tower `D` of finite étale `S`-schemes is pro-Galois: `c` is a limit, each
`X_k → S` is Galois, and the automorphisms over `S` go down the tower by homomorphisms
`r_k : Aut_S(X) → Aut_S(X_k)` and `t : Aut_S(X_k) → Aut_S(X_l)` that identify `Aut_S(X)` with
`lim Aut_S(X_k)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 90, unnumbered.
Catalogue: ht-def-pro-galois-covering. -/
structure IsProGalois (D : ℕᵒᵖ ⥤ Over S) (c : Cone D) : Prop where
  /-- `X = lim X_k`. -/
  isLimit : Nonempty (IsLimit c)
  /-- Each `X_k → S` is a finite étale Galois covering. -/
  galois : ∀ k, IsGaloisFiniteEtale (D.obj k).hom
  /-- `Aut_S(X) = lim Aut_S(X_k)`, along homomorphisms that are compatible with the maps of the
  tower. -/
  aut : ∃ (r : ∀ k, Aut c.pt →* Aut (D.obj k))
      (t : ∀ {k l : ℕᵒᵖ} (_ : k ⟶ l), Aut (D.obj k) →* Aut (D.obj l)),
    (∀ k φ, φ.hom ≫ c.π.app k = c.π.app k ≫ (r k φ).hom) ∧
      (∀ {k l} (h : k ⟶ l) ψ, ψ.hom ≫ D.map h = D.map h ≫ (t h ψ).hom) ∧
        (∀ {k l} (h : k ⟶ l) φ, t h (r k φ) = r l φ) ∧
          ∀ ψ : ∀ k, Aut (D.obj k), (∀ {k l} (h : k ⟶ l), t h (ψ k) = ψ l) →
            ∃! φ, ∀ k, r k φ = ψ k

end AlgebraicGeometry
