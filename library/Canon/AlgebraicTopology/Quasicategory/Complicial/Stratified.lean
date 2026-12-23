import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.ObjectProperty.Local

universe v u
open CategoryTheory Limits Simplicial
namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]

/-- The object `deg_{n+1}(X) = ∐_{[n+1] ↠ [n]} X_n` of degenerate `(n + 1)`-simplices, one copy of
`X_n` for each codegeneracy `σ_i`, `i ∈ [n]`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.1.
Catalogue: ht-con-degenerate-simplex. -/
noncomputable abbrev degenerateObj (X : SimplicialObject C) (n : ℕ) : C :=
  ∐ fun _ : Fin (n + 1) ↦ X _⦋n⦌

/-- The canonical map `deg_{n+1}(X) → X_{n+1}`, equal to `σ_i` on the `i`-th summand.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.1.
Catalogue: ht-con-degenerate-simplex. -/
noncomputable def degenerateι (X : SimplicialObject C) (n : ℕ) : X.degenerateObj n ⟶ X _⦋n + 1⦌ :=
  Sigma.desc fun i ↦ X.σ i

/-- The map `deg_{n+1}(X) → deg_{n+1}(Y)` induced by a map of simplicial objects, summandwise.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.1.
Catalogue: ht-con-degenerate-simplex. -/
noncomputable def degenerateMap {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    X.degenerateObj n ⟶ Y.degenerateObj n :=
  Limits.Sigma.map fun _ ↦ f.app _

variable (C) in
/-- A *prestratified simplicial object* `(X, E, t)`: a simplicial object `X` with, for every
`n ≥ 0`, a factorisation `deg_{n+1}(X) → E_{n+1} → X_{n+1}` of the canonical map.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.3.2.
Catalogue: ht-def-prestratified-simplicial-set. -/
structure Prestratified where
  /-- The underlying simplicial object. -/
  X : SimplicialObject C
  /-- The object `E_{n+1}` of marked `(n + 1)`-simplices. -/
  E : ℕ → C
  /-- The map `deg_{n+1}(X) → E_{n+1}`. -/
  fromDeg (n : ℕ) : X.degenerateObj n ⟶ E n
  /-- The map `E_{n+1} → X_{n+1}`. -/
  toX (n : ℕ) : E n ⟶ X _⦋n + 1⦌
  fac (n : ℕ) : fromDeg n ≫ toX n = X.degenerateι n

namespace Prestratified

/-- A map of prestratified simplicial objects: a simplicial map with maps `E_{n+1} → E'_{n+1}`
commuting with both halves of the factorisations (a map in the pullback `P(Δ)^#`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.3.
Catalogue: ht-con-category-of-prestratified-simplicial-spaces-p. -/
@[ext]
structure Hom (A B : Prestratified C) where
  /-- The underlying simplicial map. -/
  hom : A.X ⟶ B.X
  /-- The maps of marked simplices. -/
  homE (n : ℕ) : A.E n ⟶ B.E n
  comm_deg (n : ℕ) : A.fromDeg n ≫ homE n = degenerateMap hom n ≫ B.fromDeg n
  comm_X (n : ℕ) : A.toX n ≫ hom.app _ = homE n ≫ B.toX n

/-- The category `P(Δ)^#` of prestratified simplicial objects.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.3.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, §1.4, unnumbered.
Catalogue: ht-con-category-of-prestratified-simplicial-spaces-p. -/
instance : Category (Prestratified C) where
  Hom := Hom
  id A := ⟨𝟙 _, fun _ ↦ 𝟙 _,
    fun _ ↦ by simp only [Category.comp_id, degenerateMap, NatTrans.id_app, Sigma.map_id,
      Category.id_comp],
    fun _ ↦ by simp only [NatTrans.id_app, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n ↦ f.homE n ≫ g.homE n,
    fun n ↦ by rw [← Category.assoc, f.comm_deg, Category.assoc, g.comm_deg, ← Category.assoc]
               congr 1; simp only [degenerateMap, Sigma.map_comp_map, NatTrans.comp_app],
    fun n ↦ by
      simp only [NatTrans.comp_app, ← Category.assoc, f.comm_X]
      simp only [Category.assoc, g.comm_X]⟩
  id_comp f := Hom.ext (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (funext fun _ ↦ Category.assoc _ _ _)

/-- The forgetful functor `P(Δ)^# ⥤ P(Δ)`, `(X, E, t) ↦ X`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.4.
Catalogue: ht-not-forgetful-functor-from-prestratified-to-plain-simplicial-spa. -/
def forget : Prestratified C ⥤ SimplicialObject C where
  obj A := A.X
  map f := Hom.hom f

/-- `(X, E)` is *stratified* if every `E_{n+1} → X_{n+1}` is a monomorphism. Only for `C = Type u`
is this the source's notion; for `C = TopCat` a monomorphism is an injective continuous map, not
the source's embedding of spaces.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.3.8.
Catalogue: ht-def-stratified-simplicial-set. -/
def IsStratified (A : Prestratified C) : Prop := ∀ n, Mono (A.toX n)

/-- The minimal marking `X^♭`: `deg_{n+1}(X) → deg_{n+1}(X) → X_{n+1}`, the first map the identity.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.6.
Catalogue: ht-con-minimal-and-maximal-markings-x-and-x. -/
noncomputable def flat (X : SimplicialObject C) : Prestratified C :=
  ⟨X, X.degenerateObj, fun _ ↦ 𝟙 _, X.degenerateι, fun _ ↦ Category.id_comp _⟩

/-- The maximal marking `X^#`: `deg_{n+1}(X) → X_{n+1} → X_{n+1}`, the second map the identity.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.6.
Catalogue: ht-con-minimal-and-maximal-markings-x-and-x. -/
noncomputable def sharp (X : SimplicialObject C) : Prestratified C :=
  ⟨X, fun n ↦ X _⦋n + 1⦌, X.degenerateι, fun _ ↦ 𝟙 _, fun _ ↦ Category.comp_id _⟩

/-- The marked (thin) `(n + 1)`-simplices of a prestratified simplicial set: the image of `E_{n+1}`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.3.9.
Catalogue: ht-not-thin-simplex. -/
def thin (A : Prestratified (Type u)) (n : ℕ) : Set (A.X _⦋n + 1⦌) := Set.range (A.toX n)

end Prestratified
end CategoryTheory.SimplicialObject
namespace SSet.Stratified
open SimplicialObject MorphismProperty

/-- A marked simplicial set `(X, thin)` as the stratified simplicial set with `E_{n+1}` the set of
thin `(n + 1)`-simplices and `E_{n+1} → X_{n+1}` the inclusion.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.3.9.
Catalogue: ht-not-thin-simplex. -/
noncomputable def toPrestratified : Stratified.{u} ⥤ Prestratified (Type u) where
  obj X :=
    { X := X.toSSet
      E n := X.thin n
      fromDeg n := ↾fun y ↦ ⟨X.toSSet.degenerateι n y, X.degenerate_subset n (by
        obtain ⟨i, z, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit (coproductIsCoproduct _) y
        have h : (Sigma.ι (fun _ : Fin (n + 1) ↦ X.toSSet _⦋n⦌) i ≫ X.toSSet.degenerateι n) z ∈
            X.toSSet.degenerate (n + 1) := by
          rw [degenerateι, Sigma.ι_desc]; exact X.toSSet.σ_mem_degenerate _ _
        exact h)⟩
      toX _ := ↾Subtype.val
      fac _ := rfl }
  map {X Y} f :=
    { hom := f.hom
      homE n := ↾fun x ↦ ⟨f.hom.app _ x.1, f.map_thin n _ x.2⟩
      comm_deg n := by
        have h : X.toSSet.degenerateι n ≫ f.hom.app _ =
            degenerateMap f.hom n ≫ Y.toSSet.degenerateι n :=
          Sigma.hom_ext _ _ fun i ↦ by
            simp only [degenerateι, SimplicialObject.σ, colimit.ι_desc_assoc,
              Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app, NatTrans.naturality,
              degenerateMap, Sigma.ι_map_assoc, colimit.ι_desc]
        ext i y
        exact ConcreteCategory.congr_hom h (Sigma.ι (fun _ : Fin (n + 1) ↦ X.toSSet _⦋n⦌) i y)
      comm_X _ := rfl }

/-- The thin simplex `Δ[n]_t = (Δ^n)^t`: `Δ[n]` with the degenerate simplices and the top simplex
`id_[n]` (the simplices meeting every vertex) thin; `Δ[0]_t = Δ[0]♭`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.11.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 484.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Notation 9; Riehl–Verity, Cartesian exponentiation and monadicity,
arXiv:2101.09853.
Catalogue: ht-con-thin-simplex-n-t-top-simplex-marked. -/
def thinSimplex (n : ℕ) : Stratified.{u} where
  toSSet := Δ[n]
  thin m := {x | x ∈ Δ[n].degenerate (m + 1) ∨ Set.range x = Set.univ}
  degenerate_subset _ _ hx := Or.inl hx

/-- The flat-plus-marked prestratified simplicial set of a marked simplicial set `X`: `X^♭`
together with the thin non-degenerate simplices, `E_{n+1} = deg_{n+1}(X) ⊕ {thin non-degenerate
(n + 1)-simplices}`, with `deg_{n+1}(X) → E_{n+1}` the first inclusion and `E_{n+1} → X_{n+1}` the
canonical map on `deg_{n+1}(X)` and the inclusion on the second summand. This is how the source's
proofs place a marked object in `P(Δ)^#` (`(Δ^n)^t` is `Δ[n]^♭` with the top simplex added). It is
not functorial on all maps: a thin simplex with degenerate image has no canonical preimage in `deg`
(see `flatPlusMarkedImage`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.3.5.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Lemma 3.3.13, proof.
Catalogue: ht-def-complicial-set. -/
noncomputable def flatPlusMarked (X : Stratified.{u}) : Prestratified (Type u) where
  X := X.toSSet
  E n := X.toSSet.degenerateObj n ⊕ ↥(X.thin n ∩ X.toSSet.nonDegenerate (n + 1))
  fromDeg _ := ↾Sum.inl
  toX n := ↾Sum.elim (X.toSSet.degenerateι n) Subtype.val
  fac _ := rfl

/-- The image under `flatPlusMarked` of a class `W` of maps of marked simplicial sets: the maps
`flatPlusMarked X ⟶ flatPlusMarked Y` of `P(Δ)^#` whose underlying simplicial map is that of a map
in `W`. Over a map with monomorphic underlying map, such as a horn or thinness extension, there is
exactly one.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.3.29.
Catalogue: ht-def-complicial-set. -/
inductive flatPlusMarkedImage (W : MorphismProperty Stratified.{u}) :
    MorphismProperty (Prestratified (Type u)) where
  /-- A map of `P(Δ)^#` between flat-plus-marked objects lying over a map in `W`. -/
  | mk {X Y : Stratified.{u}} {f : X ⟶ Y} (hf : W f) (g : flatPlusMarked X ⟶ flatPlusMarked Y)
      (hg : Prestratified.Hom.hom g = f.hom) : flatPlusMarkedImage W g

/-- Riehl–Verity's marked simplex category: the full subcategory of marked simplicial sets on
`Δ[n]♭` (`(n, false)`) and `Δ[n]_t` (`(n, true)`), `n ≥ 0`. It is not Gepner–Heine's
`Δ₊ ⊂ P(Δ)^#`, which is `Prestratified.MarkedSimplexCategory`: `toPrestratified.obj (minimal Δ[n])`
is stratified while `Δ[n]^♭` is not, and the hom-sets differ.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Observation 11.
Catalogue: ht-con-the-subcategory-p-spanned-by-n-and-n-t. -/
abbrev ThinSimplexCategory : Type :=
  InducedCategory Stratified.{u} fun p : ℕ × Bool ↦ bif p.2 then thinSimplex p.1 else minimal Δ[p.1]

/-- The marked horn `Λ^n_k`: the regular marked subset of `Δ^n_k` on the horn `Λ[n, k]` (a simplex
is thin iff it is degenerate or contains `{k - 1, k, k + 1} ∩ [n]`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.27.
Catalogue: ht-con-complicial-horn. -/
def admissibleHorn (n : ℕ) (k : Fin (n + 1)) : Stratified.{u} :=
  (admissibleSimplex n k).restrict Λ[n, k]

/-- The inner complicial horn extensions `Λ^n_k ↪ Δ^n_k`, `n ≥ 2`, `0 < k < n`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.3.28.
Catalogue: ht-def-complicial-set. -/
def innerComplicialHornExtensions : MorphismProperty Stratified.{u} :=
  ofHoms fun p : (n : ℕ) × Fin (n + 1) ↦
    (admissibleSimplex (p.1 + 2) p.2.succ.castSucc).restrictι Λ[p.1 + 2, p.2.succ.castSucc]

end SSet.Stratified
namespace CategoryTheory.SimplicialObject.Prestratified
open SSet.Stratified

/-- A *complicial set*: a prestratified simplicial set that is local (unique extension) for the
inner complicial horn extensions `(Δ^n_k)' → (Δ^n_k)''` and the complicial thinness extensions,
placed in `P(Δ)^#` flat plus their thin non-degenerate simplices (`flatPlusMarkedImage`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.3.29.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, §1.4, unnumbered.
Catalogue: ht-def-complicial-set. -/
def IsComplicial (A : Prestratified (Type u)) : Prop :=
  (flatPlusMarkedImage (innerComplicialHornExtensions ⊔ complicialThinnessExtensions)).isLocal A

/-- Gepner–Heine's `Δ₊ ⊂ P(Δ)^#`: the full subcategory on `Δ^n = Δ[n]^♭` (`(n, false)`) and
`(Δ^n)^t`, `Δ[n]^♭` with the top simplex added (`(n, true)`, `flatPlusMarked (thinSimplex n)`),
`n ≥ 0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.3.12.
Catalogue: ht-con-the-subcategory-p-spanned-by-n-and-n-t. -/
abbrev MarkedSimplexCategory : Type :=
  InducedCategory (Prestratified (Type u)) fun p : ℕ × Bool ↦
    bif p.2 then flatPlusMarked (thinSimplex p.1) else flat (Δ[p.1] : SSet.{u})

end CategoryTheory.SimplicialObject.Prestratified
