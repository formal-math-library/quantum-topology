import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.Other.Proofs.HigherCategory.TensorMorita.BundledComposite
import Canon.Other.Proofs.HigherCategory.TensorMorita.External
import Canon.Other.Proofs.HigherCategory.TensorMorita.Horizontal
import Canon.Other.Proofs.HigherCategory.TensorMorita.Vect
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Diagram

/-!
# Cells of finite tensor categories in a diagram of categories of strings

What the algebra supplies to a model of the Morita 3-category, stated in a diagram of categories
of strings alone: finite tensor categories are objects at `(1, [0], [0])`, bimodule categories
objects at `(1, [1], [0])`, bimodule functors a functor to the category at `(1, [1], [1])` whose
morphisms fix all ends, together with composites and products as objects over longer simplices
and over two points, with faces on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

attribute [local instance] BimoduleCategory.regular

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The category of strings of length `b` of diagrams on `[a]` over `m` points. -/
abbrev cat (m a b : ℕ) : Cat.{w, w} := P.obj (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)

/-- Restriction along a map in the first direction. -/
abbrev restrA (m : ℕ) {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (b : ℕ) :
    P.cat m a b ⥤ P.cat m a' b :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m, op ⦋a'⦌, op ⦋b⦌))
    (𝟙 _, f.op, 𝟙 _)).toFunctor

/-- Restriction along a map in the second direction. -/
abbrev restrB (m a : ℕ) {b b' : ℕ} (f : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.cat m a b ⥤ P.cat m a b' :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m, op ⦋a⦌, op ⦋b'⦌))
    (𝟙 _, 𝟙 _, f.op)).toFunctor

/-- Restriction along a map of finite pointed sets. -/
abbrev restrGamma {m m' : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk m') (a b : ℕ) :
    P.cat m a b ⥤ P.cat m' a b :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m', op ⦋a⦌, op ⦋b⦌))
    (f, 𝟙 _, 𝟙 _)).toFunctor

variable {P}

/-- The first component of a pair. -/
abbrev fstMap : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := SegalGamma.proj 2 0

/-- The second component of a pair. -/
abbrev sndMap : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := SegalGamma.proj 2 1

/-- The product of a pair. -/
abbrev mulMap : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := ⟨fun _ : Fin 2 ↦ some (0 : Fin 1)⟩

/-- The unit map of pointed sets. -/
abbrev unitMap : SegalGamma.mk 0 ⟶ SegalGamma.mk 1 := ⟨fun i : Fin 0 ↦ i.elim0⟩

/-- A morphism of strings of length `1` of diagrams on an edge fixes its ends: its restrictions to
the two vertices in each direction are identities. -/
def FixesEnds {x y : P.cat 1 1 1} (u : x ⟶ y) : Prop :=
  ∀ i : Fin 2,
    HEq ((P.restrA 1 (SimplexCategory.δ i) 1).map u)
        (𝟙 ((P.restrA 1 (SimplexCategory.δ i) 1).obj x)) ∧
      HEq ((P.restrB 1 1 (SimplexCategory.δ i)).map u)
        (𝟙 ((P.restrB 1 1 (SimplexCategory.δ i)).obj x))

end TensorMoritaDiagram

open TensorMoritaDiagram

/-- Cells of finite tensor categories in a diagram of categories of strings, with the properties
from which a model of the Morita 3-category is made. -/
structure TensorMoritaCellData (k : Type w) [Field k] (P : TensorMoritaDiagram.{w}) where
  /-- The object of a finite tensor category. -/
  obj : FiniteTensorCat.{w, w, w + 1} k → P.cat 1 0 0
  /-- The object of a finite bimodule category. -/
  bimodule {C D : FiniteTensorCat.{w, w, w + 1} k} :
    FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier → P.cat 1 1 0
  bimodule_source {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    (P.restrA 1 (SimplexCategory.δ 1) 0).obj (bimodule M) = obj C
  bimodule_target {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    (P.restrA 1 (SimplexCategory.δ 0) 0).obj (bimodule M) = obj D
  /-- Bimodule functors and their transformations, functorially. -/
  functor {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ⥤ P.cat 1 1 1
  functor_source {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    (P.restrB 1 1 (SimplexCategory.δ 1)).obj ((functor M N).obj F) = bimodule M
  functor_target {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    (P.restrB 1 1 (SimplexCategory.δ 0)).obj ((functor M N).obj F) = bimodule N
  functor_left {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    (P.restrA 1 (SimplexCategory.δ 1) 1).obj ((functor M N).obj F) =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C)
  functor_right {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    (P.restrA 1 (SimplexCategory.δ 0) 1).obj ((functor M N).obj F) =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj D)
  functor_fixesEnds {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G) :
    FixesEnds ((functor M N).map η)
  /-- Every object is equivalent to one of a finite tensor category. -/
  exists_obj (x : P.cat 1 0 0) : ∃ (C : FiniteTensorCat.{w, w, w + 1} k) (f : P.cat 1 0 1),
    (P.restrB 1 0 (SimplexCategory.δ 1)).obj f = x ∧
      (P.restrB 1 0 (SimplexCategory.δ 0)).obj f = obj C
  /-- Every diagram on an edge between two of them is equivalent to one of a bimodule category. -/
  exists_bimodule {C D : FiniteTensorCat.{w, w, w + 1} k} (x : P.cat 1 1 0)
    (hx₁ : (P.restrA 1 (SimplexCategory.δ 1) 0).obj x = obj C)
    (hx₀ : (P.restrA 1 (SimplexCategory.δ 0) 0).obj x = obj D) :
    ∃ (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) (f : P.cat 1 1 1),
      IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        (P.restrB 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        (P.restrB 1 1 (SimplexCategory.δ 0)).obj f = bimodule M ∧
        (P.restrA 1 (SimplexCategory.δ 1) 1).obj f =
            (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C) ∧
        (P.restrA 1 (SimplexCategory.δ 0) 1).obj f =
            (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj D)
  /-- Every string between two bimodule categories fixing the ends is that of a functor. -/
  exists_functor {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier
      D.carrier} (x : P.cat 1 1 1)
    (h₁ : (P.restrB 1 1 (SimplexCategory.δ 1)).obj x = bimodule M)
    (h₀ : (P.restrB 1 1 (SimplexCategory.δ 0)).obj x = bimodule N)
    (hl : (P.restrA 1 (SimplexCategory.δ 1) 1).obj x =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C))
    (hr : (P.restrA 1 (SimplexCategory.δ 0) 1).obj x =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj D)) :
    ∃ (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (e : x ≅ (functor M N).obj F), FixesEnds e.hom
  /-- Transformations are the morphisms fixing the ends. -/
  map_bijective {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    Function.Bijective fun η : F ⟶ G ↦
      (⟨(functor M N).map η, functor_fixesEnds η⟩ :
        { u : (functor M N).obj F ⟶ (functor M N).obj G // FixesEnds u })
  /-- Invertible strings are those of equivalences of bimodule categories. -/
  isInvertibleString_iff {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) ((functor M N).obj F) ↔
      F.IsBimoduleEquivalence
  /-- The degenerate string of a bimodule category is that of the identity functor. -/
  exists_iso_identity {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    ∃ e : (P.restrB 1 1 (SimplexCategory.σ 0)).obj (bimodule M) ≅
      (functor M M).obj (BimoduleFunctor.id k C.carrier D.carrier M.carrier), FixesEnds e.hom
  /-- The degenerate edge of a finite tensor category is its regular bimodule category. -/
  exists_regular (C : FiniteTensorCat.{w, w, w + 1} k) : ∃ f : P.cat 1 1 1,
    IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
      (P.restrB 1 1 (SimplexCategory.δ 1)).obj f =
        (P.restrA 1 (SimplexCategory.σ 0) 0).obj (obj C) ∧
      (P.restrB 1 1 (SimplexCategory.δ 0)).obj f =
        bimodule (FiniteTensorCat.regularBimodule k C) ∧
      (P.restrA 1 (SimplexCategory.δ 1) 1).obj f =
          (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C) ∧
      (P.restrA 1 (SimplexCategory.δ 0) 1).obj f = (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C)
  /-- The triangle of composition of two bimodule functors. -/
  comp {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier} :
    BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier →
      BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier → P.cat 1 1 2
  comp_faces {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier) :
    (P.restrB 1 1 (SimplexCategory.δ 2)).obj (comp F G) = (functor M N).obj F ∧
      (P.restrB 1 1 (SimplexCategory.δ 0)).obj (comp F G) = (functor N R).obj G ∧
      (P.restrB 1 1 (SimplexCategory.δ 1)).obj (comp F G) = (functor M R).obj (F.comp G) ∧
      (P.restrA 1 (SimplexCategory.δ 1) 2).obj (comp F G) =
        (P.restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (obj C) ∧
      (P.restrA 1 (SimplexCategory.δ 0) 2).obj (comp F G) =
        (P.restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (obj D)
  /-- Composition of bimodule functors is associative. -/
  comp_assoc {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R S : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k C.carrier D.carrier R.carrier S.carrier) :
    ∃ τ : P.cat 1 1 3, (P.restrB 1 1 (SimplexCategory.δ 3)).obj τ = comp F G ∧
      (P.restrB 1 1 (SimplexCategory.δ 0)).obj τ = comp G H ∧
      (P.restrB 1 1 (SimplexCategory.δ 2)).obj τ = comp F (G.comp H) ∧
      (P.restrB 1 1 (SimplexCategory.δ 1)).obj τ = comp (F.comp G) H ∧
      (P.restrA 1 (SimplexCategory.δ 1) 3).obj τ =
        (P.restrB 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj (obj C) ∧
      (P.restrA 1 (SimplexCategory.δ 0) 3).obj τ =
        (P.restrB 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj (obj D)
  /-- Transformations compose horizontally along a bimodule category. -/
  exists_whisker {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier}
    (η : F ⟶ F') (θ : G ⟶ G') (ζ : F.comp G ⟶ F'.comp G') :
    (∀ m : M.carrier, ζ.toNatTrans.app m =
      G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) →
    ∃ u : comp F G ⟶ comp F' G',
      HEq ((P.restrB 1 1 (SimplexCategory.δ 2)).map u) ((functor M N).map η) ∧
        HEq ((P.restrB 1 1 (SimplexCategory.δ 0)).map u) ((functor N R).map θ) ∧
        HEq ((P.restrB 1 1 (SimplexCategory.δ 1)).map u) ((functor M R).map ζ)
  /-- The triangle of a universal balanced functor. -/
  bimoduleComp {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier) :
    B.toBalancedFunctor.IsRelativeTensor → P.cat 1 2 0
  bimoduleComp_faces {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
    (hB : B.toBalancedFunctor.IsRelativeTensor) :
    (P.restrA 1 (SimplexCategory.δ 2) 0).obj (bimoduleComp B hB) = bimodule M ∧
      (P.restrA 1 (SimplexCategory.δ 0) 0).obj (bimoduleComp B hB) = bimodule N ∧
      (P.restrA 1 (SimplexCategory.δ 1) 0).obj (bimoduleComp B hB) = bimodule R
  /-- The square of a horizontal composite of bimodule functors. -/
  horizontal {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier} :
    BimoduleFunctor.HorizontalComposite B B' F G H → P.cat 1 2 1
  horizontal_faces {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H) :
    (P.restrB 1 2 (SimplexCategory.δ 1)).obj (horizontal h) =
        bimoduleComp B h.source_isRelativeTensor ∧
      (P.restrB 1 2 (SimplexCategory.δ 0)).obj (horizontal h) =
        bimoduleComp B' h.target_isRelativeTensor ∧
      (P.restrA 1 (SimplexCategory.δ 2) 1).obj (horizontal h) = (functor M M').obj F ∧
      (P.restrA 1 (SimplexCategory.δ 0) 1).obj (horizontal h) = (functor N N').obj G ∧
      (P.restrA 1 (SimplexCategory.δ 1) 1).obj (horizontal h) = (functor R R').obj H
  /-- Transformations compose along objects. -/
  exists_horizontal_hom {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}
    {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H H₁ : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H)
    (h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁)
    (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) : h.IsHorizontalTransformation h₁ η θ ζ →
    ∃ u : horizontal h ⟶ horizontal h₁,
      HEq ((P.restrA 1 (SimplexCategory.δ 2) 1).map u) ((functor M M').map η) ∧
        HEq ((P.restrA 1 (SimplexCategory.δ 0) 1).map u) ((functor N N').map θ) ∧
        HEq ((P.restrA 1 (SimplexCategory.δ 1) 1).map u) ((functor R R').map ζ) ∧
        ∀ i : Fin 2, HEq ((P.restrB 1 2 (SimplexCategory.δ i)).map u)
          (𝟙 ((P.restrB 1 2 (SimplexCategory.δ i)).obj (horizontal h)))
  /-- The unit is vector spaces. -/
  exists_unit (u : P.cat 0 0 0) : ∃ f : P.cat 1 0 1,
    (P.restrB 1 0 (SimplexCategory.δ 1)).obj f = (P.restrGamma unitMap 0 0).obj u ∧
      (P.restrB 1 0 (SimplexCategory.δ 0)).obj f = obj (FiniteTensorCat.vect k)
  /-- The pair of a Deligne product of finite tensor categories. -/
  objProd {C C' Q : FiniteTensorCat.{w, w, w + 1} k} :
    FiniteTensorCat.ExternalProduct C C' Q → P.cat 2 0 0
  objProd_faces {C C' Q : FiniteTensorCat.{w, w, w + 1} k}
    (e : FiniteTensorCat.ExternalProduct C C' Q) :
    (P.restrGamma fstMap 0 0).obj (objProd e) = obj C ∧
      (P.restrGamma sndMap 0 0).obj (objProd e) = obj C' ∧
      (P.restrGamma mulMap 0 0).obj (objProd e) = obj Q
  /-- The pair of a Deligne product of bimodule categories. -/
  bimoduleProd {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier} :
    FiniteBimoduleCat.ExternalProduct eC eD M M' R → P.cat 2 1 0
  bimoduleProd_faces {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
    (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R) :
    (P.restrGamma fstMap 1 0).obj (bimoduleProd e) = bimodule M ∧
      (P.restrGamma sndMap 1 0).obj (bimoduleProd e) = bimodule M' ∧
      (P.restrGamma mulMap 1 0).obj (bimoduleProd e) = bimodule R ∧
      (P.restrA 2 (SimplexCategory.δ 1) 0).obj (bimoduleProd e) = objProd eC ∧
      (P.restrA 2 (SimplexCategory.δ 0) 0).obj (bimoduleProd e) = objProd eD
  /-- The pair of a Deligne product of bimodule functors. -/
  functorProd {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier} :
    BimoduleFunctor.ExternalProduct eM eN F F' H → P.cat 2 1 1
  functorProd_faces {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier}
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H) :
    (P.restrGamma fstMap 1 1).obj (functorProd h) = (functor M N).obj F ∧
      (P.restrGamma sndMap 1 1).obj (functorProd h) = (functor M' N').obj F' ∧
      (P.restrGamma mulMap 1 1).obj (functorProd h) = (functor R S).obj H ∧
      (P.restrB 2 1 (SimplexCategory.δ 1)).obj (functorProd h) = bimoduleProd eM ∧
      (P.restrB 2 1 (SimplexCategory.δ 0)).obj (functorProd h) = bimoduleProd eN ∧
      (P.restrA 2 (SimplexCategory.δ 1) 1).obj (functorProd h) =
        (P.restrB 2 0 (SimplexCategory.σ 0)).obj (objProd eC) ∧
      (P.restrA 2 (SimplexCategory.δ 0) 1).obj (functorProd h) =
        (P.restrB 2 0 (SimplexCategory.σ 0)).obj (objProd eD)
  /-- Products of transformations. -/
  exists_prod_hom {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H K : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier}
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K)
    (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K) : h.IsExternalTransformation h' η η' ζ →
    ∃ u : functorProd h ⟶ functorProd h',
      HEq ((P.restrGamma fstMap 1 1).map u) ((functor M N).map η) ∧
        HEq ((P.restrGamma sndMap 1 1).map u) ((functor M' N').map η') ∧
        HEq ((P.restrGamma mulMap 1 1).map u) ((functor R S).map ζ) ∧
        ∀ i : Fin 2,
          HEq ((P.restrA 2 (SimplexCategory.δ i) 1).map u)
            (𝟙 ((P.restrA 2 (SimplexCategory.δ i) 1).obj (functorProd h))) ∧
          HEq ((P.restrB 2 1 (SimplexCategory.δ i)).map u)
            (𝟙 ((P.restrB 2 1 (SimplexCategory.δ i)).obj (functorProd h)))

end Canon
