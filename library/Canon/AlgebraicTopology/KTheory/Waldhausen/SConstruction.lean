import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Mathlib.Topology.Homotopy.HomotopyGroup
/-!
# The S-construction

Arrow categories of finite ordinals, weak cofibrations and homotopy cocartesian squares in a
Waldhausen category, its `S`-construction, and the `S`-construction of a pointed ∞-category with the
K-theory spaces that it gives.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

/-- `Ar[n]`, the arrow category of `[n]`: pairs `(i, j)` with `i ≤ j`, ordered componentwise.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.1.
Catalogue: ht-def-gap-n-c-the-categorical-analogue-of-waldhausen-s-s-construct. -/
abbrev SimplexCategory.Ar (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

/-- `Ar[θ] : Ar[m] ⟶ Ar[n]`, `(i, j) ↦ (θ i, θ j)`, lifted to `u`-small posets.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 44-45.
Catalogue: ht-con-the-simplicial-category-s-c. -/
def SimplexCategory.Ar.map {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    ULift.{u} (Ar m) →o ULift.{u} (Ar n) :=
  ⟨fun p => ⟨⟨(θ p.down.1.1, θ p.down.1.2), θ.monotone p.down.2⟩⟩,
    fun _ _ h => ⟨θ.monotone h.1, θ.monotone h.2⟩⟩

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- `X` and `Y` are joined by a zig-zag of morphisms in `W`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 46, unnumbered.
Catalogue: ht-def-weak-cofibration. -/
def WZigzag {D : Type*} [Category D] (W : MorphismProperty D) : D → D → Prop :=
  Relation.EqvGen fun a b => ∃ φ : a ⟶ b, W φ

variable [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]

/-- A *weak cofibration*: a map joined to a cofibration by a zig-zag of weak equivalences in the
arrow category (both components weak equivalences).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 46, unnumbered.
Catalogue: ht-def-weak-cofibration. -/
def IsWeakCofibration {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Arrow C, cofibrations C g.hom ∧ WZigzag (weakEquivalences C).arrow (Arrow.mk f) g

/-- Morphisms of squares all four of whose components are weak equivalences.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 46, unnumbered.
Catalogue: ht-def-homotopy-pushout-square. -/
def squareWeakEquivalences : MorphismProperty (Square C) := fun _ _ φ =>
  weakEquivalences C φ.τ₁ ∧ weakEquivalences C φ.τ₂ ∧ weakEquivalences C φ.τ₃ ∧
    weakEquivalences C φ.τ₄

/-- A *homotopy cocartesian square*: joined by a zig-zag of weak equivalences of squares to a
pushout square one of whose legs `f₁₂`, `f₁₃` out of the corner `X₁` is a cofibration.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 46, unnumbered.
Catalogue: ht-def-homotopy-pushout-square. -/
def IsHomotopyCocartesian (sq : Square C) : Prop :=
  ∃ sq' : Square C, sq'.IsPushout ∧ (cofibrations C sq'.f₁₂ ∨ cofibrations C sq'.f₁₃) ∧
    WZigzag squareWeakEquivalences sq sq'

/-- The square `A_{i,j} ⟶ A_{i,k}`, `A_{i,j} ⟶ A_{j,j}`, `⟶ A_{j,k}` of `A : Ar[n] ⥤ C`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 47, unnumbered
(the S•′ construction of Blumberg–Mandell, 2.7).
Catalogue: ht-con-the-homotopical-s-n-construction. -/
def gapSquare {n : ℕ} (A : SimplexCategory.Ar n ⥤ C) {i j k : Fin (n + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) : Square C :=
  Square.mk (A.map (homOfLE (show (⟨(i, j), hij⟩ : SimplexCategory.Ar n) ≤ ⟨(i, k), hij.trans hjk⟩
      from ⟨le_rfl, hjk⟩))) (A.map (homOfLE (show (⟨(i, j), hij⟩ : SimplexCategory.Ar n) ≤
      ⟨(j, j), le_rfl⟩ from ⟨hij, le_rfl⟩))) (A.map (homOfLE (show (⟨(i, k), hij.trans hjk⟩ :
      SimplexCategory.Ar n) ≤ ⟨(j, k), hjk⟩ from ⟨hij, le_rfl⟩))) (A.map (homOfLE (show (⟨(j, j),
      le_rfl⟩ : SimplexCategory.Ar n) ≤ ⟨(j, k), hjk⟩ from ⟨le_rfl, hjk⟩)))
    (by rw [← A.map_comp, ← A.map_comp]; rfl)

/-- `S_n′C`: the functors `A : Ar[n] ⥤ C` with `A_{i,i} ≃ *`, every `A_{i,j} ⟶ A_{i,k}` a weak
cofibration and every gap square homotopy cocartesian (`i ≤ j ≤ k`); the category `S_n′C` is
`(sPrime n).FullSubcategory`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 47, unnumbered
(the S•′ construction of Blumberg–Mandell, 2.7).
Catalogue: ht-con-the-homotopical-s-n-construction. -/
def sPrime (n : ℕ) : ObjectProperty (SimplexCategory.Ar n ⥤ C) := fun A =>
  (∀ i, ∃ Z : C, IsZero Z ∧ WZigzag (weakEquivalences C) (A.obj ⟨(i, i), le_rfl⟩) Z) ∧
    ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
      IsWeakCofibration (gapSquare A hij hjk).f₁₂ ∧ IsHomotopyCocartesian (gapSquare A hij hjk)

end HomotopicalAlgebra

namespace SSet

/-- 2-simplices `σ₁ : g ∘ f'' = h` and `σ₂ : f ∘ g'' = h` of `X` form a pushout square.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.1.
Catalogue: ht-def-gap-n-c-the-categorical-analogue-of-waldhausen-s-s-construct. -/
def IsPushoutTriangles {X : SSet.{u}} (σ₁ σ₂ : X _⦋2⦌) : Prop :=
  ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
    (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    τ₁.simplex = σ₁ ∧ τ₂.simplex = σ₂ ∧ IsPushoutSquare τ₁ τ₂

/-- `G : N P ⟶ C` takes the points `Z` to zero objects and the squares `S` of `P` to
pushout squares.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.5.
Catalogue: ht-def-multisimplicial-gap-construction-gap-n-1-n-q-c. -/
def IsGapDiagram {P : Type u} [Preorder P] {C : SSet.{u}} (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) (G : nerve P ⟶ C) : Prop :=
  (∀ p, Z p → IsZeroVertex C (G.app _ (nerveEquiv.symm p))) ∧ ∀ σ₁ σ₂, S σ₁ σ₂ →
    IsPushoutTriangles (G.app _ σ₁.monotone.functor) (G.app _ σ₂.monotone.functor)

/-- The full subcomplex of `Fun(N P, C)` on the vertices `F` with `IsGapDiagram Z S F`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.5.
Catalogue: ht-def-multisimplicial-gap-construction-gap-n-1-n-q-c. -/
def gapSubcomplex {P : Type u} [Preorder P] (C : SSet.{u}) (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) : ((ihom (nerve P)).obj C).Subcomplex :=
  fullSubcomplex _ fun F => IsGapDiagram Z S (homOfVertex F)

/-- Restriction along `φ : P' ⟶ P` carries `gapSubcomplex C Z S` into `… Z' S'`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 44-45.
Catalogue: ht-con-the-simplicial-category-s-c. -/
def gapRestrict {P P' : Type u} [Preorder P] [Preorder P'] (C : SSet.{u}) {Z : P → Prop}
    {S : (Fin 3 →o P) → (Fin 3 →o P) → Prop} {Z' : P' → Prop}
    {S' : (Fin 3 →o P') → (Fin 3 →o P') → Prop} (φ : P' →o P) (hZ : ∀ p, Z' p → Z (φ p))
    (hS : ∀ σ₁ σ₂, S' σ₁ σ₂ → S (φ.comp σ₁) (φ.comp σ₂)) :
    (gapSubcomplex C Z S : SSet.{u}) ⟶ gapSubcomplex C Z' S' :=
  Subcomplex.lift ((gapSubcomplex C Z S).ι ≫ (pre (nerveMap φ.monotone.functor)).app C) (by
    have key (F : ((ihom (nerve P)).obj C) _⦋0⦌) : homOfVertex (((pre (nerveMap
        φ.monotone.functor)).app C).app _ F) = nerveMap φ.monotone.functor ≫ homOfVertex F := by
      have e : yonedaEquiv.symm (((pre (nerveMap φ.monotone.functor)).app C).app _ F) =
          yonedaEquiv.symm F ≫ (pre (nerveMap φ.monotone.functor)).app C :=
        yonedaEquiv.symm_apply_eq.2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply])
      simp only [homOfVertex, e, uncurry_pre_app, lift_whiskerRight_assoc, comp_lift_assoc,
        Category.comp_id, Category.id_comp]
      congr 2
    have tr (G : nerve P ⟶ C) (hG : IsGapDiagram Z S G) :
        IsGapDiagram Z' S' (nerveMap φ.monotone.functor ≫ G) := by
      have h₀ (p : P') : (nerveMap φ.monotone.functor ≫ G).app (Opposite.op ⦋0⦌)
          (nerveEquiv.symm p) = G.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (φ p)) :=
        congrArg (fun x => G.app (Opposite.op ⦋0⦌) x) (nerveMap_app_mk₀ φ.monotone.functor p)
      have h₂ (σ : Fin 3 →o P') : (nerveMap φ.monotone.functor ≫ G).app (Opposite.op ⦋2⦌)
          σ.monotone.functor = G.app (Opposite.op ⦋2⦌) (φ.comp σ).monotone.functor :=
        congrArg (fun x => G.app (Opposite.op ⦋2⦌) x) (show (nerveMap φ.monotone.functor).app
          (Opposite.op ⦋2⦌) σ.monotone.functor = (φ.comp σ).monotone.functor from
            CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
      refine ⟨fun p hp => ?_, fun σ₁ σ₂ hσ => ?_⟩
      · rw [h₀]; exact hG.1 _ (hZ p hp)
      · rw [h₂, h₂]; exact hG.2 _ _ (hS σ₁ σ₂ hσ)
    rintro U _ ⟨F, rfl⟩ f
    rw [← NatTrans.naturality_apply, NatTrans.comp_app, CategoryTheory.comp_apply, key]
    exact tr _ (F.2 f))

/-- The gap squares of `Ar[n]`: `σ₁ = ((i,j) ≤ (j,j) ≤ (j,k))`, `σ₂ = ((i,j) ≤ (i,k) ≤
(j,k))`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.1.
Catalogue: ht-def-gap-n-c-the-categorical-analogue-of-waldhausen-s-s-construct. -/
def gapShape (n : ℕ) (σ₁ σ₂ : Fin 3 →o ULift.{u} (SimplexCategory.Ar n)) : Prop :=
  ∃ i j k : Fin (n + 1), (σ₁ 0).down.1 = (i, j) ∧ (σ₁ 1).down.1 = (j, j) ∧
    (σ₁ 2).down.1 = (j, k) ∧ (σ₂ 0).down.1 = (i, j) ∧ (σ₂ 1).down.1 = (i, k) ∧
      (σ₂ 2).down.1 = (j, k)

/-- `Gap([n], C) ⊆ Fun(N(Ar[n]), C)`: the diagrams `F` with every `F(i,i)` a zero object and every
square `F(i,j), F(i,k), F(j,j), F(j,k)` (`i ≤ j ≤ k`) cocartesian. Defined for every simplicial
set `C`; the source's `C` is a small pointed ∞-category with finite colimits.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.1.
Catalogue: ht-def-gap-n-c-the-categorical-analogue-of-waldhausen-s-s-construct. -/
def gap (C : SSet.{u}) (n : ℕ) :
    ((ihom (nerve (ULift.{u} (SimplexCategory.Ar n)))).obj C).Subcomplex :=
  gapSubcomplex C (fun p => p.down.1.1 = p.down.1.2) (gapShape n)

/-- `S•∞C`, the simplicial ∞-category `[n] ↦ Gap([n], C)` with restriction along `Ar[θ]`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 44-45,
unnumbered.
Catalogue: ht-con-the-simplicial-category-s-c. -/
def sInfty (C : SSet.{u}) : SimplicialObject SSet.{u} where
  obj n := gap C n.unop.len
  map θ := gapRestrict C (SimplexCategory.Ar.map θ.unop.toOrderHom)
    (fun _ hp => congrArg θ.unop.toOrderHom hp) fun _ _ ⟨i, j, k, h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
      ⟨θ.unop.toOrderHom i, θ.unop.toOrderHom j, θ.unop.toOrderHom k,
        congrArg (Prod.map θ.unop.toOrderHom θ.unop.toOrderHom) h₁, congrArg (Prod.map _ _) h₂,
        congrArg (Prod.map _ _) h₃, congrArg (Prod.map _ _) h₄, congrArg (Prod.map _ _) h₅,
        congrArg (Prod.map _ _) h₆⟩
  map_id n := by
    apply (cancel_mono (Subcomplex.ι _)).1
    have h : nerveMap (SimplexCategory.Ar.map.{u} (𝟙 n).unop.toOrderHom).monotone.functor =
      𝟙 _ := rfl
    simp only [gapRestrict, Subcomplex.lift_ι, h, pre_id, NatTrans.id_app, Category.comp_id]
    exact (Category.id_comp _).symm
  map_comp θ θ' := by
    apply (cancel_mono (Subcomplex.ι _)).1
    have h : nerveMap (SimplexCategory.Ar.map.{u} (θ ≫ θ').unop.toOrderHom).monotone.functor =
      nerveMap (SimplexCategory.Ar.map.{u} θ'.unop.toOrderHom).monotone.functor ≫
        nerveMap (SimplexCategory.Ar.map.{u} θ.unop.toOrderHom).monotone.functor := rfl
    simp only [gapRestrict, Subcomplex.lift_ι, h, pre_map, NatTrans.comp_app]
    rfl

/-- `(S•∞C)^iso`, the levelwise maximal Kan complex of `S•∞C`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 44-45,
unnumbered.
Catalogue: ht-con-the-simplicial-category-s-c. -/
def sInftyIso (C : SSet.{u}) : SimplicialObject SSet.{u} := sInfty C ⋙ coreFunctor

/-- Auxiliary: loops `Ω_x|(S•∞C)^iso|` at an arbitrary point `x` of `|(S•∞C)^iso|`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 44-45,
unnumbered (auxiliary; the printed notion is `SSet.kTheorySpaceAt`).
Catalogue: ht-con-the-simplicial-category-s-c. -/
abbrev kTheorySpace (C : SSet.{u}) (x : toTop.obj (realizationH (sInftyIso C))) : Type u :=
  LoopSpace (toTop.obj (realizationH (sInftyIso C))) x

/-- The point of `|(S•∞C)^iso|` of a vertex `v` of level `0` of `(S•∞C)^iso`: the image of
`(v, id) : Δ[0] ⟶ (S•∞C)^iso_0 ⊗ Δ[0]` in the coend `realizationH`, realised by `toTop`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45,
unnumbered.
Catalogue: ht-con-the-simplicial-category-s-c. -/
def sInftyIsoPoint (C : SSet.{u}) (v : ((sInftyIso C).obj (Opposite.op ⦋0⦌)) _⦋0⦌) :
    toTop.obj (realizationH (sInftyIso C)) :=
  (toTopSimplex.inv.app ⦋0⦌ ≫ toTop.map (lift (yonedaEquiv.symm v) (𝟙 Δ[0]) ≫
    coend.ι (sInftyIso C ⋙ curriedTensor SSet.{u} ⋙
      (Functor.whiskeringLeft SimplexCategory SSet.{u} SSet.{u}).obj stdSimplex) ⦋0⦌)) default

/-- The K-theory space `Ω|(S•∞C)^iso|`, loops at the point of `|(S•∞C)^iso|` given by a vertex `v`
of level `0`, i.e. an object of `Gap([0], C)` (a diagram at a zero object, which serves as base
point). Not claimed: that the loop spaces at two such `v` are homotopy equivalent (the source:
`Gap([0], C)` is contractible).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 44-45,
unnumbered.
Catalogue: ht-con-the-simplicial-category-s-c. -/
abbrev kTheorySpaceAt (C : SSet.{u}) (v : ((sInftyIso C).obj (Opposite.op ⦋0⦌)) _⦋0⦌) :
    Type u :=
  LoopSpace (toTop.obj (realizationH (sInftyIso C))) (sInftyIsoPoint C v)

/-- `Ar^{n_1,…,n_q} = Ar[n_1] × ⋯ × Ar[n_q]`, as a `u`-small poset (a point for `q = 0`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.5.
Catalogue: ht-def-multisimplicial-gap-construction-gap-n-1-n-q-c. -/
abbrev multiAr {q : ℕ} (n : Fin q → ℕ) : Type u :=
  ULift.{u} ((r : Fin q) → SimplexCategory.Ar (n r))

/-- The multisimplicial gap squares: `σ₁`, `σ₂` are constant off a coordinate `r` and are
the gap squares `(i,j) ≤ (j,j) ≤ (j,k)`, `(i,j) ≤ (i,k) ≤ (j,k)` in coordinate `r`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.5.
Catalogue: ht-def-multisimplicial-gap-construction-gap-n-1-n-q-c. -/
def multiGapShape {q : ℕ} (n : Fin q → ℕ) (σ₁ σ₂ : Fin 3 →o multiAr.{u} n) : Prop :=
  ∃ (r : Fin q) (i j k : Fin (n r + 1)), (∀ t r', r' ≠ r →
      (σ₁ t).down r' = (σ₁ 0).down r' ∧ (σ₂ t).down r' = (σ₁ 0).down r') ∧
    ((σ₁ 0).down r).1 = (i, j) ∧ ((σ₁ 1).down r).1 = (j, j) ∧ ((σ₁ 2).down r).1 = (j, k) ∧
    ((σ₂ 0).down r).1 = (i, j) ∧ ((σ₂ 1).down r).1 = (i, k) ∧ ((σ₂ 2).down r).1 = (j, k)

/-- `Gap(([n_1],…,[n_q]), C) ⊆ Fun(N(Ar^{n_1,…,n_q}), C)`: diagrams `A` with `A_{…} ≃ *` whenever
`i_r = j_r` for some `r`, and every square in one coordinate `r` (`j_r ≤ k ≤ n_r`) cocartesian.
For `q = 0` there are no conditions: `Fun(N(pt), C)`, the source's ⸢`(S•∞)^{(0)} = C`⸣.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 7.5.
Catalogue: ht-def-multisimplicial-gap-construction-gap-n-1-n-q-c. -/
def multiGap (C : SSet.{u}) {q : ℕ} (n : Fin q → ℕ) :
    ((ihom (nerve (multiAr.{u} n))).obj C).Subcomplex :=
  gapSubcomplex C (fun p => ∃ r, (p.down r).1.1 = (p.down r).1.2) (multiGapShape n)

/-- `Ar[θ] × ⋯ × Ar[θ]`, the diagonal action of `θ : [k] ⟶ [l]` on `Ar^{k,…,k}`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45.
Catalogue: ht-def-algebraic-k-theory-spectrum. -/
def multiArMap {q k l : ℕ} (θ : Fin (k + 1) →o Fin (l + 1)) :
    multiAr.{u} (fun _ : Fin q => k) →o multiAr.{u} (fun _ : Fin q => l) :=
  ⟨fun p => ⟨fun r => (SimplexCategory.Ar.map.{u} θ ⟨p.down r⟩).down⟩,
    fun _ _ h r => (SimplexCategory.Ar.map.{u} θ).monotone (h r)⟩

/-- `Ar[θ_1] × ⋯ × Ar[θ_q] : Ar^{k_1,…,k_q} ⟶ Ar^{l_1,…,l_q}` for `θ_r : [k_r] ⟶ [l_r]`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45,
unnumbered (following Definition 7.5).
Catalogue: ht-def-algebraic-k-theory-spectrum. -/
def multiArMapPi {q : ℕ} {k l : Fin q → ℕ} (θ : (r : Fin q) → Fin (k r + 1) →o Fin (l r + 1)) :
    multiAr.{u} k →o multiAr.{u} l :=
  ⟨fun p => ⟨fun r => (SimplexCategory.Ar.map.{u} (θ r) ⟨p.down r⟩).down⟩,
    fun _ _ h r => (SimplexCategory.Ar.map.{u} (θ r)).monotone (h r)⟩

/-- The multisimplicial ∞-category `(S∞)^{(q)}C`: `([n_1],…,[n_q]) ↦ Gap(([n_1],…,[n_q]), C)`, a
functor on `(Δ^op)^q`, a family `(θ_r)_r` acting by restriction along `Ar[θ_1] × ⋯ × Ar[θ_q]`.
For `q = 0` its one level is `Fun(N(pt), C)`, the source's ⸢`(S•∞)^{(0)} = C`⸣.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45,
unnumbered (following Definition 7.5).
Catalogue: ht-def-algebraic-k-theory-spectrum. -/
def multiSInfty (C : SSet.{u}) (q : ℕ) : (Fin q → SimplexCategoryᵒᵖ) ⥤ SSet.{u} where
  obj n := multiGap C fun r => (n r).unop.len
  map θ := gapRestrict C (multiArMapPi fun r => (θ r).unop.toOrderHom)
    (fun _ ⟨r, hr⟩ => ⟨r, congrArg (θ r).unop.toOrderHom hr⟩)
    fun _ _ ⟨r, i, j, k, hoff, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨r, (θ r).unop.toOrderHom i,
      (θ r).unop.toOrderHom j, (θ r).unop.toOrderHom k, fun t r' hr' =>
        ⟨congrArg (fun x => (SimplexCategory.Ar.map.{u} (θ r').unop.toOrderHom ⟨x⟩).down)
          (hoff t r' hr').1, congrArg (fun x => (SimplexCategory.Ar.map.{u}
            (θ r').unop.toOrderHom ⟨x⟩).down) (hoff t r' hr').2⟩,
      congrArg (Prod.map (θ r).unop.toOrderHom (θ r).unop.toOrderHom) h₁,
      congrArg (Prod.map _ _) h₂, congrArg (Prod.map _ _) h₃, congrArg (Prod.map _ _) h₄,
      congrArg (Prod.map _ _) h₅, congrArg (Prod.map _ _) h₆⟩
  map_id n := by
    apply (cancel_mono (Subcomplex.ι _)).1
    have h : nerveMap (multiArMapPi.{u} fun r => ((𝟙 n : n ⟶ n) r).unop.toOrderHom).monotone.functor
      = 𝟙 _ := rfl
    simp only [gapRestrict, Subcomplex.lift_ι, h, pre_id, NatTrans.id_app, Category.comp_id]
    exact (Category.id_comp _).symm
  map_comp θ θ' := by
    apply (cancel_mono (Subcomplex.ι _)).1
    have h : nerveMap (multiArMapPi.{u} fun r => ((θ ≫ θ') r).unop.toOrderHom).monotone.functor =
      nerveMap (multiArMapPi.{u} fun r => (θ' r).unop.toOrderHom).monotone.functor ≫
        nerveMap (multiArMapPi.{u} fun r => (θ r).unop.toOrderHom).monotone.functor := rfl
    simp only [gapRestrict, Subcomplex.lift_ι, h, pre_map, NatTrans.comp_app]
    rfl

/-- Auxiliary: the diagonal `[k] ↦ Gap(([k],…,[k]), C)` of the multisimplicial ∞-category
`(S∞)^{(q)}C = multiSInfty C q`, one `θ` acting in every coordinate (its composite with the
diagonal `Δ^op ⥤ (Δ^op)^q`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45,
unnumbered (following Definition 7.5) (auxiliary; the printed notion is `SSet.multiSInfty`).
Catalogue: ht-def-algebraic-k-theory-spectrum. -/
def multiGapDiag (C : SSet.{u}) (q : ℕ) : SimplicialObject SSet.{u} where
  obj n := multiGap C fun _ : Fin q => n.unop.len
  map θ := gapRestrict C (multiArMap θ.unop.toOrderHom)
    (fun _ ⟨r, hr⟩ => ⟨r, congrArg θ.unop.toOrderHom hr⟩)
    fun _ _ ⟨r, i, j, k, hoff, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨r, θ.unop.toOrderHom i,
      θ.unop.toOrderHom j, θ.unop.toOrderHom k, fun t r' hr' =>
        ⟨congrArg (fun x => (SimplexCategory.Ar.map.{u} θ.unop.toOrderHom ⟨x⟩).down)
          (hoff t r' hr').1, congrArg (fun x => (SimplexCategory.Ar.map.{u}
            θ.unop.toOrderHom ⟨x⟩).down) (hoff t r' hr').2⟩,
      congrArg (Prod.map θ.unop.toOrderHom θ.unop.toOrderHom) h₁, congrArg (Prod.map _ _) h₂,
      congrArg (Prod.map _ _) h₃, congrArg (Prod.map _ _) h₄, congrArg (Prod.map _ _) h₅,
      congrArg (Prod.map _ _) h₆⟩
  map_id n := by
    apply (cancel_mono (Subcomplex.ι _)).1
    have h : nerveMap (multiArMap.{u} (q := q) (𝟙 n).unop.toOrderHom).monotone.functor =
      𝟙 _ := rfl
    simp only [gapRestrict, Subcomplex.lift_ι, h, pre_id, NatTrans.id_app, Category.comp_id]
    exact (Category.id_comp _).symm
  map_comp θ θ' := by
    apply (cancel_mono (Subcomplex.ι _)).1
    have h : nerveMap (multiArMap.{u} (q := q) (θ ≫ θ').unop.toOrderHom).monotone.functor =
      nerveMap (multiArMap.{u} (q := q) θ'.unop.toOrderHom).monotone.functor ≫
        nerveMap (multiArMap.{u} (q := q) θ.unop.toOrderHom).monotone.functor := rfl
    simp only [gapRestrict, Subcomplex.lift_ι, h, pre_map, NatTrans.comp_app]
    rfl

/-- `K_C^{(q)} = |((S∞)^{(q)}_{•,…,•}C)^iso|`, realised along the diagonal.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45,
unnumbered (following Definition 7.5).
Catalogue: ht-def-algebraic-k-theory-spectrum. -/
def kTheorySpectrumSpace (C : SSet.{u}) (q : ℕ) : TopCat.{u} :=
  toTop.obj (realizationH (multiGapDiag C q ⋙ coreFunctor))

end SSet
