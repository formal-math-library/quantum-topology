import Canon.DGGPR.DecoratedCobordism
import Canon.Lyubashenko.RenormalizedInvariant
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory

/-!
# Bichrome graphs and their renormalised invariant

A bichrome graph has blue edges, labelled by objects of a category `C`, and red edges without
labels. It is a ribbon graph coloured by families of objects of `C`, one object for each label that
a red edge may get: the family of a blue edge is constant, that of a red edge is `X ↦ X`.

## Main definitions

* `DGGPR.BichromeColour`: the colours of edges, with `blue V` and `red`.
* `DGGPR.IsBichrome`: bichrome graphs.
* `DGGPR.IsLabelled`: the coloured ribbon graphs for the labels of the red cycles.
* `DGGPR.IsGraphValueAt`: the renormalised invariant of closed bichrome graphs in space.
* `DGGPR.IsRenormalizedValueAt`: the renormalised invariant of bichrome graphs in closed manifolds.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric

universe w v u

noncomputable section

namespace Supplements

/-- The closed graph of a graph `T` with `n` pairs of ends and a strand of `V` at the bottom and a
strand of `V` at the top: little arcs join the pairs below, and the strand is closed on the
right. -/
def platTrace {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
    {X : Fin n → C} {V : C} (T : RibbonDiagramB C (Lyubashenko.bottomRow n X V) (.of (V, true))) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  RibbonDiagramB.closure ((Lyubashenko.bottomArcs n X V).comp T)

end Supplements

namespace DGGPR

variable {C : Type u} [Category.{v} C]

/-- The colours of the edges and coupons of bichrome graphs: families of objects and of morphisms
of `C` indexed by the objects `X` of `C`, the labels that the red edges may get. Tensor products
and duals are formed label by label. -/
abbrev BichromeColour (C : Type u) [Category.{v} C] : Type (max v u) :=
  Discrete C ⥤ C

/-- The colour of a blue edge with the label `V`: the constant family. -/
def BichromeColour.blue (V : C) : BichromeColour C :=
  (Functor.const (Discrete C)).obj V

variable (C) in
/-- The colour of a red edge, which has no label of its own: the family `X ↦ X`. -/
def BichromeColour.red : BichromeColour C :=
  Discrete.functor fun X => X

open BichromeColour Supplements

variable [MonoidalCategory C] [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- The structure morphisms `j_X : E ⟶ X ⊗ Xᘁ` of the end `E = Fᘁ`: the duals of the structure
morphisms `i_X : X ⊗ ᘁX ⟶ F` of the coend. -/
def endLeg (X : C) : (Fᘁ : C) ⟶ X ⊗ (Xᘁ : C) :=
  (i X)ᘁ ≫ (rightDualTensorIso X (ᘁX : C)).hom

section Diagram

variable {A B : Boundary (BichromeColour C)}

/-- The coupon `c` of `D` has the edges `l` at its bottom base and the edges `l'` at its top base,
given by their colours and their directions, up or down, and it has the colour `f`. -/
def IsCoupon (D : Diagram A B) (c : Fin D.graph.coupons) (l l' : List (BichromeColour C × Bool))
    (f : Arrow (BichromeColour C)) : Prop :=
  (D.graph.legs c false).map (fun b => (D.colouring.ribbon b.1, D.graph.upward b true)) = l ∧
    (D.graph.legs c true).map (fun b => (D.colouring.ribbon b.1, D.graph.upward b false)) = l' ∧
    Arrow.mk (D.colouring.coupon c) = f

/-- The ribbon graph `D` is a **bichrome graph**.

Its edges are red, without a label, or blue, with a label in `C`; the boundary vertices are blue. A
coupon is blue or bichrome. A blue coupon has blue edges only and is labelled by a morphism of `C`.
A bichrome coupon is one of two: two red edges at the bottom, directed down and up, and at the top
a blue edge labelled by the coend `F` and directed up, or at the bottom a blue edge labelled by the
end `Fᘁ` and directed up, and two red edges at the top, directed up and down. When the red edges get
the label `X`, the bichrome coupons get the structure morphisms `i_X : Xᘁ ⊗ X ⟶ F` and
`j_X : Fᘁ ⟶ X ⊗ Xᘁ`.

Red edges end at bichrome coupons only, so with an arc across each of these they form closed curves.

See more: rggpr-3-dimensional-tqfts p.18
Convention: the red colour is the family `X ↦ X` of all labels, blue ones are constant families, for `C` with more than one object; the family `i` on `X ⊗ ᘁX` is read on `Xᘁ ⊗ X`; the end is the dual of the coend. -/
structure IsBichrome (D : Diagram A B) : Prop where
  /-- The edges are red or blue. -/
  ribbon r : D.colouring.ribbon r = red C ∨ ∃ V, D.colouring.ribbon r = blue V
  /-- The edges that end at the boundary are blue. -/
  boundary b (hb : D.graph.IsFree b) : ∃ V, D.colouring.ribbon b.1 = blue V
  /-- The coupons are blue or bichrome. -/
  coupon c :
    ((∀ top, ∀ b ∈ D.graph.legs c top, ∃ V, D.colouring.ribbon b.1 = blue V) ∧
      ∃ f : Arrow C, ∀ X, Arrow.mk ((D.colouring.coupon c).app X) = f) ∨
    IsCoupon D c [(red C, false), (red C, true)] [(blue F, true)]
      (Arrow.mk (X := ((red C)ᘁ : BichromeColour C) ⊗ red C) (Y := blue F)
        (Discrete.natTrans fun X => TensorCat.toRightCoendLeg i X.as)) ∨
    IsCoupon D c [(blue (Fᘁ : C), true)] [(red C, true), (red C, false)]
      (Arrow.mk (X := blue (Fᘁ : C)) (Y := red C ⊗ ((red C)ᘁ : BichromeColour C))
        (Discrete.natTrans fun X => endLeg i X.as))

end Diagram

/-- The points of the red edges and of the coupons that they meet, in the drawing `S`. -/
def redPart (S : Figure (BichromeColour C)) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ z ∈ S.1, z.2.2.2 = red C ∧ (z.1 = p ∨ ∃ w ∈ S.2, z.1 ∈ range w.1 ∧ p ∈ range w.1)}

/-- The sets `Z j` are the red cycles in the drawing `S`, without repetition: the connected
components of the red edges with the bichrome coupons. -/
def AreCycles (S : Figure (BichromeColour C)) {n : ℕ} (Z : Fin n → Set (ℝ × ℝ × ℝ)) : Prop :=
  Function.Injective Z ∧ range Z = connectedComponentIn (redPart S) '' redPart S

/-- The `C`-coloured drawing `S'` is the drawing `S` of a bichrome graph with the label `X j` on the
cycle `Z j`: its edges and coupons are those of `S`, their colours are the members of the families
that belong to the labels `Y` of their cycles. -/
def IsLabelled (S : Figure (BichromeColour C)) {n : ℕ} (Z : Fin n → Set (ℝ × ℝ × ℝ)) (X : Fin n → C)
    (S' : Figure C) : Prop :=
  S'.1 = {z | ∃ (c : BichromeColour C) (Y : C), (z.1, z.2.1, z.2.2.1, c) ∈ S.1 ∧
      (∀ j, z.1 ∈ Z j → Y = X j) ∧ z.2.2.2 = c.obj ⟨Y⟩} ∧
    S'.2 = {w | ∃ (f : Arrow (BichromeColour C)) (Y : C), (w.1, f) ∈ S.2 ∧
      (∀ j q, w.1 q ∈ Z j → Y = X j) ∧ w.2 = Arrow.mk (f.hom.app ⟨Y⟩)}

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]

variable {i} in
/-- The scalar `x` is a value `F'_Λ(G) = t_V(F_Λ(G_V))` of the **renormalised invariant of the
closed bichrome graph** `G` in the cube, at a blue edge of the projective colour `V`, which makes
`G` admissible: a graph `G_V` with one strand of `V` below and above closes up to `G`, and `t` is a
modified trace of the ribbon category `C`, whose twist is `θ`.

The morphism `F_Λ(G_V) : V ⟶ V` comes from a graph `T` with `n` pairs of red ends beside the strand
of `V` at the bottom, which gives `G_V` when the pairs are joined by little arcs below. Every red
cycle `Z j` runs through one of these arcs. With the labels `X` on the cycles, `T` is a graph `T'`
of `C`, and the Reshetikhin–Turaev values of these graphs are `f ∘ (i_{X₁} ⊗ ⋯ ⊗ i_{Xₙ} ⊗ V)` for a
morphism `f : F^{⊗n} ⊗ V ⟶ V`. Then `F_Λ(G_V) = f ∘ (Λ^{⊗n} ⊗ V)`, for a nonzero two-sided integral
`Λ`.

See more: rggpr-3-dimensional-tqfts p.21
Convention: a relation over all presentations, no uniqueness built in; the ideal is the projectives; `C` need not be finite or unimodular; for graphs without bichrome coupons it is the value of a cut diagram of labelled ribbons. -/
def IsGraphValueAt (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty) (V : C) (x : k) :
    Prop :=
  ModifiedTrace.IsRightTrace θ (isProjective C) t ∧ Lyubashenko.IsNonzeroIntegral hF Λ ∧
  IsBichrome i G ∧
  ∃ (n : ℕ) (T : RibbonDiagramB (BichromeColour C)
      (Lyubashenko.bottomRow n (fun _ => red C) (blue V)) (.of (blue V, true)))
    (hV : isProjective C V) (Z : Fin n → Set (ℝ × ℝ × ℝ)) (f : BraidRep.tensorPow F n ⊗ V ⟶ V),
    G.IsPresentedBy (platTrace T) ∧ AreCycles (platTrace T).figure Z ∧
    (∀ X : Fin n → C, ∃ T' : RibbonDiagramB C (Lyubashenko.bottomRow n X V) (.of (V, true)),
      IsLabelled (platTrace T).figure Z X (platTrace T').figure ∧
        Lyubashenko.bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ T') ∧
    t ⟨V, hV⟩ ((λ_ V).inv ≫ (Lyubashenko.powPoint Λ n ▷ V) ≫ f) = x

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

variable {i} in
/-- The scalar `z` is a value `L'(M, T) = D^(-1-n) δ^(-σ(L)) F'_Λ(L ∪ T)` of the **renormalised
invariant of the bichrome graph** `T` in the closed oriented manifold `M`, at a blue edge of the
projective colour `V`: some red framed link `L` with `n` components in the 3-sphere is a surgery
presentation of `(M, T)`, so that `L ∪ T` is a bichrome graph `G` in space, and `σ(L)` is the
signature of the linking matrix of `L`. The constants are those of
`Lyubashenko.IsRenormalizationPair`: `D² = Δ₊ Δ₋` and `δ = D / Δ₋` for the stabilization
coefficients, which are nonzero, so `Λ` is twist non-degenerate and `D` and `δ` are nonzero.

See more: rggpr-3-dimensional-tqfts p.22
Convention: a relation over all presentations, no uniqueness built in; `Δ₊`, `Δ₋`, `D` and `δ` are nonzero, by `Lyubashenko.IsStabilizationPair`; finiteness and unimodularity of `C` are asked where it is used; for `T` without red edges this is the renormalised invariant of a labelled graph. -/
def IsRenormalizedValueAt (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)
    (T : InManifold (BichromeColour C) o) (V : C) (z : k) : Prop :=
  Lyubashenko.IsRenormalizationPair k θ i Λ D δ ∧
  ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty)
    (κ : Fin n → Fin G.graph.ribbons) (x : k),
    CGP.IsSurgeryPresentation Tb φ G κ T ∧ (∀ j, G.colouring.ribbon (κ j) = red C) ∧
      IsGraphValueAt k θ hF Λ t G V x ∧
      z = D ^ (-1 - (n : ℤ)) * δ ^ (-((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) * x

end DGGPR

end
