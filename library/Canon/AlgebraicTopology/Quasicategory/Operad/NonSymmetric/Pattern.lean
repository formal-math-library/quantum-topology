import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Generalized
import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SimplexCategory

/-- `K_{[n]}`: the inert `[n] → [1]` of `Δᵒᵖ`, the (discrete) full subcategory of `G_{[n]/}`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
abbrev SegalUnder (n : ℕ) : Type :=
  ObjectProperty.FullSubcategory fun x : ElementaryUnder n => x.right.obj.obj.unop.len = 1

/-- The Segal cone `p_{[n]} : K_{[n]}^◁ → Δᵒᵖ`, cone point `[n]`, legs the inert `[n] → [1]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
def segalCone (n : ℕ) : WithInitial (SegalUnder n) ⥤ SimplexCategoryᵒᵖ :=
  WithInitial.map (ObjectProperty.ι _) ⋙ elementaryCone n

/-- The cone `(G_{[n]/})^◁ → Δᵒᵖ_int` (all legs inert), cone point `[n]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.2.
Catalogue: ht-con-the-categorical-pattern-o-ns-triv. -/
def elementaryInertCone (n : ℕ) : WithInitial (ElementaryUnder n) ⥤ InertOp :=
  WithInitial.lift (StructuredArrow.proj _ _ ⋙ ObjectProperty.ι _) (fun x => x.hom)
    fun _ _ f => StructuredArrow.w f

end SimplexCategory

namespace SSet

open SimplexCategory

variable {X S : SSet.{u}}

/-- `c : K^◁ → X` is a *`π`-limit diagram* (HTT 4.3.1.1): every `σ : ∂Δ^{m+1} ⋆ K → X` equal to
`c` on `{m+1} ⋆ K`, over `τ : Δ^{m+1} ⋆ K → S`, extends to `Δ^{m+1} ⋆ K` over `τ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.2.3.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
def IsJoinRelativeLimit {K : SSet.{u}} (π : X ⟶ S) (c : leftCone K ⟶ X) : Prop :=
  ∀ (m : ℕ) (v : Δ[0] ⟶ (∂Δ[m + 1] : SSet.{u})),
    v ≫ (∂Δ[m + 1]).ι = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)) →
    ∀ (σ : join.obj ((∂Δ[m + 1] : SSet.{u}), K) ⟶ X) (τ : join.obj (Δ[m + 1], K) ⟶ S),
      join.map (Prod.mkHom v (𝟙 K)) ≫ σ = c →
        join.map (Prod.mkHom (∂Δ[m + 1]).ι (𝟙 K)) ≫ τ = σ ≫ π →
          ∃ ω, join.map (Prod.mkHom (∂Δ[m + 1]).ι (𝟙 K)) ≫ ω = σ ∧ ω ≫ π = τ

section

variable {J C : Type} [SmallCategory J] [SmallCategory C]

local notation "NJ" => (uliftFunctor.obj (nerve J) : SSet)

/-- `d : N(J)^◁ → N(C)` *is the nerve of the cone* `F : J^◁ ⥤ C`: it is `N(F|J)` on `N(J)`,
sends the cone point to `F(∗)` and the cone edge `∗ → x` to `F(∗ → x)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
def IsNerveCone (F : WithInitial J ⥤ C)
    (d : leftCone (uliftFunctor.obj (nerve J) : SSet.{u}) ⟶ uliftFunctor.obj (nerve C)) : Prop :=
  leftConeIncl.app NJ ≫ d = uliftFunctor.map (nerveMap (WithInitial.incl ⋙ F)) ∧
  d.app _ (yonedaEquiv (leftConePoint.app NJ)) = ULift.up (ComposableArrows.mk₀ (F.obj .star)) ∧
  ∀ (x : J) (ε : (leftCone NJ) _⦋1⦌), (leftCone NJ).δ 1 ε = yonedaEquiv (leftConePoint.app NJ) →
    (leftCone NJ).δ 0 ε = (leftConeIncl.app NJ).app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ x)) →
      d.app _ ε = ULift.up (ComposableArrows.mk₁ (F.map (WithInitial.homTo x)))

end

/-- `s` is a *coCartesian section* of `p`: `s ≫ p = 𝟙` and `s` carries edges to `p`-coCartesian
edges.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.2.3.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
def IsCocartesianSection {E B : SSet.{u}} (p : E ⟶ B) (s : B ⟶ E) : Prop :=
  s ≫ p = 𝟙 B ∧ ∀ e, s.app _ e ∈ cocartesianEdges p

/-- Every lift of `e` over the edge `ι` to `X ×_S Δⁿ` (along `σ`) is coCartesian over `Δⁿ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.2.3.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
def IsCocartesianOver (π : X ⟶ S) {n : ℕ} (σ : S _⦋n⦌) (ι : (Δ[n] : SSet.{u}) _⦋1⦌)
    (e : X _⦋1⦌) : Prop :=
  ∀ ê : (pullback π (yonedaEquiv.symm σ)) _⦋1⦌, (pullback.fst π _).app _ ê = e →
    (pullback.snd π (yonedaEquiv.symm σ)).app _ ê = ι →
      ê ∈ cocartesianEdges (pullback.snd π (yonedaEquiv.symm σ))

namespace CategoricalPattern

/-- `X = (X, M)` over `P` is *`P`-fibered*: (1) `f : X → S` is an inner fibration; (2) over each
`e ∈ M_S`, `X ×_S Δ¹ → Δ¹` is a coCartesian fibration; (3) `M` is the edges over `M_S` that are
coCartesian in `X ×_S Δ¹`; (4) a marked edge over `Δ^{0,1}` of `σ ∈ T` is coCartesian in
`X ×_S Δ²`; (5') coCartesian sections over `K_α` extend to `K_α^◁`; (6) coCartesian sections
over `K_α^◁` are `f`-limit diagrams.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.2.3.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 3).
Catalogue: ht-def-p-fibered-object. -/
structure IsFibered (P : CategoricalPattern S) (X : SSet.MarkedOver S Unit) : Prop where
  innerFibration : innerFibrations X.hom
  cocartesianFibration (f : S _⦋1⦌) :
    f ∈ P.markedEdges → IsCocartesianFibration (pullback.snd X.hom (yonedaEquiv.symm f))
  marked_iff (e : X.obj _⦋1⦌) : e ∈ X.marked () ↔ X.hom.app _ e ∈ P.markedEdges ∧
    IsCocartesianOver X.hom (X.hom.app _ e) (yonedaEquiv (𝟙 Δ[1])) e
  marked_triangle (e : X.obj _⦋1⦌) (σ : S _⦋2⦌) : e ∈ X.marked () → σ ∈ P.markedTriangles →
    IsCocartesianOver X.hom σ ((Δ[2] : SSet.{u}).δ 2 (yonedaEquiv (𝟙 Δ[2]))) e
  extend_section (α : P.Index)
    (s₀ : P.diagramBase α ⟶ pullback X.hom (leftConeIncl.app _ ≫ P.diagram α)) :
    IsCocartesianSection (pullback.snd _ _) s₀ →
      ∃ s, IsCocartesianSection (pullback.snd X.hom (P.diagram α)) s ∧
        leftConeIncl.app _ ≫ s ≫ pullback.fst _ _ = s₀ ≫ pullback.fst _ _
  isLimit (α : P.Index) (s : leftCone (P.diagramBase α) ⟶ pullback X.hom (P.diagram α)) :
    IsCocartesianSection (pullback.snd _ _) s → IsJoinRelativeLimit X.hom (s ≫ pullback.fst _ _)

/-- The pattern on `N(C)` with marking `M`, all 2-simplices, and as diagrams the maps
`d : N(J_n)^◁ → N(C)` that are the nerve of `F n : J_n^◁ ⥤ C` and carry edges into `M`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
def ofNerveCones {C : Type} [SmallCategory C]
    (M : Set ((uliftFunctor.obj (nerve C) : SSet.{u}) _⦋1⦌))
    (hM : (uliftFunctor.obj (nerve C) : SSet.{u}).degenerate 1 ⊆ M) (J : ℕ → Type)
    [∀ n, SmallCategory (J n)] (F : ∀ n, WithInitial (J n) ⥤ C) :
    CategoricalPattern (uliftFunctor.obj (nerve C) : SSet.{u}) where
  markedEdges := M
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := hM
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := Σ n : ℕ, {d // IsNerveCone.{u} (F n) d ∧ ∀ e, d.app _ e ∈ M}
  diagramBase a := uliftFunctor.obj (nerve (J a.1))
  diagram a := a.2.1
  diagram_edge_mem a e := a.2.2.2 e
  diagram_triangle_mem _ _ := trivial

/-- The pattern `(C, M, ∅)`: marking `M`, all 2-simplices, no cone diagrams.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
second bullet.
Catalogue: ht-con-the-categorical-pattern-p-eq-c-and-the-over-category-cat-c. -/
def ofMarkingNoCones (C : SSet.{u}) (M : Set (C _⦋1⦌)) (hM : C.degenerate 1 ⊆ M) :
    CategoricalPattern C :=
  { markedEdges := M, markedTriangles := Set.univ, degenerate_subset_markedEdges := hM
    degenerate_subset_markedTriangles := Set.subset_univ _, Index := PEmpty
    diagramBase := PEmpty.elim, diagram := fun α => α.elim
    diagram_edge_mem := fun α => α.elim, diagram_triangle_mem := fun α => α.elim }

/-- `O_ns = (Δᵒᵖ, Int_ns, {p_{[n]} : K_{[n]}^◁ → Δᵒᵖ})`: inert edges marked, the Segal cones.
The cone written `K_{[n]}^⊳` in the source is read as the cone with an initial cone point
(`leftCone K = Δ[0] ⋆ K`, `WithInitial`), since Definition 3.2.3 (3), (4) asks that the
pullback along `p_α` be classified by a limit diagram `K_α^⊳ → Cat∞` and that coCartesian
sections be `π`-limit diagrams.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(i).
Catalogue: ht-con-the-categorical-pattern-o-ns-governing-non-symmetric-operads. -/
def nonSymmetricOperad : CategoricalPattern deltaOpNerve.{u} :=
  ofNerveCones ({e | IsInertDeltaOpEdge e} ∪ deltaOpNerve.degenerate 1) Set.subset_union_right
    SegalUnder segalCone

/-- `M = (Δᵒᵖ, N(Δᵒᵖ)₁, {p_{[n]} : K_{[n]}^◁ → Δᵒᵖ})`: every edge marked, the Segal cones.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(ii).
Catalogue: ht-con-the-categorical-pattern-m-governing-monoidal-categories. -/
def monoidal : CategoricalPattern deltaOpNerve.{u} :=
  ofNerveCones Set.univ (Set.subset_univ _) SegalUnder segalCone

/-- `O_ns^gen = (Δᵒᵖ, Int_ns, {(G_{[n]/})^◁ → Δᵒᵖ})`: inert edges marked, cones on `G_{[n]/}`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(iii).
Catalogue: ht-con-the-categorical-pattern-o-ns-gen-governing-generalized-non-s. -/
def generalizedOperad : CategoricalPattern deltaOpNerve.{u} :=
  ofNerveCones ({e | IsInertDeltaOpEdge e} ∪ deltaOpNerve.degenerate 1) Set.subset_union_right
    ElementaryUnder elementaryCone

/-- `D = (Δᵒᵖ, N(Δᵒᵖ)₁, {(G_{[n]/})^◁ → Δᵒᵖ})`: every edge marked, the cones on `G_{[n]/}`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.4(iv).
Catalogue: ht-con-the-categorical-pattern-d-governing-double-categories. -/
def double : CategoricalPattern deltaOpNerve.{u} :=
  ofNerveCones Set.univ (Set.subset_univ _) ElementaryUnder elementaryCone

/-- `O_ns^triv = (Δᵒᵖ_int, N(Δᵒᵖ_int)₁, {(G_{[n]/})^◁ → Δᵒᵖ_int})`: every edge marked.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.2.
Catalogue: ht-con-the-categorical-pattern-o-ns-triv. -/
def trivialOperad : CategoricalPattern (uliftFunctor.obj (nerve InertOp) : SSet.{u}) :=
  ofNerveCones Set.univ (Set.subset_univ _) ElementaryUnder elementaryInertCone

/-- `P^eq_C = (C, ιC₁, ∅)`: the equivalences (edges with an inverse, `Edge.InvStruct`) marked.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
second bullet.
Catalogue: ht-con-the-categorical-pattern-p-eq-c-and-the-over-category-cat-c. -/
def equivalences (C : SSet.{u}) : CategoricalPattern C :=
  ofMarkingNoCones C ({e | Nonempty (Edge.InvStruct (Edge.mk' e))} ∪ C.degenerate 1)
    Set.subset_union_right

/-- `P^coCart_{C,D} = (C, D₁, ∅)` for `D ⊆ C`: the edges of `D` (and the identities) marked.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Examples 3.2.11,
third bullet.
Catalogue: ht-con-the-categorical-pattern-p-cocart-c-d-and-the-category-cocart. -/
def cocartesianOver (C : SSet.{u}) (D : C.Subcomplex) : CategoricalPattern C :=
  ofMarkingNoCones C (D.obj (op ⦋1⦌) ∪ C.degenerate 1) Set.subset_union_right

end CategoricalPattern

end SSet
