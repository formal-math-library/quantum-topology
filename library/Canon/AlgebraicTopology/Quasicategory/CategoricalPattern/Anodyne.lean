import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
import Canon.CategoryTheory.Presentable.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
/-!
# Anodyne maps of a categorical pattern

Induced patterns, products of patterns and compatible maps, the anodyne maps of a categorical
pattern `P`, and the `P`-equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet.CategoricalPattern

variable {S S' : SSet.{u}} (P : CategoricalPattern S)

/-- The *induced pattern* `P_X = (M, T', {p_β})` on `X = (X, M)` in `(Set⁺_Δ)_{/P}`: `T'` is the
preimage of `T`, `β = (α, p_β)` ranges over lifts `p_β : K_α^◁ → X` of `p_α` with edges in `M`.
See more: Lurie, Higher Algebra, Remark B.1.5.
Catalogue: ht-con-induced-categorical-pattern-on-an-object-over-p. -/
def induced (X : P.MarkedOver) : CategoricalPattern X.obj.obj where
  markedEdges := X.obj.marked ()
  markedTriangles := {t | X.obj.hom.app _ t ∈ P.markedTriangles}
  degenerate_subset_markedEdges := X.obj.degenerate_subset ()
  degenerate_subset_markedTriangles _ ht :=
    P.degenerate_subset_markedTriangles (degenerate_app_apply ht _)
  Index := Σ α, {q : leftCone (P.diagramBase α) ⟶ X.obj.obj //
    q ≫ X.obj.hom = P.diagram α ∧ ∀ e, q.app _ e ∈ X.obj.marked ()}
  diagramBase β := P.diagramBase β.1
  diagram β := β.2.1
  diagram_edge_mem β := β.2.2.2
  diagram_triangle_mem β t := by
    change (β.2.1 ≫ X.obj.hom).app _ t ∈ P.markedTriangles
    rw [β.2.2.1]
    exact P.diagram_triangle_mem β.1 t

/-- The *product pattern* `P × P'` on `S × S'`: edges and 2-simplices are marked when both
projections are; the diagrams are `K_α^◁ → S × {s'}` (`s' ∈ S'_0`), `L_β^◁ → {s} × S'` (`s ∈ S_0`).
See more: Lurie, Higher Algebra, Definition B.1.8.
Catalogue: ht-def-product-of-two-categorical-patterns. -/
noncomputable def prod (P' : CategoricalPattern S') : CategoricalPattern (S ⊗ S') where
  markedEdges := {e | (fst S S').app _ e ∈ P.markedEdges ∧ (snd S S').app _ e ∈ P'.markedEdges}
  markedTriangles :=
    {t | (fst S S').app _ t ∈ P.markedTriangles ∧ (snd S S').app _ t ∈ P'.markedTriangles}
  degenerate_subset_markedEdges _ h := ⟨P.degenerate_subset_markedEdges
    (degenerate_app_apply h _), P'.degenerate_subset_markedEdges (degenerate_app_apply h _)⟩
  degenerate_subset_markedTriangles _ h := ⟨P.degenerate_subset_markedTriangles
    (degenerate_app_apply h _), P'.degenerate_subset_markedTriangles (degenerate_app_apply h _)⟩
  Index := (P.Index × S' _⦋0⦌) ⊕ (S _⦋0⦌ × P'.Index)
  diagramBase := Sum.elim (fun a => P.diagramBase a.1) (fun b => P'.diagramBase b.2)
  diagram := fun
    | .inl a => lift (P.diagram a.1) (SSet.const a.2)
    | .inr b => lift (SSet.const b.1) (P'.diagram b.2)
  diagram_edge_mem := fun
    | .inl a, e => ⟨by
        change (lift (P.diagram a.1) (SSet.const a.2) ≫ fst S S').app _ e ∈ _
        rw [lift_fst]; exact P.diagram_edge_mem a.1 e, P'.degenerate_subset_markedEdges <| by
        change (lift (P.diagram a.1) (SSet.const a.2) ≫ snd S S').app _ e ∈ _
        rw [lift_snd]; exact ⟨0, Nat.one_pos, _, a.2, rfl⟩⟩
    | .inr b, e => ⟨P.degenerate_subset_markedEdges <| by
        change (lift (SSet.const b.1) (P'.diagram b.2) ≫ fst S S').app _ e ∈ _
        rw [lift_fst]; exact ⟨0, Nat.one_pos, _, b.1, rfl⟩, by
        change (lift (SSet.const b.1) (P'.diagram b.2) ≫ snd S S').app _ e ∈ _
        rw [lift_snd]; exact P'.diagram_edge_mem b.2 e⟩
  diagram_triangle_mem := fun
    | .inl a, t => ⟨by
        change (lift (P.diagram a.1) (SSet.const a.2) ≫ fst S S').app _ t ∈ _
        rw [lift_fst]; exact P.diagram_triangle_mem a.1 t,
      P'.degenerate_subset_markedTriangles <| by
        change (lift (P.diagram a.1) (SSet.const a.2) ≫ snd S S').app _ t ∈ _
        rw [lift_snd]; exact ⟨0, Nat.two_pos, _, a.2, rfl⟩⟩
    | .inr b, t => ⟨P.degenerate_subset_markedTriangles <| by
        change (lift (SSet.const b.1) (P'.diagram b.2) ≫ fst S S').app _ t ∈ _
        rw [lift_fst]; exact ⟨0, Nat.two_pos, _, b.1, rfl⟩, by
        change (lift (SSet.const b.1) (P'.diagram b.2) ≫ snd S S').app _ t ∈ _
        rw [lift_snd]; exact P'.diagram_triangle_mem b.2 t⟩

/-- A map `f : S → S'` is *compatible* with `P` on `S` and `P'` on `S'` if it carries `M_S` into
`M_{S'}`, `T` into `T'`, and each `K_α^◁ → S → S'` belongs to the family `{p'_β}`: for some `β`,
`K'_β = K_α` and `p'_β = p_α ≫ f` (a member of the family, not a reparametrisation of one).
See more: Lurie, Higher Algebra, Definition B.2.8.
Catalogue: ht-def-map-of-simplicial-sets-compatible-with-categorical-patterns. -/
structure IsCompatibleMap (P' : CategoricalPattern S') (f : S ⟶ S') : Prop where
  /-- `f` carries marked edges to marked edges. -/
  map_markedEdges : ∀ e ∈ P.markedEdges, f.app _ e ∈ P'.markedEdges
  /-- `f` carries marked 2-simplices to marked 2-simplices. -/
  map_markedTriangles : ∀ t ∈ P.markedTriangles, f.app _ t ∈ P'.markedTriangles
  /-- Each `p_α ≫ f` is one of the diagrams of `P'`, with its cone base. -/
  map_diagram (α : P.Index) : ∃ β : P'.Index,
    (⟨P.diagramBase α, P.diagram α ≫ f⟩ : Σ K : SSet.{u}, leftCone K ⟶ S') =
      ⟨P'.diagramBase β, P'.diagram β⟩

/-- The object `(B, M)` of `(Set⁺_Δ)_{/P}` over `b : B → S`, for a marking `M` over `M_S`.
See more: Lurie, Higher Algebra, Definition B.1.1.
Catalogue: ht-def-p-anodyne-morphism. -/
def ofMarking {B : SSet.{u}} (b : B ⟶ S) (M : Set (B _⦋1⦌)) (hd : B.degenerate 1 ⊆ M)
    (hM : ∀ e ∈ M, b.app _ e ∈ P.markedEdges) : P.MarkedOver :=
  ⟨⟨B, b, fun _ => M, fun _ => hd⟩, hM⟩

/-- The map `(A, M_A) → (B, M_B)` of `(Set⁺_Δ)_{/P}` underlain by `i : A → B`, over `b : B → S`.
See more: Lurie, Higher Algebra, Definition B.1.1.
Catalogue: ht-def-p-anodyne-morphism. -/
def homOfMarking {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S) (MA : Set (A _⦋1⦌))
    (MB : Set (B _⦋1⦌)) (hA : A.degenerate 1 ⊆ MA) (hB : B.degenerate 1 ⊆ MB)
    (hMB : ∀ e ∈ MB, b.app _ e ∈ P.markedEdges) (hi : ∀ e ∈ MA, i.app _ e ∈ MB) :
    P.ofMarking (i ≫ b) MA hA (fun e he => hMB _ (hi e he)) ⟶ P.ofMarking b MB hB hMB :=
  ⟨⟨i, rfl, fun _ => hi⟩⟩

/-- The simplicial set `Q = Δ⁰ ⨿_{Δ^{0,2}} Δ³ ⨿_{Δ^{1,3}} Δ⁰` of the generators (A1): `Δ³` with
the edges `{0,2}` and `{1,3}` collapsed to vertices.
See more: Lurie, Higher Algebra, Definition B.1.1.
Catalogue: ht-def-p-anodyne-morphism. -/
noncomputable def anodyneQ : SSet.{u} :=
  pushout (yonedaEquiv.symm (stdSimplex.edge.{u} 3 1 3 (by decide)) ≫
      pushout.inl (yonedaEquiv.symm (stdSimplex.edge.{u} 3 0 2 (by decide)))
        (stdSimplex.{u}.map (SimplexCategory.σ 0)))
    (stdSimplex.{u}.map (SimplexCategory.σ 0))

/-- The generating P-anodyne maps (A0), (A1), (B0), (B1), (C0), (C1), (C2) (in this order).
See more: Lurie, Higher Algebra, Definition B.1.1.
Catalogue: ht-def-p-anodyne-morphism. -/
noncomputable def anodyneGenerators : MorphismProperty P.MarkedOver :=
  MorphismProperty.ofHoms (fun σ : {σ : Δ[2] ⟶ S //
      yonedaEquiv σ ∈ P.markedTriangles ∧ ∀ e, σ.app _ e ∈ P.markedEdges} =>
    P.homOfMarking (𝟙 _) σ.1 ((SSet.horn 2 1).obj _ ∪ SSet.degenerate _ 1) Set.univ
      Set.subset_union_right (Set.subset_univ _) (fun e _ => σ.2.2 e) fun _ _ => trivial) ⊔
  MorphismProperty.ofHoms (fun q : {q : anodyneQ ⟶ S //
      (∀ e, q.app _ e ∈ P.markedEdges) ∧ ∀ t, q.app _ t ∈ P.markedTriangles} =>
    P.homOfMarking (𝟙 _) q.1 (SSet.degenerate _ 1) Set.univ subset_rfl (Set.subset_univ _)
      (fun e _ => q.2.1 e) fun _ _ => trivial) ⊔
  MorphismProperty.ofHoms (fun e : {e : Δ[1] ⟶ S // ∀ x, e.app _ x ∈ P.markedEdges} =>
    P.homOfMarking (stdSimplex.map (SimplexCategory.δ 1)) e.1 Set.univ Set.univ
      (Set.subset_univ _) (Set.subset_univ _) (fun x _ => e.2 x) fun _ _ => trivial) ⊔
  MorphismProperty.ofHoms (fun α : P.Index =>
    P.homOfMarking (leftConeIncl.app (P.diagramBase α)) (P.diagram α) Set.univ Set.univ
      (Set.subset_univ _) (Set.subset_univ _) (fun e _ => P.diagram_edge_mem α e)
      fun _ _ => trivial) ⊔
  MorphismProperty.ofHoms (fun σ : Σ n : ℕ, {σ : Δ[n + 2] ⟶ S //
      σ.app _ (stdSimplex.triangle 0 1 (Fin.last _) (Fin.zero_le _) (Fin.le_last _)) ∈
        P.markedTriangles ∧ σ.app _ (stdSimplex.edge _ 0 1 (Fin.zero_le _)) ∈ P.markedEdges} =>
    P.homOfMarking (SSet.horn (σ.1 + 2) 0).ι σ.2.1
      {e | (SSet.horn (σ.1 + 2) 0).ι.app _ e ∈
        {stdSimplex.edge _ 0 1 (Fin.zero_le _)} ∪ SSet.degenerate _ 1}
      ({stdSimplex.edge _ 0 1 (Fin.zero_le _)} ∪ SSet.degenerate _ 1)
      (fun _ h => Or.inr (degenerate_app_apply h _)) Set.subset_union_right (by
        rintro e (rfl | h)
        · exact σ.2.2.2
        · exact P.degenerate_subset_markedEdges (degenerate_app_apply h _)) fun _ h => h) ⊔
  MorphismProperty.ofHoms (fun σ : Σ (n : ℕ) (i : Fin (n + 1)),
      {σ : Δ[n] ⟶ S // 0 < i ∧ i < Fin.last n} =>
    P.homOfMarking (SSet.horn σ.1 σ.2.1).ι σ.2.2.1 (SSet.degenerate _ 1) (SSet.degenerate _ 1)
      subset_rfl subset_rfl (fun _ h => P.degenerate_subset_markedEdges (degenerate_app_apply h _))
      fun _ h => degenerate_app_apply h _) ⊔
  MorphismProperty.ofHoms (fun f : Σ (α : P.Index) (n : ℕ),
      {f : join.obj (Δ[n + 1], P.diagramBase α) ⟶ S // join.map
        ((stdSimplex.map (SimplexCategory.const _ _ (Fin.last _)), 𝟙 _) :
          (Δ[0], P.diagramBase α) ⟶ (Δ[n + 1], P.diagramBase α)) ≫ f = P.diagram α} =>
    let j := join.map ((stdSimplex.map (SimplexCategory.const _ _ (Fin.last _)), 𝟙 _) :
      (Δ[0], P.diagramBase f.1) ⟶ (Δ[f.2.1 + 1], P.diagramBase f.1))
    let i := join.map (((SSet.boundary (f.2.1 + 1)).ι, 𝟙 _) :
      ((SSet.boundary (f.2.1 + 1) : SSet.{u}), P.diagramBase f.1) ⟶ (Δ[f.2.1 + 1], _))
    P.homOfMarking i f.2.2.1 {e | i.app _ e ∈ Set.range (j.app _) ∪ SSet.degenerate _ 1}
      (Set.range (j.app _) ∪ SSet.degenerate _ 1) (fun _ h => Or.inr (degenerate_app_apply h _))
      Set.subset_union_right (by
        rintro _ (⟨e, rfl⟩ | h)
        · change (j ≫ f.2.2.1).app _ e ∈ _
          rw [f.2.2.2]; exact P.diagram_edge_mem f.1 e
        · exact P.degenerate_subset_markedEdges (degenerate_app_apply h _)) fun _ h => h)

/-- The *P-anodyne* morphisms: the smallest weakly saturated class (stable under pushouts,
retracts and transfinite composition) containing the generators (A0)–(C2).
See more: Lurie, Higher Algebra, Definition B.1.1.
Catalogue: ht-def-p-anodyne-morphism. -/
noncomputable def anodyne : MorphismProperty P.MarkedOver :=
  MorphismProperty.weakSaturation.{u} P.anodyneGenerators

/-- `Z` has the *extension property* against the P-anodyne maps: every map `A → Z` extends along
every P-anodyne `A → B`. By HA Proposition B.1.6 these are exactly the P-fibered objects.
See more: Lurie, Higher Algebra, Definition B.2.1.
Catalogue: ht-def-p-equivalence. -/
def HasAnodyneExtensions (Z : P.MarkedOver) : Prop :=
  ∀ ⦃A B : P.MarkedOver⦄ (i : A ⟶ B), P.anodyne i → ∀ g : A ⟶ Z, ∃ h : B ⟶ Z, i ≫ h = g

/-- A *P-equivalence* `f : X → Y`: for every P-fibered `Z` (extension property against P-anodyne
maps), `Map♯_S(Y, Z) → Map♯_S(X, Z)` is a homotopy equivalence (two-sided homotopy inverse).
See more: Lurie, Higher Algebra, Definition B.2.1.
Catalogue: ht-def-p-equivalence. -/
def IsPEquivalence {X Y : P.MarkedOver} (f : X ⟶ Y) : Prop :=
  ∀ Z, P.HasAnodyneExtensions Z → ∃ g : mapping X Z ⟶ mapping Y Z,
    Nonempty (SSet.Homotopy (SSet.MarkedOver.mappingPrecomp f.hom Z.obj ≫ g) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (g ≫ SSet.MarkedOver.mappingPrecomp f.hom Z.obj) (𝟙 _))

end SSet.CategoricalPattern
