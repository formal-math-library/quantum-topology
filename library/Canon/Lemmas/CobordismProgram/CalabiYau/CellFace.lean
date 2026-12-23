import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.CoherentFibration

/-!
# Restriction to the two faces of a family of discs

Restriction of a family of 2-morphisms over the round discs to its source and target is
restriction along the inclusion of the two horizontal edges of the shape, so into Kan levels it is
a fibration: the strict pullback of lifts is a homotopy pullback.

## Main results

* `CobordismProgram.fibration_lift_cellFace`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram

variable (K : SSet.{0})

/-- The map out of the empty simplicial set. -/
def fromEmpty : (discrete.obj PEmpty : SSet.{0}) ⟶ K where
  app _ := ↾fun e => PEmpty.elim e
  naturality _ _ _ := by ext e; exact PEmpty.elim e

/-- `K` at both ends of an interval and nothing over the interval. -/
abbrev endsDiagram : Ends ⥤ SSet.{0} :=
  WidePushoutShape.wideSpan (discrete.obj PEmpty) (fun _ => K) fun _ => fromEmpty K

/-- `K` at both horizontal edges of the shape of a 2-morphism and nothing in between. -/
abbrev edgesDiagram : Ends × UnitalArrowShape ⥤ SSet.{0} :=
  CategoryTheory.Prod.fst _ _ ⋙ endsDiagram K

/-- The inclusion of the horizontal edges. -/
def edgesInclusion : edgesDiagram K ⟶ (Functor.const _).obj K where
  app w := Option.rec (motive := fun e => (endsDiagram K).obj e ⟶ K) (fromEmpty K)
    (fun _ => 𝟙 K) w.1
  naturality := by
    rintro ⟨e, w⟩ ⟨e', w'⟩ ⟨f, g⟩
    cases f with
    | id => cases e <;> rfl
    | init j => ext n x; exact PEmpty.elim x

/-- The edge at the height `j`. -/
def edgeIncl (j : Fin 2) : (Functor.const UnitalArrowShape).obj K ⟶
    Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ edgesDiagram K where
  app _ := 𝟙 K
  naturality _ _ _ := rfl

instance (w : Ends × UnitalArrowShape) : Mono ((edgesInclusion K).app w) := by
  obtain ⟨e, w⟩ := w
  cases e with
  | none =>
    exact (NatTrans.mono_iff_mono_app _).2 fun m =>
      (CategoryTheory.mono_iff_injective _).2 fun x => PEmpty.elim x
  | some j => exact inferInstanceAs (Mono (𝟙 K))

/-- A chain that starts on an edge stays there. -/
theorem chain_edge {n : ℕ} (σ : ComposableArrows (Ends × UnitalArrowShape) n) {j : Fin 2}
    (h : σ.left.1 = some j) (i : Fin (n + 1)) : (σ.obj i).1 = some j := by
  have f := (σ.map (homOfLE (Fin.zero_le i))).1
  change σ.left.1 ⟶ _ at f
  rw [h] at f
  generalize (σ.obj i).1 = e at f
  cases f
  rfl

variable (G : SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- Restriction of families on both edges to the edge at the height `j`. -/
def edgeFace (j : Fin 2) : coherentNat (edgesDiagram K) (unitalCellIndex ⋙ G) ⟶
    coherentNat ((Functor.const UnitalArrowShape).obj K) (unitalArrowIndex ⋙ lowIndex ⋙ G) :=
  coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
    coherentNat.precomp (edgeIncl K j) _ ≫
      coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G)

variable {K G} in
/-- The family on both edges with given restrictions. -/
def edgesFamily {P : SSet.{0}}
    (φ : Fin 2 → CoherentFamily ((Functor.const UnitalArrowShape).obj K)
      (unitalArrowIndex ⋙ lowIndex ⋙ G) P) :
    CoherentFamily (edgesDiagram K) (unitalCellIndex ⋙ G) P :=
  fun n σ => Option.rec
    (motive := fun e => σ.left.1 = e → ((endsDiagram K).obj e ⊗ Δ[n] ⊗ P ⟶
      (unitalCellIndex ⋙ G).obj σ.right))
    (fun _ => { app := fun m => ↾fun x => PEmpty.elim x.1
                naturality := fun _ _ _ => by ext x; exact PEmpty.elim x.1 })
    (fun j h => φ j n (σ ⋙ CategoryTheory.Prod.snd _ _) ≫
      (unitalCellIndex ⋙ G).map
        (eqToHom (Prod.ext (chain_edge σ h _).symm rfl : ((some j : Ends), σ.right.2) = σ.right)))
    σ.left.1 rfl

variable {K G} in
/-- A chain starting on an edge is a chain of the edge. -/
theorem exists_edge_chain {n : ℕ} (σ : ComposableArrows (Ends × UnitalArrowShape) n) {j : Fin 2}
    (h : σ.left.1 = some j) : ∃ τ : ComposableArrows UnitalArrowShape n,
      σ = τ ⋙ Prod.sectR (C := Ends) (some j) UnitalArrowShape :=
  ⟨σ ⋙ CategoryTheory.Prod.snd _ _, CategoryTheory.Functor.ext
    (fun i => Prod.ext (chain_edge σ h i) rfl)
    fun a b f => Prod.ext (Subsingleton.elim _ _) (by
      have key : ∀ {x y : Ends × UnitalArrowShape} (e : x = y) (e' : x.2 = y.2),
          (eqToHom e).2 = eqToHom e' := fun e _ => by cases e; rfl
      refine Eq.trans ?_ (congrArg₂ (fun s t => s ≫ (σ.map f).2 ≫ t)
        (key (Prod.ext (chain_edge σ h a) rfl : σ.obj a = (some j, (σ.obj a).2)) rfl).symm
        (key (Prod.ext (chain_edge σ h b).symm rfl : ((some j : Ends), (σ.obj b).2) = σ.obj b)
          rfl).symm)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩

variable {K G} in
/-- The family on both edges, at a chain of an edge. -/
theorem edgesFamily_edge {P : SSet.{0}}
    (φ : Fin 2 → CoherentFamily ((Functor.const UnitalArrowShape).obj K)
      (unitalArrowIndex ⋙ lowIndex ⋙ G) P) {n : ℕ} (j : Fin 2)
    (τ : ComposableArrows UnitalArrowShape n) :
    edgesFamily φ n (τ ⋙ Prod.sectR (C := Ends) (some j) UnitalArrowShape) = φ j n τ :=
  (congrArg (fun f => φ j n τ ≫ f) (show (unitalCellIndex ⋙ G).map
      (eqToHom (rfl : ((some j : Ends), τ.right) = ((some j : Ends), τ.right))) = 𝟙 _ from
    (unitalCellIndex ⋙ G).map_id _)).trans (Category.comp_id _)

/-- A map along an edge is the map of the shape of a 1-morphism. -/
theorem map_edge (j : Fin 2) {v w : UnitalArrowShape} (f : v ⟶ w) :
    (unitalCellIndex ⋙ G).map ((Prod.sectR (C := Ends) (some j) UnitalArrowShape).map f) =
      (unitalArrowIndex ⋙ lowIndex ⋙ G).map f :=
  congrArg G.map ((Category.comp_id _).symm.trans
    (((heightFace j).naturality f).trans (Category.id_comp _)))

variable {K G} in
/-- The family on both edges with coherent restrictions is coherent. -/
theorem isCoherent_edgesFamily {P : SSet.{0}}
    {φ : Fin 2 → CoherentFamily ((Functor.const UnitalArrowShape).obj K)
      (unitalArrowIndex ⋙ lowIndex ⋙ G) P} (hφ : ∀ j, (φ j).IsCoherent) :
    (edgesFamily φ).IsCoherent := by
  intro k n θ σ
  cases h : σ.left.1 with
  | none =>
    ext m x
    exact PEmpty.elim (h ▸ x.1 : ((endsDiagram K).obj none).obj m)
  | some j =>
    obtain ⟨τ, rfl⟩ := exists_edge_chain σ h
    show _ ≫ edgesFamily φ k ((nerve UnitalArrowShape).map θ.op τ ⋙
        Prod.sectR (C := Ends) (some j) UnitalArrowShape) ≫
      (unitalCellIndex ⋙ G).map ((Prod.sectR (C := Ends) (some j) UnitalArrowShape).map
        (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))) =
      _ ≫ edgesFamily φ n (τ ⋙ Prod.sectR (C := Ends) (some j) UnitalArrowShape)
    erw [edgesFamily_edge φ j τ, edgesFamily_edge φ j, map_edge G j]
    exact hφ j k n θ τ

/-- Families on both edges are the pairs of families on the edges. -/
theorem isIso_lift_edgeFace : IsIso (lift (edgeFace K G 0) (edgeFace K G 1)) := by
  have hheight : ∀ j w, G.map ((heightFace j).app w) = 𝟙 _ := fun j w => G.map_id _
  have key : ∀ n, Function.Bijective ((lift (edgeFace K G 0) (edgeFace K G 1)).app n) := by
    intro q
    refine ⟨fun a b e => Subtype.ext (funext fun n => funext fun σ => ?_), ?_⟩
    · cases h : σ.left.1 with
      | none =>
        ext m x
        exact PEmpty.elim (h ▸ x.1 : ((endsDiagram K).obj none).obj m)
      | some j =>
        obtain ⟨τ, rfl⟩ := exists_edge_chain σ h
        have e' := congrFun (congrFun (congrArg (Subtype.val) (show
          (edgeFace K G j).app q a = (edgeFace K G j).app q b by
            fin_cases j
            exacts [congrArg Prod.fst e, congrArg Prod.snd e])) n) τ
        refine ((Category.comp_id _).symm.trans ((congrArg _ (hheight j τ.right).symm).trans ?_))
        exact e'.trans ((congrArg _ (hheight j τ.right)).trans (Category.comp_id _))
    · rintro ⟨a, b⟩
      let φ : Fin 2 → _ := ![a, b]
      refine ⟨⟨edgesFamily fun j => (φ j).1, isCoherent_edgesFamily fun j => (φ j).2⟩, ?_⟩
      refine Prod.ext ?_ ?_ <;> refine Subtype.ext (funext fun n => funext fun τ => ?_)
      · exact ((congrArg (fun f => edgesFamily (fun j => (φ j).1) n
          (τ ⋙ Prod.sectR (C := Ends) (some 0) UnitalArrowShape) ≫ f)
            (hheight 0 τ.right)).trans (Category.comp_id _)).trans
          (edgesFamily_edge (fun j => (φ j).1) 0 τ)
      · exact ((congrArg (fun f => edgesFamily (fun j => (φ j).1) n
          (τ ⋙ Prod.sectR (C := Ends) (some 1) UnitalArrowShape) ≫ f)
            (hheight 1 τ.right)).trans (Category.comp_id _)).trans
          (edgesFamily_edge (fun j => (φ j).1) 1 τ)
  have : ∀ n, IsIso ((lift (edgeFace K G 0) (edgeFace K G 1)).app n) :=
    fun n => (isIso_iff_bijective _).2 (key n)
  exact NatIso.isIso_of_isIso_app _

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- Into Kan levels, restriction of families of 2-morphisms to source and target is a fibration. -/
theorem fibration_lift_cellFace
    (hC : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d)) :
    Fibration (lift (cellFace E C 0) (cellFace E C 1)) := by
  let K : SSet.{0} := roundDiscs E
  have hG : ∀ d, SSet.KanComplex ((unitalCellIndex ⋙ Functor.uncurry.obj C).obj d) :=
    fun _ => hC _
  have := isIso_lift_edgeFace K (Functor.uncurry.obj C)
  have := coherentNat.fibration_precomp_of_mono (edgesInclusion K) hG
  have e : ∀ j, cellFace E C j = coherentNat.precomp (edgesInclusion K) _ ≫
      edgeFace K (Functor.uncurry.obj C) j := fun j => rfl
  rw [show lift (cellFace E C 0) (cellFace E C 1) =
      coherentNat.precomp (edgesInclusion K) _ ≫
        lift (edgeFace K (Functor.uncurry.obj C) 0) (edgeFace K (Functor.uncurry.obj C) 1) from
    (congrArg₂ lift (e 0) (e 1)).trans (CartesianMonoidalCategory.comp_lift _ _ _).symm]
  refine (fibration_iff _).2 ?_
  exact MorphismProperty.comp_mem _ _ _ ((fibration_iff _).1 ‹_›)
    ((fibration_iff (lift (edgeFace K (Functor.uncurry.obj C) 0)
      (edgeFace K (Functor.uncurry.obj C) 1))).1 inferInstance)

end CobordismProgram
