import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Datum
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended

/-!
# Paths between the cells of two systems of lines

Two functors of the chains with folds, joined by a natural transformation which carries every cell
kept by the second fold onto a single cell and which carries the second fold to the first, give
two cells of the space of composite algebras joined by an edge.

## Main results

* `Canon.Planar.π₀_mk_eq_of_natTrans`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {D E I : Type} [SmallCategory D] [SmallCategory E] [SmallCategory I] {Φ₀ Φ₁ : D ⥤ E}

/-- A natural transformation as a functor on the product with an arrow. -/
def joinFunctor (α : Φ₀ ⟶ Φ₁) : D × Fin 2 ⥤ E :=
  CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α)

theorem joinFunctor_map (α : Φ₀ ⟶ Φ₁) {z z' : D × Fin 2} (f : z ⟶ z') :
    (joinFunctor α).map f = ((ComposableArrows.mk₁ α).map f.2).app z.1 ≫
      ((ComposableArrows.mk₁ α).obj z'.2).map f.1 :=
  rfl

theorem sectLeft_comp_joinFunctor (α : Φ₀ ⟶ Φ₁) (r : Fin 2) :
    (𝟭 D).prod' ((Functor.const D).obj r) ⋙ joinFunctor α = (ComposableArrows.mk₁ α).obj r := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun d d' f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (joinFunctor_map α _).trans ?_
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact congrArg (fun t : (ComposableArrows.mk₁ α).obj r ⟶ (ComposableArrows.mk₁ α).obj r ↦ t.app d)
    ((ComposableArrows.mk₁ α).map_id r)

variable {G : E ⥤ I} {G' : D ⥤ I}

/-- Two folds joined along a natural transformation. -/
def joinFold (α : Φ₀ ⟶ Φ₁) (θ₀ : Φ₀ ⋙ G ⟶ G') (θ₁ : Φ₁ ⋙ G ⟶ G')
    (h : Functor.whiskerRight α G ≫ θ₁ = θ₀) :
    joinFunctor α ⋙ G ⟶ CategoryTheory.Prod.fst D (Fin 2) ⋙ G' where
  app z := match z with
    | (d, ⟨0, _⟩) => θ₀.app d
    | (d, ⟨1, _⟩) => θ₁.app d
  naturality := by
    rintro ⟨d, r⟩ ⟨d', r'⟩ ⟨f, g⟩
    have h' : ∀ d, G.map (α.app d) ≫ θ₁.app d = θ₀.app d := fun d ↦ NatTrans.congr_app h d
    have hg := leOfHom g
    fin_cases r <;> fin_cases r'
    · show G.map (𝟙 _ ≫ Φ₀.map f) ≫ θ₀.app d' = θ₀.app d ≫ G'.map f
      rw [Category.id_comp]
      exact θ₀.naturality f
    · show G.map (α.app d ≫ Φ₁.map f) ≫ θ₁.app d' = θ₀.app d ≫ G'.map f
      rw [← α.naturality, G.map_comp, Category.assoc, h']
      exact θ₀.naturality f
    · exact absurd (show (1 : ℕ) ≤ 0 from hg) (by omega)
    · show G.map (𝟙 _ ≫ Φ₁.map f) ≫ θ₁.app d' = θ₁.app d ≫ G'.map f
      rw [Category.id_comp]
      exact θ₁.naturality f

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p p' : SegalGamma}
  {v v' : MultiSimplex (m + 1)}

/-- The parameters of an edge as chains with a vertex of an arrow. -/
def joinDomain (v' : MultiSimplex (m + 1)) :
    moritaDomain v' ⦋1⦌ ⟶ nerve ((Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ × Fin 2) ⊗
      (SSet.stdSimplex.obj (v' (Fin.last m)) ⊗ SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}) :=
  lift
    { app := fun d ↦ ↾fun y : (moritaDomain v' ⦋1⦌).obj d ↦
        (y.1).prod' ((SSet.stdSimplex.asOrderHom y.2.2).monotone.functor) }
    (lift (snd _ _ ≫ fst _ _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))

variable {Φ₀ Φ₁ : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ ⥤
  (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ}
  (θ₀ : Φ₀ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m)
  (θ₁ : Φ₁ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m)
  (rl : v' (Fin.last m) ⟶ v (Fin.last m))

/-- The family of an edge between two systems of lines. -/
def joinSection (α : Φ₀ ⟶ Φ₁)
    (h : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀)
    (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p)) :
    NerveSection (moritaProjection v' ⦋1⦌) ((S.gridDiagram m).obj p') :=
  (pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
    (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
    (G := CategoryTheory.Prod.fst _ (Fin 2) ⋙
      (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
    s (joinFunctor α) (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _)
    (joinFold α θ₀ θ₁ h)).pullback (joinDomain v')

/-- The ends of the family of an edge. -/
theorem joinSection_transport_const (α : Φ₀ ⟶ Φ₁)
    (h : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀)
    (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p)) :
    (joinSection θ₀ θ₁ rl α h s).transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
      pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
        (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
        (G := (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
        s Φ₀ (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _) θ₀ ∧
    (joinSection θ₀ θ₁ rl α h s).transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
      pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
        (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
        (G := (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
        s Φ₁ (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _) θ₁ := by
  constructor
  all_goals
    refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
    refine (NerveSection.app_transport_id (K := S.gridDiagram m) _ _ (σ, w, w₀)).trans ?_
    have hw : (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0) :
        (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj d) = w₀ :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
    refine congrArg ((S.diagram.map _).app d) (eq_of_heq (NerveSection.app_heq s
      (Prod.ext ?_ (Prod.ext rfl hw))))
    exact congrArg
      (fun F : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ ⥤ _ ↦
        (σ : ComposableArrows _ d.unop.len) ⋙ F) (sectLeft_comp_joinFunctor α _)

/-- **Systems of lines joined by a natural transformation give cells with one class.** -/
theorem π₀_mk_eq_of_natTrans (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) (α : Φ₀ ⟶ Φ₁)
    (h : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀)
    (hkeep : ∀ z (c : Fin p.card) (j : MultiSimplex.Cell (Φ₁.obj z).unop.left),
      (θ₁.app z).toFun (finProdFinEquiv (c, finPiFinEquiv j)) ≠ none → ∀ i,
        (((α.app z).unop.left i).toOrderHom (j i).succ : ℕ) =
          ((α.app z).unop.left i).toOrderHom (j i).castSucc + 1)
    (z₀ z₁ : ((S.moritaGamma m).obj (p', op v')) _⦋0⦌)
    (h₀ : z₀.1 = pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
      (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
      (G := (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
      x.1 Φ₀ (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _) θ₀)
    (h₁ : z₁.1 = pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
      (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
      (G := (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
      x.1 Φ₁ (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _) θ₁) :
    SSet.π₀.mk z₀ = SSet.π₀.mk z₁ := by
  let J := joinSection θ₀ θ₁ rl α h x.1
  have hJ₀ : J.transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = z₀.1 :=
    (joinSection_transport_const θ₀ θ₁ rl α h x.1).1.trans h₀.symm
  have hJ₁ : J.transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = z₁.1 :=
    (joinSection_transport_const θ₀ θ₁ rl α h x.1).2.trans h₁.symm
  have hvert : ∀ r : Fin 2, ∃ z : ((S.moritaGamma m).obj (p', op v')) _⦋0⦌,
      J.transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) = z.1 := fun r ↦ by
    fin_cases r
    exacts [⟨z₀, hJ₀⟩, ⟨z₁, hJ₁⟩]
  have hat : ∀ (i : Fin ((v' (Fin.last m)).len + 1)) (r : Fin 2),
      J.atVertex i r = (J.transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).atVertex i 0 := fun i r ↦ by
    rw [CategoryTheory.Functor.map_id, IsMoritaFamily.atVertex_transport,
      NerveSection.transport_id]
    rfl
  have hJ : IsMoritaFamily (S.gridDiagram m) J := by
    refine ⟨fun i r ↦ ?_, fun e ↦ ?_, fun p'' f w g i r ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hvert r
      rw [hat i r, hz]
      exact z.2.1 i 0
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨σ, w, u⟩ := e
      dsimp only at ha hb
      subst ha hb
      let f := SSet.stdSimplex.asOrderHom u
      by_cases hf : f 0 = f 1
      · refine NerveSection.isEquivalenceEdge_app_congr ?_ (J.isEquivalenceEdge_app_degenerate
          ((a, b, SSet.stdSimplex.obj₀Equiv.symm (f 0)) : (moritaDomain v' ⦋1⦌) _⦋0⦌))
        refine Prod.ext rfl (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l ↦ ?_))
        fin_cases l
        · rfl
        · exact hf
      · have h₀₁ : f 0 = 0 ∧ f 1 = 1 := by
          have := f.monotone (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
          obtain ⟨a', ha'⟩ : ∃ a', f 0 = a' := ⟨_, rfl⟩
          obtain ⟨b', hb'⟩ : ∃ b', f 1 = b' := ⟨_, rfl⟩
          rw [ha', hb'] at this hf ⊢
          fin_cases a' <;> fin_cases b' <;> simp_all
        have hu : u = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
          SSet.stdSimplex.ext _ _ fun l ↦ by
            fin_cases l
            exacts [h₀₁.1, h₀₁.2]
        subst hu
        obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
        let a' : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ :=
          (a : ComposableArrows (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ 0).left
        refine SSet.isEquivalenceEdge_of_edge_eq ?_ (isEquivalenceEdge_map_arrowValue
          (x.1.atVertex (rl.toOrderHom b) 0) (x.2.1 _ 0) (α.app a') (θ₁.app a')
          (fun c j hc i ↦ hkeep a' c j hc i))
        symm
        refine congrArg ((S.diagram.map _).app (op ⦋1⦌)) (eq_of_heq (NerveSection.app_heq x.1
          (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · refine ComposableArrows.ext₁ rfl rfl ?_
          refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
          show (joinFunctor α).map _ = _
          rw [joinFunctor_map]
          refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
          exact (congrArg Φ₁.map
            ((a : ComposableArrows (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ 0).map_id 0)).trans
              (Φ₁.map_id a')
        · rfl
        · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
    · obtain ⟨z, hz⟩ := hvert r
      have hz' := z.2.2.2 f g i 0
      rw [← hz, NerveSection.transport_transport, ← CategoryTheory.Functor.map_comp,
        Category.id_comp, Category.comp_id, Category.id_comp] at hz'
      rw [IsMoritaFamily.atVertex_transport] at hz'
      exact hz'
  let E : ((S.moritaGamma m).obj (p', op v')) _⦋1⦌ := ⟨J, hJ⟩
  exact SSet.π₀.sound ⟨E, Subtype.ext ((congrArg (fun t ↦ J.transport _ _ t)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l ↦ by fin_cases l; rfl)))).trans hJ₀),
    Subtype.ext ((congrArg (fun t ↦ J.transport _ _ t)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l ↦ by fin_cases l; rfl)))).trans
        hJ₁)⟩

end Canon.Planar
