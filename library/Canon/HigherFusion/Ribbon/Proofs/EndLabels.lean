import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Labels with one end at each parameter

For a space of labels with a map to a space of ends, consider the labelled tangles over extended
simplices with a simplex of ends such that every label at a parameter has the end of the simplex
there.  Maps of labels over maps of ends act on them, homotopic ones homotopically on every level.

## Main definitions

* `HigherFusion.endLabelled a e`: these labelled tangles.
* `HigherFusion.endLabelledMap`: the action of maps of labels.
* `HigherFusion.endLabelledFst`: forgetting the simplex of ends.

## Main results

* `HigherFusion.mk_endLabelledMap_app_eq`, `HigherFusion.isWeakEquivalence_endLabelledMap_app`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherTangle
open TangleGeneral TangleGeneral.Labels
open TangleGeneral.Continuous (Plane)
open CobordismLow (extComplex)
open TangleGeneral.Local (Sub)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {P P' P'' B B' B'' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {a : C(P, Plane k n)} {a' : C(P', Plane k n)} {a'' : C(P'', Plane k n)}
  {e : C(P, B)} {e' : C(P', B')} {e'' : C(P'', B'')}

/-- The labelled tangles with a simplex of ends. -/
abbrev labelAmbient (a : C(P, Plane k n)) (B : Type) [TopologicalSpace B] :
    Local.Diagram (k + n) :=
  Labelled (r := 0) a ⋙ tensorRight (extComplex B)

/-- All labels of a labelled tangle have the ends of a simplex. -/
def HasEnds (e : C(P, B)) {K : Fin (k + n) → ℕ} {l : ℕ}
    (τ : LabelledSimplex (r := 0) a K l) (γ : C(ExtSimplex l, B)) : Prop :=
  ∀ q, e (τ.label q) = γ q.1.2

variable (a) in
/-- **The labelled tangles whose labels at a parameter have one end**, that of a simplex. -/
def endLabelled (e : C(P, B)) : Sub (labelAmbient a B) :=
  Sub.ofMem
    (fun {d L} (z : ((Labelled (r := 0) a).obj d).obj L × (extComplex B).obj L) ↦
      HasEnds e (z.1 : LabelledSimplex (r := 0) a (fun i ↦ (d.unop i).len) L.unop.len) z.2)
    (fun f _ h q ↦ h ⟨(q.1.1, ExtSimplex.map f.unop.toOrderHom q.1.2), q.2⟩)
    (fun {_ _} _ {_} _ h q ↦ h ⟨q.1, q.2.1⟩)

variable (a e) in
/-- Forgetting the simplex of ends. -/
def endLabelledFst : (endLabelled a e).toDiagram ⟶ Labelled (r := 0) a where
  app d := ((endLabelled a e).set d).ι ≫ fst ((Labelled a).obj d) (extComplex B)
  naturality _ _ _ := rfl

/-- The simplices moved by families of maps of labels and of ends at a parameter. -/
def moveEnds (H : C(I × P, P')) (hH : ∀ u z, a' (H (u, z)) = a z) (G : C(I × B, B'))
    (hG : ∀ u z, e' (H (u, z)) = G (u, e z)) {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (u : C(ExtSimplex L.unop.len, I))
    (z : ((endLabelled a e).toDiagram.obj d).obj L) :
    ((endLabelled a' e').toDiagram.obj d).obj L :=
  ⟨(LabelledSimplex.move H hH u z.1.1,
      G.comp (u.prodMk (z.1.2 : C(ExtSimplex L.unop.len, B)))),
    fun q ↦ (hG _ _).trans (congrArg (fun b ↦ G (u q.1.2, b)) (z.2 q))⟩

/-- Two simplices with the same family, labels and ends are equal. -/
theorem endLabelled_ext {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {z w : ((endLabelled a e).toDiagram.obj d).obj L}
    (h₁ : (z.1.1 : LabelledSimplex (r := 0) a (fun i ↦ (d.unop i).len) L.unop.len) = w.1.1)
    (h₂ : (z.1.2 : C(ExtSimplex L.unop.len, B)) = w.1.2) : z = w :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A map of labels over a map of ends acts on labelled tangles with ends. -/
def endLabelledMap (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) (g : C(B, B'))
    (hg : ∀ z, e' (f z) = g (e z)) :
    (endLabelled a e).toDiagram ⟶ (endLabelled a' e').toDiagram where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦ moveEnds (f.comp .snd) (fun _ ↦ hf) (g.comp .snd) (fun _ ↦ hg)
        (.const _ 0) z
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        endLabelled_ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl }
  naturality _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endLabelled_ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl

/-- The identity acts as the identity. -/
theorem endLabelledMap_id :
    endLabelledMap (a := a) (e := e) (.id P) (fun _ ↦ rfl) (.id B) (fun _ ↦ rfl) = 𝟙 _ :=
  NatTrans.ext <| funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endLabelled_ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl

/-- The actions compose. -/
theorem endLabelledMap_comp (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) (g : C(B, B'))
    (hg : ∀ z, e' (f z) = g (e z)) (f' : C(P', P'')) (hf' : ∀ z, a'' (f' z) = a' z)
    (g' : C(B', B'')) (hg' : ∀ z, e'' (f' z) = g' (e' z)) :
    endLabelledMap f hf g hg ≫ endLabelledMap f' hf' g' hg' =
      endLabelledMap (f'.comp f) (fun z ↦ (hf' _).trans (hf z)) (g'.comp g)
        (fun z ↦ (hg' _).trans (congrArg g' (hg z))) :=
  NatTrans.ext <| funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endLabelled_ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl

/-- Forgetting the ends commutes with maps. -/
theorem endLabelledMap_fst (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) (g : C(B, B'))
    (hg : ∀ z, e' (f z) = g (e z)) :
    endLabelledMap f hf g hg ≫ endLabelledFst a' e' = endLabelledFst a e ≫ Labelled.map f hf :=
  rfl

/-- The homotopy of a level given by families of maps of labels and ends. -/
def endHomotopyHom (H : C(I × P, P')) (hH : ∀ u z, a' (H (u, z)) = a z) (G : C(I × B, B'))
    (hG : ∀ u z, e' (H (u, z)) = G (u, e z)) (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    (endLabelled a e).toDiagram.obj d ⊗ (Δ[1] : SSet.{0}) ⟶
      (endLabelled a' e').toDiagram.obj d where
  app L := ↾fun p ↦ moveEnds H hH G hG (Labelled.param p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine endLabelled_ext (LabelledSimplex.ext_label rfl fun q _ _ => congrArg H (Prod.ext ?_ rfl))
      (ContinuousMap.ext fun s => congrArg G (Prod.ext ?_ rfl))
    · exact congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
        (ExtSimplex.affine_map f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) q.2).symm
    · exact congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
        (ExtSimplex.affine_map f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) s).symm

/-- The parameter at the start of the homotopy. -/
theorem param_ι₀ {X : SSet.{0}} {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) :
    Labelled.param ((SSet.ι₀.app L x).2 : (Δ[1] : SSet.{0}).obj L) s = 0 := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one
    (ExtSimplex.affine (fun _ => ((0 : ℕ) : ℝ)) s) = 0
  simp only [Nat.cast_zero, ExtSimplex.affine_zero, Set.projIcc_left]
  rfl

/-- The parameter at the end of the homotopy. -/
theorem param_ι₁ {X : SSet.{0}} {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) :
    Labelled.param ((SSet.ι₁.app L x).2 : (Δ[1] : SSet.{0}).obj L) s = 1 := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one
    (ExtSimplex.affine (fun _ => ((1 : ℕ) : ℝ)) s) = 1
  simp only [Nat.cast_one, ExtSimplex.affine_one, Set.projIcc_right]
  rfl

/-- Homotopic maps of labels over homotopic maps of ends act homotopically on every level. -/
theorem mk_endLabelledMap_app_eq (H : C(I × P, P')) (hH : ∀ u z, a' (H (u, z)) = a z)
    (G : C(I × B, B')) (hG : ∀ u z, e' (H (u, z)) = G (u, e z)) {f₀ f₁ : C(P, P')}
    (hf₀ : ∀ z, a' (f₀ z) = a z) (hf₁ : ∀ z, a' (f₁ z) = a z) {g₀ g₁ : C(B, B')}
    (hg₀ : ∀ z, e' (f₀ z) = g₀ (e z)) (hg₁ : ∀ z, e' (f₁ z) = g₁ (e z))
    (h₀ : ∀ z, H (0, z) = f₀ z) (h₁ : ∀ z, H (1, z) = f₁ z)
    (k₀ : ∀ b, G (0, b) = g₀ b) (k₁ : ∀ b, G (1, b) = g₁ b)
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.HomotopyClass.mk ((endLabelledMap f₀ hf₀ g₀ hg₀).app d) =
      HigherCat.HomotopyClass.mk ((endLabelledMap f₁ hf₁ g₁ hg₁).app d) := by
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := endHomotopyHom H hH G hG d
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some
  · ext L z
    refine endLabelled_ext (LabelledSimplex.ext_label rfl fun q hq _ => ?_)
      (ContinuousMap.ext fun s => ?_)
    · exact (congrArg (fun u => H (u, z.1.1.label ⟨q, hq⟩)) (param_ι₀ z q.2)).trans (h₀ _)
    · exact (congrArg (fun u => G (u, (show C(ExtSimplex L.unop.len, B) from z.1.2) s))
        (param_ι₀ z s)).trans (k₀ _)
  · ext L z
    refine endLabelled_ext (LabelledSimplex.ext_label rfl fun q hq _ => ?_)
      (ContinuousMap.ext fun s => ?_)
    · exact (congrArg (fun u => H (u, z.1.1.label ⟨q, hq⟩)) (param_ι₁ z q.2)).trans (h₁ _)
    · exact (congrArg (fun u => G (u, (show C(ExtSimplex L.unop.len, B) from z.1.2) s))
        (param_ι₁ z s)).trans (k₁ _)

/-- A map of labels with a homotopy inverse over the planes and over maps of ends acts as a weak
equivalence on every level. -/
theorem isWeakEquivalence_endLabelledMap_app (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)
    (g : C(B, B')) (hg : ∀ z, e' (f z) = g (e z)) (f' : C(P', P))
    (hf' : ∀ z, a (f' z) = a' z) (g' : C(B', B)) (hg' : ∀ z, e (f' z) = g' (e' z))
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ)
    (h : HigherCat.HomotopyClass.mk
        ((endLabelledMap (f'.comp f) (fun z ↦ (hf' _).trans (hf z)) (g'.comp g)
          (fun z ↦ (hg' _).trans (congrArg g' (hg z))) (a := a) (e := e)).app d) =
      HigherCat.HomotopyClass.mk (𝟙 _))
    (h' : HigherCat.HomotopyClass.mk
        ((endLabelledMap (f.comp f') (fun z ↦ (hf _).trans (hf' z)) (g.comp g')
          (fun z ↦ (hg _).trans (congrArg g (hg' z))) (a := a') (e := e')).app d) =
      HigherCat.HomotopyClass.mk (𝟙 _)) :
    HigherCat.IsWeakEquivalence ((endLabelledMap f hf g hg).app d) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    ((endLabelledMap f' hf' g' hg').app d) ?_ ?_
  · rw [← NatTrans.comp_app, endLabelledMap_comp]
    exact h
  · rw [← NatTrans.comp_app, endLabelledMap_comp]
    exact h'

end HigherFusion

end
