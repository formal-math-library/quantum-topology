import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorEdges
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.NFinDouble
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# The exterior product as a composite

Let `s` and `t` be maps from the nerve of pointed finite sets to a quasicategory, `H` a homotopy
from the doubled `s` to `t`, and `i` a composite of the inclusion of a copy and `H`.  The image
under `s` of the map `⟨2⟩ → ⟨4⟩` that sends a point to its namesake in the block with its number,
followed by `H` at `⟨2⟩`, is the exterior product: followed by `t` of the fold it is `H` at
`⟨1⟩`, and followed by `t` of a projection it is that projection under `s` followed by `i`
(Lurie, *Higher algebra*, 3.2.4).

## Main results

* `InfinityCat.ExteriorComposite.exists_composite`
* `InfinityCat.ExteriorComposite.areNaturallyEquivalent_of_compStruct_edges`
* `InfinityCat.ExteriorComposite.exists_operator`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.ExteriorComposite

open FinPtd (block)

/-- The vertex of a pointed finite set, in a larger universe. -/
def vertexUp (n : FinPtd.{u}) : (uliftFunctor.{v}.obj NFin.{u}) _⦋0⦌ :=
  ULift.up (nerveEquiv.symm n)

/-- The map from two points to two copies of two points, each point to its namesake in the copy
with its number. -/
def diagonal : FinPtd.of.{u} 2 ⟶ FinPtd.double.obj (FinPtd.of.{u} 2) :=
  fun j ↦ some (block (n := FinPtd.of.{u} 2) j j)

/-- The diagonal followed by the doubled fold is the identity. -/
theorem diagonal_comp_double_fold :
    diagonal.{u} ≫ FinPtd.double.map (FinPtd.fold.{u} 2) =
      (𝟙 (FinPtd.of.{u} 2) : FinPtd.of.{u} 2 ⟶ FinPtd.of.{u} 2) := by
  funext j
  fin_cases j <;> rfl

/-- The diagonal followed by a doubled projection is the projection followed by an inclusion. -/
theorem diagonal_comp_double_rho (j : Fin 2) :
    diagonal.{u} ≫ FinPtd.double.map (FinPtd.rho.{u} 2 j) =
      FinPtd.rho.{u} 2 j ≫ (FinPtd.copy j).app (FinPtd.of.{u} 1) := by
  funext i
  fin_cases j <;> fin_cases i <;> rfl

/-- Doubling on vertices. -/
theorem double_app_vertexUp (n : FinPtd.{u}) :
    (uliftFunctor.{v}.map NFin.double.{u}).app _ (vertexUp n) =
      vertexUp (FinPtd.double.obj n) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The class of an edge in the homotopy category. -/
private abbrev cl {Y : SSet.{w}} {x y : Y _⦋0⦌} (e : Edge x y) :
    HomotopyCategory.mk (V := (truncation 2).obj Y) x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk e.toTruncated

variable {X : SSet.{max u v}}

/-- The image of a map of pointed finite sets. -/
def valEdge (s : uliftFunctor.{v}.obj NFin.{u} ⟶ X) {a b : FinPtd.{u}} (f : a ⟶ b) :
    Edge (s.app _ (vertexUp a)) (s.app _ (vertexUp b)) :=
  (Ulift.edgeUp (nerve.edgeMk f)).map s

/-- The component of a homotopy from a doubled map, at a pointed finite set. -/
def transportEdge {s t : uliftFunctor.{v}.obj NFin.{u} ⟶ X}
    (H : uliftFunctor.{v}.obj NFin.{u} ⊗ Δ[1] ⟶ X)
    (hH₀ : ι₀ ≫ H = uliftFunctor.{v}.map NFin.double ≫ s) (hH₁ : ι₁ ≫ H = t) (n : FinPtd.{u}) :
    Edge (s.app _ (vertexUp (FinPtd.double.obj n))) (t.app _ (vertexUp n)) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const (vertexUp n)) (𝟙 Δ[1]) ≫ H))
    ((δ_one_component _ _).trans (by
      rw [hH₀]
      exact congrArg (s.app _) (double_app_vertexUp n)))
    ((δ_zero_component _ _).trans (by rw [hH₁]))

variable [Quasicategory X]

omit [Quasicategory X] in
/-- The image of an identity is degenerate. -/
theorem cl_valEdge_id (s : uliftFunctor.{v}.obj NFin.{u} ⟶ X) (a : FinPtd.{u}) :
    cl (valEdge s (𝟙 a)) = 𝟙 _ := by
  refine Eq.trans (congrArg (fun e ↦ cl e) ?_) (HomotopyCategory.homMk_id _)
  refine Edge.ext ?_
  show s.app _ (ULift.up (nerve.edgeMk (𝟙 a)).edge) = X.σ 0 (s.app _ (vertexUp a))
  rw [nerve.edgeMk_id]
  exact NatTrans.naturality_apply s (SimplexCategory.σ 0).op (vertexUp.{v} a)

omit [Quasicategory X] in
/-- The image of a composite. -/
theorem cl_valEdge_comp (s : uliftFunctor.{v}.obj NFin.{u} ⟶ X) {a b c : FinPtd.{u}} (f : a ⟶ b)
    (g : b ⟶ c) : cl (valEdge s f) ≫ cl (valEdge s g) = cl (valEdge s (f ≫ g)) := by
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  let σ' : Edge.CompStruct (Ulift.edgeUp.{v} (nerve.edgeMk f)) (Ulift.edgeUp (nerve.edgeMk g))
      (Ulift.edgeUp (nerve.edgeMk (f ≫ g))) :=
    Edge.CompStruct.mk (ULift.up σ.simplex) (congrArg ULift.up σ.d₂) (congrArg ULift.up σ.d₀)
      (congrArg ULift.up σ.d₁)
  exact HomotopyCategory.homMk_comp_homMk (σ'.map s).toTruncated

variable {s t : uliftFunctor.{v}.obj NFin.{u} ⟶ X}
  {H : uliftFunctor.{v}.obj NFin.{u} ⊗ Δ[1] ⟶ X}
  (hH₀ : ι₀ ≫ H = uliftFunctor.{v}.map NFin.double ≫ s) (hH₁ : ι₁ ≫ H = t)

/-- The homotopy is natural. -/
theorem cl_transportEdge_natural {a b : FinPtd.{u}} (f : a ⟶ b) :
    cl (valEdge s (FinPtd.double.map f)) ≫ cl (transportEdge H hH₀ hH₁ b) =
      cl (transportEdge H hH₀ hH₁ a) ≫ cl (valEdge t f) := by
  have h := HoCat.component_natural
    (C := (⟨uliftFunctor.{v}.obj NFin.{u}, by
      have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
      infer_instance⟩ : SSet.QCat))
    (D := (⟨X, inferInstance⟩ : SSet.QCat))
    (f := ObjectProperty.homMk (uliftFunctor.{v}.map NFin.double ≫ s))
    (g := ObjectProperty.homMk t) H hH₀ hH₁ (Ulift.edgeUp (nerve.edgeMk f))
  refine HoCat.square_congr h ?_ rfl rfl rfl
  exact congrArg (fun e : NFin.{u} _⦋1⦌ ↦ s.app _ (ULift.up e))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [Quasicategory X] in
/-- A composite of an inclusion and the homotopy, at a pointed finite set. -/
theorem cl_component_inclusion {k : Fin 2} {i : uliftFunctor.{v}.obj NFin.{u} ⊗ Δ[1] ⟶ X}
    (i₀ : ι₀ ≫ i = s) (i₁ : ι₁ ≫ i = t) {ρ : uliftFunctor.{v}.obj NFin.{u} ⊗ Δ[2] ⟶ X}
    (hρ₂ : uliftFunctor.{v}.obj NFin.{u} ◁ stdSimplex.δ 2 ≫ ρ =
      Ulift.prismUp.{v} (NFin.copyHomotopy k) ≫ s)
    (hρ₀ : uliftFunctor.{v}.obj NFin.{u} ◁ stdSimplex.δ 0 ≫ ρ = H)
    (hρ₁ : uliftFunctor.{v}.obj NFin.{u} ◁ stdSimplex.δ 1 ≫ ρ = i) (n : FinPtd.{u}) :
    cl (valEdge s ((FinPtd.copy k).app n)) ≫ cl (transportEdge H hH₀ hH₁ n) =
      cl (MapEdge.component i i₀ i₁ (vertexUp n)) := by
  have c₁ : ι₁ ≫ Ulift.prismUp.{v} (NFin.copyHomotopy k) ≫ s =
      uliftFunctor.{v}.map NFin.double.{u} ≫ s := by
    rw [← Category.assoc, Ulift.ι₁_prismUp, NFin.ι₁_copyHomotopy]
  have c₀ : ι₀ ≫ Ulift.prismUp.{v} (NFin.copyHomotopy k) ≫ s = s := by
    rw [← Category.assoc, Ulift.ι₀_prismUp, NFin.ι₀_copyHomotopy, CategoryTheory.Functor.map_id,
      Category.id_comp]
  obtain ⟨σ⟩ := MapEdge.nonempty_compStruct_component (a₀ := c₀) (a₁ := c₁) (b₀ := hH₀)
    (b₁ := hH₁) (c₀ := i₀) (c₁ := i₁) hρ₂ hρ₀ hρ₁ (vertexUp n)
  let τ : Edge.CompStruct (valEdge s ((FinPtd.copy k).app n)) (transportEdge H hH₀ hH₁ n)
      (MapEdge.component i i₀ i₁ (vertexUp n)) :=
    Edge.CompStruct.mk σ.simplex
      (σ.d₂.trans (congrArg (fun e : NFin.{u} _⦋1⦌ ↦ s.app _ (ULift.up e))
        (component_nerveHomotopy (FinPtd.copy k) n)))
      σ.d₀ σ.d₁
  exact HomotopyCategory.homMk_comp_homMk τ.toTruncated

/-- **The exterior composite.**  The image of the diagonal followed by the homotopy is, followed
by the fold, the homotopy at one point and, followed by a projection, the projection followed by
the inclusion. -/
theorem exists_composite {i : Fin 2 → (uliftFunctor.{v}.obj NFin.{u} ⊗ Δ[1] ⟶ X)}
    (i₀ : ∀ k, ι₀ ≫ i k = s) (i₁ : ∀ k, ι₁ ≫ i k = t)
    {ρ : Fin 2 → (uliftFunctor.{v}.obj NFin.{u} ⊗ Δ[2] ⟶ X)}
    (hρ₂ : ∀ k, uliftFunctor.{v}.obj NFin.{u} ◁ stdSimplex.δ 2 ≫ ρ k =
      Ulift.prismUp.{v} (NFin.copyHomotopy k) ≫ s)
    (hρ₀ : ∀ k, uliftFunctor.{v}.obj NFin.{u} ◁ stdSimplex.δ 0 ≫ ρ k = H)
    (hρ₁ : ∀ k, uliftFunctor.{v}.obj NFin.{u} ◁ stdSimplex.δ 1 ≫ ρ k = i k) :
    ∃ Φ : Edge (s.app _ (vertexUp (FinPtd.of.{u} 2))) (t.app _ (vertexUp (FinPtd.of.{u} 2))),
      Nonempty (Edge.CompStruct (valEdge s diagonal)
        (transportEdge H hH₀ hH₁ (FinPtd.of.{u} 2)) Φ) ∧
      Nonempty (Edge.CompStruct Φ (valEdge t (FinPtd.fold.{u} 2))
        (transportEdge H hH₀ hH₁ (FinPtd.of.{u} 1))) ∧
      ∀ j : Fin 2, ∃ d : Edge (s.app _ (vertexUp (FinPtd.of.{u} 2)))
          (t.app _ (vertexUp (FinPtd.of.{u} 1))),
        Nonempty (Edge.CompStruct Φ (valEdge t (FinPtd.rho.{u} 2 j)) d) ∧
        Nonempty (Edge.CompStruct (valEdge s (FinPtd.rho.{u} 2 j))
          (MapEdge.component (i j) (i₀ j) (i₁ j) (vertexUp (FinPtd.of.{u} 1))) d) := by
  obtain ⟨Φ, hΦ⟩ := TwoCells.exists_homMk_eq
    (cl (valEdge s diagonal) ≫ cl (transportEdge H hH₀ hH₁ (FinPtd.of.{u} 2)))
  have key : ∀ {c : FinPtd.{u}} (f : FinPtd.of.{u} 2 ⟶ c), cl Φ ≫ cl (valEdge t f) =
      cl (valEdge s (diagonal ≫ FinPtd.double.map f)) ≫ cl (transportEdge H hH₀ hH₁ c) :=
    fun f ↦ by
      rw [show cl Φ = _ from hΦ, Category.assoc, ← cl_transportEdge_natural hH₀ hH₁ f,
        ← Category.assoc, cl_valEdge_comp]
  refine ⟨Φ, (TwoCells.nonempty_compStruct_iff _ _ _).2 hΦ.symm, ?_, fun j ↦ ?_⟩
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ((key _).trans ?_)
    rw [diagonal_comp_double_fold]
    exact (congrArg (· ≫ _) (cl_valEdge_id s (FinPtd.of.{u} 2))).trans (Category.id_comp _)
  · obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (cl Φ ≫ cl (valEdge t (FinPtd.rho.{u} 2 j)))
    refine ⟨d, (TwoCells.nonempty_compStruct_iff _ _ _).2 hd.symm,
      (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ hd.symm)⟩
    change cl _ ≫ cl _ = cl Φ ≫ cl _
    rw [key, diagonal_comp_double_rho, ← cl_valEdge_comp, Category.assoc,
      cl_component_inclusion hH₀ hH₁ (i₀ j) (i₁ j) (hρ₂ j) (hρ₀ j) (hρ₁ j)]

end InfinityCat.ExteriorComposite

namespace InfinityCat.ExteriorComposite

open ProductOperators

variable {A B C : ProductOperators.{w, u}}
  {x y z : (SimplicialNerve ProductOperators.{w, u}) _⦋0⦌}

/-- Every edge is that of an operator between the families at its ends. -/
theorem exists_operator (e : Edge x y) (hA : object A = x) (hB : object B = y) :
    ∃ f : A ⟶ B, (ProductOperators.edgeOf f).edge = e.edge := by
  subst hA hB
  obtain ⟨f, hf⟩ := exists_edgeOf_eq e
  exact ⟨f, congrArg Edge.edge hf⟩

/-- A triangle composes the functors of operators with the same edges. -/
theorem areNaturallyEquivalent_of_compStruct_edges {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C}
    {a : Edge x y} {b : Edge y z} {d : Edge x z} (c : Edge.CompStruct a b d)
    (hf : (ProductOperators.edgeOf f).edge = a.edge)
    (hg : (ProductOperators.edgeOf g).edge = b.edge)
    (hk : (ProductOperators.edgeOf k).edge = d.edge) :
    AreNaturallyEquivalent (functorOf k) (functorOf f ≫ functorOf g) :=
  areNaturallyEquivalent_of_compStruct
    (Edge.CompStruct.mk c.simplex (c.d₂.trans hf.symm) (c.d₀.trans hg.symm) (c.d₁.trans hk.symm))

end InfinityCat.ExteriorComposite
