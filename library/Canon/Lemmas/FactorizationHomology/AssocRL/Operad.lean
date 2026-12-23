/-
Objects of the category of operators of AssocRL as products of their colours.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert

/-!
# Objects of the category of operators of `AssocRL`

Inert maps of pointed finite sets lift to the category of operators of `AssocRL`, and an object is
the product of its colours over pointed finite sets.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.inertLift`: the lift of an inert map that keeps
  the colours, with `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.isCoCartesianEdge_inertLift`.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.leg`: the morphism from an object to the colour of
  one of its points, with `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.existsUnique_comp_leg`.
-/

universe w

open CategoryTheory SSet Simplicial InfinityCat

namespace ComparisonTheorems.IntervalAlgebra.AssocRL.Operators

variable {X Y : Operators.{w}}

/-- A morphism is determined by its ordered fibres. -/
theorem hom_ext_fibre {f g : X ⟶ Y} (h : f.fibre = g.fibre) : f = g := by
  refine Hom.ext (funext fun i => Option.ext fun j => ?_) h
  rw [← f.mem_fibre, ← g.mem_fibre, h]

/-- The morphism over an inert map of pointed finite sets that keeps the colours.  The inert map is
given with its section. -/
def inertLift (X : Operators.{w}) {n : ℕ} (α : Fin X.card → Option (Fin n)) (s : Fin n → Fin X.card)
    (hs : ∀ i j, α i = some j ↔ i = s j) : X ⟶ of fun j => X.colour (s j) :=
  ⟨(α, fun j => [s j]), fun j => ⟨List.nodup_singleton _,
    fun i => List.mem_singleton.trans (hs i j).symm, IsMultimorphism.singleton X.colour (s j)⟩⟩

/-- The lift of an inert map that keeps the colours is coCartesian. -/
theorem isCoCartesianEdge_inertLift (X : Operators.{w}) {n : ℕ} (α : Fin X.card → Option (Fin n))
    (s : Fin n → Fin X.card) (hs : ∀ i j, α i = some j ↔ i = s j) : IsCoCartesianEdge assocRL.2
      (ComposableArrows.mk₁ (inertLift X α s hs) : (nerve Operators.{w}) _⦋1⦌) :=
  ((isInertEdgeOver_assocRL_iff (inertLift X α s hs)).2 ⟨fun j => ⟨s j, (hs _ j).2 rfl,
    fun i => (hs i j).1⟩, fun i j h => congrArg X.colour ((hs i j).1 h)⟩).2

/-- The map `ρⁱ` sends only the point `i` to the point of `⟨1⟩`. -/
theorem rho_eq_some_iff {n : ℕ} {i i' : Fin n} {j : Fin 1} :
    FinPtd.rho.{w} n i i' = some j ↔ i' = i := by
  unfold FinPtd.rho
  rw [Subsingleton.elim j 0]
  by_cases h : i' = i <;> simp [h]

/-- The morphism from an object to the colour of one of its points. -/
def leg (X : Operators.{w}) (i : Fin X.card) : X ⟶ of fun _ : Fin 1 => X.colour i :=
  inertLift X (FinPtd.rho.{w} X.card i) (fun _ => i) fun _ _ => rho_eq_some_iff

/-- A coCartesian morphism over `ρⁱ` is the morphism to the colour of `i`. -/
theorem mk₁_eq_mk₁_leg {i : Fin X.card} {τ : Fin 1 → Colour} (f : X ⟶ of τ)
    (h : f.map = FinPtd.rho.{w} X.card i)
    (hf : IsCoCartesianEdge assocRL.2 (ComposableArrows.mk₁ f : (nerve Operators.{w}) _⦋1⦌)) :
    (ComposableArrows.mk₁ f : (nerve Operators.{w}) _⦋1⦌) = ComposableArrows.mk₁ (leg X i) := by
  have hi : ∀ i' (j : Fin 1), f.map i' = some j ↔ i' = i := fun i' j => by rw [h, rho_eq_some_iff]
  obtain ⟨h₁, h₂⟩ := (isInertEdgeOver_assocRL_iff f).1
    ⟨fun j : Fin 1 => ⟨i, (hi i j).2 rfl, fun i' => (hi i' j).1⟩, hf⟩
  obtain rfl : τ = fun _ => X.colour i := funext fun j => (h₂ i j ((hi i j).2 rfl)).symm
  exact congrArg ComposableArrows.mk₁
    (hom_ext_fibre (funext fun j => fibre_eq_singleton h₁ ((hi i j).2 rfl)))

/-- A morphism to an object is a family of morphisms to the colours of its points: over pointed
finite sets, an object is the product of its colours. -/
theorem existsUnique_comp_leg (X Y : Operators.{w}) (β : forget.obj Y ⟶ forget.obj X)
    (g : ∀ i, Y ⟶ of fun _ : Fin 1 => X.colour i)
    (hg : ∀ i, forget.map (g i) = β ≫ forget.map (leg X i)) :
    ∃! h : Y ⟶ X, forget.map h = β ∧ ∀ i, h ≫ leg X i = g i := by
  have hg' : ∀ i a (j : Fin 1), (g i).map a = some j ↔ β a = some i := fun i a j =>
    (Eq.congr_left (congrFun (hg i) a)).trans (Option.bind_eq_some_iff.trans
      ⟨fun ⟨b, hb, hb'⟩ => hb.trans (congrArg some (rho_eq_some_iff.{w} (j := j).1 hb')),
        fun h => ⟨i, h, rho_eq_some_iff.{w}.2 rfl⟩⟩)
  have hc : ∀ (h : Y ⟶ X) i j, (h ≫ leg X i).fibre j = h.fibre i := fun h i j =>
    List.flatMap_singleton _ _
  refine ⟨⟨(β, fun i => (g i).fibre (0 : Fin 1)), fun i => ⟨(g i).nodup_fibre (0 : Fin 1),
      fun a => (g i).mem_fibre.trans (hg' i a 0), (g i).isMultimorphism (0 : Fin 1)⟩⟩,
    ⟨rfl, fun i => ?_⟩, fun h ⟨_, hh⟩ => ?_⟩
  · exact hom_ext_fibre (funext fun j => (hc _ i j).trans (congrArg (g i).fibre
      (Subsingleton.elim (α := Fin 1) _ _)))
  · exact hom_ext_fibre (funext fun i => (hc h i (0 : Fin 1)).symm.trans
      (congrArg (fun φ : Y ⟶ of fun _ : Fin 1 => X.colour i => φ.fibre (0 : Fin 1)) (hh i)))

end ComparisonTheorems.IntervalAlgebra.AssocRL.Operators
