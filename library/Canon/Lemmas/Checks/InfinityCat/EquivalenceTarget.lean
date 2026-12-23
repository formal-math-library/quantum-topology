import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# An inverse up to invertible natural transformations in a simplicial set without composites

The cone on a path of two edges, with all its edges made invertible from the cone point, contracts
to the cone point through invertible natural transformations.  It is not a quasicategory: the two
edges of the path have no composite.  So the inclusion of the cone point is not an equivalence of
infinity-categories, for this reason alone.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace Checks.EquivalenceTarget

/-- The cone: an `n`-simplex is a sequence of `n + 1` of the four vertices `0, 1, 2, 3` in which
`1` and `3` do not both occur.  The vertex `0` is the cone point, and `1, 2, 3` are the vertices of
the path. -/
def cone : SSet.{0} where
  obj n := {f : Fin (n.unop.len + 1) → Fin 4 // (∀ i, f i ≠ 1) ∨ ∀ i, f i ≠ 3}
  map g := ↾fun f => ⟨fun i => f.1 (g.unop.toOrderHom i),
    f.2.imp (fun h i => h _) fun h i => h _⟩

/-- The edge of the cone between two vertices that are not the two ends of the path. -/
def edge (a b : Fin 4) (h : (a ≠ 1 ∧ b ≠ 1) ∨ (a ≠ 3 ∧ b ≠ 3)) : cone _⦋1⦌ :=
  ⟨![a, b], h.imp (fun h i => by fin_cases i; exacts [h.1, h.2])
    fun h i => by fin_cases i; exacts [h.1, h.2]⟩

/-- The two edges of the path have no composite, so the cone is not a quasicategory. -/
theorem not_quasicategory_cone : ¬ Quasicategory cone := by
  intro _
  have h : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm (edge 1 2 (by decide)) =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (edge 2 3 (by decide)) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    rfl
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (by decide) (by decide)
    (horn₂₁.isPushout.desc _ _ h)
  have σ₂ : cone.δ 2 (yonedaEquiv σ) = edge 1 2 (by decide) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (1 : Fin 3) 2 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₁.isPushout.inl_desc _ _ h))
  have σ₀ : cone.δ 0 (yonedaEquiv σ) = edge 2 3 (by decide) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (1 : Fin 3) 0 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₁.isPushout.inr_desc _ _ h))
  exact (yonedaEquiv σ).2.elim (fun h => h _ (congrFun (congrArg Subtype.val σ₂) 0))
    fun h => h _ (congrFun (congrArg Subtype.val σ₀) 1)

/-- The contraction of the cone to its cone point: over the vertex `0` of `Δ[1]` it is constant,
over the vertex `1` it is the identity. -/
def contraction : cone ⊗ Δ[1] ⟶ cone where
  app n := ↾fun p => ⟨fun i => if stdSimplex.objEquiv p.2 i = 0 then 0 else p.1.1 i,
    p.1.2.imp (fun h i => by dsimp only; split <;> simp [h])
      fun h i => by dsimp only; split <;> simp [h]⟩
  naturality _ _ _ := rfl

/-- Every edge of the cone is invertible. -/
theorem isInvertibleEdge {x y : cone _⦋0⦌} (f : Edge x y) : IsInvertibleEdge f := by
  let s {n : ℕ} (φ : Fin (n + 1) → Fin 2) : cone _⦋n⦌ :=
    ⟨fun i => f.edge.1 (φ i), f.edge.2.imp (fun h i => h _) fun h i => h _⟩
  have h (n : ℕ) {a b : cone _⦋n⦌} (h : ∀ i, a.1 i = b.1 i) : a = b := Subtype.ext (funext h)
  let g : Edge y x := Edge.mk (s ![1, 0])
    ((h 0 fun i => by fin_cases i; rfl).trans f.tgt_eq)
    ((h 0 fun i => by fin_cases i; rfl).trans f.src_eq)
  exact ⟨g, g,
    ⟨Edge.CompStruct.mk (s ![0, 1, 0]) (h 1 fun i => by fin_cases i <;> rfl)
      (h 1 fun i => by fin_cases i <;> rfl)
      ((h 1 fun i => by fin_cases i <;> rfl).trans (congrArg (cone.σ 0) f.src_eq))⟩,
    ⟨Edge.CompStruct.mk (s ![1, 0, 1]) (h 1 fun i => by fin_cases i <;> rfl)
      (h 1 fun i => by fin_cases i <;> rfl)
      ((h 1 fun i => by fin_cases i <;> rfl).trans (congrArg (cone.σ 0) f.tgt_eq))⟩⟩

/-- The inclusion of the cone point has an inverse up to invertible natural transformations, but it
is not an equivalence of infinity-categories, because its target is not a quasicategory. -/
theorem not_isEquivalence_point :
    ∃ (F : Δ[0] ⟶ cone) (G : cone ⟶ Δ[0]), AreNaturallyEquivalent (𝟙 _) (F ≫ G) ∧
      AreNaturallyEquivalent (G ≫ F) (𝟙 _) ∧ ¬ IsEquivalence F := by
  have h {n : ℕ} (a b : (Δ[0] : SSet.{0}) _⦋n⦌) : a = b :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨yonedaEquiv.symm ⟨fun _ => 0, by simp⟩, stdSimplex.isTerminalObj₀.from _,
    ⟨fst _ _, stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩,
    ⟨contraction, ?_, ?_, fun k => isInvertibleEdge _⟩, fun h => not_quasicategory_cone h.2.1⟩
  · exact fun k => ⟨Edge.mk (SSet.yonedaEquiv (const k)) (h _ _) (h _ _),
      Edge.mk (SSet.yonedaEquiv (const k)) (h _ _) (h _ _),
      ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (const k)) (h _ _) (h _ _) (h _ _)⟩,
      ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (const k)) (h _ _) (h _ _) (h _ _)⟩⟩
  · ext n f
    refine Subtype.ext (funext fun i => ?_)
    change (if (0 : Fin 2) = 0 then 0 else f.1 i) = 0
    simp
  · ext n f
    refine Subtype.ext (funext fun i => ?_)
    change (if (1 : Fin 2) = 0 then 0 else f.1 i) = f.1 i
    simp

end Checks.EquivalenceTarget
