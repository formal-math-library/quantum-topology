import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Homotopic maps into a Kan complex are the two ends of a family of paths

Two maps into a Kan complex in the same homotopy class are connected by one homotopy, which can be
read as a map into the path space.

## Main results

* `HigherCat.Bridge.exists_pathSpace_of_mk_eq`: the family of paths.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace HigherCat.Bridge

variable {Y W : SSet.{u}}

/-- A map as a vertex of the internal hom. -/
noncomputable def homVertex (a : Y ⟶ W) : ((ihom Y).obj W) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst Y Δ[0] ≫ a))

/-- The constant map at the vertex of a map is the map, curried. -/
theorem const_homVertex (a : Y ⟶ W) :
    (SSet.const (homVertex a) : Δ[0] ⟶ (ihom Y).obj W) = curry (fst Y Δ[0] ≫ a) := by
  rw [← SSet.yonedaEquiv_symm_zero, homVertex, Equiv.symm_apply_apply]

/-- A map from the interval into the internal hom gives a homotopy between its ends. -/
theorem ends_eq_of_edge {a : Y ⟶ W} {γ : Δ[1] ⟶ (ihom Y).obj W} (i : Fin 2)
    (h : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ γ =
      (SSet.const (homVertex a) : Δ[0] ⟶ (ihom Y).obj W)) :
    lift (𝟙 Y) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ uncurry γ = a := by
  have h' := congrArg (fun f => lift (𝟙 Y) (SSet.stdSimplex.isTerminalObj₀.from Y) ≫ uncurry f) h
  rw [const_homVertex, uncurry_curry, lift_fst_assoc, Category.id_comp,
    uncurry_natural_left, ← Category.assoc] at h'
  refine Eq.trans ?_ h'
  refine congrArg (· ≫ uncurry γ) ?_
  ext : 1 <;> simp [SSet.comp_const]

/-- Homotopic maps give vertices of the internal hom in one component. -/
theorem π₀_homVertex_eq {a b : Y ⟶ W} (H : SSet.Homotopy a b) :
    SSet.π₀.mk (homVertex a) = SSet.π₀.mk (homVertex b) := by
  have key : ∀ (i : Fin 2) (c : Y ⟶ W),
      lift (𝟙 Y) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.h = c →
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ curry H.h =
          (SSet.const (homVertex c) : Δ[0] ⟶ (ihom Y).obj W) := by
    intro i c hc
    rw [const_homVertex, ← curry_natural_left]
    refine congrArg curry ?_
    rw [← hc, ← Category.assoc]
    refine congrArg (· ≫ H.h) ?_
    ext : 1 <;> simp [SSet.comp_const]
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (curry H.h)) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, key 0 a H.h₀,
      SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, key 1 b H.h₁,
      SSet.yonedaEquiv_const]

/-- Maps into a Kan complex in one homotopy class are the ends of a family of paths. -/
theorem exists_pathSpace_of_mk_eq [SSet.KanComplex W] {a b : Y ⟶ W}
    (h : HomotopyClass.mk a = HomotopyClass.mk b) :
    ∃ G : Y ⟶ pathSpace W, G ≫ pathSpace.ev W 0 = a ∧ G ≫ pathSpace.ev W 1 = b := by
  have hπ : SSet.π₀.mk (homVertex a) = SSet.π₀.mk (homVertex b) :=
    congrArg (Quot.lift (fun c => SSet.π₀.mk (homVertex c))
      fun _ _ ⟨H⟩ => π₀_homVertex_eq H) h
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (K := (ihom Y).obj W) hπ
  set γ := SSet.yonedaEquiv.symm e.edge
  refine ⟨curry ((β_ Δ[1] Y).hom ≫ uncurry γ), ?_, ?_⟩
  · rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc]
    refine Eq.trans ?_ (ends_eq_of_edge 0 (intervalVertex_zero_comp_edge e))
    refine congrArg (· ≫ uncurry γ) ?_
    ext : 1 <;> simp [pathSpace.incl]
  · rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc]
    refine Eq.trans ?_ (ends_eq_of_edge 1 (intervalVertex_one_comp_edge e))
    refine congrArg (· ≫ uncurry γ) ?_
    ext : 1 <;> simp [pathSpace.incl]

end HigherCat.Bridge
