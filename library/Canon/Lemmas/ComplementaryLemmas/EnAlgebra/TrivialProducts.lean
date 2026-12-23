import Canon.AlgebraicTopology.Quasicategory.FormalModuli.EnAlgebra
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.TrivialAlgebra
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.UnitScalars
import Canon.Lemmas.InfinityCat.Operators.Retract

/-!
# Products in a trivial algebra over the little intervals

An algebra over the little intervals in a symmetric monoidal infinity-category is trivial if it
sends all edges to coCartesian edges.  The object that underlies it is then the unit, and the
product of two maps from the unit to it is their composite.

## Main definitions and results

* `ComplementaryLemmas.EnAlgebra.cubeEdge`: the edge of a morphism of families of cubes.
* `ComplementaryLemmas.EnAlgebra.homMk_eq_comp_of_isProduct`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat Operators

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

/-- The edge of a morphism of families of cubes. -/
def cubeEdge {k m n : ℕ} (f : CubeFam.Hom k m n) :
    Edge (LittleCubesTower.vertex.{u} k m) (LittleCubesTower.vertex k n) :=
  Edge.mk (ULift.up (LittleCubesOperad.edge f))
    (congrArg ULift.up (LittleCubesOperad.δ_one_edge f))
    (congrArg ULift.up (LittleCubesOperad.δ_zero_edge f))

/-- The edge of a morphism of families of cubes lies over its map of pointed sets. -/
theorem liftProj_edge {k m n : ℕ} (f : CubeFam.Hom k m n) :
    (LittleCubesOperad.liftProj.{u} k).app _ (cubeEdge f).edge =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u} m) (X₁ := FinPtd.of n) f.index :=
  (congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (FoundationalLemmas.LittleCubes.proj_edge f)).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Any two edges out of a strongly initial vertex are the first and the last edge of a triangle. -/
theorem nonempty_compStruct_of_isStronglyInitial {X : SSet.{u}} {x y z : X _⦋0⦌}
    (hx : IsStronglyInitial x) (e : Edge x y) (f : Edge y z) (g : Edge x z) :
    Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨σ, h₀, hσ⟩ := exists_boundary_two e f g
  exact hσ.1 (hx 1 σ h₀)

section Squares

variable {X : SSet.{u}} {f g f' g' : X _⦋1⦌}

/-- The two composites of a commutative square start at the same vertex. -/
theorem IsCommutativeSquare.src_eq (H : IsCommutativeSquare f g f' g') : X.δ 1 f' = X.δ 1 f := by
  obtain ⟨s, s', h, ⟨rfl, -⟩, rfl, -⟩ := H
  exact (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s').trans ((congrArg (X.δ 1) h.symm).trans
    (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm)

/-- A side of a commutative square starts where the side before it ends. -/
theorem IsCommutativeSquare.mid_eq (H : IsCommutativeSquare f g f' g') : X.δ 0 f' = X.δ 1 g' := by
  obtain ⟨s, s', -, -, rfl, rfl⟩ := H
  exact X.δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) s'

/-- The classes of the edges of a commutative square form a commutative square. -/
theorem IsCommutativeSquare.homMk_comp_eq {x y y' z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {f' : Edge x y'} {g' : Edge y' z} (H : IsCommutativeSquare f.edge g.edge f'.edge g'.edge) :
    Truncated.HomotopyCategory.homMk f'.toTruncated ≫
        Truncated.HomotopyCategory.homMk g'.toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated ≫
        Truncated.HomotopyCategory.homMk g.toTruncated := by
  obtain ⟨s, s', h, ⟨h₂, h₀⟩, h₂', h₀'⟩ := H
  let d : Edge x z := Edge.mk (X.δ 1 s)
    ((X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm.trans ((congrArg _ h₂).trans f.src_eq))
    ((X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl s).trans ((congrArg _ h₀).trans g.tgt_eq))
  exact (Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₂ := d) s' h₂' h₀' h.symm).toTruncated).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (e₀₂ := d) s h₂ h₀ rfl).toTruncated).symm

end Squares

section Product

variable {C : SymmetricMonoidalInfinityCategory.{u}} {F : LittleCubesOperad.lift.{u} 1 ⟶ C.total}

/-- **The product of maps from the unit to a trivial algebra is their composite.** -/
theorem homMk_eq_comp_of_isProduct (hF : F ≫ C.proj = LittleCubesOperad.liftProj 1)
    (hc : ∀ e, IsCoCartesianEdge C.proj (F.app _ e)) (z : CubeFam.Hom 1 0 1)
    {u : (underlying C.proj : SSet.{u}) _⦋0⦌} (hu : u.1 = F.app _ (LittleCubesTower.vertex 1 1))
    {a b c : Edge u u} (h : IsProduct F (F.app _ (cubeEdge z).edge) a.edge.1 b.edge.1 c.edge.1) :
    Truncated.HomotopyCategory.homMk c.toTruncated =
      Truncated.HomotopyCategory.homMk a.toTruncated ≫
        Truncated.HomotopyCategory.homMk b.toTruncated := by
  obtain ⟨u, hu'⟩ := u
  subst hu
  obtain ⟨f₀, f₁, m, w, hf₀, hf₁, ⟨c₀, c₁, hc₀, hc₁, -⟩, ha, hb, hm⟩ := h
  let P := homotopyIndex C.proj
  let h := (cubeEdge z).map F
  let w' : Edge (F.app _ (LittleCubesTower.vertex 1 0)) (F.app _ (LittleCubesTower.vertex 1 2)) :=
    Edge.mk w (ha.src_eq.trans h.src_eq) (ha.mid_eq.trans ((cubeEdge f₀).map F).src_eq)
  have key : ∀ (f : CubeFam.Hom 1 2 1)
      (d : Edge (X := (underlying C.proj : SSet.{u})) ⟨_, hu'⟩ ⟨_, hu'⟩),
      IsCommutativeSquare h.edge d.edge.1 w (F.app _ (cubeEdge f).edge) →
        edgeClass C w' ≫ edgeClass C ((cubeEdge f).map F) = edgeClass C h ≫ fibreClass C d :=
    fun f d hd => IsCommutativeSquare.homMk_comp_eq (f := h) (g := d.map (underlying C.proj).ι)
      (f' := w') (g' := (cubeEdge f).map F) hd
  obtain ⟨e₂⟩ := (isStronglyInitial_vertex_zero 1).nonempty_edge (LittleCubesTower.vertex 1 2)
  have hk : ∀ f : CubeFam.Hom 1 2 1, edgeClass C (e₂.map F) ≫ edgeClass C ((cubeEdge f).map F) =
      edgeClass C h := fun f => by
    obtain ⟨s⟩ := nonempty_compStruct_of_isStronglyInitial (isStronglyInitial_vertex_zero 1) e₂
      (cubeEdge f) (cubeEdge z)
    exact Truncated.HomotopyCategory.homMk_comp_homMk (s.map F).toTruncated
  have hlift : ∀ (f : CubeFam.Hom 1 2 1) (φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1), f.index = φ →
      P.IsHomLift φ (edgeClass C ((cubeEdge f).map F)) := fun f φ hφ => by
    refine isHomLift_homMk (projNerve C) _ φ ?_
    subst hφ
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _).trans (liftProj_edge f)
  have hπ : IsOperatorTuple P fun i => edgeClass C ((cubeEdge (![f₀, f₁] i)).map F) := fun i =>
    (isUniversalArrow_edgeClass C (hc _)).isStronglyCocartesian (hlift _ _ (by
      fin_cases i
      · exact hf₀.trans (by funext j; fin_cases j <;> rfl)
      · exact hf₁.trans (by funext j; fin_cases j <;> rfl)))
  have hs : m.index = FinPtd.fold.{u} 2 := by
    funext j
    fin_cases j
    · exact congrArg CubeFam.Slot.index hc₀
    · exact congrArg CubeFam.Slot.index hc₁
  have hobj : ∀ n, P.obj (Truncated.HomotopyCategory.mk (F.app _ (LittleCubesTower.vertex 1 n))) =
      FinPtd.of n := fun n => (mem_fibre_iff C _).1 ((vertex_mem_fibre_iff _ _ _).2
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _).trans (liftProj_vertex n)))
  let t := underlyingToColours C
  refine t.map_injective ((eq_comp_of_unit (isOperatorCategory_homotopyIndex C) hπ (hobj 2) (hobj 0)
    (isUniversalArrow_edgeClass C (hc _)) (fun i => hk _) (hk m) (hlift m _ hs)
    (a := t.map (Truncated.HomotopyCategory.homMk a.toTruncated))
    (b := t.map (Truncated.HomotopyCategory.homMk b.toTruncated))
    (r := t.map (Truncated.HomotopyCategory.homMk c.toTruncated))
    (key f₀ a ha) (key f₁ b hb) (key m c hm)).trans (t.map_comp _ _).symm)

end Product

end ComplementaryLemmas.EnAlgebra

end
