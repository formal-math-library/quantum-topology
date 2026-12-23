import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Prism
import Canon.Lemmas.InfinityCat.RangeGluing

/-!
# The outer part of the prism

The tetrahedron on the top row and the last vertex, the side and the bottom row meet pairwise in
an edge or a vertex.  Their union contains all the vertices of the prism, and maps on it are
triples of maps on the three that agree on these.

## Main definitions and results

* `DerivedGeometry.Prism.outer`, with `DerivedGeometry.Prism.outer_hom_ext` and
  `DerivedGeometry.Prism.exists_outer_desc`.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace DerivedGeometry.Prism

/-- The union of the tetrahedron and the side. -/
abbrev topSide : prism.{v}.Subcomplex :=
  SSet.Subcomplex.range topSimplex ⊔ SSet.Subcomplex.range side

/-- The union of the tetrahedron, the side and the bottom row. -/
abbrev outer : prism.{v}.Subcomplex :=
  topSide ⊔ SSet.Subcomplex.range (row 1)

/-- The tetrahedron in the outer part. -/
def topOuter : (Δ[3] : SSet.{v}) ⟶ (outer : SSet.{v}) :=
  SSet.Subcomplex.lift topSimplex (le_sup_left.trans le_sup_left)

/-- The side in the outer part. -/
def sideOuter : (Δ[2] : SSet.{v}) ⟶ (outer : SSet.{v}) :=
  SSet.Subcomplex.lift side (le_sup_right.trans le_sup_left)

/-- The bottom row in the outer part. -/
def rowOuter : (Δ[2] : SSet.{v}) ⟶ (outer : SSet.{v}) :=
  SSet.Subcomplex.lift (row 1) le_sup_right

theorem topOuter_ι : topOuter.{v} ≫ outer.ι = topSimplex :=
  rfl

theorem sideOuter_ι : sideOuter.{v} ≫ outer.ι = side :=
  rfl

theorem rowOuter_ι : rowOuter.{v} ≫ outer.ι = row 1 :=
  rfl

/-- Maps on the outer part are equal when they are on the three parts. -/
theorem outer_hom_ext {W : SSet.{v}} {F G : (outer : SSet.{v}) ⟶ W}
    (h₁ : topOuter ≫ F = topOuter ≫ G) (h₂ : sideOuter ≫ F = sideOuter ≫ G)
    (h₃ : rowOuter ≫ F = rowOuter ≫ G) : F = G := by
  ext d ⟨x, hx⟩
  rcases hx with (⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩
  · exact congrArg (fun φ : (Δ[3] : SSet.{v}) ⟶ W => φ.app d y) h₁
  · exact congrArg (fun φ : (Δ[2] : SSet.{v}) ⟶ W => φ.app d y) h₂
  · exact congrArg (fun φ : (Δ[2] : SSet.{v}) ⟶ W => φ.app d y) h₃

variable {d : SimplexCategoryᵒᵖ}

theorem topSimplex_injective {y z : (Δ[3] : SSet.{v}).obj d}
    (h : topSimplex.app d y = topSimplex.app d z) : y = z := by
  have key : ∀ a b : Fin 4, (![0, 1, 2, 2] : Fin 4 → Fin 3) a = (![0, 1, 2, 2] : Fin 4 → Fin 3) b →
      (![0, 0, 0, 1] : Fin 4 → Fin 2) a = (![0, 0, 0, 1] : Fin 4 → Fin 2) b → a = b := by decide
  exact SSet.stdSimplex.ext _ _ fun i =>
    key _ _ (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.1 i) h)
      (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.2 i) h)

theorem side_injective {y z : (Δ[2] : SSet.{v}).obj d}
    (h : side.app d y = side.app d z) : y = z := by
  have key : ∀ a b : Fin 3, (![0, 0, 2] : Fin 3 → Fin 3) a = (![0, 0, 2] : Fin 3 → Fin 3) b →
      (![0, 1, 1] : Fin 3 → Fin 2) a = (![0, 1, 1] : Fin 3 → Fin 2) b → a = b := by decide
  exact SSet.stdSimplex.ext _ _ fun i =>
    key _ _ (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.1 i) h)
      (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.2 i) h)

/-- The collapse of a triangle onto an edge that keeps the last vertex apart. -/
def foldEdge : (Δ[2] : SSet.{v}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom (n := 2) (m := 1)
    ⟨![0, 0, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩)

/-- The tetrahedron meets the side in the edge on the first and the last vertices. -/
theorem exists_edge_of_top_eq_side {y : (Δ[3] : SSet.{v}).obj d} {z : (Δ[2] : SSet.{v}).obj d}
    (h : topSimplex.app d y = side.app d z) :
    (foldEdge ≫ SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1).app d z = y ∧
      (foldEdge ≫ SSet.stdSimplex.δ 1).app d z = z := by
  have key : ∀ (a : Fin 4) (b : Fin 3),
      (![0, 1, 2, 2] : Fin 4 → Fin 3) a = (![0, 0, 2] : Fin 3 → Fin 3) b →
      (![0, 0, 0, 1] : Fin 4 → Fin 2) a = (![0, 1, 1] : Fin 3 → Fin 2) b →
      Fin.succAbove 1 (Fin.succAbove (1 : Fin 3) ((![0, 0, 1] : Fin 3 → Fin 2) b)) = a ∧
        Fin.succAbove (1 : Fin 3) ((![0, 0, 1] : Fin 3 → Fin 2) b) = b := by decide
  have hk := fun i => key _ _ (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.1 i) h)
    (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.2 i) h)
  exact ⟨SSet.stdSimplex.ext _ _ fun i => (hk i).1, SSet.stdSimplex.ext _ _ fun i => (hk i).2⟩

/-- The tetrahedron meets the bottom row in the last vertex. -/
theorem eq_map_of_top_eq_row {y : (Δ[3] : SSet.{v}).obj d} {z : (Δ[2] : SSet.{v}).obj d}
    (h : topSimplex.app d y = (row 1).app d z) :
    (Δ[3] : SSet.{v}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm 3) = y ∧
      (Δ[2] : SSet.{v}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm 2) = z := by
  have key : ∀ (a : Fin 4) (b : Fin 3), (![0, 1, 2, 2] : Fin 4 → Fin 3) a = b →
      (![0, 0, 0, 1] : Fin 4 → Fin 2) a = 1 → a = 3 ∧ b = 2 := by decide
  have hk := fun i => key _ _ (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.1 i) h)
    (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.2 i) h)
  exact ⟨SSet.stdSimplex.ext _ _ fun i => (hk i).1.symm,
    SSet.stdSimplex.ext _ _ fun i => (hk i).2.symm⟩

/-- The side meets the bottom row in its long edge. -/
theorem exists_edge_of_side_eq_row {y z : (Δ[2] : SSet.{v}).obj d}
    (h : side.app d y = (row 1).app d z) :
    (foldEdge ≫ SSet.stdSimplex.δ 0).app d z = y ∧
      (foldEdge ≫ SSet.stdSimplex.δ 1).app d z = z := by
  have key : ∀ (b c : Fin 3), (![0, 0, 2] : Fin 3 → Fin 3) b = c →
      (![0, 1, 1] : Fin 3 → Fin 2) b = 1 →
        Fin.succAbove (0 : Fin 3) ((![0, 0, 1] : Fin 3 → Fin 2) c) = b ∧
        Fin.succAbove (1 : Fin 3) ((![0, 0, 1] : Fin 3 → Fin 2) c) = c := by decide
  have hk := fun i => key _ _ (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.1 i) h)
    (congrArg (fun x : prism.{v}.obj d => SSet.stdSimplex.asOrderHom x.2 i) h)
  exact ⟨SSet.stdSimplex.ext _ _ fun i => (hk i).1, SSet.stdSimplex.ext _ _ fun i => (hk i).2⟩

/-- Maps on the three parts that agree on the intersections glue to the outer part. -/
theorem exists_outer_desc {W : SSet.{v}} (τ : (Δ[3] : SSet.{v}) ⟶ W) (ρ κ : (Δ[2] : SSet.{v}) ⟶ W)
    (hτρ : SSet.stdSimplex.δ 1 ≫ ρ = SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ τ)
    (hρκ : SSet.stdSimplex.δ 0 ≫ ρ = SSet.stdSimplex.δ 1 ≫ κ)
    (hτκ : τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3) =
      κ.app _ (SSet.stdSimplex.obj₀Equiv.symm 2)) :
    ∃ F : (outer : SSet.{v}) ⟶ W, topOuter ≫ F = τ ∧ sideOuter ≫ F = ρ ∧ rowOuter ≫ F = κ := by
  obtain ⟨F₁, hF₁, hF₂⟩ := InfinityCat.exists_desc_range topSimplex.{v} side τ ρ
    (fun d y z h => congrArg (τ.app d) (topSimplex_injective h))
    (fun d y z h => congrArg (ρ.app d) (side_injective h))
    fun d y z h => by
      obtain ⟨hy, hz⟩ := exists_edge_of_top_eq_side h
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hτρ d) (foldEdge.app d z)
      simp only [NatTrans.comp_app_apply] at e hy hz
      exact ((congrArg (τ.app d) hy).symm.trans e.symm).trans (congrArg (ρ.app d) hz)
  have hrow : ∀ d (y z : (Δ[2] : SSet.{v}).obj d), (row 1).app d y = (row 1).app d z →
      κ.app d y = κ.app d z := fun d y z h => congrArg (fun x : prism.{v}.obj d => κ.app d x.1) h
  have hcross : ∀ d (x : (topSide : SSet.{v}).obj d) (z : (Δ[2] : SSet.{v}).obj d),
      topSide.ι.app d x = (row 1).app d z → F₁.app d x = κ.app d z := by
    rintro d ⟨x, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩ z h
    · obtain ⟨hy, hz⟩ := eq_map_of_top_eq_row h
      refine (hF₁ d y _).trans ?_
      rw [← hy, ← hz, NatTrans.naturality_apply, NatTrans.naturality_apply, hτκ]
    · obtain ⟨hy, hz⟩ := exists_edge_of_side_eq_row h
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hρκ d) (foldEdge.app d z)
      simp only [NatTrans.comp_app_apply] at e hy hz
      exact (hF₂ d y _).trans (((congrArg (ρ.app d) hy).symm.trans e).trans (congrArg (κ.app d) hz))
  obtain ⟨F, hF, hF'⟩ := InfinityCat.exists_desc_range topSide.{v}.ι (row 1) F₁ κ
    (fun d y z h => congrArg (F₁.app d) (Subtype.ext h)) hrow hcross
  have hle : outer ≤ SSet.Subcomplex.range topSide.{v}.ι ⊔ SSet.Subcomplex.range (row 1) := by
    rintro d x (hx | hx)
    exacts [Or.inl ⟨⟨x, hx⟩, rfl⟩, Or.inr hx]
  refine ⟨SSet.Subcomplex.homOfLE hle ≫ F, ?_, ?_, ?_⟩ <;>
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  · exact (hF d ⟨_, Or.inl ⟨y, rfl⟩⟩ _).trans (hF₁ d y _)
  · exact (hF d ⟨_, Or.inr ⟨y, rfl⟩⟩ _).trans (hF₂ d y _)
  · exact hF' d y _

end DerivedGeometry.Prism
