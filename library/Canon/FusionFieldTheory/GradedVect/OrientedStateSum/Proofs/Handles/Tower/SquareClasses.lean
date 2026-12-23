/-
Squares of paths of objects as commutative squares, and arrows moved to degenerate ones.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves
import Canon.FusionFieldTheory.Proofs.Boundary.PathTriangle
import Canon.FusionFieldTheory.Proofs.Boundary.RepinnedLoops

/-!
# Arrows moved along squares of paths

In the homotopy category of a Segal space a square of paths of objects commutes, and an edge
moved along a path of edges to a degenerate one is the path of its sources followed backwards by
that of its targets.  So an edge at an outer part, with two squares between the paths of its ends
and of two further shifts, moves the composites of the shifts at one end to those at the other.

## Main results

* `HigherCat.HoPoint.comp_eq_comp_of_pathSquare`: **squares commute.**
* `HigherCat.HoPoint.comp_eq_of_forwardSquares`, `HigherCat.HoPoint.comp_eq_of_reversedSquares`:
  **the edge of an outer part.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (lift)

noncomputable section

namespace HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}

/-- A morphism of a path starts and ends at the ends of the path. -/
theorem point_eq_pathEnd {p q : HoPoint hZ} {f : p ⟶ q} {P : Δ[1] ⟶ Z _⦋0⦌}
    (hf : arrow f = (pathArrow P).map (constMap Z)) :
    p.point = pathEnd P 0 ∧ q.point = pathEnd P 1 :=
  ⟨(congrArg HoArrow.src hf).trans (constMap_app_zero_apply Z _),
    (congrArg HoArrow.tgt hf).trans (constMap_app_zero_apply Z _)⟩

/-- A path between two points gives a morphism between them. -/
theorem exists_pathMorphism (P : Δ[1] ⟶ Z _⦋0⦌) {p q : HoPoint hZ} (h₀ : pathEnd P 0 = p.point)
    (h₁ : pathEnd P 1 = q.point) :
    ∃ f : p ⟶ q, arrow f = (pathArrow P).map (constMap Z) :=
  exists_arrow_eq _ ((constMap_app_zero_apply Z _).trans h₀)
    ((constMap_app_zero_apply Z _).trans h₁)

/-- A vertex of a side of a square is a vertex of the crossing side. -/
theorem pathEnd_corner {K : SSet.{0}} (S : Δ[1] ⊗ Δ[1] ⟶ K) (v w : Fin 2) :
    pathEnd (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) (𝟙 Δ[1]) ≫ S) w =
      pathEnd (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm w)) ≫ S) v := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S) ?_
  simp [CartesianMonoidalCategory.comp_lift, intervalVertex, SSet.comp_const]

/-- A map of simplices constant at a vertex is constant. -/
theorem stdSimplex_map_const (v : Fin 2) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ v) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : (Δ[1] : SSet.{0}) ⟶ Δ[1]) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_map]
  rfl

/-- **Squares commute.**  The morphisms of the sides of a square of paths of objects form a
commutative square. -/
theorem comp_eq_comp_of_pathSquare (S : Δ[1] ⊗ Δ[1] ⟶ Z _⦋0⦌) {a b c d : HoPoint hZ}
    (q : a ⟶ b) (r : b ⟶ d) (l : a ⟶ c) (t : c ⟶ d)
    (hq : arrow q = (pathArrow (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
      S)).map (constMap Z))
    (hr : arrow r = (pathArrow (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
      S)).map (constMap Z))
    (hl : arrow l = (pathArrow (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      S)).map (constMap Z))
    (ht : arrow t = (pathArrow (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      S)).map (constMap Z)) : q ≫ r = l ≫ t := by
  let s₀ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0
  let s₁ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
  have side : ∀ (j : Fin 3) (s s' : ⦋2⦌ ⟶ ⦋1⦌),
      SSet.stdSimplex.δ j ≫ lift (SSet.stdSimplex.map s) (SSet.stdSimplex.map s') ≫ S =
        lift (SSet.stdSimplex.map (SimplexCategory.δ j ≫ s))
          (SSet.stdSimplex.map (SimplexCategory.δ j ≫ s')) ≫ S := fun j s s' => by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    exact congrArg (· ≫ S) (congrArg₂ lift (SSet.stdSimplex.map_comp _ _).symm
      (SSet.stdSimplex.map_comp _ _).symm)
  have h2₁ : SimplexCategory.δ 2 ≫ s₁ = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have h2₀ : SimplexCategory.δ 2 ≫ s₀ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
    ext i; fin_cases i <;> rfl
  have h0₁ : SimplexCategory.δ 0 ≫ s₁ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    ext i; fin_cases i <;> rfl
  have h0₀ : SimplexCategory.δ 0 ≫ s₀ = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have h1₀ : SimplexCategory.δ 1 ≫ s₀ = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have h1₁ : SimplexCategory.δ 1 ≫ s₁ = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  let D := lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S
  have hD₀ : pathEnd D 0 = a.point := by
    rw [(point_eq_pathEnd hq).1]
    refine congrArg SSet.yonedaEquiv ?_
    simp [D, CartesianMonoidalCategory.comp_lift_assoc, intervalVertex, SSet.comp_const]
  have hD₁ : pathEnd D 1 = d.point := by
    rw [(point_eq_pathEnd ht).2]
    refine congrArg SSet.yonedaEquiv ?_
    simp [D, CartesianMonoidalCategory.comp_lift_assoc, intervalVertex, SSet.comp_const]
  obtain ⟨k, hk⟩ := exists_pathMorphism D hD₀ hD₁
  have hid : ∀ {f : ⦋1⦌ ⟶ ⦋1⦌}, f = 𝟙 _ → SSet.stdSimplex.map f = 𝟙 (Δ[1] : SSet.{0}) :=
    fun h => (congrArg SSet.stdSimplex.map h).trans (SSet.stdSimplex.map_id _)
  have hc : ∀ {f : ⦋1⦌ ⟶ ⦋1⦌} {v : Fin 2}, f = SimplexCategory.const ⦋1⦌ ⦋1⦌ v →
      SSet.stdSimplex.map f = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) :
        (Δ[1] : SSet.{0}) ⟶ Δ[1]) :=
    fun {f v} h => (congrArg SSet.stdSimplex.map h).trans (stdSimplex_map_const v)
  have hP : ∀ {f f' : Δ[1] ⟶ (Δ[1] : SSet.{0})} {g g' : Δ[1] ⟶ (Δ[1] : SSet.{0})}, f' = f →
      g' = g → (pathArrow (lift f g ≫ S)).map (constMap Z) =
        (pathArrow (lift f' g' ≫ S)).map (constMap Z) := fun hf hg => by rw [hf, hg]
  refine (comp_eq_of_pathTriangle (lift (SSet.stdSimplex.map s₁) (SSet.stdSimplex.map s₀) ≫ S)
    q r k ?_ ?_ ?_).trans (comp_eq_of_pathTriangle
      (lift (SSet.stdSimplex.map s₀) (SSet.stdSimplex.map s₁) ≫ S) l t k ?_ ?_ ?_).symm
  all_goals rw [side]
  exacts [hq.trans (hP (hid h2₁) (hc h2₀)), hr.trans (hP (hc h0₁) (hid h0₀)),
    hk.trans (hP (hid h1₁) (hid h1₀)), hl.trans (hP (hc h2₀) (hid h2₁)),
    ht.trans (hP (hid h0₀) (hc h0₁)), hk.trans (hP (hid h1₀) (hid h1₁))]

section Outer

variable {Γ : Δ[1] ⟶ Z _⦋1⦌} {e : (Z _⦋1⦌) _⦋0⦌} {c : (Z _⦋0⦌) _⦋0⦌}
  {S₁ S₂ : Δ[1] ⊗ Δ[1] ⟶ Z _⦋0⦌}

/-- An edge moved to a degenerate one, followed by the path of its targets, is the path of its
sources. -/
theorem comp_eq_of_degenerateEnd (h₀ : intervalVertex 0 ≫ Γ = SSet.const e)
    (h₁ : intervalVertex 1 ≫ Γ = SSet.const ((Z.σ 0).app (op ⦋0⦌) c)) {p q m : HoPoint hZ}
    (f : p ⟶ q) (hf : arrow f = HoArrow.ofEdge e) (u : p ⟶ m) (v : q ⟶ m)
    (hu : arrow u =
      (pathArrow (Γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap Z))
    (hv : arrow v =
      (pathArrow (Γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap Z)) :
    f ≫ v = u := by
  obtain rfl : c = m.point := by
    refine Eq.trans ?_ (point_eq_pathEnd hu).2.symm
    refine ((pathEnd_eq_of_comp_eq ?_)).symm
    rw [← Category.assoc, h₁, SSet.const_comp]
    exact congrArg SSet.const (mapSpace.edgeSource_σ Z c)
  exact (comp_eq_comp_of_edgePath Γ h₀ h₁ _ _ rfl rfl f hf (𝟙 m)
    ((arrow_id m).trans (HoArrow.id_eq_ofEdge _)) u hu v hv).trans (Category.comp_id u)

/-- The side at the end of a constant side is that of the start. -/
theorem arrow_id_of_const_side {P : Δ[1] ⟶ Z _⦋0⦌} {c : (Z _⦋0⦌) _⦋0⦌} (h : P = SSet.const c)
    {p : HoPoint hZ} (hp : p.point = c) :
    arrow (𝟙 p) = (pathArrow P).map (constMap Z) := by
  subst h hp
  exact FusionFieldTheory.Boundary.map_constMap_pathArrow_const hZ p

variable {x₀ x₁ m₀ m₁ y₀ y₁ : HoPoint hZ} (a₀ : x₀ ⟶ m₀) (a₁ : x₁ ⟶ m₁) (b₀ : m₀ ⟶ y₀)
  (b₁ : m₁ ⟶ y₁) (k : y₀ ⟶ y₁) {z : (Z _⦋0⦌) _⦋0⦌}
  (h₀ : intervalVertex 0 ≫ Γ = SSet.const e)
  (h₁ : intervalVertex 1 ≫ Γ = SSet.const ((Z.σ 0).app (op ⦋0⦌) c))
  (hz : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₁ = SSet.const z)
  (hmid : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S₁ =
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₂)
  (hb₀ : arrow b₀ = (pathArrow (lift (𝟙 Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S₂)).map (constMap Z))
  (hb₁ : arrow b₁ = (pathArrow (lift (𝟙 Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S₂)).map (constMap Z))
  (hk : arrow k = (pathArrow (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (𝟙 Δ[1]) ≫ S₂)).map (constMap Z))

include h₀ h₁ hz hmid hb₀ hb₁ hk in
/-- **The edge of a forward outer part**: followed by the shifts at its target it is the shifts at
its source followed by the moving level. -/
theorem comp_eq_of_forwardSquares (f : x₀ ⟶ x₁) (hf : arrow f = HoArrow.ofEdge e)
    (ha₀ : arrow a₀ =
      (pathArrow (Γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap Z))
    (hv : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S₁ =
      Γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (ha₁ : arrow a₁ = (pathArrow (lift (𝟙 Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S₁)).map (constMap Z)) :
    f ≫ a₁ ≫ b₁ = a₀ ≫ b₀ ≫ k := by
  have ex : x₁.point = z := by
    rw [(point_eq_pathEnd ha₁).1, ← pathEnd_corner, hz]
    exact pathEnd_eq_of_comp_eq (SSet.comp_const _ _)
  obtain ⟨v, hv'⟩ := exists_pathMorphism
    (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S₁) (p := x₁) (q := m₀)
    (by rw [← pathEnd_corner, hz, ex]
        exact pathEnd_eq_of_comp_eq (SSet.comp_const _ _))
    (by rw [← pathEnd_corner, hmid, pathEnd_corner, ← (point_eq_pathEnd hb₀).1])
  obtain ⟨M, hM⟩ := exists_pathMorphism
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₂) (p := m₀) (q := m₁)
    (by rw [pathEnd_corner, ← (point_eq_pathEnd hb₀).1])
    (by rw [pathEnd_corner, ← (point_eq_pathEnd hb₁).1])
  have e₁ : v ≫ M = a₁ := (comp_eq_comp_of_pathSquare S₁ v M (𝟙 x₁) a₁ hv' (by rw [hmid]; exact hM)
    (arrow_id_of_const_side hz ex) ha₁).trans (Category.id_comp a₁)
  rw [hv] at hv'
  have e₀ : f ≫ v = a₀ := comp_eq_of_degenerateEnd h₀ h₁ f hf a₀ v ha₀ hv'
  rw [comp_eq_comp_of_pathSquare S₂ b₀ k M b₁ hb₀ hk hM hb₁, ← e₁, ← e₀]
  simp only [Category.assoc]

include h₀ h₁ hz hmid hb₀ hb₁ hk in
/-- **The edge of a reversed outer part**: followed by the shifts at its target and by the moving
level it is the shifts at its source. -/
theorem comp_eq_of_reversedSquares (f : x₁ ⟶ x₀) (hf : arrow f = HoArrow.ofEdge e)
    (ha₁ : arrow a₁ =
      (pathArrow (Γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap Z))
    (hv : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S₁ =
      Γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (ha₀ : arrow a₀ = (pathArrow (lift (𝟙 Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S₁)).map (constMap Z)) :
    f ≫ a₀ ≫ b₀ ≫ k = a₁ ≫ b₁ := by
  have ex : x₀.point = z := by
    rw [(point_eq_pathEnd ha₀).1, ← pathEnd_corner, hz]
    exact pathEnd_eq_of_comp_eq (SSet.comp_const _ _)
  obtain ⟨v, hv'⟩ := exists_pathMorphism
    (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S₁) (p := x₀) (q := m₁)
    (by rw [← pathEnd_corner, hz, ex]
        exact pathEnd_eq_of_comp_eq (SSet.comp_const _ _))
    (by rw [← pathEnd_corner, hmid, pathEnd_corner, ← (point_eq_pathEnd hb₁).1])
  obtain ⟨M, hM⟩ := exists_pathMorphism
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S₂) (p := m₀) (q := m₁)
    (by rw [pathEnd_corner, ← (point_eq_pathEnd hb₀).1])
    (by rw [pathEnd_corner, ← (point_eq_pathEnd hb₁).1])
  have e₁ : a₀ ≫ M = v := (comp_eq_comp_of_pathSquare S₁ a₀ M (𝟙 x₀) v ha₀ (by rw [hmid]; exact hM)
    (arrow_id_of_const_side hz ex) hv').trans (Category.id_comp v)
  rw [hv] at hv'
  have e₀ : f ≫ v = a₁ := comp_eq_of_degenerateEnd h₀ h₁ f hf a₁ v ha₁ hv'
  rw [comp_eq_comp_of_pathSquare S₂ b₀ k M b₁ hb₀ hk hM hb₁, ← e₀, ← e₁]
  simp only [Category.assoc]

end Outer

end HigherCat.HoPoint
