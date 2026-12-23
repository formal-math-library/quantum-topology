/-
Right adjoints among edges, read off from squares of the plane.
-/
import Canon.CobordismGeneral.Values.Proofs.CapGood.Counit
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Adjoints
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CapAdjoint

/-!
# The right side over a unit

In three directions an edge of the last two over an edge of the first is a square of the plane.
Edges with squares joined by a path that keeps the first and the last side are isomorphic
1-morphisms. When the square of an edge carries a unit, that of any right adjoint of it carries a
counit over the same triangle. So which edge back is the right adjoint is decided by the classes
of the counit squares over that triangle.

## Main results

* `FusionFieldTheory.Extension.nonempty_iso_valueArr_of_squarePath`: classes of squares decide.
* `FusionFieldTheory.Extension.nonempty_adjunction_of_counit`: the right side over a unit.
* `FusionFieldTheory.Extension.exists_rightEdge_of_counit`: the right sides of universal caps over
  a unit.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
  CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 3}

/-- The end of an edge over an edge is the last long side of its square of the plane. -/
theorem planeEdge_comp_end :
    Z.map (eqToHom planeEdgeIndex) ≫
        (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      vertexApp (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) ≫
        Z.map (eqToHom planePointIndex) := by
  refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · simp
  · fin_cases i <;> simp <;> rfl

variable {hZs : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z))}

/-- **Edges with joined squares are isomorphic.** Edges with the same ends whose squares of the
plane are joined by a path constant on the first and the last side give isomorphic 1-morphisms. -/
theorem nonempty_iso_valueArr_of_squarePath (hF : Canon.IsInjectivelyFibrant Z)
    {e e' : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
    {x y : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 0}
    (hx : startOf e = x) (hy : endOf e = y) (hx' : startOf e' = x) (hy' : endOf e' = y)
    (R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌)
    (h₀ : intervalVertex 0 ≫ R = SSet.const (planeEdge e))
    (h₁ : intervalVertex 1 ≫ R = SSet.const (planeEdge e'))
    (hs : R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) x))
    (ht : R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) y)) :
    Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) e hx hy ≅
      valueArr (edgeRows hZs) (edgeColumns hZs) e' hx' hy') := by
  let H := diagramCells (fixIndex (.mk 1) 2 ⋙ Z)
  have := fibration_squareColumns_objects (isInjectivelyFibrant_fixIndex hF (.mk 1))
  let S : (Δ[1] : SSet.{0}) ⟶ (H _⦋1⦌) _⦋0⦌ := R ≫ Z.map (eqToHom planeEdgeIndex.symm)
  have hS : S ≫ Z.map (eqToHom planeEdgeIndex) = R :=
    (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) ((Z.map_comp _ _).symm.trans
      ((congrArg Z.map ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
        (Z.map_id _)))).trans (Category.comp_id R))
  have hv : ∀ (i : Fin 2) (v : levelPoint H 1), intervalVertex i ≫ R = SSet.const (planeEdge v) →
      intervalVertex i ≫ S = SSet.const v := fun i v hi ↦ by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans ?_)
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    have h : Z.map (eqToHom planeEdgeIndex) ≫ Z.map (eqToHom planeEdgeIndex.symm) = 𝟙 _ :=
      (Z.map_comp _ _).symm.trans ((congrArg Z.map ((eqToHom_trans _ _).trans
        (eqToHom_refl _ rfl))).trans (Z.map_id _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v
  have hend : ∀ (i : Fin 2) (w : levelPoint H 0),
      R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
        SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) w) →
      S ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) i = SSet.const w := fun i w hi ↦ by
    refine (cancel_mono (Z.map (eqToHom planePointIndex))).1 (Eq.trans ?_
      (SSet.const_comp _ _).symm)
    refine Eq.trans ((Category.assoc _ _ _).trans ?_) hi
    refine Eq.trans ?_ (congrArg (· ≫ _) hS)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    match i with
    | (0 : Fin 2) => exact congrArg (S ≫ ·) planeEdge_comp_start.symm
    | (1 : Fin 2) => exact congrArg (S ≫ ·) planeEdge_comp_end.symm
  let γ : SSet.Edge e e' := SSet.Edge.mk (SSet.yonedaEquiv S)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      show SSet.const _ ≫ S = _ from hv 0 e h₀, SSet.yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      show SSet.const _ ≫ S = _ from hv 1 e' h₁, SSet.yonedaEquiv_const])
  refine (edgeClass_eq_iff (edgeRows hZs) (edgeColumns hZs)
    (isCompleteSegalSpace_cells_row hZs (1 : ℕ))).1 (HoPoint.arrow_injective ?_)
  rw [arrow_edgeClass_valueArr, arrow_edgeClass_valueArr]
  have : Fibration (CobordismGeneral.Algebras.arrowEndsMap (zeroColumn H)) :=
    fibration_arrowEndsMap_zeroColumn inferInstance
  have hγ : ∀ (i : Fin 2) (w : levelPoint H 0), S ≫ vertexApp H (op ⦋1⦌) (op ⦋0⦌) i = SSet.const w →
      ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋1⦌) γ.edge =
        ((zeroColumn H) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w := fun i w hi ↦
    (SSet.yonedaEquiv_comp S _).symm.trans ((congrArg SSet.yonedaEquiv hi).trans rfl)
  refine CobordismGeneral.Algebras.ofEdge_eq_ofEdge_iff.2 ⟨γ, ?_, ?_⟩
  · exact hγ 0 _ ((hend 0 x hs).trans (congrArg SSet.const
      (((edgeSource_zeroColumn e).1.trans hx).symm)))
  · exact hγ 1 _ ((hend 1 y ht).trans (congrArg SSet.const
      (((edgeSource_zeroColumn e).2.trans hy).symm)))

variable {hZp : IsSymmetricMonoidalComplete
    (Functor.curry.obj (CobordismGeneral.Slices.appendLast 2 ⋙ Z))}

/-- **The right side over a unit.** Let the square of `d` carry a unit over a triangle. An edge
`d'` back is right adjoint to `d` as soon as the square of every right adjoint of `d` with a square
carrying a counit over the triangle is joined to that of `d'` relative to the first and last
side. -/
theorem nonempty_adjunction_of_counit (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hadj : ∀ (x y : Objects (diagramTriple Z))
      {a b : FibreBicat (isTripleSegal_diagramTriple hZ) (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    {d d' : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
    {x y : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 0}
    (hdx : startOf d = x) (hdy : endOf d = y) (hy' : startOf d' = y) (hx' : endOf d' = x)
    {z : levelPoint (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z)) 2}
    (hU : IsUnitSquare (edgeRows hZp) (edgeColumns hZp) (planeEdge d) z)
    (huniq : ∀ (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1) (hey : startOf e = y)
        (hex : endOf e = x),
      IsCounitSquare (edgeRows hZp) (edgeColumns hZp) (planeEdge e) z →
      Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) d hdx hdy ⊣
        valueArr (edgeRows hZs) (edgeColumns hZs) e hey hex) →
      ∃ R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌,
        intervalVertex 0 ≫ R = SSet.const (planeEdge e) ∧
        intervalVertex 1 ≫ R = SSet.const (planeEdge d') ∧
        R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
          SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) y) ∧
        R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) x)) :
    Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) d hdx hdy ⊣
      valueArr (edgeRows hZs) (edgeColumns hZs) d' hy' hx') := by
  obtain ⟨o, u, e, hes, het, hu, hV, ⟨adj⟩⟩ := exists_counit_planeEdge (hZp := hZp) hF hZ hadj hU
  obtain ⟨hs, ht, hs', ht', ⟨adj₁⟩⟩ := nonempty_adjunction_forgetEdge (hZs := hZs) hZ u e hes het
    adj (planeEdge_injective hu) rfl
  obtain rfl := hdx.symm.trans hs
  obtain rfl := hdy.symm.trans ht
  obtain ⟨R, h₀, h₁, hR, hR'⟩ := huniq _ hs' ht' hV ⟨adj₁⟩
  obtain ⟨i⟩ := nonempty_iso_valueArr_of_squarePath (hZs := hZs) hF hs' ht' hy' hx' R h₀ h₁ hR hR'
  exact ⟨adj₁.ofIsoRight i⟩

/-- The plane of three directions of a model is complete. -/
theorem isSymmetricMonoidalComplete_plane_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (Functor.curry.obj
      (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙ Local.model C)) :=
  isSymmetricMonoidalComplete_curry_appendLast (isSymmetricMonoidalComplete_curry_lastThree
    (Local.isSymmetricMonoidalComplete_curry_model hC))

open CobordismGeneral.Slices (forgetLast slicedType) in
open CobordismGeneral.Generation (cubeIndex cubeCorner) in
open CobordismLow.Local (part pairCorner boundary) in
open CobordismLow.Opens (fieldBord) in
open Canon (mapSpace) in
/-- **The right sides of caps over a unit.** If the square of the lower edge of a theory of sliced
bordisms carries a unit, every counit square over the same triangle of a right adjoint of it is
joined to that of an edge with the opposite ends to which the upper edge is joined fixing its
start, and the loops at the last side are connected, then every universal cap over the lower half
has the right side of the theory. -/
theorem exists_rightEdge_of_counit {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌)
    {x y : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 0}
    (hdx : startOf (lowerEdge r) = x) (hdy : endOf (lowerEdge r) = y)
    {d : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 1}
    (hy' : startOf d = y) (hx' : endOf d = x)
    (S : (Δ[1] : SSet.{0}) ⟶
      (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C) _⦋1⦌) _⦋0⦌)
    (hS₀ : intervalVertex 0 ≫ S = SSet.const (upperEdge r))
    (hS₁ : intervalVertex 1 ≫ S = SSet.const d)
    (hS : S ≫ vertexApp _ (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const y)
    {z : levelPoint (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙
      Local.model C)) 2}
    (hU : IsUnitSquare
      (edgeRows (isSymmetricMonoidalComplete_plane_model hC))
      (edgeColumns (isSymmetricMonoidalComplete_plane_model hC))
      (planeEdge (lowerEdge r)) z)
    (huniq : ∀ (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙
          Local.model C)) 1) (hey : startOf e = y) (hex : endOf e = x),
      IsCounitSquare
          (edgeRows (isSymmetricMonoidalComplete_plane_model hC))
          (edgeColumns (isSymmetricMonoidalComplete_plane_model hC))
          (planeEdge e) z →
      Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hC))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hC)) (lowerEdge r) hdx hdy ⊣
        valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hC))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hC)) e hey hex) →
      ∃ R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙
          lastThree 0 ⋙ Local.model C) _⦋1⦌) _⦋1⦌,
        intervalVertex 0 ≫ R = SSet.const (planeEdge e) ∧
        intervalVertex 1 ≫ R = SSet.const (planeEdge d) ∧
        R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙
            Local.model C) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
          SSet.const (((lastThree 0 ⋙ Local.model C).map (eqToHom planePointIndex)).app
            (op ⦋0⦌) y) ∧
        R ≫ (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ lastThree 0 ⋙
            Local.model C) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          SSet.const (((lastThree 0 ⋙ Local.model C).map (eqToHom planePointIndex)).app
            (op ⦋0⦌) x))
    (hloops : FusionFieldTheory.Converse.LoopsConnected _ (fibrePoint
      (squareColumns (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Local.model C))
        (op ⦋0⦌))
      (((diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Local.model C) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (planeEdge (upperEdge r)))))
    (b : (mapSpace (part (cubeCorner 1)).toDiagram (Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner 1)).toDiagram) hC
      (cubeAll pairCorner 1))
    (hl : (mapSpace.precomp (sidesLeft 0 ≫ sidesCap 0) (Local.model C)).app (op ⦋0⦌) b =
      (mapSpace.precomp (sidesLeft 0 ≫ shearedSides 0) (Local.model C)).app (op ⦋0⦌) r) :
    ∃ γ : SSet.Edge ((mapSpace.precomp (rightCap 0) (Local.model C)).app (op ⦋0⦌) b)
        ((mapSpace.precomp (rightSliced 0) (Local.model C)).app (op ⦋0⦌) r),
      (sideRestriction C (part (boundary 1 (cubeIndex (0 + 2)))).ι).app (op ⦋1⦌) γ.edge =
        (mapSpace (forgetLast (0 + 2) ⋙ (part (boundary 1 (cubeIndex (0 + 2)))).toDiagram)
          (Local.model C)).σ 0 ((sideRestriction C (part (boundary 1 (cubeIndex (0 + 2)))).ι).app
            (op ⦋0⦌) ((mapSpace.precomp (rightCap 0) (Local.model C)).app (op ⦋0⦌) b)) := by
  have hF : Canon.IsInjectivelyFibrant (lastThree 0 ⋙ Local.model C) :=
    Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  obtain ⟨adj⟩ := nonempty_adjunction_of_counit
    (hZs := isSymmetricMonoidalComplete_edge_model hC)
    (hZp := isSymmetricMonoidalComplete_plane_model hC) hF
    (isSymmetricMonoidalComplete_curry_lastThree
      (Local.isSymmetricMonoidalComplete_curry_model hC))
    (fun _ _ _ _ A ↦ CobordismGeneral.Exchange.exists_rightAdjoint_edgeFibre hC hD.2
      (hW := isTripleSegal_diagramTriple (isSymmetricMonoidalComplete_curry_lastThree
        (Local.isSymmetricMonoidalComplete_curry_model hC))) A)
    hdx hdy hy' hx' hU huniq
  exact exists_rightEdge_of_adjunction hC r hdx hdy hy' hx' S hS₀ hS₁ hS adj hloops b hb hl

end FusionFieldTheory.Extension
