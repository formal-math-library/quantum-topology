import Canon.Lemmas.CobordismProgram.CalabiYau.CounitMove
import Canon.Lemmas.CobordismProgram.CalabiYau.Endpoints
import Canon.Lemmas.CobordismProgram.CalabiYau.PathIso
import Canon.Lemmas.CobordismProgram.CalabiYau.PathSquare

/-!
# Nondegeneracy is constant on path components

Along an edge of pairs of a theory and a lift the values on a disc and on a cut of its circle,
with the paths between them, move in squares of invertible arrows, and counits move along such
squares.  So a Calabi–Yau object can only be joined to Calabi–Yau objects, and the full simplicial
subset on them is a union of components.

## Main results

* `CobordismProgram.counitClause_iff_of_edge`
* `CobordismProgram.isCounitLift_iff_of_π₀_eq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- A moving path, restricted to a time of the motion, is the path at that time. -/
theorem lift_vertex_uncurry {K Z : SSet.{0}} (f : K ⟶ pathSpace Z) (γ : Δ[1] ⟶ K) (i : Fin 2)
    {x : K _⦋0⦌} (hx : intervalVertex i ≫ γ = SSet.const x) :
    lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        MonoidalClosed.uncurry (γ ≫ f) = pathMap (f.app (op ⦋0⦌) x) := by
  have h : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x) = intervalVertex i ≫ γ ≫ f := by
    rw [SSet.yonedaEquiv_symm_zero, ← Category.assoc, hx, SSet.const_comp]
  have hl : lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        Δ[1] ◁ intervalVertex i =
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
    ext : 1 <;> simp [intervalVertex, SSet.comp_const]
  rw [pathMap, h, ← hl, Category.assoc, ← MonoidalClosed.uncurry_natural_left]

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))
  (hC : IsSymmetricMonoidalComplete C)
  (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
  (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)

/-- The paths of a cut, as a map of the space of pairs. -/
abbrev cutPathFamily :=
  circleLifts.theory E C hC ≫ evalEdge (F := objectsDiagram (oneDimensional E))
    (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) longEdge
    (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)

/-- The paths from the sources of the values on a disc, as a map of the space of pairs. -/
abbrev discPathFamily :=
  circleLifts.family E C hC ≫ evalEdge
    (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow k

/-- The values on a disc, as a map of the space of pairs. -/
abbrev discValueFamily :
    circleLifts E C hC ⟶ (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) _⦋1⦌ :=
  circleLifts.family E C hC ≫ coherentNat.evalAt
    (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k ≫
      (C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op

/-- The values on a cut, as a map of the space of pairs. -/
abbrev cutValueFamily :
    circleLifts E C hC ⟶ (pairLevels (C.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌ :=
  circleLifts.theory E C hC ≫
    symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) (op fun _ => ⦋2⦌) T ≫
      (C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op

variable {E C hC k T}

/-- Along an edge of pairs the clause of nondegeneracy at a cut is kept both ways. -/
theorem counitClause_iff_of_edge (hT : IsCircleCut E k T) (γ : Δ[1] ⟶ circleLifts E C hC)
    {x₀ x₁ : (circleLifts E C hC) _⦋0⦌} (hx₀ : intervalVertex 0 ≫ γ = SSet.const x₀)
    (hx₁ : intervalVertex 1 ≫ γ = SSet.const x₁) :
    (∃ v q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), IsCutDiscValue E C hC x₀ k T v ∧
      q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ)) (cutValue E C hC x₀ T) e) ↔
    ∃ v q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), IsCutDiscValue E C hC x₁ k T v ∧
      q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ)) (cutValue E C hC x₁ T) e := by
  let Y := C.obj (1 : ℕ)
  let S := pairLevels Y _⦋1⦌
  have hS : IsSegalSpace S := isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)
  let R := Y.map (relabelLow ⦋1⦌).op
  let H₁ : Δ[1] ⊗ Δ[1] ⟶ S _⦋0⦌ := MonoidalClosed.uncurry (γ ≫ cutPathFamily E C hC T) ≫ R
  let H₂ : Δ[1] ⊗ Δ[1] ⟶ S _⦋0⦌ := MonoidalClosed.uncurry (γ ≫ discPathFamily E C hC k) ≫ R
  let η : Δ[1] ⟶ S _⦋1⦌ := γ ≫ discValueFamily E C hC k
  let τ : Δ[1] ⟶ (pairLevels Y _⦋2⦌) _⦋0⦌ := γ ≫ cutValueFamily E C hC T
  have hτ₁ : pathSpace.incl Δ[1] 0 ≫ H₁ = τ ≫ ((pairLevels Y).δ 1).app (op ⦋0⦌) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) (pathSpace.comp_ev _ 0).symm).trans
      ?_)
    refine Eq.trans ?_ ((congrArg (γ ≫ ·)
      (congrArg (circleLifts.theory E C hC ≫ ·) (cutPaths_start E C T))).trans
      (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have hη₂ : pathSpace.incl Δ[1] 0 ≫ H₂ =
      η ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) (pathSpace.comp_ev _ 0).symm).trans
      ?_)
    refine Eq.trans ?_ ((congrArg (γ ≫ ·)
      (congrArg (circleLifts.family E C hC ≫ ·) (discPaths_start E C k))).trans
      (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have hend : pathSpace.incl Δ[1] 1 ≫ H₁ = pathSpace.incl Δ[1] 1 ≫ H₂ := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    rw [← pathSpace.comp_ev, ← pathSpace.comp_ev]
    exact congrArg (· ≫ R) ((Category.assoc _ _ _).trans
      ((congrArg (γ ≫ ·) ((Category.assoc _ _ _).trans ((paths_end E C hC k T hT.1).trans
        (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _).symm))
  have hη : ∀ {i : Fin 2} {x}, intervalVertex i ≫ γ = SSet.const x → intervalVertex i ≫ η =
      SSet.const ((discValueFamily E C hC k).app (op ⦋0⦌) x) := fun h => by
    rw [← Category.assoc, h, SSet.const_comp]
  have hτ : ∀ {i : Fin 2} {x}, intervalVertex i ≫ γ = SSet.const x →
      SSet.yonedaEquiv (intervalVertex i ≫ τ) = cutValue E C hC x T := fun h => by
    rw [← Category.assoc, h, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  -- the four squares
  obtain ⟨w, hw, hw'⟩ := exists_isComposite_square H₁
  obtain ⟨z, hz, hz'⟩ := exists_isComposite_square H₂
  obtain ⟨y, hy, hy'⟩ := exists_isComposite_moving η (hη hx₀) (hη hx₁)
  rw [hend] at hw
  rw [← hη₂] at hy'
  rw [hτ₁, ← map_pathHoArrow_eq] at hw'
  let J₁ : Fin 2 → HoArrow S := fun i => pathHoArrow S
    (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H₁)
  let J₂ : Fin 2 → HoArrow S := fun i => pathHoArrow S
    (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H₂)
  obtain ⟨u₀, hu₀, -⟩ := existsUnique_isComposite_left hS (f := J₂ 0) (w := J₁ 0)
    (pathHoArrow_isIso S _) (hz.endpoints.1.trans hw.endpoints.1.symm)
  obtain ⟨u₁, hu₁, -⟩ := existsUnique_isComposite_left hS (f := J₂ 1) (w := J₁ 1)
    (pathHoArrow_isIso S _) (hz'.endpoints.2.2.symm.trans (hz.endpoints.2.2.trans
      (hw.endpoints.2.2.symm.trans hw'.endpoints.2.2)))
  obtain ⟨v₀, hv₀⟩ := exists_isComposite_of_segal hS (u := u₀)
    (v := HoArrow.ofEdge ((discValueFamily E C hC k).app (op ⦋0⦌) x₀))
    (hu₀.endpoints.1.trans (hz.endpoints.2.1.symm.trans (hz'.endpoints.2.1.trans
      (hy'.endpoints.2.1.symm.trans hy.endpoints.2.1))))
  obtain ⟨v₁, hv₁⟩ := exists_isComposite_of_segal hS (u := u₁)
    (v := HoArrow.ofEdge ((discValueFamily E C hC k).app (op ⦋0⦌) x₁))
    (hu₁.endpoints.1.trans (hz'.endpoints.1.symm.trans hy'.endpoints.1))
  obtain ⟨p, hp, hp'⟩ := exists_square_of_factor hS (pathHoArrow_isIso S _) hu₀ hu₁ hw hw' hz hz'
  obtain ⟨o, ho, ho'⟩ := exists_square_of_paste hS hv₀ hv₁ hp hp' hy hy'
  -- at each end the clause only asks about the one composite
  have clause : ∀ (i : Fin 2) (x : (circleLifts E C hC) _⦋0⦌) (u v : HoArrow S),
      intervalVertex i ≫ γ = SSet.const x → HoArrow.IsComposite u (J₂ i) (J₁ i) →
      HoArrow.IsComposite u (HoArrow.ofEdge ((discValueFamily E C hC k).app (op ⦋0⦌) x)) v →
      ((∃ v q e : HoArrow S, IsCutDiscValue E C hC x k T v ∧ q.IsIso ∧
          HoArrow.IsComposite v q e ∧
          IsCounitArrow Y (hC.2 (1 : ℕ)) (cutValue E C hC x T) e) ↔
        ∃ q e : HoArrow S, q.IsIso ∧ HoArrow.IsComposite v q e ∧
          IsCounitArrow Y (hC.2 (1 : ℕ)) (SSet.yonedaEquiv (intervalVertex i ≫ τ)) e) := by
    intro i x u v hx hu hv
    have e₁ : J₁ i = pathHoArrow S
        (pathMap ((cutPathFamily E C hC T).app (op ⦋0⦌) x) ≫ R) :=
      congrArg (pathHoArrow S) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ R) (lift_vertex_uncurry (cutPathFamily E C hC T) γ i hx)))
    have e₂ : J₂ i = pathHoArrow S
        (pathMap ((discPathFamily E C hC k).app (op ⦋0⦌) x) ≫ R) :=
      congrArg (pathHoArrow S) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ R) (lift_vertex_uncurry (discPathFamily E C hC k) γ i hx)))
    rw [hτ hx]
    constructor
    · rintro ⟨v', q, e, ⟨-, u', h₁, h₂⟩, hq, hvq, he⟩
      have hu' : HoArrow.IsComposite u' (J₂ i) (J₁ i) := by
        rw [e₁, e₂]
        exact h₁
      obtain rfl := isComposite_left_unique hS (pathHoArrow_isIso S _) hu' hu
      obtain rfl := isComposite_unique_of_segal hS h₂ hv
      exact ⟨q, e, hq, hvq, he⟩
    · rintro ⟨q, e, hq, hvq, he⟩
      rw [e₁, e₂] at hu
      exact ⟨v, q, e, ⟨hT, u, hu, hv⟩, hq, hvq, he⟩
  rw [clause 0 x₀ u₀ v₀ hx₀ hu₀ hv₀, clause 1 x₁ u₁ v₁ hx₁ hu₁ hv₁]
  exact exists_identification_iff_of_square (hC.2 (1 : ℕ))
    (pathHoArrow_isIso (pairLevels Y _⦋2⦌) τ) (pathHoArrow_isIso S _) ho ho'

variable (E C hC) in
/-- Nondegeneracy of a lift depends only on its path component. -/
theorem isCounitLift_iff_of_π₀_eq {x y : (circleLifts E C hC) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    IsCounitLift E C hC x ↔ IsCounitLift E C hC y := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨ε⟩ := hab
    exact forall₂_congr fun k T => imp_congr_right fun hT =>
      counitClause_iff_of_edge hT (SSet.yonedaEquiv.symm ε.edge)
        (intervalVertex_zero_comp_edge ε) (intervalVertex_one_comp_edge ε)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end CobordismProgram
