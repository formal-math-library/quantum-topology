/-
The edges along a leg of the span, for simplicial sets of any size.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.Shape
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Edge

/-!
# The edges along a leg of the span over a large simplicial set

For a section over the product of a simplicial set of any size with a span, which is fixed at the
ends and has colimit cocones in the middle, the edge along a leg at a vertex is an equivalence
when the section at that end has a colimit cocone at the vertex.

## Main definitions

* `Canon.RelativeExtension.Span.legEdge`, `Canon.RelativeExtension.Span.toLegSlice`

## Main results

* `Canon.RelativeExtension.Span.isEquivalenceEdge_legEdge`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst)
open SSet.overVertex (collapseMap)

universe u

namespace Canon.RelativeExtension.Span

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  (P : X _⦋0⦌ → Prop) (x : X _⦋0⦌) {b : WalkingSpan}
  (j : WalkingSpan.zero ⟶ b)

/-- A leg as an edge of the span. -/
abbrev legChain : (nerve WalkingSpan) _⦋1⦌ :=
  ComposableArrows.mk₁ j

/-- The right part of a join collapsed to a point. -/
abbrev collapseRight (a : SimplexCategory) : joinObj 1 a ⟶ joinObj 0 a :=
  rightMap (k := 1) (n := 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) a

/-- The edge along a leg at a vertex. -/
def legEdge : (X ⊗ upSpan.{u}) _⦋1⦌ :=
  (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, ⟨legChain j⟩)

/-- An end of the edge along a leg. -/
abbrev legEnd (v : Fin 2) : (X ⊗ upSpan.{u}) _⦋0⦌ :=
  (X ⊗ upSpan.{u}).map (vertexMap v).op (legEdge x j)

theorem legEnd_fst (v : Fin 2) : (legEnd x j v).1 = x := by
  show X.map (vertexMap v).op (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = x
  rw [map_op_map_op, Subsingleton.elim (vertexMap v ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _),
    op_id, Functor.map_id_apply]

theorem legEnd_zero : (legEnd x j 0).2.down.obj 0 = WalkingSpan.zero :=
  rfl

/-- The slice over a vertex in that over the edge along a leg at it, the right part collapsed. -/
def toLegSlice :
    (slice P x : SSet.{u}) ⟶
      overSimplex (IsFixed P) (legEdge x j) where
  app a := ↾fun σ ↦ ⟨(X.map (collapseRight a.unop).op σ.1.1,
      ⟨(nerve WalkingSpan).map (toRightHom a.unop.len 1).op (legChain j)⟩), by
    refine ⟨Prod.ext ?_ (ULift.ext _ _ ?_), fun i ↦ Or.inl ?_⟩
    · show X.map (rightIncl 1 a.unop).op (X.map (collapseRight a.unop).op σ.1.1) =
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
      rw [map_op_map_op, rightIncl_rightMap, ← map_op_map_op, rightIncl_zero_eq_const]
      exact congrArg (X.map _) σ.1.2
    · show (nerve WalkingSpan).map (rightIncl 1 a.unop).op
        ((nerve WalkingSpan).map (toRightHom a.unop.len 1).op (legChain j)) = legChain j
      rw [map_op_map_op]
      rw [show rightIncl 1 a.unop ≫ toRightHom a.unop.len 1 = 𝟙 _ from
        hom_ext fun i ↦ Fin.ext (show a.unop.len + 1 + (i : ℕ) - (a.unop.len + 1) = i by omega),
        op_id, Functor.map_id_apply]
    · refine (congrArg P ?_).mp (forget_mem P σ i)
      show X.map (vertexMap i).op (X.map (SSet.overVertex.initialFace a.unop).op σ.1.1) =
        X.map (vertexMap (left (n := 1) i)).op (X.map _ σ.1.1)
      rw [map_vertexMap, map_vertexMap]
      exact congrArg (fun z ↦ X.map (vertexMap z).op σ.1.1)
        (show (left (n := 0) i : Fin (a.unop.len + 0 + 1 + 1)) =
          rightFun (a := a.unop) (k := 1) (n := 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
            (left (n := 1) i) from (rightFun_left _ i).symm)⟩
  naturality a b g := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (Prod.ext (by
      show X.map (collapseRight b.unop).op (X.map (SSet.overVertex.extendLast g.unop).op
          σ.1.1) = X.map (joinMap 1 g.unop).op (X.map (collapseRight a.unop).op σ.1.1)
      rw [map_op_map_op, map_op_map_op, ← rightMap_joinMap, joinMap_zero_eq_extendLast])
      (ULift.ext _ _ (by
      show (nerve WalkingSpan).map (toRightHom b.unop.len 1).op (legChain j) =
        (nerve WalkingSpan).map (joinMap 1 g.unop).op
          ((nerve WalkingSpan).map (toRightHom a.unop.len 1).op (legChain j))
      rw [map_op_map_op]
      refine congrArg (fun φ : joinObj 1 b.unop ⟶ ⦋1⦌ ↦
        (nerve WalkingSpan).map φ.op (legChain j)) (hom_ext fun z ↦ Fin.ext ?_)
      show (z : ℕ) - (b.unop.len + 1) = (joinFun g.unop z : ℕ) - (a.unop.len + 1)
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := b.unop.len) (n := 1) z
      · rw [joinFun_left]
        show (i : ℕ) - (b.unop.len + 1) = (g.unop.toOrderHom i : ℕ) - (a.unop.len + 1)
        omega
      · rw [joinFun_right]
        show b.unop.len + 1 + (i : ℕ) - (b.unop.len + 1) =
          a.unop.len + 1 + (i : ℕ) - (a.unop.len + 1)
        omega)))

/-- At either end the collapsed simplex has the given component. -/
theorem toLegSlice_fst (v : Fin 2) {a : SimplexCategoryᵒᵖ}
    (σ : (slice P x : SSet.{u}).obj a) :
    ((toLegSlice P x j ≫ toSlice _ (legEdge x j) v).app a σ).1.1.1 = σ.1.1 := by
  show X.map (rightMap (vertexMap v) a.unop).op (X.map _ σ.1.1) = σ.1.1
  rw [map_op_map_op, show rightMap (vertexMap v) a.unop ≫
      collapseRight a.unop = 𝟙 _ from hom_ext fun z ↦ by
    show rightFun (a := a.unop) (k := 1) (n := 0) _ (rightFun (vertexMap v) z) = z
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.unop.len) (n := 0) z
    · rw [rightFun_left, rightFun_left]
    · rw [rightFun_right, rightFun_right]
      exact congrArg right (Subsingleton.elim (α := Fin 1) _ _),
    op_id, Functor.map_id_apply]

/-- Maps of slices keeping the simplices are isomorphisms. -/
theorem isIso_of_eq_fst {y y' : X _⦋0⦌} (h : y = y')
    (θ : (slice P y : SSet.{u}) ⟶ slice P y')
    (hθ : ∀ a (σ : (slice P y : SSet.{u}).obj a), (θ.app a σ).1.1 = σ.1.1) :
    IsIso θ := by
  subst h
  rw [show θ = 𝟙 _ from SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (Subtype.ext (hθ a σ))]
  infer_instance

instance isIso_toLegSlice_zero :
    IsIso (toLegSlice P x j ≫ toSlice _ (legEdge x j) 0) := by
  have := isIso_toFirst P (legEnd_zero x j)
  have : IsIso ((toLegSlice P x j ≫ toSlice _ (legEdge x j) 0) ≫
      toFirst P (legEnd_zero.{u} x j)) :=
    isIso_of_eq_fst P (legEnd_fst x j 0).symm _
      fun _ σ ↦ toLegSlice_fst P x j 0 σ
  exact IsIso.of_isIso_comp_right _ (toFirst P (legEnd_zero.{u} x j))

variable {P} {x} {j}

/-- The edge along a leg goes to an equivalence when, in the middle, the section has colimit
cocones and, at the end, where it agrees with another one, that one has. -/
theorem isEquivalenceEdge_legEdge [∀ i, SSet.Quasicategory (F.obj i)]
    (Ψ : PartialSection (fst X upSpan.{u} ≫ p) F fun {_} _ ↦ True)
    (Φ : PartialSection p F fun {_} _ ↦ True) (hb : b ≠ WalkingSpan.zero)
    (hval : ∀ {c : I} {m : SimplexCategoryᵒᵖ}
      (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
      under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o
        (IsFixed P)).obj m →
      (lastPlace (under y) = b ∨ lastPlace (under y) = WalkingSpan.zero) →
        Ψ.val c y trivial = (Φ.pullTotal (fst _ _)).val c y trivial)
    (hcol₀ : ∀ (c : I) (h : vertexObj _ (legEnd x j 0) ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := IsFixed P) Ψ (legEnd x j 0) h)
        (vertexValue _ Ψ (legEnd x j 0) h))
    (hcol₁ : SSet.IsColimitCylinder
      (sliceCocone p (P := P) Φ x (𝟙 _))
      (vertexValue p Φ x (𝟙 _))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Ψ.val _ (mk _ (m := op ⦋1⦌)
      (legEdge x j) (𝟙 _)) trivial)) := by
  let e := legEdge x j
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, restrictHom (fst X upSpan.{u} ≫ p)
      (vertexMap (1 : Fin 2)).op e = eqToHom h₁ :=
    exists_restrictHom_eq_eqToHom _ _ e rfl
  let h : (baseChain (fst X upSpan.{u} ≫ p) e).obj (Fin.last 1) ⟶
      vertexObj p (legEnd x j 1).1 := eqToHom h₁.symm
  suffices hh : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (Ψ.val _ (mk _ (m := op ⦋1⦌) e h) trivial)) by
    have e' : Ψ.val _ (mk _ (m := op ⦋1⦌) e h) trivial =
        (F.map h).app _ (Ψ.val _ (mk _ (m := op ⦋1⦌) e (𝟙 _)) trivial) :=
      (Ψ.val_congr ((congrArg (mk _ e) (Category.id_comp h).symm).trans
        (overMap_mk h e _).symm) _ trivial).trans (Ψ.val_push h _ trivial)
    rw [e'] at hh
    have key : ∀ {a c : I} (g : a = c) (w : (F.obj a) _⦋1⦌),
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (eqToHom g)).app _ w)) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w) := by
      rintro a _ rfl w hw
      rwa [eqToHom_refl, F.map_id] at hw
    exact key h₁.symm _ hh
  refine isEquivalenceEdge_val (IsFixed P) Ψ e h (toLegSlice P x j) ?_ ?_
  · exact isColimitCylinder_precomp_of_isIso _ (hcol₀ _ _)
  · let x₁ : X _⦋0⦌ := (legEnd x j 1).1
    have hid : restrictHom (fst X upSpan.{u} ≫ p)
        (vertexMap (1 : Fin 2)).op e ≫ h = 𝟙 _ :=
      (congrArg (· ≫ h) hh₁).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    have hx : x = x₁ :=
      (legEnd_fst x j 1).symm
    have hd : ∀ (y : X _⦋0⦌), x = y →
        ∃ θ : (slice P x : SSet.{u}) ⟶ slice P y,
          IsIso θ ∧ (∀ a σ, (θ.app a σ).1.1 = σ.1.1) ∧
          SSet.IsColimitCylinder (sliceCocone p (P := P) Φ y (𝟙 _))
            (vertexValue p Φ y (𝟙 _)) := by
      rintro _ rfl
      exact ⟨𝟙 _, inferInstance, fun _ _ ↦ rfl, hcol₁⟩
    obtain ⟨θ, hθ, hθσ, hΦ⟩ := hd x₁ hx
    have hb' : ∀ {m : SimplexCategoryᵒᵖ} (z : (nerve WalkingSpan).obj m),
        (∃ f : m.unop ⟶ ⦋1⦌, z = (nerve WalkingSpan).map f.op (legChain j)) →
          ∀ i, z.obj i = b ∨ z.obj i = WalkingSpan.zero := by
      rintro m _ ⟨f, rfl⟩ i
      rcases Fin.exists_fin_two.1 ⟨f.toOrderHom i, rfl⟩ with hi | hi
      · exact Or.inr (congrArg (legChain j).obj hi)
      · exact Or.inl (congrArg (legChain j).obj hi)
    have hv : vertexValue _ Ψ (legEnd x j 1) (𝟙 _) = vertexValue p Φ x₁ (𝟙 _) := by
      refine hval _ (fun i ↦ Or.inr ?_) (Or.inl rfl)
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hb
    rw [hid]
    refine (congrArg₂ SSet.IsColimitCylinder (sliceCocone_pull (f := fst X upSpan.{u})
      (r := p) (Q := P) (x := legEnd x j 1) _
      (toLegSlice P x j ≫ toSlice _ (legEdge x j) 1) θ
      (fun m σ ↦ (toLegSlice_fst P x j 1 σ).trans (hθσ m σ).symm) Ψ Φ fun m q ↦ ?_) hv).mpr ?_
    swap
    · exact isColimitCylinder_precomp_of_isIso θ hΦ
    · let rM : joinObj 0 m.unop ⟶ joinObj 1 m.unop :=
        rightMap (vertexMap (1 : Fin 2)) m.unop
      let cM : m.unop ⟶ joinObj 0 m.unop := collapseMap m.unop (SSet.stdSimplex.objEquiv q.2)
      have hzz : ((nerve WalkingSpan).map cM.op ((nerve WalkingSpan).map rM.op
          ((nerve WalkingSpan).map (toRightHom m.unop.len 1).op (legChain j))) :
            (nerve WalkingSpan).obj m) =
          (nerve WalkingSpan).map (cM ≫ rM ≫ toRightHom m.unop.len 1).op (legChain j) := by
        rw [map_op_map_op, map_op_map_op, Category.assoc]
      have hz := hb' (m := m) _ ⟨cM ≫ rM ≫ toRightHom m.unop.len 1, hzz⟩
      refine hval _ (fun i ↦ ?_) (hz _)
      by_cases hi : (SSet.stdSimplex.objEquiv q.2).toOrderHom i = 0
      · refine (congrArg (IsFixed P) ?_).mpr
          (forget_mem _ ((toLegSlice P x j ≫ toSlice _ (legEdge x j) 1).app m q.1) i)
        refine (map_vertexMap _ _ _).trans (Eq.trans ?_ (map_vertexMap _ _ _).symm)
        exact congrArg (fun z ↦ (X ⊗ upSpan.{u}).map
          (vertexMap z).op _) (if_pos hi)
      · refine Or.inr ?_
        show ((toLegSlice P x j ≫ toSlice _ (legEdge x j) 1).app m q.1).1.1.2.down.obj
          ((collapseMap m.unop (SSet.stdSimplex.objEquiv q.2)).toOrderHom i) ≠ WalkingSpan.zero
        rw [show (collapseMap m.unop (SSet.stdSimplex.objEquiv q.2)).toOrderHom i =
          Fin.last _ from if_neg hi]
        refine fun h₀ ↦ hb (Eq.trans ?_ h₀)
        exact (congrArg (legChain j).obj (Fin.ext (by
          show (rightFun (a := m.unop) (k := 0) (n := 1) (vertexMap (1 : Fin 2))
            (Fin.last (m.unop.len + 1)) : ℕ) - (m.unop.len + 1) = 1
          rw [show (Fin.last (m.unop.len + 1) : Fin (m.unop.len + 0 + 1 + 1)) =
            right (m := m.unop.len) (n := 0) 0 from Fin.ext rfl, rightFun_right]
          show m.unop.len + 1 + 1 - (m.unop.len + 1) = 1
          omega) : (_ : Fin 2) = 1)).symm

end Canon.RelativeExtension.Span
