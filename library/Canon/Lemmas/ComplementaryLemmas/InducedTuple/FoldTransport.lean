import Canon.Lemmas.ComplementaryLemmas.InducedTuple.CommAlgebra
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.FunctorSimplices
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge

/-!
# The transports of a tuple of copies of one object

An equivariant tensor product of copies of an object `R` comes with two coCartesian transports of
the tuple `(R, …, R)`: to `R ⊗ ⋯ ⊗ R` and to each copy of `R`.

## Main results

* `ComplementaryLemmas.InducedTuple.isCoCartesianEdge_foldAt`: the transport to `R ⊗ ⋯ ⊗ R` is coCartesian
  as an edge of functors on the classifying space.
* `ComplementaryLemmas.InducedTuple.algebraCone_one`: the projection of the tuple of a commutative algebra
  to the fixed copy.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace ComplementaryLemmas.InducedTuple

section Faces

variable {B X : SSet.{u}}

/-- The end of a family of edges. -/
theorem whiskerLeft_δ_zero_comp (f : B ⊗ Δ[1] ⟶ X) :
    B ◁ stdSimplex.δ 0 ≫ f = fst _ _ ≫ ι₁ ≫ f := by
  rw [stdSimplex.δ_zero_eq_const]
  rfl

/-- The beginning of a family of edges. -/
theorem whiskerLeft_δ_one_comp (f : B ⊗ Δ[1] ⟶ X) :
    B ◁ stdSimplex.δ 1 ≫ f = fst _ _ ≫ ι₀ ≫ f := by
  rw [stdSimplex.δ_one_eq_const]
  rfl

/-- The first vertex of a family of triangles. -/
theorem ι₀_whiskerLeft_δ_one (f : B ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ B ◁ stdSimplex.δ 1 ≫ f = ι₀ ≫ B ◁ stdSimplex.δ 2 ≫ f := by
  have h : (ι₀ : B ⟶ _) ≫ B ◁ stdSimplex.δ 1 = ι₀ ≫ B ◁ stdSimplex.δ 2 := by
    rw [ι₀, lift_whiskerLeft, lift_whiskerLeft, const_comp, const_comp]
    rfl
  rw [← Category.assoc, h, Category.assoc]

/-- The middle vertex of a family of triangles. -/
theorem ι₀_whiskerLeft_δ_zero (f : B ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ B ◁ stdSimplex.δ 0 ≫ f = ι₁ ≫ B ◁ stdSimplex.δ 2 ≫ f := by
  have h : (ι₀ : B ⟶ _) ≫ B ◁ stdSimplex.δ 0 = ι₁ ≫ B ◁ stdSimplex.δ 2 := by
    rw [ι₀, ι₁, lift_whiskerLeft, lift_whiskerLeft, const_comp, const_comp]
    rfl
  rw [← Category.assoc, h, Category.assoc]

/-- The last vertex of a family of triangles. -/
theorem ι₁_whiskerLeft_δ_zero (f : B ⊗ Δ[2] ⟶ X) :
    ι₁ ≫ B ◁ stdSimplex.δ 0 ≫ f = ι₁ ≫ B ◁ stdSimplex.δ 1 ≫ f := by
  have h : (ι₁ : B ⟶ _) ≫ B ◁ stdSimplex.δ 0 = ι₁ ≫ B ◁ stdSimplex.δ 1 := by
    rw [ι₁, lift_whiskerLeft, lift_whiskerLeft, const_comp, const_comp]
    rfl
  rw [← Category.assoc, h, Category.assoc]

end Faces

variable {G : Type u} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {O : SSet.{u}}
  {q : O ⟶ finPointedNerve.{u}} (P : EquivariantTensorProduct q ρ fun _ => 𝟙 (underlyingCategory q))
  (R : (underlyingCategory q) _⦋0⦌) (i : Fin n)

/-- The transport of the tuple of copies of `R` to their tensor product. -/
abbrev foldAt : nerve (SingleObj G) ⊗ Δ[1] ⟶ O :=
  (lift (𝟙 _) (SSet.const R) ▷ Δ[1]) ≫ P.foldTransport

theorem ι₀_foldAt : ι₀ ≫ foldAt P R = lift (𝟙 _) (SSet.const R) ≫ P.tuple := by
  rw [← P.foldTransport_spec.1, ι₀_comp_assoc]
  rfl

theorem ι₁_foldAt :
    ι₁ ≫ foldAt P R = lift (𝟙 _) (SSet.const R) ≫ P.tensor ≫ underlyingι q := by
  rw [← P.foldTransport_spec.2.1, ι₁_comp_assoc]
  rfl

theorem ι₀_foldAt_comp : ι₀ ≫ foldAt P R ≫ q = permNerveMap ρ := by
  rw [← Category.assoc, ι₀_foldAt, Category.assoc, P.tuple_proj, lift_fst_assoc, Category.id_comp]

/-- The objects of the underlying category lie over one point. -/
theorem underlyingι_comp {X : SSet.{u}} (f : X ⟶ underlyingCategory q) :
    f ≫ underlyingι q ≫ q = SSet.const (finStarVertex 1) := by
  rw [pullback.condition, ← Category.assoc, comp_const]

theorem ι₁_foldAt_comp : ι₁ ≫ foldAt P R ≫ q = SSet.const (finStarVertex 1) := by
  rw [← Category.assoc, ι₁_foldAt, Category.assoc, Category.assoc, underlyingι_comp, comp_const]

/-- The transport to the tensor product is coCartesian as an edge of functors. -/
theorem isCoCartesianEdge_foldAt (hq : innerFibrations q) : InfinityCat.IsCoCartesianEdge
    ((ihom (nerve (SingleObj G))).map q) (toSimplex (foldAt P R)) := by
  have hS : Quasicategory finPointedNerve.{u} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  refine InfinityCat.isCoCartesianEdge_ihom_map ⟨hq⟩ _ fun b => ?_
  have h := isCocartesianEdge_iff.1 (P.foldTransport_spec.2.2 (b, R)).2
  have e : lift (SSet.const b) (𝟙 Δ[1]) ≫ lift (𝟙 _) (SSet.const R) ▷ Δ[1] =
      lift (SSet.const (b, R)) (𝟙 _) := by
    rw [lift_whiskerRight, comp_lift, Category.comp_id, comp_const]
    rfl
  rwa [ev_toSimplex, ← yonedaEquiv_lift_const, ← Category.assoc, e]

/-- The projection of the tuple of copies of `R` to one copy. -/
def componentEdge : O _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const R) (𝟙 Δ[1]) ≫ P.componentTransport i)

theorem δ_one_componentEdge : O.δ 1 (componentEdge P R i) =
    (lift (𝟙 _) (SSet.const R) ≫ P.tuple).app _ (baseVertex G) := by
  let s : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine (InfinityCat.δ_one_yonedaEquiv _).trans ?_
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (P.componentTransport_spec i).1 (op ⦋0⦌)) R
  have h₁ := InfinityCat.const_app_zero R s
  refine (congrArg (fun r => (P.componentTransport i).app (op ⦋0⦌) (r, s)) h₁).trans ?_
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun r => (P.componentTransport i).app (op ⦋0⦌) (R, r))
      (InfinityCat.const_app_zero s R).symm
  · have h₂ := InfinityCat.const_app_zero (baseVertex G) R
    have h₃ := InfinityCat.const_app_zero R (baseVertex G)
    exact (congrArg (fun b => P.tuple.app (op ⦋0⦌) (b, R)) h₂).trans
      (congrArg (fun r => P.tuple.app (op ⦋0⦌) (baseVertex G, r)) h₃.symm)

theorem δ_zero_componentEdge : O.δ 0 (componentEdge P R i) = (underlyingι q).app _ R := by
  let s : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  refine (InfinityCat.δ_zero_yonedaEquiv _).trans ?_
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (P.componentTransport_spec i).2.1 (op ⦋0⦌)) R
  have h₁ := InfinityCat.const_app_zero R s
  refine (congrArg (fun r => (P.componentTransport i).app (op ⦋0⦌) (r, s)) h₁).trans ?_
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun r => (P.componentTransport i).app (op ⦋0⦌) (R, r))
      (InfinityCat.const_app_zero s R).symm
  · rw [Category.id_comp]

theorem app_componentEdge :
    q.app _ (componentEdge P R i) = finStarEdge (FinPointed.proj n i) := by
  rw [componentEdge, ← yonedaEquiv_comp, Category.assoc, (P.componentTransport_spec i).2.2.1,
    lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

theorem fromVertices_final :
    (fromVertices ρ i).app _ (finalVertex G) = (finStarVertex 1, baseVertex G) :=
  Prod.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (ComposableArrows.ext₀ rfl)

theorem proj_one : (proj G).app _ (one G) = baseVertex G :=
  ComposableArrows.ext₀ rfl

variable {i} {A : finPointedNerve.{u} ⊗ nerve (SingleObj G) ⟶ O}

/-- The projection of the tuple of a commutative algebra to the copy at the neutral element. -/
theorem algebraCone_one : ((algebraCone ρ i A).app _ (one G)).1 = SSet.yonedaEquiv
    (lift (SSet.yonedaEquiv.symm (finStarEdge (FinPointed.proj n i)))
      (SSet.const (baseVertex G)) ≫ A) := by
  rw [SSet.yonedaEquiv_comp]
  refine (algebraCone_vertex 1).trans (congrArg (A.app _) (Prod.ext ?_ ?_))
  · refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    exact congrArg (fun e : Equiv.Perm (Fin n) => finStarEdge (FinPointed.proj n (e i)))
      (map_one ρ)
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact mul_inv_cancel (1 : G)

end ComplementaryLemmas.InducedTuple
