import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramTensor
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsSkeleta
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Cofibration

/-!
# The simplicial algebra of a diagram of polynomial algebras is cofibrant

Families of points lift along underlying trivial fibrations skeleton by skeleton, since at a
nondegenerate simplex a point is the same as simplices with prescribed boundaries, one for each
variable.

## Main results

* `DerivedGeometry.SimplicialAlgebra.isCofibrant_diagramAlgebra`.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {E B : SimplicialObject (CommAlgCat.{u} k)}

namespace PointsFamilyOn

/-- An operator with a missed value takes a simplex of dimension `N` into the skeleton below. -/
theorem map_mem_skeleton_of_not_surjective {N : ℕ} (x : K _⦋N⦌) {n : SimplexCategoryᵒᵖ}
    (θ : op ⦋N⦌ ⟶ n) (hθ : ¬Function.Surjective θ.unop.toOrderHom) :
    K.map θ x ∈ (K.skeleton N).obj n := by
  induction n using Opposite.rec with
  | op n =>
  induction n using SimplexCategory.rec with
  | _ n =>
  cases N with
  | zero => exact absurd (fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hθ
  | succ M =>
    obtain ⟨j, φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ.unop hθ
    have e : θ = (SimplexCategory.δ j).op ≫ φ.op :=
      Quiver.Hom.unop_inj (hφ.trans unop_comp.symm)
    rw [e, Functor.map_comp_apply]
    exact (K.skeleton (M + 1)).map φ.op (SSet.mem_skeleton _ _ (Nat.lt_succ_self M))

/-- A point at a nondegenerate simplex over a family on the skeleton below lifts along an
underlying trivial fibration. -/
theorem exists_point_lift {π : E ⟶ B}
    (hπ : SSet.trivialFibrations ((SimplicialAlgebra.underlying k).map π)) (c : PointsFamily p B)
    {N : ℕ} (d : PointsFamilyOn p (K.skeleton N) E)
    (hd : PointsFamily.postcomp π d = c.restrict (K.skeleton N).ι) (τ : K.nonDegenerate N) :
    ∃ g : (diagramSource p τ.1).Ring →ₐ[k] E.obj (op ⦋N⦌),
      (π.app (op ⦋N⦌)).hom.comp g = c.point τ.1 ∧
        ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋N⦌ ⟶ l) (h : K.map θ τ.1 ∈ (K.skeleton N).obj l),
          (E.map θ).hom.comp g =
            (d.value (K.map θ τ.1) h).comp (diagramTransition p θ τ.1) := by
  let op' {n : SimplexCategoryᵒᵖ} (s : (Δ[N] : SSet.{u}).obj n) : op ⦋N⦌ ⟶ n :=
    (SSet.stdSimplex.objEquiv s).op
  let mem {n : SimplexCategoryᵒᵖ} (s : (∂Δ[N] : SSet.{u}).obj n) :
      K.map (op' s.1) τ.1 ∈ (K.skeleton N).obj n :=
    map_mem_skeleton_of_not_surjective τ.1 (op' s.1) s.2
  let val {n : SimplexCategoryᵒᵖ} (s : (∂Δ[N] : SSet.{u}).obj n) :
      (diagramSource p τ.1).Ring →ₐ[k] E.obj n :=
    (d.value (K.map (op' s.1) τ.1) (mem s)).comp (diagramTransition p (op' s.1) τ.1)
  have hval : ∀ {n l : SimplexCategoryᵒᵖ} (ψ : n ⟶ l) (s : (∂Δ[N] : SSet.{u}).obj n),
      (E.map ψ).hom.comp (val s) = val ((∂Δ[N] : SSet.{u}).map ψ s) := fun ψ s => by
    have e : op' s.1 ≫ ψ = op' ((∂Δ[N] : SSet.{u}).map ψ s).1 := rfl
    exact (d.map_comp_transition (op' s.1) ψ τ.1 (mem s) (e ▸ mem _)).trans
      (d.value_transition_congr e τ.1 _ _)
  choose x hx₁ hx₂ using fun i : Fin (diagramSource p τ.1).arity =>
    (show ∃ x : E.obj (op ⦋N⦌), (π.app (op ⦋N⦌)).hom x = c.point τ.1 (X i) ∧
        ∀ {n : SimplexCategoryᵒᵖ} (s : (∂Δ[N] : SSet.{u}).obj n),
          (E.map (op' s.1)).hom x = val s (X i) from by
      let top : (∂Δ[N] : SSet.{u}) ⟶ (SimplicialAlgebra.underlying k).obj E :=
        { app := fun n => ↾fun s => (val s (X i) : E.obj n)
          naturality := fun n l ψ => by
            ext s
            exact (AlgHom.congr_fun (hval ψ s) (X i)).symm }
      let bot : (Δ[N] : SSet.{u}) ⟶ (SimplicialAlgebra.underlying k).obj B :=
        SSet.yonedaEquiv.symm (c.point τ.1 (X i) : B.obj (op ⦋N⦌))
      have := hπ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι inferInstance
      have sq : CommSq top (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι
          ((SimplicialAlgebra.underlying k).map π) bot := ⟨by
        ext n s
        change (π.app n).hom (val s (X i)) = (B.map (op' s.1)).hom (c.point τ.1 (X i))
        have h₁ := congrArg (fun e : PointsFamilyOn p (K.skeleton N) B =>
          (e.value (K.map (op' s.1) τ.1) (mem s)).comp (diagramTransition p (op' s.1) τ.1)) hd
        exact AlgHom.congr_fun (h₁.trans (c.map_point (op' s.1) τ.1).symm) (X i)⟩
      refine ⟨SSet.yonedaEquiv sq.lift, ?_, fun {n} s => ?_⟩
      · exact ((SSet.yonedaEquiv_comp sq.lift _).symm.trans
          (congrArg SSet.yonedaEquiv sq.fac_right)).trans (Equiv.apply_symm_apply _ _)
      · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) s)
        refine (NatTrans.naturality_apply sq.lift (op' s.1) _).symm.trans ?_
        refine congrArg (sq.lift.app n) ?_
        exact SSet.stdSimplex.objEquiv.injective
          (show SSet.stdSimplex.objEquiv s.1 ≫ 𝟙 _ = _ from Category.comp_id _))
  refine ⟨aeval x, algHom_ext fun i => ?_, fun {l} θ h => algHom_ext fun i => ?_⟩
  · exact (congrArg (π.app _).hom (aeval_X x i)).trans (hx₁ i)
  · let s : (∂Δ[N] : SSet.{u}).obj l :=
      ⟨SSet.stdSimplex.objEquiv.symm θ.unop, by
        induction l using Opposite.rec with
        | op l =>
        induction l using SimplexCategory.rec with
        | _ l => exact not_surjective_of_map_mem τ θ.unop h⟩
    refine (congrArg (E.map θ).hom (aeval_X x i)).trans ((hx₂ i s).trans ?_)
    rfl

end PointsFamilyOn

open PointsFamilyOn in
/-- A family of points lifts along an underlying trivial fibration. -/
theorem PointsFamily.exists_lift {π : E ⟶ B}
    (hπ : SSet.trivialFibrations ((SimplicialAlgebra.underlying k).map π)) (c : PointsFamily p B) :
    ∃ d : PointsFamily p E, d.postcomp π = c := by
  obtain ⟨d, hd⟩ := PointsFamily.exists_of_skeleta
    (P := fun N (d : PointsFamilyOn p (K.skeleton N) E) =>
      PointsFamily.postcomp π d = c.restrict (K.skeleton N).ι)
    (fun d => PointsFamily.ext (funext fun n => funext fun σ => False.elim
      (show σ.1 ∈ (⊥ : K.Subcomplex).obj n from SSet.skeleton_zero (X := K) ▸ σ.2)))
    (fun N d hd => by
      choose g hg₁ hg₂ using exists_point_lift hπ c d hd
      obtain ⟨d', hd', hg⟩ := exists_extension d g fun τ {l} θ h => hg₂ τ θ h
      refine ⟨d', hd', ext_skeleton ?_ fun τ => ?_⟩
      · exact (congrArg (PointsFamily.postcomp π) hd').trans hd
      · exact (congrArg (π.app _).hom.comp (hg τ)).trans (hg₁ τ))
  refine ⟨d, PointsFamily.ext (funext fun n => funext fun σ => ?_)⟩
  exact congrArg (fun e : PointsFamilyOn p (K.skeleton (n.unop.len + 1)) B =>
    e.value σ (SSet.mem_skeleton (X := K) (i := n.unop.len) σ (Nat.lt_succ_self _)))
    (hd (n.unop.len + 1))

variable (p) in
/-- **The simplicial algebra of a diagram of polynomial algebras is cofibrant.** -/
theorem SimplicialAlgebra.isCofibrant_diagramAlgebra :
    SimplicialAlgebra.isCofibrant k (diagramAlgebra p) := by
  intro E B π hπ f
  obtain ⟨d, hd⟩ := ((diagramAlgebra.points p).postcomp f).exists_lift hπ
  exact ⟨diagramAlgebra.desc p d, diagramAlgebra.hom_ext p (by
    rw [PointsFamily.postcomp_comp, diagramAlgebra.points_postcomp_desc, hd])⟩

end DerivedGeometry
