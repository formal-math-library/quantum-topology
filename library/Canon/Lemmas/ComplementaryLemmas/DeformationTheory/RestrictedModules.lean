import Canon.Lemmas.DerivedGeometry.AnimatedModule.Limits
import Canon.Lemmas.DerivedGeometry.Cotangent.ModuleCofibres
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightPreservesCartesian
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.FurtherNotions.DerivationExamples.PairFibration

/-!
# Restriction of scalars of modules over animated algebras

Let `p : X ⟶ Y` be an isofibration with a section whose values are both initial and final over `Y`,
such as the zero modules over animated algebras.  If `X` has pushouts, then the pushout of a map
`s y ⟶ m` out of such a value and of the map `s y ⟶ s y'` of an edge gives a coCartesian edge out
of `m`.  In the opposite categories this gives Cartesian lifts: a module over an animated algebra
`B'` restricts along every map `B ⟶ B'`.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_isCoCartesianEdge_of_section`: the general form.
* `ComplementaryLemmas.DeformationTheory.exists_isCartesianEdge_toAlgebra`: restriction of scalars.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

/-- A vertex that is initial over a map is final over its opposite. -/
theorem isFinalOver_op {Z Y : SSet.{u}} {π : Z ⟶ Y} {z : Z _⦋0⦌} (hz : IsInitialOver π z) :
    IsFinalOver (opFunctor.map π) (opObjEquiv.symm z) := by
  intro n σ τ hστ hσ
  obtain ⟨L, hL, hLπ⟩ := hz n (boundaryReverse σ ≫ opFunctorCompOpFunctorIso.hom.app Z)
    (simplexReverse τ ≫ opFunctorCompOpFunctorIso.hom.app Y)
    (by
      rw [← Category.assoc (∂Δ[n + 1].ι), boundary_ι_comp_simplexReverse, ← hστ]
      rfl)
    (by
      change opObjEquiv (opObjEquiv ((boundaryReverse σ).app _ (boundaryVertex n _))) = z
      rw [boundaryReverse_app_vertex, Fin.rev_zero, hσ]
      rfl)
  refine ⟨simplexReverse L, ?_, ?_⟩
  · rw [boundary_ι_comp_simplexReverse, hL]
    ext m x
    refine congrArg (σ.app m) (Subtype.ext ?_)
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)
  · have e : simplexReverse L ≫ opFunctor.map π = simplexReverse (L ≫ π) := rfl
    rw [e, hLπ]
    ext m x
    refine congrArg (τ.app m) ?_
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)

/-- **CoCartesian lifts from a section that is initial and final over the base.** -/
theorem exists_isCoCartesianEdge_of_section {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : InfinityCat.IsIsofibration p)
    (hX : HasColimitsOfShape (squareSpan : SSet.{u}) X) {s : Y ⟶ X} (hs : s ≫ p = 𝟙 Y)
    (hi : ∀ y, IsInitialOver p (s.app _ y)) (hf : ∀ y, IsFinalOver p (s.app _ y)) (g : Y _⦋1⦌)
    {m : X _⦋0⦌} (hm : p.app _ m = Y.δ 1 g) :
    ∃ c, IsCoCartesianEdge p c ∧ p.app _ c = g ∧ X.δ 1 c = m := by
  have := hp.1
  have := hp.2.1
  have := hp.2.2.1
  have hpo : ∀ {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}, IsInitialExtension squareSpan.ι z →
      IsInitialExtension squareSpan.ι (z ≫ p) := fun {z} hz =>
    IsInitialExtension.map_of_initial_vertices (π := 𝟙 X) (𝟙 _)
      (fun g _ => ⟨g, Category.comp_id g⟩) (w' := z) rfl
      (fun _ _ _ τ hστ _ => ⟨τ, hστ.symm.trans (Category.comp_id _), Category.comp_id τ⟩) hz
      fun y => ⟨s.app _ y, congrArg (fun φ : Y ⟶ Y => φ.app _ y) hs, hf y, _, rfl⟩
  let A := Y.δ 1 g
  have hA : ∀ x, p.app (op ⦋0⦌) (s.app _ x) = x := fun x => congrArg (fun φ => φ.app _ x) hs
  obtain ⟨e, he⟩ := (hi A).exists_edge (z' := m) ((Edge.id A).ofEq (hA A).symm hm.symm)
  let f : Edge (s.app _ A) (s.app _ (Y.δ 0 g)) := (Edge.mk g rfl rfl).map s
  obtain ⟨q, q₁, q₂⟩ : ∃ q : (squareSpan : SSet.{u}) ⟶ X,
      q.app _ spanEdge₁ = e.edge ∧ q.app _ spanEdge₂ = f.edge := by
    refine ⟨squareSpanIsoHorn.hom ≫ hornSpan e f, ?_, ?_⟩
    · refine (congrArg ((hornSpan e f).app _) spanToHorn_spanUpperEdge).trans ?_
      rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inl_desc]
      exact SSet.yonedaEquiv_symm_app_id _
    · refine (congrArg ((hornSpan e f).app _) (show spanToHorn.app _ spanEdge₂ =
        horn₂₀.ι₀₂.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) from Subtype.ext
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))).trans ?_
      rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inr_desc]
      exact SSet.yonedaEquiv_symm_app_id _
  let gA : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm g
  obtain ⟨c, x, h₀, hc⟩ := hX q
  obtain ⟨z₀, hz₀, -, hpo₀⟩ := exists_pushoutSquare hc
  have hi₀ := isInitialExtension_squareSpan_of_isPushoutSquare z₀ hpo₀
  obtain ⟨z, hz, hs', hpz⟩ := exists_pushoutSquare_over (p := p)
    (fun x _ e I => hp.2.2.2 x _ e ⟨I⟩) hi₀ (hpo hi₀)
    (isInitialExtension_firstColumn_span gA) (by
      rw [reassoc_of% hz₀, reassoc_of% h₀]
      refine squareSpan_hom_ext
        (by
          refine (congrArg (p.app _) q₁).trans (he.trans ((Edge.id_edge A).trans ?_))
          refine Eq.trans ?_ (congrArg (gA.app _) (show (Δ[1] : SSet.{u}).σ 0
            (stdSimplex.obj₀Equiv.symm 0) = _ from
              SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
          rw [σ_naturality_apply, SSet.yonedaEquiv_symm_app_vertex_zero])
        (by
          refine (congrArg (p.app _) q₂).trans ?_
          refine (congrArg (fun φ => φ.app _ g) hs).trans ?_
          refine (SSet.yonedaEquiv_symm_app_id g).symm.trans (congrArg (gA.app _) ?_)
          exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have hq : squareSpan.ι ≫ z = q := hs'.trans (hz₀.trans h₀)
  have z₁ : z.app _ (unitSquareEdge 0 0 1 0).edge = e.edge :=
    (congrArg (fun φ => φ.app _ spanEdge₁) hq).trans q₁
  have z₂ : z.app _ (unitSquareEdge 0 0 0 1).edge = f.edge :=
    (congrArg (fun φ => φ.app _ spanEdge₂) hq).trans q₂
  refine ⟨_, isCoCartesianEdge_of_isPushoutSquare z hz (hpo hz) fun i => ?_, ?_, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    · refine (congrArg (IsInitialOver _) ?_).mpr (hi A)
      exact ((unitSquareEdge 0 0 0 1).map z).src_eq.symm.trans ((congrArg _ z₂).trans f.src_eq)
    · refine (congrArg (IsInitialOver _) ?_).mpr (hi (Y.δ 0 g))
      exact ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans ((congrArg _ z₂).trans f.tgt_eq)
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hpz]
    exact SSet.yonedaEquiv.apply_symm_apply g
  · refine (δ_one_yonedaEquiv _).trans ?_
    exact ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg _ z₁).trans e.tgt_eq)

/-- **Restriction of scalars**: every connective module `M'` over an animated algebra `B'` has a
Cartesian map over each map `B ⟶ B'`. -/
theorem exists_isCartesianEdge_toAlgebra {k : Type u} [CommRing k] (g : (animatedAlgebras k) _⦋1⦌)
    {M' : (animatedModules k) _⦋0⦌}
    (hM' : (animatedModules.toAlgebra k).app _ M' = (animatedAlgebras k).δ 0 g) :
    ∃ c, SSet.IsCartesianEdge (animatedModules.toAlgebra k) c ∧
      (animatedModules.toAlgebra k).app _ c = g ∧ (animatedModules k).δ 0 c = M' := by
  have := (isIsofibration_toAlgebra k).1
  obtain ⟨c, hc, hcg, hcM⟩ := exists_isCoCartesianEdge_of_section
    (isIsofibration_toAlgebra k).op (hasColimitsOfShape_op hasSmallLimits_animatedModules fun n =>
      have : Finite ((Δ[1] : SSet.{u + 1}).obj n) := Finite.of_equiv _ stdSimplex.objEquiv.symm
      have : Finite (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj n) :=
        inferInstanceAs (Finite (_ × _))
      Countable.toSmall _) (s := opFunctor.map (Cotangent.zeroSection k))
    (by rw [← Functor.map_comp, Cotangent.zeroSection_toAlgebra, CategoryTheory.Functor.map_id])
    (fun y => (Cotangent.isFinalOver_zeroSection (opObjEquiv y)).isInitialOver_op)
    (fun y => isFinalOver_op (Cotangent.isInitialOver_zeroSection (opObjEquiv y)))
    (opObjEquiv.symm g) (m := opObjEquiv.symm M')
    ((congrArg opObjEquiv.symm hM').trans (op_δ (animatedAlgebras k) 1 (opObjEquiv.symm g)).symm)
  exact ⟨opObjEquiv c, isCartesianEdge_of_isCoCartesianEdge_op hc, congrArg opObjEquiv hcg,
    (congrArg opObjEquiv (op_δ (animatedModules k) 1 c)).symm.trans (congrArg opObjEquiv hcM)⟩

end ComplementaryLemmas.DeformationTheory
