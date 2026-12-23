import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentCopower
import Canon.Lemmas.InfinityCat.CoherentPrecompSlice

/-!
# A strict cocone that corepresents the cocones is a colimit

Let `C` be a simplicial category with Kan mapping objects and `U` a strict cocone with apex `a`
under a diagram in its coherent nerve. If for every object `b` the maps from `a` to `b` give a weak
equivalence to the cocones with vertex `b`, then the cylinder of `U` is a colimit cocone.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main results

* `CoherentNerve.StrictCocone.isColimitCocone_cylinder`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet Limits
  InfinityCat InfinityCat.KanExtensions
open CartesianMonoidalCategory (fst snd lift)

namespace CoherentNerve

theorem Chains.lastIndex_cut {J : Type v} [LinearOrder J] [Finite J] (t : J →o Fin 2) {i j : J}
    (hi : t i = 0) {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    Chains.lastIndex (Chains.cut t hi s) = BottomAction.lastZeros t hi s := by
  refine OrderHom.ext _ _ (funext fun k => (Chains.isGreatest_lastIndex _ k).unique ?_)
  obtain ⟨h₁, h₂⟩ := BottomAction.isGreatest_lastZero t hi (s.obj k)
  refine ⟨Or.inl ⟨_, h₁, rfl⟩, ?_⟩
  rintro x (⟨y, hy, hyx⟩ | hx)
  · obtain rfl : y = x := WithTop.coe_injective hyx
    exact h₂ hy
  · exact absurd hx WithTop.coe_ne_top

namespace StrictCocone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : SSet.{v}}
  {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a : C}

/-- The maps out of the apex, in the fibre of the slice over their target. -/
noncomputable def postcompFibre (U : StrictCocone p a) (b : C) : liftedHom a b ⟶
    pullback (altSlice.forget p) (SSet.const (vertexOf b) : Δ[0] ⟶ SimplicialNerve C) :=
  pullback.lift (U.postcompSlice b) (stdSimplex.isTerminalObj₀.from _)
    (by rw [postcompSlice_forget, comp_const])

/-- The cylinder of the family of edges of a simplex of maps, glued to the strict cocone. -/
theorem precompCylinder_family (U : StrictCocone p a) {b : C}
    {ν : liftedHom a b ⟶ SSet.mapSpace (SimplicialNerve C) (vertexOf a) (vertexOf b)}
    (hν : MapSpace.family ν = BottomAction.nerveMap (fst (liftedHom a b) Δ[1])
      (isConstantAtZero_const b (snd (liftedHom a b) Δ[1])))
    {m : SimplexCategory} (f : (liftedHom a b).obj (op m))
    (hG : ι₀ ≫ ((Δ[0] : SSet.{max u v}) ◁ (yonedaEquiv (n := m)).symm f) ▷ Δ[1] ≫
      MapSpace.family (snd (Δ[0] : SSet.{max u v}) (liftedHom a b) ≫ ν) =
        fst _ _ ≫ SSet.const (vertexOf a)) :
    U.precompCylinder hG = prismCylinder (U.postcompPrism f.down) := by
  refine congrArg (lowerPrism K m ▷ Δ[1] ≫ lowerCylinder (K ⊗ stdSimplex.obj m) ≫ ·) ?_
  let q : SSet.uliftFunctor.{u, v}.obj ((K ⊗ stdSimplex.{v}.obj m) ⊗ Δ[1]) ⟶
      liftedHom a b ⊗ Δ[1] :=
    pointPrism K m ≫ (snd _ _ ▷ Δ[1]) ≫ (yonedaEquiv (n := m)).symm f ▷ Δ[1]
  have e : pointPrism K m ≫ ((Δ[0] : SSet.{max u v}) ◁ (yonedaEquiv (n := m)).symm f) ▷ Δ[1] ≫
      MapSpace.family (snd (Δ[0] : SSet.{max u v}) (liftedHom a b) ≫ ν) =
        q ≫ BottomAction.nerveMap (fst (liftedHom a b) Δ[1])
          (isConstantAtZero_const b (snd (liftedHom a b) Δ[1])) := by
    rw [MapSpace.family_comp, hν]
    rfl
  refine (glue_eq_glue_postcomp _ _ (fst _ Δ[1] ≫ snd K (stdSimplex.obj m)) f.down
    (fun e' σ i j d s hi => ?_) fun e' σ i j d s hi hj => ?_).trans rfl
  · have hij := (thr.{v, v} (snd (K ⊗ stdSimplex.{v}.obj m) Δ[1]) σ).monotone
      (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
    rw [e]
    refine (BottomAction.functor_sigma _ _ i j hij s).trans ?_
    refine ((BottomTransfer.self a).sigma_bottomApp_one hi
      (le_antisymm (Fin.le_last _) (hi ▸ hij)) hij _ _).trans ?_
    exact vertexOf_sigma b _ _ (Chains.push
      (SimplexCategory.const e'.unop ⦋0⦌ 0).toOrderHom.uliftMap s)
  · have hij := (thr.{v, v} (snd (K ⊗ stdSimplex.{v}.obj m) Δ[1]) σ).monotone
      (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
    rw [e]
    refine (BottomAction.functor_sigma _ _ i j hij s).trans ?_
    refine ((BottomTransfer.self a).sigma_bottomApp_zero_one hi hj hij _ _).trans ?_
    refine congrArg (fun w => (⟨a, b, w⟩ : Σ A B : C, (sHom A B).obj d)) ?_
    dsimp only [BottomTransfer.self]
    refine (congrArg (sComp _) ((sCast_eq_of_sigma_eq _ _ rfl rfl _ (sId b d) (vertexOf_sigma b _ _
      (Chains.push (SimplexCategory.const e'.unop ⦋0⦌ 0).toOrderHom.uliftMap s))).trans rfl)).trans
        ?_
    refine (sComp_id _).trans ?_
    unfold lastMap
    rw [Chains.lastIndex_cut]
    exact (Functor.map_comp_apply (sHom a b) _ _ f.down).symm.trans rfl

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- A strict cocone is a colimit if the maps out of its apex are the cocones with their targets
as vertices. -/
theorem isColimitCocone_cylinder (U : StrictCocone p a)
    (hU : ∀ b, HigherCat.IsWeakEquivalence (U.postcompFibre b)) :
    IsColimitCocone U.cylinder (vertexOf a) := by
  let Φ := U.precompSlice
  have hΦ : Φ ≫ altSlice.forget p = altSlice.forget _ := U.precompSlice_forget
  have hWE : ∀ s, HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre Φ hΦ s) := by
    intro s
    obtain ⟨b, rfl⟩ : ∃ b : C, s = SSet.const (vertexOf b) := by
      refine ⟨coneSlice.point (SSet.yonedaEquiv s), ?_⟩
      rw [show vertexOf (coneSlice.point (SSet.yonedaEquiv s)) = SSet.yonedaEquiv s
        from coneSlice.vertex_ext rfl]
      exact (Equiv.symm_apply_apply _ s).symm.trans (altSliceOver.yonedaEquiv_symm_eq_const _)
    obtain ⟨g, k, ν, h₀, h₁, hν, rfl, hk, hkw⟩ := exists_sliceUnit (P := a) b
    refine hkw.of_comp_left ?_
    suffices k ≫ SSet.leftFibrations.onFibre Φ hΦ _ = U.postcompFibre b by
      rw [this]; exact hU b
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, SSet.leftFibrations.onFibre_fst, reassoc_of% hk, postcompFibre,
      pullback.lift_fst]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact altSlice.obj_ext (U.precompCylinder_family hν f
      (by rw [ι₀_comp_assoc, h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]))
      (comp_const _ _)
  let pa : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (vertexOf a)
  let a₀ : (altSlice pa) _⦋0⦌ := altSlice.coconeVertexOf (p := pa) (SSet.const (vertexOf a))
    (vertexOf a) (comp_const _ _) (comp_const _ _)
  have key : Φ.app (op ⦋0⦌) a₀ =
      altSlice.coconeVertexOf U.cylinder (vertexOf a) U.ι₀_cylinder U.ι₁_cylinder :=
    altSlice.obj_ext rfl rfl
  have hi := (SSet.leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget pa)
    (altSlice.leftFibrations_forget _) Φ hΦ hWE a₀).2 (HomInitial.isStronglyInitial_identity _)
  rw [key] at hi
  exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ U.ι₀_cylinder U.ι₁_cylinder).2 hi

end StrictCocone

end CoherentNerve
