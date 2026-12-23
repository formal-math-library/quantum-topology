import Canon.Bridge.Proofs.FactorizationHomology.Finality.FibreUnit
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.FibreHomSpace
import Canon.Lemmas.InfinityCat.CoherentBottomAction
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.SSet.UliftUniverse

/-!
# The mapping spaces of a coherent nerve as mapping objects

For objects `X` and `T` of a simplicial category whose mapping objects are Kan complexes a
simplex of maps from `X` to `T` gives a family of edges of the coherent nerve: the constant
family at `T`, precomposed at the bottom with it.  The resulting map from the mapping object to
the mapping space of the coherent nerve is a weak equivalence.

See more: Lurie, *Higher topos theory*, Theorem 2.2.0.1.

## Main results

* `InfinityCat.KanExtensions.exists_mappingUnit`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory CoherentNerve SSet SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open CategoryTheory.SimplicialNerve.HornFilling (pt)
open Canon.coherentNerve (cubeUnit)

namespace InfinityCat.KanExtensions

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {L : SSet.{max u v}}

/-- A constant map to the coherent nerve is constant over `0`. -/
theorem isConstantAtZero_const (m : C) (τ : L ⟶ Δ[1]) :
    BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩
      (fun _ => (SSet.const (CoherentNerve.vertexOf m) : L ⟶ SimplicialNerve C)) τ :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A cylinder at a simplex over `0` is its value at the start. -/
theorem app_of_forall_zero {K E : SSet.{max u v}} {z : E _⦋0⦌} (g : K ⊗ Δ[1] ⟶ E)
    (hg : ι₀ ≫ g = SSet.const z) {d : SimplexCategoryᵒᵖ} (x : (K ⊗ Δ[1]).obj d)
    (hx : ∀ a, thr.{v, max u v} (snd K Δ[1]) x a = 0) :
    g.app d x = E.map (SimplexCategory.const d.unop ⦋0⦌ 0).op z := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hg d) x.1)
  exact congrArg (g.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => hx ⟨l⟩))

/-- A cylinder at a simplex over `1` is its value at the end. -/
theorem app_of_forall_one {K E : SSet.{max u v}} {z : E _⦋0⦌} (g : K ⊗ Δ[1] ⟶ E)
    (hg : ι₁ ≫ g = SSet.const z) {d : SimplexCategoryᵒᵖ} (x : (K ⊗ Δ[1]).obj d)
    (hx : ∀ a, thr.{v, max u v} (snd K Δ[1]) x a = 1) :
    g.app d x = E.map (SimplexCategory.const d.unop ⦋0⦌ 0).op z := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hg d) x.1)
  exact congrArg (g.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => hx ⟨l⟩))

/-- The lifted mapping objects are Kan complexes. -/
instance kanComplex_liftedHom [∀ X Y : C, KanComplex (sHom X Y)] (X Y : C) :
    KanComplex (liftedHom X Y) :=
  (SSet.Ulift.kanComplex_iff _).2 inferInstance

variable [∀ X Y : C, KanComplex (sHom X Y)] (X T : C)

/-- The mapping object read in the fibre of the slice over `T` at `X`. -/
noncomputable def slimUnit : liftedHom X T ⟶
    (vertexFibre (overVertex.forget (CoherentNerve.vertexOf T)) (yonedaEquiv.symm (CoherentNerve.vertexOf X)) : SSet.{max u v}) :=
  cubeUnit (coneSlice.homSpace (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf T)) ≫
    (coneSlice.fibreIso (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf T)).inv

theorem isWeakEquivalence_slimUnit : Canon.IsWeakEquivalence (slimUnit X T) := by
  have : KanComplex (coneSlice.homSpace (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf T)) :=
    kanComplex_liftedHom X T
  exact (Canon.coherentNerve.isWeakEquivalence_cubeUnit
    (M := coneSlice.homSpace (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf T))).comp
      (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_inv
        (coneSlice.fibreIso (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf T))))

omit [∀ X Y : C, KanComplex (sHom X Y)] in
theorem sigma_endsHom {A B : C} {d : SimplexCategoryᵒᵖ} (f : (sHom A B).obj d) {a b : Fin 2}
    (ha : a = 0) (hb : b = 1) (h : a ≤ b) :
    (⟨_, _, coneSlice.endsHom f a b h⟩ : Σ P Q : C, (sHom P Q).obj d) = ⟨A, B, f⟩ := by
  subst ha hb
  rfl

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The value of the collapsed slice of a simplex of maps on a chain from `0` to `1`. -/
theorem slimUnit_sigma {d : SimplexCategoryᵒᵖ} (x : (liftedHom X T ⊗ Δ[1]).obj d)
    (a b : ULift.{v} (Fin (d.unop.len + 1))) (ha : thr (snd (liftedHom X T) Δ[1]) x a = 0)
    (hb : thr (snd (liftedHom X T) Δ[1]) x b = 1) {d' : SimplexCategoryᵒᵖ}
    (w : (Chains a b).obj d') :
    let F := ((slimUnit X T ≫ (vertexFibre (overVertex.forget (CoherentNerve.vertexOf T))
      (SSet.yonedaEquiv.symm (CoherentNerve.vertexOf X))).ι) ▷ Δ[1] ≫
        altSliceOver.slimCocone (CoherentNerve.vertexOf T)).app d x
    (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d' w⟩ : Σ P Q : C, (sHom P Q).obj d') =
      ⟨X, T, (BottomAction.ofHom (fst (liftedHom X T) Δ[1]) x).app
        (BottomAction.lastZeros (thr (snd (liftedHom X T) Δ[1]) x) ha w)⟩ := by
  obtain ⟨τ, t⟩ := x
  intro F
  let θ := stdSimplex.objEquiv t
  let c := overVertex.collapseExtend θ
  have hva : c.toOrderHom a.down.castSucc = a.down.castSucc :=
    (overVertex.collapseExtend_castSucc θ a.down).trans (if_pos ha)
  have hvb : c.toOrderHom b.down.castSucc = Fin.last _ :=
    (overVertex.collapseExtend_castSucc θ b.down).trans
      (if_neg (fun h => absurd (h.symm.trans hb) (show ¬(0 : Fin 2) = 1 by decide)))
  let p := Chains.push c.toOrderHom.uliftMap
    (Chains.push (overVertex.initialFace d.unop).toOrderHom.uliftMap w)
  let P := coneSlice.chainOf (a := c.toOrderHom a.down.castSucc)
    (b := c.toOrderHom b.down.castSucc) p
  change (⟨_, _, coneSlice.endsHom
    ((sHom X T).map (show d'.unop ⟶ d.unop from SimplexCategory.Hom.mk ⟨P.top, P.top_mono⟩).op τ.down)
      _ _ _⟩ : Σ P Q : C, (sHom P Q).obj d') = _
  refine (sigma_endsHom _ ((congrArg coneSlice.endOf hva).trans (coneSlice.endOf_castSucc _))
    ((congrArg coneSlice.endOf hvb).trans (coneSlice.endOf_last _)) _).trans ?_
  refine congrArg (fun f => (⟨X, T, (sHom X T).map (show d'.unop ⟶ d.unop from
    SimplexCategory.Hom.mk f).op τ.down⟩ : Σ P Q : C, (sHom P Q).obj d')) ?_
  refine OrderHom.ext _ _ (funext fun k => ?_)
  have hm := BottomAction.isGreatest_lastZero (thr (snd (liftedHom X T) Δ[1]) (τ, t)) ha (w.obj k)
  refine (Canon.coherentNerve.Chain.top_ofSets _ _ _ k).trans ((Finset.max'_eq_iff _ _ _).2
    ⟨coneSlice.mem_pathSets.2 (Or.inr ?_), fun i hi => ?_⟩)
  · refine ⟨_, ⟨_, hm.1.1, rfl⟩, ULift.ext _ _ ?_⟩
    exact (overVertex.collapseExtend_castSucc θ _).trans (if_pos hm.1.2)
  · rcases coneSlice.mem_pathSets.1 hi with rfl | ⟨_, ⟨j, hj, rfl⟩, e⟩
    · refine (le_of_eq ?_).trans (hm.2 ⟨(w.obj k).left, ha⟩)
      rw [hva, Fin.lastCases_castSucc]
      rfl
    · have e' : c.toOrderHom j.down.castSucc = i.castSucc := congrArg ULift.down e
      rcases Fin.exists_fin_two.1 ⟨θ.toOrderHom j.down, rfl⟩ with h0 | h1
      · rw [show c.toOrderHom j.down.castSucc = j.down.castSucc from
          (overVertex.collapseExtend_castSucc θ j.down).trans (if_pos h0)] at e'
        exact Fin.castSucc_injective _ e' ▸ hm.2 ⟨hj, h0⟩
      · rw [show c.toOrderHom j.down.castSucc = Fin.last _ from
          (overVertex.collapseExtend_castSucc θ j.down).trans
            (if_neg (fun h => absurd (h.symm.trans h1) (show ¬(0 : Fin 2) = 1 by decide)))] at e'
        exact absurd e'.symm (Fin.castSucc_lt_last i).ne

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The leg of the constant family, precomposed. -/
theorem leg_const_sigma {d : SimplexCategoryᵒᵖ} (x : (liftedHom X T ⊗ Δ[1]).obj d)
    (a b : ULift.{v} (Fin (d.unop.len + 1))) (ha : thr (snd (liftedHom X T) Δ[1]) x a = 0)
    (hb : thr (snd (liftedHom X T) Δ[1]) x b = 1) {d' : SimplexCategoryᵒᵖ}
    (w : (Chains a b).obj d') :
    let h : liftedHom X T ⊗ Δ[1] ⟶ SimplicialNerve C := SSet.const (CoherentNerve.vertexOf T)
    (⟨X, (h.app d x).obj ⟨b⟩, sComp ((BottomAction.ofHom (fst (liftedHom X T) Δ[1]) x).app
        (BottomAction.lastZeros (thr (snd (liftedHom X T) Δ[1]) x) ha w))
        (((isConstantAtZero_const T (snd (liftedHom X T) Δ[1])).isBottomed x).leg ha hb w ⟨⟩)⟩ :
        Σ P Q : C, (sHom P Q).obj d') =
      ⟨X, T, (BottomAction.ofHom (fst (liftedHom X T) Δ[1]) x).app
        (BottomAction.lastZeros (thr (snd (liftedHom X T) Δ[1]) x) ha w)⟩ := by
  intro h
  have hl : ((isConstantAtZero_const T (snd (liftedHom X T) Δ[1])).isBottomed x).leg ha hb w ⟨⟩ =
      sId T d' :=
    eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
      (vertexOf_sigma T _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
  exact congrArg (fun z => (⟨X, T, z⟩ : Σ P Q : C, (sHom P Q).obj d'))
    ((congrArg (sComp _) hl).trans (sComp_id _))

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The collapsed slice of a simplex of maps is that simplex at the bottom of the constant
family. -/
theorem slimUnit_cocone :
    (slimUnit X T ≫ (vertexFibre (overVertex.forget (CoherentNerve.vertexOf T))
        (yonedaEquiv.symm (CoherentNerve.vertexOf X))).ι) ▷ Δ[1] ≫ altSliceOver.slimCocone (CoherentNerve.vertexOf T) =
      BottomAction.nerveMap (fst (liftedHom X T) Δ[1])
        (isConstantAtZero_const T (snd (liftedHom X T) Δ[1])) := by
  set g := (slimUnit X T ≫ (vertexFibre (overVertex.forget (CoherentNerve.vertexOf T))
    (yonedaEquiv.symm (CoherentNerve.vertexOf X))).ι) ▷ Δ[1] ≫ altSliceOver.slimCocone (CoherentNerve.vertexOf T) with hg
  have g₀ : ι₀ ≫ g = SSet.const (CoherentNerve.vertexOf X) := by
    rw [hg, ι₀_comp_assoc, altSliceOver.ι₀_slimCocone, Category.assoc,
      (isPullback_vertexFibre _ _).w]
    exact ((congrArg (fun k => slimUnit X T ≫ toPt_o _ ≫ k)
      (altSliceOver.yonedaEquiv_symm_eq_const _))).trans (by rw [comp_const, comp_const])
  have g₁ : ι₁ ≫ g = SSet.const (CoherentNerve.vertexOf T) := by
    rw [hg, ι₁_comp_assoc, altSliceOver.ι₁_slimCocone, comp_const]
  clear_value g
  refine (BottomAction.nerveMap_eq (fst (liftedHom X T) Δ[1])
    (isConstantAtZero_const T (snd (liftedHom X T) Δ[1])) g
    (fun d x hx => app_of_forall_zero g g₀ x hx)
    (fun d x hx => (app_of_forall_one g g₁ x hx).symm) ?_).symm
  intro d x a b ha hb d' w
  rw [hg]
  exact (leg_const_sigma X T x a b ha hb w).trans (slimUnit_sigma X T x a b ha hb w).symm

/-- The mapping object is the mapping space of the coherent nerve: the map whose family is the
constant family precomposed at the bottom is a weak equivalence. -/
theorem exists_mappingUnit : ∃ ν : liftedHom X T ⟶
    SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf T),
    MapSpace.family ν = BottomAction.nerveMap (fst (liftedHom X T) Δ[1])
      (isConstantAtZero_const T (snd (liftedHom X T) Δ[1])) ∧ Canon.IsWeakEquivalence ν := by
  obtain ⟨φ, hφ, hφw⟩ := exists_fibre_toHomSpace (CoherentNerve.vertexOf X)
    (CoherentNerve.vertexOf T) (altSliceOver.yonedaEquiv_symm_eq_const _)
  refine ⟨slimUnit X T ≫ φ, ?_, (isWeakEquivalence_slimUnit X T).comp hφw⟩
  refine (MapSpace.family_comp (slimUnit X T) φ).trans
    (Eq.trans ?_ (slimUnit_cocone X T))
  refine Eq.trans (congrArg (slimUnit X T ▷ Δ[1] ≫ ·) (Eq.trans ?_ hφ))
    (comp_whiskerRight_assoc _ _ _ _).symm
  refine (MapSpace.family_eq φ).trans ?_
  rw [homSpaceCylinder, MonoidalClosed.uncurry_eq,
    ← BraidedCategory.braiding_naturality_left_assoc]
  rfl

end InfinityCat.KanExtensions
