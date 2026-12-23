import Canon.Bridge.Proofs.InfinityCat.KanExtensions.MappingUnit
import Canon.Lemmas.InfinityCat.CoherentStrictCoconeMaps

/-!
# Strict cylinders out of a constant object as families of maps

A labelling of a cylinder `M ⊗ Δ[1]` whose chains are constant at an object `X` over `0`, and
a cylinder in the nerve of the underlying category that starts at `X` and ends at `S`, give the
same map to the coherent nerve as the family of maps from `X` to `S` that they consist of: the
constant family at `S`, precomposed at the bottom.

## Main results

* `CoherentNerve.PointsLabelling.nerveMap_snd_eq_bottomAction`
* `CoherentNerve.comp_ofNerve_eq_bottomAction`
* `InfinityCat.KanExtensions.exists_family_eq_bottomAction`
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.KanExtensions (isConstantAtZero_const app_of_forall_zero app_of_forall_one)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M : SSet.{max u v}} {X S : C}

/-- The leg of the constant family at `S` is the identity. -/
theorem leg_const_eq_sId {d : SimplexCategoryᵒᵖ} (x : (M ⊗ Δ[1]).obj d)
    (a b : ULift.{v} (Fin (d.unop.len + 1))) (ha : thr (snd M Δ[1]) x a = 0)
    (hb : thr (snd M Δ[1]) x b = 1) {d' : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d') :
    (⟨X, _, fun q : (sHom X S).obj d' =>
        sComp q (((isConstantAtZero_const S (snd M Δ[1])).isBottomed x).leg ha hb w ⟨⟩)⟩ :
      Σ P Q : C, (sHom X S).obj d' → (sHom P Q).obj d') = ⟨X, S, id⟩ := by
  have hl : ((isConstantAtZero_const S (snd M Δ[1])).isBottomed x).leg ha hb w ⟨⟩ = sId S d' :=
    eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
      (vertexOf_sigma S _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
  exact congrArg (fun g => (⟨X, S, g⟩ : Σ P Q : C, (sHom X S).obj d' → (sHom P Q).obj d'))
    (funext fun q => (congrArg (sComp q) hl).trans (sComp_id q))

/-- A map out of a cylinder is the family of a map to the mapping object from `X` to `S` if it is
constant at the ends and takes every chain from `0` to `1` to the value of the map at the last
elements over `0`. -/
theorem eq_bottomAction_of_forall (e : M ⟶ liftedHom X S) (g : M ⊗ Δ[1] ⟶ SimplicialNerve C)
    (h₀ : ∀ (d : SimplexCategoryᵒᵖ) (x : (M ⊗ Δ[1]).obj d),
      (∀ a, thr.{v, max u v} (snd M Δ[1]) x a = 0) →
        g.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf X))
    (h₁ : ∀ (d : SimplexCategoryᵒᵖ) (x : (M ⊗ Δ[1]).obj d),
      (∀ a, thr.{v, max u v} (snd M Δ[1]) x a = 1) →
        g.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf S))
    (hleg : ∀ (d : SimplexCategoryᵒᵖ) (x : (M ⊗ Δ[1]).obj d)
      (a b : ULift.{v} (Fin (d.unop.len + 1))) (ha : thr (snd M Δ[1]) x a = 0),
      thr (snd M Δ[1]) x b = 1 → ∀ (d' : SimplexCategoryᵒᵖ) (w : (Chains a b).obj d'),
        (⟨(g.app d x).obj ⟨a⟩, (g.app d x).obj ⟨b⟩, ((g.app d x).map ⟨a⟩ ⟨b⟩).app d' w⟩ :
            Σ P Q : C, (sHom P Q).obj d') =
          ⟨X, S, (BottomAction.ofHom (fst M Δ[1] ≫ e) x).app
            (BottomAction.lastZeros (thr (snd M Δ[1]) x) ha w)⟩) :
    g = BottomAction.nerveMap (fst M Δ[1] ≫ e) (isConstantAtZero_const S (snd M Δ[1])) := by
  refine (BottomAction.nerveMap_eq _ _ g h₀ (fun d x hx => (h₁ d x hx).symm) ?_).symm
  intro d x a b ha hb d' w
  exact Eq.trans (congrArg (fun m : Σ P Q : C, (sHom X S).obj d' → (sHom P Q).obj d' =>
    (⟨m.1, m.2.1, m.2.2 ((BottomAction.ofHom (fst M Δ[1] ≫ e) x).app
      (BottomAction.lastZeros (thr (snd M Δ[1]) x) ha w))⟩ : Σ P Q : C, (sHom P Q).obj d'))
    (leg_const_eq_sId x a b ha hb w)) (hleg d x a b ha hb d' w).symm

omit [SimplicialCategory C] in
/-- A chain whose maps are all the identity of `X` is constant at `X`. -/
theorem eq_const_of_forall_map {n : ℕ} (F : ComposableArrows C n)
    (h : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      (⟨_, _, F.map (homOfLE hij)⟩ : Σ P Q : C, P ⟶ Q) = ⟨X, X, 𝟙 X⟩) :
    F = (Functor.const _).obj X := by
  refine CategoryTheory.Functor.hext (fun i => congrArg Sigma.fst (h i i le_rfl)) fun i j f => ?_
  have key : ∀ {P Q : C} (g : P ⟶ Q), (⟨P, Q, g⟩ : Σ P Q : C, P ⟶ Q) = ⟨X, X, 𝟙 X⟩ →
      HEq g (𝟙 X) := by
    intro P Q g hg
    cases hg
    rfl
  exact key _ (h i j (leOfHom f))

/-- The coherent nerve of a constant chain is the degenerate simplex at its object. -/
theorem ofNerve_app_const (X : C) (d : SimplexCategoryᵒᵖ) :
    (ofNerve C).app d ((Functor.const _).obj X : ComposableArrows C d.unop.len) =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf X) := by
  refine Eq.trans (congrArg ((ofNerve C).app d) ?_)
    (NatTrans.naturality_apply (ofNerve C) (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm X))
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

namespace Chains

/-- The last elements of the part over `0` of a chain are its greatest elements over `0`. -/
theorem lastIndex_cut {J : Type v} [LinearOrder J] [Finite J] (t : J →o Fin 2) {i j : J}
    (hi : t i = 0) {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    lastIndex (cut t hi s) = BottomAction.lastZeros t hi s := by
  refine OrderHom.ext _ _ (funext fun k => (Chains.isGreatest_lastIndex _ k).unique ?_)
  obtain ⟨h₁, h₂⟩ := BottomAction.isGreatest_lastZero t hi (s.obj k)
  refine ⟨Or.inl ⟨_, h₁, rfl⟩, ?_⟩
  rintro x (⟨y, hy, hyx⟩ | hx)
  · obtain rfl : y = x := WithTop.coe_injective hyx
    exact h₂ hy
  · exact absurd hx WithTop.coe_ne_top

end Chains

namespace PointsLabelling

variable {A : Type u'} [Category.{v'} A] {G : A ⥤ C} {M : SSet.{v}}

/-- A labelling of a cylinder with chains constant at `X` over `0` gives the family of its
points. -/
theorem nerveMap_snd_eq_bottomAction (P : PointsLabelling G S (M ⊗ Δ[1]))
    (e : SSet.uliftFunctor.{u, v}.obj M ⟶ liftedHom X S)
    (hG : ∀ {d : SimplexCategoryᵒᵖ} (x : (M ⊗ Δ[1]).obj d) (i j : Fin (d.unop.len + 1))
      (h : i ≤ j), thr.{v, v} (snd M Δ[1]) x ⟨j⟩ = 0 →
        (⟨_, _, G.map ((P.chain x).map (homOfLE h))⟩ : Σ P Q : C, P ⟶ Q) = ⟨X, X, 𝟙 X⟩)
    (hP : ∀ {d : SimplexCategoryᵒᵖ} (x : (M ⊗ Δ[1]).obj d),
      thr.{v, v} (snd M Δ[1]) x ⟨0⟩ = 0 →
        (⟨_, P.point x⟩ : Σ Q : C, (sHom Q S).obj d) = ⟨X, (e.app d ⟨x.1⟩).down⟩) :
    StrictCocone.lowerCylinder M ≫ P.nerveMap (snd M Δ[1]) =
      BottomAction.nerveMap (fst _ Δ[1] ≫ e) (isConstantAtZero_const S (snd _ Δ[1])) := by
  refine eq_bottomAction_of_forall e _ (fun d x hx => ?_)
    (fun d x hx => P.nerveMap_app_of_one _ _ hx) fun d x a b ha hb d' w => ?_
  · let y : (M ⊗ Δ[1] : SSet.{v}).obj d :=
      (x.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.2))
    refine (P.nerveMap_app_of_zero (snd M Δ[1]) y hx).trans ?_
    exact (congrArg ((ofNerve C).app d)
      (eq_const_of_forall_map (P.chain y ⋙ G) fun i j h => hG y i j h (hx _))).trans
      (ofNerve_app_const X d)
  · let y : (M ⊗ Δ[1] : SSet.{v}).obj d :=
      (x.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.2))
    refine (P.sigma_nerveMap_cross (snd M Δ[1]) y w ha hb).trans ?_
    refine congrArg (fun q : Σ Q : C, (sHom Q S).obj d' =>
      (⟨q.1, S, q.2⟩ : Σ P Q : C, (sHom P Q).obj d'))
      (a₁ := ⟨_, P.pointAt y (lastOperator (Chains.cut (thr (snd M Δ[1]) y) ha w)) a.down
        (le_lastOperator _)⟩) (a₂ := ⟨X, (BottomAction.ofHom (fst _ Δ[1] ≫ e) x).app
        (BottomAction.lastZeros (thr (snd _ Δ[1]) x) ha w)⟩) ?_
    have hl := Chains.lastIndex_cut (thr.{v, v} (snd M Δ[1]) y) (i := a) (j := b) ha w
    have ht : thr.{v, v} (snd M Δ[1]) y
        ⟨(lastOperator (Chains.cut (thr (snd M Δ[1]) y) ha w)).unop.toOrderHom 0⟩ = 0 :=
      (congrArg (fun f : _ →o _ => thr.{v, v} (snd M Δ[1]) y (f 0)) hl).trans
        (BottomAction.isGreatest_lastZero (thr (snd M Δ[1]) y) ha (w.obj 0)).1.2
    refine (sigma_constSimplex_sComp_congr ((sigma_map_comp_eqToHom G _ _).trans (hG y _ _ _ ht))
      (hP _ ?_)).trans ?_
    · exact (congrArg (fun t : ULift.{v} (Fin (d'.unop.len + 1)) →o Fin 2 => t ⟨0⟩)
        (thr_map.{v, v, v} (snd M Δ[1])
        (lastOperator (Chains.cut (thr (snd M Δ[1]) y) ha w)) y)).trans ht
    · refine congrArg (Sigma.mk X)
        (((congrArg (sComp · _) (constSimplex_id X d')).trans (sId_comp _)).trans ?_)
      exact congrArg (fun f : Fin (d'.unop.len + 1) →o ULift.{v} (Fin (d.unop.len + 1)) =>
        (BottomAction.ofHom (fst _ Δ[1] ≫ e) x).app f) hl

end PointsLabelling

/-- A cylinder in the nerve from `X` to `S` whose maps from `0` to `1` are given by a map to the
mapping object is its family. -/
theorem comp_ofNerve_eq_bottomAction (e : M ⟶ liftedHom X S) (g : M ⊗ Δ[1] ⟶ nerve C)
    (h₀ : ι₀ ≫ g = SSet.const (nerveEquiv.symm X)) (h₁ : ι₁ ≫ g = SSet.const (nerveEquiv.symm S))
    (hleg : ∀ {d : SimplexCategoryᵒᵖ} (x : (M ⊗ Δ[1]).obj d) (i j : Fin (d.unop.len + 1))
      (h : i ≤ j), thr.{v, max u v} (snd M Δ[1]) x ⟨i⟩ = 0 →
        thr.{v, max u v} (snd M Δ[1]) x ⟨j⟩ = 1 → ∀ {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d'),
          ∃ f : X ⟶ S, (e.app d' (M.map θ x.1)).down = constSimplex f d' ∧
            (⟨_, _, (show ComposableArrows C d.unop.len from g.app d x).map (homOfLE h)⟩ :
              Σ P Q : C, P ⟶ Q) = ⟨X, S, f⟩) :
    g ≫ ofNerve C =
      BottomAction.nerveMap (fst M Δ[1] ≫ e) (isConstantAtZero_const S (snd M Δ[1])) := by
  refine eq_bottomAction_of_forall e _
    (fun d x hx => app_of_forall_zero _ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans (const_comp _ _))) x hx)
    (fun d x hx => app_of_forall_one _ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (const_comp _ _))) x hx)
    fun d x a b ha hb d' w => ?_
  obtain ⟨f, hf, hgf⟩ := hleg x a.down b.down
    (ULift.down_le.2 (SimplicialThickening.Path.le (w.obj 0))) ha hb
    (Quiver.Hom.op (show d'.unop ⟶ d.unop from SimplexCategory.Hom.mk
      ((⟨ULift.down, fun _ _ h => h⟩ : ULift.{v} (Fin (d.unop.len + 1)) →o _).comp
        (BottomAction.lastZeros (thr (snd M Δ[1]) x) ha w))))
  refine (congrArg (fun m : Σ P Q : C, P ⟶ Q =>
    (⟨m.1, m.2.1, constSimplex m.2.2 d'⟩ : Σ P Q : C, (sHom P Q).obj d')) hgf).trans ?_
  exact congrArg (fun z => (⟨X, S, z⟩ : Σ P Q : C, (sHom P Q).obj d')) hf.symm

end CoherentNerve

namespace InfinityCat.KanExtensions

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M : SSet.{max u v}} {X S : C}

/-- A weak equivalence to a mapping object gives one to the mapping space, by its family. -/
theorem exists_family_eq_bottomAction [∀ X Y : C, KanComplex (sHom X Y)] (e : M ⟶ liftedHom X S)
    (he : Canon.IsWeakEquivalence e) :
    ∃ θ : M ⟶ SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf X)
        (CoherentNerve.vertexOf S),
      MapSpace.family θ = BottomAction.nerveMap (fst M Δ[1] ≫ e)
        (isConstantAtZero_const S (snd M Δ[1])) ∧ Canon.IsWeakEquivalence θ := by
  obtain ⟨ν, hν, hνw⟩ := exists_mappingUnit X S
  refine ⟨e ≫ ν, ?_, he.comp hνw⟩
  rw [MapSpace.family_comp, hν, BottomAction.comp_nerveMap]
  exact BottomAction.nerveMap_congr _ _ _ (CartesianMonoidalCategory.whiskerRight_fst _ _)
    (comp_const _ _) (CartesianMonoidalCategory.whiskerRight_snd _ _)

end InfinityCat.KanExtensions

end
