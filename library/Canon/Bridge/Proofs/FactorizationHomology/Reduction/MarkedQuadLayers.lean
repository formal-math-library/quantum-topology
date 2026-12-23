/-
The standard three layers between a punctured surface and a marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.LayerModels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueLayers

/-!
# Four members in layers

A punctured surface, two punctured planes and the marked plane go to the family of three by gluing
the inner two, the outer two or the middle two.  Composed with the two standard gluings of three
members to two, gluing in turn is joined straight to gluing two layers.

* `FactorizationHomology.Bridge.markedQuad`, `quadHom`: the family of four and morphisms out of it.
* `quadLeft`, `quadRight`: layers on either side, with their straight isotopies `quadLeftPath`,
  `quadRightPath`.
* `quadFirstAt`, `quadSecondAt`, `quadMiddleAt`: two neighbouring layers glued by radial maps.
* `markedLayers`: the standard three layers.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-- The family of four marked surfaces. -/
abbrev markedQuad (A B C D : MarkedPointSurface.{u}) : coveringClass.{u}.Wide :=
  ⟨(⟨4, ![A, B, C, D]⟩ : Fam MarkedPointSurface.forget MarkedPointSurface.continuous_comp)⟩

section Quad

variable {A B C D : MarkedPointSurface.{u}} {Y : coveringClass.{u}.Wide}
  (α : Fin 4 → Fin Y.fam.1)

/-- The components of a morphism out of four members. -/
def quadComponent (f₀ : A ⟶ Y.fam.2 (α 0)) (f₁ : B ⟶ Y.fam.2 (α 1)) (f₂ : C ⟶ Y.fam.2 (α 2))
    (f₃ : D ⟶ Y.fam.2 (α 3)) :
    ∀ i : Fin 4, (markedQuad A B C D).fam.2 i ⟶ Y.fam.2 (α i)
  | 0 => f₀
  | 1 => f₁
  | 2 => f₂
  | 3 => f₃

theorem fin_four_lt {i i' : Fin 4} (h : i < i') :
    (i = 0 ∧ i' = 1) ∨ (i = 0 ∧ i' = 2) ∨ (i = 0 ∧ i' = 3) ∨ (i = 1 ∧ i' = 2) ∨
      (i = 1 ∧ i' = 3) ∨ (i = 2 ∧ i' = 3) := by
  revert h i i'
  decide

/-- The value of a component, in the target family. -/
abbrev quadValue {X : MarkedPointSurface.{u}} {j : Fin Y.fam.1} (f : X ⟶ Y.fam.2 j) :
    Set (Σ j, MarkedPointSurface.forget.obj (Y.fam.2 j)) :=
  range fun x => ⟨j, MarkedPointSurface.forget.map f x⟩

/-- The morphism out of four members with given components. -/
def quadHom (f₀ : A ⟶ Y.fam.2 (α 0)) (f₁ : B ⟶ Y.fam.2 (α 1)) (f₂ : C ⟶ Y.fam.2 (α 2))
    (f₃ : D ⟶ Y.fam.2 (α 3))
    (hd : Disjoint (quadValue f₀) (quadValue f₁) ∧ Disjoint (quadValue f₀) (quadValue f₂) ∧
      Disjoint (quadValue f₀) (quadValue f₃) ∧ Disjoint (quadValue f₁) (quadValue f₂) ∧
        Disjoint (quadValue f₁) (quadValue f₃) ∧ Disjoint (quadValue f₂) (quadValue f₃))
    (hc : ∀ j, ∀ q ∈ (Y.fam.2 j).marks,
      (⟨j, q⟩ : Σ j, MarkedPointSurface.forget.obj (Y.fam.2 j)) ∈
        quadValue f₀ ∪ quadValue f₁ ∪ quadValue f₂ ∪ quadValue f₃) :
    markedQuad A B C D ⟶ Y :=
  ⟨Fam.Hom.ofIndexed (X := (markedQuad A B C D).fam) (Y := Y.fam) α
      (quadComponent α f₀ f₁ f₂ f₃) (fun _ => injective_markedForget_map _)
      fun i i' hii' x x' => by
        rcases fin_four_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hd.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, hd.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
          hd.2.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, hd.2.2.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
          hd.2.2.2.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, hd.2.2.2.2.2.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩],
    fun j q hq => by
      rcases hc j q hq with ((⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩) | ⟨x, hx⟩ <;>
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx <;>
        obtain rfl := eq_of_heq hx
      exacts [⟨(0 : Fin 4), f₀, rfl, x, rfl⟩, ⟨(1 : Fin 4), f₁, rfl, x, rfl⟩,
        ⟨(2 : Fin 4), f₂, rfl, x, rfl⟩, ⟨(3 : Fin 4), f₃, rfl, x, rfl⟩]⟩

theorem quadHom_congr {f₀ f₀' : A ⟶ Y.fam.2 (α 0)} {f₁ f₁' : B ⟶ Y.fam.2 (α 1)}
    {f₂ f₂' : C ⟶ Y.fam.2 (α 2)} {f₃ f₃' : D ⟶ Y.fam.2 (α 3)} (e₀ : f₀ = f₀') (e₁ : f₁ = f₁')
    (e₂ : f₂ = f₂') (e₃ : f₃ = f₃') (hd hc hd' hc') :
    quadHom α f₀ f₁ f₂ f₃ hd hc = quadHom α f₀' f₁' f₂' f₃' hd' hc' := by
  subst e₀ e₁ e₂ e₃
  rfl

theorem continuous_quadHom {T : Type*} [TopologicalSpace T] (f₀ : T → (A ⟶ Y.fam.2 (α 0)))
    (f₁ : T → (B ⟶ Y.fam.2 (α 1))) (f₂ : T → (C ⟶ Y.fam.2 (α 2)))
    (f₃ : T → (D ⟶ Y.fam.2 (α 3))) (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃)
    (hd : ∀ t, Disjoint (quadValue (f₀ t)) (quadValue (f₁ t)) ∧
      Disjoint (quadValue (f₀ t)) (quadValue (f₂ t)) ∧
      Disjoint (quadValue (f₀ t)) (quadValue (f₃ t)) ∧
      Disjoint (quadValue (f₁ t)) (quadValue (f₂ t)) ∧
      Disjoint (quadValue (f₁ t)) (quadValue (f₃ t)) ∧
      Disjoint (quadValue (f₂ t)) (quadValue (f₃ t)))
    (hc : ∀ t j, ∀ q ∈ (Y.fam.2 j).marks,
      (⟨j, q⟩ : Σ j, MarkedPointSurface.forget.obj (Y.fam.2 j)) ∈
        quadValue (f₀ t) ∪ quadValue (f₁ t) ∪ quadValue (f₂ t) ∪ quadValue (f₃ t)) :
    Continuous fun t => quadHom α (f₀ t) (f₁ t) (f₂ t) (f₃ t) (hd t) (hc t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedQuad A B C D).fam) (Y := Y.fam) α
    (fun t => quadComponent α (f₀ t) (f₁ t) (f₂ t) (f₃ t))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · rcases fin_four_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hd t).1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, (hd t).2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
      (hd t).2.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, (hd t).2.2.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
      (hd t).2.2.2.2.1.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
      (hd t).2.2.2.2.2.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩]
  · fin_cases i
    exacts [h₀, h₁, h₂, h₃]

theorem quadValue_disjoint {X X' : MarkedPointSurface.{u}} {j j' : Fin Y.fam.1}
    (f : X ⟶ Y.fam.2 j) (f' : X' ⟶ Y.fam.2 j') (h : j ≠ j') :
    Disjoint (quadValue f) (quadValue f') :=
  Set.disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ => h (congrArg Sigma.fst (hx.trans hy.symm))

theorem quadValue_disjoint_of {X X' : MarkedPointSurface.{u}} {j : Fin Y.fam.1}
    {f : X ⟶ Y.fam.2 j} {f' : X' ⟶ Y.fam.2 j}
    (h : Disjoint (range (MarkedPointSurface.forget.map f))
      (range (MarkedPointSurface.forget.map f'))) :
    Disjoint (quadValue f) (quadValue f') :=
  Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
    h.ne_of_mem ⟨x, rfl⟩ ⟨y, rfl⟩ (eq_of_heq (Sigma.mk.inj (hx.trans hy.symm)).2)

end Quad

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-! ### Layers on either side -/

theorem hits_markedEnd {b : IncreasingMap} (hb : ExtendsToOrigin b) :
    ∀ q ∈ (markedPlane.{u}).marks, q ∈ range (MarkedPointSurface.forget.map
      (markedEnd (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb))) :=
  fun _ hq => ⟨ModelDisk.ofPlane 0,
    (toContinuousMap_planeRadial_zero hb).trans (Finset.mem_singleton.1 hq).symm⟩

/-- Two punctured planes beside the marked plane, next to the punctured surface. -/
def quadLeft (S' : Surface.{u} false) (b a₁ a₂ : IncreasingMap) (hb : ExtendsToOrigin b)
    (h₁ : ∀ x y, a₂ y < b x) (h₂ : ∀ x y, a₁ y < a₂ x) :
    markedQuad (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadHom (Y := markedPair (unmarked S') markedPlane) ![0, 1, 1, 1] (𝟙 _) (ringIn a₁) (ringIn a₂)
    (markedEnd (planeRadial b hb) (toContinuousMap_planeRadial_zero hb))
    ⟨quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_ringIn h₂),
      quadValue_disjoint_of (disjoint_markedEnd_ringIn hb
        fun x y => (h₂ 0 y).trans (h₁ x 0)).symm,
      quadValue_disjoint_of (disjoint_markedEnd_ringIn hb h₁).symm⟩
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · obtain ⟨x, rfl⟩ := hits_markedEnd hb q hq
        exact Or.inr ⟨x, rfl⟩

theorem quadLeft_congr {b b' a₁ a₁' a₂ a₂' : IncreasingMap} (e : b = b') (e₁ : a₁ = a₁')
    (e₂ : a₂ = a₂') (hb h₁ h₂ hb' h₁' h₂') :
    quadLeft S' b a₁ a₂ hb h₁ h₂ = quadLeft S' b' a₁' a₂' hb' h₁' h₂' := by
  subst e e₁ e₂
  rfl

/-- The straight isotopy between layers beside the marked plane. -/
def quadLeftPath (S' : Surface.{u} false) {b b' a₁ a₁' a₂ a₂' : IncreasingMap}
    (hb : ExtendsToOrigin b) (h₁ : ∀ x y, a₂ y < b x) (h₂ : ∀ x y, a₁ y < a₂ x)
    (hb' : ExtendsToOrigin b') (h₁' : ∀ x y, a₂' y < b' x) (h₂' : ∀ x y, a₁' y < a₂' x) :
    Path (quadLeft S' b a₁ a₂ hb h₁ h₂) (quadLeft S' b' a₁' a₂' hb' h₁' h₂') where
  toFun t := quadLeft S' (IncreasingMap.mix t b b') (IncreasingMap.mix t a₁ a₁')
    (IncreasingMap.mix t a₂ a₂') (hb.mix hb' t) (mix_lt_mix h₁ h₁' t) (mix_lt_mix h₂ h₂' t)
  continuous_toFun := continuous_quadHom (Y := markedPair (unmarked S') markedPlane) _ _ _ _ _
    continuous_const
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)).subtype_mk _)
    ((continuous_planeRadial_mix _ continuous_id _ _ hb hb').subtype_mk _) _ _
  source' := quadLeft_congr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _
  target' := quadLeft_congr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _

/-- Two punctured planes inside the pushed punctured surface, next to the marked plane. -/
def quadRight (β a₁ a₂ : IncreasingMap) (hβ : β.FixesNonpos) (h₁ : ∀ x y, β y < a₁ x)
    (h₂ : ∀ x y, a₁ y < a₂ x) :
    markedQuad (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadHom (Y := markedPair (unmarked S') markedPlane) ![0, 0, 0, 1]
    (unmarkedFunctor.map (radialPush hr (RadialDepth.ofRadial β hβ))) (ringOut hr a₁)
    (ringOut hr a₂) (𝟙 _)
    ⟨quadValue_disjoint_of (disjoint_radialPush_ringOut hr hβ h₁),
      quadValue_disjoint_of (disjoint_radialPush_ringOut hr hβ
        fun x y => (h₁ 0 y).trans (h₂ x 0)),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_ringOut hr h₂),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide)⟩
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · exact Or.inr ⟨q, congrArg (Sigma.mk _)
          (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩

theorem quadRight_congr {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (e : β = β') (e₁ : a₁ = a₁')
    (e₂ : a₂ = a₂') (hβ h₁ h₂ hβ' h₁' h₂') :
    quadRight hr β a₁ a₂ hβ h₁ h₂ = quadRight hr β' a₁' a₂' hβ' h₁' h₂' := by
  subst e e₁ e₂
  rfl

/-- The straight isotopy between layers inside the pushed punctured surface. -/
def quadRightPath {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (hβ : β.FixesNonpos)
    (h₁ : ∀ x y, β y < a₁ x) (h₂ : ∀ x y, a₁ y < a₂ x) (hβ' : β'.FixesNonpos)
    (h₁' : ∀ x y, β' y < a₁' x) (h₂' : ∀ x y, a₁' y < a₂' x) :
    Path (quadRight hr β a₁ a₂ hβ h₁ h₂) (quadRight hr β' a₁' a₂' hβ' h₁' h₂') where
  toFun t := quadRight hr (IncreasingMap.mix t β β') (IncreasingMap.mix t a₁ a₁')
    (IncreasingMap.mix t a₂ a₂') (hβ.mix hβ' t) (mix_lt_mix h₁ h₁' t) (mix_lt_mix h₂ h₂' t)
  continuous_toFun := by
    refine continuous_quadHom (Y := markedPair (unmarked S') markedPlane) _ _ _ _ _
      ((continuous_unmarkedFunctor_map _ _).comp ?_)
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)))
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)))
      continuous_const _ _
    refine continuous_radialPush hr _ ((RadialDepth.continuousOn_mix
      (RadialDepth.ofRadial β hβ) (RadialDepth.ofRadial β' hβ')).congr fun q _ => ?_)
    simp [RadialDepth.ofRadial]
  source' := quadRight_congr hr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _
  target' := quadRight_congr hr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _

/-! ### Three layers -/

/-- The inner two of three layers glued at the marked plane by radial maps. -/
def quadFirstAt (S' : Surface.{u} false) (b a : IncreasingMap) (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadHom (Y := markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane) ![0, 1, 2, 2]
    (𝟙 _) (𝟙 _) (ringIn a)
    (markedEnd (planeRadial b hb)
      (toContinuousMap_planeRadial_zero _))
    ⟨quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint_of (disjoint_markedEnd_ringIn _ h).symm⟩
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · exact absurd hq (Finset.notMem_empty _)
      · obtain ⟨x, rfl⟩ := hits_markedEnd hb q hq
        exact Or.inr ⟨x, rfl⟩

/-- The outer two of three layers glued at the puncture by radial maps. -/
def quadSecondAt (β a : IncreasingMap) (hβ : β.FixesNonpos) (h : ∀ x y, β y < a x) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadHom (Y := markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane) ![0, 0, 1, 2]
    (unmarkedFunctor.map
      (radialPush hr (RadialDepth.ofRadial β hβ)))
    (ringOut hr a) (𝟙 _) (𝟙 _)
    ⟨quadValue_disjoint_of
        (disjoint_radialPush_ringOut hr hβ h),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide)⟩
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · exact absurd hq (Finset.notMem_empty _)
      · exact Or.inr ⟨q, congrArg (Sigma.mk _)
          (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩

/-- The middle two of three layers glued to one by radial maps. -/
def quadMiddleAt (S' : Surface.{u} false) (a₁ a₂ : IncreasingMap) (h : ∀ x y, a₁ y < a₂ x) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadHom (Y := markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane) ![0, 1, 1, 2]
    (𝟙 _) (unmarkedFunctor.map (radialPunctured a₁))
    (unmarkedFunctor.map (radialPunctured a₂)) (𝟙 _)
    ⟨quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint_of (Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
        radialPunctured_ne h x y (hx.trans hy.symm)),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide)⟩
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · exact absurd hq (Finset.notMem_empty _)
      · exact Or.inr ⟨q, congrArg (Sigma.mk _)
          (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩

/-- The inner two of three layers glued at the marked plane. -/
def quadFirst (S' : Surface.{u} false) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadFirstAt S' innerRadial IncreasingMap.squeeze extendsToOrigin_innerRadial
    squeeze_lt_innerRadial

/-- The outer two of three layers glued at the puncture. -/
def quadSecond :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadSecondAt hr IncreasingMap.squeeze innerRadial fixesNonpos_squeeze squeeze_lt_innerRadial

/-- The middle two of three layers glued to one. -/
def quadMiddle (S' : Surface.{u} false) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadMiddleAt S' IncreasingMap.squeeze innerRadial squeeze_lt_innerRadial

theorem quadInr_congr {A B C D E : MarkedPointSurface.{u}} {F : MarkedPointSurface.{u}}
    {i : Fin 4} {l : Fin 2} {f g : (markedQuad A B C D).fam.2 i ⟶ (markedPair E F).fam.2 l}
    (h : f.1 = g.1) :
    (Sum.inr ⟨l, f⟩ : Fam.Component (markedQuad A B C D).fam (markedPair E F).fam i) =
      Sum.inr ⟨l, g⟩ :=
  congrArg (fun f => (Sum.inr ⟨l, f⟩ :
    Fam.Component (markedQuad A B C D).fam (markedPair E F).fam i)) (Subtype.ext h)

theorem ringIn_glueIn (a : IncreasingMap) :
    (radialPunctured.{u} a ≫ puncturedIncl) ≫
        planeRadial innerRadial extendsToOrigin_innerRadial =
      radialPunctured (a.comp innerRadial) ≫ puncturedIncl := by
  rw [Category.assoc, puncturedIncl_planeRadial, ← Category.assoc, ← radialPunctured_comp]

theorem ringOut_glueOut (a : IncreasingMap) :
    (radialPunctured a ≫ punctureChart hr) ≫
        radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) =
      radialPunctured (a.comp IncreasingMap.squeeze) ≫ punctureChart hr := by
  rw [Category.assoc, punctureChart_radialPush_ofRadial, ← Category.assoc, radialPunctured_comp]

theorem quadFirst_left :
    quadFirst S' ≫ glueInBesideSurface S' =
      quadLeft S' (innerRadial.comp innerRadial) IncreasingMap.squeeze
        (IncreasingMap.squeeze.comp innerRadial)
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        squeeze_comp_inner_lt_inner_comp squeeze_lt_squeeze_comp_inner := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (ringIn_glueIn _)
  · exact quadInr_congr
      (planeRadial_comp extendsToOrigin_innerRadial extendsToOrigin_innerRadial).symm

theorem quadMiddle_left :
    quadMiddle S' ≫ glueInBesideSurface S' =
      quadLeft S' innerRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (innerRadial.comp IncreasingMap.squeeze) extendsToOrigin_innerRadial
        inner_comp_squeeze_lt_innerRadial squeeze_comp_lt_inner_comp := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e : ∀ a : IncreasingMap, radialPunctured.{u} a ≫ radialPunctured IncreasingMap.squeeze ≫
      puncturedIncl = radialPunctured (a.comp IncreasingMap.squeeze) ≫ puncturedIncl := fun a => by
    rw [radialPunctured_comp, Category.assoc]
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (e _)
  · exact quadInr_congr (e _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadSecond_right :
    quadSecond hr ≫ glueOutBesideMarked hr =
      quadRight hr (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (innerRadial.comp IncreasingMap.squeeze) innerRadial
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze) squeeze_comp_lt_inner_comp
        inner_comp_squeeze_lt_innerRadial := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e₀ : radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) ≫
      radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) =
      radialPush hr (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze)) :=
    (radialPush_postcomp hr _ _ fixesNonpos_squeeze).symm.trans
      (congrArg (radialPush hr) (RadialDepth.ext rfl))
  fin_cases i
  · exact quadInr_congr e₀
  · exact quadInr_congr (ringOut_glueOut hr _)
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadMiddle_right :
    quadMiddle S' ≫ glueOutBesideMarked hr =
      quadRight hr IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
        (innerRadial.comp innerRadial) fixesNonpos_squeeze squeeze_lt_squeeze_comp_inner
        squeeze_comp_inner_lt_inner_comp := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e : ∀ a : IncreasingMap, radialPunctured a ≫ radialPunctured innerRadial ≫ punctureChart hr =
      radialPunctured (a.comp innerRadial) ≫ punctureChart hr := fun a => by
    rw [radialPunctured_comp, Category.assoc]
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (e _)
  · exact quadInr_congr (e _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadFirst_right :
    quadFirst S' ≫ glueOutBesideMarked hr = quadSecond hr ≫ glueInBesideSurface S' := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact quadInr_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact quadInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact quadInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The standard three layers.** -/
def markedLayers :
    DiskFunctor.ThreeLayers (C := coveringClass.{u}.Wide) (P := fun _ => True)
      ⟨markedPair (unmarked S') markedPlane, trivial⟩
      ⟨markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane, trivial⟩
      ⟨markedQuad (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) markedPlane,
        trivial⟩ where
  left := glueInBesideSurface S'
  right := glueOutBesideMarked hr
  first := quadFirst S'
  second := quadSecond hr
  middle := quadMiddle S'
  first_right := quadFirst_right hr
  leftPath := Path.Homotopic.Quotient.mk
    ((quadLeftPath S' (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
      squeeze_comp_inner_lt_inner_comp squeeze_lt_squeeze_comp_inner extendsToOrigin_innerRadial
      inner_comp_squeeze_lt_innerRadial squeeze_comp_lt_inner_comp).cast quadFirst_left
        quadMiddle_left)
  rightPath := Path.Homotopic.Quotient.mk
    ((quadRightPath hr (fixesNonpos_squeeze.comp fixesNonpos_squeeze) squeeze_comp_lt_inner_comp
      inner_comp_squeeze_lt_innerRadial fixesNonpos_squeeze squeeze_lt_squeeze_comp_inner
      squeeze_comp_inner_lt_inner_comp).cast (quadSecond_right hr) (quadMiddle_right hr))

end FactorizationHomology.Bridge

end
