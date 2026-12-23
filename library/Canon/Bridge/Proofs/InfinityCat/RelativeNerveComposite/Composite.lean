import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarConstruction
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Composite algebras in a relative nerve

An active pushforward followed by a cocone in the fibre over the corolla differs from the pushed
forward cocone by an invertible homotopy, and pushing the cocone along the maps onto the end
points gives such a factorisation. So the composite algebras of a relative nerve are given by the
composite sections.

## Main results

* `InfinityCat.exists_factorisation_iff`
* `InfinityCat.DeltaAlg.isComposite_sectionAlg_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.Bridge (diagramBase innerFibration_diagramBase)
open Canon (NerveSection MultiSimplex)

namespace InfinityCat

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

theorem isActive_eqToHom_comp_app {m : ℕ} {b b' b'' : ComposableArrows (MultiSimplex n)ᵒᵖ m}
    (h : b = b') (γ : b' ⟶ b'') (j : Fin (m + 1)) (hγ : MultiSimplex.IsActive (γ.app j).unop) :
    MultiSimplex.IsActive ((eqToHom h ≫ γ).app j).unop := by
  subst h
  rwa [eqToHom_refl, Category.id_comp]

/-- Pushing along active maps does not change the value at the corolla. -/
theorem pushValue_pushBase {m : ℕ} (t : Canon.RelativeNerve.Simplex F m)
    {b : ComposableArrows (MultiSimplex n)ᵒᵖ m} (α : t.base ⟶ b)
    (hα : MultiSimplex.IsActive (α.app (Fin.last m)).unop) :
    pushValue (Canon.RelativeNerve.pushBase t α) = pushValue t := by
  have e : α.app (Fin.last m) ≫ (MultiSimplex.endsMap (b.obj (Fin.last m)).unop).op =
      (MultiSimplex.endsMap (t.base.obj (Fin.last m)).unop).op :=
    Quiver.Hom.unop_inj (MultiSimplex.endsMap_comp hα)
  refine Eq.trans ?_ (congrArg (fun g => (F.map g).app _ (t.fibre (Fin.last m))) e)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _).symm

/-- A prism in a map out of the product with a triangle whose last two faces are active. -/
theorem hasActiveChains_of_faces {G : K ⊗ Δ[2] ⟶ Canon.relativeNerve F}
    (h₁ : HasActiveChains ((K ◁ stdSimplex.δ 1) ≫ G))
    (h₀ : HasActiveChains ((K ◁ stdSimplex.δ 0) ≫ G)) : HasActiveChains G := by
  refine hasActiveChains_of_edges fun e => ?_
  obtain ⟨κ, τ⟩ := e
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective τ
  have face : ∀ (i : Fin 3), HasActiveChains ((K ◁ stdSimplex.δ i) ≫ G) →
      g ≫ SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ i = g →
      MultiSimplex.IsActive ((G.app _ (κ, stdSimplex.objEquiv.symm g)).base.map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).unop := fun i hi e => by
    have h' := hi _ (κ, stdSimplex.objEquiv.symm (g ≫ SimplexCategory.σ (0 : Fin 2))) 0 1
      (Fin.zero_le _)
    rwa [show ((K ◁ stdSimplex.δ i) ≫ G).app _
        (κ, stdSimplex.objEquiv.symm (g ≫ SimplexCategory.σ (0 : Fin 2))) =
      G.app _ (κ, stdSimplex.objEquiv.symm g) from congrArg (G.app _)
        (Prod.ext rfl (stdSimplex.objEquiv.injective ((Category.assoc _ _ _).trans e)))] at h'
  by_cases hone : ∀ i, g.toOrderHom i ≠ 1
  · refine face 1 h₁ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact (show ∀ v : Fin 3, v ≠ 1 → (SimplexCategory.δ (1 : Fin 3)).toOrderHom
      ((SimplexCategory.σ (0 : Fin 2)).toOrderHom v) = v by decide) _ (hone i)
  by_cases hzero : ∀ i, g.toOrderHom i ≠ 0
  · refine face 0 h₀ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact (show ∀ v : Fin 3, v ≠ 0 → (SimplexCategory.δ (0 : Fin 3)).toOrderHom
      ((SimplexCategory.σ (0 : Fin 2)).toOrderHom v) = v by decide) _ (hzero i)
  obtain rfl : g = SimplexCategory.δ (2 : Fin 3) := by
    push Not at hone hzero
    obtain ⟨i, hi⟩ := hone
    obtain ⟨j, hj⟩ := hzero
    have hm := g.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
    have key : ∀ a b : Fin 3, a ≤ b → (∃ x : Fin 2, ![a, b] x = 1) → (∃ x : Fin 2, ![a, b] x = 0) →
        a = 0 ∧ b = 1 := by decide
    obtain ⟨ha, hb⟩ := key _ _ hm ⟨i, by fin_cases i <;> exact hi⟩ ⟨j, by fin_cases j <;> exact hj⟩
    fin_cases l
    exacts [ha, hb]
  let z : (K ⊗ Δ[2] : SSet.{u}) _⦋2⦌ := (K.σ 1 κ, stdSimplex.objEquiv.symm (𝟙 _))
  have key₁ : MultiSimplex.IsActive
      ((G.app _ z).base.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))).unop := by
    have h' := h₁ _ ((K.δ 1 (K.σ 1 κ)), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 0 1 (Fin.zero_le _)
    rw [show ((K ◁ stdSimplex.δ 1) ≫ G).app _ (K.δ 1 (K.σ 1 κ), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (G.app _ z).pull (SimplexCategory.δ 1) from
        (congrArg (G.app _) (show (K ◁ stdSimplex.δ 1).app (op ⦋1⦌)
            (K.δ 1 (K.σ 1 κ), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (K ⊗ Δ[2]).map (SimplexCategory.δ 1).op z from Prod.ext rfl
            (stdSimplex.ext _ _ fun _ => rfl))).trans
        (NatTrans.naturality_apply G (SimplexCategory.δ 1).op z)] at h'
    exact h'
  have key₀ : MultiSimplex.IsActive
      ((G.app _ z).base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).unop := by
    have h' := h₀ _ ((K.δ 0 (K.σ 1 κ)), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 0 1 (Fin.zero_le _)
    rw [show ((K ◁ stdSimplex.δ 0) ≫ G).app _ (K.δ 0 (K.σ 1 κ), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (G.app _ z).pull (SimplexCategory.δ 0) from
        (congrArg (G.app _) (show (K ◁ stdSimplex.δ 0).app (op ⦋1⦌)
            (K.δ 0 (K.σ 1 κ), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (K ⊗ Δ[2]).map (SimplexCategory.δ 0).op z from Prod.ext rfl
            (stdSimplex.ext _ _ fun _ => rfl))).trans
        (NatTrans.naturality_apply G (SimplexCategory.δ 0).op z)] at h'
    exact h'
  rw [show G.app _ (κ, stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3))) =
    (G.app _ z).pull (SimplexCategory.δ 2) from
      (congrArg (G.app _) (show (κ, stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3))) =
          (K ⊗ Δ[2]).map (SimplexCategory.δ 2).op z from
            Prod.ext (δ_comp_σ_succ_apply (i := 1) κ).symm
        (stdSimplex.objEquiv.injective (Category.comp_id _).symm))).trans
      (NatTrans.naturality_apply G (SimplexCategory.δ 2).op z)]
  refine MultiSimplex.IsActive.of_comp key₀ ?_
  exact (congrArg (fun f => MultiSimplex.IsActive (Quiver.Hom.unop f))
    ((G.app _ z).base.map_comp (homOfLE _) (homOfLE _))).mp key₁

/-- The square onto the triangle which collapses one side to the last vertex. -/
def collapseSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun p => stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    (show Fin _ →o Fin 3 from
      (⟨fun v => if v.1 = 1 then 2 else v.2.castSucc, by decide⟩ : Fin 2 × Fin 2 →o Fin 3).comp
        ((stdSimplex.objEquiv p.1).toOrderHom.prod (stdSimplex.objEquiv p.2).toOrderHom)))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The prism between two faces of the product with a triangle. -/
noncomputable def collapsePrism (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[2] :=
  (α_ _ _ _).hom ≫ K ◁ collapseSquare

theorem ι₀_collapsePrism : ι₀ ≫ collapsePrism K = K ◁ stdSimplex.δ 1 := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
  refine stdSimplex.ext _ _ fun i => ?_
  exact (show ∀ v : Fin 2,
      (if v = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) = (1 : Fin 3).succAbove v by decide)
    ((stdSimplex.objEquiv w).toOrderHom i)

theorem ι₁_collapsePrism : ι₁ ≫ collapsePrism K = K ◁ stdSimplex.δ 0 := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
  refine stdSimplex.ext _ _ fun i => ?_
  exact (show ∀ v : Fin 2,
      (if v = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) = (0 : Fin 3).succAbove v by decide)
    ((stdSimplex.objEquiv w).toOrderHom i)

theorem ι₁_whiskerRight_collapsePrism :
    ι₁ ▷ Δ[1] ≫ collapsePrism K = fst _ _ ≫ ι₁ ≫ K ◁ stdSimplex.δ 0 := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
  exact stdSimplex.ext _ _ fun i => rfl

/-- A map constant at a vertex, as a map out of an interval. -/
theorem snd_comp_yonedaEquiv_symm_id {X W : SSet.{u}} (x : X _⦋0⦌) :
    snd W Δ[1] ≫ yonedaEquiv.symm (Edge.id x).edge = SSet.const x :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun w =>
    (X.map_comp_apply _ (stdSimplex.objEquiv w.2).op x).symm.trans
      (congrArg (fun θ => X.map θ x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

variable [hF : ∀ c, Quasicategory (F.obj c)]

/-- An active pushforward followed by a map into the fibre over the corolla moves the long face,
pushed forward, to that map by an invertible homotopy. -/
theorem exists_homotopy_of_factorisation {G : K ⊗ Δ[2] ⟶ Canon.relativeNerve F}
    (hG : HasActiveChains G)
    (h₂ : IsActivePushforward (diagramBase F) ((K ◁ stdSimplex.δ 2) ≫ G)) :
    ∃ L : SSet.Homotopy ((K ◁ stdSimplex.δ 1) ≫ pushToOne G hG)
      ((K ◁ stdSimplex.δ 0) ≫ pushToOne G hG),
      L.IsInvertible ∧ L.h = collapsePrism K ≫ pushToOne G hG := by
  refine ⟨SSet.Homotopy.ofCylinder (collapsePrism K ≫ pushToOne G hG)
    (by rw [← Category.assoc, ι₀_collapsePrism]) (by rw [← Category.assoc, ι₁_collapsePrism]),
    ?_, rfl⟩
  rintro ⟨v, sv⟩
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective sv
  match b with
  | 0 =>
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_pushToOne hG
      (K.map (SimplexCategory.σ 0).op v, stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)))
      ((isCoCartesianEdge_diagramBase_iff _).1 ?_))
    · exact congrArg ((pushToOne G hG).app _)
        (Prod.ext rfl (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    · refine (congrArg (IsCoCartesianEdge (diagramBase F)) ?_).mp (h₂ v).1
      exact congrArg (G.app _) (Prod.ext (congrArg (fun θ => K.map θ v) (Quiver.Hom.unop_inj
        (Subsingleton.elim _ _))) (stdSimplex.ext _ _ fun i => rfl))
  | 1 =>
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_σ
      ((pushToOne G hG).app _ ((v, stdSimplex.obj₀Equiv.symm 2) : (K ⊗ Δ[2] : SSet.{u}) _⦋0⦌)))
    refine (σ_naturality_apply (pushToOne G hG) 0 _).symm.trans
      (congrArg ((pushToOne G hG).app _) ?_)
    exact Prod.ext rfl (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)

/-! ### The factorisation given by the maps onto the end points -/

variable {I : Fin n → SimplexCategory}
  (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F)
  (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)

/-- A degeneracy of the interval, as a functor. -/
abbrev collapseFunctor (i : Fin 2) : Fin 3 ⥤ Fin 2 :=
  (SimplexCategory.σ i).toOrderHom.monotone.functor

/-- The chains in `(Δⁿ)ᵒᵖ` under the cocone on the factorisations. -/
abbrev coconeBase : Fin 2 × (DeltaN.ActCell ξ)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ :=
  DeltaN.ActCell.coconeFunctor ξ ⋙ (Over.forget (I : MultiSimplex n)).op

/-- Restricting a pair of chains along a map of simplices in the first factor. -/
theorem prod'_comp_prod_of_eq {J D : Type*} [Category* J] [Category* D] {a b c : SimplexCategory}
    (f : a ⟶ b) (h : b ⟶ c) (g : a ⟶ c) (σ : Fin (a.len + 1) ⥤ J)
    (T : Fin (c.len + 1) × J ⥤ D) (e : f ≫ h = g) :
    (SimplexCategory.toCat.map f).toFunctor.prod' σ ⋙
        (h.toOrderHom.monotone.functor.prod (𝟭 J) ⋙ T) =
      (SimplexCategory.toCat.map g).toFunctor.prod' σ ⋙ T := by
  subst e
  rfl

/-- The transformation from the first collapse to the second. -/
def collapseTransform : collapseFunctor 0 ⟶ collapseFunctor 1 where
  app i := homOfLE ((show ∀ i : Fin 3, (SimplexCategory.σ (0 : Fin 2)).toOrderHom i ≤
    (SimplexCategory.σ (1 : Fin 2)).toOrderHom i by decide) i)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The cocone on the factorisations, pushed along the active maps at the middle vertex. -/
def factorisation : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ Canon.relativeNerve F :=
  pushNerve (A := (collapseFunctor 0).prod (𝟭 _) ⋙ coconeBase ξ)
    (B := (collapseFunctor 1).prod (𝟭 _) ⋙ coconeBase ξ)
    (Functor.whiskerRight (NatTrans.prod collapseTransform (𝟙 (𝟭 _))) (coconeBase ξ))
    { app := fun _ => ↾fun x => Functor.prod'
        (SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor x.1
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
    ((_ ◁ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫
      nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s)
    fun _ _ => rfl

omit hF in
theorem isCocartesianEdge_pushBase (t : Canon.RelativeNerve.Simplex F 1)
    {b : ComposableArrows (MultiSimplex n)ᵒᵖ 1} (α : t.base ⟶ b)
    (ht : Canon.RelativeNerve.IsCocartesianEdge t) :
    Canon.RelativeNerve.IsCocartesianEdge (Canon.RelativeNerve.pushBase t α) :=
  isEquivalenceEdge_mk'_app ht (F.map (α.app 1))

omit hF in
theorem σ_δ_one : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ ∧
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ ∧
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ :=
  ⟨SimplexCategory.δ_comp_σ_succ (i := 0), SimplexCategory.δ_comp_σ_self (i := 1),
    SimplexCategory.δ_comp_σ_self (i := 0)⟩

omit hF in
theorem δ_one_factorisation : (_ ◁ stdSimplex.δ 1) ≫ factorisation s ξ =
    nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨c, τ⟩ => ?_
  refine Eq.trans ?_ (Canon.RelativeNerve.pushBase_id _)
  refine Canon.RelativeNerve.pushBase_congr ?_ ?_ fun j => ?_
  · exact prod'_comp_prod_of_eq _ _ _ c (coconeBase ξ) ((Category.assoc _ _ _).trans
      ((congrArg (stdSimplex.objEquiv τ ≫ ·) σ_δ_one.2.1).trans (Category.comp_id _)))
  · exact congrArg ((nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s).app m) (Prod.ext rfl
      (stdSimplex.objEquiv.injective ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) σ_δ_one.1).trans (Category.comp_id _)))))
  · refine (Canon.RelativeNerve.eqToHom_comp_app_heq _ _ j).trans ?_
    have key : ∀ (p p' p'' : Fin 2), p = p'' → p' = p'' → ∀ (a : (DeltaN.ActCell ξ)ᵒᵖ) (q : p ⟶ p'),
        (coconeBase ξ).map (X := (p, a)) (Y := (p', a)) (q, 𝟙 a) ≍
          𝟙 ((coconeBase ξ).obj (p'', a)) := by
      rintro p p' p'' rfl rfl a q
      obtain rfl : q = 𝟙 _ := Subsingleton.elim _ _
      exact heq_of_eq ((coconeBase ξ).map_id _)
    exact key _ _ ((stdSimplex.objEquiv τ).toOrderHom j)
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom _) σ_δ_one.1)
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom _) σ_δ_one.2.1) _ _

theorem isActivePushforward_factorisation :
    IsActivePushforward (diagramBase F) ((_ ◁ stdSimplex.δ 2) ≫ factorisation s ξ) := fun k => by
  refine ⟨(isCoCartesianEdge_diagramBase_iff _).2 ?_, fun i => ?_⟩
  · refine isCocartesianEdge_pushBase _ _ ((isCoCartesianEdge_diagramBase_iff _).1 ?_)
    refine (congrArg (IsCoCartesianEdge (diagramBase F)) ?_).mp (isCoCartesianEdge_σ_zero
      (innerFibration_diagramBase hF) ((nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s).app
        (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)))
    refine (σ_naturality_apply (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s)
      0 _).symm.trans
      (congrArg ((nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s).app _) ?_)
    exact Prod.ext (congrArg (fun θ => (nerve (DeltaN.ActCell ξ)ᵒᵖ).map θ k) (Quiver.Hom.unop_inj
      (Subsingleton.elim _ _))) (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  · exact DeltaN.ActCell.isActive_coconeFunctor_map ξ _ i

omit hF in
theorem hasActiveChains_δ_zero_factorisation :
    HasActiveChains ((_ ◁ stdSimplex.δ 0) ≫ factorisation s ξ) := fun _ _ _ _ _ =>
  DeltaN.ActCell.isActive_coconeFunctor_map ξ _

omit hF in
theorem pushToOne_δ_zero_factorisation :
    pushToOne ((_ ◁ stdSimplex.δ 0) ≫ factorisation s ξ)
      (hasActiveChains_δ_zero_factorisation s ξ) = pushedBar s ξ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨c, τ⟩ => ?_
  refine (pushValue_pushBase _ _ ?_).trans (congrArg pushValue ?_)
  · exact isActive_eqToHom_comp_app _ _ _ (DeltaN.ActCell.isActive_coconeFunctor_map ξ _)
  · exact congrArg ((nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s).app m) (Prod.ext rfl
      (stdSimplex.objEquiv.injective ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) σ_δ_one.2.2).trans (Category.comp_id _)))))

omit hF in
theorem δ_zero_factorisation_diagramBase :
    ((_ ◁ stdSimplex.δ 0) ≫ factorisation s ξ) ≫ diagramBase F =
      SSet.const (NDelta.corolla.{u} n) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨c, τ⟩ => ?_
  refine (congrArg (fun w : ComposableArrows (Over (DeltaN.of.{u} I))ᵒᵖ m.unop.len =>
    w ⋙ (HigherCat.Bridge.overDown I).op ⋙ (Over.forget (I : MultiSimplex n)).op ⋙
      (DeltaN.lift.{u} n).op)
    (prod'_comp_transformationFunctor_one (DeltaN.ActCell.cocone ξ).ι
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv τ ≫ SimplexCategory.δ (0 : Fin 3) ≫
        SimplexCategory.σ (1 : Fin 2))).toFunctor) (fun a => ?_) c)).trans ?_
  · exact (show ∀ v : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom v) = 1 by decide) _
  · exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- A cocone of the values factors through an active pushforward and a colimit cocone in the
underlying infinity-category exactly when its pushforward is a colimit cylinder. -/
theorem exists_factorisation_iff :
    (∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ Canon.relativeNerve F)
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n (diagramBase F) : SSet.{u}))
      (x : (deltaUnderlying n (diagramBase F) : SSet.{u}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s ∧
        IsActivePushforward (diagramBase F) ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
          (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n (diagramBase F)).ι ∧
            IsColimitCocone h x) ↔
      ∃ x, IsColimitCylinder (pushedBar s ξ) x := by
  let e := fibreValueIso F (MultiSimplex.one n)
  constructor
  · rintro ⟨G, h, x, e₁, e₂, e₀, hx⟩
    have hh : HasActiveChains (h ≫ (deltaUnderlying n (diagramBase F)).ι) := fun m y i j hij => by
      have hb := HigherCat.Bridge.base_eq_const (h ≫ (deltaUnderlying n (diagramBase F)).ι) _
        ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (fibre_ι_comp _ _)).trans
          (SSet.comp_const _ _))) m y
      have hm : ∀ {b : ComposableArrows (MultiSimplex n)ᵒᵖ m.unop.len},
          b = (Functor.const _).obj (op (MultiSimplex.one n)) →
            MultiSimplex.IsActive (b.map (homOfLE hij)).unop := by
        rintro b rfl
        exact MultiSimplex.isActive_id _
      exact hm hb
    have hG := hasActiveChains_of_faces (e₁.symm ▸ hasActiveChains_nerveCocone s ξ) (e₀.symm ▸ hh)
    obtain ⟨L, hL, hLh⟩ := exists_homotopy_of_factorisation hG e₂
    have ha : (_ ◁ stdSimplex.δ 1) ≫ pushToOne G hG = pushedBar s ξ :=
      (comp_pushToOne _ _ _).trans (pushToOne_congr e₁ _ _)
    have hc : (_ ◁ stdSimplex.δ 0) ≫ pushToOne G hG = h ≫ e.hom :=
      (comp_pushToOne _ _ _).trans ((pushToOne_congr e₀ _ hh).trans (pushToOne_fibre_ι h hh))
    have hx' : IsColimitCylinder (h ≫ e.hom) (e.hom.app _ x) :=
      isColimitCocone_iff_isColimitCylinder.1 (hx.comp_iso e)
    refine ⟨e.hom.app _ x, ?_⟩
    rw [← ha]
    refine (IsColimitCylinder.iff_of_homotopy L hL (Edge.id _)
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Edge.id_edge _).symm
        (isEquivalenceEdge_σ _)) ?_).2 (hc ▸ hx')
    refine Eq.trans ?_ (snd_comp_yonedaEquiv_symm_id _).symm
    rw [hLh, ← Category.assoc, ι₁_whiskerRight_collapsePrism, Category.assoc, Category.assoc, hc]
    exact (congrArg (fst _ _ ≫ ·) (hx.comp_iso e).1).trans (SSet.comp_const _ _)
  · rintro ⟨x, hx⟩
    let h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n (diagramBase F) : SSet.{u}) :=
      Subcomplex.lift ((_ ◁ stdSimplex.δ 0) ≫ factorisation s ξ)
        (range_le_fibre _ _ _ (δ_zero_factorisation_diagramBase s ξ))
    have hh : h ≫ e.hom = pushedBar s ξ :=
      (pushToOne_fibre_ι h (hasActiveChains_δ_zero_factorisation s ξ)).symm.trans
        (pushToOne_δ_zero_factorisation s ξ)
    refine ⟨factorisation s ξ, h, e.inv.app _ x, δ_one_factorisation s ξ,
      isActivePushforward_factorisation s ξ, rfl, ?_⟩
    rw [← hh] at hx
    refine (isColimitCocone_comp_iso_iff e.hom h _).1 ?_
    rw [show e.hom.app _ (e.inv.app (op ⦋0⦌) x) = x from
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) x]
    exact isColimitCocone_iff_isColimitCylinder.2 hx

/-- The pushed forward cocone is a colimit cylinder exactly when the bar construction is. -/
theorem exists_isColimitCylinder_pushedBar_iff :
    (∃ x, IsColimitCylinder (pushedBar s ξ) x) ↔
      ∃ x, IsColimitCylinder (Canon.barMap s (DeltaN.ActCell.corollaMap.{u} ξ)) x := by
  let i := (DeltaN.ActCell.nerveIso ξ).inv
  refine exists_congr fun x => ?_
  rw [← nerveIso_pushedBar]
  constructor
  · intro h
    obtain ⟨H, hH, -⟩ := h.exists_homotopy
    exact (IsColimitCylinder.precomp_iff_rightAnodyne (by rw [← hH, H.h₁]) i
      (rightAnodyne.of_isIso i)).2 h
  · intro h
    obtain ⟨H, hH, -⟩ := h.exists_homotopy
    have h₁ : ι₁ ≫ pushedBar s ξ = SSet.const x := by
      refine (cancel_epi i).1 ?_
      rw [← ι₁_comp_assoc, ← hH, H.h₁, SSet.comp_const]
    exact (IsColimitCylinder.precomp_iff_rightAnodyne h₁ i (rightAnodyne.of_isIso i)).1 h

/-- With good relative tensor products in every direction the composite algebras in a relative
nerve are the composite sections. -/
theorem DeltaAlg.isComposite_sectionAlg_iff [hm : IsDeltaMonoidal n (diagramBase F)]
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase F) k r → HasGoodRelativeTensorProducts r) :
    DeltaAlg.IsComposite (diagramBase F) I (sectionAlg s) ↔
      s.PreservesCocartesian (MultiSimplex.inert n) ∧ Canon.IsCompositeAlgebra s := by
  have key : ∀ φ : MultiSimplex.one n ⟶ (I : MultiSimplex n),
      (∃ x, IsColimitCylinder (Canon.barMap s φ) x) ↔
      ∃ (x : (F.obj (op (MultiSimplex.one n))) _⦋0⦌)
        (H : SSet.Homotopy (ι₀ ≫ Canon.barMap s φ) (SSet.const x)), H.h = Canon.barMap s φ ∧
          IsColimitCocone_o (coconeSpace_o.ofHomotopy H) := fun φ =>
    exists_congr fun x => ⟨fun h => h.exists_homotopy, fun ⟨H, e, h⟩ => ⟨_, H, e, h⟩⟩
  refine ⟨fun h => ⟨(isDeltaAlg_sectionAlg_iff s).1 h.2.2.1, fun φ => ?_⟩,
    fun h => ⟨hm, hgood, (isDeltaAlg_sectionAlg_iff s).2 h.1, fun ξ => ?_⟩⟩
  · let ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of.{u} I := φ
    exact (key φ).1 ((exists_isColimitCylinder_pushedBar_iff s ξ).1
      ((exists_factorisation_iff s ξ).1 (h.2.2.2 ξ)))
  · exact (exists_factorisation_iff s ξ).2 ((exists_isColimitCylinder_pushedBar_iff s ξ).2
      ((key _).2 (h.2 (DeltaN.ActCell.corollaMap.{u} ξ))))

end InfinityCat
