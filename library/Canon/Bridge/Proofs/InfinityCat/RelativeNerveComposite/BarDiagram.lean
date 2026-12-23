import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarCofinal
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarConstruction
import Canon.InfinityCat.ActivePushforward
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Active pushforwards of the two-sided bar construction in a relative nerve

An active pushforward of the two-sided bar construction of a section over the cellular maps into
`[2]` is, at the corolla, the bar diagram of the section up to equivalence.

## Main results

* `InfinityCat.barChains`
* `InfinityCat.areEquivalentMaps_barDiagram`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.Bridge (diagramBase downFunctor base_eq_const)
open Canon (NerveSection MultiSimplex)

namespace InfinityCat

/-- The chains of simplices in the two universes. -/
def simplicesIso : NDelta.{u} 1 ≅ SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex 1)ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ (downFunctor.{u} 1).op⟩
      invFun := fun y => y.down ⋙ (DeltaN.lift.{u} 1).op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The two-sided bar construction, into the nerve of the bar index of the long edge. -/
def barChains : NDelta.{u} 1 ⟶
    SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.BarIndex MultiSimplex.longEdge)ᵒᵖ) :=
  simplicesIso.hom ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap barSimplices.op)

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

/-- The chains of a cylinder are active when those of its ends and components are. -/
theorem hasActiveChains_cylinder {G : K ⊗ Δ[1] ⟶ Canon.relativeNerve F}
    (h₀ : HasActiveChains (ι₀ ≫ G)) (h₁ : HasActiveChains (ι₁ ≫ G))
    (hv : ∀ k : K _⦋0⦌, MultiSimplex.IsActive ((G.app _ (K.σ 0 k,
      stdSimplex.objEquiv.symm (𝟙 _))).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))).unop) :
    HasActiveChains G := by
  refine hasActiveChains_of_edges fun e => ?_
  obtain ⟨f, τ, rfl⟩ : ∃ (f : K _⦋1⦌) (τ : (Δ[1] : SSet.{u}) _⦋1⦌),
      e = ((f, τ) : (K ⊗ Δ[1]) _⦋1⦌) := ⟨e.1, e.2, rfl⟩
  let τ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ := stdSimplex.objEquiv τ
  have hτ : τ'.toOrderHom 0 ≤ τ'.toOrderHom 1 := τ'.toOrderHom.monotone (Fin.zero_le _)
  rcases (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
        Fin.forall_fin_two.2 ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩ :
      ∀ a b : Fin 2, (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1))
      (τ'.toOrderHom 0) (τ'.toOrderHom 1) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have e' : ι₀.app _ f = ((f, τ) : (K ⊗ Δ[1]) _⦋1⦌) := Prod.ext rfl (stdSimplex.ext _ _
      (Fin.forall_fin_two.2 ⟨ha.symm, hb.symm⟩))
    rw [← e']
    exact h₀ _ f 0 1 (Fin.zero_le _)
  · let t : (K ⊗ Δ[1]) _⦋2⦌ :=
      (K.σ (1 : Fin 2) f, stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
    let T := G.app _ t
    have d : ∀ i : Fin 3, G.app _ ((K ⊗ Δ[1]).δ i t) = T.pull (SimplexCategory.δ i) :=
      fun i => NatTrans.naturality_apply G (SimplexCategory.δ i).op t
    have e₁ : (K ⊗ Δ[1]).δ 1 t = (f, τ) := Prod.ext (δ_comp_σ_self_apply (i := (1 : Fin 2)) f)
      (stdSimplex.ext _ _ (Fin.forall_fin_two.2 ⟨ha.symm, hb.symm⟩))
    have e₂ : (K ⊗ Δ[1]).δ 2 t = ι₀.app _ f :=
      Prod.ext (δ_comp_σ_succ_apply (i := (1 : Fin 2)) f) (stdSimplex.ext _ _
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    have e₀ : (K ⊗ Δ[1]).δ 0 t = (K.σ 0 (K.δ 0 f), stdSimplex.objEquiv.symm (𝟙 _)) :=
      Prod.ext (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl f)
        (stdSimplex.ext _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    have a₂ := h₀ _ f 0 1 (Fin.zero_le _)
    replace a₂ : MultiSimplex.IsActive
        ((G.app _ ((K ⊗ Δ[1]).δ 2 t)).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))).unop := by
      rw [e₂]
      exact a₂
    have a₀ : MultiSimplex.IsActive
        ((G.app _ ((K ⊗ Δ[1]).δ 0 t)).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))).unop := by
      rw [e₀]
      exact hv _
    rw [d] at a₀ a₂
    rw [← e₁, d]
    show MultiSimplex.IsActive (T.base.map (homOfLE (Fin.zero_le (2 : Fin 3)))).unop
    rw [show (homOfLE (Fin.zero_le (2 : Fin 3))) =
      homOfLE (Fin.zero_le (1 : Fin 3)) ≫ homOfLE (show (1 : Fin 3) ≤ 2 by decide) from rfl,
      T.base.map_comp, unop_comp]
    intro i
    exact ⟨(congrArg _ (a₀ i).1).trans (a₂ i).1, (congrArg _ (a₀ i).2).trans (a₂ i).2⟩
  · rw [ha, hb] at hτ
    exact absurd hτ (by decide)
  · have e' : ι₁.app _ f = ((f, τ) : (K ⊗ Δ[1]) _⦋1⦌) := Prod.ext rfl (stdSimplex.ext _ _
      (Fin.forall_fin_two.2 ⟨ha.symm, hb.symm⟩))
    rw [← e']
    exact h₁ _ f 0 1 (Fin.zero_le _)

variable {F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}} [∀ c, Quasicategory (F.obj c)]

/-- An active pushforward of the bar construction of a section is its bar diagram up to
equivalence. -/
theorem areEquivalentMaps_barDiagram (s : NerveSection cellularChains F)
    (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (diagramBase F) : SSet.{u}))
    (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ Canon.relativeNerve F)
    (hG : IsActivePushforward (diagramBase F) G) (h₀ : ι₀ ≫ G = NDelta.bar ≫ cellAlg s)
    (h₁ : ι₁ ≫ G = d ≫ (deltaUnderlying 1 (diagramBase F)).ι) :
    AreEquivalentMaps (barChains ≫ Canon.barDiagram s)
      (d ≫ (fibreValueIso F (MultiSimplex.one 1)).hom) := by
  have a₀ : HasActiveChains (NDelta.bar.{u} ≫ cellAlg s) := fun _ _ _ _ _ i =>
    ⟨rfl, DeltaN.barFun_last _⟩
  have a₁ : HasActiveChains (d ≫ (deltaUnderlying 1 (diagramBase F)).ι) := fun m x i j h => by
    have key : ∀ (b : ComposableArrows (MultiSimplex 1)ᵒᵖ m.unop.len),
        b = (Functor.const _).obj (op (MultiSimplex.one 1)) →
          MultiSimplex.IsActive (b.map (homOfLE h)).unop := by
      rintro _ rfl
      exact MultiSimplex.isActive_id _
    exact key _ (base_eq_const _ _ (fibre_ι_comp _ _) m (d.app m x))
  have hv : ∀ k : (NDelta.{u} 1) _⦋0⦌, SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G) =
      G.app _ ((NDelta.{u} 1).σ 0 k, stdSimplex.objEquiv.symm (𝟙 _)) := fun k =>
    congrArg (G.app _) (Prod.ext (congrArg (fun g => (NDelta.{u} 1).map g k)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))) rfl)
  have hact : HasActiveChains G :=
    hasActiveChains_cylinder (by rw [h₀]; exact a₀) (by rw [h₁]; exact a₁) fun k =>
      hv k ▸ (hG k).2
  refine AreEquivalentMaps.of_homotopy (Homotopy.ofCylinder (pushToOne G hact) ?_ ?_) ?_
  · rw [comp_pushToOne, pushToOne_congr h₀ _ a₀]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact pushValue_ofSectionApp s _
  · rw [comp_pushToOne, pushToOne_congr h₁ _ a₁]
    exact pushToOne_fibre_ι d a₁
  · refine (isInvertibleTransformation_iff_isInvertible _).1 fun k => ?_
    rw [isInvertibleEdge_iff_isEquivalenceEdge]
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl (isEquivalenceEdge_pushToOne hact _
      ((isCoCartesianEdge_diagramBase_iff _).1 (hG k).1))

end InfinityCat
