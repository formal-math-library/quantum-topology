import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveFactorisation
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeMaps
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.UnderlyingPushforward
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Active pushforwards of cones

A cone of active morphisms whose cylinder factors as an active pushforward followed by a cone in the
fibre over the corolla is pushed forward, as a diagram on the cone, to that cone.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isUnderlyingPushforward_coneDesc`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C K : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- Degenerate edges are active. -/
theorem isActiveEdge_σ (v : (NDelta.{u} n) _⦋0⦌) :
    NDelta.IsActiveEdge ((NDelta.{u} n).σ 0 v) := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective v
  exact fun _ => ⟨rfl, rfl⟩

/-- The cylinder on the cylinder of `K` maps onto the prism on `K`, such that the ends of the second
cylinder are the faces opposite to the vertices `1` and `0`, the start of the first is the face
opposite to the vertex `2`, and the end of the first is collapsed to the vertex `2`. -/
theorem exists_collapse (K : SSet.{u}) : ∃ c : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[2],
    ι₀ ≫ c = K ◁ stdSimplex.δ 1 ∧ ι₁ ≫ c = K ◁ stdSimplex.δ 0 ∧
      (ι₀ : K ⟶ _) ▷ Δ[1] ≫ c = K ◁ stdSimplex.δ 2 ∧
        (ι₁ : K ⟶ _) ▷ Δ[1] ≫ c = fst _ _ ≫ ι₁ ≫ K ◁ stdSimplex.δ 0 := by
  let f : Fin 2 × Fin 2 →o Fin 3 := ⟨fun v => if v.1 = 1 then 2 else v.2.castSucc, by decide⟩
  refine ⟨(α_ _ _ _).hom ≫ K ◁ mapOfPair f, ?_, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
    exact SSet.stdSimplex.ext _ _ fun i => (show ∀ v : Fin 2, f (v, 0) = (1 : Fin 3).succAbove v
      by decide) ((stdSimplex.objEquiv w).toOrderHom i)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
    exact SSet.stdSimplex.ext _ _ fun i => (show ∀ v : Fin 2, f (v, 1) = (0 : Fin 3).succAbove v
      by decide) ((stdSimplex.objEquiv w).toOrderHom i)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
    exact SSet.stdSimplex.ext _ _ fun i => (show ∀ v : Fin 2, f (0, v) = (2 : Fin 3).succAbove v
      by decide) ((stdSimplex.objEquiv w).toOrderHom i)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨v, w⟩ => Prod.ext rfl ?_
    exact SSet.stdSimplex.ext _ _ fun i => rfl

/-- **Pushing a cone forward.** A factorisation of the cylinder of a cone `F` as an active
pushforward followed by a cone in the fibre over the corolla pushes `F` forward to that cone. -/
theorem isUnderlyingPushforward_coneDesc {F : cone K ⟶ C} (hp : InnerFibration p) {G : K ⊗ Δ[2] ⟶ C}
    {h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})} {x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌}
    (h₁ : K ◁ stdSimplex.δ 1 ≫ G = pushout.inl _ _ ≫ F)
    (h₂ : IsActivePushforward p (K ◁ stdSimplex.δ 2 ≫ G))
    (h₀ : K ◁ stdSimplex.δ 0 ≫ G = h ≫ (deltaUnderlying n p).ι) (hx : ι₁ ≫ h = const x)
    (hF : F.app _ (coneVertex K) = x.1) :
    IsUnderlyingPushforward p F (coneDesc h x hx) := by
  obtain ⟨c, c₁, c₀, c₂, c₃⟩ := exists_collapse K
  have isPushout := IsPushout.of_hasPushout (ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K)
  have sq := isPushout.map (tensorRight (Δ[1] : SSet.{u}))
  have hx' : const x ≫ (deltaUnderlying n p).ι = (const x.1 : K ⟶ C) := const_comp _ _
  have cond : (tensorRight Δ[1]).map (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ c ≫ G =
      (tensorRight Δ[1]).map (stdSimplex.isTerminalObj₀.from K) ≫ const x.1 := by
    change ι₁ ▷ Δ[1] ≫ c ≫ G = _
    rw [reassoc_of% c₃, h₀, reassoc_of% hx, hx', comp_const, comp_const]
  let H : cone K ⊗ Δ[1] ⟶ C := sq.desc (c ≫ G) (const x.1) cond
  have Hl : pushout.inl _ _ ▷ Δ[1] ≫ H = c ≫ G := sq.inl_desc _ _ cond
  have Hr : conePoint K ▷ Δ[1] ≫ H = const x.1 := sq.inr_desc _ _ cond
  have Hv : lift (const (coneVertex K)) (𝟙 Δ[1]) ≫ H = const x.1 := by
    rw [← comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← conePoint_eq_const,
      ← lift_whiskerRight_assoc, Hr, comp_const]
  have hpt : ∀ g : cone K ⟶ C, conePoint K ≫ g = const x.1 → g.app _ (coneVertex K) = x.1 :=
    fun g hg => (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)).trans (SSet.const_app_vertex _ _)
  refine ⟨H, fun v => ?_, cone_hom_ext ?_ (Eq.trans (hpt _ ?_) hF.symm), cone_hom_ext ?_
    ((hpt _ ?_).trans (congrArg Subtype.val (coneDesc_coneVertex h x hx)).symm)⟩
  · obtain ⟨k, rfl⟩ | rfl := eq_coneBase_or_eq_coneVertex v
    · have e : lift (const ((coneBase K).app _ k)) (𝟙 Δ[1]) ≫ H =
          lift (const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ G := by
        rw [← reassoc_of% c₂, ← Hl, ← comp_whiskerRight_assoc, ← coneBase, lift_whiskerRight_assoc,
          const_comp]
      rw [e]
      exact h₂ k
    · have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
      rw [Hv, yonedaEquiv_const_one, σ_naturality_apply]
      exact ⟨isCoCartesianEdge_σ hp _, isActiveEdge_σ _⟩
  · rw [← ι₀_comp_assoc, Hl, reassoc_of% c₁, h₁]
  · rw [← ι₀_comp_assoc, Hr, comp_const]
  · rw [← ι₁_comp_assoc, Hl, reassoc_of% c₀, h₀, inl_coneDesc_assoc]
  · rw [← ι₁_comp_assoc, Hr, comp_const]

end ComparisonTheorems.CompositeAlgebra
