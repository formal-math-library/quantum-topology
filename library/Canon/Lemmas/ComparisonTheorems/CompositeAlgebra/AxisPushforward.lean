import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.WeakOperadicColimit
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges

/-!
# Active pushforwards in two steps

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration.  An active pushforward of a diagram to the
corolla can be formed in two steps: first in all directions but one, and then in the remaining
direction, in the pullback of `p` along the axis.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_comp_isActivePushforward`: composites.
* `ComparisonTheorems.CompositeAlgebra.IsAxisPushforward.exists_isActivePushforward`: the two steps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {n : ℕ} {C D L : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- The inclusion of an axis keeps active edges. -/
theorem isActiveEdge_incl (k : Fin n) {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsActiveEdge e) :
    NDelta.IsActiveEdge ((NDelta.incl k).app _ e) := by
  intro j
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌ →
      IsActiveMap (G.map (f.unop 0)) := by
    rintro _ (rfl | rfl)
    · exact he 0
    · exact ⟨rfl, rfl⟩
  refine h (DeltaN.inclFactor k j) ?_
  unfold DeltaN.inclFactor
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two composable active pushforwards have an active pushforward as composite. -/
theorem exists_comp_isActivePushforward [Quasicategory C] {a b : L ⊗ Δ[1] ⟶ C}
    (ha : IsActivePushforward p a) (hb : IsActivePushforward p b) (hab : ι₁ ≫ a = ι₀ ≫ b) :
    ∃ c : L ⊗ Δ[1] ⟶ C, IsActivePushforward p c ∧ ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b := by
  have hp : InnerFibration p := innerFibration_of_quasicategory_nerve p
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have := (quasicategory_iff_of_isTerminal (p := stdSimplex.isTerminalObj₀.from C)
    stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨σ, hσ₂, hσ₀, -⟩ := exists_prism_over (q := stdSimplex.isTerminalObj₀.from C) a b hab
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨L ◁ stdSimplex.δ 1 ≫ σ, fun k => ?_, ?_, ?_⟩
  · let t : C _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        C.δ i t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have h₂ := ha k
    have h₀ := hb k
    rw [← hσ₂, ← face] at h₂
    rw [← hσ₀, ← face] at h₀
    rw [← face]
    exact ⟨IsCoCartesianEdge.long_of_triangle hp t h₂.1 h₀.1, δ_one_mem_activeEdges p t h₂.2 h₀.2⟩
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl

/-- **Pushforwards in two steps.**  Let `F'` be a pushforward of `F` along the direction `k`, as a
diagram in the pullback `r` of `p` along the `k`-th axis.  An active pushforward of `F'` for `r` is
one of `F` for `p`. -/
theorem IsAxisPushforward.exists_isActivePushforward [Quasicategory C]
    (hp : IsCoCartesianFibration p) {k : Fin n} {r : D ⟶ NDelta.{u} 1} {t : D ⟶ C}
    (sq : IsPullback t r p (NDelta.incl k)) {F : L ⟶ C} {F' : L ⟶ D}
    (h : IsAxisPushforward p k F (F' ≫ t)) {G' : L ⊗ Δ[1] ⟶ D} (hG' : IsActivePushforward r G')
    (h₀ : ι₀ ≫ G' = F') :
    ∃ G : L ⊗ Δ[1] ⟶ C, IsActivePushforward p G ∧ ι₀ ≫ G = F ∧ ι₁ ≫ G = ι₁ ≫ G' ≫ t := by
  obtain ⟨H, rfl, hH, hHp, -⟩ := h
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine exists_comp_isActivePushforward hHp (b := G' ≫ t) (fun l => ?_)
    (by rw [hH, ← h₀, Category.assoc])
  obtain ⟨hc, ha⟩ := hG' l
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  refine ⟨hp.isCoCartesianEdge_app_of_isPullback sq hc, ?_⟩
  have := isActiveEdge_incl k ha
  rwa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← sq.w] at this

end ComparisonTheorems.CompositeAlgebra
