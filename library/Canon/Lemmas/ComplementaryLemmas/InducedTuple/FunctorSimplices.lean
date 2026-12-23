import Canon.Lemmas.FoundationalLemmas.OverAlgebra.NerveHornUnique
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.ConeExtension

/-!
# Simplices of simplicial sets of functors

## Main definitions

* `ComplementaryLemmas.InducedTuple.toSimplex`: the simplex given by a family of simplices.

## Main results

* `ComplementaryLemmas.InducedTuple.hom_ext_triangles`: families of triangles in a nerve agree if their
  first and last sides do.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

noncomputable section

namespace ComplementaryLemmas.InducedTuple

variable {B X Y : SSet.{u}} {n : ℕ}

/-- The simplex of the simplicial set of functors given by a family of simplices. -/
def toSimplex (f : B ⊗ Δ[n] ⟶ X) : ((ihom B).obj X) _⦋n⦌ :=
  SSet.yonedaEquiv (curry f)

theorem toSimplex_injective : Function.Injective (toSimplex (B := B) (X := X) (n := n)) :=
  fun _ _ h => curry_injective (SSet.yonedaEquiv.injective h)

theorem toSimplex_surjective : Function.Surjective (toSimplex (B := B) (X := X) (n := n)) :=
  fun s => ⟨uncurry (SSet.yonedaEquiv.symm s), by
    rw [toSimplex, curry_uncurry, Equiv.apply_symm_apply]⟩

theorem δ_toSimplex (f : B ⊗ Δ[n + 1] ⟶ X) (j : Fin (n + 2)) :
    ((ihom B).obj X).δ j (toSimplex f) = toSimplex (B ◁ stdSimplex.δ j ≫ f) := by
  rw [toSimplex, toSimplex, curry_natural_left, stdSimplex.yonedaEquiv_δ_comp]

theorem δ_zero_toSimplex (f : B ⊗ Δ[1] ⟶ X) :
    ((ihom B).obj X).δ 0 (toSimplex f) = toSimplex (fst _ _ ≫ ι₁ ≫ f) := by
  rw [δ_toSimplex, stdSimplex.δ_zero_eq_const]
  rfl

theorem δ_one_toSimplex (f : B ⊗ Δ[1] ⟶ X) :
    ((ihom B).obj X).δ 1 (toSimplex f) = toSimplex (fst _ _ ≫ ι₀ ≫ f) := by
  rw [δ_toSimplex, stdSimplex.δ_one_eq_const]
  rfl

theorem σ_toSimplex (f : B ⊗ Δ[n] ⟶ X) (j : Fin (n + 1)) :
    ((ihom B).obj X).σ j (toSimplex f) = toSimplex (B ◁ stdSimplex.σ j ≫ f) := by
  rw [toSimplex, toSimplex, curry_natural_left, stdSimplex.yonedaEquiv_σ_comp]

theorem map_toSimplex (f : B ⊗ Δ[n] ⟶ X) (g : X ⟶ Y) :
    ((ihom B).map g).app _ (toSimplex f) = toSimplex (f ≫ g) := by
  rw [toSimplex, toSimplex, curry_natural_right, yonedaEquiv_comp]

/-- The value of a family of edges at a vertex. -/
theorem ev_toSimplex (f : B ⊗ Δ[n] ⟶ X) (b : B _⦋n⦌) :
    ((ihom.ev B).app X).app _ (b, toSimplex f) = f.app _ (b, SSet.yonedaEquiv (𝟙 Δ[n])) := by
  have h : toSimplex f = (curry f).app _ (SSet.yonedaEquiv (𝟙 Δ[n])) := by
    rw [← yonedaEquiv_comp, Category.id_comp, toSimplex]
  rw [h]
  exact InfinityCat.ev_app_curry f _ b _

/-- The edge of a family at a vertex. -/
theorem yonedaEquiv_lift_const (f : B ⊗ Δ[1] ⟶ X) (b : B _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ f) =
      f.app _ (B.σ 0 b, SSet.yonedaEquiv (𝟙 Δ[1])) := by
  rw [yonedaEquiv_comp]
  refine congrArg (f.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => B.map θ.op b) (Subsingleton.elim _ _)

/-- Families of triangles in a nerve agree if their first and last sides do. -/
theorem hom_ext_triangles {E : Type} [Category.{0} E]
    {F G : B ⊗ Δ[2] ⟶ SSet.uliftFunctor.{u}.obj (nerve E)}
    (h₂ : B ◁ stdSimplex.δ 2 ≫ F = B ◁ stdSimplex.δ 2 ≫ G)
    (h₀ : B ◁ stdSimplex.δ 0 ≫ F = B ◁ stdSimplex.δ 0 ≫ G) : F = G := by
  have hface : ∀ (j : Fin 3) (b : B _⦋1⦌) (θ : ⦋1⦌ ⟶ ⦋1⦌), j ≠ 1 →
      F.app _ (b, stdSimplex.objEquiv.symm (θ ≫ SimplexCategory.δ j)) =
        G.app _ (b, stdSimplex.objEquiv.symm (θ ≫ SimplexCategory.δ j)) := fun j b θ hj => by
    let y : (B ⊗ Δ[1]) _⦋1⦌ := (b, stdSimplex.objEquiv.symm θ)
    fin_cases j
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) y
    · exact absurd rfl hj
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) y
  refine FoundationalLemmas.OverAlgebra.hom_ext_edges fun e => ?_
  obtain ⟨b, s⟩ := e
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  by_cases hθ₂ : ∀ x, θ.toOrderHom x ≠ 2
  · obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ 2 hθ₂
    exact hface 2 b θ (by decide)
  by_cases hθ₀ : ∀ x, θ.toOrderHom x ≠ 0
  · obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ 0 hθ₀
    exact hface 0 b θ (by decide)
  -- the long edge is the long side of a triangle
  let t : (B ⊗ Δ[2]) _⦋2⦌ := (B.σ 0 b, SSet.yonedaEquiv (𝟙 _))
  have e₂ : (SSet.uliftFunctor.{u}.obj (nerve E)).δ 2 (F.app _ t) =
      (SSet.uliftFunctor.{u}.obj (nerve E)).δ 2 (G.app _ t) := by
    rw [← δ_naturality_apply, ← δ_naturality_apply]
    exact hface 2 _ (𝟙 _) (by decide)
  have e₀ : (SSet.uliftFunctor.{u}.obj (nerve E)).δ 0 (F.app _ t) =
      (SSet.uliftFunctor.{u}.obj (nerve E)).δ 0 (G.app _ t) := by
    rw [← δ_naturality_apply, ← δ_naturality_apply]
    exact hface 0 _ (𝟙 _) (by decide)
  have ht : F.app _ t = G.app _ t :=
    ULift.ext _ _ (InfinityCat.nerve_ext_two (congrArg ULift.down e₂) (congrArg ULift.down e₀))
  have hθ : θ = SimplexCategory.δ 1 := by
    push Not at hθ₀ hθ₂
    obtain ⟨x, hx⟩ := hθ₀
    obtain ⟨y, hy⟩ := hθ₂
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
    fin_cases l
    · exact le_antisymm ((θ.toOrderHom.monotone (Fin.zero_le x)).trans hx.le) (Fin.zero_le _)
    · exact le_antisymm (Fin.le_last _) (hy.ge.trans (θ.toOrderHom.monotone (Fin.le_last y)))
  have hb : ((b, stdSimplex.objEquiv.symm θ) : (B ⊗ Δ[2]) _⦋1⦌) = (B ⊗ Δ[2]).δ 1 t :=
    Prod.ext (δ_comp_σ_succ_apply 0 b).symm (by subst hθ; rfl)
  rw [hb, δ_naturality_apply, δ_naturality_apply, ht]

end ComplementaryLemmas.InducedTuple
