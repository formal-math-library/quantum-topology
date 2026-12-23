import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Products that differ from the products with exchanged factors

An operad over the associative one has two operations with two inputs on one object, the product
and the product with its factors exchanged.  They are not homotopic.

## Main results

* `ComplementaryLemmas.LittleCubesTower.exists_not_homotopic`: the two operations.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace ComplementaryLemmas.LittleCubesTower

/-- In a nerve, a 2-simplex whose last edge is an identity has two equal edges. -/
theorem nerve_δ_one_eq_δ_two {C : Type*} [Category* C] (x : (nerve C) _⦋2⦌) (v : (nerve C) _⦋0⦌)
    (h : (nerve C).δ 0 x = (nerve C).σ 0 v) : (nerve C).δ 1 x = (nerve C).δ 2 x := by
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective x
  obtain ⟨v, rfl⟩ := ComposableArrows.mk₀_surjective v
  rw [nerve.δ₀_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  obtain ⟨rfl, h', hg⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  subst h'
  rw [eqToHom_refl, Category.id_comp, Category.id_comp] at hg
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, hg, Category.comp_id]

/-- In an operad `X` over the associative operad with a section, the product and the product with
its factors exchanged are not homotopic. -/
theorem exists_not_homotopic {X : SSet.{u}} {p : X ⟶ finPointedNerve.{u}} {a : X ⟶ assNerve.{u}}
    {s : assNerve ⟶ X} (ha : s ≫ a = 𝟙 _) (hs : s ≫ p = assProj) (c : X _⦋0⦌) :
    ∃ e e' : X _⦋1⦌, IsMultimorphism p e ∧ IsMultimorphism p e' ∧
      p.app _ (X.δ 1 e) = finStarVertex 2 ∧ X.δ 1 e = X.δ 1 e' ∧
      ∀ t, X.δ 2 t = e → X.δ 1 t = e' → X.δ 0 t ≠ X.σ 0 c := by
  let E : ∀ l : List (Fin 2), l.Nodup → X _⦋1⦌ := fun l hl =>
    s.app _ (assEdge (Ass.ofOrdering l hl))
  have hp : ∀ {d} (x : assNerve.{u}.obj d), p.app d (s.app d x) = assProj.app d x := fun {d} x =>
    congrArg (fun F => F.app d x) hs
  have h₁ : ∀ l hl, X.δ 1 (E l hl) = s.app _ (assVertex 2) := fun l hl => by
    rw [← δ_naturality_apply]
    exact congrArg (fun x => s.app _ (ULift.up x)) (ComposableArrows.ext₀ rfl)
  have h₀ : ∀ l hl, X.δ 0 (E l hl) = s.app _ (assVertex 1) := fun l hl => by
    rw [← δ_naturality_apply]
    exact congrArg (fun x => s.app _ (ULift.up x)) (ComposableArrows.ext₀ rfl)
  have hm : ∀ l hl, (∀ i, i ∈ l) → IsMultimorphism p (E l hl) := fun l hl h => by
    refine ⟨(congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => FinPointed.IsActive x.down.hom)
      (hp _)).mpr ?_, ?_⟩
    · rintro (_ | i) hi
      · rfl
      · exact (Option.some_ne_none _
          ((((Ass.ofOrdering l hl).mem_fibre i 0).1 (h i)).symm.trans hi)).elim
    · rw [h₀, hp]
      exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  refine ⟨E [0, 1] (by decide), E [1, 0] (by decide), hm _ _ (by decide), hm _ _ (by decide), ?_,
    (h₁ _ _).trans (h₁ _ _).symm, fun t h₂ h₁ h₀ => ?_⟩
  · rw [h₁, hp]
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  · have hE : ∀ l hl, a.app _ (E l hl) = assEdge (Ass.ofOrdering l hl) := fun l hl =>
      congrArg (fun F => F.app _ (assEdge (Ass.ofOrdering l hl))) ha
    have k₂ := (δ_naturality_apply a 2 t).symm.trans ((congrArg _ h₂).trans (hE _ _))
    have k₁ := (δ_naturality_apply a 1 t).symm.trans ((congrArg _ h₁).trans (hE _ _))
    have k₀ := (δ_naturality_apply a 0 t).symm.trans ((congrArg _ h₀).trans
      (σ_naturality_apply a 0 _))
    have h := (congrArg ULift.down k₂).symm.trans ((nerve_δ_one_eq_δ_two _ _
      (congrArg ULift.down k₀)).symm.trans (congrArg ULift.down k₁))
    obtain ⟨_, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1 h
    have := congrArg (fun f : Ass.Hom 2 1 => f.fibre 0) (h.trans ((Category.id_comp _).trans
      (Category.comp_id _)))
    exact absurd this (by decide)

end ComplementaryLemmas.LittleCubesTower
