import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsFibration
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Restriction of strict families along monomorphisms

Restriction of strict families along an isomorphism of shapes is an isomorphism. So, over a
`ℚ`-algebra, restriction along a monomorphism is a Kan fibration, and strict families form Kan
complexes.

* `DerivedGeometry.isIso_strictPointsRestrict`: isomorphisms.
* `DerivedGeometry.fibration_strictPointsRestrict_of_mono`: monomorphisms.
* `DerivedGeometry.kanComplex_strictPoints`: the Kan complexes.
-/

universe u

open CategoryTheory Opposite Simplicial SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K L : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {S : CommDGAlgCat.{u} k}

theorem injective_restrict {B : SimplicialObject (CommAlgCat.{u} k)} (f : L ⟶ K)
    (hf : ∀ n, Function.Surjective (f.app n)) :
    Function.Injective (PointsFamily.restrict f : PointsFamily p B → PointsFamily (f ≫ p) B) := by
  intro c c' h
  refine PointsFamily.ext (funext fun n => funext fun σ => ?_)
  obtain ⟨τ, rfl⟩ := hf n σ
  exact congrArg (fun d : PointsFamily (f ≫ p) B => d.point τ) h

theorem bijective_restrict_of_eq_id {B : SimplicialObject (CommAlgCat.{u} k)} (f : K ⟶ K)
    (hf : f = 𝟙 K) :
    Function.Bijective (PointsFamily.restrict f : PointsFamily p B → PointsFamily (f ≫ p) B) := by
  subst hf
  exact ⟨fun _ _ h => h, fun c => ⟨c, rfl⟩⟩

theorem bijective_restrict_of_isIso {B : SimplicialObject (CommAlgCat.{u} k)} (f : L ⟶ K)
    [IsIso f] :
    Function.Bijective (PointsFamily.restrict f : PointsFamily p B → PointsFamily (f ≫ p) B) := by
  have hsurj : ∀ {X Y : SSet.{u}} (g : X ⟶ Y) [IsIso g] (n), Function.Surjective (g.app n) :=
    fun g _ n => ((isIso_iff_bijective _).1 inferInstance).2
  refine ⟨injective_restrict f (hsurj f), fun d => ?_⟩
  obtain ⟨c, hc⟩ := (bijective_restrict_of_eq_id (p := p) (B := B) (inv f ≫ f)
    (IsIso.inv_hom_id f)).2 (PointsFamily.restrict (inv f) d)
  exact ⟨c, injective_restrict (inv f) (hsurj (inv f)) hc⟩

/-- Restriction along an isomorphism of shapes is an isomorphism. -/
theorem isIso_strictPointsRestrict (f : L ⟶ K) [IsIso f] :
    IsIso (strictPointsRestrict (p := p) (S := S) f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  exact bijective_restrict_of_isIso f

variable [Algebra ℚ k]

/-- **Restriction of strict families along a monomorphism is a Kan fibration.** -/
theorem fibration_strictPointsRestrict_of_mono (f : L ⟶ K) [Mono f] :
    Fibration (strictPointsRestrict (p := p) (S := S) f) := by
  have h₁ := fibration_strictPointsRestrict (p := p) (S := S) (SSet.Subcomplex.range f)
  have h₂ := isIso_strictPointsRestrict (p := (SSet.Subcomplex.range f).ι ≫ p) (S := S)
    (SSet.Subcomplex.toRange f)
  rw [fibration_iff] at h₁ ⊢
  show J.rlp (strictPointsRestrict (p := p) (S := S) (SSet.Subcomplex.range f).ι ≫
    strictPointsRestrict (p := (SSet.Subcomplex.range f).ι ≫ p) (S := S)
      (SSet.Subcomplex.toRange f))
  exact MorphismProperty.comp_mem _ _ _ h₁ (MorphismProperty.of_isIso _ _)

variable (p S)

/-- Strict families of points form a Kan complex. -/
theorem kanComplex_strictPoints : SSet.KanComplex (strictPoints p S) := by
  rw [SSet.KanComplex.iff]
  intro m v f hf
  let y (j : Fin (m + 2)) : (strictPoints p S).obj (op ⦋m⦌) :=
    if hj : j ≠ v then SSet.yonedaEquiv (f j hj) else
      SSet.yonedaEquiv (f _ (exists_ne v).choose_spec)
  have hyj (j : Fin (m + 2)) (hj : j ≠ v) : y j = SSet.yonedaEquiv (f j hj) := dif_pos hj
  have hne : ∀ {n : SimplexCategoryᵒᵖ} (σ : ((⊥ : K.Subcomplex) : SSet).obj n), False :=
    fun σ => σ.2
  obtain ⟨c, -, hc⟩ := exists_horn_lift (v := v) (⊥ : K.Subcomplex) (y := y)
    (fun {e} σ z => by
      cases m with
      | zero => trivial
      | succ r =>
        intro i j hij hj hi
        have h := congrArg SSet.yonedaEquiv
          (hf i.castSucc j.succ hi hj (Fin.castSucc_lt_succ_iff.2 hij))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
        simp only [Fin.pred_succ, Fin.castPred_castSucc] at h
        rw [← hyj _ hj, ← hyj _ hi] at h
        exact congrArg (fun c : (strictPoints p S).obj (op ⦋r⦌) =>
          DFunLike.coe (F := (diagramSource p σ).Ring →ₐ[k] biCycles S (op ⦋r⦌) e)
            (PointsFamily.point c σ) z) h.symm)
    { point := fun σ => (hne σ).elim, map_point := fun _ σ => (hne σ).elim }
    (fun j _ => PointsFamily.ext (funext fun n => funext fun σ => (hne σ).elim))
  let c' : (strictPoints p S).obj (op ⦋m + 1⦌) := c
  refine ⟨SSet.yonedaEquiv.symm c', fun j hj => SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← hyj j hj]
  refine (congrArg ((strictPoints p S).map (SimplexCategory.δ j).op)
    (Equiv.apply_symm_apply SSet.yonedaEquiv c')).trans ?_
  exact (strictPoints_map (SimplexCategory.δ j).op c').trans (hc j hj)

end DerivedGeometry
