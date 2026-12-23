/-
The chain maps of a one-handle and of a three-handle.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Coefficients
import Mathlib.Algebra.Exact.Basic

/-!
# The maps of a one-handle and of a three-handle

On the connected sum with `S¹ × S²` the map of a one-handle adds the top crossing of the summand
and the map of a three-handle takes the coefficient of the bottom crossing away from it and
forgets the top (Ozsváth and Szabó, holomorphic triangles and invariants for smooth
four-manifolds, section 4.3).  For a split path with counted discs finite in number both commute
with the differentials and form a split short exact sequence of complexes.

## Main definitions

* `FloerAnalysis.OneHandle.oneHandleMap`, `FloerAnalysis.OneHandle.threeHandleMap`: the two maps.

## Main results

* `FloerAnalysis.OneHandle.hatDifferential_oneHandleMap`,
  `FloerAnalysis.OneHandle.threeHandleMap_hatDifferential`: they are chain maps.
* `FloerAnalysis.OneHandle.exact_oneHandleMap_threeHandleMap`: exactness.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

variable (hc hdis) in
/-- **The map of a one-handle**: it adds the top crossing. -/
def oneHandleMap :
    (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] ((oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2) :=
  Finsupp.lmapDomain _ _ fun x => oneHandleGenerator hc hdis (Sum.inl x)

variable (hc hdis) in
/-- **The map of a three-handle**: it reads the coefficients at the bottom crossing. -/
def threeHandleMap :
    ((oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  Finsupp.lcomapDomain (fun x => oneHandleGenerator hc hdis (Sum.inr x))
    ((oneHandleGenerator hc hdis).injective.comp Sum.inr_injective)

/-- The value at a generator with the top. -/
theorem oneHandleMap_apply_inl (v : D.Generator →₀ ZMod 2) (x : D.Generator) :
    oneHandleMap hc hdis v (oneHandleGenerator hc hdis (Sum.inl x)) = v x :=
  Finsupp.mapDomain_apply ((oneHandleGenerator hc hdis).injective.comp Sum.inl_injective) v x

/-- The value at a generator with the bottom is zero. -/
theorem oneHandleMap_apply_inr (v : D.Generator →₀ ZMod 2) (x : D.Generator) :
    oneHandleMap hc hdis v (oneHandleGenerator hc hdis (Sum.inr x)) = 0 := by
  refine Finsupp.mapDomain_of_notMem_range v _ ?_
  rintro ⟨y, hy⟩
  exact Sum.inl_ne_inr ((oneHandleGenerator hc hdis).injective hy)

/-- The coefficient read by the map of a three-handle. -/
theorem threeHandleMap_apply (v : (oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2)
    (x : D.Generator) :
    threeHandleMap hc hdis v x = v (oneHandleGenerator hc hdis (Sum.inr x)) :=
  rfl

/-- The map of a one-handle is injective. -/
theorem injective_oneHandleMap : Function.Injective (oneHandleMap hc hdis) := fun v w h => by
  ext x
  rw [← oneHandleMap_apply_inl (hc := hc) (hdis := hdis) v x, h, oneHandleMap_apply_inl]

/-- The map of a three-handle is onto. -/
theorem surjective_threeHandleMap : Function.Surjective (threeHandleMap hc hdis) := fun w => by
  refine ⟨w.mapDomain fun x => oneHandleGenerator hc hdis (Sum.inr x), Finsupp.ext fun x => ?_⟩
  rw [threeHandleMap_apply]
  exact Finsupp.mapDomain_apply
    ((oneHandleGenerator hc hdis).injective.comp Sum.inr_injective) w x

/-- **The two maps form an exact sequence.** -/
theorem exact_oneHandleMap_threeHandleMap :
    Function.Exact (oneHandleMap hc hdis) (threeHandleMap hc hdis) := by
  intro v
  constructor
  · intro hv
    refine ⟨v.comapDomain (fun x => oneHandleGenerator hc hdis (Sum.inl x))
      ((oneHandleGenerator hc hdis).injective.comp Sum.inl_injective).injOn, Finsupp.ext fun g => ?_⟩
    obtain ⟨z, rfl⟩ := (oneHandleGenerator hc hdis).surjective g
    rcases z with x | x
    · rw [oneHandleMap_apply_inl]
      rfl
    · rw [oneHandleMap_apply_inr, ← threeHandleMap_apply, hv]
      rfl
  · rintro ⟨w, rfl⟩
    ext x
    rw [threeHandleMap_apply, oneHandleMap_apply_inr]
    rfl

variable {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x}
  (h : IsTwoPointPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
    (range (newMap c ∘ handleUpper)) (summandCore c) (summandTop c) (summandBottom c)
    (range ∘ D.lower) (range ∘ D.upper) D.w J
    (range ∘ (oneHandleDiagram D c hc hdis).lower)
    (range ∘ (oneHandleDiagram D c hc hdis).upper) (oneHandleDiagram D c hc hdis).w J')
  (hold : ∀ x y : D.Generator,
    Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y //
          IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1))
  (hnew : ∀ x y : (oneHandleDiagram D c hc hdis).Generator,
    Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
        (torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) x.1 y.1 //
          IsCounted (range ∘ (oneHandleDiagram D c hc hdis).lower)
            (range ∘ (oneHandleDiagram D c hc hdis).upper) (oneHandleDiagram D c hc hdis).w φ},
      unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J'
        (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
        (torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) x.1 y.1 φ.1))

include h hold hnew

/-- **The map of a one-handle is a chain map.** -/
theorem hatDifferential_oneHandleMap (v : D.Generator →₀ ZMod 2) :
    (oneHandleDiagram D c hc hdis).hatDifferential J' (oneHandleMap hc hdis v) =
      oneHandleMap hc hdis (D.hatDifferential J v) := by
  suffices hs : (oneHandleDiagram D c hc hdis).hatDifferential J' ∘ₗ oneHandleMap hc hdis =
      oneHandleMap hc hdis ∘ₗ D.hatDifferential J from LinearMap.congr_fun hs v
  refine Finsupp.lhom_ext fun x a => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1
  rw [show oneHandleMap hc hdis (Finsupp.single x 1) =
    Finsupp.single (oneHandleGenerator hc hdis (Sum.inl x)) 1 from Finsupp.mapDomain_single]
  ext g
  obtain ⟨z, rfl⟩ := (oneHandleGenerator hc hdis).surjective g
  rcases z with y | y
  · rw [oneHandleMap_apply_inl, hatDifferential_top_top h x y (hold x y)]
  · rw [oneHandleMap_apply_inr, hatDifferential_top_bottom h x y (hnew _ _)]

/-- **The map of a three-handle is a chain map.** -/
theorem threeHandleMap_hatDifferential
    (v : (oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2) :
    threeHandleMap hc hdis ((oneHandleDiagram D c hc hdis).hatDifferential J' v) =
      D.hatDifferential J (threeHandleMap hc hdis v) := by
  suffices hs : threeHandleMap hc hdis ∘ₗ (oneHandleDiagram D c hc hdis).hatDifferential J' =
      D.hatDifferential J ∘ₗ threeHandleMap hc hdis from LinearMap.congr_fun hs v
  refine Finsupp.lhom_ext fun g a => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1
  obtain ⟨z, rfl⟩ := (oneHandleGenerator hc hdis).surjective g
  rcases z with x | x
  · have hz : threeHandleMap hc hdis
        (Finsupp.single (oneHandleGenerator hc hdis (Sum.inl x)) 1) = 0 := Finsupp.ext fun y => by
      rw [threeHandleMap_apply, Finsupp.single_eq_of_ne
        fun he => Sum.inr_ne_inl ((oneHandleGenerator hc hdis).injective he)]
      rfl
    rw [hz, map_zero]
    ext y
    rw [threeHandleMap_apply, hatDifferential_top_bottom h x y (hnew _ _)]
    rfl
  · have hz : threeHandleMap hc hdis
        (Finsupp.single (oneHandleGenerator hc hdis (Sum.inr x)) 1) = Finsupp.single x 1 :=
      Finsupp.ext fun y => by
        rw [threeHandleMap_apply]
        rcases eq_or_ne y x with rfl | hne
        · simp
        · rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne
            fun he => hne (Sum.inr_injective ((oneHandleGenerator hc hdis).injective he))]
    rw [hz]
    ext y
    rw [threeHandleMap_apply, hatDifferential_bottom_bottom h x y (hold x y)]

end FloerAnalysis.OneHandle
