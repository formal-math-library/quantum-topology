import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Small
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Prisms over parametrised families of singular simplices

When every simplex has a homotopy which restricts to the homotopies of its faces and starts at
the simplex, realising the prisms gives a chain homotopy from the identity to the map that sends
a simplex to the end of its homotopy, its coefficient moved along the track of the first vertex.

## Main results

* `SpineCalculus.Singular.LocalSystem.bdry_prism`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex SpineCalculus.Tuples

variable {k : ℕ}

/-- The prism over a standard simplex, as a subset of a vector space. -/
abbrev prismSet (k : ℕ) : Set ((Fin (k + 1) → ℝ) × ℝ) :=
  stdSimplex ℝ (Fin (k + 1)) ×ˢ Set.Icc (0 : ℝ) 1

/-- The prism is convex. -/
theorem convex_prismSet (k : ℕ) : Convex ℝ (prismSet k) :=
  (convex_splx k).prod (convex_Icc 0 1)

/-- The level `t` of the prism. -/
def level (k : ℕ) (t : unitInterval) : C(Splx k, prismSet k) where
  toFun p := ⟨((p : Fin (k + 1) → ℝ), (t : ℝ)), p.2, t.2⟩
  continuous_toFun := by fun_prop

/-- The point of the simplex and the parameter of a point of the prism. -/
def prismCoords (k : ℕ) : C(prismSet k, Splx k × unitInterval) where
  toFun q := (⟨(q : (Fin (k + 1) → ℝ) × ℝ).1, q.2.1⟩, ⟨(q : (Fin (k + 1) → ℝ) × ℝ).2, q.2.2⟩)
  continuous_toFun := by fun_prop

/-- The coordinates of a point of a level. -/
theorem prismCoords_level (t : unitInterval) (p : Splx k) :
    prismCoords k (level k t p) = (p, t) := rfl

/-- A side of the prism over a face of the simplex. -/
def sideMap (k : ℕ) (i : Fin (k + 2)) : C(prismSet k, prismSet (k + 1)) where
  toFun q := level (k + 1) (prismCoords k q).2 (face k i (prismCoords k q).1)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp ((face k i).continuous.comp
      (continuous_fst.comp (prismCoords k).continuous))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (prismCoords k).continuous)))

/-- The levels of the prism commute with affine simplices. -/
theorem isAffineBetween_level (t : unitInterval) :
    IsAffineBetween (convex_splx k) (convex_prismSet k) (level k t) := fun m v p => by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [affineIn_splx, coe_affineIn, Prod.fst_sum]
    funext l
    rw [Finset.sum_apply]
    exact affine_apply v p l
  · rw [coe_affineIn, Prod.snd_sum]
    show (t : ℝ) = ∑ i, p i • (t : ℝ)
    rw [← Finset.sum_smul, stdSimplex.sum_eq_one p, one_smul]

/-- The sides of the prism commute with affine simplices. -/
theorem isAffineBetween_sideMap (i : Fin (k + 2)) :
    IsAffineBetween (convex_prismSet k) (convex_prismSet (k + 1)) (sideMap k i) := fun m v p => by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [coe_affineIn, Prod.fst_sum]
    funext l
    show (face k i (prismCoords k (affineIn _ v p)).1 : Fin (k + 2) → ℝ) l = _
    rw [face_eq_affine, affine_apply, Finset.sum_apply]
    show _ = ∑ a, p a * (face k i (prismCoords k (v a)).1 : Fin (k + 2) → ℝ) l
    have h : ∀ j, (prismCoords k (affineIn (convex_prismSet k) v p)).1 j =
        ∑ a, p a * (prismCoords k (v a)).1 j := fun j => by
      show ((affineIn (convex_prismSet k) v p : prismSet k) : (Fin (k + 1) → ℝ) × ℝ).1 j = _
      rw [coe_affineIn, Prod.fst_sum, Finset.sum_apply]
      rfl
    simp only [h, face_eq_affine, affine_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  · show ((affineIn (convex_prismSet k) v p : prismSet k) : (Fin (k + 1) → ℝ) × ℝ).2 = _
    rw [coe_affineIn, coe_affineIn, Prod.snd_sum, Prod.snd_sum]
    rfl

/-- The formal prism over the vertices of a simplex. -/
def prismChain (k : ℕ) : Chain (prismSet k) (k + 2) :=
  modelHomotopy (fun l v => level k 0 (bary l v))
    (fun l => TupleComplex.map (level k 1) l) (fun l => TupleComplex.map (level k 0) l) (k + 1)
    (single (vertices k) 1)

/-- The model prism agrees with both levels on the empty tuple. -/
theorem map_level_zero (k : ℕ) :
    (TupleComplex.map (level k 1) 0 : Chain (Splx k) 0 →ₗ[ℤ] Chain (prismSet k) 0) =
      TupleComplex.map (level k 0) 0 :=
  TupleComplex.hom_ext fun v => by
    simp [TupleComplex.map_single, Subsingleton.elim _ (level k 0 ∘ v)]

/-- The boundary of the formal prism over a point. -/
theorem bdry_prismChain_zero : TupleComplex.bdry _ 1 (prismChain 0) =
    single (level 0 1 ∘ vertices 0) 1 - single (level 0 0 ∘ vertices 0) 1 := by
  have h := bdry_modelHomotopy (fun l v => level 0 0 (bary l v))
    (f := fun l => TupleComplex.map (level 0 1) l) (g := fun l => TupleComplex.map (level 0 0) l)
    (fun l c => (map_bdry _ l c).symm) (fun l c => (map_bdry _ l c).symm) (map_level_zero 0) 0
    (single (vertices 0) 1)
  simpa [prismChain, modelHomotopy, TupleComplex.map_single] using h

/-- The boundary of the formal prism: the top, less the bottom, less the sides. -/
theorem bdry_prismChain (k : ℕ) : TupleComplex.bdry _ (k + 2) (prismChain (k + 1)) +
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        TupleComplex.map (sideMap k i) (k + 2) (prismChain k) =
    single (level (k + 1) 1 ∘ vertices (k + 1)) 1 -
      single (level (k + 1) 0 ∘ vertices (k + 1)) 1 := by
  have h := bdry_modelHomotopy (fun l v => level (k + 1) 0 (bary l v))
    (f := fun l => TupleComplex.map (level (k + 1) 1) l)
    (g := fun l => TupleComplex.map (level (k + 1) 0) l)
    (fun l c => (map_bdry _ l c).symm) (fun l c => (map_bdry _ l c).symm) (map_level_zero (k + 1))
    (k + 1) (single (vertices (k + 1)) 1)
  simp only [TupleComplex.map_single] at h
  rw [← h, prismChain, TupleComplex.bdry_single, map_sum]
  simp only [map_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [prismChain, map_modelHomotopy _ (face k i) (sideMap k i)
    (fun l v => level (k + 1) 0 (bary l v)) (fun l => TupleComplex.map (level (k + 1) 1) l)
    (fun l => TupleComplex.map (level (k + 1) 0) l), TupleComplex.map_single]
  · congr 2
    funext j
    rw [Function.comp_apply, face_eq_affine]
    exact affine_vertex _ j
  · intro l v
    show level (k + 1) 0 (face k i (bary l v)) = _
    rw [face_eq_affine, affine_respects_bary]
  all_goals
    intro l c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single w a =>
      rw [← smul_single_one w a]
      simp only [map_smul, TupleComplex.map_single]
      rfl

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {X : Type*}
  [TopologicalSpace X]

namespace LocalSystem

variable (ℒ : LocalSystem R V X) (H : ∀ k, C(Splx k, X) → C(prismSet k, X))

/-- The prism operator of a family of homotopies. -/
def prism (k : ℕ) : Chains X V k →ₗ[R] Chains X V (k + 1) :=
  Finsupp.lsum R fun σ =>
    ℒ.realize (convex_prismSet k) (H k σ) (level k 0 (vertices k 0)) (k + 1) (prismChain k)

/-- The ends of the homotopies, coefficients moved along the track of the first vertex. -/
def prismEnd (k : ℕ) : Chains X V k →ₗ[R] Chains X V k :=
  Finsupp.lsum R fun σ => Finsupp.lsingle ((H k σ).comp (level k 1)) ∘ₗ
    (ℒ.segment (convex_prismSet k) (H k σ) (level k 0 (vertices k 0))
      (level k 1 (vertices k 0))).toLinearMap

/-- The end of one homotopy. -/
theorem prismEnd_single (σ : C(Splx k, X)) (u : V) :
    ℒ.prismEnd H k (single σ u) = single ((H k σ).comp (level k 1))
      (ℒ.segment (convex_prismSet k) (H k σ) (level k 0 (vertices k 0))
        (level k 1 (vertices k 0)) u) := by
  simp [prismEnd]

/-- The realised levels of a homotopy. -/
theorem realize_level (τ : C(prismSet k, X)) (t : unitInterval) (u : V) :
    ℒ.realize (convex_prismSet k) τ (level k 0 (vertices k 0)) k
        (single (level k t ∘ vertices k) 1) u =
      single (τ.comp (level k t))
        (ℒ.segment (convex_prismSet k) τ (level k 0 (vertices k 0))
          (level k t (vertices k 0)) u) := by
  rw [realize_single]
  refine congrArg (fun ρ => single ρ _) (ContinuousMap.ext fun p => congrArg τ ?_)
  rw [← isAffineBetween_level t k (vertices k) p, affineIn_vertices]

/-- The homotopy of a single simplex in degree zero. -/
theorem bdry_prism_zero (σ : C(Splx 0, X)) (h₀ : (H 0 σ).comp (level 0 0) = σ) (u : V) :
    ℒ.bdry 0 (ℒ.prism H 0 (single σ u)) = ℒ.prismEnd H 0 (single σ u) - single σ u := by
  rw [prism, Finsupp.lsum_single, bdry_realize, bdry_prismChain_zero, map_sub,
    LinearMap.sub_apply, realize_level, realize_level, prismEnd_single, h₀, segment_self]
  rfl

/-- **The prism homotopy.** If the homotopy of `σ` starts at `σ` and restricts to those of its
faces, then `∂P + P∂ = end - id` on `σ`. -/
theorem bdry_prism (σ : C(Splx (k + 1), X)) (h₀ : (H (k + 1) σ).comp (level (k + 1) 0) = σ)
    (hface : ∀ i, H k (σ.comp (face k i)) = (H (k + 1) σ).comp (sideMap k i)) (u : V) :
    ℒ.bdry (k + 1) (ℒ.prism H (k + 1) (single σ u)) + ℒ.prism H k (ℒ.bdry k (single σ u)) =
      ℒ.prismEnd H (k + 1) (single σ u) - single σ u := by
  have hside : ∀ i : Fin (k + 2),
      ℒ.prism H k (single (σ.comp (face k i)) (ℒ.segment (convex_splx (k + 1)) σ
          (vertices (k + 1) 0) (vertices (k + 1) (i.succAbove 0)) u)) =
        ℒ.realize (convex_prismSet (k + 1)) (H (k + 1) σ)
          (level (k + 1) 0 (vertices (k + 1) 0)) (k + 1)
          (TupleComplex.map (sideMap k i) (k + 2) (prismChain k)) u := fun i => by
    rw [prism, Finsupp.lsum_single, hface, ← ℒ.realize_comp (convex_prismSet k)
      (isAffineBetween_sideMap i) (H (k + 1) σ) (level (k + 1) 0 (vertices (k + 1) 0))
      (level k 0 (vertices k 0)) (prismChain k) u]
    congr 1
    have e := ℒ.segment_comp (convex_splx (k + 1)) (hs' := convex_prismSet (k + 1))
      (isAffineBetween_level 0) (H (k + 1) σ) (vertices (k + 1) 0)
      (vertices (k + 1) (i.succAbove 0))
    rw [h₀] at e
    rw [e]
    congr 2
    show level (k + 1) 0 (vertices (k + 1) (i.succAbove 0)) =
      level (k + 1) 0 (face k i (vertices k 0))
    rw [face_eq_affine, show affine (vertices (k + 1) ∘ i.succAbove) (vertices k 0) =
      (vertices (k + 1) ∘ i.succAbove) 0 from affine_vertex _ 0]
    rfl
  rw [ℒ.bdry_single, map_sum]
  simp only [map_zsmul, hside]
  rw [prism, Finsupp.lsum_single, bdry_realize]
  have hz : ∀ (a : ℤ) c, a • ℒ.realize (convex_prismSet (k + 1)) (H (k + 1) σ)
      (level (k + 1) 0 (vertices (k + 1) 0)) (k + 1) c u =
      ℒ.realize (convex_prismSet (k + 1)) (H (k + 1) σ)
        (level (k + 1) 0 (vertices (k + 1) 0)) (k + 1) (a • c) u := fun a c => by
    rw [map_zsmul, LinearMap.smul_apply]
  simp only [hz, ← LinearMap.sum_apply, ← LinearMap.add_apply]
  rw [← map_sum, ← map_add, bdry_prismChain, map_sub, LinearMap.sub_apply, realize_level,
    realize_level, prismEnd_single, h₀, segment_self]
  rfl

end LocalSystem

end SpineCalculus.Singular
