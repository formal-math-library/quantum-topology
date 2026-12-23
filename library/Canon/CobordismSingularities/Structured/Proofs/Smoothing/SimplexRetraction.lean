import Canon.Bridge.Proofs.HigherBord.Comparison.Retraction
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SimplexCollar
import Canon.HigherCat.ExtendedSingular
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The retraction onto the simplex and the hyperplanes, and its homotopy

An extended simplex retracts onto the union of the simplex and its face hyperplanes.  Composing a
singular simplex with a map fixing the hyperplanes gives one that is homotopic to it, along the
straight lines, relative to the boundary.

## Main results

* `HigherBord.ExtSimplex.exists_retraction_simplexAndHyperplanes`: the retraction.
* `HigherBord.ExtSimplex.exists_homotopy_comp`: the homotopy relative to the boundary.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace HigherBord.ExtSimplex

variable {l m : ℕ}

/-- An extended simplex retracts onto the union of the simplex and its face hyperplanes. -/
theorem exists_retraction_simplexAndHyperplanes (l : ℕ) :
    ∃ r : C(ExtSimplex l, ExtSimplex l), (∀ s, r s ∈ simplexAndHyperplanes l) ∧
      ∀ s ∈ simplexAndHyperplanes l, r s = s :=
  exists_retraction_boundary l

/-- The point of the straight line from a point to its image under a map at the point of the
extended interval. -/
def lineHomotopy (r : C(ExtSimplex l, ExtSimplex l)) :
    C(ExtSimplex 1 × ExtSimplex l, ExtSimplex l) where
  toFun p := ⟨fun j ↦ p.1.1 0 * p.2.1 j + p.1.1 1 * (r p.2).1 j, by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.2.2, (r p.2).2, mul_one,
      mul_one, ← Fin.sum_univ_two, p.1.2]⟩
  continuous_toFun := by
    have h : ∀ {a : ℕ} (j : Fin (a + 1)), Continuous fun x : ExtSimplex a ↦ x.1 j :=
      fun j ↦ (continuous_apply j).comp continuous_subtype_val
    exact Continuous.subtype_mk (continuous_pi fun j ↦
      (((h 0).comp continuous_fst).mul ((h j).comp continuous_snd)).add
        (((h 1).comp continuous_fst).mul ((h j).comp (r.continuous.comp continuous_snd)))) _

/-- The straight line starts at the point. -/
theorem lineHomotopy_vertex_zero (r : C(ExtSimplex l, ExtSimplex l)) (x : ExtSimplex l) :
    lineHomotopy r (vertex 0, x) = x :=
  ext (funext fun j ↦ by simp [lineHomotopy, vertex])

/-- The straight line ends at the image. -/
theorem lineHomotopy_vertex_one (r : C(ExtSimplex l, ExtSimplex l)) (x : ExtSimplex l) :
    lineHomotopy r (vertex 1, x) = r x :=
  ext (funext fun j ↦ by simp [lineHomotopy, vertex])

/-- The straight line stays at a fixed point. -/
theorem lineHomotopy_eq_self (r : C(ExtSimplex l, ExtSimplex l)) (b : ExtSimplex 1)
    {x : ExtSimplex l} (hx : r x = x) : lineHomotopy r (b, x) = x :=
  ext (funext fun j ↦ by
    show b.1 0 * x.1 j + b.1 1 * (r x).1 j = x.1 j
    rw [hx, ← add_mul, ← Fin.sum_univ_two, b.2, one_mul])

/-- A constant map of vertices sends every point to the vertex. -/
theorem map_eq_vertex {f : Fin (m + 1) → Fin (l + 1)} {j : Fin (l + 1)} (hf : ∀ i, f i = j)
    (t : ExtSimplex m) : map f t = vertex j := by
  refine ext (funext fun i ↦ ?_)
  rw [map_val, pushforward_apply]
  obtain rfl | hi := eq_or_ne i j
  · simp [hf, t.2, vertex]
  · simp [hf, hi.symm, vertex]

/-- A singular simplex composed with the straight lines, as a homotopy. -/
noncomputable def homotopyTo {Y : Type} [TopologicalSpace Y] (β : C(ExtSimplex l, Y))
    (r : C(ExtSimplex l, ExtSimplex l)) :
    (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y where
  app c := ↾fun x ↦ β.comp ((lineHomotopy r).comp (ContinuousMap.prodMk
    (⟨map (SSet.stdSimplex.objEquiv x.2).toOrderHom, continuous_map _⟩ :
      C(ExtSimplex c.unop.len, ExtSimplex 1))
    ⟨map (SSet.stdSimplex.objEquiv x.1).toOrderHom, continuous_map _⟩))
  naturality c d θ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ContinuousMap.ext fun t ↦ ?_
    show β (lineHomotopy r (map ((SSet.stdSimplex.objEquiv x.2).toOrderHom ∘ θ.unop.toOrderHom) t,
        map ((SSet.stdSimplex.objEquiv x.1).toOrderHom ∘ θ.unop.toOrderHom) t)) =
      β (lineHomotopy r (map (SSet.stdSimplex.objEquiv x.2).toOrderHom (map θ.unop.toOrderHom t),
        map (SSet.stdSimplex.objEquiv x.1).toOrderHom (map θ.unop.toOrderHom t)))
    exact congrArg β (congrArg (lineHomotopy r) (Prod.ext (map_comp _ _ _) (map_comp _ _ _)))

/-- **A singular simplex composed with a map fixing the hyperplanes is homotopic to it relative
to the boundary.** -/
theorem exists_homotopy_comp {Y : Type} [TopologicalSpace Y]
    (τ : (Δ[l] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y)
    (r : C(ExtSimplex l, ExtSimplex l)) (hr : ∀ s ∈ hyperplanes l, r s = s) :
    ∃ G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y,
      SSet.ι₀ ≫ G = τ ∧
      SSet.ι₁ ≫ G = SSet.yonedaEquiv.symm
        ((SSet.yonedaEquiv τ : C(ExtSimplex l, Y)).comp r) ∧
      (∂Δ[l] : SSet.Subcomplex _).ι ▷ Δ[1] ≫ G = fst _ _ ≫ (∂Δ[l] : SSet.Subcomplex _).ι ≫ τ := by
  let β : C(ExtSimplex l, Y) := SSet.yonedaEquiv τ
  refine ⟨homotopyTo β r, ?_, ?_, ?_⟩
  · refine SSet.yonedaEquiv.injective (ContinuousMap.ext fun t ↦ ?_)
    show β (lineHomotopy r (map (fun _ ↦ (0 : Fin 2)) t, map id t)) = β t
    exact congrArg β ((congrArg (lineHomotopy r)
      (Prod.ext (map_eq_vertex (fun _ ↦ rfl) t) (map_id t))).trans (lineHomotopy_vertex_zero r t))
  · refine (Equiv.eq_symm_apply SSet.yonedaEquiv).2 (ContinuousMap.ext fun t ↦ ?_)
    show β (lineHomotopy r (map (fun _ ↦ (1 : Fin 2)) t, map id t)) = β (r t)
    exact congrArg β ((congrArg (lineHomotopy r)
      (Prod.ext (map_eq_vertex (fun _ ↦ rfl) t) (map_id t))).trans (lineHomotopy_vertex_one r t))
  · conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    refine SSet.hom_ext fun c ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨a, ha⟩, b⟩ ↦ ?_
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
    obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range f.toOrderHom := by
      by_contra h
      exact ha fun j ↦ not_not.1 fun hj ↦ h ⟨j, hj⟩
    refine ContinuousMap.ext fun t ↦ ?_
    show β (lineHomotopy r (map _ t, map f.toOrderHom t)) = β (map f.toOrderHom t)
    exact congrArg β (lineHomotopy_eq_self r _ (hr _ ⟨j, map_eq_zero_of_notMem_range t hj⟩))

end HigherBord.ExtSimplex
