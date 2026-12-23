/-
The first page of the tower of total spaces consists of homotopy groups.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.BoundaryChange
import Canon.Topology.PointedTop.Equivalence

/-!
# The first page of the tower of total spaces as homotopy groups

The terms of the first page of the homotopy spectral sequence of the tower of total spaces of a
cosimplicial space `Y`, based at a family `b` of maps `Δᵏ → Yᵏ`, are the homotopy groups of the
spaces `Yˢ`.

## Main definitions

* `ComplementaryLemmas.firstPageEquiv`: the bijection of `E₁^{s,s+n}` with `πₙ₊ₛ(Yˢ)`.

## Main results

* `ComplementaryLemmas.firstPageEquiv_mul`: for `n ≥ 1` it is multiplicative.
* `ComplementaryLemmas.firstPageEquiv_ofPointed`: for a pointed cosimplicial space it is given by maps
  `Δˢ → Yˢ` that send the boundary to the base point.
-/

universe u

open CategoryTheory
open scoped Simplicial unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas

open PointedTower

/-- A map from a simplex, moved along the contraction of the simplex to its first vertex. -/
def slideMap {m : ℕ} {Z : Type u} [TopologicalSpace Z] (β : C(stdSimplex ℝ (Fin (m + 1)), Z)) :
    C(I, C(stdSimplex ℝ (Fin (m + 1)), Z)) :=
  ContinuousMap.curry (β.comp ⟨fun x => SimplexFace.slide (x.2, x.1),
    SimplexFace.slide.continuous.comp continuous_swap⟩)

/-- The moving map starts at the given map. -/
theorem slideMap_zero {m : ℕ} {Z : Type u} [TopologicalSpace Z]
    (β : C(stdSimplex ℝ (Fin (m + 1)), Z)) : slideMap β 0 = β :=
  ContinuousMap.ext fun w => congrArg β (SimplexFace.slide_zero w)

/-- The moving map ends at a constant map. -/
theorem slideMap_one {m : ℕ} {Z : Type u} [TopologicalSpace Z]
    (β : C(stdSimplex ℝ (Fin (m + 1)), Z)) :
    slideMap β 1 = .const _ (β (stdSimplex.vertex 0)) := by
  refine ContinuousMap.ext fun w => congrArg β (Subtype.ext ?_)
  change (1 - 1 : ℝ) • w.1 + (1 : ℝ) • Pi.single 0 1 = Pi.single 0 1
  rw [sub_self, zero_smul, one_smul, zero_add]

variable {Y : CosimplicialObject TopCat.{u}} {N : ℕ∞} (b : TotFamily Y N) {s : ℕ}
  (hs : (s : ℕ∞) < N)

/-- The term `E₁^{s,s+n}` of the tower of total spaces of `Y` is `πₙ₊ₛ(Yˢ)`. -/
def firstPageEquiv (n k : ℕ) (h : n + s = k) :
    page (totTower b) 0 s n ≃ π_ k (Y.obj ⦋s⦌) (b.1 ⟨s, hs⟩ (stdSimplex.vertex 0)) :=
  (Equiv.subtypeUnivEquiv fun _ => (page_zero (totTower b) s n).symm ▸ trivial).trans
    ((Equiv.ofBijective _ (fillingToFiber_bijective b hs n)).symm.trans
      ((moveFillings (slideMap_zero _) (slideMap_one _) n).trans
        (Equiv.ofBijective _ (bijective_simplexLoopsClass
          ⟨Y.obj ⦋s⦌, b.1 ⟨s, hs⟩ (stdSimplex.vertex 0)⟩ s n k h))))

/-- In positive degrees the identification of the term `E₁^{s,s+n}` is multiplicative. -/
theorem firstPageEquiv_mul (n k : ℕ) (h : n + 1 + s = k + 1)
    {x y z : page (totTower b) 0 s (n + 1)} (hz : z.1 = x.1 * y.1) :
    firstPageEquiv b hs (n + 1) (k + 1) h z =
      firstPageEquiv b hs (n + 1) (k + 1) h x * firstPageEquiv b hs (n + 1) (k + 1) h y := by
  let Z : PointedTop.{u} := ⟨Y.obj ⦋s⦌, b.1 ⟨s, hs⟩ (stdSimplex.vertex 0)⟩
  have e := map_mul (MulEquiv.ofBijective (basedHomotopyHom (fillingToFiber b hs) n)
    (fillingToFiber_bijective b hs (n + 1))).symm x.1 y.1
  rw [← hz] at e
  exact (congrArg (fun a => simplexLoopsClass Z s (n + 1) (k + 1) h
    (moveFillings (slideMap_zero _) (slideMap_one _) (n + 1) a)) e).trans
      ((congrArg (simplexLoopsClass Z s (n + 1) (k + 1) h) (moveFillings_mul _ _ n _ _)).trans
        (simplexLoopsClass_mul Z s n k h _ _))

/-- For a pointed cosimplicial space the identification of the term `E₁^{s,s+n}` is that of the maps
`Δˢ → Yˢ` that send the boundary to the base point. -/
theorem firstPageEquiv_ofPointed (Y : CosimplicialObject PointedTopCat.{u}) (n k : ℕ)
    (h : n + s = k)
    (x : π_ n (simplexLoops s (PointedTop.ofPointedTopCat.obj (Y.obj ⦋s⦌))) (simplexLoops s _).base)
    {y : page (totTower (TotFamily.ofPointed Y N)) 0 s n}
    (hy : y.1 = basedHomotopyMap (fillingToFiber (TotFamily.ofPointed Y N) hs) n x) :
    firstPageEquiv (TotFamily.ofPointed Y N) hs n k h y =
      simplexLoopsClass (PointedTop.ofPointedTopCat.obj (Y.obj ⦋s⦌)) s n k h x := by
  have e := (Equiv.ofBijective _
    (fillingToFiber_bijective (TotFamily.ofPointed Y N) hs n)).symm_apply_apply x
  exact congrArg (simplexLoopsClass (PointedTop.ofPointedTopCat.obj (Y.obj ⦋s⦌)) s n k h)
    ((congrArg (moveFillings (slideMap_zero _) (slideMap_one _) n)
      ((congrArg _ hy).trans e)).trans (moveFillings_const (fun _ => rfl) n x))

end ComplementaryLemmas
