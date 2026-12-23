/-
Charts of a surface given triangle by triangle on a flag complex.
-/
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing.EdgeForm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagComplex

/-!
# Charts given triangle by triangle

A formula on every triangle of a flag complex on a surface, given on an open part of the triangle,
is a chart when both agree across the edges and the formulas separate different points.

## Main definitions

* `FieldTheoryResults.Orbifold.sideCoord a y`: the weights at the two colours other than `a`.
* `FieldTheoryResults.Orbifold.fanWeights z`: the weights with the given ones at the colours `1` and `2`.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.exists_chart`: the chart of such formulas.
-/

open Set Function
open Relation (EqvGen)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The weights at the two colours after `a`, in cyclic order. -/
def sideCoord (a : Fin 3) (y : Fin 3 → ℝ) : ℝ × ℝ :=
  (y (a + 1), y (a + 2))

/-- The weights with sum one that have the given values at the colours `1` and `2`. -/
def fanWeights (z : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 - z.1 - z.2, z.1, z.2]

/-- Weights of a point of the simplex are known by two of them. -/
theorem fanWeights_eq (y : stdSimplex ℝ (Fin 3)) : fanWeights (y 1, y 2) = y := by
  funext l
  have h : (y : Fin 3 → ℝ) 0 + y 1 + y 2 = 1 := by
    rw [← Fin.sum_univ_three (fun l => (y : Fin 3 → ℝ) l)]
    exact stdSimplex.sum_eq_one y
  fin_cases l <;> simp [fanWeights]
  linarith

/-- The weight at a colour and the two after it sum to one. -/
theorem sum_sideCoord (a : Fin 3) (y : stdSimplex ℝ (Fin 3)) :
    y a + (sideCoord a y).1 + (sideCoord a y).2 = 1 := by
  have h : (y : Fin 3 → ℝ) 0 + y 1 + y 2 = 1 := by
    rw [← Fin.sum_univ_three (fun l => (y : Fin 3 → ℝ) l)]
    exact stdSimplex.sum_eq_one y
  fin_cases a <;> simp [sideCoord] <;> linarith

/-- A point of the simplex is known by its weights at two colours. -/
theorem eq_of_sideCoord_eq {a : Fin 3} {y y' : stdSimplex ℝ (Fin 3)}
    (h : sideCoord a y = sideCoord a y') : y = y' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h0 : y a = y' a := by
    have s := sum_sideCoord a y
    have s' := sum_sideCoord a y'
    linarith
  refine Subtype.ext (funext fun l => ?_)
  rcases (show ∀ a l : Fin 3, l = a ∨ l = a + 1 ∨ l = a + 2 by decide) a l with rfl | rfl | rfl
  exacts [h0, h1, h2]

/-- The change from two weights to two others is regular. -/
theorem isRegularAt_sideCoord (a : Fin 3) (z : ℝ × ℝ) :
    Port.IsRegularAt (fun w => sideCoord a (fanWeights w)) z := by
  have hd : ∀ b : Fin 3, ContDiff ℝ ∞ fun w => sideCoord b (fanWeights w) := fun b => by
    fin_cases b <;> simp [sideCoord, fanWeights] <;> fun_prop
  have hinv : ∀ w, sideCoord (-a) (fanWeights (sideCoord a (fanWeights w))) = w := fun w => by
    have e1 : (-1 : Fin 3) = 2 := rfl
    have e2 : (-2 : Fin 3) = 1 := rfl
    fin_cases a <;> simp [sideCoord, fanWeights, Prod.ext_iff, e1, e2]
    ring
  refine Port.IsRegularAt.of_injective rfl (hd a).contDiffAt (HasLeftInverse.injective ?_)
  refine ⟨fderiv ℝ (fun w => sideCoord (-a) (fanWeights w)) (sideCoord a (fanWeights z)),
    fun v => ?_⟩
  have hc := fderiv_comp z
    ((hd (-a)).differentiable (by simp) (sideCoord a (fanWeights z)))
    ((hd a).differentiable (by simp) z)
  rw [show (fun w => sideCoord (-a) (fanWeights w)) ∘ (fun w => sideCoord a (fanWeights w)) =
    id from funext hinv, fderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

namespace FlagComplex

variable {X : Type} [TopologicalSpace X] {F : Type} (K : FlagComplex X F)

/-- Formulas on the triangles that agree across edges and separate points make a chart. -/
theorem exists_chart [Finite F] [T2Space X] [Nonempty X] (hX : Port.HasPlaneCharts X)
    (P : F → Set (stdSimplex ℝ (Fin 3))) (A : F → stdSimplex ℝ (Fin 3) → ℂ)
    (hP : ∀ f, IsOpen (P f)) (hA : ∀ f, Continuous (A f))
    (hstep : ∀ f j y, y ∈ P f → y j = 0 → y ∈ P (K.adj j f) ∧ A (K.adj j f) y = A f y)
    (hinj : ∀ f g y y', y ∈ P f → y' ∈ P g → A f y = A g y' → K.tri f y = K.tri g y') :
    ∃ χ : OpenPartialHomeomorph X ℂ, (∀ f y, K.tri f y ∈ χ.source ↔ y ∈ P f) ∧
      ∀ f y, y ∈ P f → χ (K.tri f y) = A f y := by
  classical
  have hkey : ∀ f g y y', K.tri f y = K.tri g y' → y ∈ P f → y' ∈ P g ∧ A g y' = A f y := by
    intro f g y y' h hy
    obtain ⟨rfl, hgen⟩ := (K.eq_iff f g y y').1 h
    have key : ∀ p q, EqvGen (fun p q => ∃ j, (y : Fin 3 → ℝ) j = 0 ∧ K.adj j p = q) p q →
        (y ∈ P p ↔ y ∈ P q) ∧ (y ∈ P p → A q y = A p y) := fun p q hpq => by
      induction hpq with
      | rel p q hpq =>
        obtain ⟨j, hj, rfl⟩ := hpq
        refine ⟨⟨fun hp => (hstep p j y hp hj).1, fun hq => ?_⟩, fun hp => (hstep p j y hp hj).2⟩
        simpa only [K.adj_adj] using (hstep _ j y hq hj).1
      | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
      | symm p q _ ih => exact ⟨ih.1.symm, fun hq => (ih.2 (ih.1.2 hq)).symm⟩
      | trans p q r _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hp => (ih'.2 (ih.1.1 hp)).trans (ih.2 hp)⟩
    exact ⟨(key f g hgen).1.1 hy, (key f g hgen).2 hy⟩
  choose fl pt hpt using K.surjective
  set W := {x | pt x ∈ P (fl x)}
  set ψ : X → ℂ := fun x => A (fl x) (pt x)
  have hW : ∀ f y, K.tri f y ∈ W ↔ y ∈ P f := fun f y =>
    ⟨fun h => (hkey _ _ _ _ (hpt (K.tri f y)) h).1, fun h => (hkey _ _ _ _ (hpt _).symm h).1⟩
  have hψ : ∀ f y, y ∈ P f → ψ (K.tri f y) = A f y := fun f y h =>
    (hkey _ _ _ _ (hpt _).symm h).2
  have hWo : IsOpen W := by
    have e : Wᶜ = ⋃ f, K.tri f '' (P f)ᶜ := by
      ext x
      refine ⟨fun hx => mem_iUnion.2 ⟨fl x, pt x, hx, hpt x⟩, fun hx hxW => ?_⟩
      obtain ⟨f, y, hy, rfl⟩ := mem_iUnion.1 hx
      exact hy ((hW f y).1 hxW)
    exact isClosed_compl_iff.1 (e ▸ isClosed_iUnion_of_finite fun f =>
      ((hP f).isClosed_compl.isCompact.image (K.tri f).continuous).isClosed)
  have hψc : ContinuousOn ψ W := continuousOn_iff_isClosed.2 fun C hC =>
    ⟨⋃ f, K.tri f '' (A f ⁻¹' C), isClosed_iUnion_of_finite fun f =>
      ((hC.preimage (hA f)).isCompact.image (K.tri f).continuous).isClosed, by
      ext x
      refine ⟨fun hx => ⟨mem_iUnion.2 ⟨fl x, pt x, hx.1, hpt x⟩, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
      obtain ⟨f, y, hy, rfl⟩ := mem_iUnion.1 hx.1
      rwa [mem_preimage, hψ f y ((hW f y).1 hx.2)]⟩
  have hψi : InjOn ψ W := fun x hx x' hx' h => by
    rw [← hpt x, ← hpt x']
    exact hinj _ _ _ _ hx hx' h
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hψi.toPartialEquiv ψ W) hψc
    (fun V hV => ?_) hWo, hW, hψ⟩
  rw [domRestrict_eq, image_comp]
  exact Port.isOpen_image_of_planeCharts hX Port.hasPlaneCharts_plane
    (hWo.isOpenMap_subtype_val V hV) (hψc.mono (Subtype.coe_image_subset _ _))
    (hψi.mono (Subtype.coe_image_subset _ _))

end FlagComplex

end FieldTheoryResults.Orbifold
