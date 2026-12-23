/-
The normalised Kontsevich integral of a string link is group-like.
-/
import Canon.Lemmas.Aarhus.UnitIntegral
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.GroupLike

/-!
# The normalised integral of a string link is group-like

Replacing a strand by parallels commutes with the splitting of diagrams.  So the parallels of the
integral of the unknot are group-like, and the normalised integral `Ž(T)` of a string link is the
exponential of a series of connected diagrams.

## Main results

* `Checks.Kontsevich.splitTensor_parallelStrands`: parallels and splitting.
* `Checks.Kontsevich.checkedStringLinkIntegral_mem_groupLikeSeries`: `Ž(T)` is group-like.
* `Checks.Kontsevich.exists_connected_log_checkedStringLinkIntegral`: its logarithm is connected.
-/

open scoped TensorProduct

noncomputable section

namespace Checks.Kontsevich

open Finset GradedCompletion Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.Strands
open _root_.Kontsevich _root_.Kontsevich.stringLinkIntegral FurtherTheory.StringLinkIntegral
open FurtherTheory.LogTree (symmEquiv)

section Parallels

variable {k : Type*} [CommRing k] {m : ℕ}

/-- The functions on the legs of a diagram with two colours are the pairs of functions on the legs
of each colour. -/
def legsSplit {L ι : Type*} (c : L → Fin 2) :
    (L → ι) ≃ ({l : L // c l = 0} → ι) × ({l : L // c l = 1} → ι) where
  toFun f := (fun l => f l, fun l => f l)
  invFun g l := if h : c l = 0 then g.1 ⟨l, h⟩ else g.2 ⟨l, by omega⟩
  left_inv f := by ext l; simp
  right_inv g := by
    ext l
    · simp [l.2]
    · simp [l.2]

/-- The parts of a diagram whose legs are lifted to parallels are the lifted parts. -/
theorem of_part_liftLegs (D : TangleDiagram Unit) (f : D.L → Fin m) (c : D.V ⊕ D.L → Fin 2)
    (h : D.IsNodeColoring c) (h' : (D.liftLegs f).IsNodeColoring c) (i : Fin 2) :
    of k (fun _ : Fin m => SiteKind.interval) ((D.liftLegs f).part c h' i) =
      of k _ ((D.part c h i).liftLegs fun l => f l.1) := by
  refine of_iso (D := (D.part c h i).liftLegs fun l => f l.1) (E := (D.liftLegs f).part c h' i)
    (Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun j => ?_)
  · have e : ∀ y, halfEdgeEquiv (Equiv.refl (D.part c h i).V) (Equiv.refl (D.part c h i).L) y =
        y := by
      rintro (⟨v, j⟩ | a) <;> rfl
    refine (congrArg ((D.liftLegs f).part c h' i).graph.pair (e x)).trans ?_
    refine Eq.trans ?_ (e ((D.part c h i).graph.pair x)).symm
    have hincl : ∀ y, D.partIncl (fun a => c a = i) y =
        (D.liftLegs f).partIncl (fun a => c a = i) y := by
      rintro (⟨v, j⟩ | a) <;> rfl
    apply (D.partIncl_injective fun a => c a = i)
    exact (hincl _).trans <|
      ((D.liftLegs f).partIncl_restrictGraph_pair (fun a => c a = i) (h'.isPart i) x).trans <|
      (congrArg D.graph.pair (hincl x).symm).trans
        (D.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) x).symm
  · refine SiteKind.SameLegs.of_eq _ ?_
    refine Eq.trans ?_ (List.map_id _).symm
    change ((D.legs ()).filter fun l => f l = j).filterMap
        (fun l => if h : c (Sum.inr l) = i then some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i})
          else none) =
      ((D.legs ()).filterMap
        (fun l => if h : c (Sum.inr l) = i then some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i})
          else none)).filter fun l => f l.1 = j
    rw [List.filterMap_filter, List.filter_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    by_cases ha : c (Sum.inr a) = i <;> by_cases hj : f a = j <;> simp [ha, hj, Option.filter]

/-- **Parallels and splitting.** Splitting a diagram on parallels in two parts gives the parallels
of the parts. -/
theorem splitTensor_parallelStrands (x : StrandSpace k Unit) :
    splitTensor k (Fin m) (parallelStrands k m x) =
      TensorProduct.map (parallelStrands k m) (parallelStrands k m) (splitTensor k Unit x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    have hp (E : TangleDiagram Unit) : parallelStrands k m (of k _ E) =
        ∑ f : E.L → Fin m, of k (fun _ : Fin m => SiteKind.interval) (E.liftLegs f) :=
      lift_of _ _ _ _ _ _ E
    have hf (f : D.L → Fin m) : splitTensor k (Fin m) (of k _ (D.liftLegs f)) =
        ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
          of k (fun _ : Fin m => SiteKind.interval) ((D.part c h 0).liftLegs fun l => f l.1) ⊗ₜ[k]
            of k (fun _ : Fin m => SiteKind.interval) ((D.part c h 1).liftLegs fun l => f l.1)
          else 0 := by
      refine (splitMap_of _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_)
      by_cases h : D.IsNodeColoring c
      · have h' : (D.liftLegs f).IsNodeColoring c := h
        rw [dif_pos h, dif_pos h', TensorProduct.mk_apply, of_part_liftLegs D f c h h' 0,
          of_part_liftLegs D f c h h' 1]
      · have h' : ¬ (D.liftLegs f).IsNodeColoring c := h
        rw [dif_neg h, dif_neg h']
    rw [hp, map_sum, Finset.sum_congr rfl fun f _ => hf f, Finset.sum_comm, splitTensor,
      splitMap_of, splitSum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : D.IsNodeColoring c
    · simp only [dif_pos h]
      rw [TensorProduct.mk_apply, TensorProduct.map_tmul, hp, hp, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (legsSplit fun l => c (Sum.inr l)) _ _ fun f => rfl
    · simp only [dif_neg h, map_zero, Finset.sum_const_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

end Parallels

variable {m : ℕ}

open checkedStringLinkIntegral

/-- The series `ν` on an interval goes to its square under splitting. -/
theorem splitTensor_lineNu (d : ℕ) :
    splitTensor ℂ Unit (lineNu d) = ∑ p ∈ antidiagonal d, lineNu p.1 ⊗ₜ lineNu p.2 := by
  have hx := isComulSquare_inverse_hump.pow 1
  have hsplit : splitMap circle_ne_circledAsterisk (TensorProduct.mk ℂ _ _) (humpPower 1 d) =
      ∑ p ∈ antidiagonal d, humpPower 1 p.1 ⊗ₜ humpPower 1 p.2 := by
    rw [humpPower, splitMap_ofChordSpace, hx d, map_sum, map_sum]
    simp [humpPower]
  have h1 : splitMap (fun _ e => by cases e) (TensorProduct.mk ℂ _ _)
      (of ℂ (fun _ : Unit => SiteKind.interval) (TangleDiagram.empty Unit)) =
        of ℂ _ (TangleDiagram.empty Unit) ⊗ₜ of ℂ _ (TangleDiagram.empty Unit) := splitTensor_one
  refine (splitMap_connSum _ () (Or.inl rfl) _ _).trans ?_
  rw [hsplit, h1, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul]
  rfl

/-- The series `Δ_X ν` is group-like. -/
theorem parallelNu_mem_groupLikeSeries : parallelNu m ∈ groupLikeSeries ℂ (Fin m) := by
  refine mem_groupLikeSeries_of_split fun d => ?_
  have h (e : ℕ) : component _ e (parallelNu m) = parallelStrands ℂ m (lineNu e) := by
    rw [parallelNu, component_mk]
  simp only [h, splitTensor_parallelStrands, splitTensor_lineNu, map_sum, TensorProduct.map_tmul]

/-- **The normalised integral `Ž(T)` is group-like.** For a string link `T` in Morse position
with any framing, splitting `Ž(T)` in two gives the product of its two copies. -/
theorem checkedStringLinkIntegral_mem_groupLikeSeries {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hM : T.IsMorse) (w : Fin m → ℤ) :
    checkedStringLinkIntegral T w ∈ groupLikeSeries ℂ (Fin m) := by
  have h0 := mul_mem parallelNu_mem_groupLikeSeries
    (stringLinkIntegral_mem_groupLikeSeries_of_isMorse hT hM w)
  have h (y : ℕ → StrandSpace ℂ (Fin m))
      (hy : ∀ d, splitTensor ℂ (Fin m) (y d) = ∑ p ∈ antidiagonal d, y p.1 ⊗ₜ y p.2)
      (l : List (Fin m)) (d : ℕ) :
      splitTensor ℂ (Fin m) (l.foldr (fun i y => normalize i 1 y) y d) =
        ∑ p ∈ antidiagonal d, l.foldr (fun i y => normalize i 1 y) y p.1 ⊗ₜ
          l.foldr (fun i y => normalize i 1 y) y p.2 := by
    induction l generalizing d with
    | nil => exact hy d
    | cons i l ih => exact splitTensor_joinAt i (isComulSquare_inverse_hump.pow 1) ih d
  refine mem_groupLikeSeries_of_split fun d => ?_
  simp only [checkedStringLinkIntegral, component_mk]
  refine h _ (fun e => ?_) _ d
  have e' := congrArg (PowerSeries.coeff e) h0
  rw [squareSeries, PowerSeries.coeff_mul] at e'
  simp only [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map] at e'
  refine (show _ = _ from e').trans (Finset.sum_congr rfl fun p _ => ?_)
  simp [component_apply]

/-- **The logarithm of `Ž(T)` is connected.** Every term is the image, under the symmetrization
map, of a combination of connected diagrams. -/
theorem exists_connected_log_checkedStringLinkIntegral {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hM : T.IsMorse) (w : Fin m → ℤ) (n : ℕ) :
    ∃ b ∈ Submodule.span ℂ {x | ∃ D : TangleDiagram (Fin m), D.graph.Connected ∧ D.degree = n ∧
      x = of ℂ (fun _ : Fin m => SiteKind.asterisk) D},
      symmEquiv m b = component _ n (log (checkedStringLinkIntegral T w)) :=
  exists_connected_symmEquiv_eq (checkedStringLinkIntegral_mem_groupLikeSeries hT hM w)
    (Aarhus.UnitIntegral.component_zero_checked T w) n

end Checks.Kontsevich

end
