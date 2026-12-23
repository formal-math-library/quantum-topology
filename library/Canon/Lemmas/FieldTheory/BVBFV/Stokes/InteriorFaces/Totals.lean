/-
The faces in the interior vanish if their totals do.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum

/-!
# Faces in the interior and their totals

The constants and powers of `ħ` of a graph depend only on its number of edges.  So the faces in the
interior vanish as soon as their totals over the graphs with given numbers of vertices and edges do.
The totals of the faces where two vertices meet vanish by the classical master equation if those of
several edges do.

## Main results

* `BVBFV.sum_hbarMonomial_eq_zero_of_edgeCount`: a sum over graphs by the number of edges.
* `BVBFV.interiorFaceSum_eq_zero_of_totals`: the faces vanish if the totals do.
* `BVBFV.interiorFaceSum_eq_zero_of_totals_beyondTwo`: the same for more than two vertices.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K : ℕ} {l : List (G.variables ι).Point}

open Classical in
/-- A sum over graphs with their constants and powers of `ħ` vanishes if the sums without them over
the graphs with each number of edges do. -/
theorem sum_hbarMonomial_eq_zero_of_edgeCount
    (F : ∀ τ : Fin K → V.Monomial, (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → ℂ)
    (h : ∀ e : ℕ, ∑ τ : Fin K → V.Monomial,
      ∑ Γ with IsGraph V G τ l Γ ∧ edgeCount V G τ l Γ = e, F τ Γ = 0) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ * F τ Γ)
        (graphExponent Γ + 1) = 0 := by
  have hS := Finset.sum_sigma (Finset.univ : Finset (Fin K → V.Monomial))
    (fun τ => Finset.univ.filter (IsGraph V G τ l)) fun z =>
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant z.2 * F z.1 z.2)
        (graphExponent z.2 + 1)
  rw [← hS, ← Finset.sum_fiberwise_of_maps_to (g := fun z => edgeCount V G z.1 l z.2)
    fun z hz => Finset.mem_image_of_mem _ hz]
  refine Finset.sum_eq_zero fun e _ => ?_
  have he := h e
  rw [← Finset.sum_sigma Finset.univ (fun τ => Finset.univ.filter fun Γ =>
    IsGraph V G τ l Γ ∧ edgeCount V G τ l Γ = e) fun z => F z.1 z.2] at he
  have hf : (((Finset.univ : Finset (Fin K → V.Monomial)).sigma fun τ =>
      Finset.univ.filter (IsGraph V G τ l)).filter fun z => edgeCount V G z.1 l z.2 = e) =
      Finset.univ.sigma fun τ => Finset.univ.filter fun Γ =>
        IsGraph V G τ l Γ ∧ edgeCount V G τ l Γ = e := by
    ext z
    simp
  rw [hf]
  set c : ℂ := (-1) ^ (n + 1) * Complex.I *
    (Complex.I ^ K * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ e)
  set m : ℤ := (e : ℤ) - K - ∑ b, ((blockAt G l b).2.length : ℤ) + 1
  refine (Finset.sum_congr rfl fun z hz => ?_ : _ = ∑ z ∈ _, hbarMonomial c m *
    hbarMonomial (F z.1 z.2) 0).trans ?_
  · have hze := (Finset.mem_filter.1 (Finset.mem_sigma.1 hz).2).2.2
    rw [hbarMonomial_mul, add_zero, graphConstant, graphExponent, hze]
  · rw [← Finset.mul_sum, ← hbarMonomial_sum, he]
    simp [hbarMonomial]

open Classical in
/-- **The faces in the interior vanish** if for each number of edges their totals over all graphs
do, those where two vertices meet and those where more do. -/
theorem interiorFaceSum_eq_zero_of_totals
    (htwo : ∀ e : ℕ, ∑ τ : Fin K → V.Monomial, ∑ Γ with IsGraph V G τ l Γ ∧
      edgeCount V G τ l Γ = e, ∑ T : InteriorStratum K with T.1.card = 2,
        graphFaceValue Γ (Sum.inr T) = 0)
    (hmany : ∀ e : ℕ, ∑ τ : Fin K → V.Monomial, ∑ Γ with IsGraph V G τ l Γ ∧
      edgeCount V G τ l Γ = e, ∑ T : InteriorStratum K with 3 ≤ T.1.card,
        graphFaceValue Γ (Sum.inr T) = 0) :
    interiorFaceSum V K l = 0 := by
  rw [interiorFaceSum, sum_hbarMonomial_eq_zero_of_edgeCount _ fun e => ?_, smul_zero]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (htwo e) (hmany e)).trans (add_zero 0))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun T : InteriorStratum K => T.1.card = 2]
  refine congrArg (_ + ·) (Finset.sum_congr (Finset.filter_congr fun T _ => ?_) fun _ _ => rfl)
  have := T.2
  omega

open Classical in
/-- **The faces in the interior vanish**, by the classical master equation, if the hidden faces of
two vertices do, and for each number of edges the total over all graphs of the faces where more
vertices meet. -/
theorem interiorFaceSum_eq_zero_of_totals_beyondTwo [Fintype ι] [DecidableEq ι]
    (hG : IsStokesGaugeData P G) (hcme : V.SatisfiesCME)
    (htwo : ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceTotal V G 0 w x v = 0)
    (hmany : ∀ e : ℕ, ∑ τ : Fin K → V.Monomial, ∑ Γ with IsGraph V G τ l Γ ∧
      edgeCount V G τ l Γ = e, ∑ T : InteriorStratum K with 3 ≤ T.1.card,
        graphFaceValue Γ (Sum.inr T) = 0) :
    interiorFaceSum V K l = 0 :=
  interiorFaceSum_eq_zero_of_beyondTwo hG hcme htwo K l
    (sum_hbarMonomial_eq_zero_of_edgeCount _ hmany)

end BVBFV

end
