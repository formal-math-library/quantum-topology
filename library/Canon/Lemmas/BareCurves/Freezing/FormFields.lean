/-
Fields of endomorphisms that change the equation of a curve by given forms.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.SheetFields

/-!
# Fields for forms along a curve

Forms along a holomorphic curve are changes of its equation, when the almost complex structure is
moved by fields of endomorphisms.  If the curve passes its inner points once the fields have any
small support.

## Main result

* `BareCurves.exists_formFields`: the fields, and their coefficients.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [CompactSpace S] {J : EndoField E X} {u : S → X}

/-- **Fields for forms along a curve** that passes its inner points once.  When the structure is
moved by the fields `R`, the equation of the curve gets the forms `h` as new terms. -/
theorem exists_formFields (hJ : IsAlmostComplexStructure J) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hi : ∀ p ∈ (𝓡∂ 2).interior S, ∀ q, u q = u p → q = p)
    (hi' : ∀ p, Injective (curveDeriv (E := E) u p))
    (huJ : ∀ p b, curveDeriv (E := E) u p (turn b) = structureAt J (u p) (curveDeriv u p b))
    {O : Set X} (hO : IsOpen O) {n : ℕ} {h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hh : ∀ l, h l ∈ bundleForms J u (fun _ => .id ℝ E) ∧
      ∀ p ∈ tsupport (h l), p ∈ (𝓡∂ 2).interior S ∧ u p ∈ O) :
    ∃ (N : ℕ) (R : Fin N → EndoField E X) (Λ : (Fin n → ℝ) →L[ℝ] Fin N → ℝ),
      (∀ j x, IsSmoothEndoAt (R j) x) ∧ (∃ C ⊆ O, IsCompact C ∧ ∀ j, ∀ x ∉ C, R j x = 0) ∧
      ∀ c p b, let A : E →L[ℝ] E := ∑ j, Λ c j • structureAt (R j) (u p)
        A (structureAt J (u p) (curveDeriv u p (turn b))) -
          structureAt J (u p) (A (curveDeriv u p (turn b))) = ∑ l, c l • h l p b := by
  have hi := ‹∀ p ∈ (𝓡∂ 2).interior S, ∀ q, u q = u p → q = p›
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let D (q : S) : Set S := connectedComponentIn ((𝓡∂ 2).interior S) q
  have hD (q : S) : IsOpen (D q) := ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).connectedComponentIn
  let W (q : S) : Set X := kernImage u (D q)
  have hWo (q : S) : IsOpen (W q) := by
    rw [show W q = (u '' (D q)ᶜ)ᶜ from kernImage_eq_compl]
    exact ((hD q).isClosed_compl.isCompact.image hu.continuous).isClosed.isOpen_compl
  have hW (q : S) : u ⁻¹' W q = D q := Set.ext fun p => ⟨fun h => h rfl, fun h p' hp' =>
    hi p (connectedComponentIn_subset _ _ h) p' hp' ▸ h⟩
  have hW' (q) (hq : q ∈ (𝓡∂ 2).interior S) : connectedComponentIn (u ⁻¹' W q) q = D q := by
    rw [hW, isPreconnected_connectedComponentIn.connectedComponentIn (mem_connectedComponentIn hq)]
  obtain ⟨N, q, R, hR, hc⟩ := exists_sheetFields hu hO.isClosed_compl
    (O := {p | p ∈ (𝓡∂ 2).interior S ∧ u p ∈ O}) (W := W)
    (fun q hq => ⟨hq.1, hi' q, not_not.2 hq.2⟩)
    (fun q hq => ⟨hWo q, (hW q).ge (mem_connectedComponentIn hq.1),
        fun p hp p' _ h => (hi p (connectedComponentIn_subset _ _ ((hW' q hq.1).le hp)) p'
          h.symm).symm⟩)
    fun l => ⟨(hh l).1.1, (hh l).2⟩
  choose C hC hCO hRC using fun j => (hR j).2.2
  choose v hv using fun l => hc (Pi.single l 1)
  let Λ : (Fin n → ℝ) →L[ℝ] Fin N → ℝ :=
    ∑ l, (ContinuousLinearMap.proj l).smulRight (-(1 / 2 : ℝ) • v l)
  refine ⟨N, R, Λ, fun j => (hR j).2.1, ⟨⋃ j, C j, iUnion_subset fun j x hx =>
    not_not.1 (hCO j hx).2, isCompact_iUnion hC, fun j x hx => hRC j x fun h =>
      hx (mem_iUnion.2 ⟨j, h⟩)⟩, fun c p b => ?_⟩
  intro A
  have hA (b : EuclideanSpace ℝ (Fin 2)) :
      A (curveDeriv u p b) = (-(1 / 2 : ℝ)) • ∑ l, c l • h l p b := by
    have h1 (l : Fin n) : ∑ j, v l j • structureAt (R j) (u p) (curveDeriv u p b) = h l p b := by
      have h2 := hv l (fun _ _ => 1) (fun j p hp => ?_) p b
      · simpa [Pi.single_apply] using h2
      · rw [hW' _ (hR j).1.1, indicator_of_mem (hW _ ▸ hp), Pi.one_apply]
    simp only [A, Λ, ← h1, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hJJ (e : E) : structureAt J (u p) (structureAt J (u p) e) = -e :=
    congrArg (fun L : E →L[ℝ] E => L e) (hJ.comp_self (u p))
  rw [← huJ, hA, hA, turn_turn]
  simp only [map_smul, map_sum, map_neg, ((hh _).1.2 p b).2, hJJ, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by module

end BareCurves
