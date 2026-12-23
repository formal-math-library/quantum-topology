/-
Images of curves under the map of the second boundary torus to the first.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.PulledTight
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange

/-!
# Images under the gluing map

The gluing map followed by the elliptic involution has the lift `w ↦ H (-w).swap`.  It carries
closed curves and free homotopies to such, so the image of a curve whose class is no proper power
again has primitive holonomy.

## Main results

* `BorderedFloer.CurvePosition.isPrimitive_image`: the image of no proper power is primitive.
-/

open Set

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

variable {γ γ' : ℝ → ℝ × ℝ} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}

/-- Turning and interchanging the coordinates carries the lattice to itself. -/
theorem negSwap_add (x : ℝ × ℝ) (p : ℤ × ℤ) :
    (-(x + latticePoint p)).swap = (-x).swap + latticePoint (-p).swap := by
  simp [latticePoint, Prod.ext_iff, Prod.swap]
  constructor <;> ring

/-- Turning and interchanging the coordinates carries no other point to the lattice. -/
theorem negSwap_ne_latticePoint {x : ℝ × ℝ} (hx : ∀ p, x ≠ latticePoint p) (p : ℤ × ℤ) :
    (-x).swap ≠ latticePoint p := fun e => hx (-p).swap (by
  have := congrArg (fun w : ℝ × ℝ => (-w).swap) e
  simpa [latticePoint, Prod.swap] using this)

/-- The image of a closed curve under the gluing map is closed. -/
theorem isClosedCurve_image (hH : IsTorusChange H) (h : IsClosedCurve γ) :
    IsClosedCurve fun t => H (-γ t).swap := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  refine isClosedCurve_torusChange hH ⟨continuous_swap.comp hc.neg, ⟨(-p).swap, fun t => ?_⟩,
    fun t => negSwap_ne_latticePoint (ha t)⟩
  show (-γ (t + 1)).swap = _
  rw [hp, negSwap_add]

/-- The involution of the coordinates carries free homotopies to free homotopies. -/
theorem isFreelyHomotopic_negSwap (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => (-γ t).swap) fun t => (-γ' t).swap := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  refine ⟨fun u t => (-F u t).swap, (-p).swap, continuous_swap.comp hF.neg,
    fun u hu => ⟨?_, fun t => negSwap_ne_latticePoint ((hc u hu).2 t)⟩, funext fun t => by simp [h0],
    fun t => by simp only [h1, negSwap_add]⟩
  obtain ⟨⟨q, hq⟩, -⟩ := hc u hu
  exact ⟨(-q).swap, fun t => by simp only [hq, negSwap_add]⟩

/-- The image of a curve whose class is no proper power has primitive holonomy. -/
theorem isPrimitive_image (hH : IsTorusChange H) {c : DecoratedCurve} (hc : ¬ c.IsProperPower)
    {W : FreeGroup (Fin 2)} (hW : holonomy (fun t => H (-c.curve t).swap) = ConjClasses.mk W) :
    IsPrimitive W := by
  intro g n hn e
  obtain ⟨δ, hδ, hδg⟩ := exists_isImmersedCurve_holonomy (ConjClasses.mk g)
  have hcl := isClosedCurve_image hH c.isImmersed.1
  obtain ⟨v, hv⟩ := exists_isSheet_of_isClosedCurve hδ.1
  rw [holonomy_eq hv hδ.1, ConjClasses.mk_eq_mk_iff_isConj] at hδg
  obtain ⟨a, ha⟩ := isConj_iff.1 hδg.symm
  have h1 : IsFreelyHomotopic (fun t => H (-c.curve t).swap) fun t => δ (n * t) := by
    refine (isFreelyHomotopic_iff_holonomy_eq hcl (isClosedCurve_comp_mul hδ.1 n)).2 ?_
    rw [hW, e, holonomy_comp_mul hv hδ.1, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.2 ⟨a, by rw [← ha, conj_pow]⟩
  have h2 := isFreelyHomotopic_negSwap (isFreelyHomotopic_torusChange (isTorusChange_symm hH) h1)
  have hδ₁ : IsClosedCurve fun t => H.symm (δ t) :=
    isClosedCurve_torusChange (isTorusChange_symm hH) hδ.1
  have hδ₂ : IsClosedCurve fun t => (-H.symm (δ t)).swap := by
    obtain ⟨hc', ⟨p, hp⟩, ha'⟩ := hδ₁
    exact ⟨continuous_swap.comp hc'.neg, ⟨(-p).swap, fun t => by simp only [hp, negSwap_add]⟩,
      fun t => negSwap_ne_latticePoint (ha' t)⟩
  obtain ⟨δ', hδ', hδδ'⟩ := exists_isImmersedCurve_isFreelyHomotopic hδ₂
  refine hc ⟨δ', n, hn, hδ', isFreelyHomotopic_trans ?_ (isFreelyHomotopic_comp_mul hδδ' n)⟩
  convert h2 using 2 with t
  simp [Prod.swap]

end BorderedFloer.CurvePosition
