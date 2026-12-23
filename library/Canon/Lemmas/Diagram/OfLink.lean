/-
The vertical projection of a link in general position, as a plane diagram.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The plane diagram of a link in general position

A parametrized link in `ℝ³` is in general position with respect to the vertical direction when
its vertical projection is an immersed curve whose only multiple points are transversal double
points.  Its projection is then a plane diagram, the overcrossing at each crossing being the
branch that lies higher on the link.

## Main definitions and results

* `Diagram.vertProjL`: the vertical projection as a continuous linear map.
* `Diagram.PlaneDiagram.ofLink`: the plane diagram of a link in general position.
* `Diagram.PlaneDiagram.isProjectionOf_ofLink`: it is the projection of the link.
* `Diagram.PlaneDiagram.ofLinkInjective`: the diagram without crossings of a link whose
  projection is an embedded curve, and `Diagram.PlaneDiagram.crossingNumber_ofLinkInjective`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

/-- The vertical projection `(x, y, z) ↦ (x, y)` as a continuous linear map. -/
def vertProjL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := vertProj
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [vertProj]
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [vertProj] }

/-- The continuous linear map `Diagram.vertProjL` is the vertical projection. -/
theorem vertProjL_apply (p : EuclideanSpace ℝ (Fin 3)) : vertProjL p = vertProj p := rfl

/-- The velocity of the vertical projection of a differentiable curve is the projection of its
velocity. -/
theorem deriv_vertProj_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) : deriv (fun s => vertProj (γ s)) t = vertProj (deriv γ t) :=
  (vertProjL.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- Two points of `ℝ³` with the same vertical projection and the same height are equal. -/
theorem eq_of_vertProj_eq_of_apply_two_eq {p q : EuclideanSpace ℝ (Fin 3)}
    (h : vertProj p = vertProj q) (hz : p 2 = q 2) : p = q := by
  have h0 : p 0 = q 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa [vertProj] using this
  have h1 : p 1 = q 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [vertProj] using this
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact hz

/-- Shifting the first parameter by the period does not change the relation
`Diagram.SameParam`. -/
theorem sameParam_add_period {n : ℕ} {i j : Fin n} {s t : ℝ} :
    SameParam i j (s + 2 * Real.pi) t ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    exact ⟨rfl, k - 1, by push_cast; linarith⟩
  · rintro ⟨rfl, k, hk⟩
    exact ⟨rfl, k + 1, by push_cast; linarith⟩

namespace PlaneDiagram

variable {n : ℕ}

/-- Two parameters that are the same point of the circles have the same image on a link. -/
theorem link_apply_eq_of_sameParam
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    {s t : ℝ} (h : SameParam i j s t) : L i s = L j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hk.le)
      (le_sub_iff_add_le'.1 hk.ge)
  rw [hs]
  exact (L.periodic i).int_mul k t

/-- The plane diagram of a parametrized link `L` in `ℝ³` in general position with respect to the
vertical direction: the planar part of the velocity of `L` vanishes nowhere, two distinct points
of the circles with the same vertical projection have linearly independent planar velocities, and
no three distinct points of the circles have the same vertical projection.  The curves of the
diagram are the vertical projections of the components of `L`, and the overcrossing at a crossing
is the branch whose point of `L` is the higher one. -/
def ofLink (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) : PlaneDiagram n where
  toFun i t := vertProj (L i t)
  contDiff' i := vertProjL.contDiff.comp (L.contDiff i)
  periodic' i t := congrArg vertProj (L.periodic i t)
  deriv_ne_zero' i t := by
    rw [deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)]
    exact himm i t
  transversal' i j s t h hne := by
    rw [deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) s),
      deriv_vertProj_comp ((L.contDiff j).differentiable (by simp) t)]
    exact htrans i j s t h hne
  no_triple' := htriple
  IsOver i s := ∃ j t, vertProj (L i s) = vertProj (L j t) ∧ ¬ SameParam i j s t ∧ L j t 2 < L i s 2
  isOver_periodic' i t := by
    rw [L.periodic i t]
    exact exists_congr fun j => exists_congr fun u => and_congr_right fun _ =>
      and_congr_left fun _ => not_congr sameParam_add_period
  isOver_crossing' := fun _ _ ⟨j, t, h, hne, _⟩ => ⟨j, t, h, hne⟩
  isOver_xor' i j s t h hne := by
    have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
    constructor
    · rintro ⟨j', t', h1, hne1, hlt⟩ ⟨j'', t'', h2, hne2, hlt2⟩
      have e1 : L j' t' = L j t := by
        rcases htriple j i j' t s t' h.symm h1 with h3 | h3 | h3
        · exact absurd h3 hne'
        · exact absurd h3 hne1
        · exact (link_apply_eq_of_sameParam L h3).symm
      have e2 : L j'' t'' = L i s := by
        rcases htriple i j j'' s t t'' h h2 with h3 | h3 | h3
        · exact absurd h3 hne
        · exact absurd h3 hne2
        · exact (link_apply_eq_of_sameParam L h3).symm
      rw [e1] at hlt
      rw [e2] at hlt2
      exact lt_asymm hlt hlt2
    · intro hno
      rcases lt_trichotomy (L j t 2) (L i s 2) with hlt | heq | hgt
      · exact ⟨j, t, h, hne, hlt⟩
      · exfalso
        have hij := L.injective (eq_of_vertProj_eq_of_apply_two_eq h heq.symm)
        exact hne hij
      · exact absurd ⟨i, s, h.symm, hne', hgt⟩ hno

/-- The curves of the diagram of a link in general position are the vertical projections of its
components. -/
theorem ofLink_apply (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) (i : Fin n) (t : ℝ) :
    ofLink L himm htrans htriple i t = vertProj (L i t) := rfl

/-- The overcrossings of the diagram of a link in general position: the branches through a
crossing whose point on the link is higher than the point of the other branch. -/
theorem isOver_ofLink_iff
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) (i : Fin n) (s : ℝ) :
    (ofLink L himm htrans htriple).IsOver i s ↔
      ∃ j t, vertProj (L i s) = vertProj (L j t) ∧ ¬ SameParam i j s t ∧ L j t 2 < L i s 2 :=
  Iff.rfl

/-- The diagram of a link in general position is the vertical projection of the link. -/
theorem isProjectionOf_ofLink
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) :
    (ofLink L himm htrans htriple).IsProjectionOf L := by
  refine ⟨fun _ _ => rfl, fun i j s t h hne => ⟨?_, fun hlt => ⟨j, t, h, hne, hlt⟩⟩⟩
  rintro ⟨j', t', h1, hne1, hlt⟩
  have e1 : L j' t' = L j t := by
    rcases htriple j i j' t s t' h.symm h1 with h3 | h3 | h3
    · exact absurd h3.symm hne
    · exact absurd h3 hne1
    · exact (link_apply_eq_of_sameParam L h3).symm
  rwa [e1] at hlt

/-- The diagram of a link in general position is a diagram of the link. -/
theorem isDiagramOf_ofLink
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) :
    (ofLink L himm htrans htriple).IsDiagramOf L :=
  ⟨L, ⟨fun _ => L, fun i => (L.contMDiff i).comp contMDiff_snd, rfl, rfl⟩,
    isProjectionOf_ofLink L himm htrans htriple⟩

/-- The diagram without crossings of a parametrized link in `ℝ³` whose vertical projection is an
embedded curve: the planar part of the velocity vanishes nowhere and two points of the circles
with the same vertical projection are the same point. -/
def ofLinkInjective (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t) :
    PlaneDiagram n :=
  ofLink L himm (fun i j s t h hne => absurd (hinj i j s t h) hne)
    (fun i j _ s t _ h _ => Or.inl (hinj i j s t h))

/-- The diagram of a link with embedded vertical projection is a diagram of the link. -/
theorem isDiagramOf_ofLinkInjective
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t) :
    (ofLinkInjective L himm hinj).IsDiagramOf L :=
  isDiagramOf_ofLink L himm _ _

/-- The diagram of a link with embedded vertical projection has no crossing. -/
theorem crossings_ofLinkInjective
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t) :
    (ofLinkInjective L himm hinj).crossings = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (hinj i j s t (h1.trans h2.symm))

/-- The diagram of a link with embedded vertical projection has crossing number zero. -/
theorem crossingNumber_ofLinkInjective
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t) :
    (ofLinkInjective L himm hinj).crossingNumber = 0 := by
  rw [crossingNumber, crossings_ofLinkInjective, Set.ncard_empty]

end PlaneDiagram

end Diagram
