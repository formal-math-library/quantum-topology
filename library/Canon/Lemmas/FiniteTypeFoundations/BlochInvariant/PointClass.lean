/-
The class of a cycle of the compactification at the points of the manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalClass
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Separation
import Canon.Lemmas.SingularHomology.ClassConstancy

/-!
# The class of a cycle at the points of the manifold

The standard class of hyperbolic space gives one class at each point of the quotient, and these
form a family of generators. A cycle of the compactification has the same multiple of this class
at all points of the quotient.

## Main results

* `Hyperbolic.AdmissibleData.exists_pointClass`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.relativeClass_eq_smul_of_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The points of the manifold form a preconnected set of the compactification. -/
theorem CompleteStructure.isPreconnected_range_mk_ofPoint (S : CompleteStructure X) :
    IsPreconnected
      (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)) :=
  isPreconnected_range
    (CuspCompactification.continuous_mk.comp CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous)

/-- **The standard class on the quotient** comes from the standard class at every point of
hyperbolic space, and it is a family of generators on the points of the quotient. -/
theorem AdmissibleData.exists_pointClass (hΓ : S.IsOriented) :
    ∃ ν : ClassFamily 3 (CuspCompactification S.Γ),
      (∀ p : UpperHalfSpace, Carries stdClass ν (projCoord S) p.coordinates) ∧
        IsFamilyOn ν
          (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)) := by
  classical
  choose νp hνp _ using exists_class (S := S) hΓ
  let ν : ClassFamily 3 (CuspCompactification S.Γ) := fun y =>
    if h : ∃ q, CuspCompactification.mk (CuspidalHalfSpace.ofPoint q) = y then νp h.choose y
    else 0
  have hν : ∀ p : UpperHalfSpace, Carries stdClass ν (projCoord S) p.coordinates := fun p => by
    have hex : ∃ q, CuspCompactification.mk (CuspidalHalfSpace.ofPoint q) =
        projCoord S p.coordinates := ⟨p, (projCoord_apply S p).symm⟩
    obtain ⟨γ, hγ, hγp⟩ := CompleteStructure.exists_ofPoint_eq_of_mk_eq
      (hex.choose_spec.trans (projCoord_apply S p))
    have hc := hνp hex.choose γ hγ
    rw [Sum.inl_injective hγp] at hc
    exact hc.congr_target (by simp only [ν, dif_pos hex])
  have := S.t1Space_cuspCompactification
  refine ⟨ν, hν, IsFamilyOn.of_local ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨U, hU, hpU, hUc, hf⟩ := exists_isOpenEmbedding_projCoord hΓ p
  refine ⟨projCoord S '' U, ⟨_, hpU, projCoord_apply S p⟩, ?_,
    (isFamilyOn_stdClass.mono hU (subset_univ U)).image hf fun u hu => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨q, rfl⟩ := hUc hu
    exact ⟨q, (projCoord_apply S q).symm⟩
  · obtain ⟨q, rfl⟩ := hUc hu
    exact hν q

namespace CompleteStructure.IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {z : SChain (CuspCompactification S.Γ) 3} {y y' : CuspCompactification S.Γ}

/-- **A cycle has one multiple of a family of generators at all points of the manifold.** -/
theorem relativeClass_eq_smul_of_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hz : sbdry (CuspCompactification S.Γ) 2 z = 0) {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : IsFamilyOn ν
      (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)))
    (d : ℤ) (hy : y ∈ range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
    (hy' : y' ∈ range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
    (e : relativeClass ({y}ᶜ : Set _) z = d • ν y) :
    relativeClass ({y'}ᶜ : Set _) z = d • ν y' := by
  have := h.t2Space_cuspCompactification hΓ
  obtain ⟨hO, hchart, ω, hc, -, hω⟩ := hν
  refine relativeClass_eq_of_isPreconnected S.isPreconnected_range_mk_ofPoint hchart z
    (fun τ hτ => by simp [hz] at hτ) (μ := fun p => d • ν p) (fun p hp => ?_) hy e hy'
  obtain ⟨U, hU, hpU, w, hw⟩ :=
    hc.exists_of_map_eq _ hO.isOpenEmbedding_subtypeVal hω ⟨p, hp⟩
  exact ⟨U, hU, hpU, d • w, fun q hq => by rw [map_zsmul, hw q hq]⟩

end CompleteStructure.IsCuspCoordinates

end Hyperbolic

end
