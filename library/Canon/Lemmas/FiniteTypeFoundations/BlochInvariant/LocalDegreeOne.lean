/-
The local degree of the homeomorphism of admissible data.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.RefinedIndependence
import Canon.Lemmas.Triangulation.OrderedGluingLocalClass

/-!
# The local degree of admissible data

A tetrahedron of hyperbolic space that embeds in the compactification has at its interior points
the standard class of the quotient times its sign and a universal unit. So the signed tetrahedra
of admissible data have there the class of that tetrahedron with its sign, which says that their
homeomorphism has degree one.

## Main results

* `Hyperbolic.relativeClass_ofPoint_comp`
* `Hyperbolic.AdmissibleData.localClass_sign_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **The class of an embedded tetrahedron** at an interior point. -/
theorem relativeClass_ofPoint_comp {c : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ p : UpperHalfSpace, Carries stdClass ν (AdmissibleData.projCoord S) p.coordinates)
    (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace))
    (P : C(stdSimplex ℝ (Fin 4), CuspCompactification S.Γ))
    (hP : ∀ u, P u = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (s u)))
    (hs : Function.Injective P) (v : stdSimplex ℝ (Fin 4)) (hv : ∀ i, 0 < v.1 i) :
    (simplexSign (fun u => (s u).coordinates) = 1 ∨
      simplexSign (fun u => (s u).coordinates) = -1) ∧
      relativeClass ({P v}ᶜ : Set _) (single P 1) =
        c • simplexSign (fun u => (s u).coordinates) • ν (P v) := by
  obtain ⟨u, hu, rfl⟩ := exists_mem_openSimplex hv
  have hpos : ∀ w ∈ openSimplex, simplexMap (fun x => (s x).coordinates) w =
      (s (simplexRetract w)).coordinates := fun w hw => by
    rw [simplexMap, dif_pos hw, simplexRetract_of_mem hw]
  have hsinj : Function.Injective s := fun x x' e =>
    hs (by rw [hP, hP, e])
  obtain ⟨hsign, hdeg⟩ := carries_simplexSign (σ := fun x => (s x).coordinates)
    ((continuous_coordinates.comp (s.continuous.comp simplexRetract.continuous)).continuousOn.congr
      hpos)
    (fun w hw w' hw' e => by
      rw [hpos w hw, hpos w' hw'] at e
      by_contra hne
      exact mapsTo_simplexRetract hw' hne (hsinj (coordinates_injective e)))
  refine ⟨hsign, relativeClass_single_of_carries
    (μ := simplexSign (fun x => (s x).coordinates) • ν) P hu
    (fun _ e => hs e) (hc u hu) ?_⟩
  refine ((hdeg u hu).comp (Carries.zsmul (by rw [hpos u hu]; exact hν _) _)).congr ?_
  filter_upwards [isOpen_openSimplex.mem_nhds hu] with w hw
  rw [Function.comp_apply, hpos w hw, AdmissibleData.projCoord_apply]
  exact (hP _).symm

namespace AdmissibleData

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The signed tetrahedra of admissible data have local degree one** at each interior point of a
tetrahedron of hyperbolic space that embeds in the compactification. -/
theorem localClass_sign_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace))
    (P : C(stdSimplex ℝ (Fin 4), CuspCompactification S.Γ))
    (hP : ∀ u, P u = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (s u)))
    (hs : Function.Injective P) (v : stdSimplex ℝ (Fin 4)) (hv : ∀ i, 0 < v.1 i) :
    D.gluing.localClass D.sign ⟨D.homeo, D.homeo.continuous⟩ (P v) =
      simplexSign (fun u => (s u).coordinates) •
        relativeHomology.ofSimplex ℤ Set.univ {P v}ᶜ (Set.subset_univ _) 3 P := by
  obtain ⟨c, -, hc⟩ := exists_simplexClass
  obtain ⟨ν, hν, hfam⟩ := exists_pointClass (S := S) hΓ
  obtain ⟨hsign, hσ⟩ := relativeClass_ofPoint_comp hc hν s P hP hs v hv
  rw [D.gluing.localClass_eq_relativeClass D.sign ⟨D.homeo, D.homeo.continuous⟩ (P v)
    D.imageSimplex fun t x => rfl]
  show relativeClass _ D.imageChain = _
  rw [D.relativeClass_imageChain_eq_smul hΓ h hc hν hfam (y := P v) ⟨s v, (hP v).symm⟩,
    ← relativeClass_single, hσ, smul_comm c, smul_smul]
  rcases hsign with e | e <;> simp [e]

end AdmissibleData

end Hyperbolic

end
