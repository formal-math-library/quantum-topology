/-
Homology classes of pairs on a four-manifold are its `Spin^c` structures in the traditional sense.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Equivalence
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.CurveExtension
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Existence
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.OfPair
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Orthogonal
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Transport
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Uniqueness

/-!
# Homology classes of pairs and `Spin^c` structures

On a compact oriented Riemannian four-manifold `X` a `Spin^c` structure in the traditional sense is
a lift of the positive orthonormal frames to `Spin^c(4)`.  Its positive spinors have a section
without zeros off finitely many interior points, and Clifford multiplication turns the section into
an almost complex structure there.  This pair is determined up to homology, and every homology class
of pairs comes from exactly one `Spin^c` structure.

## Main results

* `FloerAnalysis.SpinCLift.HasPair.isEquivalent`: structures with homologous pairs are equivalent.
* `FloerAnalysis.SpinCLift.existsUnique_equiv`: the equivalence classes of `Spin^c` structures are
  the homology classes of pairs.
-/

open scoped Manifold ContDiff Quaternion
open Bundle Set

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T T' : SpinCLift g oX} {S S' : AlmostComplexPair oX}

/-- **Structures with homologous pairs are equivalent.** -/
theorem HasPair.isEquivalent (h : T.HasPair S) (h' : T'.HasPair S') (hS : S.Homologous S') :
    T.IsEquivalent T' := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨ψ', hψ'⟩ := h'
  obtain ⟨C, H, hC, hP, hH, h01⟩ := hS
  have hCc : IsClosed C := hC.isCompact.isClosed
  have hPC : Cᶜ ⊆ (S.punctures : Set X)ᶜ := compl_subset_compl.2 (subset_union_left.trans hP)
  have hPC' : Cᶜ ⊆ (S'.punctures : Set X)ᶜ := compl_subset_compl.2 (subset_union_right.trans hP)
  obtain ⟨H', hH', hg, hHH'⟩ := hH.exists_orthogonal g
  have h0 : ∀ x ∈ Cᶜ, H' 0 x = S.J x := fun x hx =>
    (hHH' 0 (left_mem_Icc.2 zero_le_one) x hx fun v w => by
      rw [(h01 x hx).1]
      exact hψ.isOrthogonalOn x (hPC hx) v w).trans (h01 x hx).1
  have h1 : ∀ x ∈ Cᶜ, H' 1 x = S'.J x := fun x hx =>
    (hHH' 1 (right_mem_Icc.2 zero_le_one) x hx fun v w => by
      rw [(h01 x hx).2]
      exact hψ'.isOrthogonalOn x (hPC' hx) v w).trans (h01 x hx).2
  obtain ⟨φ, hφ⟩ := (hψ.congr hPC h0).exists_transport hCc.isOpen_compl hH' hg
  obtain ⟨P, hP⟩ := hφ.exists_isIsoOn (hψ'.congr hPC' h1)
  exact hP.isEquivalent hCc hC.liesOnSmoothCurves

/-- Being equivalent is an equivalence relation. -/
theorem equivalence_isEquivalent : Equivalence (IsEquivalent (g := g) (oX := oX)) where
  refl T := by
    obtain ⟨S, hS⟩ := T.exists_hasPair
    exact hS.isEquivalent hS (.refl S)
  symm {T T'} h := by
    obtain ⟨S, hS⟩ := T.exists_hasPair
    exact (hS.of_isEquivalent h).isEquivalent hS (.refl S)
  trans {T T' T''} h h' := by
    obtain ⟨S, hS⟩ := T.exists_hasPair
    exact hS.isEquivalent ((hS.of_isEquivalent h).of_isEquivalent h') (.refl S)

variable (g oX) in
/-- **Homology classes of pairs are `Spin^c` structures in the traditional sense**: the class of a
`Spin^c` structure goes to the class of the pair of each of its spinor fields without zeros off
finitely many interior points. -/
theorem existsUnique_equiv :
    ∃! Φ : Quot (fun T T' : SpinCLift g oX => T.IsEquivalent T') ≃ SpinCStructure oX,
      ∀ (T : SpinCLift g oX) (S : AlmostComplexPair oX), T.HasPair S →
        Φ (Quot.mk _ T) = S.spinC := by
  choose S hS using exists_hasPair (g := g) (oX := oX)
  have hS' : ∀ (T : SpinCLift g oX) (S' : AlmostComplexPair oX), T.HasPair S' →
      (S T).spinC = S'.spinC := fun T S' h => AlmostComplexPair.spinC_eq_iff.2 ((hS T).homologous h)
  let f : Quot (IsEquivalent (g := g) (oX := oX)) → SpinCStructure oX :=
    Quot.lift (fun T => (S T).spinC) fun T T' h => (hS' T' _ ((hS T).of_isEquivalent h)).symm
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨T⟩ ⟨T'⟩ h
      exact Quot.sound ((hS T).isEquivalent (hS T') (AlmostComplexPair.spinC_eq_iff.1 h))
    · rintro ⟨S₀⟩
      obtain ⟨S₁, h₁, hg⟩ := S₀.exists_homologous_orthogonal g
      obtain ⟨T, hT⟩ := S₁.exists_spinCLift hg
      exact ⟨Quot.mk _ T, (hS' T S₁ hT).trans (AlmostComplexPair.spinC_eq_iff.2 h₁).symm⟩
  refine ⟨Equiv.ofBijective f hf, hS', fun Φ hΦ => ?_⟩
  ext ⟨T⟩
  exact hΦ T _ (hS T)

end FloerAnalysis.SpinCLift
