/-
The exponentiated actions of fields on three-manifolds.
-/
import Canon.Lemmas.ChernSimons.FieldActions
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.Geometry.Manifold.SmoothSingularCycles

/-!
# Actions of fields

Over a closed manifold the action of a field is the holonomy of the pulled back character and,
for a bundle with a section, the exponential of the integral of the Chern–Simons form.  Its other
laws are in `Canon.Lemmas.ChernSimons.FieldActions`.

## Main results

* `ChernSimons.isHolonomy_of_isActionOf`, `ChernSimons.isSectionAction_of_isActionOf`
-/

open Bundle MulOpposite Manifold ComplexConjugate
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

open UniversalData Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- The action of a closed field takes at every point the phase of the image of a fundamental
cycle. -/
theorem action_apply_eq_of_isEmpty {W : ThreeManifoldField I G} {s :
    D.line W.boundary.surface.orientation W.boundary.connection}
    (hs : IsActionOf D W s) [IsEmpty W.boundary.surface.carrier]
    (F : PrincipalBundle.connectionMaps D.connection W.connection) {f : W.carrier → D.B}
    (hf : ContMDiff (𝓡∂ 3) D.IB ∞ f) (hfF : ∀ p, f (W.bundle.proj p) = D.bundle.proj (F.1 p))
    (x : SmoothFundamentalCycle W.orientation 3)
    (F' : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
    (y : SmoothFundamentalCycle W.boundary.surface.orientation 2) :
    s.1 F' y = D.cochainPhase (pushChain hf 3 x.chain) := by
  have : IsEmpty W.boundary.bundle.E :=
    ⟨fun q => isEmptyElim (W.boundary.bundle.proj q)⟩
  exact hs F F' x y f hf (funext fun q => isEmptyElim q)
    (by rw [x.chainBoundary_eq_zero_of_isEmpty W.isBoundary, smoothChain_eq_zero y.chain, map_zero])
    hfF

/-- The action of a closed field is one number of modulus one. -/
theorem exists_number_of_isActionOf {W : ThreeManifoldField I G} {s :
    D.line W.boundary.surface.orientation W.boundary.connection}
    (hs : IsActionOf D W s) [IsEmpty W.boundary.surface.carrier] :
    ∃ z : Circle, ∀ F y, s.1 F y = z := by
  obtain ⟨t, -, ht, hunit⟩ := exists_isActionOf D W
  obtain ⟨e, he⟩ := exists_lineEquiv_of_isEmpty D (S := W.boundary) inferInstance
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  refine ⟨⟨e s, mem_sphere_zero_iff_norm.2 ?_⟩, he s⟩
  rw [ht s hs, ← he t F y]
  exact hunit F y

/-- The action of a closed field is the holonomy of the pulled back differential character. -/
theorem isHolonomy_of_isActionOf {W : ThreeManifoldField I G} {s :
    D.line W.boundary.surface.orientation W.boundary.connection}
    (hs : IsActionOf D W s) [IsEmpty W.boundary.surface.carrier] {z : Circle}
    (hz : ∀ F y, s.1 F y = z) : IsHolonomy D W z := by
  refine ⟨boundary_eq_empty_iff.2 inferInstance, fun F f hf hfF x c hc => Subtype.ext ?_⟩
  obtain ⟨⟨F'⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  show (z : ℂ) = _
  rw [← hz F' y, action_apply_eq_of_isEmpty hs F hf hfF x F' y, ← hc]
  rfl

/-- The action of a closed field with a section is the exponential of the integral of the pulled
back Chern–Simons form. -/
theorem isSectionAction_of_isActionOf {W : ThreeManifoldField I G} {s :
    D.line W.boundary.surface.orientation W.boundary.connection}
    (hs : IsActionOf D W s) [IsEmpty W.boundary.surface.carrier] {z : Circle}
    (hz : ∀ F y, s.1 F y = z)
    (hsec : ∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
      ∀ p, W.bundle.proj (σ p) = p) : IsSectionAction D W z := by
  obtain ⟨⟨F'⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨x₀, -⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
  refine ⟨boundary_eq_empty_iff.2 inferInstance, hsec, ⟨x₀⟩,
    fun σ hσ hσp x => Subtype.ext ?_⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
  show (z : ℂ) = _
  rw [← hz F' y, action_apply_eq_of_isEmpty hs F hf hfF x F' y]
  refine congrArg (fun a => (AddCircle.toCircle a : ℂ)) ?_
  exact D.cochain_pushChain_eq_chernSimonsForm W.isConnection finrank_euclideanSpace_fin.le F hf
    hfF hσ hσp (x.chainBoundary_eq_zero_of_isEmpty W.isBoundary)

end ChernSimons
