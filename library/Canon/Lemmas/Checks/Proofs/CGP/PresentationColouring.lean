/-
The colouring that a cohomology class induces on a surgery presentation.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Discs
import Canon.Bridge.Proofs.CGP.State.Value.MeridianClass
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.Checks.Proofs.CGP.EdgeValue
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# The colouring induced on a surgery presentation

Let the framed link `L` of the 3-sphere be a surgery presentation of the manifold `M` and let `T` be
a ribbon graph in `M`, seen as a ribbon graph in the complement of `L`.  The source defines a map
`g_w` on the edges of `L ∪ T` for a class `w` of `H¹(M ∖ T; G)`: its value on an edge is the value
of `w` on a meridian of the edge, the boundary of a disc that has intersection number one with the
edge.  `CGP.IsPresentationColouring` is a relation between `w` and the colouring and uses flat discs
of the drawing in `ℝ³` only.  It is shown here that it is the map of the source: each class has one
and only one colouring, and the colour of an edge is the value of the class on every meridian of
this edge of the graph `L ∪ T` of the 3-sphere, for any embedded disc.

## Main results

* `Checks.PresentationColouring.existsUnique_isPresentationColouring`: the colouring `g_w` exists
  and is unique.
* `Checks.PresentationColouring.isPresentationColouring_iff_isMeridian`: it is given by all
  meridians of the edges of `L ∪ T` in the 3-sphere.
-/

open AlgebraicTopology RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP
open scoped Manifold ContDiff

noncomputable section

namespace Checks.PresentationColouring

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : Type} [AddCommGroup G] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
  {T : InManifold C o}

/-- The surgery map carries the complement of the graph `L ∪ T` of the 3-sphere into the complement
of `T`, and it is continuous there. -/
theorem exists_complementMap (hP : IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ j : C(↥((sphereGraph Λ).support)ᶜ, ↥(T.support)ᶜ), ∀ q, (j q : M) = φ q := by
  have hsub : ∀ q ∈ ((sphereGraph Λ).support)ᶜ, q ∈ L.complement := by
    intro q hq
    rw [Knot.Link.mem_complement]
    intro i t ht
    obtain ⟨ha, -, ε, hε, hA⟩ := hP.2.2.1 i
    have h1 := hA (t / (2 * Real.pi)) 0 ⟨le_rfl, zero_le_one⟩
    have h2 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero, h2] at h1
    rw [Tb.core' i, ht] at h1
    refine hq ?_
    rw [sphereGraph_support, ← h1]
    refine ⟨_, Or.inl (mem_iUnion.2 ⟨κ i, Int.fract (t / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩), ?_⟩
    have hper := (Λ.annular_periodic (κ i) ha).1.sub_int_mul_eq (x := t / (2 * Real.pi))
      ⌊t / (2 * Real.pi)⌋
    rw [mul_one] at hper
    exact congrArg sphereChart hper
  have hmaps : ∀ q : ↥((sphereGraph Λ).support)ᶜ, φ q ∈ (T.support)ᶜ := by
    intro q hq
    obtain ⟨x, hx, hxL, hxq⟩ := hP.exists_of_mem_support hq
    refine q.2 ?_
    rw [← hP.1.injOn hxL (hsub q q.2) hxq, sphereGraph_support]
    exact ⟨x, hx, rfl⟩
  exact ⟨⟨fun q => ⟨φ q, hmaps q⟩, (hP.1.continuousOn.comp_continuous continuous_subtype_val
    fun q => hsub q q.2).subtype_mk _⟩, fun q => rfl⟩

/-- **The map `g_w` exists and is unique.**  For a surgery presentation of the ribbon graph `T` and
a class `w` of `H¹(M ∖ T; G)` there is one and only one colouring of the edges of `L ∪ T` induced by
`w`. -/
theorem existsUnique_isPresentationColouring (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    ∃! g : Fin Λ.graph.ribbons → G, IsPresentationColouring Tb φ Λ κ T w g := by
  obtain ⟨g, hg⟩ := hP.exists_colouring w
  refine ⟨g, hg, fun g' hg' => funext fun ρ => ?_⟩
  obtain ⟨p, a, b, μ, hd, hμ⟩ := hP.exists_meridian ρ
  exact (hg'.2 ρ p a b hd μ hμ).symm.trans (hg.2 ρ p a b hd μ hμ)

/-- **The map `g_w` is given by the meridians of the edges in the 3-sphere.**  For a surgery
presentation of `T`, the colouring `g` is the one induced by the class `w` exactly when, for every
edge of the graph `L ∪ T` of the 3-sphere and every meridian of this edge, the boundary of any
embedded disc with intersection number one, `w` takes the colour of the edge on the image of the
meridian in `M`. -/
theorem isPresentationColouring_iff_isMeridian (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (g : Fin Λ.graph.ribbons → G) :
    IsPresentationColouring Tb φ Λ κ T w g ↔
      ∀ (ρ : Fin Λ.graph.ribbons) (m : C(Circle, ↥((sphereGraph Λ).support)ᶜ)),
        (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge ρ) m →
        ∀ μ : C(Circle, ↥(T.support)ᶜ), (∀ z, (μ z : M) = φ (m z)) →
          singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = g ρ := by
  obtain ⟨j, hj⟩ := exists_complementMap hP
  constructor
  · intro h ρ m hm μ hμ
    obtain ⟨p, a, b, hd, -⟩ := Λ.exists_isMeridianDisc ρ isOpen_univ (subset_univ _)
    obtain ⟨m₀, hm₀, hval⟩ := (sphereDrawing Λ).exists_isMeridian_of_isMeridianDisc hd
      fun _ _ _ => mem_univ _
    obtain ⟨f, hf⟩ := singularCohomologyB.exists_loopHomologyHom j w
    have key := congrArg f ((sphereDrawing Λ).loopHomologyClass_eq_of_isMeridian hm hm₀)
    have hμj : μ = j.comp m := ContinuousMap.ext fun z => Subtype.ext ((hμ z).trans (hj _).symm)
    rw [hμj]
    exact (hf m).symm.trans (key.trans ((hf m₀).trans
      (h.2 ρ p a b hd (j.comp m₀) fun z => (hj _).trans (congrArg φ (hval z)))))
  · intro h
    refine ⟨hP, fun ρ p a b hd μ hμ => ?_⟩
    obtain ⟨m₀, hm₀, hval⟩ := (sphereDrawing Λ).exists_isMeridian_of_isMeridianDisc hd
      fun _ _ _ => mem_univ _
    exact h ρ m₀ hm₀ μ fun z => (hμ z).trans (congrArg φ (hval z)).symm

end Checks.PresentationColouring
