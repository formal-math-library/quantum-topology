/-
The relative gradings of a diagram of a link in the three-sphere, with any number of basepoints.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.LINK.DiagramUnnumbered
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ClassesJoin
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkArcPartners
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.PeriodicIndex

/-!
# The relative gradings of a diagram of a link

Two classes with the same ends differ in domain by a periodic domain.  On a diagram of a manifold
all whose maps to the circle have logarithms its index is twice the sum of its values at the
points `w`, and on every component of the link it has the same sum at the points `z` as at the
points `w`.  In the three-sphere any two generators are joined, so `μ - 2 ∑ n_w` and, for each
component, the sum of `n_z - n_w` are differences of functions of the generators.

## Main results

* `FloerAnalysis.Link.maslov_rigid_of_index`: `μ - 2 ∑ n_w`
  depends only on the ends.
* `FloerAnalysis.Link.alexander_rigid`: so does the sum of `n_z - n_w` over a component.
* `FloerAnalysis.Link.LinkPointed.exists_isRelativeGrading_of`: relative gradings from rigidity.
* `FloerAnalysis.Link.LinkPointed.IsDiagramOfLink.isValid`: an admissible diagram of a link in the
  three-sphere is valid, so has relative gradings.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- Two classes with the same ends differ in domain by a periodic domain. -/
theorem isPeriodicDomain_sub_domains {D : PointedDiagram}
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ (f' - f) :=
  hf.isPeriodicDomain_sub (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
    hf' (by simp)

open scoped Classical in
/-- When every periodic domain has index twice its sum at the points `w`, the number
`μ - 2 ∑ n_w` depends only on the ends of a class. -/
theorem maslov_rigid_of_index {D : PointedDiagram}
    (hindex : ∀ ψ : D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ ψ →
      ∀ x y : D.Generator, eulerMeasure (range ∘ D.lower) (range ∘ D.upper) ψ +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) ψ x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) ψ y.1 = 2 * ∑ m, (ψ (D.w m) : ℚ))
    {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') {μ μ' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ') :
    μ - 2 * ∑ m, f (D.w m) = μ' - 2 * ∑ m, f' (D.w m) := by
  have h := hindex _ (isPeriodicDomain_sub_domains hf hf') x y
  rw [← maslovIndex_sub_eq_measures hf hf' hμ hμ'] at h
  simp only [Pi.sub_apply, Int.cast_sub, Finset.sum_sub_distrib] at h
  have key : ((μ - 2 * ∑ m, f (D.w m) : ℤ) : ℚ) = ((μ' - 2 * ∑ m, f' (D.w m) : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast key

/-- **The Alexander numbers are rigid**: on every component of the link a periodic domain has
the same sum at the points `z` as at the points `w`. -/
theorem alexander_rigid {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {k l : ℕ} {P : LinkPointed k} {L : Knot.Link (𝓡 3) M l}
    {comp : Fin k → Fin l} (hP : P.IsDiagramOfLink o L comp)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) {φ : P.D.Surface → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet P.D.lower) (circleSet P.D.upper) ∅ φ) (j : Fin l) :
    ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (φ (P.z i) - φ (P.w i)) = 0 := by
  obtain ⟨H₁, H₂, ι, hC, hL, hcomp⟩ := hP
  have hι := hC.complexStructure.isEmbedding
  obtain ⟨hψ, -⟩ := Diag.isPeriodicDomain_extend hι (Fin.cast P.genus_add_sub_one)
    (finCongr P.genus_add_sub_one).surjective hφ
  rw [hC.complexStructure.range_eq] at hψ
  obtain ⟨ρ, a, c, hρ, ha, hc, hac⟩ := Diag.exists_potentials hM hC.isPointed hψ
  obtain ⟨hp, hp'⟩ := hL.isPointed
  obtain ⟨Dl, hD, -, hD', hDL, hDK⟩ := hL.lower_arcs
  obtain ⟨Du, hE, -, hE', hEL, hEK⟩ := hL.upper_arcs
  have hA := sum_comp_eq_of_arcs hD hD' hDL hDK hL.carrier_inter
    (fun i => ⟨(hp.basepoint_mem i).1, fun h => (hp.basepoint_mem i).2 (Or.inl h)⟩)
    hp.lower_component hcomp ha j
  have hB := sum_comp_eq_of_arcs (P := H₂) (P' := H₁) hE hE' hEL hEK
    (by rw [inter_comm H₂]; exact hL.carrier_inter)
    (fun i => by
      rw [inter_comm H₂]
      exact ⟨(hp.basepoint_mem i).1, fun h => (hp.basepoint_mem i).2 (Or.inr h)⟩)
    (by rw [inter_comm H₂]; exact hp.upper_component) hcomp
    (by rw [inter_comm H₂]; exact hc) j
  have key : ρ * ((∑ i ∈ Finset.univ.filter (fun i => comp i = j), (φ (P.z i) - φ (P.w i)) : ℤ) :
      ℝ) = 0 := by
    push_cast
    rw [Finset.mul_sum]
    have h1 : ∀ i, ρ * ((φ (P.z i) : ℝ) - φ (P.w i)) =
        (a (ι (P.z i)) - c (ι (P.z i))) - (a (ι (P.w i)) - c (ι (P.w i))) := fun i => by
      rw [mul_sub, ← hac (ι (P.z i)) (hp'.basepoint_mem i), ← hac (ι (P.w i)) (hp.basepoint_mem i),
        hι.injective.extend_apply, hι.injective.extend_apply]
    simp only [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
    simp only [comp_apply] at hA hB
    rw [hA, hB]
    ring
  exact_mod_cast (mul_eq_zero.1 key).resolve_left hρ

/-- The further points of a diagram of a link are off the circles. -/
theorem LinkPointed.IsDiagramOfLink.z_mem_offCurves {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {k l : ℕ} {P : LinkPointed k} {L : Knot.Link (𝓡 3) M l}
    {comp : Fin k → Fin l} (hP : P.IsDiagramOfLink o L comp) (i : Fin k) :
    P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) := by
  obtain ⟨H₁, H₂, ι, -, hL, -⟩ := hP
  have h := (hL.isPointed.2.basepoint_mem i).2
  rintro (hi | hi) <;> obtain ⟨m, u, hu⟩ := mem_iUnion.1 hi
  · exact h (Or.inl (mem_iUnion.2 ⟨Fin.cast P.genus_add_sub_one.symm m, u, congrArg ι hu⟩))
  · exact h (Or.inr (mem_iUnion.2 ⟨Fin.cast P.genus_add_sub_one.symm m, u, congrArg ι hu⟩))

variable {k l : ℕ} {P : LinkPointed k}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {comp : Fin k → Fin l}

open scoped Classical in
/-- **Relative gradings from rigidity**: when the generators are joined, periodic domains have
index twice their sum at the points `w` and, on every component, the same sum at the points `z`,
there are functions `M` and `A` of the generators that change along every class by `μ - 2 ∑ n_w`
and by the sums of `n_z - n_w` over the components. -/
theorem LinkPointed.exists_isRelativeGrading_of
    (hzs : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hjoin : ∀ x y : P.D.Generator,
      Nonempty (WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1))
    (hindex : ∀ ψ : P.D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet P.D.lower) (circleSet P.D.upper) ∅ ψ →
      ∀ x y : P.D.Generator, eulerMeasure (range ∘ P.D.lower) (range ∘ P.D.upper) ψ +
        pointMeasure (range ∘ P.D.lower) (range ∘ P.D.upper) ψ x.1 +
        pointMeasure (range ∘ P.D.lower) (range ∘ P.D.upper) ψ y.1 = 2 * ∑ m, (ψ (P.D.w m) : ℚ))
    (hsum : ∀ ψ : P.D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet P.D.lower) (circleSet P.D.upper) ∅ ψ →
      ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (ψ (P.z i) - ψ (P.w i)) = 0) :
    ∃ M A, P.IsRelativeGrading comp M A := by
  classical
  rcases isEmpty_or_nonempty P.D.Generator with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun _ _ => 0, fun x => h.elim x, fun x => h.elim x⟩
  have hcls : ∀ x : P.D.Generator, ∃ (ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
      x.1 x₀.1) (g : P.D.Surface → ℤ) (ν : ℤ), IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ψ g ∧
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ ν := fun x => by
    obtain ⟨ψ⟩ := hjoin x x₀
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    obtain ⟨ν, hν, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved P.D x x₀ ψ).1
    exact ⟨ψ, g, ν, hg, hν⟩
  choose ψ g ν hg hν using hcls
  have hwsum : ∀ F : P.D.Surface → ℤ, ∑ m, F (P.D.w m) = ∑ i, F (P.w i) := fun F => by
    rw [← Finset.sum_image (f := F) (g := P.D.w) fun i _ j _ h => P.D.w_injective h,
      ← Finset.sum_image (f := F) (g := P.w) fun i _ j _ h => P.w_injective h]
    congr 1
    ext p
    simpa using (Set.ext_iff.1 P.range_w p).symm
  have hws := fun i => P.w_mem_offCurves i
  refine ⟨fun x => ν x - 2 * ∑ i, g x (P.w i),
    fun x j => ∑ i ∈ Finset.univ.filter (fun i => comp i = j), ((g x (P.z i) : ℚ) - g x (P.w i)),
    fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
  all_goals
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hjux := isDomain_juxtapose x.2 y.2 x₀.2 hf (hg y)
  · have hμ' := (isMaslovIndex_juxtapose P.D.isCurveFamily_lower P.D.isCurveFamily_upper
      P.D.crosses x.2 y.2 x₀.2 hμ (hν y) (μ + ν y)).2 rfl
    have h := maslov_rigid_of_index hindex (hg x) hjux (hν x) hμ'
    have hnw : ∀ i, f (P.w i) = nw i := fun i => ((hf _ (hws i) _).1 (hn i)).symm
    simp only [hwsum, Pi.add_apply, Finset.sum_add_distrib, hnw] at h
    simp only [maslovDifference]
    linarith
  · have h := hsum _
      (isPeriodicDomain_sub_domains (hg x) hjux) j
    have hnw : ∀ i ∈ Finset.univ.filter (fun i => comp i = j),
        f (P.w i) = nw i ∧ f (P.z i) = nz i := fun i hi =>
      ⟨((hf _ (hws i) _).1 (hw i (Finset.mem_filter.1 hi).2)).symm,
        ((hf _ (hzs i) _).1 (hz i (Finset.mem_filter.1 hi).2)).symm⟩
    simp only [alexanderDifference, ← Finset.sum_sub_distrib]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have h' := congrArg (fun n : ℤ => (n : ℚ)) h
    simp only [Int.cast_sum, Int.cast_zero] at h'
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h']
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨e1, e2⟩ := hnw i hi
    simp only [Pi.sub_apply, Pi.add_apply, e1, e2]
    push_cast
    ring

/-- **The relative gradings**: a diagram of a link in the three-sphere has functions `M` and `A`
of its generators that change along every class by `μ - 2 ∑ n_w` and by the sums of
`n_z - n_w` over the components. -/
theorem LinkPointed.IsDiagramOfLink.exists_isRelativeGrading (hP : P.IsDiagramOfLink o L comp) :
    ∃ M A, P.IsRelativeGrading comp M A := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact P.exists_isRelativeGrading_of hP.z_mem_offCurves
    (fun x y => let ⟨φ, _⟩ := exists_class_of_isDiagramOf hP.isDiagramOf x y; ⟨φ⟩)
    (fun _ => index_periodicDomain hP.isDiagramOf Diag.isNull_sphere_three)
    fun _ hψ => alexander_rigid hP Diag.isNull_sphere_three hψ

/-- **An admissible diagram of a link in the three-sphere is valid.** -/
theorem LinkPointed.IsDiagramOfLink.isValid (hP : P.IsDiagramOfLink o L comp)
    (hadm : P.D.IsAdmissible) : P.IsValid comp := by
  refine ⟨hadm, hP.z_mem_offCurves, fun x y => ?_, hP.exists_isRelativeGrading⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, -⟩ := exists_class_of_isDiagramOf hP.isDiagramOf x y
  exact ⟨φ⟩

end FloerAnalysis.Link
