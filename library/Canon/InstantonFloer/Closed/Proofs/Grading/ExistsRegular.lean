/-
Regular interpolating data in the class of every path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionGauge
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOpen
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.TrivialRegular

/-!
# Regular interpolating data in a class of paths of frames

Data switched slowly on a path of frames joined to the given one have no reducible solutions but
the gauge trivial ones, and these are regular, also with small extra coefficient paths.  As
regular solutions have regular neighbours, a point without equation is a model of a regular
solution, so regular data need only models of the irreducible solutions.

* `FarTopology.InstantonClosed.hasRegularityModel_of_regular`: the model of a regular point.
* `FarTopology.InstantonClosed.exists_isRegular_joined`: regular data in the class.
* `FarTopology.InstantonClosed.exists_isRegular_joined_of_isAdmissible`: for admissible ends.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

/-- **A regular point is its own model**, with no equation, if its neighbours are regular. -/
theorem hasRegularityModel_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type*} {X : Type*} [TopologicalSpace X] {piece : E → Set S} {Reg : E → S → Prop}
    {cls : S → X} (dirs : Set E) {p : E} {u : S}
    (h : ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N → Reg q v) :
    HasRegularityModel piece Reg cls dirs p u := by
  obtain ⟨N, hN, hq⟩ := h
  refine ⟨Fin 0 → ℝ, Fin 0 → ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, univ, 0, 0, isOpen_univ, mem_univ _, contDiffOn_const, rfl,
    inferInstance, ?_, inferInstance, Subsingleton.elim _ _, fun _ => ⟨N, hN, hq⟩, fun O hO => ?_⟩
  · exact Set.Subsingleton.isClosed fun a _ b _ => Subsingleton.elim a b
  refine ⟨N, hN, ?_⟩
  have hO' : ∀ᶠ q in 𝓝 p, (q, (0 : Fin 0 → ℝ)) ∈ O :=
    (Continuous.tendsto (by fun_prop) p).eventually hO
  filter_upwards [hq, hO'] with q hq hqO v hv hvN
  exact ⟨0, hqO, rfl, fun _ => hq v hv hvN⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Regular data in the class of a path of frames**, from the openness of regularity and models
of irreducible solutions. -/
theorem exists_isRegular_joined (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hopen : ∀ (H : Homotopy P π P' π') (k : ℕ) (a : lp (fun _ : ℕ => P.Element) 1),
      ∀ B ∈ solutionPiece H k a, IsRegularSolution (withPath H a) B →
        ∃ N ∈ 𝓝 (trajectoryClass e B), ∀ᶠ q in 𝓝 a, ∀ v ∈ solutionPiece H k q,
          trajectoryClass e v ∈ N → IsRegularSolution (withPath H q) v)
    (hirreducible : ∀ (H : Homotopy P π P' π') (k : ℕ) (a : lp (fun _ : ℕ => P.Element) 1),
      ∀ B ∈ solutionPiece H k a, (∀ t, IsIrreducible (H.frame t) (B t)) →
        HasRegularityModel (solutionPiece H k) (fun a A => IsRegularSolution (withPath H a) A)
          (trajectoryClass e) dirs a B)
    (H : Homotopy P π P' π') :
    ∃ K : Homotopy P π P' π', K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame := by
  obtain ⟨K, hjoin, δ, hδ, hslow⟩ := exists_slowlySwitched_regularTrivial hM hπ hπ' H
  obtain ⟨r, hr, hball⟩ := hπ
  obtain ⟨r', hr', hball'⟩ := hπ'
  obtain ⟨a, -, hreg⟩ := exists_isRegular_of_models (hasUniformSolutionJetBounds K) hδ dirs
    fun k a ha B hB => by
      by_cases hirr : ∀ t, IsIrreducible (K.frame t) (B t)
      · exact hirreducible K k a B hB hirr
      obtain ⟨t₀, ht₀⟩ := not_forall.1 hirr
      obtain ⟨α, hα, β, hβ, hflow, -⟩ := id hB
      obtain ⟨g, hg, hBg⟩ := eq_gaugeTrivial_of_slowlySwitched (hslow a ha).1 (hball π hr)
        (hball' π' hr') hflow hα hβ ht₀
      have hBeq : B = fun t => gaugeTransform ((withPath K a).frame t) g 0 := funext hBg
      exact hasRegularityModel_of_regular dirs
        (hopen K k a B hB (hBeq ▸
        isRegularSolution_gaugeTransform (withPath K a) hg (fun _ => isConnection_trivial)
          (hslow a ha).2))
  exact ⟨withPath K a, hreg, hjoin⟩

/-- **Regular data between admissible perturbations** in the class of a path of frames, from
models of irreducible solutions: regularity is open. -/
theorem exists_isRegular_joined_of_isAdmissible
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hirreducible : ∀ (H : Homotopy P π P' π') (k : ℕ) (a : lp (fun _ : ℕ => P.Element) 1),
      ∀ B ∈ solutionPiece H k a, (∀ t, IsIrreducible (H.frame t) (B t)) →
        HasRegularityModel (solutionPiece H k) (fun a A => IsRegularSolution (withPath H a) A)
          (trajectoryClass e) dirs a B)
    (H : Homotopy P π P' π') :
    ∃ K : Homotopy P π P' π', K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame :=
  exists_isRegular_joined hM hπ.1 hπ'.1 dirs
    (fun H k a _ hB hreg => exists_nhds_isRegularSolution hM hπ.2.1 hπ'.2.1 H k a hB hreg)
    hirreducible H

end FarTopology.InstantonClosed

end
