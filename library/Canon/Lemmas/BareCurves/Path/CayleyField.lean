/-
Cayley's path between two families of almost complex structures.
-/
import Canon.Lemmas.BareCurves.Path.Cayley

/-!
# Cayley's path between families of almost complex structures

At each point of a manifold, Cayley's path leads from one almost complex structure to another, as
far as a function with values between `0` and `1` says. The structures on the way depend smoothly on
the point and on parameters.

## Main results

* `BareCurves.contMDiffAt_cayleyPath`: Cayley's path between fields of endomorphisms is smooth.
* `BareCurves.isSmoothFamily_cayleyPath`: the second structure may be given on an open set only.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cayley's path of conjugate structures. -/
private theorem cayleyPath_conj (T : E ≃L[ℝ] E) (a b : E →L[ℝ] E) (t : ℝ) :
    cayleyPath ((T : E →L[ℝ] E) ∘L a ∘L (T.symm : E →L[ℝ] E))
      ((T : E →L[ℝ] E) ∘L b ∘L (T.symm : E →L[ℝ] E)) t =
    (T : E →L[ℝ] E) ∘L cayleyPath a b t ∘L (T.symm : E →L[ℝ] E) := by
  ext v
  obtain ⟨w, rfl⟩ := T.surjective v
  exact (cayleyPath_map T a b t w).trans (by simp)

variable [CompleteSpace E]

/-- Cayley's path depends smoothly on the two structures and the time. -/
theorem contDiffAt_cayleyPath {a b : E →L[ℝ] E} {t : ℝ} (h : IsUnit (a + b))
    (h' : IsUnit (1 - t • (Ring.inverse (a + b) * (b - a)))) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => cayleyPath p.2.1 p.2.2 p.1)
      (t, a, b) := by
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => p.1) (t, a, b) :=
    contDiffAt_fst
  have ha : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => p.2.1) (t, a, b) :=
    contDiff_fst.contDiffAt.comp _ contDiffAt_snd
  have hb : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => p.2.2) (t, a, b) :=
    contDiff_snd.contDiffAt.comp _ contDiffAt_snd
  have hi : ∀ {x : E →L[ℝ] E}, IsUnit x → ContDiffAt ℝ ∞ Ring.inverse x := by
    rintro _ ⟨u, rfl⟩
    exact contDiffAt_ringInverse ℝ u
  have hC : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      1 - p.1 • (Ring.inverse (p.2.1 + p.2.2) * (p.2.2 - p.2.1))) (t, a, b) :=
    contDiffAt_const.sub (ht.smul ((ContDiffAt.comp (t, a, b) (hi h) (ha.add hb)).mul (hb.sub ha)))
  exact (hC.mul ha).mul (ContDiffAt.comp (t, a, b) (hi h') hC)

/-- The same for conjugate structures. -/
private theorem contDiffAt_cayleyPath_conj {a b : E →L[ℝ] E} {t : ℝ} (h : IsUnit (a + b))
    (h' : IsUnit (1 - t • (Ring.inverse (a + b) * (b - a)))) (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => cayleyPath p.2.1 p.2.2 p.1)
      (t, (T : E →L[ℝ] E) ∘L a ∘L (T.symm : E →L[ℝ] E),
        (T : E →L[ℝ] E) ∘L b ∘L (T.symm : E →L[ℝ] E)) := by
  have h2 := h.map T.conjContinuousAlgEquiv
  have h3 := h'.map T.conjContinuousAlgEquiv
  simp only [map_mul, map_sub, map_one, map_smul, map_ringInverse, map_add] at h2 h3
  exact contDiffAt_cayleyPath h2 h3

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- Cayley's path between smooth families of endomorphisms of tangent spaces is smooth where it is
defined. -/
theorem contMDiffAt_cayleyPath {g : Q → X} {q₀ : Q} {θ : Q → ℝ}
    {A B : ∀ q, TangentSpace 𝓘(ℝ, E) (g q) →L[ℝ] TangentSpace 𝓘(ℝ, E) (g q)}
    (h : IsUnit (A q₀ + B q₀))
    (h' : IsUnit (1 - θ q₀ • (Ring.inverse (A q₀ + B q₀) * (B q₀ - A q₀))))
    (hA : ContMDiffAt I (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (g q)
        (A q)) q₀)
    (hB : ContMDiffAt I (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (g q)
        (B q)) q₀)
    (hθ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ q₀) :
    ContMDiffAt I (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (g q)
        (cayleyPath (E := E) (A q) (B q) (θ q))) q₀ := by
  rw [contMDiffAt_hom_bundle] at hA hB ⊢
  obtain ⟨hg, hA⟩ := hA
  refine ⟨hg, ?_⟩
  have hbase := FiberBundle.mem_baseSet_trivializationAt' (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) (g q₀)
  have h1 := contDiffAt_cayleyPath_conj (E := E) (a := A q₀) (b := B q₀) h h'
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g q₀)).continuousLinearEquivAt ℝ _ hbase)
  refine (h1.contMDiffAt.comp_of_eq (hθ.prodMk_space (hA.prodMk_space hB.2)) (Prod.ext rfl
    (Prod.ext (ContinuousLinearMap.inCoordinates_eq hbase hbase)
      (ContinuousLinearMap.inCoordinates_eq hbase hbase)))).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g q₀)).open_baseSet.mem_nhds hbase)] with q hq
  exact (ContinuousLinearMap.inCoordinates_eq hq hq).trans ((cayleyPath_conj (E := E)
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g q₀)).continuousLinearEquivAt ℝ _ hq)
    (A q) (B q) (θ q)).symm.trans (congrArg₂ (cayleyPath · · (θ q))
      (ContinuousLinearMap.inCoordinates_eq hq hq).symm
      (ContinuousLinearMap.inCoordinates_eq hq hq).symm))

end Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Cayley's path with a cut-off function is a smooth family.** -/
theorem isSmoothFamily_cayleyPath {A B : ℝ → EndoField E X} {U F : Set X} (hU : IsOpen U)
    (hF : IsClosed F) (hFU : F ⊆ U) (hA : ∀ t, IsSmoothFamily A t)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (B q.1 q.2)) (univ ×ˢ U))
    (h : ∀ t, ∀ x ∈ U, (∀ v, B t x (B t x v) = -v) ∧
      ∃ f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ v w, f ![A t x v, A t x w] = f ![v, w]) ∧ (∀ v, v ≠ 0 → 0 < f ![v, A t x v]) ∧
        (∀ v w, f ![B t x v, B t x w] = f ![v, w]) ∧ ∀ v, v ≠ 0 → 0 < f ![v, B t x v])
    {θ : ℝ → X → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × X => θ q.1 q.2)
    (hθI : ∀ t x, θ t x ∈ Icc (0 : ℝ) 1) (hθF : ∀ t, ∀ x ∉ F, θ t x = 0) (t : ℝ) :
    IsSmoothFamily (fun t x => cayleyPath (E := E) (A t x) (B t x) (θ t x)) t := by
  have := FiniteDimensional.complete ℝ E
  have hA1 (t : ℝ) : IsAlmostComplexStructure (A t) := by
    obtain ⟨O, hO, h1, -⟩ := hA t
    exact h1 t (mem_of_mem_nhds hO)
  have hA2 (t : ℝ) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : A t x (A t x v) = -v :=
    congrArg (· v) ((hA1 t).comp_self x)
  have h0 (t : ℝ) (x : X) (hx : x ∉ F) :
      cayleyPath (E := E) (A t x) (B t x) (θ t x) = A t x := by
    rw [hθF t x hx]
    exact cayleyPath_zero (E := E) _ _
  have hs (q₀ : ℝ × X) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (cayleyPath (E := E) (A q.1 q.2) (B q.1 q.2) (θ q.1 q.2))) q₀ := by
    obtain ⟨O, hO, -, h1⟩ := hA q₀.1
    have h2 := h1.contMDiffAt (x := q₀) (prod_mem_nhds hO univ_mem)
    by_cases hx : q₀.2 ∈ U
    · obtain ⟨hB2, f, hAf, hA0, hBf, hB0⟩ := h q₀.1 q₀.2 hx
      obtain ⟨hu, hu', -⟩ := cayleyPath_spec (E := E) (f := f) (hA2 q₀.1 q₀.2) hAf hA0 hB2 hBf hB0
        (hθI q₀.1 q₀.2)
      exact contMDiffAt_cayleyPath (g := Prod.snd) (A := fun q => A q.1 q.2)
        (B := fun q => B q.1 q.2) (θ := fun q => θ q.1 q.2) hu hu' h2
        (hB.contMDiffAt (prod_mem_nhds univ_mem (hU.mem_nhds hx))) (hθ q₀)
    · refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hF.isOpen_compl.mem_nhds fun h => hx (hFU h))] with q hq
      exact congrArg (TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) q.2) (h0 q.1 q.2 hq)
  refine ⟨univ, univ_mem, fun t _ => ⟨fun x => ?_, fun x => ?_⟩,
    fun q _ => (hs q).contMDiffWithinAt⟩
  · ext v
    by_cases hx : x ∈ U
    · obtain ⟨hB2, f, hAf, hA0, hBf, hB0⟩ := h t x hx
      exact (cayleyPath_spec (E := E) (f := f) (hA2 t x) hAf hA0 hB2 hBf hB0 (hθI t x)).2.2.1 v
    · have h1 := h0 t x fun h => hx (hFU h)
      exact (congrArg₂ (fun C D : E →L[ℝ] E => C (D v)) h1 h1).trans (hA2 t x v)
  · exact (hs (t, x)).comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt

end BareCurves
