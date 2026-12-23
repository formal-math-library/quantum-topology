/-
Multiplicities of triangles and discs near a marked point of a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.HolomorphicIn
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# Multiplicities near a marked point

About a marked point of the data of a multi-diagram, in particular about a basepoint, there is an
open set off all the circles in which every class of triangles or discs has its multiplicity at
the point and whose points have their divisors in the set on which the structures are the complex
structure.  At such a point a
holomorphic triangle meets the divisor at finitely many points, no more than its multiplicity.
The discs of paths of the data have no negative multiplicity at the basepoints, as the triangles
have none.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_nhds_marked`: the open set.
* `FloerAnalysis.MultiAnalyticData.finite_and_ncard_le_of_triangle`: the number of the points.
* `FloerAnalysis.MultiAnalyticData.nonneg_basepoint_of_unparametrizedModuli`: the sign for discs.
-/

open Complex Metric Set HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- About a marked point there is an open set off all the circles whose divisors lie in the set of
the data and in which all classes have their multiplicities at the point. -/
theorem exists_nhds_marked {w₀ : D.Surface} (hw₀ : w₀ ∈ Δ.marked) :
    ∃ G : Set D.Surface, IsOpen G ∧ w₀ ∈ G ∧ (∀ p ∈ G, p ∉ ⋃ a, familySet D.curve a) ∧
      G ⊆ connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀ ∧
      (∀ p ∈ G, ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
        SymmetricProductSpace.mk q ∈ Δ.nearDiagonal) ∧
      (∀ (i j l : Fin n) {x y v : SymmetricProductSpace D.Surface D.d}
        (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v) {N : ℤ},
        IsTriangleMultiplicity w₀ ψ N → ∀ p ∈ G, IsTriangleMultiplicity p ψ N) ∧
      ∀ (i j : Fin n) {x y : SymmetricProductSpace D.Surface D.d}
        (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x y) {N : ℤ},
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
            w₀ φ N →
          ∀ p ∈ G, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
            (range ∘ D.curve j) p φ N := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hcl : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  set O : Set D.Surface := (⋃ a, familySet D.curve a)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun a =>
    isClosed_iUnion_of_finite fun k => hcl a k).isOpen_compl
  have hwO : w₀ ∈ O := Δ.marked_finite_and_off.2 w₀ hw₀
  have hsub := connectedComponentIn_subset O w₀
  refine ⟨connectedComponentIn O w₀ ∩
      {p | ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
        SymmetricProductSpace.mk q ∈ Δ.nearDiagonal},
    hOo.connectedComponentIn.inter (isOpen_setOf_divisor_subset hV),
    ⟨mem_connectedComponentIn hwO, fun q ⟨k, hk⟩ => hB ⟨q, ⟨k, hk ▸ hw₀⟩, rfl⟩⟩,
    fun p hp => hsub hp.1, fun p hp => hp.1, fun p hp => hp.2, fun i j l x y v ψ N hN p hp => ?_,
    fun i j x y φ N hN p hp => ?_⟩
  · induction ψ using Quot.ind with
    | mk u =>
      obtain ⟨u, hu⟩ := u
      have hoff : ∀ {q}, q ∈ O → ∀ a k, q ∉ (range ∘ D.curve a) k := fun hq a k =>
        D.notMem_circle hq a k
      refine (isTriangleMultiplicity_mk_iff (hoff (hsub hp.1) i) (hoff (hsub hp.1) j)
        (hoff (hsub hp.1) l) hu).2 (HasDiscWinding.of_isPreconnected
          SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff
          (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn
          (fun q hq => (triangle_boundary_off (hoff (hsub hq) i) (hoff (hsub hq) j)
            (hoff (hsub hq) l) hu).2) (mem_connectedComponentIn hwO) hp.1
          ((isTriangleMultiplicity_mk_iff (hoff hwO i) (hoff hwO j) (hoff hwO l) hu).1 hN))
  · have hsub' : O ⊆ (⋃ k, (range ∘ D.curve i) k ∪ (range ∘ D.curve j) k)ᶜ :=
      fun q hq h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact hk.elim (D.notMem_circle hq i k) (D.notMem_circle hq j k)
    exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn (hcl i) (hcl j) (hsub' hwO)
      (connectedComponentIn_mono _ hsub' hp.1) hN

variable {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {x y v : SymmetricProductSpace D.Surface D.d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- A holomorphic triangle is holomorphic in the set of the data. -/
theorem isHolomorphicIn_of_triangle
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) :
    Bubble.IsHolomorphicIn Δ.nearDiagonal u := by
  obtain ⟨-, -, hsm, hhol⟩ := hu
  refine ⟨hsm, fun z hz hzV => (hhol z hz).trans
    ((hfam.2.1 z ⟨ball_subset_closedBall hz, fun hzv => ?_⟩).1.2.2.1 0
      (left_mem_Icc.2 zero_le_one) _ hzV _)⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hzv
  rcases hzv with rfl | rfl | rfl <;> simp at hz

/-- **The number of points on a divisor.**  A holomorphic triangle meets the divisor of a point
off the circles, whose divisor lies in the set of the data, at finitely many points of the open
disc, no more than its multiplicity at the point. -/
theorem finite_and_ncard_le_of_triangle
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {p : D.Surface}
    (hp : p ∉ ⋃ a, familySet D.curve a)
    (hpV : ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
      SymmetricProductSpace.mk q ∈ Δ.nearDiagonal)
    {N : ℤ} (hN : IsTriangleMultiplicity p ψ N) :
    {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard : ℤ) ≤ N := by
  have hhol := Δ.isHolomorphicIn_of_triangle hfam hu
  obtain ⟨hW, rfl, -, -⟩ := hu
  obtain ⟨G, hG, hGl, hwind⟩ := (isTriangleMultiplicity_mk_iff (D.notMem_circle hp i)
    (D.notMem_circle hp j) (D.notMem_circle hp l) hW).1 hN
  refine Polygon.finite_and_ncard_le_of_hasWinding
    (J := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin D.d → ℂ)) Δ.data_conditions.1
    (by rintro _ ⟨q, hq, rfl⟩; exact hpV q hq) (fun _ _ _ _ _ => rfl) hhol.contMDiffOn
    hhol.equation (fun z hz => ?_) hG hGl hwind
  rintro ⟨q, ⟨k, hk⟩, hq⟩
  exact (triangle_boundary_off (D.notMem_circle hp i) (D.notMem_circle hp j)
    (D.notMem_circle hp l) hW).2 z (mem_sphere_zero_iff_norm.2 hz) q
    (by rw [hq, diskExtension, dif_pos z.2]) k hk

/-- A disc of a path that is the complex structure on the set of the data has no negative
multiplicity at a basepoint. -/
theorem nonneg_basepoint_of_unparametrizedModuli
    {Jd : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ ξ : Fin D.d → ℂ, Jd s x ξ = I • ξ)
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x y}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) Jd (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x y φ).Nonempty) (m : Fin D.k) {N : ℤ}
    (hN : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      (D.w m) φ N) : 0 ≤ N := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have hw : ∀ a k, D.w m ∉ (range ∘ D.curve a) k := fun a =>
    D.notMem_circle (D.w_notMem_familySet m) a
  refine Positivity.nonneg_of_nonempty_unparametrizedModuli (hw i) (hw j) hV ?_ hJd hne hN
  rintro _ ⟨q, ⟨k, hk⟩, rfl⟩
  exact hB ⟨q, ⟨k, hk ▸ Δ.w_mem m⟩, rfl⟩

end MultiAnalyticData

end FloerAnalysis
