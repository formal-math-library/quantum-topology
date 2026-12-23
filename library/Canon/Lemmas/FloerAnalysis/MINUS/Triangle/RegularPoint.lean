/-
A point of the surface at which a holomorphic triangle and countably many discs cross the divisor
transversally.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Positivity

/-!
# A regular point for a triangle and countably many discs

A holomorphic triangle and discs of any pairs of families have boundary values off the diagonal,
as the set of the data misses all the tori.  So in every nonempty open set off the circles one
point is met at regular points only by all of them, and each of them meets its divisor at least
as often as its multiplicity there.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_mem_le_ncard_triangle_and_discs`: the point.
-/

open Complex Metric Set HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

include Δ in
/-- The tuples of a torus have distinct entries. -/
theorem nodup_points_of_mem_torus {a : Fin n} {s : SymmetricProductSpace D.Surface D.d}
    (hs : s ∈ torus (range ∘ D.curve a)) : (points s).Nodup :=
  nodup_points_of_notMem Δ.data_conditions.2.1 fun h =>
    disjoint_left.1 (Δ.disjoint_closure a) (subset_closure h) hs

/-- **A regular point.**  For a holomorphic triangle and countably many discs of pairs of the
families that are holomorphic in the set of the data, a nonempty open set off the circles has a
point whose divisor each of them meets inside at least as often as its multiplicity there. -/
theorem exists_mem_le_ncard_triangle_and_discs {i j l : Fin n}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)
    {ι : Type*} [Countable ι] {a b : ι → Fin n} {x' y' : ι → SymmetricProductSpace D.Surface D.d}
    {φ : ∀ k, WhitneyClass (torus (range ∘ D.curve (a k))) (torus (range ∘ D.curve (b k)))
      (x' k) (y' k)}
    {u' : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hwd : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve (a k))) (torus (range ∘ D.curve (b k)))
      (x' k) (y' k) (u' k))
    (hcls : ∀ k, Quot.mk _ ⟨u' k, hwd k⟩ = φ k)
    (hhol : ∀ k, Bubble.IsHolomorphicIn Δ.nearDiagonal (u' k))
    {P : Set D.Surface} (hPo : IsOpen P) (hPne : P.Nonempty)
    (hPoff : ∀ p ∈ P, p ∉ ⋃ c, familySet D.curve c) :
    ∃ p ∈ P, (∀ N, IsTriangleMultiplicity p ψ N →
        N ≤ ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard : ℤ)) ∧
      ∀ k N, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve (a k))
          (range ∘ D.curve (b k)) p (φ k) N →
        N ≤ ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          p ∈ points (stripForm (u' k) z)}.ncard : ℤ) := by
  obtain ⟨hV, hdiag, -, -⟩ := Δ.data_conditions
  have hhol₀ := Δ.isHolomorphicIn_of_triangle hfam hu
  obtain ⟨hW, rfl, -, -⟩ := hu
  set w : Option ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun o => o.elim u u' with hw
  have hbd : ∀ o, ∀ z : ℂ, ‖z‖ = 1 → (points (diskExtension (w o) z)).Nodup := by
    intro o z hz
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [diskExtension, dif_pos hzb]
    cases o with
    | none =>
      rcases le_total 0 z.re with hre | hre
      · exact Δ.nodup_points_of_mem_torus (hW.2.2.2.1 ⟨z, hzb⟩ hz hre)
      · rcases le_total z.im 0 with him | him
        · exact Δ.nodup_points_of_mem_torus (hW.2.2.2.2.1 ⟨z, hzb⟩ hz hre him)
        · exact Δ.nodup_points_of_mem_torus (hW.2.2.2.2.2 ⟨z, hzb⟩ hz hre him)
    | some k =>
      rcases le_total 0 z.re with hre | hre
      · exact Δ.nodup_points_of_mem_torus ((hwd k).2.2.1 ⟨z, hzb⟩ hz hre)
      · exact Δ.nodup_points_of_mem_torus ((hwd k).2.2.2 ⟨z, hzb⟩ hz hre)
  have hhol' : ∀ o, Bubble.IsHolomorphicIn Δ.nearDiagonal (w o) := fun o => by
    cases o with
    | none => exact hhol₀
    | some k => exact hhol k
  obtain ⟨p, hpP, hreg⟩ := Bubble.exists_mem_forall_regular hV hdiag hPo hPne hbd hhol'
  have hp := hPoff p hpP
  refine ⟨p, hpP, fun N hN => ?_, fun k N hN =>
    Bubble.le_ncard_preimage_of_forall_regular ?_ (hwd k) (hcls k) (hreg (some k)) hN⟩
  · obtain ⟨m, hm, hle⟩ := Bubble.exists_hasMultiplicity_le_ncard_of_forall_regular
      (p := p) (u := u) (fun z hz hpz => by
        refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_)
        refine (triangle_boundary_off (D.notMem_circle hp i) (D.notMem_circle hp j)
          (D.notMem_circle hp l) hW).1 ⟨z, hz⟩ h ?_
        rwa [diskExtension, dif_pos hz] at hpz) (hreg none)
    rw [(existsUnique_isTriangleMultiplicity (D.notMem_circle hp i) (D.notMem_circle hp j)
      (D.notMem_circle hp l) _).unique hN ⟨u, hW, rfl, hm⟩]
    exact hle
  · intro h
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    exact hk'.elim (D.notMem_circle hp (a k) k') (D.notMem_circle hp (b k) k')

end MultiAnalyticData

end FloerAnalysis
