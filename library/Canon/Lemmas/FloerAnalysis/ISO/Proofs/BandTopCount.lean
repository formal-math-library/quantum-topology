/-
The rigid triangles at the tops of a short step.
-/
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.BandTopList
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangles

/-!
# The count at the tops

The domain of the small triangles at the tops is the only one that carries holomorphic triangles
between the tops off the basepoints.  So for every family over the triangle the rigid triangles at
the tops are those of index zero in the classes that vanish outside the small triangles, and odd
numbers of the latter along families that tend to the constant one give, for paths near the
complex structure and in every generic set, a family with an odd number of rigid triangles.

## Main results

* `FloerAnalysis.Isotopy.BandTriangles.rigidTriangles_eq`: the rigid triangles at the tops.
* `FloerAnalysis.Isotopy.exists_nhds_forall_odd_bandTop`: the odd count.
-/

noncomputable section

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold Real

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {r φ η : ℝ}

namespace BandTriangles

variable {h : IsBandModel D (z : Set D.Surface) Q G
  ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]} (T : BandTriangles h)

/-- The points off the regions and off all the circles: test points for the classes at the
tops. -/
def outside : Set D.Surface :=
  (⋃ k, T.K k)ᶜ ∩ (⋃ i, ⋃ c, range ((bandQuadruple h).curve i c))ᶜ

/-- The basepoints are outside. -/
theorem w_mem_outside (m : Fin D.k) : D.w m ∈ T.outside := by
  refine ⟨fun hK => ?_, fun hm => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hK
    exact T.notMem_of_mem (Or.inl (Or.inl (mem_range_self m))) k hk
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact (bandQuadruple h).w_notMem m i hi

/-- **The rigid triangles at the tops** are the triangles of index zero in the classes that vanish
outside the small triangles. -/
theorem rigidTriangles_eq (hr : 0 < r) (hη : 0 < η) (hφ : Real.sin φ ≠ 0)
    (Δ : MultiAnalyticData (bandQuadruple h))
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {t : ℝ} {L : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (bandQuadruple h).curve 1)
      (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac t L) :
    rigidTriangles (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 2)
        (range ∘ (bandQuadruple h).curve 3) D.w L
        (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1 =
      {u | ∃ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
          (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
          (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1,
        (∀ p ∈ T.outside, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ (bandQuadruple h).curve 1)
          (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) ψ μ ↔ μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ} := by
  obtain ⟨ψ₀, hw₀, -, hψ₀⟩ := T.exists_class
  have hthin : ∀ i t s, (0 < s ∧ s < η * Real.sin (t - φ)) ∨
      (η * Real.sin (t - φ) < s ∧ s < 0) → G i (t, s) ∉ ⋃ k, T.K k := by
    intro i t s hs hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    have e : wave (η * Real.cos φ, -(η * Real.sin φ)) t = η * Real.sin (t - φ) := by
      simp only [wave, Real.sin_sub]
      ring
    exact T.notMem_thin k i t s (by rwa [e]) hk
  ext u
  refine ⟨fun ⟨ψ, hw, hμ, hu⟩ => ⟨ψ, fun p hp => ?_, hμ, hu⟩,
    fun ⟨ψ, hψ, hμ, hu⟩ => ⟨ψ, fun i n => ⟨fun hn => ?_, ?_⟩, hμ, hu⟩⟩
  · exact isTriangleMultiplicity_zero_of_bandTriangle hr hη hφ Δ hw₀
      (fun q hq _ => hψ₀ q fun k hk => hq (mem_iUnion.2 ⟨k, hk⟩))
      (disjoint_left.2 fun q hq hm =>
        let ⟨k, hk⟩ := mem_iUnion.1 hm; T.notMem_of_mem (Or.inr hq) k hk)
      hthin hfam hw hu hp.1 hp.2
  · refine isTriangleMultiplicity_unique (fun k => ?_) hn (hψ _ (T.w_mem_outside i))
    exact ⟨fun e => (bandQuadruple h).w_notMem i 1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (bandQuadruple h).w_notMem i 2 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (bandQuadruple h).w_notMem i 3 (mem_iUnion.2 ⟨k, e⟩)⟩
  · rintro rfl
    exact hψ _ (T.w_mem_outside i)

end BandTriangles

/-- **The odd count at the tops.**  For paths near the complex structure every generic set holds a
family with an odd number of rigid triangles at the tops, as soon as the triangles of index zero
in the classes that vanish outside the small triangles are odd in number along families that tend
to the constant one. -/
theorem exists_nhds_forall_odd_bandTop (hr : 0 < r) (hη : 0 < η) (hφ : Real.sin φ ≠ 0)
    {h : IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]}
    (T : BandTriangles h) (Δ : MultiAnalyticData (bandQuadruple h))
    (hodd : ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ (bandQuadruple h).curve 1)
          (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, Odd {u | ∃ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
            (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
            (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1,
          (∀ p ∈ T.outside, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) ψ μ ↔
              μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ}.ncard) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ Odd (rigidTriangles (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) D.w K
            (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1).ncard := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  exact exists_nhds_forall_generic (hJ₀ 1 2).1 (hJ₀ 2 3).1 fun J hJ hlim K hK hKlim =>
    (hodd J hJ hlim K hK hKlim).mono fun n hn => by
      rwa [T.rigidTriangles_eq hr hη hφ Δ (hK n)]

end FloerAnalysis.Isotopy
