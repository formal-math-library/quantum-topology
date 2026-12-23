/-
The non-negative triangle domains of a winding frame seen from outside the half bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.RadialPositive

/-!
# Non-negative triangles of a winding frame

A point of the winding family in a band is on the radius of a point of the cores.  So, seen from
outside the half bands, a non-negative triangle domain without passage of the longitude there is
a domain of the knot's diagram from the generator under its first corner to its last corner.
By admissibility those that vanish at one basepoint form no cycle, and those from a generator to
itself are zero outside the bands.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsPositiveDomain.exists_outside`: the domain outside.
* `FloerAnalysis.Surgery.WindingFrame.IsPositiveDomain.eventually_eq_zero`: none to itself.
* `FloerAnalysis.Surgery.WindingFrame.not_transGen_self_of_domains`: no cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {a b : ℕ}

namespace IsPositiveDomain

variable {σ : Fin d → Circle} {k : ℕ} {v : SymmetricProductSpace S d} {f : S → ℤ}
  (h : IsPositiveDomain F a b σ k v f) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
  (hk : k ≤ a + b)

include h hσ hk

/-- It is a radial domain. -/
theorem isRadialDomain : IsRadialDomain F (F.winding a b) σ v f where
  isCurveFamily := F.isCurveFamily_winding a b
  crosses := F.crosses_lower_winding a b
  domain := ⟨windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k, F.theta a b,
    fun j => F.exists_radius hσ hk j, h.isTriangleDomain⟩

variable {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (hfar : HS.IsFarData F.lower F.core Q K circ lo hi ch q) (hHK : Disjoint F.halfBands K)

include hfar hHK

/-- **The domain seen from the far points.**  At the ends of the windows the extended domain
passes as from `σ` to the last corner. -/
theorem exists_outside {ρ : Fin d → Circle}
    (hv : v = SymmetricProductSpace.mk fun j => F.core j (ρ j)) {par par' : Fin d → ℝ}
    (hpar : SymmetricProductSpace.mk (fun i => F.lower i (Circle.exp (par i))) =
      SymmetricProductSpace.mk fun j => F.core j (σ j))
    (hpar' : SymmetricProductSpace.mk (fun i => F.lower i (Circle.exp (par' i))) = v) :
    ∃ g : S → ℤ,
      (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
        ∀ u' ∈ connectedComponentIn
          ((univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands) u, g u' = g u) ∧
      (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
        0 ≤ g u ∧ ∀ᶠ y in 𝓝 u,
          y ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core →
            f y = g u) ∧
      g (F.band F.μ (F.s₀, -(3 / 4))) = f F.wPoint - ((a - k : ℕ) : ℤ) ∧
      g (F.band F.μ (F.s₀, 3 / 4)) = f F.zPoint - ((k - a : ℕ) : ℤ) ∧
      ∀ p ∈ circleSet F.lower ∩ circleSet F.core,
        ∑ j : ZMod 4, (-1) ^ j.val * g (q p j) =
          HS.windowCount (lo p) (hi p) (par (circ p)) -
            HS.windowCount (lo p) (hi p) (par' (circ p)) := by
  obtain ⟨g, hgc, hg⟩ := h.exists_extension hσ hk
  obtain ⟨hw, hz⟩ := h.far_values hσ hk fun u hu => (hg u hu).2
  obtain ⟨hconst, hsum⟩ :=
    (h.isRadialDomain hσ hk).exists_outside hfar hHK ⟨hgc, hg⟩ hv hpar hpar'
  exact ⟨g, hconst, hg, hw, hz, hsum⟩

variable (hv : v = SymmetricProductSpace.mk fun j => F.core j (σ j)) {t : ℝ}
  (ht : t = -(1 / 4) ∨ t = 1 / 4) (htQ : F.band F.μ (F.s₀, 3 * t) ∈ Q)
  (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 * t)})
  (hf0 : f (F.band F.μ (F.s₀, t)) = 0)

include hv ht htQ hadm hf0

/-- **No domain outside.**  A non-negative domain back to its generator that vanishes at a
basepoint with a far point beside it extends by zero to the far points, in an admissible
diagram. -/
theorem exists_outside_eq_zero : ∃ g : S → ℤ,
    (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands, ∀ᶠ y in 𝓝 u,
      y ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core →
        f y = g u) ∧
      ∀ u ∈ Q, g u = 0 := by
  obtain ⟨g, hgc, hg⟩ := h.exists_extension hσ hk
  obtain ⟨hw, hz⟩ := h.far_values hσ hk fun u hu => (hg u hu).2
  refine ⟨g, fun u hu => (hg u hu).2, fun u hu =>
    (h.isRadialDomain hσ hk).eq_zero hfar hHK ⟨hgc, hg⟩ hσ hv htQ hadm ?_ hu⟩
  have hnn := (hg _ (far_mem_outside hfar hHK htQ)).1
  rcases ht with rfl | rfl <;> norm_num at hnn hw hz hf0 ⊢ <;>
    norm_num [wPoint, zPoint] at hw hz <;> omega

/-- Near every far point such a domain vanishes. -/
theorem eventually_eq_zero {u : S} (hu : u ∈ Q) :
    ∀ᶠ y in 𝓝 u,
      y ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core →
        f y = 0 := by
  obtain ⟨g, hg, hg0⟩ := h.exists_outside_eq_zero hσ hk hfar hHK hv ht htQ hadm hf0
  simpa [hg0 u hu] using hg u (far_mem_outside hfar hHK hu)

/-- With far points beside both basepoints its multiplicities there are the turns missed and the
turns in excess. -/
theorem wPoint_zPoint_eq (hw : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q)
    (hz : F.band F.μ (F.s₀, 3 / 4) ∈ Q) :
    f F.wPoint = ((a - k : ℕ) : ℤ) ∧ f F.zPoint = ((k - a : ℕ) : ℤ) := by
  obtain ⟨g, hg, hg0⟩ := h.exists_outside_eq_zero hσ hk hfar hHK hv ht htQ hadm hf0
  obtain ⟨e₁, e₂⟩ := h.far_values hσ hk hg
  rw [hg0 _ hw] at e₁
  rw [hg0 _ hz] at e₂
  omega

end IsPositiveDomain

variable (F)

/-- **No cycle.**  In an admissible diagram of the knot with the far point beside one basepoint,
the pairs of different generators joined by a non-negative domain that vanishes at that
basepoint form no cycle. -/
theorem not_transGen_self_of_domains {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K circ lo hi ch q) (hHK : Disjoint F.halfBands K)
    {t : ℝ} (ht : t = -(1 / 4) ∨ t = 1 / 4) (htQ : F.band F.μ (F.s₀, 3 * t) ∈ Q)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 * t)}) {G : Type*}
    {e : G → Fin d → Circle} (he : Injective e)
    (hcross : ∀ x, IsCrossingTuple (range ∘ F.lower) F.core (e x)) {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ k f, k ≤ a + b ∧ F.IsPositiveDomain a b (e x) k
      (SymmetricProductSpace.mk fun j => F.core j (e y j)) f ∧ f (F.band F.μ (F.s₀, t)) = 0)
    (x : G) : ¬ Relation.TransGen r x x := by
  refine not_transGen_self_of_radialDomains hfar hHK htQ hadm he hcross (fun y z hyz => ?_) x
  obtain ⟨hne, k, f, hk, hf, hf0⟩ := hr y z hyz
  obtain ⟨g, hgc, hg⟩ := hf.exists_extension (hcross y) hk
  obtain ⟨hw, hz⟩ := hf.far_values (hcross y) hk fun u hu => (hg u hu).2
  refine ⟨hne, F.winding a b, f, g, hf.isRadialDomain (hcross y) hk, ⟨hgc, hg⟩, ?_⟩
  have hnn := (hg _ (far_mem_outside hfar hHK htQ)).1
  rcases ht with rfl | rfl <;> norm_num at hnn hw hz hf0 ⊢ <;>
    norm_num [wPoint, zPoint] at hw hz <;> omega

end WindingFrame

end FloerAnalysis.Surgery
