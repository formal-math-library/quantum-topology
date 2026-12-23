/-
Odd counts at test sets as numbers of rigid triangles of one family.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# Odd counts for one family

A count of triangles of index zero that is eventually odd along the families tending to the
constant one is odd, for all paths near the complex structure, at some family of every generic
set, and this for finitely many counts at once.  Counted as pairs of a class and a triangle in it
the triangles are as many, since a triangle has one class and a class one index.

## Main results

* `FloerAnalysis.Surgery.natCard_triangles_vanishing`: the two ways to count.
* `FloerAnalysis.Surgery.exists_nhds_forall_odd_triangles`: one family for finitely many counts.
-/

open Set Filter HeegaardFloer Manifold3
open scoped Manifold Topology

noncomputable section

namespace FloerAnalysis.Surgery

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}

/-- The rigid triangles whose class vanishes at `D` are as many as their maps. -/
theorem natCard_triangles_vanishing (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (K : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
    (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l) (D : Set M.Surface) :
    Nat.card {s : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v //
        ∀ q ∈ D, IsTriangleMultiplicity q s.1.1 0} =
      (trianglesVanishingAt M i j l K x.1 y.1 v.1 D).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun s => ⟨s.1.2.1, s.1.1.1, s.2, fun μ => ⟨fun hμ =>
      (Polygon.existsUnique_isTriangleIndex (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
        (M.isCurveFamily_curve l) (M.transverse i j hij) (M.transverse j l hjl)
        (M.transverse i l hil) s.1.1.1).unique hμ s.1.1.2, fun e => e ▸ s.1.1.2⟩, s.1.2.2⟩)
    ⟨?_, ?_⟩)
  · rintro ⟨⟨⟨ψ, hψ⟩, u, hu⟩, hs⟩ ⟨⟨⟨ψ', hψ'⟩, u', hu'⟩, hs'⟩ e
    obtain rfl : u = u' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hu.choose_spec.1.symm.trans hu'.choose_spec.1
    rfl
  · rintro ⟨u, ψ, hD, hμ, hu⟩
    exact ⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, u, hu⟩, hD⟩, rfl⟩

/-- **One family for finitely many odd counts.** -/
theorem exists_nhds_forall_odd_triangles (Δ : MultiAnalyticData M) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {ι : Type*} [Finite ι] (x : M.Generator i j) (y : M.Generator j l)
    (v : M.Generator i l) (D : ι → Set M.Surface)
    (hodd : ∀ k, HasOddCountAt Δ i j l x.1 y.1 v.1 (D k)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ (∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
              (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) ∧
            ∀ k, Odd (Nat.card {s : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) L x y v //
              ∀ q ∈ D k, IsTriangleMultiplicity q s.1.1 0}) := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1
    (Q := fun L => ∀ k, Odd (trianglesVanishingAt M i j l L x.1 y.1 v.1 (D k)).ncard)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun k => hodd k J hJ hlim K hK hKlim
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, ⟨hPL, hfam⟩, hL⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃
    (fun L => P L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) fun T hT => by
    obtain ⟨hne, G, hG, hGd, hGP⟩ := hP T hT
    exact ⟨hne, G, hG, hGd, fun J hJ => ⟨hGP J hJ, T, J.2⟩⟩
  exact ⟨L, hPL, hfam, fun k => by rw [natCard_triangles_vanishing hij hjl hil]; exact hL k⟩

end FloerAnalysis.Surgery

end
