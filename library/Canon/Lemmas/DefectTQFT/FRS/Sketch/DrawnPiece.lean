/-
Pieces of a diagram from their parametrisations.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.HandleMiddle

/-!
# A drawn piece

A diagram is the piece of another between two heights when each of its points is a stretched
point there, with a positive multiple of the stretched direction, the stretched framing and the
same colour, every point there occurs, and the coupons correspond.

## Main results

* `DefectTQFT.FrobeniusNetwork.isPiece_of_points`: the criterion.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y B B' : Boundary C} {T : Diagram X Y} {D : Diagram B B'} {a b : ℝ}

/-- **A piece from its points.** -/
theorem isPiece_of_points (hab : a < b) (hann : ∀ r, D.graph.annular r = false)
    (hpt : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ r', ∃ s ∈ Icc (0 : ℝ) 1, (D.strand r' s).2.2 ∈ Icc a b ∧
      T.strand r t = scaleHeight a b (D.strand r' s) ∧
      T.colouring.ribbon r = D.colouring.ribbon r' ∧
      T.framing r t = slabDeriv a b (D.framing r' s) ∧
      ∃ k > (0 : ℝ), outward (T.graph.dir r) • deriv (T.strand r) t =
        (k * outward (D.graph.dir r')) • slabDeriv a b (deriv (D.strand r') s))
    (hall : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r' s).2.2 ∈ Icc a b →
      ∃ r, ∃ t ∈ Icc (0 : ℝ) 1, T.strand r t = scaleHeight a b (D.strand r' s))
    (hcp : ∀ c, ∃ c', (∃ q ∈ unitSquare, (D.plaque c' q).2.2 ∈ Icc a b) ∧
      (∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c' q)) ∧
      Arrow.mk (T.colouring.coupon c) = Arrow.mk (D.colouring.coupon c'))
    (hcall : ∀ c', ∀ q ∈ unitSquare, (D.plaque c' q).2.2 ∈ Icc a b →
      ∃ c, (∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c' q)) ∧
        Arrow.mk (T.colouring.coupon c) = Arrow.mk (D.colouring.coupon c')) :
    IsPiece T D a b := by
  refine isPiece_of_mem_figure (fun z => ?_) fun w => ?_
  · constructor
    · rintro ⟨r, t, ht, α, hα, β, hβ, γ, rfl⟩
      obtain ⟨r', s, hs, hmem, he, hcol, hfr, k, hk, hv⟩ := hpt r t ht
      have ho : outward (T.graph.dir r) * outward (T.graph.dir r) = 1 := by
        cases T.graph.dir r <;> simp [outward]
      have hd : deriv (T.strand r) t = (k * outward (T.graph.dir r) * outward (D.graph.dir r')) •
          slabDeriv a b (deriv (D.strand r') s) := by
        have := congrArg (outward (T.graph.dir r) • ·) hv
        simp only [smul_smul, ho, one_smul] at this
        rw [this]
        congr 1
        ring
      refine ⟨(D.strand r' s, ((α * k) * outward (D.graph.dir r')) • deriv (D.strand r') s,
        β • D.framing r' s +
          (γ * (k * outward (T.graph.dir r) * outward (D.graph.dir r'))) • deriv (D.strand r') s,
        D.colouring.ribbon r'), ⟨r', s, hs, α * k, mul_pos hα hk, β, hβ, _, rfl⟩, hmem, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨he, ?_, ?_, hcol⟩
      · rw [mul_smul α, hv, smul_smul, map_smul]
        congr 1
        ring
      · simp only [map_add, map_smul, hfr, hd, smul_smul]
    · rintro ⟨_, ⟨r', s, hs, α, hα, β, hβ, γ, rfl⟩, hmem, rfl⟩
      obtain ⟨r, t, ht, he⟩ := hall r' s hs hmem
      obtain ⟨r₁, s₁, hs₁, -, he₁, hcol, hfr, k, hk, hv⟩ := hpt r t ht
      obtain ⟨rfl, hs' | ⟨h', -⟩⟩ := D.strand_injective r' r₁ s s₁ hs hs₁
        (scaleHeight_injective hab (he.symm.trans he₁))
      swap
      · simp [hann] at h'
      subst hs'
      have ho : ∀ e : Bool, outward e * outward e = 1 := fun e => by cases e <;> simp [outward]
      have hd : slabDeriv a b (deriv (D.strand r') s) =
          (outward (D.graph.dir r') * outward (T.graph.dir r) / k) • deriv (T.strand r) t := by
        rw [div_eq_mul_inv, mul_right_comm, mul_smul, hv, smul_smul,
          show outward (D.graph.dir r') * k⁻¹ * (k * outward (D.graph.dir r')) =
            (outward (D.graph.dir r') * outward (D.graph.dir r')) * (k⁻¹ * k) by ring,
          ho, inv_mul_cancel₀ hk.ne', one_mul, one_smul]
      refine ⟨r, t, ht, α / k, div_pos hα hk, β, hβ,
        γ * (outward (D.graph.dir r') * outward (T.graph.dir r) / k), ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨he.symm, ?_, ?_, hcol.symm⟩
      · simp only [map_smul, hd, smul_smul]
        congr 1
        calc _ = α / k * (outward (D.graph.dir r') * outward (D.graph.dir r')) *
              outward (T.graph.dir r) := by ring
          _ = _ := by rw [ho, mul_one]
      · simp only [map_add, map_smul, hfr, hd, smul_smul]
  · constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨c', ⟨q, hq, hmem⟩, he, harr⟩ := hcp c
      exact ⟨_, ⟨c', rfl⟩, ⟨⟨q, hq⟩, hmem⟩, Prod.ext (funext fun q => he q q.2) harr⟩
    · rintro ⟨_, ⟨c', rfl⟩, ⟨q, hmem⟩, rfl⟩
      obtain ⟨c, he, harr⟩ := hcall c' q q.2 hmem
      exact ⟨c, Prod.ext (funext fun q => he q q.2) harr⟩

end DefectTQFT.FrobeniusNetwork

end
