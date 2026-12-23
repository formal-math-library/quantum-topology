import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller.Tangent
import Canon.Topology.Category.CompactlyGenerated.Equivariant

/-!
# Slices and the Wirthmüller map

For a closed subgroup `H` of a compact Lie group `G`, a slice is an equivariant embedding of the
unit disc of the tangent space `L` of `G/H` into `G`. It gives the Wirthmüller map
`G ⋉_H A → A ∧ S^L`.

## Main definitions

* `Subgroup.Slice`: slices.
* `Subgroup.Slice.wirthmuller`: the Wirthmüller map.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Subgroup

open ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [LieGroup I ∞ G] {H : Subgroup G} {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρL : H →* (L ≃ₗᵢ[ℝ] L)}

/-- A slice for a subgroup `H` of a Lie group `G` with tangent representation `L = T_{eH}(G/H)`: a
smooth embedding `s` of the unit disc `D(L)` into `G` with `s(0) = 1`, `s(h l) = h s(l) h⁻¹` and
`s(-l) = s(l)⁻¹`, such that the composite with the projection `G → G/H` has the identity of `L` as
its differential at `0`, and `(l, h) ↦ s(l) h` is an embedding of `D(L) × H` onto a tubular
neighbourhood of `H`. The last condition is said in three parts: the map is injective, its
differential is injective, and the image of the open disc is open.

See more: standard textbooks
See more: schwede-global-homotopy-theory p.280
Convention: `s` is given on all of `L`, but only its values on the unit disc count; `G` may be any Lie group and `H` any subgroup, where the source takes a closed subgroup of a compact Lie group, for which slices exist. -/
structure Slice (T : TangentRepresentation I ρL) where
  /-- The embedding of the unit disc. -/
  s : L → G
  contMDiffOn_s : ContMDiffOn 𝓘(ℝ, L) I ∞ s (Metric.closedBall 0 1)
  s_zero : s 0 = 1
  /-- The differential at `0` of the composite with the projection `G → G/H` is the identity. -/
  proj_mfderiv : ∀ l, T.proj (mfderiv 𝓘(ℝ, L) I s 0 l) = l
  s_conj : ∀ (h : H) l, ‖l‖ ≤ 1 → s (ρL h l) = h * s l * (h : G)⁻¹
  s_neg : ∀ l, ‖l‖ ≤ 1 → s (-l) = (s l)⁻¹
  injective : ∀ (l l' : L) (h h' : H), ‖l‖ ≤ 1 → ‖l'‖ ≤ 1 → s l * h = s l' * h' →
    l = l' ∧ h = h'
  /-- No tangent vector `v ≠ 0` of the disc at `l` is sent into the tangent space of `s(l) H`. -/
  immersion : ∀ l, ‖l‖ ≤ 1 → Function.Injective fun v =>
    T.proj (mfderivWithin 𝓘(ℝ, L) I (fun x => (s l)⁻¹ * s x) (Metric.closedBall 0 1) l v)
  isOpen_tube : IsOpen {g | ∃ q : L × H, ‖q.1‖ < 1 ∧ g = s q.1 * q.2}

variable {A : Type u} [TopologicalSpace A] [MulAction H A] {a₀ : A}

open Classical in
/-- The Wirthmüller map `l_A : G ⋉_H A → A ∧ S^L` of a slice and a based `H`-space `A`. It sends
`[s(l) h, a]` to `ha ∧ l/(1 - |l|)` for `|l| < 1`, and the other points to the base point. -/
def Slice.wirthmuller {T : TangentRepresentation I ρL} (S : Slice T)
    (ha : ∀ h : H, h • a₀ = a₀) : H.BalancedProduct A a₀ →
      Quotient (TopCat.kSmashSetoid (X := TopCat.of A) (Y := TopCat.of (OnePoint L)) a₀ .infty) :=
  Quot.lift (fun p => if hp : ∃ q : L × H, ‖q.1‖ < 1 ∧ p.1 = S.s q.1 * q.2 then
      Quotient.mk _ (hp.choose.2 • p.2, (((1 - ‖hp.choose.1‖)⁻¹ • hp.choose.1 : L) : OnePoint L))
    else Quotient.mk _ (a₀, .infty)) (by
    rintro _ _ (⟨h₁, h₂⟩ | ⟨g, h, a, rfl, rfl⟩) <;> dsimp only at *
    · rw [h₁, h₂]; split_ifs <;> exact Quotient.sound
        (Or.inr ⟨Or.inl (by first | exact ha _ | rfl), Or.inl (by first | exact ha _ | rfl)⟩)
    · by_cases hg : ∃ q : L × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2
      · have hg' : ∃ q : L × H, ‖q.1‖ < 1 ∧ g * h = S.s q.1 * q.2 :=
          ⟨(hg.choose.1, hg.choose.2 * h), hg.choose_spec.1,
            (congrArg (· * (h : G)) hg.choose_spec.2).trans (mul_assoc _ _ _)⟩
        obtain ⟨e₁, e₂⟩ := S.injective _ _ _ (hg.choose.2 * h) hg'.choose_spec.1.le
          hg.choose_spec.1.le <|
            hg'.choose_spec.2.symm.trans (by rw [Subgroup.coe_mul, ← mul_assoc, ← hg.choose_spec.2])
        rw [dif_pos hg', dif_pos hg, e₁, e₂, mul_smul]
      · rw [dif_neg hg, dif_neg fun ⟨q, hq, e⟩ => hg ⟨(q.1, q.2 * h⁻¹), hq, by
          show g = S.s q.1 * (q.2 * (h : G)⁻¹); rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩])

end Subgroup
