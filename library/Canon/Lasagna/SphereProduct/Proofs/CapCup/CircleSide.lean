/-
The bound for two like parallels from a saddle that opens a circle.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.DiscBound
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeAssembly

/-!
# Two like parallels and a circle

If the second of the two saddles opens a circle that bounds a disc apart from the other components,
the part of the homology of a cable on which the exchange of two like parallels is `-1` is no bigger
than the homology of the other components.

## Main results

* `StatementNotions.finrank_eigenspace_permMap_le_of_disc`: the bound.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- **The bound for two like parallels from a circle.**  In the situation of
`finrank_eigenspace_permMap_le` let the link `Z` be the union of a link `R` with a circle that
bounds a disc in a chart off `R`, and let the surface of `E₂` contain the ray over a point of the
circle.  The part of the homology on which the exchange is `-1` is no bigger than the homology
of `R`. -/
theorem finrank_eigenspace_permMap_le_of_disc {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L}
    {l : (Fin m → ℕ) × (Fin m → ℕ)}
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T.toSphere l) {a b : Strand l}
    (hab : a ≠ b) (h₁ : a.1 = b.1) (hd : a.direction = b.direction)
    {π : CablePerm l} (hπ : ∀ c, π.onStrands c = Equiv.swap a b c)
    {J : SphereLink} {E₁ : Diagram (fun _ : Unit => cable T.toSphere l) J}
    (hE₁ : ∀ v, A.totalMap E₁ (A.permMap (hfac l) π v) = A.totalMap E₁ v) {K' : SphereLink}
    (Θ : (⨁ p, A.space (cable T.toSphere l) p) ≃ₗ[k] ⨁ p, A.space K' p) {p₀ : S3}
    (hΘ : ∀ (s : ℝ) (C : Diagram (fun _ : Unit => K') K')
      (F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'), s ∈ Ioo (0 : ℝ) 1 →
      (∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p) → C.surface.carrier = K'.cone s →
      C.IsDottedOn F → (∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (p₀ : E4)) →
      ∃ σ : k, σ ≠ 0 ∧ ∀ v, Θ (A.strandDot T.toSphere a x v) = σ • A.dotMap F x (Θ v))
    {Z R : SphereLink} {E₂ : Diagram (fun _ : Unit => Z) K'}
    (hex : ∀ v, A.totalMap E₁ v = 0 → Θ v ∈ LinearMap.range (A.totalMap E₂))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E₂.ball ()).toFun p = r • p)
    (hin : ∃ δ > (0 : ℝ), ∀ p : S3, ∀ t ∈ Icc r (r + δ),
      t • (p : E4) ∈ E₂.surface.carrier ↔ p ∈ Z.carrier)
    (hout : ∃ δ > (0 : ℝ), ∀ p : S3, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E₂.surface.carrier ↔ p ∈ K'.carrier)
    (hray : ∀ t ∈ Icc r 1, t • (p₀ : E4) ∈ E₂.surface.carrier) (h₀ : p₀ ∉ R.carrier)
    {Q : Slice → S3} {V : Set Slice} (hV : IsOpen V)
    (hQ : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ Q V) (hinj : InjOn Q V)
    (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) Q p))
    (hVd : ∀ w : ℂ, ‖w‖ ≤ 1 → ((w, 0) : Slice) ∈ V) {σ : ℝ} (hσ : σ * σ = 1)
    (hZ : Z.IsPlanarLevel Q V fun w => σ * (‖w‖ ^ 2 - 1)) (hR : ∀ p ∈ R.carrier, p ∉ Q '' V)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ Q '' V →
      (v ∈ Z.tangents ↔ v ∈ R.tangents) ∧ (v ∈ Z.framing ↔ v ∈ R.framing)) :
    finrank k (End.eigenspace (A.permMap (hfac l) π) (-1)) ≤ finrank k (⨁ p, A.space R p) := by
  have hZ₀ : p₀ ∈ Z.carrier := by
    obtain ⟨δ, hδ, h⟩ := hin
    exact (h p₀ r ⟨le_rfl, by linarith⟩).1 (hray r ⟨le_rfl, hr.2.le⟩)
  have hK₀ : p₀ ∈ K'.carrier := by
    obtain ⟨δ, hδ, h⟩ := hout
    exact (h p₀ 1 ⟨by linarith, le_rfl⟩).1 (hray 1 ⟨hr.2.le, le_rfl⟩)
  -- the point lies on the circle
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ Q (w, 0) = p₀ := by
    obtain ⟨v, hv, hv₀⟩ := hZ₀
    by_cases h : v.proj ∈ Q '' V
    · obtain ⟨⟨w, z⟩, hp, e⟩ := h
      obtain ⟨hz, hw⟩ := (hZ.mem_carrier _ hp).1 (e ▸ ⟨v, hv, rfl⟩)
      obtain rfl : z = 0 := hz
      exact ⟨w, (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 (sub_eq_zero.1
        ((mul_eq_zero.1 hw).resolve_left fun e => by simp [e] at hσ)), e.trans hv₀⟩
    · exact absurd ⟨v, (hoff v h).1.1 hv, hv₀⟩ h₀
  obtain ⟨C, F, hbC, hcC, hF, h0⟩ := exists_dottedCylinder Z hZ₀
  obtain ⟨C', F', hbC', hcC', hF', h0'⟩ := exists_dottedCylinder K' hK₀
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨c, hc, hΘ⟩ := hΘ (1 / 2) C' F' h2 hbC' hcC' hF' ⟨3 / 4, by norm_num, h0'⟩
  refine (finrank_eigenspace_permMap_le hA hx hfac hab h₁ hd hπ hE₁ Θ h2 hbC' hcC' hF' hK₀
    ⟨3 / 4, by norm_num, h0'⟩ hc hΘ hex hr hb hin hout
    (P := (fun t : ℝ => t • (Q (w, 0) : E4)) '' Ioo r 1)
    (isPreconnected_Ioo.image _ (by fun_prop)) ?_ hZ₀ ?_ ?_ h2 hbC hcC hF
    ⟨3 / 4, by norm_num, h0⟩).trans
    (finrank_quotient_le_of_disc hA hx hV hQ hinj himm hVd hσ hZ hR hoff h2 hbC hcC hF hw
      ⟨3 / 4, by norm_num, h0⟩)
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨hray t (Ioo_subset_Icc_self ht), notMem_boundary_of_norm hr.1 hb ?_⟩
    simpa [norm_smul, abs_of_pos (hr.1.trans ht.1)] using ht
  · filter_upwards [Ioo_mem_nhdsGT hr.2] with t ht using mem_image_of_mem _ ht
  · filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht using mem_image_of_mem _ ht

end StatementNotions

end
