/-
Turns of the edges of a map spliced from two polygons, from which the additivity of the index
follows.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndex

/-!
# The index of a spliced polygon

Let the closed disk be covered by two closed regions, and let a map `w` of the disk be `u₁ ∘ p₁`
on the one and `u₂ ∘ p₂` on the other, where `p₁` and `p₂` are constant on the common part, as
when two polygons are joined at a vertex.  Trivialisations along `u₁` and `u₂` give one along `w`,
after a constant change of the second, and in it an arc of the boundary that `p₁` carries over an
edge of `u₁` has the turn of that edge.  So the turns, and with the angles at the vertices the
indices, add.

## Main results

* `FloerAnalysis.Polygon.exists_spliceFrame`: the trivialisation along `w`.
* `FloerAnalysis.Polygon.exists_spliced_turns`: the turns of the edges of `w`.
* `FloerAnalysis.Polygon.HasEdgeTurn.eq_zero_of_const`: an arc carried to one point has turn zero.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open scoped Manifold Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {q : (Fin d → S) → X} {c : Fin d → Circle → S} {P P' : ℝ → X}
  {Φ Φ' : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ δ : ℝ}

/-- The turn of a reparametrised path in a frame changed by a constant map. -/
theorem HasEdgeTurn.transport (h : HasEdgeTurn q c P Φ t₀ t₁ δ) {s₀ s₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc s₀ s₁)) (hmaps : MapsTo φ (Icc s₀ s₁) (Icc t₀ t₁))
    (h₀ : φ s₀ = t₀) (h₁ : φ s₁ = t₁) {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hB : B.det ≠ 0)
    (heq : ∀ s ∈ Icc s₀ s₁, P' s = P (φ s) ∧ Φ' s = B.comp (Φ (φ s))) :
    HasEdgeTurn q c P' Φ' s₀ s₁ δ :=
  ((h.const_comp hB).reparam hφ hmaps h₀ h₁).congr (fun s hs => (heq s hs).1)
    fun s hs => (heq s hs).2

/-- A constant path in a constant frame can only have turn zero. -/
theorem HasEdgeTurn.eq_zero_of_const (h : HasEdgeTurn q c P Φ t₀ t₁ δ) (h01 : t₀ ≤ t₁)
    (hinj : Function.Injective fun σ : Fin d → Circle => q fun j => c j (σ j))
    (hP : ∀ s ∈ Icc t₀ t₁, P s = P t₀) (hΦ : ∀ s ∈ Icc t₀ t₁, Φ s = Φ t₀) : δ = 0 := by
  obtain ⟨σ, ϑ, hc, rfl, hσ⟩ := h
  obtain ⟨e₀, -, f₀⟩ := hσ t₀ (left_mem_Icc.2 h01)
  have key := eq_of_exp_eq_one (g := fun s => ϑ s - ϑ t₀) h01 (hc.sub continuousOn_const)
    fun s hs => by
      obtain ⟨e, -, f⟩ := hσ s hs
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, f, f₀,
        hinj (e.trans ((hP s hs).trans e₀.symm)), hΦ s hs, ← f₀,
        div_self (Complex.exp_ne_zero _)]
  simpa using key

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {u₁ u₂ w : C(closedBall (0 : ℂ) 1, X)}
  {R₁ R₂ : Set ℂ} {p₁ p₂ : ℂ → ℂ}

/-- Trivialisations along two maps give one along a map spliced from them, after a constant
change of the second. -/
theorem exists_spliceFrame (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂)
    (hcov : closedBall (0 : ℂ) 1 ⊆ R₁ ∪ R₂)
    (hp₁ : ContinuousOn p₁ (R₁ ∩ closedBall 0 1))
    (hm₁ : MapsTo p₁ (R₁ ∩ closedBall 0 1) (closedBall 0 1))
    (hp₂ : ContinuousOn p₂ (R₂ ∩ closedBall 0 1))
    (hm₂ : MapsTo p₂ (R₂ ∩ closedBall 0 1) (closedBall 0 1))
    (hw₁ : ∀ z ∈ R₁ ∩ closedBall 0 1, diskExtension w z = diskExtension u₁ (p₁ z))
    (hw₂ : ∀ z ∈ R₂ ∩ closedBall 0 1, diskExtension w z = diskExtension u₂ (p₂ z))
    {e₁ e₂ : ℂ} (he₁ : e₁ ∈ closedBall (0 : ℂ) 1) (he₂ : e₂ ∈ closedBall (0 : ℂ) 1)
    (hjoin : ∀ z ∈ R₁ ∩ R₂ ∩ closedBall 0 1, p₁ z = e₁ ∧ p₂ z = e₂)
    {Ψ₁ Ψ₂ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ₁ : IsTrivialization u₁ Ψ₁) (hΨ₂ : IsTrivialization u₂ Ψ₂) :
    ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)),
      IsTrivialization w Ψ ∧ B.det ≠ 0 ∧
      (∀ z ∈ R₁ ∩ closedBall 0 1, Ψ z = Ψ₁ (p₁ z)) ∧
      ∀ z ∈ R₂ ∩ closedBall 0 1, Ψ z = B.comp (Ψ₂ (p₂ z)) := by
  classical
  obtain ⟨A, hA⟩ := (hΨ₂ e₂ he₂).1
  set B := (Ψ₁ e₁).comp A with hB
  have hBdet : B.det ≠ 0 := by
    have h : (A.comp (Ψ₂ e₂)).det = 1 := by
      rw [hA]
      exact LinearMap.det_id
    rw [show (A.comp (Ψ₂ e₂)).det = A.det * (Ψ₂ e₂).det from LinearMap.det_comp _ _] at h
    rw [hB, show ((Ψ₁ e₁).comp A).det = (Ψ₁ e₁).det * A.det from LinearMap.det_comp _ _]
    exact mul_ne_zero (MaslovUnique.det_ne_zero hΨ₁ he₁) fun h0 => by
      rw [h0, zero_mul] at h
      exact zero_ne_one h
  set Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    fun z => if z ∈ R₁ then Ψ₁ (p₁ z) else B.comp (Ψ₂ (p₂ z)) with hΨ
  have h₁ : ∀ z ∈ R₁ ∩ closedBall 0 1, Ψ z = Ψ₁ (p₁ z) := fun z hz => if_pos hz.1
  have h₂ : ∀ z ∈ R₂ ∩ closedBall 0 1, Ψ z = B.comp (Ψ₂ (p₂ z)) := fun z hz => by
    by_cases h : z ∈ R₁
    · obtain ⟨ha, hb⟩ := hjoin z ⟨⟨h, hz.1⟩, hz.2⟩
      rw [h₁ z ⟨h, hz.2⟩, ha, hb, hB, ContinuousLinearMap.comp_assoc, hA,
        ContinuousLinearMap.comp_id]
    · exact if_neg h
  refine ⟨Ψ, B, isTrivialization_iff_isFrameOn.2 ?_, hBdet, h₁, h₂⟩
  have hset : closedBall (0 : ℂ) 1 =
      (R₁ ∩ closedBall (0 : ℂ) 1) ∪ (R₂ ∩ closedBall (0 : ℂ) 1) := by
    rw [← union_inter_distrib_right]
    exact (inter_eq_right.2 hcov).symm
  rw [hset]
  exact IsFrameOn.union (hR₁.inter isClosed_closedBall) (hR₂.inter isClosed_closedBall)
    ((isTrivialization_iff_isFrameOn.1 hΨ₁).pullback hp₁ hm₁ hw₁)
    (((isTrivialization_iff_isFrameOn.1 hΨ₂).const_comp hBdet).pullback hp₂ hm₂ hw₂) h₁ h₂

/-- In one trivialisation along a spliced map, every arc that is carried over an edge of one of
the two polygons has the turn of that edge, and the turns of each polygon add up with its angles
to `2π` times its index. -/
theorem exists_spliced_turns (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂)
    (hcov : closedBall (0 : ℂ) 1 ⊆ R₁ ∪ R₂)
    (hp₁ : ContinuousOn p₁ (R₁ ∩ closedBall 0 1))
    (hm₁ : MapsTo p₁ (R₁ ∩ closedBall 0 1) (closedBall 0 1))
    (hp₂ : ContinuousOn p₂ (R₂ ∩ closedBall 0 1))
    (hm₂ : MapsTo p₂ (R₂ ∩ closedBall 0 1) (closedBall 0 1))
    (hw₁ : ∀ z ∈ R₁ ∩ closedBall 0 1, diskExtension w z = diskExtension u₁ (p₁ z))
    (hw₂ : ∀ z ∈ R₂ ∩ closedBall 0 1, diskExtension w z = diskExtension u₂ (p₂ z))
    {e₁ e₂ : ℂ} (he₁ : e₁ ∈ closedBall (0 : ℂ) 1) (he₂ : e₂ ∈ closedBall (0 : ℂ) 1)
    (hjoin : ∀ z ∈ R₁ ∩ R₂ ∩ closedBall 0 1, p₁ z = e₁ ∧ p₂ z = e₂)
    {n₁ n₂ : ℕ} {a₁ a₂ : ℕ → ℝ} {c₁ c₂ : ℕ → Fin d → Circle → S} {θ₁ θ₂ : ℕ → ℝ} {μ₁ μ₂ : ℤ}
    (hu₁ : HasPolygonIndex q n₁ a₁ c₁ θ₁ u₁ μ₁) (hu₂ : HasPolygonIndex q n₂ a₂ c₂ θ₂ u₂ μ₂) :
    ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (δ₁ δ₂ : ℕ → ℝ), IsTrivialization w Ψ ∧
      2 * π * μ₁ = ∑ i ∈ Finset.range n₁, δ₁ i + ∑ i ∈ Finset.range n₁, θ₁ i ∧
      2 * π * μ₂ = ∑ i ∈ Finset.range n₂, δ₂ i + ∑ i ∈ Finset.range n₂, θ₂ i ∧
      (∀ i < n₁, ∀ (s₀ s₁ : ℝ) (φ : ℝ → ℝ), ContinuousOn φ (Icc s₀ s₁) →
        MapsTo φ (Icc s₀ s₁) (Icc (a₁ i) (a₁ (i + 1))) → φ s₀ = a₁ i → φ s₁ = a₁ (i + 1) →
        (∀ s ∈ Icc s₀ s₁, Complex.exp (s * I) ∈ R₁ ∧
          p₁ (Complex.exp (s * I)) = Complex.exp (φ s * I)) →
        HasEdgeTurn q (c₁ i) (fun s => diskExtension w (Complex.exp (s * I)))
          (fun s => Ψ (Complex.exp (s * I))) s₀ s₁ (δ₁ i)) ∧
      ∀ i < n₂, ∀ (s₀ s₁ : ℝ) (φ : ℝ → ℝ), ContinuousOn φ (Icc s₀ s₁) →
        MapsTo φ (Icc s₀ s₁) (Icc (a₂ i) (a₂ (i + 1))) → φ s₀ = a₂ i → φ s₁ = a₂ (i + 1) →
        (∀ s ∈ Icc s₀ s₁, Complex.exp (s * I) ∈ R₂ ∧
          p₂ (Complex.exp (s * I)) = Complex.exp (φ s * I)) →
        HasEdgeTurn q (c₂ i) (fun s => diskExtension w (Complex.exp (s * I)))
          (fun s => Ψ (Complex.exp (s * I))) s₀ s₁ (δ₂ i) := by
  obtain ⟨Ψ₁, δ₁, hΨ₁, hδ₁, hμ₁⟩ := hu₁
  obtain ⟨Ψ₂, δ₂, hΨ₂, hδ₂, hμ₂⟩ := hu₂
  obtain ⟨Ψ, B, hΨ, hB, h₁, h₂⟩ :=
    exists_spliceFrame hR₁ hR₂ hcov hp₁ hm₁ hp₂ hm₂ hw₁ hw₂ he₁ he₂ hjoin hΨ₁ hΨ₂
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hid : (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det ≠ 0 := by
    rw [show (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det = 1 from LinearMap.det_id]
    exact one_ne_zero
  refine ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂,
    fun i hi s₀ s₁ φ hφ hmaps h0 h1 hR => (hδ₁ i hi).transport hφ hmaps h0 h1 hid fun s hs => ?_,
    fun i hi s₀ s₁ φ hφ hmaps h0 h1 hR => (hδ₂ i hi).transport hφ hmaps h0 h1 hB fun s hs => ?_⟩
  · obtain ⟨hs₁, hs₂⟩ := hR s hs
    simp only [hw₁ _ ⟨hs₁, hmem s⟩, h₁ _ ⟨hs₁, hmem s⟩, hs₂, ContinuousLinearMap.id_comp,
      and_self]
  · obtain ⟨hs₁, hs₂⟩ := hR s hs
    simp only [hw₂ _ ⟨hs₁, hmem s⟩, h₂ _ ⟨hs₁, hmem s⟩, hs₂, and_self]

end FloerAnalysis.Polygon
