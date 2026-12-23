/-
The subdivision of a piece that matches a subdivision of its target on the frontier.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FrontierForms

/-!
# Matching subdivisions

Let functions on the target contain the weights and make the images of the small faces of the
frontier closed unions of cells, and let points of the cells span a subdivision of the target.  The
weights and the functions pulled back along the linear extension of the map of the frontier cut the
piece into cells; the cells of the frontier are those of the boundary of the target, and with the
preimages of the points as vertices the piece is subdivided so that vertices go to vertices.

## Main results

* `LowDimensionalTopology.Tower.IsPulledPiece.exists_matched_source`: the subdivision of the piece.
-/

open Set Function AbstractSimplicialComplex Manifold3
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)} {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {κ : Type*} {φ : κ → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ} [Fintype κ]

open scoped Classical in
/-- **The matching subdivision.**  Its vertices in the frontier go to the vertices of the target's
subdivision, and the simplices to simplices. -/
theorem IsPulledPiece.exists_matched_source (h : IsPulledPiece s dY X g d P f π)
    (hφ : ∀ S : Finset (Fin (d.1 + 1)), S.card ≤ 4 →
      IsSignClosed φ (frontierLinear g P '' closedFace S))
    {dR : ℕ × List (List ℕ)} {R : (Fin (dR.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}
    {lab : (κ → SignType) → Fin (dR.1 + 1)} {pt : (κ → SignType) → Fin (dY.1 + 1) → ℝ}
    (hpt : ∀ τ, IsCellOf φ (tetrahedraSpace dY) τ →
      pt τ ∈ tetrahedraSpace dY ∧ signsAt φ (pt τ) = τ ∧ R (Pi.single (lab τ) 1) = pt τ)
    (hchain : ∀ c : Finset (κ → SignType), c.Nonempty →
      (∀ τ ∈ c, IsCellOf φ (tetrahedraSpace dY) τ) →
      (∀ τ ∈ c, ∀ τ' ∈ c, IsSignFace τ τ' ∨ IsSignFace τ' τ) →
      ∃ m ∈ dR.2, ∀ τ ∈ c, (lab τ : ℕ) ∈ m) :
    ∃ (e : ℕ × List (List ℕ)) (Rs : (Fin (e.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ)
      (ν : Fin (e.1 + 1) → Fin (dR.1 + 1)),
      IsTetrahedronList e ∧
      e.1 ≤ 4 * ((2 * (d.1 + 2 + Fintype.card κ) + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2) ∧
      e.2.length ≤ ((2 * (d.1 + 2 + Fintype.card κ) + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2) ∧
      InjOn Rs (tetrahedraSpace e) ∧ Rs '' tetrahedraSpace e = tetrahedraSpace d ∧
      ∀ w ∈ tetrahedraSpace e, P (Rs w) ∈ frontier X →
        (∀ v ∈ tetrahedraSpace e, (∀ i, w i = 0 → v i = 0) → P (Rs v) ∈ frontier X) ∧
        (∀ i, w i ≠ 0 → Rs (Pi.single i 1) ∈ tetrahedraSpace d ∧
          P (Rs (Pi.single i 1)) ∈ frontier X ∧
          R (Pi.single (ν i) 1) = g (P (Rs (Pi.single i 1)))) ∧
        ∑ i, w i • (Pi.single (ν i) 1 : Fin (dR.1 + 1) → ℝ) ∈ tetrahedraSpace dR := by
  set L := frontierLinear g P
  let φs : Option (Fin (d.1 + 1)) ⊕ κ → (Fin (d.1 + 1) → ℝ) →ᵃ[ℝ] ℝ :=
    Sum.elim (weightForms _) fun j => (φ j).comp L.toAffineMap
  have hk : ∀ i, φs (Sum.inl i) = weightForms _ i := fun i => rfl
  -- on the frontier the pulled back cells are the cells of the images
  have hsigns : ∀ x ∈ tetrahedraSpace d, ∀ y ∈ tetrahedraSpace d, P x ∈ frontier X →
      P y ∈ frontier X → signsAt φ (L x) = signsAt φ (L y) → signsAt φs x = signsAt φs y := by
    intro x hx y hy hfx hfy he
    have h01 : ∀ i, (x i = 0 ↔ y i = 0) := fun i =>
      ⟨fun hi => by_contra fun hn => h.weight_ne_zero_of_isSignFace hφ hx hy hfx hfy
          (he ▸ IsSignFace.refl _) hn hi,
        fun hi => by_contra fun hn => h.weight_ne_zero_of_isSignFace hφ hy hx hfy hfx
          (he ▸ IsSignFace.refl _) hn hi⟩
    obtain ⟨-, -, hx1, -⟩ := mem_tetrahedraSpace.1 hx
    obtain ⟨-, -, hy1, -⟩ := mem_tetrahedraSpace.1 hy
    funext j
    rcases j with (_ | i) | j
    · simp [signsAt, φs, weightForms, hx1.2, hy1.2]
    · simp only [signsAt, φs, Sum.elim_inl, weightForms, LinearMap.coe_toAffineMap,
        LinearMap.proj_apply]
      rcases (hx1.1 i).lt_or_eq with l | l
      · rw [sign_pos l, sign_pos ((hy1.1 i).lt_of_ne' fun e => l.ne' ((h01 i).2 e))]
      · rw [← l, (h01 i).1 l.symm]
    · exact congrFun he j
  have hcellY : ∀ x ∈ tetrahedraSpace d, P x ∈ frontier X →
      IsCellOf φ (tetrahedraSpace dY) (signsAt φ (L x)) := fun x hx hfx =>
    ⟨L x, by rw [h.frontierLinear_apply hx hfx]; exact edgeSet_subset _ (h.bijOn.mapsTo hfx), rfl⟩
  -- the points of the cells
  have hpick : ∀ σ, ∃ y : Fin (d.1 + 1) → ℝ, IsCellOf φs (tetrahedraSpace d) σ →
      y ∈ tetrahedraSpace d ∧ signsAt φs y = σ ∧
        (P y ∈ frontier X → L y = pt (signsAt φ (L y))) := by
    intro σ
    by_cases hfr : ∃ x ∈ tetrahedraSpace d, P x ∈ frontier X ∧ signsAt φs x = σ
    · obtain ⟨x, hx, hfx, hσ⟩ := hfr
      obtain ⟨-, hsig, -⟩ := hpt _ (hcellY x hx hfx)
      obtain ⟨y, hy, hfy, hLy, -⟩ := h.exists_frontierPreimage hφ hx hfx
        (z := pt (signsAt φ (L x))) (by rw [hsig]; exact IsSignFace.refl _)
      have he : signsAt φ (L y) = signsAt φ (L x) := by rw [hLy, hsig]
      exact ⟨y, fun _ => ⟨hy, (hsigns y hy x hx hfy hfx he).trans hσ,
        fun _ => hLy.trans (congrArg pt he.symm)⟩⟩
    · by_cases hσ : IsCellOf φs (tetrahedraSpace d) σ
      · obtain ⟨y, hy, hyσ⟩ := hσ
        exact ⟨y, fun _ => ⟨hy, hyσ, fun hfy => absurd ⟨y, hy, hfy, hyσ⟩ hfr⟩⟩
      · exact ⟨0, fun h => absurd h hσ⟩
  choose p hp using hpick
  obtain ⟨e, Rs, labs, he, he1, he2, hinj, himg, hvert, -, hchains, hsupport⟩ :=
    exists_signSubdivision (φ := φs) (k := Sum.inl) (p := p) h.isList hk
      fun σ hσ => ⟨(hp σ hσ).1, (hp σ hσ).2.1⟩
  let ν : Fin (e.1 + 1) → Fin (dR.1 + 1) := fun i =>
    lab (signsAt φ (L (Rs (Pi.single i 1))))
  refine ⟨e, Rs, ν, he, ?_, ?_, hinj, himg, fun w hw hfw => ?_⟩
  · simpa [Fintype.card_sum] using he1
  · simpa [Fintype.card_sum] using he2
  have hRsw : Rs w ∈ tetrahedraSpace d := himg.subset (mem_image_of_mem Rs hw)
  -- the vertices of a point of the frontier
  have hvertex : ∀ i, w i ≠ 0 → ∃ σ, labs σ = i ∧ IsCellOf φs (tetrahedraSpace d) σ ∧
      (∀ k, p σ k ≠ 0 → Rs w k ≠ 0) ∧ Rs (Pi.single i 1) = p σ ∧ P (p σ) ∈ frontier X := by
    intro i hi
    obtain ⟨σ, hσ, hlab, hface⟩ := hsupport w hw i hi
    obtain ⟨hps, hsig, -⟩ := hp σ hσ
    have hsupp : ∀ k, p σ k ≠ 0 → Rs w k ≠ 0 := fun k hne =>
      apply_ne_zero_of_isSignFace hk (v := p σ) (by rwa [hsig]) hne
    exact ⟨σ, hlab, hσ, hsupp, hlab ▸ hvert σ hσ, h.frontier_faces _ hRsw _ hps
      (fun k hk0 => by_contra fun hn => hsupp k hn hk0) hfw⟩
  refine ⟨fun v hv hsub => ?_, fun i hi => ?_, ?_⟩
  · refine h.frontier_faces _ hRsw _ (himg.subset (mem_image_of_mem Rs hv)) (fun k hk0 => ?_) hfw
    rw [pi_eq_sum_univ' v, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : w i = 0
    · rw [hsub i hi, zero_mul]
    · obtain ⟨σ, -, -, hsupp, hR, -⟩ := hvertex i hi
      rw [hR, not_not.1 fun hn => hsupp k hn hk0, mul_zero]
  · obtain ⟨σ, -, hσ, -, hR, hfr⟩ := hvertex i hi
    obtain ⟨hps, -, hLp⟩ := hp σ hσ
    rw [hR]
    refine ⟨hps, hfr, ?_⟩
    show R (Pi.single (lab (signsAt φ (L (Rs (Pi.single i 1))))) 1) = _
    rw [hR, (hpt _ (hcellY _ hps hfr)).2.2, ← hLp hfr]
    exact h.frontierLinear_apply hps hfr
  -- the labels of the images share a member
  obtain ⟨m, hm, hw1, hw0⟩ := mem_tetrahedraSpace.1 hw
  obtain ⟨c, hc, hch, hcm⟩ := hchains m hm
  set c' := c.filter fun σ => w (labs σ) ≠ 0
  have hc' : ∀ σ ∈ c', IsCellOf φs (tetrahedraSpace d) σ ∧ P (p σ) ∈ frontier X := by
    intro σ hσ
    obtain ⟨hσc, hwσ⟩ := Finset.mem_filter.1 hσ
    obtain ⟨σ', -, -, -, hR, hfr⟩ := hvertex _ hwσ
    rw [hvert σ (hc σ hσc)] at hR
    exact ⟨hc σ hσc, hR ▸ hfr⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hz
    simpa [hz] using hw1.2
  have hin : ∀ i, w i ≠ 0 → ∃ σ ∈ c', labs σ = i := fun i hi => by
    obtain ⟨σ, hσ, rfl⟩ := hcm i (by_contra fun hn => hi (hw0 i hn))
    exact ⟨σ, Finset.mem_filter.2 ⟨hσ, hi⟩, rfl⟩
  obtain ⟨σ₀, hσ₀, -⟩ := hin i₀ hi₀
  obtain ⟨mR, hmR, hlabmem⟩ := hchain (c'.image fun σ => signsAt φ (L (p σ)))
    ⟨_, Finset.mem_image_of_mem _ hσ₀⟩ (fun τ hτ => by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
      exact hcellY _ (hp σ (hc' σ hσ).1).1 (hc' σ hσ).2)
    (fun τ hτ τ' hτ' => by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hτ'
      have hs := (hp σ (hc' σ hσ).1).2.1
      have hs' := (hp σ' (hc' σ' hσ').1).2.1
      refine (hch σ (Finset.mem_filter.1 hσ).1 σ' (Finset.mem_filter.1 hσ').1).imp ?_ ?_ <;>
        intro hf j
      · have := hf (Sum.inr j)
        rw [← hs, ← hs'] at this
        exact this
      · have := hf (Sum.inr j)
        rw [← hs, ← hs'] at this
        exact this)
  have hνm : ∀ i, w i ≠ 0 → (ν i : ℕ) ∈ mR := fun i hi => by
    obtain ⟨σ, hσ, rfl⟩ := hin i hi
    show (lab (signsAt φ (L (Rs (Pi.single (labs σ) 1)))) : ℕ) ∈ mR
    rw [hvert σ (hc' σ hσ).1]
    exact hlabmem _ (Finset.mem_image_of_mem _ hσ)
  refine mem_tetrahedraSpace.2 ⟨mR, hmR, ⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw1.1 i)
      ((single_mem_stdSimplex ℝ (ν i)).1 k)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one]
    exact hw1.2
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : k = ν i => hk (e ▸ hνm i hi)), mul_zero]

end LowDimensionalTopology.Tower
