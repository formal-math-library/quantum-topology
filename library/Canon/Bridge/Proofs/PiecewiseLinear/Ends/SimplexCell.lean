/-
A tetrahedron is a piecewise-linear cell.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere

/-!
# Tetrahedra are cells

The four facets of a tetrahedron form a sphere and the tetrahedron is the cone over them from its
centroid.

## Main results

* `Canon.Ends.exists_isPLCell_convexHull`: the cell.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- A tetrahedron is a cell, every boundary point lying in a facet. -/
theorem exists_isPLCell_convexHull {t : Finset E}
    (hind : AffineIndependent ℝ ((↑) : t → E)) (hc : t.card = 4) :
    ∃ R, IsPLCell 2 (convexHull ℝ (t : Set E)) R ∧
      ∀ y ∈ R, ∃ e, e ⊆ t ∧ e.card = 3 ∧ y ∈ convexHull ℝ (e : Set E) := by
  classical
  let q : Fin 4 ≃ t := (t.equivFinOfCardEq hc).symm
  let g : Fin 4 → E := fun i ↦ q i
  have hg : AffineIndependent ℝ g := hind.comp_embedding q.toEmbedding
  let T : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 3
  have hadj : ∀ s ∈ T, ∀ u ∈ T, ∃ e ∈ edges T, e ⊆ s ∧ e ⊆ u := by decide
  have hstar : ∀ w : Fin 4, ∀ s ∈ T, w ∈ s → ∀ u ∈ T, w ∈ u →
      ∃ e ∈ edges T, w ∈ e ∧ e ⊆ s ∧ e ⊆ u := by decide
  have hS : IsSurface T := by
    refine ⟨by decide, by decide, fun w s hs hws u hu hwu ↦ ?_⟩
    obtain ⟨e, he, hwe, hes, heu⟩ := hstar w s hs hws u hu hwu
    exact .single ⟨hs, hu, e, he, hwe, hes, heu⟩
  have hconn : TriangleSurface.IsConnected T := ⟨by decide, fun s hs u hu ↦ by
    obtain ⟨e, he, hes, heu⟩ := hadj s hs u hu
    exact .single ⟨hs, hu, e, he, trivial, hes, heu⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere_of_realised (g := g) hS (by decide) hconn (by decide)
    (fun u _ ↦ hg.comp_embedding (Function.Embedding.subtype _)) fun s _ u _ ↦ by
      have hi := AffineIndependent.convexHull_inter (R := ℝ)
        (s := Finset.univ.image g) (hg.range.mono (by simp))
        (Finset.image_subset_image (Finset.subset_univ s))
        (Finset.image_subset_image (Finset.subset_univ u))
      simp only [← Finset.coe_image]
      rw [Finset.image_inter _ _ hg.injective]
      rw [Finset.coe_inter]
      exact hi.ge
  set R := ⋃ u ∈ T, convexHull ℝ (g '' (u : Set (Fin 4))) with hR
  have hfacet : ∀ y ∈ R, ∃ e, e ⊆ t ∧ e.card = 3 ∧ y ∈ convexHull ℝ (e : Set E) := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy
    refine ⟨u.image g, Finset.image_subset_iff.2 fun i _ ↦ (q i).2, ?_, by
      rwa [Finset.coe_image]⟩
    rw [Finset.card_image_of_injective _ hg.injective]
    exact (Finset.mem_powersetCard.1 hu).2
  refine ⟨R, ?_, hfacet⟩
  -- the barycentric functionals and the centroid
  have hl : ∀ w : E, ∃ l : E →ᴬ[ℝ] ℝ, ∀ z ∈ t, l z = if z = w then 1 else 0 :=
    fun w ↦ exists_affine_interpolation hind _
  choose l hl using hl
  have hval : ∀ (a : E → ℝ), ∑ z ∈ t, a z = 1 → ∀ w ∈ t, l w (∑ z ∈ t, a z • z) = a w := by
    intro a ha w hw
    have h := t.map_affineCombination id a ha (l w : E →ᵃ[ℝ] ℝ)
    rw [t.affineCombination_eq_linear_combination _ a ha,
      t.affineCombination_eq_linear_combination _ a ha] at h
    refine h.trans ?_
    rw [Finset.sum_eq_single w (fun z hz hzw ↦ by simp [hl w z hz, hzw]) (absurd hw)]
    simp [hl w w hw]
  set c : E := ∑ z ∈ t, (1 / 4 : ℝ) • z with hcdef
  have h14 : ∑ _z ∈ t, (1 / 4 : ℝ) = 1 := by simp [hc]
  have hlc : ∀ w ∈ t, l w c = 1 / 4 := fun w hw ↦ hval _ h14 w hw
  have hnonneg : ∀ y ∈ convexHull ℝ (t : Set E), ∀ w ∈ t, 0 ≤ l w y := by
    intro y hy w hw
    obtain ⟨a, ha0, ha1, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [hval a ha1 w hw]
    exact ha0 w hw
  have hzero : ∀ y ∈ R, y ∈ convexHull ℝ (t : Set E) ∧ ∃ w ∈ t, l w y = 0 := by
    intro y hy
    obtain ⟨e, het, hec, hye⟩ := hfacet y hy
    obtain ⟨a, -, ha1, hay⟩ := Finset.mem_convexHull'.1 hye
    obtain ⟨w, hw⟩ : (t \ e).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset het]; omega)
    refine ⟨convexHull_mono (Finset.coe_subset.2 het) hye, w, (Finset.mem_sdiff.1 hw).1, ?_⟩
    have h := hval (fun z ↦ if z ∈ e then a z else 0) ?_ w (Finset.mem_sdiff.1 hw).1
    · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 het, hay,
        if_neg (Finset.mem_sdiff.1 hw).2] at h
      exact h
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 het, ha1]
  have huniq : ∀ y ∈ R, ∀ z ∈ R, ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      c + a • (y - c) = c + b • (z - c) → y = z ∧ a = b := by
    intro y hy z hz a ha b hb he
    have key : ∀ {y z : E} {a b : ℝ}, y ∈ R → z ∈ R → 0 ≤ b →
        c + a • (y - c) = c + b • (z - c) → a ≤ b := by
      intro y z a b hy hz hb he
      obtain ⟨-, w, hw, h0⟩ := hzero y hy
      have hcalc : ∀ (x : E) (θ : ℝ), l w (c + θ • (x - c)) = 1 / 4 + θ * (l w x - 1 / 4) := by
        intro x θ
        rw [show c + θ • (x - c) = AffineMap.lineMap c x θ by
          rw [AffineMap.lineMap_apply_module', add_comm]]
        refine ((l w : E →ᵃ[ℝ] ℝ).apply_lineMap c x θ).trans ?_
        simp [AffineMap.lineMap_apply_module', hlc w hw, add_comm]
      have h := congrArg (l w) he
      rw [hcalc, hcalc, h0] at h
      nlinarith [hnonneg z (hzero z hz).1 w hw]
    obtain rfl := le_antisymm (key hy hz hb.1.le he) (key hz hy ha.1.le he.symm)
    exact ⟨sub_left_injective (smul_right_injective E ha.1.ne' (add_left_cancel he)), rfl⟩
  have hcone : coneOver c R = convexHull ℝ (t : Set E) := by
    have hcmem : c ∈ convexHull ℝ (t : Set E) :=
      Finset.mem_convexHull'.2 ⟨_, fun _ _ ↦ by norm_num, h14, rfl⟩
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨⟨y, θ⟩, ⟨hy, hθ⟩, rfl⟩
      exact (convex_convexHull ℝ _).add_smul_sub_mem hcmem (hzero y hy).1 hθ
    · obtain ⟨a, ha0, ha1, rfl⟩ := Finset.mem_convexHull'.1 hy
      obtain ⟨w₀, hw₀, hmin⟩ := t.exists_min_image a (Finset.card_pos.1 (by omega))
      have hsum := Finset.sum_le_sum hmin
      rw [ha1, Finset.sum_const, nsmul_eq_mul, hc] at hsum
      have herase : ∀ b : E → ℝ, (∀ z ∈ t, 0 ≤ b z) → ∑ z ∈ t, b z = 1 → b w₀ = 0 →
          ∑ z ∈ t, b z • z ∈ R := by
        intro b hb0 hb1 hbw
        obtain ⟨i, hi⟩ : ∃ i, g i = w₀ := ⟨q.symm ⟨w₀, hw₀⟩, by simp [g]⟩
        refine mem_iUnion₂.2 ⟨Finset.univ.erase i, Finset.mem_powersetCard.2
          ⟨Finset.subset_univ _, by simp⟩, ?_⟩
        have himage : g '' ↑(Finset.univ.erase i) = ↑(t.erase w₀) := by
          ext x
          simp only [Finset.coe_erase, Finset.coe_univ, mem_image, mem_sdiff, mem_univ,
            mem_singleton_iff, true_and, Finset.mem_coe]
          refine ⟨?_, fun hx ↦ ⟨q.symm ⟨x, hx.1⟩, fun h ↦ hx.2 ?_, by simp [g]⟩⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨(q j).2, fun h ↦ hj (hg.injective (h.trans hi.symm))⟩
          · rw [← hi, ← h]; simp [g]
        rw [himage, ← Finset.add_sum_erase _ _ hw₀, hbw, zero_smul, zero_add]
        refine Finset.mem_convexHull'.2 ⟨b, fun z hz ↦ hb0 z (Finset.mem_of_mem_erase hz), ?_, rfl⟩
        rw [← Finset.add_sum_erase _ _ hw₀, hbw, zero_add] at hb1
        exact hb1
      rcases (show a w₀ ≤ 1 / 4 by push_cast at hsum; linarith).eq_or_lt with h4 | hlt
      · have hall : ∀ z ∈ t, a z = 1 / 4 := fun z hz ↦ by
          refine ((Finset.sum_eq_sum_iff_of_le (f := fun _ ↦ (1 / 4 : ℝ)) fun z hz ↦ ?_).1
            (h14.trans ha1.symm) z hz).symm
          rw [← h4]
          exact hmin z hz
        rw [show ∑ z ∈ t, a z • z = c from Finset.sum_congr rfl fun z hz ↦ by rw [hall z hz]]
        obtain ⟨x, hx⟩ : (plSphere 2).Nonempty := ⟨fun _ ↦ 1, fun _ ↦ by simp, 0, by simp⟩
        exact ⟨(ψ x, 0), ⟨hψ.bijOn.mapsTo hx, le_rfl, zero_le_one⟩, by simp⟩
      · set θ := 1 - 4 * a w₀ with hθdef
        have hθ : 0 < θ := by linarith
        set b : E → ℝ := fun z ↦ θ⁻¹ * (a z - a w₀) with hb
        have hb1 : ∑ z ∈ t, b z = 1 := by
          simp only [hb, ← Finset.mul_sum, Finset.sum_sub_distrib, ha1, Finset.sum_const,
            nsmul_eq_mul, hc]
          push_cast
          rw [← hθdef, inv_mul_cancel₀ hθ.ne']
        refine ⟨(∑ z ∈ t, b z • z, θ), ⟨herase b (fun z hz ↦
          mul_nonneg (inv_nonneg.2 hθ.le) (sub_nonneg.2 (hmin z hz))) hb1 (by simp [hb]),
          hθ.le, by linarith [ha0 w₀ hw₀]⟩, ?_⟩
        show c + θ • (∑ z ∈ t, b z • z - c) = _
        simp only [hcdef, Finset.smul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, smul_smul, ← sub_smul, ← add_smul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        congr 1
        simp only [hb]
        field_simp
        rw [hθdef]
        ring
  rw [← hcone]
  exact isPLCell_coneOver hψ c huniq

end Canon.Ends
