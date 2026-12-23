/-
The part of a block around its face as a cell, and the rim as a copy of the upper link.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.InteriorChart
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Sides
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexCones

/-!
# The part around a face

When the base of the cell dual to a face `σ` is a sphere, the part of the block of `σ` around it
is a cell, the cone from the centre on the rim.  Leaving out the centre carries the cell that the
rim shares with the block of a larger face `τ` onto the dual cell of the centre of `τ` in the
upper link of `σ`.

## Main results

* `HandleCalculus.isPLCell_upChains`, `HandleCalculus.image_upRim`: the cell and its rim.
* `HandleCalculus.image_eraseMap_upStar`: the shared cells.
* `HandleCalculus.singleton_mem_upperLink`, `HandleCalculus.nonempty_upperLink_upperLink`,
  `HandleCalculus.eq_of_pair_mem_upperLink`: the centres in the upper link.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet space_restrict restrict)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {σ τ ρ : Finset E}

/-- The faces of an upper link are faces of the derived subdivision. -/
theorem upperLink_faces_subset : (upperLink K c hc σ).faces ⊆ (derived K c hc).faces :=
  fun x hx ↦ by
    obtain ⟨C, hC, hne, -, rfl⟩ := mem_upperLink.1 hx
    exact mem_derived.2 ⟨C, hC, hne, rfl⟩

/-- The centres are centres for an upper link. -/
theorem isCentreMap_upperLink (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsCentreMap (upperLink K c hc σ) c₁ :=
  fun r hr ↦ hc₁ r (upperLink_faces_subset hr)

/-- The centre of a larger face is a vertex of the upper link. -/
theorem singleton_mem_upperLink (hτ : τ ∈ K.faces) (hστ : σ ⊂ τ) :
    ({c τ} : Finset E) ∈ (upperLink K c hc σ).faces :=
  mem_upperLink.2 ⟨{τ}, ⟨by simp [hτ], by simp⟩, Finset.singleton_nonempty τ, by simpa using hστ,
    by simp⟩

/-- The centres of different faces of one size are not adjacent in the upper link. -/
theorem eq_of_pair_mem_upperLink (hτ : τ ∈ K.faces) (hρ : ρ ∈ K.faces)
    (hcard : τ.card = ρ.card) (h : ({c τ, c ρ} : Finset E) ∈ (upperLink K c hc σ).faces) :
    c τ = c ρ := by
  obtain ⟨C, hC, -, -, hCe⟩ := mem_upperLink.1 h
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 (hCe.symm ▸ Finset.mem_insert_self (c τ) {c ρ})
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1
    (hCe.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (c ρ)))
  obtain rfl := hc.injOn (hC.1 a ha) hτ hae
  obtain rfl := hc.injOn (hC.1 b hb) hρ hbe
  rcases hC.2 a ha b hb with h | h
  · rw [Finset.eq_of_subset_of_card_le h hcard.ge]
  · rw [Finset.eq_of_subset_of_card_le h hcard.le]

/-- The centre of a face inside a larger one has a base in the upper link. -/
theorem nonempty_upperLink_upperLink (hc₁ : IsCentreMap (derived K c hc) c₁) (hστ : σ ⊂ τ)
    (hτ : τ ∈ K.faces) (hρ : ρ ∈ K.faces) (hτρ : τ ⊂ ρ) :
    (upperLink (upperLink K c hc σ) c₁ (isCentreMap_upperLink hc₁) {c τ}).space.Nonempty := by
  have hmem : ({c τ, c ρ} : Finset E) ∈ (upperLink K c hc σ).faces := by
    refine mem_upperLink.2 ⟨{τ, ρ}, ⟨by simp [hτ, hρ], fun a ha b hb ↦ ?_⟩,
      Finset.insert_nonempty _ _, ?_, by simp⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hτρ.subset]
    · simp [hστ, hστ.trans hτρ]
  refine ⟨c₁ {c τ, c ρ}, ?_⟩
  rw [space_upperLink]
  refine mem_iUnion₂.2 ⟨{{c τ, c ρ}}, ⟨⟨by simp [hmem], by simp⟩, ?_⟩, by simp⟩
  rw [Finset.coe_singleton, singleton_subset_iff]
  refine Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h ↦ ?_⟩
  have hcρ : c ρ ∈ ({c τ} : Finset E) := h ▸ by simp
  exact hτρ.ne (hc.injOn hρ hτ (Finset.mem_singleton.1 hcρ)).symm

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite) (hσ : σ ∈ K.faces)
  (hc₁ : IsCentreMap (derived K c hc) c₁)
include hK hσ hc₁

/-- **The shared cells.** -/
theorem image_eraseMap_upStar (hτ : τ ∈ K.faces) (hστ : σ ⊂ τ) :
    eraseMap σ hc₁ '' chainSet (derived K c hc) c₁ {b ∈ upChains K c σ | c τ ∈ b} =
      dualCell (upperLink K c hc σ) c₁ {c τ} := by
  have hne : c τ ≠ c σ := fun h ↦ hστ.ne (hc.injOn hτ hσ h).symm
  have h := isPiecewiseAffineBijOn_eraseMap (σ := σ) hK hc₁
    (R := (upperLink K c hc σ).faces ∩ {r | ({c τ} : Finset E) ⊆ r})
    (fun r hr ↦ (upperLink K c hc σ).nonempty_of_mem_faces hr.1) fun r hr _ ↦ ?_
  · rw [dualCell_eq_chainSet, chainSet_subcomplex upperLink_faces_subset, ← h.bijOn.image_eq,
      chainSet_congr fun r hr ↦ ?_]
    simp only [mem_ofPred_eq, mem_inter_iff, Finset.singleton_subset_iff, Finset.mem_erase]
    refine ⟨fun ⟨⟨hσr, hup⟩, hτr⟩ ↦ ⟨hσr, ?_, hne, hτr⟩, fun ⟨hσr, hr', _, hτr⟩ ↦
      ⟨⟨hσr, fun ρ hρ hρr ↦ ?_⟩, hτr⟩⟩
    · obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hr
      refine mem_upperLink.2 ⟨C.erase σ, hC.mono (Finset.erase_subset σ C), ?_, fun a ha ↦ ?_, ?_⟩
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 hτr
        exact ⟨a, Finset.mem_erase.2 ⟨fun h ↦ hne (h ▸ hae.symm), ha⟩⟩
      · obtain ⟨hne', ha'⟩ := Finset.mem_erase.1 ha
        exact (hup a (hC.1 a ha') (Finset.mem_image_of_mem c ha')).ssubset_of_ne (Ne.symm hne')
      · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 hσr
        obtain rfl := hc.injOn (hC.1 q hq) hσ hqe
        ext z
        simp only [Finset.mem_image, Finset.mem_erase]
        exact ⟨fun ⟨a, ⟨hne', ha⟩, hz⟩ ↦
            ⟨fun he ↦ hne' (hc.injOn (hC.1 a ha) hσ (hz.trans he)), a, ha, hz⟩,
          fun ⟨hz', a, ha, hz⟩ ↦ ⟨a, ⟨fun he ↦ hz' (he ▸ hz.symm), ha⟩, hz⟩⟩
    · obtain ⟨C, hC, -, hlt, hCe⟩ := mem_upperLink.1 hr'
      rcases eq_or_ne (c ρ) (c σ) with he | he
      · rw [hc.injOn hρ hσ he]
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.1
          (hCe.symm ▸ Finset.mem_erase.2 ⟨he, hρr⟩ : c ρ ∈ C.image c)
        obtain rfl := hc.injOn (hC.1 a ha) hρ hae
        exact (hlt a ha).subset
  · obtain ⟨C, hC, hCne, hlt, hCe⟩ := mem_upperLink.1 hr.1
    refine ⟨fun h' ↦ ?_, mem_derived.2 ⟨insert σ C,
      ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hσ, hC.1⟩, fun a ha b hb ↦ ?_⟩,
      Finset.insert_nonempty _ _, by rw [Finset.image_insert, hCe]⟩⟩
    · rw [← hCe] at h'
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h'
      exact (hlt a ha).ne (hc.injOn (hC.1 a ha) hσ hae).symm
    · rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact .inl (ha'.trans hb'.symm).le
      · exact .inl (ha' ▸ (hlt b hb').subset)
      · exact .inr (hb' ▸ (hlt a ha').subset)
      · exact hC.2 a ha' b hb'

/-- The part around is the cone from the centre on the rim, and a sphere chart of the upper link
gives one onto the cube, linear on the radii. -/
theorem exists_chart_upChains {m : ℕ} {q : E → Fin (m + 1) → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc σ).space (Metric.sphere 0 1)) :
    ∃ Q : E → Fin (m + 1) → ℝ,
      IsPiecewiseAffineBijOn Q (chainSet (derived K c hc) c₁ (upChains K c σ)) (plBall (m + 1)) ∧
      chainSet (derived K c hc) c₁ (upChains K c σ) =
        coneOver (c σ) (chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) ∧
      ∀ y ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}), ∀ t ∈ Icc (0 : ℝ) 1,
        Q (c σ + t • (y - c σ)) = t • q (eraseMap σ hc₁ y) := by
  have hp : ({c σ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  have hS : ∀ r ∈ upChains K c σ, ({c σ} : Finset E) ⊆ r := fun r hr ↦
    Finset.singleton_subset_iff.2 hr.1
  have hsph : (univ ∩ Metric.sphere (0 : Fin (m + 1) → ℝ) 1).Nonempty :=
    inter_sphere_nonempty (.inl rfl)
  have hR := hq.comp (isPiecewiseAffineBijOn_eraseMap_upRim hσ hK hc₁)
  obtain ⟨y₀, hy₀, -⟩ := hR.bijOn.surjOn hsph.choose_spec.2
  have hcone := chainSet_eq_coneOver (c := c₁) hp (singleton_mem_upChains hc hσ) hS ⟨y₀, hy₀⟩
  have hrad := isRadialBase_chainSet hc₁ hp hS
  rw [hc₁.apply_singleton hp] at hcone hrad
  have hsp : (restrict (derived (derived K c hc) c₁ hc₁)
      (c₁ '' {r ∈ (derived K c hc).faces | r ∈ upChains K c σ \ {{c σ}}})).space =
      chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) := by
    rw [space_restrict, ← chainSet_eq_fullSet_derived hc₁]
  rw [← hsp] at hR hrad
  obtain ⟨Q, hQ, hval⟩ := exists_bijOn_coneOver
    ((finite_derived (finite_derived hK)).subset fun s (hs : s ∈ (restrict (derived
      (derived K c hc) c₁ hc₁) _).faces) ↦ hs.1) hrad
    (isRadialBase_of_subset_sphere subset_rfl) hR
  rw [hsp, ← hcone, ← univ_inter (Metric.sphere (0 : Fin (m + 1) → ℝ) 1),
    coneOver_inter_sphere (R := univ) (fun _ _ _ _ ↦ mem_univ _) hsph, univ_inter,
    ← plBall_eq_closedBall] at hQ
  refine ⟨Q, hQ, hcone, fun y hy t ht ↦ ?_⟩
  simpa using hval y (hsp.symm ▸ hy) t ht

/-- **The cell around a face.** -/
theorem isPLCell_upChains {m : ℕ} {q : E → Fin (m + 1) → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc σ).space (Metric.sphere 0 1)) :
    IsPLCell m (chainSet (derived K c hc) c₁ (upChains K c σ))
      (chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) := by
  obtain ⟨Q, hQ, -, hval⟩ := exists_chart_upChains hK hσ hc₁ hq
  have hR := hq.comp (isPiecewiseAffineBijOn_eraseMap_upRim hσ hK hc₁)
  have hsub : chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) ⊆
      chainSet (derived K c hc) c₁ (upChains K c σ) := chainSet_mono sdiff_subset
  obtain ⟨P, hP, hPs⟩ : IsCompactPolyhedron (chainSet (derived K c hc) c₁ (upChains K c σ)) :=
    ⟨restrict (derived (derived K c hc) c₁ hc₁) _, (finite_derived (finite_derived hK)).subset
      fun s hs ↦ hs.1, space_restrict.trans (chainSet_eq_fullSet_derived hc₁).symm⟩
  rw [← hPs] at hQ
  obtain ⟨k, hk, hkinv⟩ := exists_symm_space hP hQ
  rw [hPs] at hk hkinv
  refine ⟨k, hk, ?_⟩
  rw [show plSphere m = Q '' chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) from ?_]
  · exact (hkinv.1.mono hsub).image_image
  · rw [plSphere_eq_sphere, ← hR.bijOn.image_eq]
    exact image_congr fun y hy ↦ by simpa using (hval y hy 1 (by simp)).symm

/-- **Bijections of the parts around keep the rims.** -/
theorem image_upRim {m : ℕ} {q : E → Fin (m + 1) → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc σ).space (Metric.sphere 0 1))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
    {K' : SimplicialComplex ℝ F} {c' c₁' : Finset F → F} {hc' : IsCentreMap K' c'}
    (hK' : K'.faces.Finite) {σ' : Finset F} (hσ' : σ' ∈ K'.faces)
    (hc₁' : IsCentreMap (derived K' c' hc') c₁') {q' : F → Fin (m + 1) → ℝ}
    (hq' : IsPiecewiseAffineBijOn q' (upperLink K' c' hc' σ').space (Metric.sphere 0 1))
    {φ : E → F} (hφ : IsPiecewiseAffineBijOn φ (chainSet (derived K c hc) c₁ (upChains K c σ))
      (chainSet (derived K' c' hc') c₁' (upChains K' c' σ'))) :
    φ '' chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) =
      chainSet (derived K' c' hc') c₁' (upChains K' c' σ' \ {{c' σ'}}) :=
  ((isPLCell_upChains hK hσ hc₁ hq).image hφ).plBoundary_eq.symm.trans
    (isPLCell_upChains hK' hσ' hc₁' hq').plBoundary_eq

end HandleCalculus
