/-
The conormals of a knot depend on its image alone; the Reeb chords on a binormal segment.
-/
import Canon.Knot.ConormalTorus
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Conormals and the image of a knot

The conormal of a knot consists of the covectors that vanish on its tangent lines.  It is defined
by a parametrisation, and two knots with the same points have the same tangent lines.

## Main results

* `Checks.ConormalImage.unitConormalTorus_eq`: for knots of the three-sphere.
* `Checks.ConormalImage.unitConormal_eq`, `Checks.ConormalImage.conormalCone_eq`: for knots of
  three-space.
* `Checks.ConormalImage.encard_chords`: a segment normal to a knot at both ends carries two Reeb
  chords, one in each direction.
-/

open Set Metric Knot
open scoped Manifold ContDiff RealInnerProductSpace

namespace Checks.ConormalImage

/-- A vector orthogonal to a curve `γ'` at a point is orthogonal there to every closed curve `γ`
without double points that contains `γ'`. -/
theorem exists_inner_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ γ' : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hderiv : ∀ t, deriv γ t ≠ 0) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hγ' : ContDiff ℝ ∞ γ') (hrange : range γ' ⊆ range γ) {s : ℝ} (hs : deriv γ' s ≠ 0) {p : E}
    (hp : ⟪p, deriv γ' s⟫ = 0) : ∃ t, γ t = γ' s ∧ ⟪p, deriv γ t⟫ = 0 := by
  obtain ⟨t, c, ht, hc, hd⟩ :=
    Link.exists_ne_zero_smul_deriv_of_range_subset hγ hper hderiv hinj hγ' hrange hs
  rw [hd, real_inner_smul_right] at hp
  exact ⟨t, ht.symm, (mul_eq_zero.1 hp).resolve_left hc⟩

section Sphere

variable (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- A knot of the sphere inside another one has its conormal torus inside that of the other. -/
theorem unitConormalTorus_subset (h : range (K' 0) ⊆ range (K 0)) :
    unitConormalTorus K' ⊆ unitConormalTorus K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℝ),
      deriv (fun s => (L 0 s : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := fun L t =>
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((L.contMDiff 0).mdifferentiable (by simp) t) (L.mfderiv_ne_zero 0 t)
  rintro ⟨q, p⟩ ⟨s, rfl, hp, ho, hs⟩
  obtain ⟨t, ht, hpt⟩ := exists_inner_deriv_eq_zero (K.contDiff_coe_sphere 0)
    (fun t => congrArg Subtype.val (K.periodic 0 t)) (hd K)
    (fun _ _ h => (K.injective (Subtype.ext h)).2) (K'.contDiff_coe_sphere 0)
    (by rintro - ⟨s, rfl⟩; obtain ⟨t, ht⟩ := h ⟨s, rfl⟩; exact ⟨t, congrArg Subtype.val ht⟩)
    (hd K' s) hs
  exact ⟨t, ht.symm, hp, ho, hpt⟩

/-- **The conormal torus of a knot of the sphere depends on its points alone.** -/
theorem unitConormalTorus_eq (h : K.carrier = K'.carrier) :
    unitConormalTorus K = unitConormalTorus K' := by
  have h' : range (K 0) = range (K' 0) := by
    rwa [K.carrier_eq_range, K'.carrier_eq_range] at h
  exact (unitConormalTorus_subset K' K h'.le).antisymm (unitConormalTorus_subset K K' h'.ge)

end Sphere

section Space

open KnotContact

variable (K K' : SpaceKnot)

/-- The covectors that vanish on the tangent lines of a knot vanish on those of every knot that
contains it. -/
theorem exists_inner_deriv_eq_zero_space (h : range (K' 0) ⊆ range (K 0)) {s : ℝ} {p : Space}
    (hp : ⟪p, deriv (K' 0) s⟫ = 0) : ∃ t, K 0 t = K' 0 s ∧ ⟪p, deriv (K 0) t⟫ = 0 :=
  exists_inner_deriv_eq_zero (K.contDiff 0) (K.periodic 0) (K.deriv_ne_zero 0)
    (fun _ _ h => (K.injective h).2) (K'.contDiff 0) h (K'.deriv_ne_zero 0 s) hp

/-- **The unit conormal lift of a knot depends on its points alone.** -/
theorem unitConormal_eq (h : K.carrier = K'.carrier) : unitConormal K = unitConormal K' := by
  have h' : range (K 0) = range (K' 0) := by
    rwa [K.carrier_eq_range, K'.carrier_eq_range] at h
  have key : ∀ {L L' : SpaceKnot}, range (L' 0) ⊆ range (L 0) →
      unitConormal L' ⊆ unitConormal L := by
    rintro L L' hL ⟨q, p⟩ ⟨s, rfl, hp, hs⟩
    obtain ⟨t, ht, hpt⟩ := exists_inner_deriv_eq_zero_space L L' hL hs
    exact ⟨t, ht, hp, hpt⟩
  exact (key h'.le).antisymm (key h'.ge)

/-- **The cone over it depends on the points alone.** -/
theorem conormalCone_eq (h : K.carrier = K'.carrier) : conormalCone K = conormalCone K' := by
  have h' : range (K 0) = range (K' 0) := by
    rwa [K.carrier_eq_range, K'.carrier_eq_range] at h
  have key : ∀ {L L' : SpaceKnot}, range (L' 0) ⊆ range (L 0) →
      conormalCone L' ⊆ conormalCone L := by
    rintro L L' hL ⟨q, p⟩ ⟨h0, s, rfl, hs⟩
    obtain ⟨t, ht, hpt⟩ := exists_inner_deriv_eq_zero_space L L' hL hs
    exact ⟨h0, t, ht, hpt⟩
  exact (key h'.le).antisymm (key h'.ge)

variable {K}

/-- The direction and the length of a chord are those of its segment. -/
theorem length_smul_start (c : ReebChord K) : c.length • c.start.2 = c.finish.1 - c.start.1 := by
  simp [ReebChord.finish, reebFlow]

/-- A chord is determined by its two ends. -/
theorem chord_eq {c c' : ReebChord K} (hs : c.start.1 = c'.start.1)
    (hf : c.finish.1 = c'.finish.1) : c = c' := by
  have h : c.length • c.start.2 = c'.length • c'.start.2 := by
    rw [length_smul_start, length_smul_start, hs, hf]
  obtain ⟨-, -, hn, -⟩ := c.start_mem
  obtain ⟨-, -, hn', -⟩ := c'.start_mem
  have hl : c.length = c'.length := by
    simpa [norm_smul, hn, hn', abs_of_pos c.length_pos, abs_of_pos c'.length_pos] using
      congrArg norm h
  rw [hl] at h
  exact ReebChord.ext (Prod.ext hs (smul_right_injective _ c'.length_pos.ne' h)) hl

/-- A segment normal to the knot at both ends is a chord from either end. -/
theorem exists_chord {s t : ℝ} (hne : K 0 s ≠ K 0 t) (hs : ⟪K 0 t - K 0 s, deriv (K 0) s⟫ = 0)
    (ht : ⟪K 0 t - K 0 s, deriv (K 0) t⟫ = 0) :
    ∃ c : ReebChord K, c.start.1 = K 0 s ∧ c.finish.1 = K 0 t := by
  have h0 : ‖K 0 t - K 0 s‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.symm)
  have hf : K 0 s + ‖K 0 t - K 0 s‖ • ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s) = K 0 t := by
    rw [smul_inv_smul₀ h0, add_sub_cancel]
  have hn : ‖‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  exact ⟨⟨(K 0 s, ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)), ‖K 0 t - K 0 s‖, by positivity,
    ⟨s, rfl, hn, by rw [real_inner_smul_left, hs, mul_zero]⟩,
    ⟨t, hf.symm, hn, by rw [reebFlow, real_inner_smul_left, ht, mul_zero]⟩⟩, rfl, hf⟩

/-- **A segment normal to the knot at both ends gives two chords**, one in each direction. -/
theorem encard_chords {s t : ℝ} (hne : K 0 s ≠ K 0 t)
    (hs : ⟪K 0 t - K 0 s, deriv (K 0) s⟫ = 0) (ht : ⟪K 0 t - K 0 s, deriv (K 0) t⟫ = 0) :
    {c : ReebChord K | ({c.start.1, c.finish.1} : Set Space) = {K 0 s, K 0 t}}.encard = 2 := by
  obtain ⟨c, hcs, hcf⟩ := exists_chord hne hs ht
  obtain ⟨d, hds, hdf⟩ := exists_chord hne.symm (by rw [← neg_sub, inner_neg_left, ht, neg_zero])
    (by rw [← neg_sub, inner_neg_left, hs, neg_zero])
  refine Set.encard_eq_two.2 ⟨c, d, fun h => hne (by rw [← hcs, h, hds]), ?_⟩
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.pair_eq_pair_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (chord_eq (h1.trans hcs.symm) (h2.trans hcf.symm))
    · exact Or.inr (chord_eq (h1.trans hds.symm) (h2.trans hdf.symm))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨hcs, hcf⟩
    · exact Or.inr ⟨hds, hdf⟩

end Space

end Checks.ConormalImage
