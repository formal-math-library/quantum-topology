/-
Homeomorphisms of the model disc which translate the holes, and parametrisations composed with
them.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Model
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# The group of homeomorphisms of the model

The homeomorphisms of the plane which fix the outside of the model disc and translate its holes
onto holes form a group.  They preserve orientation, the model, its interior, its circles and
their lowest points, so a parametrisation composed with one is again a parametrisation.  The half
twists of neighbouring holes and the twists of the holes belong to the group.

## Main results

* `BordismPresentation.GenusZero.IsModelHomeo.one`, `.mul`, `.inv`.
* `BordismPresentation.GenusZero.isModelHomeo_adjacentTwist`, `isModelHomeo_holeTwist`,
  `isModelHomeo_of_mem_closure`.
* `BordismPresentation.GenusZero.IsParam.comp_modelHomeo`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface Filter

noncomputable section

namespace BordismPresentation.GenusZero

variable {k : ℕ} {g g' : ℂ ≃ₜ ℂ}

/-- A homeomorphism of the plane which is the identity near one point preserves orientation at
every point. -/
theorem isOrientationPreservingAt_of_eventuallyEq_id (g : ℂ ≃ₜ ℂ) {p : ℂ}
    (hp : ∀ᶠ z in 𝓝 p, g z = z) (x : ℂ) : IsOrientationPreservingAt g x := by
  have hloc : IsLocallyConstant fun y => Complex.localSign g y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
      Complex.eventually_localSign_eq isOpen_univ g.continuous.continuousOn g.injective.injOn
        (mem_univ y)
  have h1 : IsOrientationPreservingAt g p :=
    (isOrientationPreservingAt_id p).congr (hp.mono fun z hz => hz.symm)
  have h2 : Complex.localSign g x = Complex.localSign g p := hloc.apply_eq_of_preconnectedSpace x p
  by_contra hx
  norm_num [Complex.localSign, h1, hx] at h2

/-! ### Membership in the model -/

/-- The open model: inside the outer circle and outside the closed holes. -/
theorem mem_modelRegion {z : ℂ} :
    z ∈ modelRegion k ↔ ‖z‖ < nodeRadius k ∧ ∀ i < k, 1 / 2 < ‖z - holeCentre k i‖ := by
  simp [modelRegion, Planar.openHoledDisc, mem_holeCentres, dist_eq_norm]

/-- The closed model: inside the outer circle and outside the open holes. -/
theorem mem_modelDisc {z : ℂ} :
    z ∈ modelDisc k ↔ ‖z‖ ≤ nodeRadius k ∧ ∀ i < k, 1 / 2 ≤ ‖z - holeCentre k i‖ := by
  simp [modelDisc, Planar.holedDisc, mem_holeCentres, dist_eq_norm]

/-- The open model lies in the closed one. -/
theorem modelRegion_subset_modelDisc : modelRegion k ⊆ modelDisc k := fun _ hz =>
  mem_modelDisc.2 ⟨(mem_modelRegion.1 hz).1.le, fun i hi => ((mem_modelRegion.1 hz).2 i hi).le⟩

/-- The open model is open. -/
theorem isOpen_modelRegion : IsOpen (modelRegion k) :=
  isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)

/-- The model is compact. -/
theorem isCompact_modelDisc : IsCompact (modelDisc k) :=
  (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)

/-- The midpoint of two neighbouring holes. -/
theorem nodeCentre_two (k i : ℕ) : nodeCentre k i 2 = holeCentre k i + 1 := by
  simp only [nodeCentre, holeCentre]
  push_cast
  ring

/-- The next hole is two to the right. -/
theorem holeCentre_succ (k i : ℕ) : holeCentre k (i + 1) = holeCentre k i + 2 := by
  simp only [holeCentre]
  push_cast
  ring

/-- The closed holes lie inside the outer circle. -/
theorem norm_lt_nodeRadius_of_mem_hole {i : ℕ} (hi : i < k) (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z - holeCentre k i‖ ≤ 1 / 2) : ‖z‖ < nodeRadius k := by
  have h1 := norm_holeCentre_le hi
  have h2 := norm_le_norm_add_norm_sub (holeCentre k i) z
  rw [norm_sub_rev] at h2
  have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  simp only [nodeRadius]
  linarith

/-! ### The group -/

/-- The identity translates the holes onto themselves. -/
theorem IsModelHomeo.one : IsModelHomeo k (1 : ℂ ≃ₜ ℂ) :=
  ⟨fun _ _ => rfl, 1, fun i z _ => by simp⟩

/-- Composites of homeomorphisms of the model. -/
theorem IsModelHomeo.mul (hg : IsModelHomeo k g) (hg' : IsModelHomeo k g') :
    IsModelHomeo k (g * g') := by
  obtain ⟨π, hπ⟩ := hg.translate
  obtain ⟨π', hπ'⟩ := hg'.translate
  refine ⟨fun z hz => ?_, π * π', fun i z hz => ?_⟩
  · show g (g' z) = z
    rw [hg'.fixed z hz, hg.fixed z hz]
  · have h1 := hπ' i z hz
    show g (g' z) = _
    rw [h1,
      hπ (π' i) _ (by rw [← h1, h1, show z + (holeCentre k (π' i) - holeCentre k i) -
        holeCentre k (π' i) = z - holeCentre k i by ring]; exact hz)]
    rw [Equiv.Perm.mul_apply]
    ring

/-- Inverses of homeomorphisms of the model. -/
theorem IsModelHomeo.inv (hg : IsModelHomeo k g) : IsModelHomeo k g⁻¹ := by
  obtain ⟨π, hπ⟩ := hg.translate
  refine ⟨fun z hz => ?_, π⁻¹, fun i z hz => ?_⟩
  · exact g.injective (((g.apply_symm_apply z).trans (hg.fixed z hz).symm))
  · refine g.injective ((g.apply_symm_apply z).trans ?_)
    have e : holeCentre k (π (π⁻¹ i)) = holeCentre k i := by simp
    rw [hπ (π⁻¹ i) _ (by
      rw [show z + (holeCentre k (π⁻¹ i : Fin k) - holeCentre k i) -
        holeCentre k (π⁻¹ i : Fin k) = z - holeCentre k i by ring]
      exact hz), e]
    ring

/-- A closed hole goes onto a closed hole, circle onto circle. -/
theorem IsModelHomeo.exists_norm_eq (hg : IsModelHomeo k g) {i : ℕ} (hi : i < k) :
    ∃ j < k, ∀ z, ‖z - holeCentre k i‖ ≤ 1 / 2 →
      g z - holeCentre k j = z - holeCentre k i := by
  obtain ⟨π, hπ⟩ := hg.translate
  exact ⟨π ⟨i, hi⟩, (π ⟨i, hi⟩).2, fun z hz => by rw [hπ ⟨i, hi⟩ z hz]; ring⟩

/-- A homeomorphism of the model keeps its interior. -/
theorem IsModelHomeo.mem_modelRegion_iff (hg : IsModelHomeo k g) (z : ℂ) :
    g z ∈ modelRegion k ↔ z ∈ modelRegion k := by
  have key : ∀ {g : ℂ ≃ₜ ℂ}, IsModelHomeo k g → ∀ z, g z ∈ modelRegion k →
      z ∈ modelRegion k := by
    intro g hg z hz
    rw [mem_modelRegion] at hz ⊢
    refine ⟨lt_of_not_ge fun h => ?_, fun i hi => lt_of_not_ge fun h => ?_⟩
    · rw [hg.fixed z h] at hz
      exact absurd hz.1 (not_lt.2 h)
    · obtain ⟨j, hj, hjz⟩ := hg.exists_norm_eq hi
      have := hz.2 j hj
      rw [hjz z h] at this
      exact absurd this (not_lt.2 h)
  refine ⟨key hg z, fun hz => key hg.inv (g z) ?_⟩
  show g.symm (g z) ∈ _
  rwa [g.symm_apply_apply]

/-- A homeomorphism of the model keeps the model. -/
theorem IsModelHomeo.mem_modelDisc_iff (hg : IsModelHomeo k g) (z : ℂ) :
    g z ∈ modelDisc k ↔ z ∈ modelDisc k := by
  have key : ∀ {g : ℂ ≃ₜ ℂ}, IsModelHomeo k g → ∀ z, g z ∈ modelDisc k →
      z ∈ modelDisc k := by
    intro g hg z hz
    rw [mem_modelDisc] at hz ⊢
    refine ⟨le_of_not_gt fun h => ?_, fun i hi => le_of_not_gt fun h => ?_⟩
    · rw [hg.fixed z h.le] at hz
      exact absurd hz.1 (not_le.2 h)
    · obtain ⟨j, hj, hjz⟩ := hg.exists_norm_eq hi
      have := hz.2 j hj
      rw [hjz z h.le] at this
      exact absurd this (not_le.2 h)
  refine ⟨key hg z, fun hz => key hg.inv (g z) ?_⟩
  show g.symm (g z) ∈ _
  rwa [g.symm_apply_apply]

/-- A homeomorphism of the model maps the model onto itself. -/
theorem IsModelHomeo.image_modelDisc (hg : IsModelHomeo k g) :
    g '' modelDisc k = modelDisc k := by
  ext w
  obtain ⟨z, rfl⟩ := g.surjective w
  rw [g.injective.mem_set_image, hg.mem_modelDisc_iff]

/-- A homeomorphism of the model maps the union of the circles onto itself. -/
theorem IsModelHomeo.image_sUnion_modelCircles (hg : IsModelHomeo k g) :
    g '' ⋃₀ modelCircles k = ⋃₀ modelCircles k := by
  have key : ∀ {g : ℂ ≃ₜ ℂ}, IsModelHomeo k g → ∀ z ∈ ⋃₀ modelCircles k,
      g z ∈ ⋃₀ modelCircles k := by
    rintro g hg z ⟨C, hC | hC, hz⟩
    · subst hC
      refine ⟨_, mem_insert _ _, ?_⟩
      rw [hg.fixed z (by rw [mem_sphere_zero_iff_norm.1 hz])]
      exact hz
    · obtain ⟨c, hc, rfl⟩ := hC
      obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hc
      rw [mem_sphere, dist_eq_norm] at hz
      obtain ⟨j, hj, hjz⟩ := hg.exists_norm_eq hi
      refine ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ (mem_holeCentres.2 ⟨j, hj, rfl⟩)), ?_⟩
      rw [mem_sphere, dist_eq_norm, hjz z hz.le]
      exact hz
  refine Subset.antisymm (image_subset_iff.2 (key hg)) fun z hz => ?_
  exact ⟨g.symm z, key hg.inv z hz, g.apply_symm_apply z⟩

/-- A homeomorphism of the model keeps the lowest points. -/
theorem IsModelHomeo.mapsTo_vertices (hg : IsModelHomeo k g) :
    MapsTo g (modelVertices k) (modelVertices k) := by
  rintro z (rfl | hz)
  · refine Or.inl (hg.fixed _ ?_)
    simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact le_abs_self _
  · obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hc
    obtain ⟨j, hj, hjz⟩ := hg.exists_norm_eq hi
    refine Or.inr ⟨holeCentre k j, mem_holeCentres.2 ⟨j, hj, rfl⟩, ?_⟩
    have h := hjz (holeCentre k i - Complex.I / 2) (by simp)
    show holeCentre k j - Complex.I / 2 = g (holeCentre k i - Complex.I / 2)
    rw [eq_add_of_sub_eq h]
    ring

/-- A homeomorphism of the model preserves orientation. -/
theorem IsModelHomeo.isOrientationPreservingAt (hg : IsModelHomeo k g) (x : ℂ) :
    IsOrientationPreservingAt g x := by
  refine isOrientationPreservingAt_of_eventuallyEq_id g (p := ((|nodeRadius k| + 1 : ℝ) : ℂ))
    ?_ x
  have hp : nodeRadius k < ‖((|nodeRadius k| + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self (nodeRadius k)]
  filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hp] with z hz
  exact hg.fixed z (le_of_lt hz)

/-! ### The elementary homeomorphisms -/

/-- The twist of a hole is a homeomorphism of the model. -/
theorem isModelHomeo_holeTwist {j : ℕ} (hk : 2 ≤ k) (hj : j < k) :
    IsModelHomeo k (holeTwist k j) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨fun z hz => Planar.turn_of_ge (by norm_num) ?_, 1, fun i z hz => ?_⟩
  · have h1 := norm_holeCentre_le (k := k) hj
    have h2 := norm_sub_norm_le z (holeCentre k j)
    simp only [nodeRadius] at hz
    linarith
  · simp only [Equiv.Perm.one_apply, sub_self, add_zero]
    show Planar.turn (holeCentre k j) (2 * Real.pi) (1 / 2) (3 / 5) z = z
    by_cases hij : (i : ℕ) = j
    · rw [hij] at hz
      rw [Planar.turn_of_le (by norm_num) hz]
      push_cast
      rw [Complex.exp_two_pi_mul_I]
      ring
    · refine Planar.turn_of_ge (by norm_num) ?_
      have h1 := two_le_norm_holeCentre_sub (k := k) hij
      have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k j)
      rw [norm_sub_rev (holeCentre k i) z] at h2
      linarith

/-- The half twist of neighbouring holes translates the left one onto the right one, the right one
onto the left one, and fixes the others. -/
theorem adjacentTwist_apply_of_mem_hole {i j : ℕ} {z : ℂ}
    (hz : ‖z - holeCentre k j‖ ≤ 1 / 2) :
    adjacentTwist k i z = if j = i then z + 2 else if j = i + 1 then z - 2 else z := by
  have hc := holeCentre_succ k i
  have hm := nodeCentre_two k i
  show Planar.turn (nodeCentre k i 2) Real.pi (8 / 5) (7 / 4)
    (Planar.turn (holeCentre k i) (-Real.pi) (1 / 2) (3 / 5)
      (Planar.turn (holeCentre k (i + 1)) (-Real.pi) (1 / 2) (3 / 5) z)) = _
  have far : ∀ {l : ℕ} {w : ℂ}, ‖w - holeCentre k j‖ ≤ 1 / 2 → l ≠ j →
      3 / 5 ≤ ‖w - holeCentre k l‖ := fun {l w} hw hl => by
    have h1 := two_le_norm_holeCentre_sub (k := k) hl
    have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k l) w (holeCentre k j)
    rw [norm_sub_rev (holeCentre k l) w] at h2
    linarith
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, Planar.turn_of_ge (by norm_num) (far hz (by omega)),
      Planar.turn_negPi_of_le hz, Planar.turn_of_le (by norm_num) ?_, Complex.exp_pi_mul_I, hm]
    · ring
    · rw [hm, show 2 * holeCentre k j - z - (holeCentre k j + 1) =
        -(z - holeCentre k j) - 1 by ring]
      have := norm_sub_le (-(z - holeCentre k j)) 1
      rw [norm_neg, norm_one] at this
      linarith
  by_cases hji' : j = i + 1
  · subst hji'
    have h1 : ‖2 * holeCentre k (i + 1) - z - holeCentre k (i + 1)‖ ≤ 1 / 2 := by
      rw [show 2 * holeCentre k (i + 1) - z - holeCentre k (i + 1) =
        -(z - holeCentre k (i + 1)) by ring, norm_neg]
      exact hz
    rw [if_neg hji, if_pos rfl, Planar.turn_negPi_of_le hz,
      Planar.turn_of_ge (by norm_num) (far h1 (by omega)),
      Planar.turn_of_le (by norm_num) ?_, Complex.exp_pi_mul_I, hm, hc]
    · ring
    · rw [hm, hc, show 2 * (holeCentre k i + 2) - z - (holeCentre k i + 1) =
        -(z - holeCentre k (i + 1)) + 1 by rw [hc]; ring]
      have := norm_add_le (-(z - holeCentre k (i + 1))) 1
      rw [norm_neg, norm_one] at this
      linarith
  rw [if_neg hji, if_neg hji', Planar.turn_of_ge (by norm_num) (far hz (Ne.symm hji')),
    Planar.turn_of_ge (by norm_num) (far hz (Ne.symm hji)), Planar.turn_of_ge (by norm_num) ?_]
  have h3 : 3 ≤ ‖holeCentre k j - nodeCentre k i 2‖ := by
    rw [hm, show holeCentre k j - (holeCentre k i + 1) =
      ((2 * ((j : ℝ) - i) - 1 : ℝ) : ℂ) by simp only [holeCentre]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.lt_or_gt_of_ne hji with h | h
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k j) z (nodeCentre k i 2)
  rw [norm_sub_rev (holeCentre k j) z] at h2
  linarith

/-- The half twist of neighbouring holes fixes the outside of the model. -/
theorem adjacentTwist_apply_of_le {i : ℕ} (hi : i + 1 < k) {z : ℂ}
    (hz : nodeRadius k ≤ ‖z‖) : adjacentTwist k i z = z := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have h4 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  simp only [nodeRadius] at hz
  have hfar : ∀ l < k, 3 / 5 ≤ ‖z - holeCentre k l‖ := fun l hl => by
    have h1 := norm_holeCentre_le (k := k) hl
    have h2 := norm_sub_norm_le z (holeCentre k l)
    linarith
  show Planar.turn (nodeCentre k i 2) Real.pi (8 / 5) (7 / 4)
    (Planar.turn (holeCentre k i) (-Real.pi) (1 / 2) (3 / 5)
      (Planar.turn (holeCentre k (i + 1)) (-Real.pi) (1 / 2) (3 / 5) z)) = z
  rw [Planar.turn_of_ge (by norm_num) (hfar _ hi), Planar.turn_of_ge (by norm_num)
    (hfar _ (by omega)), Planar.turn_of_ge (by norm_num) ?_]
  have hm : ‖nodeCentre k i 2‖ ≤ (k : ℝ) - 2 := by
    rw [nodeCentre, Complex.norm_real, Real.norm_eq_abs]
    have h : (i : ℝ) + 2 ≤ k := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := by positivity
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := norm_sub_norm_le z (nodeCentre k i 2)
  linarith

/-- The half twist of neighbouring holes is a homeomorphism of the model. -/
theorem isModelHomeo_adjacentTwist {i : ℕ} (hi : i + 1 < k) :
    IsModelHomeo k (adjacentTwist k i) := by
  refine ⟨fun z hz => adjacentTwist_apply_of_le hi hz,
    Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩, fun j z hz => ?_⟩
  rw [adjacentTwist_apply_of_mem_hole hz]
  have hc := holeCentre_succ k i
  by_cases h1 : (j : ℕ) = i
  · rw [if_pos h1, show j = ⟨i, by omega⟩ from Fin.ext h1, Equiv.swap_apply_left]
    show z + 2 = z + (holeCentre k (i + 1) - holeCentre k i)
    rw [hc]
    ring
  by_cases h2 : (j : ℕ) = i + 1
  · rw [if_neg h1, if_pos h2, show j = ⟨i + 1, hi⟩ from Fin.ext h2, Equiv.swap_apply_right]
    show z - 2 = z + (holeCentre k i - holeCentre k (i + 1))
    rw [hc]
    ring
  rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
    (fun e => h2 (congrArg Fin.val e))]
  ring

/-- The group generated by the elementary homeomorphisms consists of homeomorphisms of the
model. -/
theorem isModelHomeo_of_mem_closure (hk : 2 ≤ k) {w : ℂ ≃ₜ ℂ}
    (hw : w ∈ Subgroup.closure (elementaryHomeos k)) : IsModelHomeo k w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact isModelHomeo_adjacentTwist hi
    · exact isModelHomeo_holeTwist hk hj
  | one => exact .one
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

/-! ### Parametrisations -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {Φ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- A parametrisation composed with a homeomorphism of the model is a parametrisation. -/
theorem IsParam.comp_modelHomeo (hΦ : IsParam X k Φ) (hg : IsModelHomeo k g) :
    IsParam X k (Φ ∘ g) where
  continuousOn := hΦ.continuousOn.comp g.continuous.continuousOn fun _ hz =>
    (hg.mem_modelDisc_iff _).2 hz
  injOn := hΦ.injOn.comp g.injective.injOn fun _ hz => (hg.mem_modelDisc_iff _).2 hz
  image_eq := by rw [image_comp, hg.image_modelDisc, hΦ.image_eq]
  preserves _ hz := (hΦ.preserves _ ((hg.mem_modelRegion_iff _).2 hz)).comp_right
    (hg.isOrientationPreservingAt _)
  boundary_eq := by rw [hΦ.boundary_eq, image_comp, hg.image_sUnion_modelCircles]
  mapsTo_vertices := hΦ.mapsTo_vertices.comp hg.mapsTo_vertices

omit [FiniteDimensional ℝ E] in
/-- A parametrisation is a homeomorphism of the closed model onto the surface. -/
theorem IsParam.exists_homeomorph [T2Space S] (hΦ : IsParam X k Φ) :
    ∃ e : modelDisc k ≃ₜ S, ∀ z, e z = Φ z := by
  have : CompactSpace (modelDisc k) := isCompact_iff_compactSpace.1 isCompact_modelDisc
  let e : modelDisc k ≃ S :=
    Equiv.ofBijective (fun z => Φ z) ⟨fun a b h => Subtype.ext (hΦ.injOn a.2 b.2 h), fun x => by
      have hx : x ∈ Φ '' modelDisc k := hΦ.image_eq.symm ▸ mem_univ x
      obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨⟨z, hz⟩, hzx⟩⟩
  have hc : Continuous e :=
    continuousOn_iff_continuous_domRestrict.1 hΦ.continuousOn
  exact ⟨Continuous.homeoOfEquivCompactToT2 hc, fun _ => rfl⟩

end BordismPresentation.GenusZero
