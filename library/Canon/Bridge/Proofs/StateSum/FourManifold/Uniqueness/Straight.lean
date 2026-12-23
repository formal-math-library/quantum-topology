/-
Displacements towards secant maps keep sets that are straight in the chart.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Displace
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Straight sets and secant displacements

A set is straight in a chart over an open part when there it is the preimage of a fibre of a
linear map.  Secant maps are means of values, so the secant map of a chart reading of a complex
takes values in the fibre over a union of faces that lands in the set, and a small displacement
towards it keeps the set.

## Main results

* `Canon.mem_image_iff_of_displacement`
* `Canon.IsSubdivision.trans`
* `Canon.IsC1Complex.eventually_displacement_straight`
-/

open Set Filter Geometry Metric Function MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {M : Type*} [TopologicalSpace M]

/-- A small displacement along the fibre of a linear map keeps a set which is that fibre in the
chart on the part of the chart where the displacement moves points. -/
theorem mem_image_iff_of_displacement (φ : OpenPartialHomeomorph M F) {A : Set F}
    (hAt : A ⊆ φ.target) {D : F → F} {δ : ℝ≥0} (hD : LipschitzWith δ D) (hδ : δ < 1)
    {Ψ : M ≃ₜ M} (hΨid : ∀ p ∉ φ.symm '' A, Ψ p = p)
    (hΨ : ∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = φ p + D (φ p)) {O : Set M}
    (hO : φ.symm '' A ⊆ O) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (Λ : F →L[ℝ] G)
    (a : G) (hDΛ : ∀ q, Λ q = a → Λ (D q) = 0) {Z : Set M}
    (hZ : ∀ p ∈ O, p ∈ Z ↔ Λ (φ p) = a) (p : M) : Ψ p ∈ Z ↔ p ∈ Z := by
  by_cases hp : p ∈ φ.symm '' A
  swap
  · rw [hΨid p hp]
  have hΨp : Ψ p ∈ φ.symm '' A := by
    by_contra h
    exact h (by rw [Ψ.injective (hΨid _ h)]; exact hp)
  have hps : p ∈ φ.source := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact φ.map_target (hAt hq)
  rw [hZ p (hO hp), hZ _ (hO hΨp), (hΨ p hps).2]
  refine ⟨fun h => ?_, fun h => by rw [map_add, hDΛ _ h, h, add_zero]⟩
  -- the preimage of a point of the fibre is the fixed point of a contraction of the fibre
  set r := φ p + D (φ p) with hr
  have hT : ContractingWith δ fun x => r - D x := ⟨hδ, LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_left]
    exact hD.dist_le_mul x y⟩
  have hfix : IsFixedPt (fun x => r - D x) (φ p) := by simp [IsFixedPt, hr]
  have hcl : IsClosed {x | Λ x = a} := isClosed_eq Λ.continuous continuous_const
  have hlim := hT.tendsto_iterate_fixedPoint r
  rw [← hT.fixedPoint_unique hfix] at hlim
  refine hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    show Λ (r - D _) = a
    rw [map_sub, h, hDΛ _ ih, sub_zero]

variable {K : SimplicialComplex ℝ E} {N : ℕ} {e : Fin N → E}

/-- A secant map takes values in a fibre of a linear map where the values at the rounded points
are in it. -/
theorem apply_secantMap_eq (he : IsVertexNumbering K e) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (Λ : F →L[ℝ] G) (a : G) {n : ℕ} {u : E → F} {x : E}
    (hx : x ∈ K.space) (h : ∀ t ∈ Ioo (0 : ℝ) 1, Λ (u (roundedPoint K e n x t)) = a) :
    Λ (secantMap K e n u x) = a := by
  rw [secantMap, ← Λ.intervalIntegral_comp_comm (intervalIntegrable_comp_roundedPoint he u hx),
    intervalIntegral.integral_congr_uIoo (g := fun _ => a) fun t ht => h t (by
      rwa [uIoo_of_le zero_le_one] at ht)]
  simp

/-- A complex is a subdivision of itself. -/
theorem IsSubdivision.refl (K : SimplicialComplex ℝ E) : IsSubdivision K K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_convexHull ℝ _⟩⟩

/-- A subdivision of a subdivision is a subdivision. -/
theorem IsSubdivision.trans {K₂ K₁ : SimplicialComplex ℝ E} (h₂ : IsSubdivision K₂ K₁)
    (h₁ : IsSubdivision K₁ K) : IsSubdivision K₂ K := by
  refine ⟨h₂.space_eq.trans h₁.space_eq, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := h₂.exists_face s hs
  obtain ⟨u, hu, htu⟩ := h₁.exists_face t ht
  exact ⟨u, hu, hst.trans (convexHull_min htu (convex_convexHull ℝ _))⟩

namespace IsC1Complex

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {h : E → M}

omit [CompleteSpace F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- For fine lattices the rounded points of the points of a compact set stay in a neighbourhood
of its image. -/
theorem eventually_apply_roundedPoint_mem (hh : IsC1Complex 𝔄 K h) (he : IsVertexNumbering K e)
    {Z : Set E} (hZ : IsCompact Z) (hZK : Z ⊆ K.space) {O : Set M} (hO : IsOpen O)
    (hZO : MapsTo h Z O) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Z, ∀ t ∈ Ico (0 : ℝ) 1, h (roundedPoint K e n x t) ∈ O := by
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hh.continuousOn O hO
  obtain ⟨ρ, hρ, hρW⟩ := hZ.exists_thickening_subset_open hW
    fun x hx => (hWeq.subset ⟨hZO hx, hZK hx⟩).1
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (∑ i, 2 * ‖e i‖)).eventually_lt_const hρ,
    eventually_gt_atTop 0] with n hn hn0 x hx t ht
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hZK hx)
  have hy := K.convexHull_subset_space hs (roundedPoint_mem he hn0 hs hxs ht)
  refine (hWeq.superset ⟨hρW (mem_thickening_iff.2 ⟨x, hx, ?_⟩), hy⟩).1
  rw [dist_eq_norm]
  exact (norm_roundedPoint_sub_le he hn0 (hZK hx)).trans_lt hn

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- For fine lattices the cut-off displacement towards the secant map runs along every straight
set that the images of a union of faces give. -/
theorem eventually_displacement_straight [T2Space M] (hh : IsC1Complex 𝔄 K h)
    (he : IsVertexNumbering K e)
    (φ : OpenPartialHomeomorph M F) {β : F → ℝ} (hβc : HasCompactSupport β)
    (hβt : tsupport β ⊆ φ.target) {O : Set M} (hO : IsOpen O) (hβO : φ.symm '' tsupport β ⊆ O)
    (hOK : O ⊆ h '' K.space) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (Λ : F →L[ℝ] G) (a : G) (A : Set E), IsCellUnion K A →
      (∀ p ∈ O, p ∈ h '' A ↔ Λ (φ p) = a) → ∀ q, Λ q = a →
        Λ (β q • (secantMap K e n (fun y => φ (h y)) (invFunOn h K.space (φ.symm q)) - q)) = 0 := by
  set v : F → E := fun q => invFunOn h K.space (φ.symm q)
  have hmem : ∀ q ∈ tsupport β, v q ∈ K.space ∧ h (v q) = φ.symm q := fun q hq =>
    ⟨invFunOn_mem (hOK (hβO (mem_image_of_mem _ hq))),
      invFunOn_eq (hOK (hβO (mem_image_of_mem _ hq)))⟩
  have hvc : ContinuousOn v (tsupport β) :=
    (continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn).comp
      (φ.continuousOn_symm.mono hβt) fun q hq => hOK (hβO (mem_image_of_mem _ hq))
  filter_upwards [hh.eventually_apply_roundedPoint_mem he (hβc.image_of_continuousOn hvc)
      (image_subset_iff.2 fun q hq => (hmem q hq).1) hO (by
        rintro _ ⟨q, hq, rfl⟩
        rw [(hmem q hq).2]
        exact hβO (mem_image_of_mem _ hq)),
    eventually_gt_atTop 0] with n hn hn0
  intro G _ _ _ Λ a A hA hAΛ q hqa
  by_cases hq : q ∈ tsupport β
  swap
  · simp [image_eq_zero_of_notMem_tsupport hq]
  have hqO : φ.symm q ∈ O := hβO (mem_image_of_mem _ hq)
  obtain ⟨y, hy, hyq⟩ := (hAΛ _ hqO).2 (by rw [φ.right_inv (hβt hq), hqa])
  obtain ⟨s, hs, hys'⟩ := exists_face_mem_openFace K (hA.subset hy)
  have hys := openFace_subset_convexHull s hys'
  have hsA := hA.convexHull_subset s hs ⟨y, hys', hy⟩
  have hyv : invFunOn h K.space (φ.symm q) = y :=
    hh.injOn (hmem q hq).1 (K.convexHull_subset_space hs hys) ((hmem q hq).2.trans hyq.symm)
  rw [map_smul, map_sub, hqa, apply_secantMap_eq he Λ a (hmem q hq).1 fun t ht => ?_, sub_self,
    smul_zero]
  have ht' := Ioo_subset_Ico_self ht
  refine (hAΛ _ (hn _ (mem_image_of_mem v hq) t ht')).1 (mem_image_of_mem h (hsA ?_))
  rw [show v q = y from hyv]
  exact roundedPoint_mem he hn0 hs hys ht'

end IsC1Complex

end Canon
