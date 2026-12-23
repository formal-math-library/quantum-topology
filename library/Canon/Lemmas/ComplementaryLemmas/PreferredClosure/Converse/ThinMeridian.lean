/-
The meridian of a thin tube, seen in the region between two tubes of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.TubeCoordinates
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The meridian of a thin tube

Let the solid torus of one tube of a knot lie inside the open solid torus of another one.  A map of
the region between them which on the outer torus depends on the coordinate along the knot alone is
null-homotopic on the meridians of the inner torus.

## Main result

* `ComplementaryLemmas.PreferredClosure.nullhomotopic_meridian`: the map is null-homotopic there.
-/

open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open GaugeAnalysis.KnotExterior

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  {K : Knot.Link (𝓡 3) Z 1} {T₁ T : Knot.Tube K}

/-- The solid torus of the thin tube lies in the open solid torus of the thick one. -/
private theorem apply_mem_openTube (hT : T.exterior ⊆ interior T₁.exterior) {t : ℝ} {w : ℂ}
    (hw : ‖w‖ ≤ 1) : T₁ 0 (t, w) ∈ T.openTube := by
  by_contra h
  have hc : ContinuousAt (fun s : ℝ => T₁ 0 (t, s • w)) 1 :=
    ((T₁.continuous 0).comp (by fun_prop)).continuousAt
  have h1 : ∀ᶠ s : ℝ in 𝓝 1, T₁ 0 (t, s • w) ∈ interior T₁.exterior :=
    hc.eventually (isOpen_interior.mem_nhds (by simpa using hT h))
  obtain ⟨s, hs, hs0, hs1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have h2 := T₁.apply_mem_exterior_iff.1 (interior_subset hs)
  rw [norm_smul, Real.norm_of_nonneg hs0.le] at h2
  nlinarith [norm_nonneg w]

/-- A point of the closed tube off the knot. -/
private theorem exists_eq_apply [T2Space Z] (T : Knot.Tube K) {x : Z} (hx : x ∈ K.complement)
    (hx' : x ∈ T.closedTube) : ∃ t, ∃ w ≠ (0 : ℂ), ‖w‖ ≤ 1 ∧ x = T 0 (t, w) := by
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx'
  obtain rfl := Fin.eq_zero i
  refine ⟨t, w, ?_, mem_closedBall_zero_iff.1 hw, rfl⟩
  rintro rfl
  exact (K.mem_complement _).1 hx 0 t (T.core 0 t).symm

/-- The deformation towards the outer torus keeps the solid torus. -/
private theorem shrink_mem_closedTube [T2Space Z] (T : Knot.Tube K) (s : I) {x : Z}
    (hx : x ∈ K.complement) (hx' : x ∈ T.closedTube) : T.shrink s x ∈ T.closedTube := by
  obtain ⟨t, w, hw0, hw, rfl⟩ := exists_eq_apply T hx hx'
  rw [T.shrink_apply]
  exact mem_iUnion.2 ⟨0, _, ⟨trivial, mem_closedBall_zero_iff.2
    ((Knot.Tube.norm_radial_max s.2.1 hw0).trans_le (max_le hw s.2.2))⟩, rfl⟩

/-- Pushing the thin solid torus off the knot keeps the thick one. -/
private theorem shrink_one_mem_closedTube [T2Space Z] (hT : T.exterior ⊆ interior T₁.exterior)
    {x : Z} (hx : x ∈ K.complement) (hx' : x ∈ T.closedTube) : T₁.shrink 1 x ∈ T.closedTube := by
  by_cases h : x ∈ T₁.exterior
  · rwa [T₁.shrink_of_mem_exterior le_rfl h]
  · have h' : x ∈ T₁.closedTube := T₁.closedTube_eq ▸ Or.inl (not_not.1 h)
    obtain ⟨t, w, hw0, hw, rfl⟩ := exists_eq_apply T₁ hx h'
    rw [T₁.shrink_apply, T.closedTube_eq]
    exact Or.inl (apply_mem_openTube hT
      ((Knot.Tube.norm_radial_max zero_le_one hw0).trans_le (max_le hw le_rfl)))

/-- A map of the region between two tubes of a knot which on the outer torus depends on the
coordinate along the knot alone is null-homotopic on every circle in a meridian of the inner
torus: the meridian bounds a disc in the outer solid torus. -/
theorem nullhomotopic_meridian [T2Space Z] [IsManifold (𝓡 3) ∞ Z]
    (hT : T.exterior ⊆ interior T₁.exterior) {S : Type*} [TopologicalSpace S]
    (P : C(↥(T₁.exterior ∩ T.closedTube), S)) (δ : C(Circle, S))
    (hP : ∀ t (z : Circle) h, P ⟨T 0 (t, z), h⟩ = δ (Circle.exp t)) (t₀ : ℝ)
    (c : C(Circle, ↥(T₁.exterior ∩ T.closedTube)))
    (hc : ∀ z, ∃ w : Circle, (c z : Z) = T₁ 0 (t₀, w)) : (P.comp c).Nullhomotopic := by
  have hK (z : Circle) : (c z : Z) ∈ K.complement := T₁.exterior_subset_coe_complement (c z).2.1
  -- the meridian bounds a disc in the outer solid torus
  have hA : Continuous fun w : closedBall (0 : ℂ) 1 => angleCoord T (T₁ 0 (t₀, w)) :=
    continuous_iff_continuousAt.2 fun w => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1
        (apply_mem_openTube hT (t := t₀) (mem_closedBall_zero_iff.1 w.2))
      obtain rfl := Fin.eq_zero i
      exact (contMDiffAt_angleCoord T ⟨p, hp⟩).continuousAt.comp
        (f := fun w : closedBall (0 : ℂ) 1 => T₁ 0 (t₀, w))
        ((T₁.continuous 0).comp (by fun_prop)).continuousAt
  let A : C(closedBall (0 : ℂ) 1, Circle) := ⟨_, hA⟩
  have hW (z : Circle) : discCoord T₁ (c z) ∈ closedBall (0 : ℂ) 1 := by
    obtain ⟨w, hw⟩ := hc z
    rw [hw, discCoord_apply, mem_closedBall_zero_iff, w.norm_coe]
  have hW' : Continuous fun z => discCoord T₁ (c z) := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨w, hw⟩ := hc z
    exact (contMDiffAt_discCoord T₁ ⟨_, hw.symm⟩).continuousAt.comp (f := fun z => (c z : Z))
      (continuous_subtype_val.comp c.continuous).continuousAt
  let W : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun z => ⟨_, hW z⟩, hW'.subtype_mk hW⟩
  have hAW (z : Circle) : A (W z) = angleCoord T (c z) := by
    obtain ⟨w, hw⟩ := hc z
    show angleCoord T (T₁ 0 (t₀, discCoord T₁ (c z))) = _
    rw [hw, discCoord_apply]
  -- push the meridian to the outer torus
  let G : C(I × Circle, ↥(T₁.exterior ∩ T.closedTube)) :=
    ⟨fun q => ⟨T₁.exteriorRetraction (T.shrinkHomotopy (q.1, ⟨c q.2, hK q.2⟩)),
      (T₁.exteriorRetraction _).2, shrink_one_mem_closedTube hT (T.shrinkHomotopy _).2
        (shrink_mem_closedTube T q.1 (hK q.2) (c q.2).2.2)⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (T₁.exteriorRetraction.continuous.comp
        (T.shrinkHomotopy.continuous.comp (by fun_prop)))) _⟩
  have h0 (z : Circle) : G (0, z) = c z := Subtype.ext (by
    show T₁.shrink 1 (T.shrink 0 (c z)) = c z
    rw [T.shrink_zero, T₁.shrink_of_mem_exterior le_rfl (c z).2.1])
  have h1 (z : Circle) : P (G (1, z)) = δ (A (W z)) := by
    obtain ⟨t, w, hw0, hw, h⟩ := exists_eq_apply T (hK z) (c z).2.2
    have hn := Knot.Tube.norm_radial_max zero_le_one hw0
    rw [max_eq_right hw] at hn
    have e : (G (1, z) : Z) = T 0 (t, (⟨_, mem_sphere_zero_iff_norm.2 hn⟩ : Circle)) := by
      show T₁.shrink 1 (T.shrink 1 (c z)) = _
      rw [h, T.shrink_apply, T₁.shrink_of_mem_exterior le_rfl
        (interior_subset (hT (T.apply_mem_exterior_iff.2 hn.ge)))]
    rw [hAW, h, angleCoord_apply, ← hP t _ (e ▸ (G (1, z)).2)]
    exact congrArg P (Subtype.ext e)
  have hH : (P.comp c).Homotopic ((δ.comp A).comp W) :=
    ⟨⟨P.comp G, fun z => congrArg P (h0 z), h1⟩⟩
  obtain ⟨y, hy⟩ : ((δ.comp A).comp W).Nullhomotopic := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    exact ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left W).comp_right (δ.comp A)
  exact ⟨y, hH.trans hy⟩

end ComplementaryLemmas.PreferredClosure

end
