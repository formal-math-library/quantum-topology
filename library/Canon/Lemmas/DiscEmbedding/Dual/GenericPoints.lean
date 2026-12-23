/-
General position of a parametrised set of points of surfaces in a four-manifold.
-/
import Canon.Lemmas.DiscEmbedding.Generic.Push
import Canon.Manifold.ImmersedSurface

/-!
# General position of several surfaces at once

The points of a finite family of surfaces, of discs and spheres alike, are collected in one type
`P`, with the point of the manifold over each and a linear map onto its tangent plane.  A set of
points is in general position if at most two of them lie over one point and two such meet
transversely.  If the points are covered by finitely many parametrisations by the plane, the
double values are then countable, and almost every push of one parametrised part of the surfaces
puts the moved points in general position with the others.

## Main definitions and results

* `DiscEmbedding.IsParametrisedBy val D c`: `c` parametrises a piece of the surfaces.
* `DiscEmbedding.IsInGeneralPosition val D T`: the points of `T` are in general position.
* `DiscEmbedding.countable_doubleValues`: the double values are countable.
* `DiscEmbedding.ae_isInGeneralPosition`: almost every push of a piece extends general position.
-/

open Set Function Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {P : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The map `c` parametrises a piece of the surfaces with points `val` and tangent planes the
ranges of `D`. -/
structure IsParametrisedBy (val : P → M)
    (D : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (c : ℂ → P) : Prop where
  /-- The piece is continuously differentiable. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) 1 (val ∘ c)
  /-- The tangent plane is the image of the differential. -/
  range_eq : ∀ z, LinearMap.range (D (c z)) = LinearMap.range
    (show ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (val ∘ c) z).toLinearMap)

/-- At most two points of `T` lie over one point, and two such meet transversely. -/
structure IsInGeneralPosition (val : P → M)
    (D : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (T : Set P) : Prop where
  /-- No three points lie over one. -/
  no_triple : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w → val u = val v → val u ≠ val w
  /-- Two points over one meet transversely. -/
  transverse : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → val u = val v →
    Surjective (LinearMap.coprod (D u) (D v))

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- General position passes to subsets. -/
theorem IsInGeneralPosition.mono {val : P → M}
    {D : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} {T T' : Set P}
    (h : IsInGeneralPosition val D T) (hT : T' ⊆ T) : IsInGeneralPosition val D T' :=
  ⟨fun u hu v hv w hw => h.no_triple u (hT hu) v (hT hv) w (hT hw),
    fun u hu v hv => h.transverse u (hT hu) v (hT hv)⟩

/-- Two planes span a four-space when maps of `ℂ` onto them have no values but zero in common. -/
theorem surjective_coprod_of_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4) {a b : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E}
    {c d : ℂ →ₗ[ℝ] E} (ha : LinearMap.range a = LinearMap.range c)
    (hb : LinearMap.range b = LinearMap.range d)
    (h : ∀ u w, c u = d w → u = 0 ∧ w = 0) : Surjective (LinearMap.coprod a b) := by
  have hinj : Injective (LinearMap.coprod c d) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [LinearMap.coprod_apply] at hz
    obtain ⟨h1, h2⟩ := h z.1 (-z.2) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hz)
    exact Prod.ext h1 (neg_eq_zero.1 h2)
  have hsur : Surjective (LinearMap.coprod c d) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hE, Complex.finrank_real_complex])).1 hinj
  rw [← LinearMap.range_eq_top, LinearMap.range_coprod, ha, hb, ← LinearMap.range_coprod,
    LinearMap.range_eq_top]
  exact hsur

/-- If two planes span a four-space, maps of `ℂ` onto them have no values but zero in common. -/
theorem eq_zero_of_surjective_coprod {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4) {a b : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E}
    {c d : ℂ →ₗ[ℝ] E} (ha : LinearMap.range a = LinearMap.range c)
    (hb : LinearMap.range b = LinearMap.range d)
    (h : Surjective (LinearMap.coprod a b)) {u w : ℂ} (huw : c u = d w) : u = 0 ∧ w = 0 := by
  have hsur : Surjective (LinearMap.coprod c d) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod, ← ha, ← hb, ← LinearMap.range_coprod,
      LinearMap.range_eq_top]
    exact h
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := LinearMap.coprod c d) (by simp [hE, Complex.finrank_real_complex])).2 hsur
  have h0 : LinearMap.coprod c d (u, -w) = LinearMap.coprod c d 0 := by simp [huw]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj h0)
  exact ⟨h1, neg_eq_zero.1 h2⟩

variable {val : P → M} {D : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
  {κ : Type*} [Finite κ] {pt : κ → ℂ → P} {T : Set P}

/-- **The double values are countable.** -/
theorem countable_doubleValues [IsManifold (𝓡∂ 4) ∞ M]
    (hpar : ∀ k, IsParametrisedBy val D (pt k)) (hcov : T ⊆ ⋃ k, range (pt k))
    (h : IsInGeneralPosition val D T) :
    {p | ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ val u = val v ∧ val u = p}.Countable := by
  have hpairs : ∀ k l, {z : ℂ × ℂ | pt k z.1 ∈ T ∧ pt l z.2 ∈ T ∧ pt k z.1 ≠ pt l z.2 ∧
      val (pt k z.1) = val (pt l z.2)}.Countable := fun k l => by
    refine (fun hd => countable_coe_iff.1 ((@TopologicalSpace.separableSpace_iff_countable
      _ _ hd).1 inferInstance)) (discreteTopology_subtype_iff.2 fun z hz => ?_)
    rw [← disjoint_iff, disjoint_principal_right]
    show ∀ᶠ r in 𝓝[≠] z, r ∉ _
    obtain ⟨h1, h2, hne, heq⟩ := hz
    have hiso := eventually_eq_of_transverse (h := val ∘ pt k) (c := val ∘ pt l)
      (a := z.1) (b := z.2)
      ((hpar k).contMDiff.mdifferentiableAt one_ne_zero)
      ((hpar l).contMDiff.mdifferentiableAt one_ne_zero) heq fun u w huw =>
      eq_zero_of_surjective_coprod finrank_euclideanSpace_fin ((hpar k).range_eq z.1)
        ((hpar l).range_eq z.2) (h.transverse _ h1 _ h2 hne heq) huw
    rw [eventually_nhdsWithin_iff]
    exact hiso.mono fun r hr hrz hrS => hrz (hr hrS.2.2.2)
  refine (countable_iUnion fun k => countable_iUnion fun l =>
    (hpairs k l).image fun z : ℂ × ℂ => val (pt k z.1)).mono ?_
  rintro p ⟨u, hu, v, hv, hne, heq, rfl⟩
  obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (hcov hu)
  obtain ⟨l, t, rfl⟩ := mem_iUnion.1 (hcov hv)
  exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨l, (s, t), ⟨hu, hv, hne, heq⟩, rfl⟩⟩

/-- **Almost every push of a piece extends general position to the moved points.** -/
theorem ae_isInGeneralPosition [IsManifold (𝓡∂ 4) ∞ M] {q : ℂ × ℂ → M}
    (hq : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q p) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) {e : ℂ → P}
    (hpar : ∀ k, IsParametrisedBy val D (pt k)) (hcov : T ⊆ ⋃ k, range (pt k))
    (hopen : ∀ k, IsOpen (pt k ⁻¹' (e '' tsupport χ)ᶜ))
    (h : IsInGeneralPosition val D T) :
    ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)),
      ∀ (val' : P → M) (D' : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)),
        IsParametrisedBy val' D' e → (∀ z, val' (e z) = q (push χ A z)) →
        (∀ u, u ∉ e '' {z | χ z ≠ 0} →
          val' u = val u ∧ LinearMap.range (D' u) = LinearMap.range (D u)) →
        IsInGeneralPosition val' D' (T ∪ e '' {z | χ z ≠ 0}) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hCd := countable_doubleValues hpar hcov h
  have : Countable {p | ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ val u = val v ∧ val u = p} := hCd.to_subtype
  have hsurf : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 4) 1 (val ∘ pt k)
      (pt k ⁻¹' (e '' tsupport χ)ᶜ) := fun k => (hpar k).contMDiff.contMDiffOn
  have hq' : ∀ p ∈ (univ : Set (ℂ × ℂ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q p :=
    fun p _ => hq p
  filter_upwards [
    ae_transverse_double isOpen_univ hq' hdim hχ Measure.addHaar,
    ae_not_triple isOpen_univ hq' hdim hχ Measure.addHaar,
    (ae_all_iff (ι := κ)).2 fun k => ae_transverse_surface isOpen_univ hq' hdim hχ
      Measure.addHaar (hopen k) (hsurf k) Complex.finrank_real_complex,
    (ae_all_iff (ι := κ)).2 fun k => ae_not_double_on_surface isOpen_univ hq' hdim hχ
      Measure.addHaar (hopen k) (hsurf k) Complex.finrank_real_complex.le,
    (ae_all_iff (ι := ↥{p | ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ val u = val v ∧ val u = p})).2 fun p =>
      ae_ne_of_finrank_lt isOpen_univ hq' hdim hχ Measure.addHaar (U := (univ : Set ℝ))
        (c := fun _ => (p : M)) isOpen_univ contMDiffOn_const (by simp)]
    with A hdbl htri hsur hdsur hpts val' D' hpe hmoved hfix
  have hcomp : val' ∘ e = fun z => q (push χ A z) := funext hmoved
  have hold : ∀ v ∈ T ∪ e '' {z | χ z ≠ 0}, v ∉ e '' {z | χ z ≠ 0} → v ∈ T :=
    fun v hv hv' => hv.resolve_right hv'
  -- a point which is in no moved part lies on one of the fixed surfaces
  have hfar : ∀ v ∈ T ∪ e '' {z | χ z ≠ 0}, v ∉ range e → v ∉ e '' {z | χ z ≠ 0} ∧
      ∃ k s, s ∈ pt k ⁻¹' (e '' tsupport χ)ᶜ ∧ pt k s = v := fun v hv hvr => by
    have hnm : v ∉ e '' {z | χ z ≠ 0} := fun h' => hvr (image_subset_range _ _ h')
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (hcov (hold _ hv hnm))
    exact ⟨hnm, k, s, fun h' => hvr (image_subset_range _ _ h'), rfl⟩
  have htrans : ∀ x, χ x ≠ 0 → ∀ v ∈ T ∪ e '' {z | χ z ≠ 0}, e x ≠ v → val' (e x) = val' v →
      Surjective (LinearMap.coprod (D' (e x)) (D' v)) := fun x hx v hv hne heq => by
    by_cases hvr : v ∈ range e
    · obtain ⟨z, rfl⟩ := hvr
      refine surjective_coprod_of_eq_zero hdim (hpe.range_eq x) (hpe.range_eq z) fun u w huw => ?_
      rw [hcomp] at huw
      exact hdbl x z (fun h' => hne (congrArg e h')) hx (mem_univ _) (mem_univ _)
        (by rwa [hmoved, hmoved] at heq) u w huw
    · obtain ⟨hnm, k, s, hs, rfl⟩ := hfar v hv hvr
      obtain ⟨hval, hran⟩ := hfix _ hnm
      refine surjective_coprod_of_eq_zero hdim (hpe.range_eq x) (hran.trans ((hpar k).range_eq s))
        fun u w huw => ?_
      rw [hcomp] at huw
      exact hsur k x hx (mem_univ _) s hs (by rwa [hmoved, hval] at heq) u w huw
  -- two moved points and a third
  have htwo : ∀ x z, χ x ≠ 0 → χ z ≠ 0 → x ≠ z → ∀ w ∈ T ∪ e '' {z | χ z ≠ 0}, e x ≠ w →
      e z ≠ w → val' (e x) = val' (e z) → val' (e x) ≠ val' w :=
    fun x z hx hz hxz w hw hxw hzw h1 h2 => by
    rw [hmoved, hmoved] at h1
    by_cases hwr : w ∈ range e
    · obtain ⟨y, rfl⟩ := hwr
      rw [hmoved, hmoved] at h2
      exact htri x z y hxz (fun h' => hxw (congrArg e h')) (fun h' => hzw (congrArg e h')) hx hz
        (mem_univ _) (mem_univ _) (mem_univ _) h2 (h1.symm.trans h2)
    · obtain ⟨hnm, k, s, hs, rfl⟩ := hfar w hw hwr
      rw [hmoved, (hfix _ hnm).1] at h2
      exact hdsur k x z hxz hx hz (mem_univ _) (mem_univ _) s hs h2 (h1.symm.trans h2)
  -- one moved point and two others
  have hone : ∀ x, χ x ≠ 0 → ∀ v ∈ T, ∀ w ∈ T, v ∉ e '' {z | χ z ≠ 0} →
      w ∉ e '' {z | χ z ≠ 0} → v ≠ w → val' (e x) = val' v → val' (e x) ≠ val' w :=
    fun x hx v hv w hw hvm hwm hvw h1 h2 => by
    rw [hmoved, (hfix v hvm).1] at h1
    rw [hmoved, (hfix w hwm).1] at h2
    exact hpts ⟨val v, v, hv, w, hw, hvw, h1.symm.trans h2, rfl⟩ x hx (mem_univ _) 0 (mem_univ _) h1
  -- one moved point and any two
  have hlead : ∀ x, χ x ≠ 0 → ∀ v ∈ T ∪ e '' {z | χ z ≠ 0}, ∀ w ∈ T ∪ e '' {z | χ z ≠ 0},
      e x ≠ v → e x ≠ w → v ≠ w → val' (e x) = val' v → val' (e x) ≠ val' w :=
    fun x hx v hv w hw hxv hxw hvw h1 h2 => by
    by_cases hvm : v ∈ e '' {z | χ z ≠ 0}
    · obtain ⟨z, hz, rfl⟩ := hvm
      exact htwo x z hx hz (fun h' => hxv (congrArg e h')) w hw hxw hvw h1 h2
    · by_cases hwm : w ∈ e '' {z | χ z ≠ 0}
      · obtain ⟨y, hy, rfl⟩ := hwm
        exact htwo x y hx hy (fun h' => hxw (congrArg e h')) v hv hxv hvw.symm h2 h1
      · exact hone x hx v (hold v hv hvm) w (hold w hw hwm) hvm hwm hvw h1 h2
  refine ⟨fun u hu v hv w hw huv huw hvw h1 h2 => ?_, fun u hu v hv huv h1 => ?_⟩
  · by_cases hum : u ∈ e '' {z | χ z ≠ 0}
    · obtain ⟨x, hx, rfl⟩ := hum
      exact hlead x hx v hv w hw huv huw hvw h1 h2
    · by_cases hvm : v ∈ e '' {z | χ z ≠ 0}
      · obtain ⟨x, hx, rfl⟩ := hvm
        exact hlead x hx u hu w hw huv.symm hvw huw h1.symm (h1.symm.trans h2)
      · by_cases hwm : w ∈ e '' {z | χ z ≠ 0}
        · obtain ⟨x, hx, rfl⟩ := hwm
          exact hlead x hx u hu v hv huw.symm hvw.symm huv h2.symm (h2.symm.trans h1)
        · rw [(hfix u hum).1, (hfix v hvm).1] at h1
          rw [(hfix u hum).1, (hfix w hwm).1] at h2
          exact h.no_triple u (hold u hu hum) v (hold v hv hvm) w (hold w hw hwm) huv huw hvw h1 h2
  · by_cases hum : u ∈ e '' {z | χ z ≠ 0}
    · obtain ⟨x, hx, rfl⟩ := hum
      exact htrans x hx v hv huv h1
    · by_cases hvm : v ∈ e '' {z | χ z ≠ 0}
      · obtain ⟨x, hx, rfl⟩ := hvm
        intro y
        obtain ⟨z, hz⟩ := htrans x hx u hu huv.symm h1.symm y
        exact ⟨z.swap, by simpa [add_comm] using hz⟩
      · rw [(hfix u hum).1, (hfix v hvm).1] at h1
        rw [← LinearMap.range_eq_top, LinearMap.range_coprod, (hfix u hum).2, (hfix v hvm).2,
          ← LinearMap.range_coprod, LinearMap.range_eq_top]
        exact h.transverse u (hold u hu hum) v (hold v hv hvm) huv h1

end DiscEmbedding
