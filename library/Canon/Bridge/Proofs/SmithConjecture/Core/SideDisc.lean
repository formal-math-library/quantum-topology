/-
A side on which an invariant surface bounds a singular disc.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopInterior
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel

/-!
# The side of a surface on which it compresses

The band of an invariant surface in a periodic polyhedron is a product of the surface and an
interval. A loop which is essential in the surface is null-homotopic in the simply connected
polyhedron, so on one rim of the band some loop is essential in the rim and bounds a singular disc
in the polyhedron without the open band.

## Main results

* `SmithConjecture.IsInvariantSurface.exists_singular_disc`: the disc.
* `SmithConjecture.not_nullhomotopic_inclusion_levels`: its rim is essential in both rims
  together.
-/

open Set Topology Geometry
open scoped Manifold unitInterval

namespace SmithConjecture

open Canon

/-- A change of scale of an interval which carries one half to a given level. -/
theorem exists_levelScale {η r : ℝ} (hr : 0 < r) (hrη : r < η) :
    ∃ φ : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-η) η, (∀ s, |(φ s : ℝ)| < r ↔ |(s : ℝ)| < 1 / 2) ∧
      (∀ s : Ioo (-1 : ℝ) 1, |(s : ℝ)| = 1 / 2 → (φ s : ℝ) = 2 * r * s) ∧
      ∀ s : Ioo (-1 : ℝ) 1, (s : ℝ) = 0 → (φ s : ℝ) = 0 := by
  have hη : 0 < η := hr.trans hrη
  have hd : ∀ s : Ioo (-1 : ℝ) 1, 0 < r * |(s : ℝ)| + (η - r) * (1 - |(s : ℝ)|) := fun s ↦
    add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (sub_pos.2 hrη) (sub_pos.2 (abs_lt.2 s.2)))
  have he : ∀ u : Ioo (-η) η, 0 < r * (η - |(u : ℝ)|) + (η - r) * |(u : ℝ)| := fun u ↦
    add_pos_of_pos_of_nonneg (mul_pos hr (sub_pos.2 (abs_lt.2 u.2)))
      (mul_nonneg (sub_nonneg.2 hrη.le) (abs_nonneg _))
  have habs : ∀ s : Ioo (-1 : ℝ) 1,
      |η * r * s / (r * |(s : ℝ)| + (η - r) * (1 - |(s : ℝ)|))| =
        η * r * |(s : ℝ)| / (r * |(s : ℝ)| + (η - r) * (1 - |(s : ℝ)|)) := fun s ↦ by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hη, abs_of_pos hr, abs_of_pos (hd s)]
  have habs' : ∀ u : Ioo (-η) η,
      |(η - r) * u / (r * (η - |(u : ℝ)|) + (η - r) * |(u : ℝ)|)| =
        (η - r) * |(u : ℝ)| / (r * (η - |(u : ℝ)|) + (η - r) * |(u : ℝ)|) := fun u ↦ by
    rw [abs_div, abs_mul, abs_of_pos (sub_pos.2 hrη), abs_of_pos (he u)]
  have hto : ∀ s : Ioo (-1 : ℝ) 1,
      η * r * s / (r * |(s : ℝ)| + (η - r) * (1 - |(s : ℝ)|)) ∈ Ioo (-η) η := fun s ↦ by
    refine abs_lt.1 ?_
    rw [habs, div_lt_iff₀ (hd s)]
    nlinarith [mul_pos hη (mul_pos (sub_pos.2 hrη) (sub_pos.2 (abs_lt.2 s.2)))]
  have hinv : ∀ u : Ioo (-η) η,
      (η - r) * u / (r * (η - |(u : ℝ)|) + (η - r) * |(u : ℝ)|) ∈ Ioo (-1 : ℝ) 1 := fun u ↦ by
    refine abs_lt.1 ?_
    rw [habs', div_lt_one (he u)]
    nlinarith [mul_pos hr (sub_pos.2 (abs_lt.2 u.2))]
  refine ⟨{
    toFun := fun s ↦ ⟨_, hto s⟩
    invFun := fun u ↦ ⟨_, hinv u⟩
    left_inv := fun s ↦ Subtype.ext ?_
    right_inv := fun u ↦ Subtype.ext ?_
    continuous_toFun := Continuous.subtype_mk
      ((by fun_prop : Continuous fun s : Ioo (-1 : ℝ) 1 ↦ η * r * (s : ℝ)).div (by fun_prop)
        fun s ↦ (hd s).ne') _
    continuous_invFun := Continuous.subtype_mk
      ((by fun_prop : Continuous fun u : Ioo (-η) η ↦ (η - r) * (u : ℝ)).div (by fun_prop)
        fun u ↦ (he u).ne') _ }, fun s ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · show (η - r) * (η * r * s / _) / (r * (η - |η * r * (s : ℝ) / _|) +
      (η - r) * |η * r * (s : ℝ) / _|) = (s : ℝ)
    have := (hd s).ne'
    have := (sub_pos.2 hrη).ne'
    rw [habs, show ∀ D : ℝ, D ≠ 0 → D = r * |(s : ℝ)| + (η - r) * (1 - |(s : ℝ)|) →
      r * (η - η * r * |(s : ℝ)| / D) + (η - r) * (η * r * |(s : ℝ)| / D) = η * r * (η - r) / D from
        fun D hD e ↦ by field_simp; rw [e]; ring]
    · field_simp
    · assumption
    · rfl
  · show η * r * ((η - r) * u / _) / (r * |(η - r) * (u : ℝ) / _| +
      (η - r) * (1 - |(η - r) * (u : ℝ) / _|)) = (u : ℝ)
    have := (he u).ne'
    have := (sub_pos.2 hrη).ne'
    rw [habs', show ∀ D : ℝ, D ≠ 0 → D = r * (η - |(u : ℝ)|) + (η - r) * |(u : ℝ)| →
      r * ((η - r) * |(u : ℝ)| / D) + (η - r) * (1 - (η - r) * |(u : ℝ)| / D) =
        (η - r) * r * η / D from fun D hD e ↦ by field_simp; rw [e]; ring]
    · field_simp
    · assumption
    · rfl
  · show |η * r * (s : ℝ) / _| < r ↔ _
    rw [habs, div_lt_iff₀ (hd s)]
    constructor
    · intro h
      by_contra! h'
      nlinarith [mul_le_mul_of_nonneg_left h' (mul_nonneg hr.le (sub_nonneg.2 hrη.le))]
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h (mul_pos hr (sub_pos.2 hrη))]
  · show η * r * (s : ℝ) / _ = _
    rw [hs, div_eq_iff (by positivity)]
    ring
  · show η * r * (s : ℝ) / _ = _
    simp [hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E}

omit [FiniteDimensional ℝ E] in
/-- The points of a periodic polyhedron have small simply connected neighbourhoods. -/
theorem IsPeriodicPolyhedron.exists_simplyConnected_nhds (h : IsPeriodicPolyhedron K g p)
    (x : K.space) {O : Set K.space} (hO : O ∈ 𝓝 x) :
    ∃ N : Set K.space, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  have hchart : ∀ y : K.space, ∃ c : OpenPartialHomeomorph K.space (EuclideanSpace ℝ (Fin 3)),
      y ∈ c.source := fun y ↦
    (manifoldInterior_space_eq_univ h.manifold h.boundary_eq).superset (mem_univ y)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space :=
    { atlas := univ
      chartAt := fun y ↦ (hchart y).choose
      mem_chart_source := fun y ↦ (hchart y).choose_spec
      chart_mem_atlas := fun _ ↦ mem_univ _ }
  obtain ⟨U, hU, hUo, hxU, hUs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) x O hO
  exact ⟨U, hUo, hxU, hU, hUs⟩

/-- **A singular disc on one side.** If a loop of an invariant surface is not null-homotopic in
it, then on one rim of the band of width `r` some loop is not null-homotopic in the rim and bounds
a singular disc in the polyhedron without the open band. -/
theorem IsInvariantSurface.exists_singular_disc (hS : IsInvariantSurface K g p P S) {η r : ℝ}
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) (hr : 0 < r) (hrη : r < η) {a : S} {q : Path a a}
    (hq : ¬ q.Homotopic (Path.refl a)) :
    ∃ t, (t = r ∨ t = -r) ∧ ∃ (f : (Fin 2 → ℝ) → E)
        (γ : C(plSphere 1, {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t})),
      Continuous f ∧
      (∀ w, f w ∈ K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) ∧
      (∀ w : plSphere 1, f w = γ w) ∧ ¬ γ.Nullhomotopic := by
  classical
  have hη : 0 < η := hr.trans hrη
  have hK := hS.polyhedron.finite
  obtain ⟨U, hU, hSU⟩ := hS.exists_isOpen
  have hlev : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ (hSU.subset hy).2
  have h0 : ∀ y ∈ S, |vertexMap K P y| < η := fun y hy ↦ by rwa [(hlev y hy).2, abs_zero]
  have hη0 : |(0 : ℝ)| < η := by rwa [abs_zero]
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have : SimplyConnectedSpace K.space := hS.polyhedron.simplyConnected
  obtain ⟨φ, hφlt, hφhalf, hφ0⟩ := exists_levelScale hr hrη
  have hflow : ∀ (z : S) (u : Ioo (-η) η), levelFlow K P z u ∈ levelBand K P η S ∧
      vertexMap K P (levelFlow K P z u) = u ∧ levelFlow K P (levelFlow K P z u) 0 = z := by
    intro z u
    have hu : |(u : ℝ)| < η := abs_lt.2 u.2
    refine ⟨levelFlow_mem_levelBand hP z.2 (hlev z z.2).1 (hlev z z.2).2 hu,
      (levelFlow_spec hP (hlev z z.2).1 (h0 z z.2) hu).2.1, ?_⟩
    rw [levelFlow_levelFlow hP (hlev z z.2).1 (h0 z z.2) hu, ← (hlev z z.2).2, levelFlow_self]
  have hcont := continuousOn_levelFlow hP hK
  have hk : ContinuousOn (vertexMap K P) K.space := (isPiecewiseAffineOn_vertexMap hK P).1
  -- the band is the product of the surface and an interval
  let e : S × Ioo (-η) η ≃ₜ levelBand K P η S :=
    { toFun := fun z ↦ ⟨levelFlow K P z.1 z.2, (hflow z.1 z.2).1⟩
      invFun := fun y ↦ (⟨levelFlow K P y 0, y.2.2.2⟩, ⟨vertexMap K P y, abs_lt.1 y.2.2.1⟩)
      left_inv := fun z ↦ Prod.ext (Subtype.ext (hflow z.1 z.2).2.2)
        (Subtype.ext (hflow z.1 z.2).2.1)
      right_inv := fun y ↦ Subtype.ext <| by
        show levelFlow K P (levelFlow K P y 0) (vertexMap K P y) = y.1
        rw [levelFlow_levelFlow hP y.2.1 y.2.2.1 hη0, levelFlow_self]
      continuous_toFun := (hcont.comp_continuous
        (f := fun z : S × Ioo (-η) η ↦ ((z.1 : E), (z.2 : ℝ))) (by fun_prop)
        fun z ↦ ⟨⟨(hlev z.1 z.1.2).1, h0 z.1 z.1.2⟩, trivial⟩).subtype_mk _
      continuous_invFun := ((hcont.comp_continuous
          (f := fun y : levelBand K P η S ↦ ((y : E), (0 : ℝ))) (by fun_prop)
          fun y ↦ ⟨⟨y.2.1, y.2.2.1⟩, trivial⟩).subtype_mk _).prodMk
        ((hk.comp_continuous continuous_subtype_val fun y ↦ y.2.1).subtype_mk _) }
  have hopen : IsOpen (Subtype.val ⁻¹' levelBand K P η S : Set K.space) := by
    have hD : IsOpen {y : K.space | |vertexMap K P y| < η} :=
      isOpen_lt (hk.comp_continuous continuous_subtype_val fun y ↦ y.2).abs continuous_const
    convert ((hcont.comp (f := fun y : K.space ↦ ((y : E), (0 : ℝ))) (by fun_prop)
      fun y (hy : |vertexMap K P y| < η) ↦ ⟨⟨y.2, hy⟩, trivial⟩).isOpen_inter_preimage hD hU)
      using 1
    ext y
    exact ⟨fun hy ↦ ⟨hy.2.1, (hSU.subset hy.2.2).1⟩, fun hy ↦ ⟨y.2, hy.1, hSU.superset
      ⟨hy.2, levelFlow_mem hP y.2 hy.1 hη0, (levelFlow_spec hP y.2 hy.1 hη0).2.1⟩⟩⟩
  have hsub : levelBand K P η S ⊆ K.space := fun x hx ↦ hx.1
  let c : S × Ioo (-1 : ℝ) 1 → K.space := fun z ↦ Set.inclusion hsub (e (z.1, φ z.2))
  have hc : IsOpenEmbedding c :=
    (IsOpenEmbedding.inclusion hsub hopen).comp
      (e.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap φ.isOpenEmbedding))
  have hcl : IsClosed (c '' {z | |(z.2 : ℝ)| ≤ 1 / 2}) := by
    have hcpt : IsCompact (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2) : Set (Ioo (-1 : ℝ) 1)) :=
      Subtype.isCompact_iff.2 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2
          (Icc_subset_Ioo (by norm_num) (by norm_num))]
        exact isCompact_Icc)
    rw [show {z : S × Ioo (-1 : ℝ) 1 | |(z.2 : ℝ)| ≤ 1 / 2} =
      univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)) by ext z; simp [abs_le]]
    exact ((isCompact_univ.prod hcpt).image hc.continuous).isClosed
  let ι : C(S, K.space) :=
    ⟨fun z ↦ ⟨z, (hlev z z.2).1⟩, continuous_subtype_val.subtype_mk _⟩
  have hι : ∀ z, ι z = c (z, ⟨0, by norm_num⟩) := fun z ↦ Subtype.ext <| by
    show (z : E) = levelFlow K P z (φ ⟨0, by norm_num⟩ : ℝ)
    rw [hφ0 _ rfl, ← (hlev z z.2).2, levelFlow_self]
  have hιa : ¬ Function.Injective (FundamentalGroup.map ι a) := by
    rw [fundamentalGroup_map_injective_iff]
    exact fun hinj ↦ hq (Path.Homotopic.Quotient.eq.1 (hinj (Path.Homotopic.Quotient.mk q)
      (Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _))))
  obtain ⟨y, ε, hε, hy⟩ := exists_side_not_injective hc hcl
    (fun x O hO ↦ hS.polyhedron.exists_simplyConnected_nhds x hO) ι hι hιa
  let t : Ioo (-1 : ℝ) 1 := ⟨ε / 2, abs_lt.1 (by rw [abs_div, hε, abs_two]; norm_num)⟩
  have ht : |(t : ℝ)| = 1 / 2 := by simp [t, abs_div, hε]
  let Pt : C(S, ↥(c '' {z | |(z.2 : ℝ)| < |(t : ℝ)|})ᶜ) :=
    ⟨fun z ↦ ⟨c (z, t), fun ⟨w, hw, e'⟩ ↦ (lt_irrefl |(t : ℝ)|) (by
      rwa [hc.injective e'] at hw)⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hεε : ε * (ε / 2) = 1 / 2 := by
    rw [← mul_div_assoc, ← abs_mul_abs_self ε, hε, one_mul]
  have hbad := hy t (by rw [hεε]; norm_num) hεε.le Pt fun z ↦ rfl
  rw [fundamentalGroup_map_injective_iff] at hbad
  push Not at hbad
  obtain ⟨l, hl, hl1⟩ := hbad
  induction l using Path.Homotopic.Quotient.ind with | mk l =>
  obtain ⟨f, γ, hfγ, hγ, -, -⟩ := exists_square_of_map_homotopic_refl (P := Pt) (q := l)
    (Path.Homotopic.Quotient.eq.1 hl) fun h' ↦ hl1 (Path.Homotopic.Quotient.eq.2 h')
  have hφt : (φ t : ℝ) = ε * r := by
    rw [hφhalf t ht]
    show 2 * r * (ε / 2) = ε * r
    ring
  let toRim : C(S, {x | x ∈ levelBand K P η S ∧ vertexMap K P x = ε * r}) :=
    ⟨fun z ↦ ⟨e (z, φ t), (e (z, φ t)).2, (hflow z (φ t)).2.1.trans hφt⟩,
      (continuous_subtype_val.comp (e.continuous.comp (by fun_prop))).subtype_mk _⟩
  let back : C({x | x ∈ levelBand K P η S ∧ vertexMap K P x = ε * r}, S) :=
    ⟨fun x ↦ (e.symm ⟨x, x.2.1⟩).1, continuous_fst.comp
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  refine ⟨ε * r, ?_, fun w ↦ ((f w).1 : E), toRim.comp γ,
    continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous),
    fun w ↦ ⟨(f w).1.2, fun ⟨hwb, hwr⟩ ↦ ?_⟩, fun w ↦ ?_, fun hn ↦ hγ ?_⟩
  · rcases (abs_eq zero_le_one).1 hε with h | h <;> simp [h]
  · set x : levelBand K P η S := ⟨(f w).1, hwb⟩
    refine (f w).2 ⟨((e.symm x).1, φ.symm (e.symm x).2), ?_, Subtype.ext ?_⟩
    · show |(φ.symm (e.symm x).2 : ℝ)| < |(t : ℝ)|
      rw [ht, ← hφlt, φ.apply_symm_apply]
      exact hwr
    · show (e ((e.symm x).1, φ (φ.symm (e.symm x).2)) : E) = x
      rw [φ.apply_symm_apply, Prod.mk.eta, e.apply_symm_apply]
  · show ((f w).1 : E) = _
    rw [hfγ w]
    rfl
  · have hback : back.comp toRim = ContinuousMap.id S := ContinuousMap.ext fun z ↦ by
      show (e.symm ⟨(e (z, φ t) : E), _⟩).1 = z
      rw [Subtype.coe_eta, e.symm_apply_apply]
    have := hn.comp_right back
    rwa [← ContinuousMap.comp_assoc, hback, ContinuousMap.id_comp] at this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two levels of a continuous function are apart, so a loop of one which is not null-homotopic
in it is not null-homotopic in a set of points of either level. -/
theorem not_nullhomotopic_inclusion_levels {X : Set E} {k : E → ℝ} (hk : ContinuousOn k X)
    {s t : ℝ} (hst : s ≠ t) {A B : Set E} (hA : A = {x | x ∈ X ∧ k x = s})
    (hB : B ⊆ {x | x ∈ X ∧ (k x = s ∨ k x = t)}) (hAB : A ⊆ B) {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {γ : C(Y, A)} (hγ : ¬ γ.Nullhomotopic) :
    ¬ ((⟨Set.inclusion hAB, continuous_inclusion hAB⟩ : C(A, B)).comp γ).Nullhomotopic := by
  rintro ⟨b, ⟨H⟩⟩
  have hlev : ∀ z : I × Y, k (H z) = s := fun z ↦ by
    have hpath : Continuous fun u : I ↦ k (H (u, z.2)) :=
      hk.comp_continuous (continuous_subtype_val.comp (H.continuous.comp (by fun_prop)))
        fun u ↦ (hB (H (u, z.2)).2).1
    have h0 : k (H (0, z.2)) = s := by
      rw [H.apply_zero]
      exact (hA.subset (γ z.2).2).2
    rcases (hB (H z).2).2 with h | h
    · exact h
    · exfalso
      -- a value strictly between the two levels is not taken
      have hmid : (s + t) / 2 ∈ Set.uIcc s t :=
        Set.mem_uIcc.2 ((le_total s t).imp (fun h' ↦ ⟨by linarith, by linarith⟩)
          fun h' ↦ ⟨by linarith, by linarith⟩)
      obtain ⟨v, hv⟩ := mem_range.1
        ((isPreconnected_range hpath).ordConnected.uIcc_subset ⟨0, h0⟩ ⟨z.1, h⟩ hmid)
      rcases (hB (H (v, z.2)).2).2 with e | e <;> exact hst (by linarith)
  have hmem : ∀ z : I × Y, (H z : E) ∈ A := fun z ↦ hA.superset ⟨(hB (H z).2).1, hlev z⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine hγ ⟨⟨b, by simpa [H.apply_one y] using hmem (1, y)⟩, ⟨{
    toFun := fun z ↦ ⟨H z, hmem z⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun w ↦ Subtype.ext (show (H (0, w) : E) = γ w by rw [H.apply_zero]; rfl)
    map_one_left := fun w ↦ Subtype.ext (show (H (1, w) : E) = b by rw [H.apply_one]; rfl) }⟩⟩

end SmithConjecture
