/-
Where the set of a graph clasper runs through a disk-leaf: coordinates in which the disk-leaf is
a plane and the set is a line across it, and the disk-leaf as a surface around such a point.
-/
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.YTree
import Canon.Lemmas.Clasper.IncidenceGraph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The crossings of a disk-leaf with the set of a graph clasper

The star chart of a disk-leaf of a graph clasper for `γ` is injective, and `γ` meets its domain
in the vertical segments over finitely many points near the centre.  Around each point in which
the disk-leaf meets `γ` the chart therefore gives coordinates in which the disk-leaf is the plane
of height `0` and `γ` is the vertical axis, and the disk-leaf is there a surface without
boundary.

## Main results

* `Clasper.IsAtlas.injOn_diskLeafDomain`: the star chart of a disk-leaf is injective.
* `Clasper.GraphClasper.exists_crossing_coordinates`: coordinates around a point of a disk-leaf
  on `γ` in which the disk-leaf is a plane and `γ` is a line across it.
* `Clasper.GraphClasper.exists_openPartialHomeomorph_of_mem_inter`: around a point on `γ`, a
  disk-leaf is homeomorphic to an open subset of the plane.
* `Clasper.exists_mem_of_forall_inter_eq_singleton`: while a compact set moves and meets the
  union of two disjoint closed sets in one point, this point stays in the same of the two sets.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Following a crossing -/

/-- **Following a crossing.**  Let a compact set `K` move by a family of maps `f t`, continuous in
`t ∈ [0, 1]` and the point together, and let `A` and `B` be disjoint closed sets.  If at every
time the image of `K` meets `A ∪ B` in exactly one point, and at time `0` this point lies in `A`,
then it lies in `A` at time `1`. -/
theorem exists_mem_of_forall_inter_eq_singleton {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : ℝ → X → X}
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K)) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p, f t '' K ∩ (A ∪ B) = {p})
    (h0 : (f 0 '' K ∩ A).Nonempty) : (f 1 '' K ∩ A).Nonempty := by
  have hcl : ∀ C : Set X, IsClosed C →
      IsClosed {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (f t '' K ∩ C).Nonempty} := by
    intro C hC
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hf C hC
    have hcomp : IsCompact ((Icc (0 : ℝ) 1 ×ˢ K) ∩ u) := (isCompact_Icc.prod hK).inter_right hu
    have e : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (f t '' K ∩ C).Nonempty} =
        Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ K) ∩ u) := by
      rw [inter_comm, ← hu']
      ext t
      constructor
      · rintro ⟨ht, _, ⟨x, hx, rfl⟩, hxC⟩
        exact ⟨(t, x), ⟨hxC, ht, hx⟩, rfl⟩
      · rintro ⟨⟨t', x⟩, ⟨hxC, ht, hx⟩, rfl⟩
        exact ⟨ht, _, ⟨x, hx, rfl⟩, hxC⟩
    rw [e]
    exact (hcomp.image continuous_fst).isClosed
  have hcov : Icc (0 : ℝ) 1 ⊆ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (f t '' K ∩ A).Nonempty} ∪
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (f t '' K ∩ B).Nonempty} := by
    intro t ht
    obtain ⟨p, hp⟩ := h t ht
    have hp' : p ∈ f t '' K ∩ (A ∪ B) := by rw [hp]; exact mem_singleton p
    rcases hp'.2 with hpA | hpB
    · exact Or.inl ⟨ht, p, hp'.1, hpA⟩
    · exact Or.inr ⟨ht, p, hp'.1, hpB⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  rcases hcov h11 with h1 | h1
  · exact h1.2
  · exfalso
    obtain ⟨t, ht, htA, htB⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hcl A hA)
      (hcl B hB) hcov ⟨0, h01, h01, h0⟩ ⟨1, h11, h1⟩
    obtain ⟨p, hp⟩ := h t ht
    obtain ⟨a, haK, haA⟩ := htA.2
    obtain ⟨b, hbK, hbB⟩ := htB.2
    have ha : a = p := by
      have : a ∈ f t '' K ∩ (A ∪ B) := ⟨haK, Or.inl haA⟩
      rw [hp] at this
      exact this
    have hb : b = p := by
      have : b ∈ f t '' K ∩ (A ∪ B) := ⟨hbK, Or.inr hbB⟩
      rw [hp] at this
      exact this
    exact Set.disjoint_left.1 hAB haA (ha.trans hb.symm ▸ hbB)

/-! ### The standard model -/

/-- The coordinates around the point of height `0` over `ζ₀`, scaled by `r` in the plane. -/
def crossChart (ζ₀ : ℂ) (r : ℝ) (q : ℝ × ℂ) : ℝ × ℂ := (q.1, ζ₀ + r • q.2)

/-- The scaled coordinates are smooth. -/
theorem contMDiff_crossChart (ζ₀ : ℂ) (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (crossChart ζ₀ r) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, ζ₀ + r • q.2) :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul r))
  exact h.contMDiff

/-- The scaled coordinates are injective. -/
theorem injective_crossChart (ζ₀ : ℂ) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (crossChart ζ₀ r) := by
  intro q q' h
  have h1 : (crossChart ζ₀ r q).1 = (crossChart ζ₀ r q').1 := congrArg Prod.fst h
  have h2 : (crossChart ζ₀ r q).2 = (crossChart ζ₀ r q').2 := congrArg Prod.snd h
  exact Prod.ext h1 (smul_right_injective ℂ hr (add_left_cancel h2))

/-- The differential of the scaled coordinates is bijective. -/
theorem bijective_mfderiv_crossChart (ζ₀ : ℂ) {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (crossChart ζ₀ r) q) := by
  let L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr))
  have hc : crossChart ζ₀ r = fun q : ℝ × ℂ => L q + ((0 : ℝ), ζ₀) := by
    funext q
    refine Prod.ext ?_ ?_
    · show q.1 = q.1 + 0
      rw [add_zero]
    · show ζ₀ + r • q.2 = r • q.2 + ζ₀
      rw [add_comm]
  have hd : HasFDerivAt (crossChart ζ₀ r) (L : ℝ × ℂ →L[ℝ] ℝ × ℂ) q := by
    rw [hc]
    exact L.hasFDerivAt.add_const _
  rw [mfderiv_eq_fderiv, hd.fderiv]
  exact L.bijective

/-- The scaled coordinates map the open unit ball into the domain of the star chart of a
disk-leaf, if the centre `ζ₀` is at distance less than `1/2` from the origin and the scale is at
most `1`. -/
theorem crossChart_mem_diskLeafDomain {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ < 1 / 2) {r : ℝ} (h0 : 0 < r)
    (h1 : r ≤ 1) {q : ℝ × ℂ} (hq : q ∈ Metric.ball (0 : ℝ × ℂ) 1) :
    crossChart ζ₀ r q ∈ diskLeafDomain ∧ ‖(crossChart ζ₀ r q).2‖ ≤ 2 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq
  have h2 : ‖ζ₀ + r • q.2‖ < 3 / 2 := by
    calc ‖ζ₀ + r • q.2‖ ≤ ‖ζ₀‖ + ‖r • q.2‖ := norm_add_le _ _
      _ = ‖ζ₀‖ + r * ‖q.2‖ := by rw [norm_smul, Real.norm_of_nonneg h0.le]
      _ < 3 / 2 := by nlinarith [norm_nonneg q.2, hq.2]
  exact ⟨Or.inl ⟨hq.1, h2.trans (by norm_num)⟩, h2.le.trans (by norm_num)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-! ### The chart of a disk-leaf -/

/-- The star chart of a disk-leaf is injective on its whole domain: a disk-leaf has one place
for an end of an edge, so that no two parts of its chart are identified. -/
theorem IsAtlas.injOn_diskLeafDomain (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (d : Fin nd) : InjOn (χ (Sum.inr (Sum.inl d))) diskLeafDomain := by
  intro p hp p' hp' hpp'
  rcases (h.2.2.2.2.2.2.1 (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inl d)) p p' hp hp').1 hpp' with
    ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
  · exact e
  · exfalso
    refine hxy (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm) ?_)
    rcases x with a | a | ⟨a, i⟩ <;> rcases y with b | b | ⟨b, j⟩ <;>
      simp_all [endConstituent]

/-- The points in which a disk-leaf meets `γ` are the images of the points of height `0` over
the finitely many points of the plane which describe `γ` in the chart of the disk-leaf. -/
theorem IsAtlas.exists_of_mem_diskLeaf_inter
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (d : Fin nd) {F : Finset ℂ}
    (hγ : ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) {x : M}
    (hx : x ∈ diskLeaf d ∩ γ) : ∃ ζ₀ ∈ F, x = χ (Sum.inr (Sum.inl d)) (0, ζ₀) := by
  obtain ⟨hxD, hxγ⟩ := hx
  rw [h.2.2.2.1 d] at hxD
  obtain ⟨p, hp, rfl⟩ := hxD
  refine ⟨p.2, (hγ p (stdDisc_subset_diskLeafDomain hp)).1 hxγ, ?_⟩
  have : p = (0, p.2) := Prod.ext hp.1 rfl
  rw [← this]

/-- **Coordinates at a crossing.**  Around the point of a disk-leaf over a point `ζ₀` at which
`γ` runs through its chart there are coordinates in which the disk-leaf is the plane of height
`0` and `γ` is the vertical axis: a smooth injective map of the open unit ball of `ℝ × ℂ` with
bijective differentials. -/
theorem IsAtlas.exists_crossing_coordinates
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (d : Fin nd) {F : Finset ℂ}
    (hF : ∀ ζ ∈ F, ‖ζ‖ < 1 / 2)
    (hγ : ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ F) :
    ∃ κ : ℝ × ℂ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ κ (Metric.ball 0 1) ∧
      InjOn κ (Metric.ball 0 1) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I κ q)) ∧
      κ 0 = χ (Sum.inr (Sum.inl d)) (0, ζ₀) ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, (κ q ∈ diskLeaf d ↔ q.1 = 0) ∧ (κ q ∈ γ ↔ q.2 = 0) := by
  -- a scale below which `ζ₀` is the only point of `F`
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ζ ∈ F, ‖ζ - ζ₀‖ < r → ζ = ζ₀ := by
    have hcl : IsClosed ((F.erase ζ₀ : Finset ℂ) : Set ℂ) := (Finset.finite_toSet _).isClosed
    have hmem : ζ₀ ∈ ((F.erase ζ₀ : Finset ℂ) : Set ℂ)ᶜ := by
      simp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl ζ₀ hmem
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun ζ hζ hlt => ?_⟩
    by_contra hne
    have h1 : ζ ∈ Metric.ball ζ₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hlt.trans_le (min_le_left _ _)
    exact hball h1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hζ⟩))
  have hζ₀' := hF ζ₀ hζ₀
  set c := Sum.inr (Sum.inl d) with hc
  have hdom : ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, crossChart ζ₀ r q ∈ diskLeafDomain := fun q hq =>
    (crossChart_mem_diskLeafDomain hζ₀' hr0 hr1 hq).1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c ∘ crossChart ζ₀ r) (Metric.ball 0 1) :=
    (h.1 c).comp (contMDiff_crossChart ζ₀ r).contMDiffOn hdom
  refine ⟨χ c ∘ crossChart ζ₀ r, hsm, ?_, ?_, ?_, ?_⟩
  · exact (h.injOn_diskLeafDomain d).comp (injective_crossChart ζ₀ hr0.ne').injOn hdom
  · intro q hq
    obtain ⟨A, hA, -⟩ := (h.2.1 c _ (hdom q hq)).2
    have hχ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (χ c) (crossChart ζ₀ r q) :=
      ((h.1 c).contMDiffAt (isOpen_diskLeafDomain.mem_nhds (hdom q hq))).mdifferentiableAt
        (by simp)
    have hcc : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (crossChart ζ₀ r) q :=
      (contMDiff_crossChart ζ₀ r).contMDiffAt.mdifferentiableAt (by simp)
    rw [mfderiv_comp q hχ hcc, ContinuousLinearMap.coe_comp]
    refine Function.Bijective.comp ?_ (bijective_mfderiv_crossChart ζ₀ hr0.ne' q)
    have : ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) I (χ c) (crossChart ζ₀ r q)) = ⇑A :=
      funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  · show χ c (crossChart ζ₀ r 0) = _
    have : crossChart ζ₀ r 0 = (0, ζ₀) := by
      simp [crossChart]
    rw [this]
  · intro q hq
    have hq' := crossChart_mem_diskLeafDomain hζ₀' hr0 hr1 hq
    constructor
    · show χ c (crossChart ζ₀ r q) ∈ diskLeaf d ↔ _
      rw [h.2.2.2.1 d]
      constructor
      · rintro ⟨p, hp, hpq⟩
        have := h.injOn_diskLeafDomain d (stdDisc_subset_diskLeafDomain hp) hq'.1 hpq
        rw [this] at hp
        exact hp.1
      · intro hq1
        have hq0 : crossChart ζ₀ r q = (0, (crossChart ζ₀ r q).2) := Prod.ext hq1 rfl
        exact ⟨_, hq0 ▸ stdDisc_mem_of_norm_le_two hq'.2, rfl⟩
    · show χ c (crossChart ζ₀ r q) ∈ γ ↔ _
      rw [hγ _ hq'.1]
      show ζ₀ + r • q.2 ∈ F ↔ _
      constructor
      · intro hmem
        have hlt : ‖ζ₀ + r • q.2 - ζ₀‖ < r := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
          rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq
          nlinarith [hq.2]
        have h3 := hr _ hmem hlt
        have h4 : r • q.2 = 0 := by
          have : ζ₀ + r • q.2 = ζ₀ + 0 := by rw [h3, add_zero]
          exact add_left_cancel this
        exact (smul_eq_zero.1 h4).resolve_left hr0.ne'
      · intro hq2
        rw [hq2, smul_zero, add_zero]
        exact hζ₀

/-- Around the point of height `0` over a point `ζ₀` of the open unit disc, a disk-leaf is
homeomorphic to an open subset of the plane: the chart of the disk-leaf restricts to a
homeomorphism of the open unit disc onto an open subset of the disk-leaf. -/
theorem IsAtlas.exists_openPartialHomeomorph_diskLeaf
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (d : Fin nd) {ζ₀ : ℂ}
    (hζ₀ : ‖ζ₀‖ < 1) {x : M} (hx : x ∈ diskLeaf d)
    (hxζ : x = χ (Sum.inr (Sum.inl d)) (0, ζ₀)) :
    ∃ e : OpenPartialHomeomorph (diskLeaf d) ℂ, (⟨x, hx⟩ : diskLeaf d) ∈ e.source := by
  set c : Fin nl ⊕ Fin nd ⊕ Fin nn := Sum.inr (Sum.inl d) with hc
  have hdisc : ∀ ζ : Metric.ball (0 : ℂ) 1, ((0 : ℝ), (ζ : ℂ)) ∈ stdDisc := fun ζ =>
    stdDisc_mem_of_norm_le_two ((mem_ball_zero_iff.1 ζ.2).le.trans (by norm_num))
  have hD : diskLeaf d = χ c '' stdDisc := h.2.2.2.1 d
  let φ : Metric.ball (0 : ℂ) 1 → diskLeaf d := fun ζ =>
    ⟨χ c (0, (ζ : ℂ)), by rw [hD]; exact ⟨_, hdisc ζ, rfl⟩⟩
  have hcont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact (h.1 c).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val)
      fun ζ => stdDisc_subset_diskLeafDomain (hdisc ζ)
  have hinj : Function.Injective φ := by
    intro ζ ζ' hζ
    have h1 : χ c (0, (ζ : ℂ)) = χ c (0, (ζ' : ℂ)) := congrArg Subtype.val hζ
    have h2 := h.injOn_diskLeafDomain d (stdDisc_subset_diskLeafDomain (hdisc ζ))
      (stdDisc_subset_diskLeafDomain (hdisc ζ')) h1
    exact Subtype.ext (congrArg Prod.snd h2)
  have hopen : IsOpenMap φ := by
    intro W hW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    set U : Set (ℝ × ℂ) := {p | |p.1| < 1 ∧ p.2 ∈ W' ∩ Metric.ball (0 : ℂ) 1} with hU
    have hUo : IsOpen U :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((hW'.inter Metric.isOpen_ball).preimage continuous_snd)
    have hUD : U ⊆ chartDomain c := fun p hp =>
      Or.inl ⟨hp.1, (mem_ball_zero_iff.1 hp.2.2).trans (by norm_num)⟩
    have e : φ '' (Subtype.val ⁻¹' W') = Subtype.val ⁻¹' (χ c '' U) := by
      ext y
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨(0, (ζ : ℂ)), ⟨by simp, hζ, ζ.2⟩, rfl⟩
      · rintro ⟨p, hp, hpy⟩
        obtain ⟨p', hp', hp'y⟩ := (Set.ext_iff.1 hD y.1).1 y.2
        have h1 := h.injOn_diskLeafDomain d (hUD hp) (stdDisc_subset_diskLeafDomain hp')
          (hpy.trans hp'y.symm)
        have h2 : p.1 = 0 := by rw [h1]; exact hp'.1
        refine ⟨⟨p.2, hp.2.2⟩, hp.2.1, Subtype.ext ?_⟩
        show χ c (0, p.2) = y
        rw [← hpy, ← h2]
    rw [e]
    exact (h.isOpen_image c hUo hUD).preimage continuous_subtype_val
  have hemb : Topology.IsOpenEmbedding φ :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  refine ⟨(hemb.toOpenPartialHomeomorph φ).symm.trans
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), ?_⟩
  have hmem : (⟨x, hx⟩ : diskLeaf d) = φ ⟨ζ₀, mem_ball_zero_iff.2 hζ₀⟩ := Subtype.ext hxζ
  rw [hmem]
  simp

namespace GraphClasper

/-- A disk-leaf of a graph clasper is compact. -/
theorem isCompact_diskLeaf (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) :
    IsCompact (G.diskLeaf d) := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  rw [hA.2.2.2.1 d]
  exact isCompact_stdDisc.image_of_continuousOn
    ((hA.1 _).continuousOn.mono stdDisc_subset_diskLeafDomain)

/-- **A disk-leaf crosses `γ` transversely.**  Around every point in which a disk-leaf of a graph
clasper for `γ` meets `γ` there are coordinates in which the disk-leaf is the plane of height
`0` and `γ` is the vertical axis: a smooth injective map `κ` of the open unit ball of `ℝ × ℂ`
into the manifold, with bijective differentials, which sends the origin to the point. -/
theorem exists_crossing_coordinates (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) {x : M}
    (hx : x ∈ G.diskLeaf d ∩ γ) :
    ∃ κ : ℝ × ℂ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ κ (Metric.ball 0 1) ∧
      InjOn κ (Metric.ball 0 1) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I κ q)) ∧
      κ 0 = x ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, (κ q ∈ G.diskLeaf d ↔ q.1 = 0) ∧ (κ q ∈ γ ↔ q.2 = 0) := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  obtain ⟨F, hF, hγ⟩ := hA.2.2.2.2.2.2.2.2.2 d
  obtain ⟨ζ₀, hζ₀, rfl⟩ := hA.exists_of_mem_diskLeaf_inter d hγ hx
  exact hA.exists_crossing_coordinates d hF hγ hζ₀

/-- Around every point in which a disk-leaf of a graph clasper for `γ` meets `γ`, the disk-leaf
is homeomorphic to an open subset of the plane. -/
theorem exists_openPartialHomeomorph_of_mem_inter (G : GraphClasper o γ)
    (d : Fin G.numDiskLeaves) {x : M} (hx : x ∈ G.diskLeaf d ∩ γ) :
    ∃ e : OpenPartialHomeomorph (G.diskLeaf d) ℂ, (⟨x, hx.1⟩ : G.diskLeaf d) ∈ e.source := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  obtain ⟨F, hF, hγ⟩ := hA.2.2.2.2.2.2.2.2.2 d
  obtain ⟨ζ₀, hζ₀, hxζ⟩ := hA.exists_of_mem_diskLeaf_inter d hγ hx
  exact hA.exists_openPartialHomeomorph_diskLeaf d ((hF ζ₀ hζ₀).trans (by norm_num)) hx.1 hxζ

end GraphClasper

end Clasper
