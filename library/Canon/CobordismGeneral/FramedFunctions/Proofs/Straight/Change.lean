import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Box

/-!
# Changes supported in a box

A small function of the coordinates of a box, supported in a compact part of it, is extended by a
cut-off to a change of the last time of the ambient coordinates with bounds proportional to those
of the function, and a function of the coordinates there is a function on the members.

## Main definitions

* `CobordismGeneral.FramedFunctions.StraightBox.image`: the points of a set of coordinates.

## Main results

* `CobordismGeneral.FramedFunctions.StraightBox.exists_change`: the change of the last time.
* `CobordismGeneral.FramedFunctions.StraightBox.exists_valueChange`: functions on the members.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {D : FieldType (n + 1)}
  {R : FrameReading D} {x : StructuredFamily (fieldStructure D) m k b}
  {W : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}

/-- The points with coordinates in a set. -/
def StraightBox.image (B : StraightBox x W ξ)
    (Z : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)) :
    Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len) :=
  (fun z ↦ (B.chart z, z.2)) '' Z

/-- The points with coordinates in a compact part form a compact set. -/
theorem StraightBox.isCompact_image (B : StraightBox x W ξ)
    {Z : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)} (hZ : IsCompact Z)
    (hZB : Z ⊆ B.source) : IsCompact (B.image Z) :=
  hZ.image_of_continuousOn
    ((B.isSmoothAlongFibres_chart.continuousOn.mono hZB).prodMk continuousOn_snd)

/-- A point of a member in a box has coordinates in a set exactly when it is one of its points. -/
theorem StraightBox.mem_image_iff (B : StraightBox x W ξ)
    {Z : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)} (hZB : Z ⊆ B.source)
    {p : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hp : p ∈ B.domain)
    (hpx : inclPoint N p ∈ x.family.total) : p ∈ B.image Z ↔ (ξ p, p.2) ∈ Z := by
  refine ⟨?_, fun h ↦ ⟨_, h, Prod.ext (B.chart_coord p hp hpx).2 rfl⟩⟩
  rintro ⟨z, hz, rfl⟩
  rwa [B.coord_chart z (hZB hz)]

/-- A cut-off times a function of coordinates defined near its support is smooth along fibres. -/
theorem isSmoothAlongFibres_mul_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type} [TopologicalSpace P] {U : Set (E × P)}
    (hU : IsOpen U) {κ : E × P → ℝ} (hκ : IsSmoothAlongFibres κ univ) (hκU : tsupport κ ⊆ U)
    {φ : E × P → F} (hφ : IsSmoothAlongFibres φ U) {h : F × P → ℝ}
    (hh : IsSmoothAlongFibres h univ) :
    IsSmoothAlongFibres (fun q ↦ κ q * h (φ q, q.2)) univ :=
  IsSmoothAlongFibres.of_local fun q _ ↦ by
    by_cases hq : q ∈ tsupport κ
    · exact ⟨U, hU, hκU hq, HigherBord.isSmoothAlongFibres_smul hU (hκ.mono (subset_univ _))
        (hh.comp hφ hU isOpen_univ fun _ _ ↦ trivial)⟩
    · exact ⟨(tsupport κ)ᶜ, (isClosed_tsupport κ).isOpen_compl, hq,
        (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr (isClosed_tsupport κ).isOpen_compl
          fun p hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]⟩

/-- The size of a cut-off times a small function of coordinates, and of its derivative along
fibres. -/
theorem abs_mul_comp_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type} [TopologicalSpace P] {U : Set (E × P)}
    {κ : E × P → ℝ} (hκ : IsSmoothAlongFibres κ univ) {φ : E × P → F}
    (hφ : IsSmoothAlongFibres φ U) {h : F × P → ℝ} (hh : IsSmoothAlongFibres h univ) {ε M : ℝ}
    (hε : 0 ≤ ε) (hhε : ∀ z, |h z| ≤ ε ∧ ‖fibreDeriv h z‖ ≤ ε) {q : E × P} (hq : q ∈ U)
    (hM : |κ q| * (1 + ‖fibreDeriv φ q‖) + ‖fibreDeriv κ q‖ ≤ M) :
    |κ q * h (φ q, q.2)| ≤ M * ε ∧ ‖fibreDeriv (fun q ↦ κ q * h (φ q, q.2)) q‖ ≤ M * ε := by
  have hd := (hκ.hasFDerivAt (q := q) trivial).mul
    ((hh.hasFDerivAt (q := (φ q, q.2)) trivial).comp q.1 (hφ.hasFDerivAt hq))
  have hdb : fibreDeriv (fun q ↦ κ q * h (φ q, q.2)) q =
      κ q • (fibreDeriv h (φ q, q.2)).comp (fibreDeriv φ q) + h (φ q, q.2) • fibreDeriv κ q :=
    hd.fderiv
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hhε _).1 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ?_ hε)
    nlinarith [abs_nonneg (κ q), norm_nonneg (fibreDeriv φ q), norm_nonneg (fibreDeriv κ q)]
  · rw [hdb]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h₁ := ((fibreDeriv h (φ q, q.2)).opNorm_comp_le (fibreDeriv φ q)).trans
      (mul_le_mul_of_nonneg_right (hhε _).2 (norm_nonneg _))
    calc _ ≤ |κ q| * (ε * ‖fibreDeriv φ q‖) + ε * ‖fibreDeriv κ q‖ := by
          gcongr
          exact (hhε _).1
      _ ≤ (|κ q| * (1 + ‖fibreDeriv φ q‖) + ‖fibreDeriv κ q‖) * ε := by
          nlinarith [mul_nonneg (abs_nonneg (κ q)) hε]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hε

/-- **The change in a box.** A cut-off with compact support in the domain of a box, one on the
points of a compact part, extends a small function of the coordinates supported there to a change
of the last time with bounds proportional to those of the function. -/
theorem StraightBox.exists_change (B : StraightBox x W ξ) (hξ : IsStraightMap R x W ξ)
    {Z : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)} (hZ : IsCompact Z)
    (hZB : Z ⊆ B.source) {κ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → ℝ}
    (hκ : IsSmoothAlongFibres κ univ) (hκc : IsCompact (tsupport κ)) (hκU : tsupport κ ⊆ B.domain)
    (hκ1 : ∀ p ∈ B.image Z, κ p = 1) :
    ∃ C > 0, ∀ ε : ℝ, 0 ≤ ε → ∀ h : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len → ℝ,
      IsSmoothAlongFibres h univ → (∀ z ∉ Z, h z = 0) →
      (∀ z, |h z| ≤ ε ∧ ‖fibreDeriv h z‖ ≤ ε) →
      ∃ g : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Coords (n + 1) N,
        IsSmoothAlongFibres g univ ∧ (∀ q ∉ tsupport κ, g q = 0) ∧
        (∀ q, ‖g q‖ ≤ C * ε ∧ ‖fibreDeriv g q‖ ≤ C * ε) ∧
        (∀ z ∈ B.source, g (B.chart z, z.2) = (0, Pi.single (Fin.last n) (h z))) ∧
        (∀ p ∉ B.image Z, inclPoint N p ∈ x.family.total → ∀ᶠ e in 𝓝 p.1, g (e, p.2) = 0) ∧
        ∀ q, g q ≠ 0 → q.2 ∈ Prod.snd '' Z := by
  let L : ℝ →L[ℝ] Coords (n + 1) N :=
    (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
  have hξU : IsSmoothAlongFibres ξ B.domain := hξ.smooth.mono B.domain_subset
  have hdc : ContinuousOn (fun q ↦ |κ q| * (1 + ‖fibreDeriv ξ q‖) + ‖fibreDeriv κ q‖)
      (tsupport κ) :=
    ((((continuousOn_univ.1 hκ.continuousOn).abs.continuousOn).mul (continuousOn_const.add
      ((hξU.fibreDeriv B.isOpen_domain).continuousOn.norm.mono fun q hq ↦ hκU hq)))).add
      ((continuousOn_univ.1 (hκ.fibreDeriv isOpen_univ).continuousOn).norm.continuousOn)
  obtain ⟨M, hM⟩ := hκc.exists_bound_of_continuousOn hdc
  set C : ℝ := ‖L‖ * max M 0 + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun ε hεpos h hh hh0 hhε ↦ ?_⟩
  let hb : Coords (n + 1) N × Canon.TopologicalSimplex b.len → ℝ := fun q ↦ κ q * h (ξ q, q.2)
  let g : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Coords (n + 1) N := fun q ↦ L (hb q)
  have hbs : IsSmoothAlongFibres hb univ :=
    isSmoothAlongFibres_mul_comp B.isOpen_domain hκ hκU hξU hh
  have hgT : ∀ q ∉ tsupport κ, g q = 0 := fun q hq ↦ by
    simp [g, hb, image_eq_zero_of_notMem_tsupport hq]
  have hgle : ∀ q, ‖g q‖ ≤ C * ε ∧ ‖fibreDeriv g q‖ ≤ C * ε := fun q ↦ by
    by_cases hq : q ∈ tsupport κ
    · obtain ⟨hb₀, hb₁⟩ := abs_mul_comp_le hκ hξU hh hεpos hhε (hκU hq)
        ((le_abs_self _).trans ((hM q hq).trans (le_max_left M 0)))
      have hstep : ∀ t : ℝ, t ≤ max M 0 * ε → ‖L‖ * t ≤ C * ε := fun t ht ↦ by
        refine (mul_le_mul_of_nonneg_left ht (norm_nonneg L)).trans ?_
        simp only [C]
        nlinarith
      refine ⟨(L.le_opNorm _).trans (hstep _ (by rwa [Real.norm_eq_abs])), ?_⟩
      have hdg : fibreDeriv g q = L.comp (fibreDeriv hb q) :=
        (L.hasFDerivAt.comp q.1 (hbs.hasFDerivAt trivial)).fderiv
      rw [hdg]
      exact (L.opNorm_comp_le _).trans (hstep _ hb₁)
    · have hev : (fun e ↦ g (e, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
        (((isClosed_tsupport κ).preimage (Continuous.prodMk_left q.2)).isOpen_compl.eventually_mem
          hq).mono fun e he ↦ hgT (e, q.2) he
      have hdg : fibreDeriv g q = 0 := hev.fderiv_eq.trans (fderiv_const_apply 0)
      rw [hgT q hq, hdg, norm_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  refine ⟨g, hbs.comp_left L, hgT, hgle, fun z hz ↦ ?_, fun p hp hpx ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hzZ : z ∈ Z
    · simp [g, hb, L, B.coord_chart z hz, hκ1 _ ⟨z, hzZ, rfl⟩]
    · simp [g, hb, L, B.coord_chart z hz, hh0 z hzZ]
  · by_cases hpd : p ∈ B.domain
    · have hcoord : (ξ p, p.2) ∉ Z := fun h' ↦ hp ((B.mem_image_iff hZB hpd hpx).2 h')
      filter_upwards [((((hξU.continuousOn.prodMk continuousOn_snd).continuousAt
        (B.isOpen_domain.mem_nhds hpd)).comp' (x := p.1)
          (f := fun e ↦ (e, p.2)) (Continuous.prodMk_left p.2).continuousAt)).eventually
          (hZ.isClosed.isOpen_compl.eventually_mem hcoord)] with e he
      simp [g, hb, hh0 _ he]
    · exact ((((isClosed_tsupport κ).preimage
        (Continuous.prodMk_left p.2)).isOpen_compl).eventually_mem
          fun h' ↦ hpd (hκU h')).mono fun e he ↦ hgT (e, p.2) he
  · by_contra hn
    exact hq (by simp [g, hb, hh0 (ξ q, q.2) fun h' ↦ hn ⟨_, h', rfl⟩])

/-- **Functions on the members from functions in a box.** A function of the coordinates supported
in a compact part of a box is a continuous function on the members, zero off its points. -/
theorem StraightBox.exists_valueChange {V : Type} [TopologicalSpace V] [Zero V]
    (B : StraightBox x W ξ) (hξ : IsStraightMap R x W ξ) (hN : IsChartBound x.family N)
    {Z : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)} (hZ : IsCompact Z)
    (hZB : Z ⊆ B.source) {c : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len → V}
    (hc : ContinuousOn c B.source) (hc0 : ∀ z ∉ Z, c z = 0) :
    ∃ c₀ : C(x.family.total, V), (∀ p, p.1.2 ∉ Prod.snd '' Z → c₀ p = 0) ∧
      (∀ z ∈ B.source, ∀ hx, c₀ ⟨inclPoint N (B.chart z, z.2), hx⟩ = c z) ∧
      ∀ p ∉ B.image Z, ∀ hx, c₀ ⟨inclPoint N p, hx⟩ = 0 := by
  classical
  let co : x.family.total → Coords (n + 1) N × Canon.TopologicalSimplex b.len :=
    fun p ↦ (projLinear (n + 1) N p.1.1, p.1.2)
  have hco : ∀ p, inclPoint N (co p) = p.1 := fun p ↦ inclPoint_projLinear (hN.zero _ p.2)
  have hcoc : Continuous co :=
    ((projLinear (n + 1) N).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  let c₀ : x.family.total → V := fun p ↦
    if co p ∈ B.domain then c (ξ (co p), p.1.2) else 0
  have hc₀ : Continuous c₀ := continuous_iff_continuousAt.2 fun p ↦ by
    by_cases hp : co p ∈ B.image Z
    · have hpd : co p ∈ B.domain := by
        obtain ⟨z, hz, e⟩ := hp
        exact e ▸ B.mem_domain z (hZB hz)
      have hs := (B.chart_coord _ hpd ((hco p).symm ▸ p.2)).1
      have hξc : ContinuousOn (fun q ↦ (ξ q, q.2)) B.domain :=
        (hξ.smooth.continuousOn.mono B.domain_subset).prodMk continuousOn_snd
      have hc₁ : ContinuousAt (fun p : x.family.total ↦ (ξ (co p), p.1.2)) p :=
        ((hξc.continuousAt (B.isOpen_domain.mem_nhds hpd)).comp' (x := p) (f := co)
          hcoc.continuousAt :)
      exact (((hc.continuousAt (B.isOpen_source.mem_nhds hs)).comp' (x := p)
        (f := fun p : x.family.total ↦ (ξ (co p), p.1.2)) hc₁) :).congr
          (((B.isOpen_domain.preimage hcoc).eventually_mem hpd).mono
            fun p' hp' ↦ (if_pos hp').symm)
    · refine (continuousAt_const (y := (0 : V))).congr
        ((((B.isCompact_image hZ hZB).isClosed.preimage hcoc).isOpen_compl.eventually_mem hp).mono
          fun p' hp' ↦ ?_)
      simp only [c₀]
      split_ifs with hd
      · exact (hc0 _ fun h' ↦
          hp' ((B.mem_image_iff hZB hd ((hco p').symm ▸ p'.2)).2 h')).symm
      · rfl
  have hci : ∀ q, ∀ (hx : inclPoint N q ∈ x.family.total), co ⟨_, hx⟩ = q := fun q _ ↦ by
    simp [co, inclPoint_eq, projLinear_inclLinear]
  refine ⟨⟨c₀, hc₀⟩, fun p hp ↦ ?_, fun z hz hx ↦ ?_, fun p hp hx ↦ ?_⟩
  · change c₀ p = 0
    simp only [c₀]
    split_ifs
    · exact hc0 _ fun h' ↦ hp ⟨_, h', rfl⟩
    · rfl
  · change c₀ ⟨_, hx⟩ = c z
    simp only [c₀]
    rw [hci (B.chart z, z.2) hx, if_pos (B.mem_domain z hz), B.coord_chart z hz]
    rfl
  · change c₀ ⟨_, hx⟩ = 0
    simp only [c₀, hci p hx]
    split_ifs with hd
    · exact hc0 _ fun h' ↦ hp ((B.mem_image_iff hZB hd hx).2 h')
    · rfl

end CobordismGeneral.FramedFunctions
