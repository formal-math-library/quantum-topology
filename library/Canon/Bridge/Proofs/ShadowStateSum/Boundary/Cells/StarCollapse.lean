/-
The part of a complex near a boundary face pushed off the face.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LinkCone
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.PrismCone

/-!
# Collapsing the star of a boundary face

Let the link of a face be a ball whose sphere is its part in the plane spanned by the vertices in a
set `P` containing the face.  The points where the weight of the face is at least `β₀` form the
cone over the ball, times the parameters of the weights in the face, and those where it is also at
most `β₁ < 1` the prism.  So the former is carried onto the latter rel the base.

## Main definitions

* `Canon.ShadowRow.vertexPlane`: the points with weights at vertices in a set only.
* `Canon.ShadowRow.starPart`: the points with given weights on a face.

## Main results

* `Canon.ShadowRow.bary_reweight`: moving weights inside the carrier.
* `Canon.ShadowRow.exists_starCollapse`: the collapse.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {σ : Finset E} {y q : E} {P : Set E}

/-- The points whose weights vanish at the vertices outside `P`. -/
def vertexPlane (T : SimplicialComplex ℝ E) (P : Set E) : Set E :=
  {y | y ∈ T.space ∧ ∀ w, w ∉ P → bary T w y = 0}

/-- A point reweighted inside its carrier: new weights on `σ`, the others scaled. -/
theorem bary_reweight (hy : y ∈ T.space) {c : E → ℝ} {k : ℝ}
    (hc : ∀ u ∈ σ, 0 ≤ c u) (hc0 : ∀ u ∈ σ, bary T u y = 0 → c u = 0) (hk : 0 ≤ k)
    (hsum : ∑ u ∈ σ, c u + k * (1 - ∑ u ∈ σ, bary T u y) = 1) :
    ∑ u ∈ σ, c u • u + k • (y - ∑ u ∈ σ, bary T u y • u) ∈ T.space ∧
      ∀ w, bary T w (∑ u ∈ σ, c u • u + k • (y - ∑ u ∈ σ, bary T u y • u)) =
        if w ∈ σ then c w else k * bary T w y := by
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨hnn, hout, h1, hrep⟩ := bary_spec ht hyt
  let w : E → ℝ := fun z ↦ if z ∈ σ then c z else k * bary T z y
  let e : E → E × ℝ := fun z ↦ (z, 1)
  have hsub : ∀ d : E → ℝ, (∀ u ∈ σ, bary T u y = 0 → d u = 0) →
      ∑ z ∈ t, (if z ∈ σ then d z else 0) • e z = ∑ u ∈ σ, d u • e u := fun d hd ↦ by
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem]
    exact Finset.sum_subset Finset.inter_subset_right fun u hu hu' ↦ by
      rw [hd u hu (hout u fun h ↦ hu' (Finset.mem_inter.2 ⟨h, hu⟩)), zero_smul]
  have hsplit : ∑ z ∈ t, w z • e z =
      ∑ u ∈ σ, c u • e u + k • (∑ z ∈ t, bary T z y • e z - ∑ u ∈ σ, bary T u y • e u) := by
    rw [← hsub c hc0, ← hsub (bary T · y) fun _ _ h ↦ h, ← Finset.sum_sub_distrib,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ σ <;> simp [w, hz, smul_smul]
  have hw1 : ∑ z ∈ t, w z = 1 := by
    have := congrArg Prod.snd hsplit
    simp only [e, Prod.snd_sum, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mul_one,
      h1] at this
    linarith
  have he : ∑ z ∈ t, w z • z = ∑ u ∈ σ, c u • u + k • (y - ∑ u ∈ σ, bary T u y • u) := by
    have := congrArg Prod.fst hsplit
    simp only [e, Prod.fst_sum, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hrep] at this
    exact this
  have hw : ∀ z ∈ t, 0 ≤ w z := fun z _ ↦ by
    simp only [w]
    split_ifs with hz
    · exact hc z hz
    · exact mul_nonneg hk (hnn z)
  rw [← he]
  refine ⟨T.convexHull_subset_space ht (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩), fun z ↦ ?_⟩
  rw [bary_eq ht hw hw1]
  by_cases hzt : z ∈ t
  · simp [hzt, w]
  · rw [if_neg hzt]
    by_cases hz : z ∈ σ
    · rw [if_pos hz, hc0 z hz (hout z hzt)]
    · simp [hz, hout z hzt]

/-- Coordinates are continuous on a finite complex. -/
theorem continuousOn_bary [FiniteDimensional ℝ E] (hT : T.faces.Finite) (u : E) :
    ContinuousOn (bary T u) T.space :=
  (isPiecewiseAffineOn_vertexMap hT fun z ↦ if z = u then (1 : ℝ) else 0).1.congr
    fun _ hx ↦ bary_eq_vertexMap u hx

omit [DecidableEq E] in
/-- Coordinates are at least zero. -/
theorem bary_nonneg (hy : y ∈ T.space) (u : E) : 0 ≤ bary T u y := by
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  exact (bary_spec ht hyt).1 u

/-- Coordinates at different vertices add up to at most one. -/
theorem sum_bary_le_one (hy : y ∈ T.space) (σ : Finset E) : ∑ u ∈ σ, bary T u y ≤ 1 := by
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨hnn, hout, h1, -⟩ := bary_spec ht hyt
  rw [← h1, ← Finset.sum_subset (Finset.inter_subset_right : t ∩ σ ⊆ σ)
    fun u hu hu' ↦ hout u fun h ↦ hu' (Finset.mem_inter.2 ⟨h, hu⟩)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun u _ _ ↦ hnn u

/-- The weights of a join of a point of the link with weights on the face. -/
theorem bary_join (hq : q ∈ (T.link σ).space) {ω : E → ℝ} (hω : ∀ u ∈ σ, 0 ≤ ω u)
    (hle : ∑ u ∈ σ, ω u ≤ 1) :
    ∑ u ∈ σ, ω u • u + (1 - ∑ u ∈ σ, ω u) • q ∈ T.space ∧
      ∀ w, bary T w (∑ u ∈ σ, ω u • u + (1 - ∑ u ∈ σ, ω u) • q) =
        if w ∈ σ then ω w else (1 - ∑ u ∈ σ, ω u) * bary T w q := by
  obtain ⟨t, ⟨ht, hd, hu⟩, hqt⟩ := mem_space_iff.1 hq
  obtain ⟨hnn, hout, h1, hrep⟩ := bary_spec ht hqt
  set β := ∑ u ∈ σ, ω u with hβ
  let w : E → ℝ := fun z ↦ if z ∈ σ then ω z else (1 - β) * bary T z q
  have hσ : ∀ z ∈ σ, w z = ω z := fun z hz ↦ if_pos hz
  have ht' : ∀ z ∈ t, w z = (1 - β) * bary T z q := fun z hz ↦ if_neg (Finset.disjoint_right.1 hd hz)
  have hw1 : ∑ z ∈ σ ∪ t, w z = 1 := by
    rw [Finset.sum_union hd, Finset.sum_congr rfl hσ, Finset.sum_congr rfl ht', ← Finset.mul_sum,
      h1, mul_one, ← hβ, add_sub_cancel]
  have he : ∑ z ∈ σ ∪ t, w z • z = ∑ u ∈ σ, ω u • u + (1 - β) • q := by
    rw [Finset.sum_union hd, Finset.sum_congr rfl fun z hz ↦ by rw [hσ z hz],
      Finset.sum_congr rfl (fun z hz ↦ by rw [ht' z hz, mul_smul] :
        ∀ z ∈ t, w z • z = (1 - β) • bary T z q • z), ← Finset.smul_sum, hrep]
  have hw : ∀ z ∈ σ ∪ t, 0 ≤ w z := fun z _ ↦ by
    simp only [w]
    split_ifs with hz
    exacts [hω z hz, mul_nonneg (by linarith) (hnn z)]
  rw [← he]
  refine ⟨T.convexHull_subset_space hu (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩), fun z ↦ ?_⟩
  rw [bary_eq hu hw hw1]
  by_cases hz : z ∈ σ ∪ t
  · simp [hz, w]
  · rw [Finset.mem_union, not_or] at hz
    simp [hz.1, hz.2, hout z hz.2]

/-- A point with positive weights on a face is a join of a point of the link, or in the face. -/
theorem exists_join (hy : y ∈ T.space) (hpos : ∀ u ∈ σ, 0 < bary T u y) :
    (∑ u ∈ σ, bary T u y = 1 ∧ y = ∑ u ∈ σ, bary T u y • u) ∨
      (∑ u ∈ σ, bary T u y < 1 ∧ ∃ q ∈ (T.link σ).space,
        y = ∑ u ∈ σ, bary T u y • u + (1 - ∑ u ∈ σ, bary T u y) • q) := by
  obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
  have hst : σ ⊆ t := fun u hu ↦ (bary_pos_iff ht hyt u).1 (hpos u hu)
  obtain ⟨hnn, -, h1, hrep⟩ := bary_spec ht (openFace_subset_convexHull t hyt)
  rw [← Finset.sum_sdiff hst] at h1 hrep
  rcases (t \ σ).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, zero_add] at h1 hrep
    exact .inl ⟨h1, hrep.symm⟩
  have hγ : 0 < ∑ z ∈ t \ σ, bary T z y := Finset.sum_pos
    (fun z hz ↦ (bary_pos_iff ht hyt z).2 (Finset.mem_sdiff.1 hz).1) hne
  set γ := ∑ z ∈ t \ σ, bary T z y with hγdef
  have hmem : t \ σ ∈ (T.link σ).faces := ⟨T.down_closed ht Finset.sdiff_subset hne,
    Finset.disjoint_sdiff, by rwa [Finset.union_sdiff_of_subset hst]⟩
  refine .inr ⟨by linarith, ∑ z ∈ t \ σ, (bary T z y / γ) • z,
    (T.link σ).convexHull_subset_space hmem (Finset.mem_convexHull'.2
      ⟨_, fun z _ ↦ div_nonneg (hnn z) hγ.le, by rw [← Finset.sum_div, div_self hγ.ne'], rfl⟩), ?_⟩
  rw [show 1 - ∑ u ∈ σ, bary T u y = γ by linarith, Finset.smul_sum]
  simp only [smul_smul, mul_div_cancel₀ _ hγ.ne']
  rw [add_comm]
  exact hrep.symm

/-- The points whose weight of the face lies between `β₀` and `β₁`, its distribution being one of
those parametrised by `Λ`. -/
def starPart (T : SimplicialComplex ℝ E) (σ : Finset E) (Λ : Set ℝ) (ω : ℝ → ℝ → E → ℝ)
    (β₀ β₁ : ℝ) : Set E :=
  {y | y ∈ T.space ∧ ∑ u ∈ σ, bary T u y ∈ Icc β₀ β₁ ∧
    ∃ l ∈ Λ, ∀ u ∈ σ, bary T u y = ω l (∑ u ∈ σ, bary T u y) u}

/-- **The collapse of the star of a boundary face.**  The part with weight of the face between
`β₀` and `β₁` is carried onto that with weight at least `β₀`, fixing the base and keeping the
parameter; the plane and the top go onto the plane. -/
theorem exists_starCollapse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {φ : F → E} (hφ : ContinuousOn φ (closedBall 0 1))
    (hbij : BijOn φ (closedBall 0 1) (T.link σ).space)
    (hrim : ∀ x ∈ closedBall (0 : F) 1, φ x ∈ vertexPlane T P ↔ ‖x‖ = 1) (hσP : ↑σ ⊆ P)
    {Λ : Set ℝ} (hΛ : IsCompact Λ) {ω : ℝ → ℝ → E → ℝ} {β₀ β₁ : ℝ} (h01 : β₀ < β₁) (h1 : β₁ < 1)
    (hωc : ∀ u ∈ σ, Continuous fun p : ℝ × ℝ ↦ ω p.1 p.2 u)
    (hω : ∀ l ∈ Λ, ∀ β ∈ Icc β₀ 1, (∀ u ∈ σ, 0 < ω l β u) ∧ ∑ u ∈ σ, ω l β u = β)
    (hinj : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∀ β ∈ Icc β₀ 1, (∀ u ∈ σ, ω l β u = ω l' β u) → l = l') :
    ∃ g : E → E, ContinuousOn g (starPart T σ Λ ω β₀ β₁) ∧
      BijOn g (starPart T σ Λ ω β₀ β₁) (starPart T σ Λ ω β₀ 1) ∧
        (∀ y ∈ starPart T σ Λ ω β₀ β₁, ∑ u ∈ σ, bary T u y = β₀ → g y = y) ∧
          ∀ y ∈ starPart T σ Λ ω β₀ β₁,
            (y ∈ vertexPlane T P ∨ ∑ u ∈ σ, bary T u y = β₁ ↔ g y ∈ vertexPlane T P) ∧
              ∃ l ∈ Λ, (∀ u ∈ σ, bary T u y = ω l (∑ u ∈ σ, bary T u y) u) ∧
                ∀ u ∈ σ, bary T u (g y) = ω l (∑ u ∈ σ, bary T u (g y)) u := by
  let β : F × ℝ → ℝ := fun p ↦ β₀ + (β₁ - β₀) * p.2
  let β' : F × ℝ → ℝ := fun p ↦ β₀ + (1 - β₀) * p.2
  let Φ : ℝ × F × ℝ → E := fun z ↦
    ∑ u ∈ σ, ω z.1 (β z.2) u • u + (1 - β z.2) • φ z.2.1
  let Ψ : ℝ × F × ℝ → E := fun z ↦
    ∑ u ∈ σ, ω z.1 (β' z.2) u • u + (1 - β₀) • coneMap φ z.2
  have hβ : ∀ p ∈ prism F, β p ∈ Icc β₀ β₁ := fun p hp ↦
    ⟨by simp only [β]; nlinarith [hp.2.1], by simp only [β]; nlinarith [hp.2.2]⟩
  have hβ' : ∀ p ∈ coneModel F, β' p ∈ Icc β₀ 1 := fun p hp ↦ by
    have : p.2 ≤ 1 := by linarith [hp.1, norm_nonneg p.1]
    exact ⟨by simp only [β']; nlinarith [hp.2], by simp only [β']; nlinarith⟩
  have hmid : ∀ p ∈ prism F, β p ∈ Icc β₀ 1 := fun p hp ↦ ⟨(hβ p hp).1, (hβ p hp).2.trans h1.le⟩
  have hΨ' : ∀ z : ℝ × F × ℝ, Ψ z =
      ∑ u ∈ σ, ω z.1 (β' z.2) u • u + (1 - β' z.2) • φ ((1 - z.2.2)⁻¹ • z.2.1) := fun z ↦ by
    simp only [Ψ, β', coneMap, smul_smul]
    congr 2
    ring
  have hbase : ∀ p ∈ coneModel F, (1 - p.2)⁻¹ • p.1 ∈ closedBall (0 : F) 1 := fun p hp ↦
    mem_closedBall_zero_iff.2 (norm_base_le hp)
  have hjoin : ∀ l ∈ Λ, ∀ b ∈ Icc β₀ 1, ∀ x ∈ closedBall (0 : F) 1,
      let y := ∑ u ∈ σ, ω l b u • u + (1 - b) • φ x
      y ∈ T.space ∧ ∑ u ∈ σ, bary T u y = b ∧ (∀ u ∈ σ, bary T u y = ω l b u) ∧
        (y ∈ vertexPlane T P ↔ b = 1 ∨ ‖x‖ = 1) := by
    intro l hl b hb x hx
    obtain ⟨hpos, hsum⟩ := hω l hl b hb
    have key := bary_join (hbij.mapsTo hx) (fun u hu ↦ (hpos u hu).le) (hsum.trans_le hb.2)
    rw [hsum] at key
    obtain ⟨hy, hbary⟩ := key
    have hσb : ∀ u ∈ σ, bary T u (∑ u ∈ σ, ω l b u • u + (1 - b) • φ x) = ω l b u :=
      fun u hu ↦ by rw [hbary, if_pos hu]
    refine ⟨hy, by rw [Finset.sum_congr rfl hσb, hsum], hσb, ⟨fun hR ↦ ?_, fun hR ↦ ⟨hy, ?_⟩⟩⟩
    · refine or_iff_not_imp_left.2 fun hb1 ↦ (hrim x hx).1 ?_
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (hbij.mapsTo hx)
      refine ⟨T.convexHull_subset_space ht.1 hxt, fun w hw ↦ ?_⟩
      have hwσ : w ∉ σ := fun h ↦ hw (hσP h)
      have := hR.2 w hw
      rw [hbary, if_neg hwσ] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hb1))
    · intro w hw
      have hwσ : w ∉ σ := fun h ↦ hw (hσP h)
      rw [hbary, if_neg hwσ]
      rcases hR with rfl | hR
      · simp
      · rw [((hrim x hx).2 hR).2 w hw, mul_zero]
  have hD : IsCompact (Λ ×ˢ prism F) := by
    refine hΛ.prod (((isCompact_closedBall (0 : F) 1).prod isCompact_Icc).of_isClosed_subset ?_
      fun p hp ↦ ⟨mem_closedBall_zero_iff.2 hp.1, hp.2⟩)
    exact (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hωsum : ∀ {b : F × ℝ → ℝ}, Continuous b →
      Continuous fun z : ℝ × F × ℝ ↦ ∑ u ∈ σ, ω z.1 (b z.2) u • u := fun hb ↦
    continuous_finsetSum _ fun u hu ↦ ((hωc u hu).comp
      (continuous_fst.prodMk (hb.comp continuous_snd))).smul continuous_const
  have hΦc : ContinuousOn Φ (Λ ×ˢ prism F) :=
    (hωsum (by fun_prop)).continuousOn.add ((by fun_prop : Continuous fun z : ℝ × F × ℝ ↦
      1 - β z.2).continuousOn.smul (hφ.comp (by fun_prop) fun z hz ↦
        mem_closedBall_zero_iff.2 hz.2.1))
  have hΨc : ContinuousOn Ψ (Λ ×ˢ coneModel F) :=
    (hωsum (by fun_prop)).continuousOn.add ((continuousOn_const (c := 1 - β₀)).smul
      ((continuousOn_coneMap hφ).comp continuousOn_snd fun z hz ↦ hz.2))
  have hΦ : BijOn Φ (Λ ×ˢ prism F) (starPart T σ Λ ω β₀ β₁) := by
    refine ⟨fun z hz ↦ ?_, fun z hz z' hz' he ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨h, hs, hb, -⟩ := hjoin z.1 hz.1 _ (hmid _ hz.2) _ (mem_closedBall_zero_iff.2 hz.2.1)
      exact ⟨h, hs.symm ▸ hβ _ hz.2, z.1, hz.1, fun u hu ↦ by rw [hs]; exact hb u hu⟩
    · obtain ⟨-, hs, hb, -⟩ := hjoin z.1 hz.1 _ (hmid _ hz.2) _ (mem_closedBall_zero_iff.2 hz.2.1)
      obtain ⟨-, hs', hb', -⟩ :=
        hjoin z'.1 hz'.1 _ (hmid _ hz'.2) _ (mem_closedBall_zero_iff.2 hz'.2.1)
      have hββ : β z.2 = β z'.2 := by
        rw [← hs, ← hs']
        exact congrArg (fun y ↦ ∑ u ∈ σ, bary T u y) he
      have hl : z.1 = z'.1 := hinj _ hz.1 _ hz'.1 _ (hmid _ hz.2) fun u hu ↦ by
        rw [← hb u hu]
        exact (congrArg (bary T u) he).trans ((hb' u hu).trans (by rw [hββ]))
      have h2 : z.2.2 = z'.2.2 := by
        simp only [β] at hββ
        exact mul_left_cancel₀ (sub_ne_zero.2 h01.ne') (add_left_cancel hββ)
      simp only [Φ, hl, hββ] at he
      have h3 := smul_right_injective E (show 1 - β z'.2 ≠ 0 by
        linarith [(hβ _ hz'.2).2]) (add_left_cancel he)
      exact Prod.ext hl (Prod.ext (hbij.injOn (mem_closedBall_zero_iff.2 hz.2.1)
        (mem_closedBall_zero_iff.2 hz'.2.1) h3) h2)
    · obtain ⟨hyT, hyβ, l, hl, hyl⟩ := hy
      have hpos : ∀ u ∈ σ, 0 < bary T u y := fun u hu ↦ by
        rw [hyl u hu]
        exact (hω l hl _ ⟨hyβ.1, hyβ.2.trans h1.le⟩).1 u hu
      rcases exists_join hyT hpos with ⟨h, -⟩ | ⟨-, q, hq, he⟩
      · linarith [hyβ.2]
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hq
      set s := ∑ u ∈ σ, bary T u y
      set t := (s - β₀) / (β₁ - β₀)
      have hs : β (x, t) = s := by
        simp only [β, t, mul_div_cancel₀ _ (sub_ne_zero.2 h01.ne')]
        ring
      refine ⟨(l, x, t), ⟨hl, mem_closedBall_zero_iff.1 hx, div_nonneg (by linarith [hyβ.1])
        (by linarith), (div_le_one (by linarith)).2 (by linarith [hyβ.2])⟩, ?_⟩
      simp only [Φ, hs]
      rw [he]
      congr 1
      exact Finset.sum_congr rfl fun u hu ↦ by rw [hyl u hu]
  have hΨ : BijOn Ψ (Λ ×ˢ coneModel F) (starPart T σ Λ ω β₀ 1) := by
    refine ⟨fun z hz ↦ ?_, fun z hz z' hz' he ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨h, hs, hb, -⟩ := hjoin z.1 hz.1 _ (hβ' _ hz.2) _ (hbase _ hz.2)
      rw [hΨ' z]
      exact ⟨h, hs.symm ▸ hβ' _ hz.2, z.1, hz.1, fun u hu ↦ by rw [hs]; exact hb u hu⟩
    · rw [hΨ', hΨ'] at he
      obtain ⟨-, hs, hb, -⟩ := hjoin z.1 hz.1 _ (hβ' _ hz.2) _ (hbase _ hz.2)
      obtain ⟨-, hs', hb', -⟩ := hjoin z'.1 hz'.1 _ (hβ' _ hz'.2) _ (hbase _ hz'.2)
      have hββ : β' z.2 = β' z'.2 := by
        rw [← hs, ← hs']
        exact congrArg (fun y ↦ ∑ u ∈ σ, bary T u y) he
      have hl : z.1 = z'.1 := hinj _ hz.1 _ hz'.1 _ (hβ' _ hz.2) fun u hu ↦ by
        rw [← hb u hu]
        exact (congrArg (bary T u) he).trans ((hb' u hu).trans (by rw [hββ]))
      have h2 : z.2.2 = z'.2.2 := by
        simp only [β'] at hββ
        exact mul_left_cancel₀ (sub_ne_zero.2 (h01.trans h1).ne') (add_left_cancel hββ)
      refine Prod.ext hl (Prod.ext ?_ h2)
      rcases eq_or_ne z.2.2 1 with h | h
      · rw [norm_le_zero_iff.1 (show ‖z.2.1‖ ≤ 0 by linarith [hz.2.1]),
          norm_le_zero_iff.1 (show ‖z'.2.1‖ ≤ 0 by linarith [hz'.2.1])]
      have hne : (1 : ℝ) - z'.2.2 ≠ 0 := by rw [← h2]; exact sub_ne_zero.2 (Ne.symm h)
      rw [hl, hββ] at he
      have h3 := hbij.injOn (hbase _ hz.2) (hbase _ hz'.2) (smul_right_injective E
        (show 1 - β' z'.2 ≠ 0 by
          rw [show 1 - β' z'.2 = (1 - β₀) * (1 - z'.2.2) by simp only [β']; ring]
          exact mul_ne_zero (sub_ne_zero.2 (h01.trans h1).ne') hne) (add_left_cancel he))
      rw [h2] at h3
      exact smul_right_injective F (inv_ne_zero hne) h3
    · obtain ⟨hyT, hyβ, l, hl, hyl⟩ := hy
      have hpos : ∀ u ∈ σ, 0 < bary T u y := fun u hu ↦ by
        rw [hyl u hu]
        exact (hω l hl _ hyβ).1 u hu
      have hσy : ∑ u ∈ σ, bary T u y • u =
          ∑ u ∈ σ, ω l (∑ u ∈ σ, bary T u y) u • u :=
        Finset.sum_congr rfl fun u hu ↦ by rw [hyl u hu]
      have h10 : 0 < 1 - β₀ := sub_pos.2 (h01.trans h1)
      set s := ∑ u ∈ σ, bary T u y
      set t := (s - β₀) / (1 - β₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hyβ.1) h10.le
      have ht1 : t ≤ 1 := (div_le_one h10).2 (by linarith [hyβ.2])
      have hs : ∀ x : F, β' (x, t) = s := fun x ↦ by
        simp only [β', t, mul_div_cancel₀ _ h10.ne']
        ring
      rcases exists_join hyT hpos with ⟨h, he⟩ | ⟨hlt, q, hq, he⟩
      · refine ⟨(l, 0, t), ⟨hl, by simpa using ht1, ht0⟩, ?_⟩
        rw [hΨ']
        simp only [hs]
        rw [he, hσy, show s = 1 from h, sub_self, zero_smul, add_zero]
      · obtain ⟨x, hx, rfl⟩ := hbij.surjOn hq
        have htlt : t < 1 := (div_lt_one h10).2 (by linarith)
        refine ⟨(l, (1 - t) • x, t), ⟨hl, ?_, ht0⟩, ?_⟩
        · show ‖(1 - t) • x‖ + t ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1)]
          nlinarith [mem_closedBall_zero_iff.1 hx, sub_nonneg.2 ht1]
        rw [hΨ']
        simp only [hs, inv_smul_smul₀ (sub_ne_zero.2 htlt.ne')]
        rw [he, hσy]
  classical
  let g : E → E := fun y ↦
    let z := Function.invFunOn Φ (Λ ×ˢ prism F) y
    Ψ (z.1, prismScale z.2)
  have hg : ∀ z ∈ Λ ×ˢ prism F, g (Φ z) = Ψ (z.1, prismScale z.2) := fun z hz ↦ by
    simp only [g, hΦ.injOn.leftInvOn_invFunOn hz]
  obtain ⟨hS, hS0, hS1⟩ := bijOn_prismScale (F := F)
  refine ⟨g, hΦ.image_eq ▸ continuousOn_image_of_comp hD hΦc
    ((hΨc.comp (continuousOn_fst.prodMk (continuousOn_prismScale.comp continuousOn_snd
      fun z hz ↦ hz.2)) fun z hz ↦ ⟨hz.1, hS.mapsTo hz.2⟩).congr fun z hz ↦ hg z hz),
    ⟨fun y hy ↦ ?_, fun y hy y' hy' he ↦ ?_, fun y hy ↦ ?_⟩, fun y hy h0 ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hΦ.surjOn hy
    rw [hg z hz]
    exact hΨ.mapsTo ⟨hz.1, hS.mapsTo hz.2⟩
  · obtain ⟨z, hz, rfl⟩ := hΦ.surjOn hy
    obtain ⟨z', hz', rfl⟩ := hΦ.surjOn hy'
    rw [hg z hz, hg z' hz'] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hΨ.injOn
      (show (z.1, prismScale z.2) ∈ Λ ×ˢ coneModel F from ⟨hz.1, hS.mapsTo hz.2⟩)
      (show (z'.1, prismScale z'.2) ∈ Λ ×ˢ coneModel F from ⟨hz'.1, hS.mapsTo hz'.2⟩) he)
    rw [Prod.ext h1 (hS.injOn hz.2 hz'.2 h2)]
  · obtain ⟨w, hw, rfl⟩ := hΨ.surjOn hy
    obtain ⟨p, hp, hpe⟩ := hS.surjOn hw.2
    exact ⟨Φ (w.1, p), hΦ.mapsTo ⟨hw.1, hp⟩, by rw [hg (w.1, p) ⟨hw.1, hp⟩, hpe]⟩
  · obtain ⟨⟨l, x, t⟩, hz, rfl⟩ := hΦ.surjOn hy
    obtain ⟨-, hs, -, -⟩ := hjoin l hz.1 _ (hmid _ hz.2) _ (mem_closedBall_zero_iff.2 hz.2.1)
    have ht : t = 0 := by
      have : β (x, t) = β₀ := hs.symm.trans h0
      simp only [β] at this
      exact (mul_eq_zero.1 (by linarith : (β₁ - β₀) * t = 0)).resolve_left (sub_ne_zero.2 h01.ne')
    subst ht
    rw [hg _ hz, hS0, hΨ']
    simp [Φ, β, β']
  · obtain ⟨z, hz, rfl⟩ := hΦ.surjOn hy
    obtain ⟨-, hs, hb, hR⟩ :=
      hjoin z.1 hz.1 _ (hmid _ hz.2) _ (mem_closedBall_zero_iff.2 hz.2.1)
    set p := prismScale z.2
    have hp : p ∈ coneModel F := hS.mapsTo hz.2
    obtain ⟨-, hs', hb', hR'⟩ := hjoin z.1 hz.1 _ (hβ' _ hp) _ (hbase _ hp)
    rw [hg z hz, hΨ']
    refine ⟨?_, z.1, hz.1, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [hR', show ∑ u ∈ σ, bary T u (Φ z) = β z.2 from hs]
      refine (or_congr_left hR).trans ?_
      have hβne : β z.2 ≠ 1 := ((hβ _ hz.2).2.trans_lt h1).ne
      have hβ1 : β z.2 = β₁ ↔ z.2.2 = 1 := by
        simp only [β]
        constructor
        · intro h
          have : (β₁ - β₀) * (z.2.2 - 1) = 0 := by linarith
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h01.ne'))
        · rintro h
          rw [h]; ring
      have hp2 : p.2 ≤ 1 := by linarith [hp.1, norm_nonneg p.1]
      have hcone : β' p = 1 ∨ ‖(1 - p.2)⁻¹ • p.1‖ = 1 ↔ ‖p.1‖ + p.2 = 1 := by
        rcases hp2.eq_or_lt with h | h
        · have h0 : ‖p.1‖ = 0 := by linarith [hp.1, norm_nonneg p.1]
          simp [β', h, h0]
        · have hne : β' p ≠ 1 := by simp only [β']; nlinarith
          rw [or_iff_right hne, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
            inv_mul_eq_div, div_eq_one_iff_eq (by linarith)]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hcone, hS1 _ hz.2, hβ1, or_iff_right hβne]
    · rw [show ∑ u ∈ σ, bary T u (Φ z) = β z.2 from hs]
      exact hb u hu
    · rw [hs']
      exact hb' u hu

end Canon.ShadowRow

end
