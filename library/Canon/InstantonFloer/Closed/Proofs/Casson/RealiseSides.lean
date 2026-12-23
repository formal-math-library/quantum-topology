/-
The two sides of a critical family with prescribed values along a path.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerTower
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTuple
import Canon.InstantonFloer.Closed.Proofs.Casson.SideFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CutValues

/-!
# The sides of a critical family

Along a path of values on the free generators of the two sides and of times of layers there are
two smooth families of connections, the first critical below a height above the layers with the
values of the first side, the second flat about the second side with its values, both zero near
the line over the base point and at a trivial end.

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_realiseSides`: the families.
-/

noncomputable section

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g N : ℕ} (C : CollarLayers o g)

/-- The collar with the first side is the collar with the complement of the second. -/
theorem left_union_range : C.U ∪ range C.collar = C.Vᶜ ∪ range C.collar := by
  ext x
  by_cases hx : x ∈ range C.collar
  · simp [hx]
  simp only [mem_union, hx, or_false, mem_compl_iff]
  refine ⟨fun hU hV => hx (image_subset_range _ _ (C.inter_subset ⟨hU, hV⟩)), fun hV => ?_⟩
  exact (C.splitting.union_eq_univ.ge (mem_univ x)).resolve_right hV

/-- The collar with the second side is the collar with the complement of the first. -/
theorem right_union_range : C.V ∪ range C.collar = C.Uᶜ ∪ range C.collar := by
  ext x
  by_cases hx : x ∈ range C.collar
  · simp [hx]
  simp only [mem_union, hx, or_false, mem_compl_iff]
  refine ⟨fun hV hU => hx (image_subset_range _ _ (C.inter_subset ⟨hU, hV⟩)), fun hU => ?_⟩
  exact (C.splitting.union_eq_univ.ge (mem_univ x)).resolve_left hU

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [NeZero g]
  {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o')

/-- **The sides of a critical family.** -/
theorem exists_realiseSides
    (hlineU : ∀ i (h : ℝ), C.leftCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (hlineV : ∀ i (h : ℝ), C.rightCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (T : Fin N → SU2Rep.TwistCurve g) {b : ℝ} (hb : 0 < b) (hb' : 2 * (N : ℝ) - 1 / 2 ≤ b)
    {x y : ℝ → Fin g → Matrix.specialUnitaryGroup (Fin 2) ℂ} (hx : Continuous x)
    (hy : Continuous y) (hx1 : x 1 = 1) (hy1 : y 1 = 1) {u : ℝ → Fin N → ℝ} (hu : Continuous u)
    (hu1 : u 1 = 0) :
    ∃ (A B : ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) → Form M)
      (w : ℝ → ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)),
      ((∀ v, IsConnection (A v)) ∧ ∀ c, ContMDiff
        (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M => A p.1 c p.2) ∧
      ((∀ v, IsConnection (B v)) ∧ ∀ c, ContMDiff
        (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M => B p.1 c p.2) ∧
      (∀ v, ∃ ν : Fin N → Form M,
        (∀ k : Fin N, IsGradient e
          ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) (A v) (ν k)) ∧
        ∀ z ∈ C.below b, ∀ c, starCurvature e (A v) c z +
          ∑ k, (C.bandSign e (T k) * v.2.2.2 k) • ν k c z = 0) ∧
      (∀ v, ∀ z ∈ C.V, ∀ᶠ z' in 𝓝 z, ∀ c, starCurvature e (B v) c z' = 0) ∧
      (∀ v, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c, starCurvature e (B v) c z = 0) ∧
      (∀ v h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, A v c z = 0 ∧ B v c z = 0) ∧
      Continuous w ∧ (∀ t ∈ Icc (0 : ℝ) 1, (w t).1 = t ∧ (w t).2.2.2 = u t ∧
        (∀ i, ‖(w t).2.1 i‖ < 1) ∧ ∀ i, ‖(w t).2.2.1 i‖ < 1) ∧
      A (w 1) = 0 ∧ B (w 1) = 0 ∧
      (∃ a a' : Fin g → ℝ → ℍ[ℝ], (∀ i, ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (a' i)) ∧
        (∀ i t, ‖a i t‖ = 1 ∧ ‖a' i t‖ = 1) ∧ ∀ v,
          (∀ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e (A v) Subtype.val τ →
            ∀ i, (C.leftTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
              Quaternion.toMatrix (a i v.1 * NormedSpace.exp (v.2.1 i).im)) ∧
          ∀ τ : PathTransport C.V (unitary ℍ[ℝ]), IsFlatTransport e (B v) Subtype.val τ →
            ∀ i, (C.rightTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
              Quaternion.toMatrix (a' i v.1 * NormedSpace.exp (v.2.2.1 i).im)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ τ : PathTransport C.U (unitary ℍ[ℝ]),
          IsFlatTransport e (A (w t)) Subtype.val τ → C.leftTuple τ = x t) ∧
        ∀ τ : PathTransport C.V (unitary ℍ[ℝ]),
          IsFlatTransport e (B (w t)) Subtype.val τ → C.rightTuple τ = y t := by
  classical
  -- the values, continued constantly
  have hval : ∀ z : ℝ → Fin g → Matrix.specialUnitaryGroup (Fin 2) ℂ, Continuous z → z 1 = 1 →
      ∃ (a : Fin g → ℝ → ℍ[ℝ]) (X : ℝ → Fin g → ℍ[ℝ]), (∀ i, ContDiff ℝ ∞ (a i)) ∧
        (∀ i t, ‖a i t‖ = 1) ∧ (∀ i, a i 1 = 1) ∧ Continuous X ∧ X 1 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ‖X t i‖ < 1 ∧
          Quaternion.toMatrix (a i t * NormedSpace.exp (X t i).im) = (z t i).1 := by
    intro z hz hz1
    choose q hq hqn hqm using fun i => exists_unitValues ((continuous_apply i).comp hz)
    choose a X ha han ha1 hX hX1 haX using fun i => exists_cutValues (hq i) (hqn i)
      (Quaternion.toMatrix_injective (by simp [hqm, hz1]))
    exact ⟨a, fun t i => X i t, ha, han, ha1, continuous_pi hX, funext hX1, fun t ht i =>
      ⟨(haX i t ht).1, by rw [(haX i t ht).2, hqm]; rfl⟩⟩
  obtain ⟨a, X, ha, han, ha1, hX, hX1, haX⟩ := hval x hx hx1
  obtain ⟨a', Y, ha', han', ha1', hY, hY1, haY⟩ := hval y hy hy1
  -- the first side
  obtain ⟨A₀, hA₀, hA₀s, hA₀f, hA₀z, hA₀1, hA₀h⟩ := exists_sideFamily e
    C.isCutSystem_left
    (by
      rw [C.left_union_range]
      exact (isOpen_compl_iff.2 C.splitting.isClosed_right).union
        C.isLocalDiffeomorph.isOpen_range)
    (C.isOpen_below hb) (isOpen_compl_iff.1 (C.isOpen_above b)) subset_union_left
    (union_subset subset_union_left fun z ⟨⟨p, h⟩, ⟨_, hh⟩, hz⟩ => hz ▸
      (le_or_gt h 0).imp (C.collar_mem_left p h).2 fun h0 =>
        C.collar_mem_heights.2 ⟨h0.le, (mem_Iio.1 hh).le⟩)
    (union_subset_union_right _ (image_subset_range _ _)) ha han ha1
  -- the second side
  obtain ⟨B₀, hB₀, hB₀s, hB₀f, hB₀z, hB₀1, hB₀h⟩ := exists_sideFamily e
    C.isCutSystem_right
    (by
      rw [C.right_union_range]
      exact (isOpen_compl_iff.2 C.splitting.isClosed_left).union
        C.isLocalDiffeomorph.isOpen_range)
    (O := C.Uᶜ ∪ C.heights (Ioi (-1))) (K := C.V ∪ C.heights (Icc (-1) 0))
    ((isOpen_compl_iff.2 C.splitting.isClosed_left).union (C.isOpen_heights isOpen_Ioi))
    (C.splitting.isClosed_right.union ((isCompact_univ.prod isCompact_Icc).image
      C.isLocalDiffeomorph.contMDiff.continuous).isClosed)
    (fun z hz => (em (z ∈ C.U)).elim (fun hU => Or.inr <| by
      obtain ⟨⟨p, h⟩, ⟨-, rfl : h = 0⟩, rfl⟩ := C.inter_subset ⟨hU, hz⟩
      exact C.collar_mem_heights.2 (mem_Ioi.2 (by norm_num))) Or.inl)
    (union_subset (fun z hz => Or.inl ((C.splitting.union_eq_univ.ge (mem_univ z)).resolve_left hz))
      fun z ⟨⟨p, h⟩, ⟨_, hh⟩, hz⟩ => hz ▸ (le_or_gt 0 h).imp (C.collar_mem_right p h).2
        fun h0 => C.collar_mem_heights.2 ⟨(mem_Ioi.1 hh).le, h0.le⟩)
    (union_subset_union_right _ (image_subset_range _ _)) ha' han' ha1'
  let W := ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)
  let pU : W → ℝ × (Fin g → ℍ[ℝ]) := fun v => (v.1, v.2.1)
  let pV : W → ℝ × (Fin g → ℍ[ℝ]) := fun v => (v.1, v.2.2.1)
  have hpU : ContDiff ℝ ∞ pU := contDiff_fst.prodMk contDiff_snd.fst
  have hpV : ContDiff ℝ ∞ pV := contDiff_fst.prodMk contDiff_snd.snd.fst
  have hcomp : ∀ {p : W → ℝ × (Fin g → ℍ[ℝ])} {F : ℝ × (Fin g → ℍ[ℝ]) → Form M},
      ContDiff ℝ ∞ p → (∀ c, ContMDiff (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ])).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun q : (ℝ × (Fin g → ℍ[ℝ])) × M => F q.1 c q.2) →
      ∀ c, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : W × M => F (p q.1) c q.2 :=
    fun hp hF c => (hF c).comp ((hp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨A, hA, hAs, hA0, hAlow, hAline, hAeq⟩ := C.exists_layerTower e T hb hb'
    (hcomp hpU hA₀s) (fun v => hA₀ _) (fun v => hA₀f _)
    (s := fun v k => C.bandSign e (T k) * v.2.2.2 k)
    (fun k => contDiff_const.mul ((contDiff_apply ℝ ℝ k).comp contDiff_snd.snd.snd))
  have hc : Continuous fun t : ℝ => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hp1 : ∀ t ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t := fun t ht => by
    rw [projIcc_of_mem zero_le_one ht]
  let w : ℝ → W := fun t => let r : ℝ := projIcc (0 : ℝ) 1 zero_le_one t; (r, X r, Y r, u r)
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = (t, X t, Y t, u t) := fun t ht => by simp [w, hp1 t ht]
  have hw1 : w 1 = (1, 0, 0, 0) := by rw [hw 1 (right_mem_Icc.2 zero_le_one), hX1, hY1, hu1]
  -- the values of the sides as functions of the parameter
  have hval : ∀ v : W,
      (∀ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e (A v) Subtype.val τ →
        ∀ i, (C.leftTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
          Quaternion.toMatrix (a i v.1 * NormedSpace.exp (v.2.1 i).im)) ∧
      ∀ τ : PathTransport C.V (unitary ℍ[ℝ]), IsFlatTransport e (B₀ (pV v)) Subtype.val τ →
        ∀ i, (C.rightTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
          Quaternion.toMatrix (a' i v.1 * NormedSpace.exp (v.2.2.1 i).im) := fun v =>
    ⟨fun τ hτ i => by
      have hlow : ∀ z : C.U, ∀ᶠ z' in 𝓝 (z : M), ∀ c, A₀ (pU v) c z' = A v c z' := fun z =>
        eventually_of_mem ((C.isOpen_below (by norm_num)).mem_nhds (Or.inl z.2))
          fun z' hz' c => (hAlow _ z' hz' c).symm
      have hflat : ∀ z : C.U, ∀ᶠ z' in 𝓝 (z : M), ∀ c, starCurvature e (A v) c z' = 0 :=
        fun z => by
        filter_upwards [eventually_eventually_nhds.2 (hlow z),
          (C.isOpen_below hb).mem_nhds (Or.inl z.2)] with z' hz' hb'' c
        rw [starCurvature_congr_germ e (fun c' => hz'.mono fun q hq => (hq c').symm) c]
        exact hA₀f _ z' hb'' c
      have h := hA₀h (pU v) τ (hτ.congr (hA _) continuous_subtype_val hflat (hA₀ _) hlow) i
      rw [CollarLayers.leftTuple, coe_unitaryMatrix, h],
    fun τ hτ i => by rw [CollarLayers.rightTuple, coe_unitaryMatrix, hB₀h _ τ hτ i]⟩
  refine ⟨A, fun v => B₀ (pV v), w, ⟨hA, hAs⟩, ⟨fun v => hB₀ _, hcomp hpV hB₀s⟩, hAeq,
    fun v z hz => ?_, fun v z hz => hB₀f _ z ?_, fun v h => ?_,
    hc.prodMk ((hX.comp hc).prodMk ((hY.comp hc).prodMk (hu.comp hc))),
    fun t ht => ?_, ?_, ?_,
    ⟨a, a', fun i => ⟨ha i, ha' i⟩, fun i t => ⟨han i t, han' i t⟩, hval⟩,
    fun t ht => ⟨fun τ hτ => funext fun i => Subtype.ext ?_,
      fun τ hτ => funext fun i => Subtype.ext ?_⟩⟩
  · refine eventually_of_mem
      (((isOpen_compl_iff.2 C.splitting.isClosed_left).union
        (C.isOpen_heights isOpen_Ioi)).mem_nhds ?_) fun z' hz' => hB₀f _ z' hz'
    by_cases hU : z ∈ C.U
    · obtain ⟨⟨p, h⟩, ⟨-, rfl : h = 0⟩, rfl⟩ := C.inter_subset ⟨hU, hz⟩
      exact Or.inr (C.collar_mem_heights.2 (mem_Ioi.2 (by norm_num)))
    · exact Or.inl hU
  · rcases hz with hz | hz
    · exact Or.inr hz
    by_cases hU : z ∈ C.U
    · obtain ⟨⟨p, h⟩, ⟨-, rfl : h = 0⟩, rfl⟩ := C.inter_subset ⟨hU, hz⟩
      exact Or.inr (C.collar_mem_heights.2 (mem_Ioi.2 (by norm_num)))
    · exact Or.inl hU
  · have hbase : ∀ k, C.base ∉ innerStrip (C.band (T k)).band := fun k hk =>
      (C.band (T k)).base_notMem (subset_closure (image_mono (prod_mono subset_rfl
        (Icc_subset_Icc (by norm_num) (by norm_num))) hk))
    have hU1 := eventually_all.2 fun i => eventually_eventually_nhds.2 (hlineU i h)
    have hV1 := eventually_all.2 fun i => eventually_eventually_nhds.2 (hlineV i h)
    have hcol := (C.isLocalDiffeomorph.isOpen_range).mem_nhds (mem_range_self (C.base, h))
    have hA' := eventually_all.2 fun c => hAline v C.base h hbase c
    filter_upwards [hU1, hV1, hcol, hA'] with z hzU hzV hzr hzA c
    exact ⟨(hzA c).trans (hA₀z _ z (Or.inr hzr) hzU c), hB₀z _ z (Or.inr hzr) hzV c⟩
  · rw [hw t ht]
    exact ⟨rfl, rfl, fun i => (haX t ht i).1, fun i => (haY t ht i).1⟩
  · rw [hw1, hA0 _ (funext fun k => by simp)]
    exact hA₀1
  · show B₀ (pV (w 1)) = 0
    rw [hw1]
    exact hB₀1
  · rw [(hval (w t)).1 τ hτ i, hw t ht]
    exact (haX t ht i).2
  · rw [(hval (w t)).2 τ hτ i, hw t ht]
    exact (haY t ht i).2

end FarTopology.InstantonClosed.Casson.CollarLayers
