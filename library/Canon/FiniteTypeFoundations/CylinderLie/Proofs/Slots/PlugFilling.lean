/-
A filling by a plugged tangle as a filling by the tangle which is plugged in.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermUnique

/-!
# Fillings by plugged tangles

When a tangle `X` is plugged into a box which a trivial tangle `Γ` crosses in straight slots, a
motion of space brings `Γ` to the straight tangle, and the box, squeezed onto the slab, becomes a
placed copy of space in which `X` takes the place of the lines.  A filling by an untwisted germ of
the plugged tangle is then one by an untwisted germ of `X`, along the lines of the placed copy.

## Main results

* `FiniteTypeFoundations.Slots.exists_boxPlacement`: space placed in the box of a plug.
* `FiniteTypeFoundations.Slots.IsFilling.exists_of_plug`: the filling along the placed lines.
-/

open Set Function Filter Topology TopManifold AlgebraicTopology SingularHomology
open FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight columnMap columnX columnY plugArcs slotBox slot slotLine)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m n : ℕ}

/-- The determinant of a linear map of space which scales each coordinate. -/
theorem det_of_apply_eq_mul (L : Space →L[ℝ] Space) (d : Fin 3 → ℝ)
    (h : ∀ v i, L v i = d i * v i) : L.det = d 0 * d 1 * d 2 := by
  show LinearMap.det (L : Space →ₗ[ℝ] Space) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h]

/-- An increasing map of the line into the unit interval which commutes with the strands of a
tangle: it fixes the heights and times at which the tangle is not straight. -/
theorem exists_slabSqueeze (X : SlabTangle m 0) : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧
    (∀ t, 0 < deriv s t) ∧ (∀ t, s t ∈ Ioo (0 : ℝ) 1) ∧
    (∀ i t, (!₂[X.toFun i t 0, X.toFun i t 1, s (X.toFun i t 2)] : Space) = X.toFun i (s t)) ∧
    ∀ i t, t ∉ range s → X.toFun i t = (straight m 0).toFun i t := by
  obtain ⟨δ, hδ, hv⟩ := X.vertical
  set d := min δ (1 / 2) / 2 with hd
  have hd0 : 0 < d := by positivity
  have hdδ : d < δ := by linarith [min_le_left δ (1 / 2 : ℝ)]
  have hd4 : d ≤ 1 / 4 := by linarith [min_le_right δ (1 / 2 : ℝ)]
  set K : Set ℝ := (⋃ i : Fin m, (fun t => X.toFun i t 2) '' Icc d (1 - d)) ∪ {d, 1 - d} with hK
  have hKc : IsCompact K := (isCompact_iUnion fun i => isCompact_Icc.image
    ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (X.smooth i).continuous)).union
      (Set.toFinite _).isCompact
  have hKne : K.Nonempty := ⟨d, .inr (.inl rfl)⟩
  have hKI : K ⊆ Ioo (0 : ℝ) 1 := by
    rintro x (hx | hx | hx)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact X.mem_slab i t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hx]
      constructor <;> linarith
    · rw [mem_singleton_iff] at hx
      rw [hx]
      constructor <;> linarith
  obtain ⟨a, haK, ha⟩ := hKc.exists_isLeast hKne
  obtain ⟨b, hbK, hb⟩ := hKc.exists_isGreatest hKne
  obtain ⟨s, hs, hsd, hsr, hsf⟩ := Canon.SlabTangle.exists_interval_squeeze (hKI haK).1 (ha hbK)
    (hKI hbK).2
  have hfix : ∀ x ∈ K, s x = x := fun x hx => hsf x ⟨ha hx, hb hx⟩
  have hmono := strictMono_of_deriv_pos hsd
  refine ⟨s, hs, hsd, hsr, fun i t => ?_, fun i t ht => ?_⟩
  · by_cases htm : t ∈ Icc d (1 - d)
    · have hst : s t = t := hsf t ⟨(ha (.inr (.inl rfl))).trans htm.1,
        htm.2.trans (hb (.inr (.inr rfl)))⟩
      rw [hst, hfix _ (.inl (mem_iUnion.2 ⟨i, t, htm, rfl⟩))]
      ext l
      fin_cases l <;> simp
    · have hout : t < δ ∨ 1 - δ < t := by
        rcases not_and_or.1 htm with h | h
        · exact .inl (by linarith [not_le.1 h])
        · exact .inr (by linarith [not_le.1 h])
      have hsout : s t < δ ∨ 1 - δ < s t := by
        rcases not_and_or.1 htm with h | h
        · exact .inl (by linarith [hmono (not_le.1 h), hfix d (.inr (.inl rfl))])
        · exact .inr (by linarith [hmono (not_le.1 h), hfix (1 - d) (.inr (.inr rfl))])
      rw [hv i t hout, hv i (s t) hsout]
      ext l
      fin_cases l <;> simp
  · rw [Canon.SlabTangle.straight_toFun]
    refine hv i t ?_
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    exact ht ⟨t, hsf t ⟨(ha (.inr (.inl rfl))).trans (by linarith [hn.1]),
      le_trans (by linarith [hn.2]) (hb (.inr (.inr rfl)))⟩⟩

/-- **Space placed in the box of a plug.**  An embedding of space into the box meets the crossing
tangle in its lines, and the plugged tangle is made of what is left of the crossing tangle and the
placed strands of the tangle which is plugged in. -/
theorem exists_boxPlacement {e : Space → Space} {Γ : SlabTangle n 0}
    (hc : SlabTangle.Crosses e (∅ : Finset (Fin m)) Γ) (X : SlabTangle m 0) :
    ∃ J : Space → Space, ContDiff ℝ ∞ J ∧ (∀ x, 0 < (fderiv ℝ J x).det) ∧ Injective J ∧
      (∀ x, J x ∈ (⋃ i, range (Γ.toFun i)) ↔ x ∈ lineTubes m 0) ∧
      (⋃ i, range ((hc.plug X).toFun i)) =
        (⋃ i, range (Γ.toFun i)) \ range J ∪ J '' ⋃ p, range (X.toFun p) := by
  obtain ⟨s, hs, hsd, hsr, hsX, hsout⟩ := exists_slabSqueeze X
  let sq : Space → Space := fun x => !₂[x 0, x 1, s (x 2)]
  have hsq : ContDiff ℝ ∞ sq := by
    refine contDiff_euclidean.2 fun i => ?_
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    fin_cases i <;> simp [sq]
    exacts [hc 0, hc 1, hs.comp (hc 2)]
  have hsqi : Injective sq := fun x y he => by
    have h0 := congrArg (fun v : Space => v 0) he
    have h1 := congrArg (fun v : Space => v 1) he
    have h2 := congrArg (fun v : Space => v 2) he
    simp [sq] at h0 h1 h2
    ext i
    fin_cases i
    exacts [h0, h1, (strictMono_of_deriv_pos hsd).injective h2]
  have hJi : Injective (e ∘ columnMap m ∘ sq) :=
    hc.isPositiveEmbedding.1.injective.comp (Canon.SlabTangle.columnMap_injective.comp hsqi)
  have hbox : ∀ x, columnMap m (sq x) ∈ slotBox m := fun x =>
    Canon.SlabTangle.columnMap_mem_slotBox (by simpa [sq] using Ioo_subset_Icc_self (hsr (x 2)))
  have hdet : ∀ x, 0 < (fderiv ℝ (e ∘ columnMap m ∘ sq) x).det := fun x => by
    have hcd : DifferentiableAt ℝ (columnMap m ∘ sq) x :=
      (Canon.SlabTangle.contDiff_columnMap.comp hsq).differentiable (by simp) x
    rw [fderiv_comp x (hc.isPositiveEmbedding.2.1.contDiff.differentiable (by simp) _) hcd,
      fderiv_comp x (Canon.SlabTangle.contDiff_columnMap.differentiable (by simp) _)
        (hsq.differentiable (by simp) x)]
    have hsqd : ∀ v i, fderiv ℝ sq x v i = ![1, 1, deriv s (x 2)] i * v i := fun v i => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hsq.differentiable (by simp) x).hasFDerivAt (f := sq)
      have hp : ∀ k : Fin 3, HasFDerivAt (fun v : Space => v k)
          (EuclideanSpace.proj (𝕜 := ℝ) k) x := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      have h2 : HasFDerivAt (fun y => sq y i)
          (![1, 1, deriv s (x 2)] i • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
        fin_cases i
        · simpa [sq] using hp 0
        · simpa [sq] using hp 1
        · simpa [sq, Function.comp_def] using
            (hs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (hp 2)
      simpa using congrArg (fun L : Space →L[ℝ] ℝ => L v) (h1.unique h2)
    have h1 : 0 < (fderiv ℝ (columnMap m) (sq x) ∘L fderiv ℝ sq x).det := by
      rw [det_of_apply_eq_mul _ (fun i => ![deriv (columnX m) (sq x 0), deriv (columnY m) (sq x 1),
        3] i * ![1, 1, deriv s (x 2)] i) fun v i => by
          rw [ContinuousLinearMap.comp_apply, Canon.SlabTangle.fderiv_columnMap_apply, hsqd,
            mul_assoc]]
      have hX := (Canon.SlabTangle.column_spec m).2.2.1 (sq x 0)
      have hY := (Canon.SlabTangle.column_spec m).2.2.2.1 (sq x 1)
      simp
      nlinarith [mul_pos hX hY, mul_pos (mul_pos hX hY) (hsd (x 2))]
    show 0 < LinearMap.det (((fderiv ℝ e (columnMap m (sq x))).toLinearMap).comp
      (fderiv ℝ (columnMap m) (sq x) ∘L fderiv ℝ sq x).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (det_pos_of_isPositiveEmbedding hc.isPositiveEmbedding _) h1
  -- the strands in the box
  have hX' : ∀ p t, sq (X.toFun p t) = X.toFun p (s t) := hsX
  have hΓ : (⋃ i, range (Γ.toFun i)) ∩ e '' slotBox m = e '' ⋃ p : Fin m, slot p := by
    rw [iUnion_range_inter_box Γ hc.height, hc.straight]
    simp
  have hP : (⋃ i, range ((hc.plug X).toFun i)) ∩ e '' slotBox m =
      e '' (columnMap m '' X.image) := by
    rw [iUnion_range_inter_box _ hc.height, ← Canon.SlabTangle.iUnion_plugArcs,
      (hc.isInserted_plug (X := X)).2.2.2.2.1]
    simp
  have hline : ∀ x, x ∈ lineTubes m 0 ↔ ∃ p : Fin m, ∃ t, (straight m 0).toFun p t = x :=
    fun x => by rw [lineTubes_zero_eq_iUnion]; simp
  refine ⟨e ∘ columnMap m ∘ sq, hc.isPositiveEmbedding.2.1.contDiff.comp
    (Canon.SlabTangle.contDiff_columnMap.comp hsq), hdet, hJi, fun x => ?_, ?_⟩
  · constructor
    · intro hx
      obtain ⟨_, hp, hpe⟩ := hΓ.subset ⟨hx, mem_image_of_mem e (hbox x)⟩
      obtain ⟨p, z, -, rfl⟩ := mem_iUnion.1 hp
      have hz := hc.isPositiveEmbedding.1.injective hpe
      rw [Canon.BraidWord.strand_nil] at hz
      have e1 : !₂[(p : ℝ) + 1, 0, z] = columnMap m !₂[(p : ℝ) + 1, 0, (z + 1) / 3] := by
        rw [Canon.SlabTangle.columnMap_vertical, Canon.SlabTangle.slotLine_eq]
        ext l
        fin_cases l <;> simp
        ring
      rw [e1] at hz
      have h0 := Canon.SlabTangle.columnMap_injective hz
      have a0 := congrArg (fun v : Space => v 0) h0
      have a1 := congrArg (fun v : Space => v 1) h0
      simp [sq] at a0 a1
      exact ⟨p, by simp [lineCoord, ← a0, ← a1, Complex.ext_iff]⟩
    · rw [hline]
      rintro ⟨p, t, rfl⟩
      refine (hΓ.symm.subset ⟨_, mem_iUnion.2 ⟨p, 3 * s t - 1, ?_, rfl⟩, ?_⟩).1
      · exact ⟨by linarith [(hsr t).1], by linarith [(hsr t).2]⟩
      · simp [sq, Canon.SlabTangle.columnMap_vertical, slotLine]
  · have hsd' := iUnion_range_sdiff_box (hc.isInserted_plug (X := X))
    refine Subset.antisymm (fun y hy => ?_) ?_
    · by_cases hyb : y ∈ e '' slotBox m
      · obtain ⟨_, ⟨_, hu, rfl⟩, rfl⟩ := hP.subset ⟨hy, hyb⟩
        obtain ⟨p, t, ht, rfl⟩ := mem_iUnion.1 hu
        by_cases htr : t ∈ range s
        · obtain ⟨t', rfl⟩ := htr
          exact .inr ⟨X.toFun p t', mem_iUnion.2 ⟨p, t', rfl⟩, by simp [Function.comp_apply, hX']⟩
        · refine .inl ⟨?_, ?_⟩
          · rw [hsout p t htr]
            refine (hΓ.symm.subset ⟨_, mem_iUnion.2 ⟨p, 3 * t - 1, ?_, rfl⟩, ?_⟩).1
            · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            · simp [Canon.SlabTangle.columnMap_vertical, slotLine]
          · rintro ⟨x, hx⟩
            have h0 := Canon.SlabTangle.columnMap_injective
              (hc.isPositiveEmbedding.1.injective hx)
            rw [hsout p t htr] at h0
            have h2 := congrArg (fun v : Space => v 2) h0
            simp [sq] at h2
            exact htr ⟨_, h2⟩
      · have hyΓ : y ∈ ⋃ i, range (Γ.toFun i) :=
          ((hsd').symm.subset ⟨hy, hyb⟩).1
        exact .inl ⟨hyΓ, fun ⟨x, hx⟩ => hyb (hx ▸ mem_image_of_mem e (hbox x))⟩
    · rintro y (⟨hy, hyJ⟩ | ⟨x, hx, rfl⟩)
      · by_cases hyb : y ∈ e '' slotBox m
        · obtain ⟨_, hu, rfl⟩ := hΓ.subset ⟨hy, hyb⟩
          obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hu
          have hz3 : (z + 1) / 3 ∈ Icc (0 : ℝ) 1 := Canon.SlabTangle.div_three_mem_Icc.2 hz
          have hnr : (z + 1) / 3 ∉ range s := by
            rintro ⟨t, ht⟩
            refine hyJ ⟨(straight m 0).toFun p t, ?_⟩
            simp [sq, ht, Canon.SlabTangle.columnMap_vertical, slotLine]
            ring_nf
          refine (hP.symm.subset ⟨_, ⟨_, mem_iUnion.2 ⟨p, _, hz3, rfl⟩, rfl⟩, ?_⟩).1
          rw [hsout p _ hnr]
          simp [Canon.SlabTangle.columnMap_vertical, slotLine]
          ring_nf
        · exact ((hsd').subset ⟨hy, hyb⟩).1
      · obtain ⟨p, t, rfl⟩ := mem_iUnion.1 hx
        refine (hP.symm.subset ⟨_, ⟨_, mem_iUnion.2 ⟨p, s t, Ioo_subset_Icc_self (hsr t), rfl⟩,
          rfl⟩, ?_⟩).1
        simp [hX']

/-- An injective smooth map of space with positive Jacobian is an open embedding. -/
theorem isOpenEmbedding_of_det_pos {J : Space → Space} (hJ : ContDiff ℝ ∞ J) (hi : Injective J)
    (hd : ∀ x, 0 < (fderiv ℝ J x).det) : IsOpenEmbedding J :=
  .of_continuous_injective_isOpenMap hJ.continuous hi fun _ hA =>
    (Manifold.contDiffOn_invFunOn_of_bijective_fderiv hA hJ.contDiffOn hi.injOn fun x _ =>
      ((fderiv ℝ J x).toContinuousLinearEquivOfDetNeZero (hd x).ne').bijective).1

/-- A germ placed by an embedding of space is smooth with positive Jacobian, and the identity
outside the placed part where it moves points. -/
theorem exists_placedGerm {X : SlabTangle m 0} {k : Space → Space} {V : Set Space}
    (hk : IsLineGerm X k V) {j : Space → Space} (hj : ContDiff ℝ ∞ j) (hji : Injective j)
    (hjd : ∀ x, 0 < (fderiv ℝ j x).det) :
    ∃ C, IsCompact C ∧ Cᶜ ⊆ (j '' Vᶜ)ᶜ ∧ (∀ y ∉ C, Function.extend j (j ∘ k) id y = y) ∧
      InjOn (Function.extend j (j ∘ k) id) (j '' Vᶜ)ᶜ ∧
      ContDiffOn ℝ ∞ (Function.extend j (j ∘ k) id) (j '' Vᶜ)ᶜ ∧
      ∀ y ∈ (j '' Vᶜ)ᶜ, 0 < (fderiv ℝ (Function.extend j (j ∘ k) id) y).det := by
  have hjo := isOpenEmbedding_of_det_pos hj hji hjd
  set K := Function.extend j (j ∘ k) id with hKdef
  have hKj : ∀ x, K (j x) = j (k x) := fun x => hji.extend_apply _ _ x
  have hKout : ∀ y ∉ range j, K y = y := fun y hy => Function.extend_apply' _ _ _ hy
  obtain ⟨C, hC, hCV, hid⟩ := hk.eventually_id
  have hKid : ∀ y ∉ j '' C, K y = y := fun y hy => by
    by_cases hr : y ∈ range j
    · obtain ⟨x, rfl⟩ := hr
      rw [hKj, hid x fun hx => hy ⟨x, hx, rfl⟩]
    · exact hKout y hr
  refine ⟨j '' C, hC.image hjo.continuous,
    compl_subset_compl.2 (image_mono (compl_subset_comm.1 hCV)), hKid, ?_, ?_⟩
  · intro y hy y' hy' he
    have hmem : ∀ {x}, j x ∈ (j '' Vᶜ)ᶜ → x ∈ V := fun hx => not_not.1 fun hn => hx ⟨_, hn, rfl⟩
    by_cases hr : y ∈ range j <;> by_cases hr' : y' ∈ range j
    · obtain ⟨x, rfl⟩ := hr
      obtain ⟨x', rfl⟩ := hr'
      rw [hKj, hKj] at he
      rw [hk.injOn (hmem hy) (hmem hy') (hji he)]
    · obtain ⟨x, rfl⟩ := hr
      rw [hKj, hKout y' hr'] at he
      exact absurd ⟨_, he⟩ hr'
    · obtain ⟨x', rfl⟩ := hr'
      rw [hKout y hr, hKj] at he
      exact absurd ⟨_, he.symm⟩ hr
    · rwa [hKout y hr, hKout y' hr'] at he
  have hloc : ∀ y ∈ (j '' Vᶜ)ᶜ, ContDiffAt ℝ ∞ K y ∧ 0 < (fderiv ℝ K y).det := fun y hy => by
    by_cases hr : y ∈ range j
    · obtain ⟨x, rfl⟩ := hr
      have hxV : x ∈ V := not_not.1 fun hn => hy ⟨x, hn, rfl⟩
      obtain ⟨ho, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
        hj.contDiffOn hji.injOn fun x _ =>
          ((fderiv ℝ j x).toContinuousLinearEquivOfDetNeZero (hjd x).ne').bijective
      have hyj : j x ∈ j '' univ := mem_image_of_mem j (mem_univ x)
      have hleft : invFunOn j univ (j x) = x := hji.injOn.leftInvOn_invFunOn (mem_univ x)
      have hkx : ContDiffAt ℝ ∞ k x := hk.contDiffOn.contDiffAt (hk.isOpen.mem_nhds hxV)
      have hev : K =ᶠ[𝓝 (j x)] (j ∘ k) ∘ invFunOn j univ :=
        eventually_of_mem (ho.mem_nhds hyj) fun z hz => by
          obtain ⟨x', -, rfl⟩ := hz
          rw [hKj, Function.comp_apply, hji.injOn.leftInvOn_invFunOn (mem_univ x')]
          rfl
      have hKd : ContDiffAt ℝ ∞ K (j x) := by
        refine (ContDiffAt.comp (j x) ?_ (hinv.contDiffAt (ho.mem_nhds hyj))).congr_of_eventuallyEq
          hev
        rw [hleft]
        exact hj.contDiffAt.comp x hkx
      refine ⟨hKd, ?_⟩
      have h1 := fderiv_comp x (hKd.differentiableAt (by simp)) (hj.differentiable (by simp) x)
      rw [show K ∘ j = j ∘ k from funext hKj, fderiv_comp x (hj.differentiable (by simp) _)
        (hkx.differentiableAt (by simp))] at h1
      have h2 := congrArg (fun L : Space →L[ℝ] Space => LinearMap.det L.toLinearMap) h1
      replace h2 : LinearMap.det ((fderiv ℝ K (j x)).toLinearMap.comp (fderiv ℝ j x).toLinearMap) =
        LinearMap.det ((fderiv ℝ j (k x)).toLinearMap.comp (fderiv ℝ k x).toLinearMap) := h2.symm
      rw [LinearMap.det_comp, LinearMap.det_comp] at h2
      have h3 := mul_pos (hjd (k x)) (hk.det_pos x hxV)
      simp only [ContinuousLinearMap.det] at h3 ⊢
      rw [← h2] at h3
      exact (pos_iff_pos_of_mul_pos h3).2 (hjd x)
    · have hev : K =ᶠ[𝓝 y] id := eventually_of_mem
        ((hC.image hjo.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩)
        hKid
      refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  exact ⟨fun y hy => (hloc y hy).1.contDiffWithinAt, fun y hy => (hloc y hy).2⟩

/-- **A filling by a plugged tangle** is one by an untwisted germ of the tangle plugged in, along
lines placed in the box. -/
theorem IsFilling.exists_of_plug {M N : Cobordism g f} {E : Space → M.carrier} {n : ℕ}
    (hE : IsLineEmbedding M E n) {e : Space → Space} {Γ : SlabTangle n 0}
    (hc : SlabTangle.Crosses e (∅ : Finset (Fin m)) Γ) (hi : Γ.IsIsotopic (straight n 0))
    {X : SlabTangle m 0} (hX : X.IsCongruent 4 (straight m 0)) {h : Space → Space} {U : Set Space}
    (hh : IsLineGerm (hc.plug X) h U) (hu : IsUntwisted n h U)
    (hN : IsFilling M E n h U N) :
    ∃ (E₂ : Space → M.carrier) (h₂ : Space → Space) (U₂ : Set Space), IsLineEmbedding M E₂ m ∧
      IsLineGerm X h₂ U₂ ∧ IsUntwisted m h₂ U₂ ∧ IsFilling M E₂ m h₂ U₂ N := by
  obtain ⟨J, hJ, hJd, hJi, hJΓ, hplug⟩ := exists_boxPlacement hc X
  obtain ⟨Ψ, C, hC, hfix, hΨ, hΨs, hΨd, hΨc, hΨimg⟩ := exists_motion hi
  set χ := Ψ.symm with hχdef
  have hχimg : χ '' lineTubes n 0 = ⋃ i, range (Γ.toFun i) := by
    rw [lineTubes_zero_eq_iUnion, ← hΨimg, hχdef, image_image]
    simp
  have hχfix : ∀ y ∉ C, χ y = y := fun y hy => Ψ.symm_apply_eq.2 (hfix y hy).symm
  have hχd : ∀ y, 0 < (fderiv ℝ χ y).det := fun y => by
    have h1 := fderiv_comp y (hΨ.differentiable (by simp) (χ y)) (hΨs.differentiable (by simp) y)
    rw [show (Ψ : Space → Space) ∘ χ = id from funext Ψ.apply_symm_apply, fderiv_id] at h1
    have h2 := congrArg (fun L : Space →L[ℝ] Space => LinearMap.det L.toLinearMap) h1
    replace h2 : LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) =
      LinearMap.det ((fderiv ℝ Ψ (χ y)).toLinearMap.comp (fderiv ℝ χ y).toLinearMap) := h2
    rw [LinearMap.det_id, LinearMap.det_comp] at h2
    exact (pos_iff_pos_of_mul_pos (h2.symm ▸ one_pos : (0 : ℝ) <
      LinearMap.det (fderiv ℝ Ψ (χ y)).toLinearMap *
        LinearMap.det (fderiv ℝ χ y).toLinearMap)).1 (hΨd (χ y))
  set j : Space → Space := Ψ ∘ J with hjdef
  have hj : ContDiff ℝ ∞ j := hΨ.comp hJ
  have hji : Injective j := Ψ.injective.comp hJi
  have hjd : ∀ x, 0 < (fderiv ℝ j x).det := fun x => by
    rw [hjdef, fderiv_comp x (hΨ.differentiable (by simp) _) (hJ.differentiable (by simp) x)]
    show 0 < LinearMap.det ((fderiv ℝ Ψ (J x)).toLinearMap.comp (fderiv ℝ J x).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (hΨd _) (hJd x)
  have hjo := isOpenEmbedding_of_det_pos hj hji hjd
  have hχj : ∀ x, χ (j x) = J x := fun x => Ψ.symm_apply_apply _
  have hjL : ∀ x, j x ∈ lineTubes n 0 ↔ x ∈ lineTubes m 0 := fun x => by
    rw [← hJΓ x, ← hχimg, ← hχj x, χ.injective.mem_set_image]
  set A := lineTubes n 0 \ range j with hAdef
  have hAL : A ∪ j '' lineTubes m 0 = lineTubes n 0 := by
    ext y
    constructor
    · rintro (hy | ⟨x, hx, rfl⟩)
      exacts [hy.1, (hjL x).2 hx]
    · intro hy
      by_cases hr : y ∈ range j
      · obtain ⟨x, rfl⟩ := hr
        exact .inr ⟨x, (hjL x).1 hy, rfl⟩
      · exact .inl ⟨hy, hr⟩
  -- the germ of the tangle plugged in, placed
  obtain ⟨k, V, -, hk, hp, -⟩ := (reaches_of_isCongruent (l := 1) le_rfl hX).2 id univ
    (.id_straight isOpen_univ (subset_univ _) (by simp))
  obtain ⟨C₁, hC₁, hC₁U, hKid, hKi, hKs, hKd⟩ := exists_placedGerm hk hj hji hjd
  set K := Function.extend j (j ∘ k) id with hKdef
  have hKj : ∀ x, K (j x) = j (k x) := fun x => hji.extend_apply _ _ x
  have hKout : ∀ y ∉ range j, K y = y := fun y hy => Function.extend_apply' _ _ _ hy
  set U' := (j '' Vᶜ)ᶜ with hU'def
  have hU'c : IsCompact U'ᶜ := by
    rw [hU'def, compl_compl]
    exact hk.isCompact_compl.image hj.continuous
  have hU'o : IsOpen U' := by
    rw [← compl_compl U']
    exact hU'c.isClosed.isOpen_compl
  have hlU' : lineTubes n 0 ⊆ U' := by
    rintro y hy ⟨x, hx, rfl⟩
    exact hx (hk.lines_subset ((hjL x).1 hy))
  have hKL : K '' lineTubes n 0 = A ∪ j '' (k '' lineTubes m 0) := by
    conv_lhs => rw [← hAL, image_union, image_image]
    rw [image_congr fun x _ => hKj x, ← image_image j k]
    congr 1
    exact (image_congr fun y hy => hKout y hy.2).trans (image_id' A)
  have himgK : χ '' (K '' lineTubes n 0) = ⋃ i, range ((hc.plug X).toFun i) := by
    rw [hKL, image_union, image_image χ j, image_congr fun x _ => hχj x, hk.image_lineTubes,
      hplug]
    congr 1
    rw [hAdef, image_sdiff χ.injective, hχimg, ← range_comp]
    congr 2
    exact funext hχj
  have hhe : IsLineGerm (hc.plug X) (χ ∘ K) U' := {
    isOpen := hU'o
    lines_subset := hlU'
    contDiffOn := hΨs.comp_contDiffOn hKs
    det_pos := fun y hy => by
      rw [fderiv_comp y (hΨs.differentiable (by simp) _)
        ((hKs.contDiffAt (hU'o.mem_nhds hy)).differentiableAt (by simp))]
      show 0 < LinearMap.det ((fderiv ℝ χ (K y)).toLinearMap.comp (fderiv ℝ K y).toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos (hχd _) (hKd y hy)
    injOn := χ.injective.comp_injOn hKi
    eventually_id := ⟨C ∪ C₁, hC.union hC₁, fun y hy => hC₁U fun hm => hy (.inr hm),
      fun y hy => by rw [Function.comp_apply, hKid y fun hm => hy (.inr hm),
        hχfix y fun hm => hy (.inl hm)]⟩
    image_line := image_range_toFun (γ := straight n 0) (fun i =>
      (χ.continuous.comp_continuousOn hKs.continuousOn).mono
        ((lineTubes_zero_eq_iUnion n).ge.trans' (subset_iUnion_of_subset i Subset.rfl)
          |>.trans hlU')) (hC.union hC₁) (fun y hy => by
        rw [Function.comp_apply, hKid y fun hm => hy (.inr hm), hχfix y fun hm => hy (.inl hm)])
      (by rw [← lineTubes_zero_eq_iUnion, image_comp, himgK]) }
  have hue : IsUntwisted n (χ ∘ K) U' := by
    refine ⟨U', Subset.rfl, hU'o, hlU', hU'c, fun D hD u h0 => ?_⟩
    have key := hp j A hjo disjoint_sdiff_left (hAL ▸ isClosed_lineTubes 0) D (fun y hy => ?_) u
    · simp only [image_id, hAL] at key
      rw [show Function.extend j (j ∘ id) id = id from funext fun y => ?_] at key
      · obtain ⟨Φ, hΦ, hΦ0⟩ := key h0
        have hmem : ∀ z ∉ A ∪ j '' (k '' lineTubes m 0),
            χ z ∉ (χ ∘ K) '' lineTubes n 0 := fun z hz hm => by
          rw [image_comp, hKL, χ.injective.mem_set_image] at hm
          exact hz hm
        let F : C(↥(A ∪ j '' (k '' lineTubes m 0))ᶜ, ↥((χ ∘ K) '' lineTubes n 0)ᶜ) :=
          ⟨fun z => ⟨χ z, hmem z z.2⟩, (χ.continuous.comp continuous_subtype_val).subtype_mk _⟩
        refine ⟨F.comp Φ, fun x => ?_, ?_⟩
        · show χ (Φ x) = χ (K x)
          rw [hΦ]
        · rw [integralH1.map_comp_apply, hΦ0, map_zero]
      · by_cases hr : y ∈ range j
        · obtain ⟨x, rfl⟩ := hr
          rw [hji.extend_apply]
          rfl
        · exact Function.extend_apply' _ _ _ hr
    · rintro (⟨x, hx | hx, rfl⟩ | hA)
      · exact (hD hy).1 ⟨x, hx, rfl⟩
      · exact (hD hy).2 ((hjL x).2 hx)
      · exact (hD hy).2 hA.1
  have hplugc : (hc.plug X).IsCongruent 4 (straight n 0) := by
    refine (hc.plug_isCongruent hX).trans _ _ _ ?_
    rw [hc.plug_straight]
    exact Relation.EqvGen.mono (fun _ _ => Or.inr) _ _ hi
  obtain ⟨i, E', hvia⟩ := hN.of_isIsotopic hE (.refl _) hplugc hh hu hhe hue
  -- along the placed lines
  have hset : (E ∘ j) '' Vᶜ = E '' U'ᶜ := by rw [hU'def, compl_compl, image_comp]
  have hoff : ∀ y ∉ k '' lineTubes m 0, χ (j y) ∉ (χ ∘ K) '' lineTubes n 0 := fun y hy hm => by
    rw [image_comp, hKL, χ.injective.mem_set_image] at hm
    rcases hm with hm | hm
    · exact hm.2 ⟨y, rfl⟩
    · exact hy (hji.mem_set_image.1 hm)
  have hj' : ∀ v, v ∉ lineTubes m 0 → j v ∉ lineTubes n 0 := fun v hv h => hv ((hjL v).1 h)
  have hcarj : ∀ v, Carries spaceClass spaceClass j v := fun v =>
    (carries_spaceClass_of_hasFDerivAt isOpen_univ (mem_univ v) hj.continuous.continuousOn
      hji.injOn (hj.differentiable (by simp) v).hasFDerivAt).1 (hjd v)
  have hcarχ : ∀ v, Carries spaceClass spaceClass χ v := hΨc
  refine ⟨E ∘ j, k, V, ⟨hE.continuousOn.comp hj.continuous.continuousOn hj',
    hE.injOn.comp hji.injOn hj', fun v hv => hE.mem_interior _ (hj' v hv),
    fun v hv => (hcarj v).comp (hE.carries _ (hj' v hv))⟩, hk,
    .of_preserves Subset.rfl hk.isOpen hk.lines_subset hk.isCompact_compl hp, i, E' ∘ χ ∘ j,
    ⟨hset ▸ hvia.continuousOn_outside, hset ▸ hvia.injOn_outside,
    hvia.continuousOn_inside.comp (χ.continuous.comp hj.continuous).continuousOn hoff,
    hvia.injOn_inside.comp (χ.injective.comp hji).injOn hoff,
    fun y hy => hvia.mem_interior _ (hoff y hy),
    fun y hy => ((hcarj y).comp (hcarχ _)).comp (hvia.carries _ (hoff y hy)), hvia.param,
    eq_univ_of_forall fun z => ?_, fun x hx y hy => ?_⟩⟩
  · rcases hvia.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact .inl ⟨x, hset ▸ hx, rfl⟩
    · by_cases hr : χ.symm y ∈ range j
      · obtain ⟨w, hw⟩ := hr
        refine .inr ⟨w, fun hm => hy ?_, by simp [hw]⟩
        rw [image_comp, hKL]
        exact ⟨χ.symm y, .inr ⟨w, hm, hw⟩, χ.apply_symm_apply y⟩
      · have hvL : χ.symm y ∉ lineTubes n 0 := fun hm => hy ⟨χ.symm y, hm, by
          rw [Function.comp_apply, hKout _ hr, χ.apply_symm_apply]⟩
        have hvU : χ.symm y ∈ U' := fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩
        have hxout : E (χ.symm y) ∉ E '' U'ᶜ := fun ⟨v, hv, he⟩ =>
          hv ((hE.injOn (fun hm => hv (hlU' hm)) hvL he) ▸ hvU)
        exact .inl ⟨E (χ.symm y), hset ▸ hxout, (hvia.glue _ hxout y hy).2
          ⟨χ.symm y, ⟨hvU, hvL⟩, rfl, by
            rw [Function.comp_apply, hKout _ hr, χ.apply_symm_apply]⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, hvia.glue x (hset ▸ hx) _ (hoff y hy)]
    constructor
    · rintro ⟨v, ⟨hvU, hvL⟩, rfl, he⟩
      have he' : j y = K v := χ.injective he
      by_cases hr : v ∈ range j
      · obtain ⟨w, rfl⟩ := hr
        rw [hKj] at he'
        exact ⟨w, ⟨not_not.1 fun hn => hvU ⟨w, hn, rfl⟩, fun hm => hvL ((hjL w).2 hm)⟩, rfl,
          hji he'⟩
      · rw [hKout v hr] at he'
        exact absurd ⟨y, he'⟩ hr
    · rintro ⟨w, ⟨hwV, hwL⟩, rfl, rfl⟩
      exact ⟨j w, ⟨fun ⟨x, hx, he⟩ => hx (hji he ▸ hwV), hj' w hwL⟩, rfl, by
        rw [Function.comp_apply, hKj]⟩

end FiniteTypeFoundations.Slots

end
