import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.DualSystem
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleCurves
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarAction

/-!
# Handle systems exist

On a connected surface with a capping and a coframing, bands about a system of curves that does
not separate and about dual curves, the chart of the complement, turned over if it is negative for
the coframing, and paths from the ends to one of them form a handle system.

## Main definitions

* `CobordismLow.CutChart.reflect`: a chart reflected in the axis.

## Main results

* `CobordismLow.CutChart.isPositive_or_reflect`
* `CobordismLow.exists_handleSystem`
-/

noncomputable section

open Set Function Filter Topology Bundle Canon Canon.AxisPunctures
open scoped Manifold ContDiff ComplexConjugate

namespace CobordismLow

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type}

/-- The reflection in the axis keeps the punctured plane. -/
theorem conj_mem_axisComplement {n : ℕ} {z : ℂ} (hz : z ∈ complement n) :
    conj z ∈ complement n := fun k h ↦ hz k <| by
  have := congrArg conj h
  rwa [Complex.conj_conj, Complex.conj_natCast] at this

/-- The reflection in the axis reverses the angle at every end. -/
theorem conj_endPoint {n : ℕ} (l : Option (Fin n)) (r t : ℝ) :
    conj (endPoint l r t) = endPoint l r (-t) := by
  cases l <;> simp [endPoint, ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat]

namespace CutChart

variable {C : EndCapping F ι} {g n : ℕ} {e : Fin g → ℝ × ℝ → F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The chart followed by the reflection in the axis. -/
def reflect (M : CutChart C e n) : CutChart C e n where
  endEquiv := M.endEquiv
  toFun z := M.toFun (conj z)
  invFun x := conj (M.invFun x)
  sign k := -M.sign k
  radius := M.radius
  radius_pos := M.radius_pos
  radius_le := M.radius_le
  contMDiffOn_toFun :=
    M.contMDiffOn_toFun.comp Complex.conjCLE.contDiff.contMDiff.contMDiffOn
      fun _ hz ↦ conj_mem_axisComplement hz
  contMDiffOn_invFun := Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn M.contMDiffOn_invFun
  mapsTo_toFun _ hz := M.mapsTo_toFun (conj_mem_axisComplement hz)
  mapsTo_invFun _ hx := conj_mem_axisComplement (M.mapsTo_invFun hx)
  leftInvOn z hz := by
    change conj (M.invFun (M.toFun (conj z))) = z
    rw [M.leftInvOn (conj_mem_axisComplement hz), Complex.conj_conj]
  rightInvOn x hx := by
    change M.toFun (conj (conj (M.invFun x))) = x
    rw [Complex.conj_conj, M.rightInvOn hx]
  toFun_endPoint i b r t hr hr' := by
    simp only [conj_endPoint, Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    exact M.toFun_endPoint i b r t hr hr'
  incl_toFun_endPoint l r t hr hr' := by
    simp only [conj_endPoint, Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    exact M.incl_toFun_endPoint l r t hr hr'

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The vectors of the reflected chart. -/
theorem chartVector_reflect (M : CutChart C e n) {z : ℂ} (hz : z ∈ complement n) (w : ℂ) :
    M.reflect.chartVector z w = M.chartVector (conj z) (conj w) := by
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓡 2)
    (f := Complex.conjCLE) (g := M.toFun) ⟨z, w⟩
    ((M.contMDiffOn_toFun.contMDiffAt
      (isOpen_complement.mem_nhds (conj_mem_axisComplement hz))).mdifferentiableAt (by simp))
    Complex.conjCLE.differentiableAt.mdifferentiableAt
  refine Eq.trans h ?_
  simp only [chartVector, tangentMap, mfderiv_eq_fderiv, Complex.conjCLE.fderiv]
  rfl

/-- A chart is positive for a coframing, or its reflection is. -/
theorem isPositive_or_reflect (M : CutChart C e n) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    {Θ : TangentBundle (𝓡 2) F → ℂ} (hΘ : IsCoframing Θ) :
    M.IsPositive Θ ∨ M.reflect.IsPositive Θ := by
  set D : ℂ → ℝ := fun z ↦ (conj (M.chartCoframe Θ z 1) * M.chartCoframe Θ z Complex.I).im
    with hD
  have hDc : ContinuousOn D (complement n) :=
    Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn
      ((M.continuousOn_chartCoframe hΘ).clm_apply continuousOn_const)).mul
      ((M.continuousOn_chartCoframe hΘ).clm_apply continuousOn_const))
  have hD0 : ∀ z ∈ complement n, D z ≠ 0 := fun z hz h ↦ by
    have hinj : ∀ w, M.chartCoframe Θ z w = 0 → w = 0 := fun w hw ↦ by
      by_contra hw0
      rw [M.chartCoframe_apply hΘ] at hw
      exact hΘ.ne_zero (M.chartVector_ne_zero he hz hw0) hw
    obtain ⟨x, y, hy, hxy⟩ :=
      exists_combination_eq_zero (fun h0 ↦ one_ne_zero (hinj 1 h0)) h
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    exact hy (by simpa using congrArg Complex.im (hinj _ hxy))
  have hconn := isConnected_axisComplement n
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  rcases (hD0 z₀ hz₀).lt_or_gt with hneg | hpos
  · refine .inr fun z hz ↦ ?_
    have hz' := conj_mem_axisComplement hz
    have hlt : D (conj z) < 0 := by
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := hconn.isPreconnected.intermediate_value hz₀ hz' hDc
        ⟨hneg.le, not_lt.1 hle⟩
      exact hD0 y hy hy0
    rw [M.chartVector_reflect hz, M.chartVector_reflect hz, map_one, Complex.conj_I,
      ← M.chartCoframe_apply hΘ, ← M.chartCoframe_apply hΘ, map_neg, mul_neg, Complex.neg_im,
      neg_pos]
    exact hlt
  · refine .inl fun z hz ↦ ?_
    rw [← M.chartCoframe_apply hΘ, ← M.chartCoframe_apply hΘ]
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := hconn.isPreconnected.intermediate_value hz hz₀ hDc
      ⟨not_lt.1 hle, hpos.le⟩
    exact hD0 y hy hy0

end CutChart

variable [Finite ι]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite ι] in
/-- Finitely many disjoint compact sets have disjoint open neighbourhoods. -/
private theorem exists_open_separation {α : Type*} [Finite α] {K : α → Set F}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ W : α → Set F, (∀ i, IsOpen (W i)) ∧ (∀ i, K i ⊆ W i) ∧ Pairwise (Disjoint on W) := by
  obtain ⟨S, hS, hSd⟩ := (show Pairwise (Disjoint on fun i ↦ 𝓝ˢ (K i)) from fun i j hij ↦
    (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j)
      (hd hij)).disjoint_nhdsSet).exists_mem_filter_of_disjoint
  exact ⟨fun i ↦ interior (S i), fun i ↦ isOpen_interior,
    fun i ↦ subset_interior_iff_mem_nhdsSet.2 (hS i),
    fun i j hij ↦ (hSd hij).mono interior_subset interior_subset⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite ι] in
/-- Off bands lies the complement of the curves that are their cores. -/
private theorem coreCompl_eq_compl {g : ℕ} {e : Fin g → ℝ × ℝ → F}
    (a : Fin g → SimpleClosedCurve (𝓡 2) F)
    (h : ∀ i, range (fun x : ℝ ↦ e i (x, 0)) = (a i).range) :
    coreCompl e = (⋃ i, (a i).range)ᶜ := by
  ext x
  simp only [mem_compl_iff, mem_iUnion, not_exists, coreCompl, mem_ofPred_eq, ← h]
  exact forall_congr' fun i ↦ ⟨fun h ⟨t, ht⟩ ↦ h t ht, fun h t ht ↦ h ⟨t, ht⟩⟩

/-- The paths run from each end to the end `l'`. -/
private def RunTo (C : EndCapping F ι) (γ : ι → ℝ → F) (l' : ι) : Prop :=
  ∀ l, Tendsto (fun t ↦ C.incl (γ l t)) atBot (𝓝 (C.disc l 0)) ∧
    Tendsto (fun t ↦ C.incl (γ l t)) atTop (𝓝 (C.disc l' 0))

omit [IsManifold (𝓡 2) ∞ F] in
/-- Off a compact set that does not separate, paths run from the ends to one of them. -/
private theorem exists_paths_off [ConnectedSpace F] (C : EndCapping F ι) {K : Set F}
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∃ γ : ι → ℝ → F, (∀ l, Continuous (γ l)) ∧
      (∀ l t, γ l t ∉ O) ∧ (IsEmpty ι ∨ ∃ l', RunTo C γ l') := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨l'⟩⟩
  · exact ⟨univ, isOpen_univ, subset_univ _, isEmptyElim, isEmptyElim, isEmptyElim, .inl hι⟩
  · obtain ⟨O, hO, hKO, hp⟩ := C.exists_end_paths hK hKc l'
    choose γ h₁ h₂ h₃ h₄ using hp
    exact ⟨O, hO, hKO, γ, h₁, h₂, .inr ⟨l', fun l ↦ ⟨h₃ l, h₄ l⟩⟩⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The sides of the handles and the ends are numbered so that the end to which the paths run or,
without ends, a side of a handle is sent to infinity. -/
private theorem exists_numbering {C : EndCapping F ι} {g : ℕ} {γ : ι → ℝ → F}
    (hγ : IsEmpty ι ∨ ∃ l', RunTo C γ l') (hg : IsEmpty ι → 0 < g) :
    ∃ (n : ℕ) (E : (Fin g × Bool) ⊕ ι ≃ Option (Fin n)),
      IsEmpty ι ∨ ∃ l', E (.inr l') = none ∧ RunTo C γ l' := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ k₀, ∃ (n : ℕ) (E : (Fin g × Bool) ⊕ ι ≃ Option (Fin n)), E k₀ = none by
    rcases hγ with hι | ⟨l', hl'⟩
    · obtain ⟨n, E, -⟩ := h (.inl (⟨0, hg hι⟩, true))
      exact ⟨n, E, .inl hι⟩
    · obtain ⟨n, E, hE⟩ := h (.inr l')
      exact ⟨n, E, .inr ⟨l', hE, hl'⟩⟩
  exact fun k₀ ↦ ⟨_, (Equiv.optionSubtypeNe k₀).symm.trans
    (Equiv.optionCongr (Fintype.equivFin {k : (Fin g × Bool) ⊕ ι // k ≠ k₀})), by simp⟩

variable [ConnectedSpace F]

/-- A connected surface with a capping and a coframing has a handle system for that coframing,
whose genus is that of the capped surface. Without ends the capped surface must not be a sphere. -/
theorem exists_handleSystem (C : EndCapping F ι) {Θ₀ : TangentBundle (𝓡 2) F → ℂ}
    (hΘ : IsCoframing Θ₀) (hne : Nonempty ι ∨ ¬HasEulerChar C.surface.carrier 2) :
    ∃ g n, Nonempty (HandleSystem C g n Θ₀) ∧
      HasEulerChar C.surface.carrier (2 - 2 * (g : ℤ)) := by
  obtain ⟨g, e₀, he₀, he₀d, he₀c, hχ, -, -⟩ := exists_cores C hΘ
  have : IsManifold (𝓡 2) 1 C.surface.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hbij : ∀ x, Bijective (differential (𝓡 2) (𝓡 2) C.incl x) := fun x ↦
    bijective_differential (C.isLocalDiffeomorph_incl x) (by simp)
  let o : ManifoldOrientation (𝓡 2) F := C.surface.orientation.comap C.incl
    (C.isLocalDiffeomorph_incl.contMDiff.of_le (by simp)) hbij
  -- curves, duals and paths between the ends
  set a : Fin g → SimpleClosedCurve (𝓡 2) F := fun i ↦ (he₀ i).parallel 0
  have hacore := (coreCompl_eq_compl (e := e₀) a fun _ ↦ rfl).symm
  have had : Pairwise fun i j ↦ Disjoint (a i).range (a j).range := fun i j hij ↦
    (he₀d hij).mono (range_subset_iff.2 fun t ↦ ⟨(t, 0), rfl⟩ : (a i).range ⊆ range (e₀ i))
      (range_subset_iff.2 fun t ↦ ⟨(t, 0), rfl⟩ : (a j).range ⊆ range (e₀ j))
  obtain ⟨b, hbt, hb1, hba, hbd, hbc⟩ :=
    exists_dual_curves o a had (hacore ▸ he₀c.isPreconnected)
  set K : Fin g → Set F := fun i ↦ (a i).range ∪ (b i).range
  have hKc : ∀ i, IsCompact (K i) := fun i ↦ (a i).isCompact_range.union (b i).isCompact_range
  have hKd : Pairwise (Disjoint on K) := fun i j hij ↦ by
    simp only [onFun, K, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨had hij, (hba i j hij.symm).symm⟩, hba j i hij, hbd hij⟩
  have hXc : IsPreconnected (⋃ i, K i)ᶜ := by
    simp only [K, iUnion_union_distrib, compl_union]
    exact hbc
  obtain ⟨O, hO, hKO, γ, hγc, hγO, hγl⟩ := exists_paths_off C (isCompact_iUnion hKc) hXc
  obtain ⟨W, hW, hKW, hWd⟩ := exists_open_separation hKc hKd
  choose e d he hd heN hdN hec hdc hde hstrip hpos using fun i ↦
    exists_crossed_bands o hΘ ((hW i).inter hO) (hbt i) (hb1 i)
      (subset_inter (subset_union_left.trans (hKW i))
        ((subset_union_left.trans (subset_iUnion K i)).trans hKO))
      (subset_inter (subset_union_right.trans (hKW i))
        ((subset_union_right.trans (subset_iUnion K i)).trans hKO))
  have hdisj : ∀ {i j : Fin g} {S T : Set F}, i ≠ j → S ⊆ W i ∩ O → T ⊆ W j ∩ O → Disjoint S T :=
    fun hij hS hT ↦ (hWd hij).mono (hS.trans inter_subset_left) (hT.trans inter_subset_left)
  have hcompl : coreCompl e = coreCompl e₀ := (coreCompl_eq_compl a hec).trans hacore
  -- the place at infinity
  obtain ⟨n, E₁, hE₁⟩ := exists_numbering (g := g) hγl fun hι ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    exact hne.elim (fun h ↦ h.elim hι.elim) (fun h ↦ h (by simpa using hχ))
  obtain ⟨M, hM, -⟩ := exists_cutChart C he
    (fun i j hij ↦ hdisj hij (heN i) (heN j)) (hcompl ▸ he₀c) hχ
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation E₁
  obtain ⟨M', hM', hpos'⟩ : ∃ M' : CutChart C e _, M'.endEquiv = E₁ ∧ M'.IsPositive Θ₀ :=
    (M.isPositive_or_reflect he hΘ).elim (fun h ↦ ⟨M, hM, h⟩) fun h ↦ ⟨M.reflect, hM, h⟩
  obtain ⟨v, hvc, hv⟩ := hΘ.exists_continuous_section
  refine ⟨g, _, ⟨{
    core := e
    dual := d
    isAnnularBand_core := he
    isAnnularBand_dual := hd
    disjoint_core := fun i j hij ↦ hdisj hij (heN i) (heN j)
    disjoint_dual := fun i j hij ↦ hdisj hij (hdN i) (hdN j)
    disjoint_core_dual := fun i j hij ↦ hdisj hij (heN i) (hdN j)
    dual_eq_core := hde
    strip_inter_strip := hstrip
    isPositiveFor_core := hpos
    chart := M'
    isPositiveFor_chart := hpos'
    endEquiv_none := ?_
    arc := fun l t ↦ v (γ l t)
    continuous_arc := fun l ↦ hvc.comp (hγc l)
    arc_ne_zero := fun l t ↦ hΘ.snd_ne_zero (by rw [(hv _).2]; exact one_ne_zero)
    arc_notMem := fun l t i hm ↦ ?_
    tendsto_arc_atBot := fun l _ ↦ ?_
    tendsto_arc_atTop := fun l l' _ h' ↦ ?_ }⟩, hχ⟩
  · exact hE₁.imp_right fun ⟨l', h, _⟩ ↦ ⟨l', hM' ▸ h⟩
  · rw [(hv _).1] at hm
    exact hγO l t (hm.elim (fun h ↦ (heN i (image_subset_range _ _ h)).2)
      fun h ↦ (hdN i (image_subset_range _ _ h)).2)
  · simp only [(hv _).1]
    rcases hE₁ with hι | ⟨l', -, hl'⟩
    exacts [(hι.false l).elim, (hl' l).1]
  · simp only [(hv _).1]
    rcases hE₁ with hι | ⟨l'', hl'', hrun⟩
    · exact (hι.false l).elim
    · obtain rfl : l' = l'' := Sum.inr_injective
        (E₁.injective ((hM' ▸ h').trans hl''.symm))
      exact (hrun l).2

end CobordismLow
