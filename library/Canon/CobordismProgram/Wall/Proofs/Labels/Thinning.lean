import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.ClassClusters
import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.FrameSeparation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.Structured.Proofs.Tower.RobustAll
import Canon.CobordismProgram.Strata.Proofs.Excision.Margin
import Canon.CobordismProgram.Strata.Proofs.Excision.Robust
import Canon.CobordismProgram.Wall.Proofs.Labels.WallFamily

/-!
# Walls with small clusters of critical points

A family with a wall whose members over the boundary have data in a class deforms, up to a
trimming, to generic position along the wall.  Then the wall is thin, so its critical points lie
in clusters as small as wished, and the frame of the wall stays separated.

## Main results

* `CobordismProgram.Wall.isThinOver_wallFamily`: the wall of a member thin along it is thin.
* `CobordismProgram.Wall.exists_deformation_clusteredWall`: the deformation.
-/

open CategoryTheory Simplicial Opposite Set Filter Metric Canon Canon.Bordism
open CobordismGeneral (labelType CriticalData CriticalJet HasCriticalPointsIn ofJet)
open CobordismGeneral.FramedFunctions (Coords HasClustersIn IsSeparatedAt labelReading)
open CobordismLow (Opens.fieldBord Local.Index)
open CobordismLow.DimensionOne (pullField pullField_pullField)
open CobordismLow.Generic (atParam memberOver IsThinOver)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Scale Deformation trim trimGrid)
open CobordismProgram.Excision (IsAdmissible sideSub)
open CobordismProgram.Folded (wallPlace wallLift wallSet wallLift_apply wallLift_wallPlace
  wallPlace_wallLift labelledWallSide wallPlace_apply)
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom IsWallThinOver)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Wall

/-- A simplex is retracted into a neighbourhood of each point by a map fixing a smaller one. -/
theorem exists_mapsTo_eventually_eq {l : ℕ} {U : Set (TopologicalSimplex l)} (hU : IsOpen U)
    {t₀ : TopologicalSimplex l} (ht₀ : t₀ ∈ U) :
    ∃ u : C(TopologicalSimplex l, TopologicalSimplex l), (∀ t, u t ∈ U) ∧
      ∀ᶠ t in 𝓝 t₀, u t = t := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hO.mem_nhds (show t₀.1 ∈ O from (Set.ext_iff.1 hOU t₀).2 ht₀))
  let r : TopologicalSimplex l → ℝ := fun t ↦ δ / max δ ‖t.1 - t₀.1‖
  have hr : Continuous r := continuous_const.div
    (continuous_const.max (continuous_subtype_val.sub continuous_const).norm)
    fun t ↦ (hδ.trans_le (le_max_left _ _)).ne'
  have hr01 : ∀ t, 0 ≤ r t ∧ r t ≤ 1 := fun t ↦
    ⟨div_nonneg hδ.le (hδ.le.trans (le_max_left _ _)),
      (div_le_one (hδ.trans_le (le_max_left _ _))).2 (le_max_left _ _)⟩
  let u : C(TopologicalSimplex l, TopologicalSimplex l) :=
    ⟨fun t ↦ ⟨(1 - r t) • t₀.1 + r t • t.1, convex_stdSimplex ℝ _ t₀.2 t.2
      (sub_nonneg.2 (hr01 t).2) (hr01 t).1 (sub_add_cancel 1 (r t))⟩,
      ((continuous_const.sub hr).smul continuous_const |>.add
        (hr.smul continuous_subtype_val)).subtype_mk _⟩
  refine ⟨u, fun t ↦ (Set.ext_iff.1 hOU (u t)).1 (hball ?_), ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have e : (u t).1 - t₀.1 = r t • (t.1 - t₀.1) := by
      change (1 - r t) • t₀.1 + r t • t.1 - t₀.1 = _
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr01 t).1, div_mul_eq_mul_div,
      div_le_iff₀ (hδ.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  · filter_upwards [((continuous_subtype_val.sub continuous_const).norm.continuousAt
      (x := t₀)).eventually_lt continuousAt_const
        (show ‖t₀.1 - t₀.1‖ < δ by simpa using hδ)] with t ht
    refine Subtype.ext ?_
    have h1 : r t = 1 := by
      simp only [r]
      rw [max_eq_left (show ‖t.1 - t₀.1‖ ≤ δ from le_of_lt ht), div_self hδ.ne']
    change (1 - r t) • t₀.1 + r t • t.1 = t.1
    simp [h1]

variable {n : ℕ} {L : Type} [TopologicalSpace L] {m : ℕ} {k : Fin (n + 1) → ℕ}
  {a b : SimplexCategory}

/-- Equal families with a wall have equal walls. -/
theorem wallFamily_congr {x y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    (e : x = y) (hx : IsWalled x) (hy : IsWalled y) : wallFamily hx = wallFamily hy := by
  subst e
  rfl

/-- A property open in the parameter of the wall is open where the members have a wall. -/
theorem isOpen_setOf_wallFamily
    (Φ : StructuredFamily (fieldStructure (labelType n L)) m (fun i ↦ k i.succ) ⦋0⦌ → Prop)
    (hΦ : ∀ {a : SimplexCategory}
      (w : StructuredFamily (fieldStructure (labelType n L)) m (fun i ↦ k i.succ) a),
        IsOpen {t | Φ (atParam w t)})
    (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
    {U : Set (TopologicalSimplex a.len)} (hU : IsOpen U) (hy : ∀ t ∈ U, IsWalled (atParam y t)) :
    IsOpen {t | t ∈ U ∧ ∀ h : IsWalled (atParam y t), Φ (wallFamily h)} := by
  refine isOpen_iff_mem_nhds.2 fun t₀ ⟨ht₀, h₀⟩ ↦ ?_
  obtain ⟨u, hu, hu'⟩ := exists_mapsTo_eventually_eq hU ht₀
  have hat : ∀ t, atParam (pullField u y) t = atParam y (u t) := fun t ↦
    pullField_pullField _ u y
  have hyu : IsWalled (pullField u y) :=
    Strata.isAdmissible_of_atParam _ fun t ↦ (hat t).symm ▸ hy _ (hu t)
  have hw : ∀ t, u t = t → ∀ h : IsWalled (atParam y t),
      atParam (wallFamily hyu) t = wallFamily h := fun t ht h ↦
    (wallFamily_pullField hyu _).symm.trans
      (wallFamily_congr ((hat t).trans (by rw [ht])) (hyu.pullField _) h)
  have hmem : Φ (atParam (wallFamily hyu) t₀) :=
    (hw t₀ hu'.self_of_nhds (hy t₀ ht₀)).symm ▸ h₀ _
  filter_upwards [hU.eventually_mem ht₀, hu', (hΦ (wallFamily hyu)).eventually_mem hmem]
    with t htU ht hΦt
  exact ⟨htU, fun h ↦ hw t ht h ▸ hΦt⟩

variable {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- **The wall of a member thin along it is thin.** -/
theorem isThinOver_wallFamily (hx : IsWalled x) {s : TopologicalSimplex b.len}
    {lo hi : Fin (n + 1) → ℝ} (hlo : lo 0 ≤ (x.family.intervals 0).hi 0 s)
    (hhi : (x.family.intervals 0).lo (Fin.last _) s ≤ hi 0)
    (hthin : IsThinOver x.family s lo hi) (hwall : IsWallThinOver x.family s lo hi) :
    IsThinOver (wallFamily hx).family s (fun i ↦ lo i.succ) fun i ↦ hi i.succ := by
  have htot : ∀ e, (e, s) ∈ (wallFamily hx).family.total →
      (wallLift n e, s) ∈ x.family.total := fun e he ↦ by
    have h : (e, s) ∈ (wallBordism hx).total := he
    rw [total_wallBordism] at h
    exact h
  have hmem : ∀ e, e ∈ memberOver (wallFamily hx).family s (fun i ↦ lo i.succ)
      (fun i ↦ hi i.succ) → wallLift n e ∈ memberOver x.family s lo hi := fun e he ↦ by
    have h0 := hx.first_mem ⟨_, htot e he.1⟩ (Folded.fst_wallLift_zero e)
    simp only [wallLift_apply, Fin.cons_zero] at h0
    refine ⟨htot e he.1, fun i ↦ ?_, fun i ↦ ?_⟩ <;> induction i using Fin.cases with
    | zero =>
      simp only [wallLift_apply, Fin.cons_zero]
      first
        | exact hlo.trans h0.1
        | exact h0.2.trans hhi
    | succ i =>
      simp only [wallLift_apply, Fin.cons_succ]
      first
        | exact he.2.1 i
        | exact he.2.2 i
  refine ⟨fun y A hA hpre ↦ ?_, fun i y ↦ subset_empty_iff.1 ?_⟩
  · -- on a connected set over fixed times the first time is constant
    intro e he e' he'
    have htime : ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.1 0 = e₂.1 0 := fun e₁ h₁ e₂ h₂ ↦ by
      by_contra hne
      have hI := (hpre.image (fun e : Ambient n ↦ e.1 0) (by fun_prop)).ordConnected
      refine (nonempty_Ioo.2 (min_lt_max.2 hne)).ne_empty (subset_empty_iff.1 ?_)
      rw [← hwall 0 (Fin.cons 0 y)]
      refine interior_maximal ((Ioo_subset_Icc_self.trans
        (hI.uIcc_subset (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂))).trans ?_) isOpen_Ioo
      rintro _ ⟨e₃, h₃, rfl⟩
      refine ⟨wallLift n e₃, ⟨hmem _ (hA h₃).1, Folded.fst_wallLift_zero e₃, fun j hj ↦ ?_, ?_⟩,
        by simp [wallLift_apply]⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj.ne'
        simp [wallLift_apply, (hA h₃).2]
      · intro hsur
        obtain ⟨hd, hfin⟩ :=
          x.family.isBordismFamily_total.finrank_verticalTangent (htot _ (hA h₃).1.1)
        let T : verticalTangent x.family.total (wallLift n e₃, s) →ₗ[ℝ]
            ℝ × (Fin (n + 1) → ℝ) :=
          (((LinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0).comp
            (LinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).prod
              (LinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).comp (Submodule.subtype _)
        have hT : Function.Surjective T := fun ⟨c, w⟩ ↦ by
          obtain ⟨v, hv, hv0, hvw⟩ := hsur c w
          exact ⟨⟨v, hv⟩, Prod.ext hv0 (funext fun i ↦ hvw i (Fin.zero_le _))⟩
        have h := T.finrank_le_finrank_of_surjective hT
        simp [hd] at h
    have hsub : wallLift n '' A ⊆ {z | z ∈ memberOver x.family s lo hi ∧
        z.2 = Fin.cons (e.1 0) y} := by
      rintro _ ⟨e₁, h₁, rfl⟩
      exact ⟨hmem _ (hA h₁).1, by simp [wallLift_apply, (hA h₁).2, htime e₁ h₁ e he]⟩
    exact (Function.LeftInverse.injective (wallPlace_wallLift (n := n)))
      (hthin.isTotallyDisconnected _ _ hsub (hpre.image _ (wallLift n).continuous.continuousOn)
        (mem_image_of_mem _ he) (mem_image_of_mem _ he'))
  · rw [← hwall i.succ (Fin.cons 0 y)]
    refine interior_mono ?_
    rintro _ ⟨e, ⟨he, hey, hns⟩, rfl⟩
    refine ⟨wallLift n e, ⟨hmem e he, Folded.fst_wallLift_zero e, fun j hj ↦ ?_, fun hsur ↦ ?_⟩,
      by simp [wallLift_apply]⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
      simpa [wallLift_apply] using hey j (Fin.succ_lt_succ_iff.1 hj)
    · refine hns fun w ↦ ?_
      obtain ⟨v, hv, hv0, hvw⟩ := hsur 0 (Fin.cons 0 w)
      refine ⟨wallPlace n v, (mem_verticalTangent_wallBordism hx he.1 _).2 ?_, fun j hj ↦ ?_⟩
      · rw [wallLift_wallPlace hv0]
        exact hv
      · simpa [wallPlace_apply, Fin.tail] using hvw j.succ (Fin.succ_le_succ_iff.2 hj)

variable {Q : CriticalData (n + 1) L → Prop} {k' : Fin (n + 2) → ℕ}

/-- A trimmed member keeps data on the wall. -/
theorem IsWallDataIn.trim {z : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' a}
    (h : IsWallDataIn Q z) (r : Scale a.len) : IsWallDataIn Q (trim r z) := by
  obtain ⟨hz, hd⟩ := h
  have hp := CobordismLow.Tower.isPiece_trim r z
  have hr : IsWalled (CobordismLow.Tower.trim r z) :=
    IsAdmissible.piece hz hp fun i y s ↦ CobordismLow.Tower.trimGrid_refines r _ i y s
  refine ⟨hr, fun p c hc hcrit ↦ ?_⟩
  have hmem : ∀ q, q ∈ (wallFamily hr).family.total → q ∈ (wallFamily hz).family.total :=
    fun q hq ↦ by
      have hq' : q ∈ (wallBordism hr).total := hq
      change q ∈ (wallBordism hz).total
      rw [total_wallBordism] at hq' ⊢
      exact hp.mem_total _ hq'
  exact hd ⟨p.1, hmem _ p.2⟩ c
    { hc with eventually_mem := hc.eventually_mem.mono fun _ hξ ↦ hmem _ hξ } hcrit

/-- **A wall with small clusters.** Up to a first deformation, which keeps the wall and data of it
over the boundary, a family with a wall deforms, fixing the boundary and keeping the wall, to one
whose wall is separated at a given tolerance and has its critical points in small clusters. -/
theorem exists_deformation_clusteredWall
    (hQ : ∀ z : CriticalJet (n + 1) L, Q (ofJet z) → ∀ w ≠ 0, z.1 w = 0 → z.2.1 w w w ≠ 0)
    {x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' b} (hx : IsWalled x)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → IsWallDataIn Q (atParam x s)) :
    ∃ (x₁ : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' b)
      (G₁ : Deformation x x₁), IsWalled x₁ ∧ G₁.KeepsOver IsWalled univ ∧
      G₁.KeepsOver (IsWallDataIn Q) {s | ∃ i, s i = 0} ∧
      ∀ ε > 0, ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' b)
        (hy : IsWalled y) (G : Deformation x₁ y) (N₀ : ℕ) (c δ : ℝ),
        G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver IsWalled univ ∧ 0 < c ∧ 0 < δ ∧
        (∀ s, IsSeparatedAt (labelReading L) (wallFamily hy) (Fin.last n) N₀ ε c δ s) ∧
        ∀ s, HasClustersIn (range fun w : Coords (n + 1) N₀ ↦
          projLinear (n + 1) N₀ ⁻¹' ball w (δ / 2)) (wallFamily hy).family (Fin.last n) s := by
  have hc : (3 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let cut : ∀ l, Scale l := fun l ↦ Scale.const l (3 / 4) hc
  have hpiece : ∀ {a : SimplexCategory} (r : Scale a.len)
      (z : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' a),
      IsWalled z → IsWalled (trim r z) := fun r z hz ↦
    IsAdmissible.piece hz (CobordismLow.Tower.isPiece_trim r z) fun i y s ↦
      CobordismLow.Tower.trimGrid_refines r _ i y s
  let W : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' ⦋0⦌ → Prop := fun z ↦
    ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), (3 / 4 : ℝ) < c ∧ IsWalled (trim (Scale.const 0 c hc) z)
  have hdown : ∀ z, W z → IsWalled (trim (a := ⦋0⦌) (cut 0) z) := by
    rintro z ⟨c, hc', hlt, h⟩
    refine (congrArg IsWalled ((CobordismLow.Tower.trim_trim (a := ⦋0⦌) _ _ _).trans ?_)).mp
      (hpiece (Scale.const 0 (3 / 4 / c)
        ⟨div_pos (by norm_num) hc'.1, (div_le_one hc'.1).2 hlt.le⟩) _ h)
    exact congrArg (fun r ↦ trim (a := ⦋0⦌) r z)
      (Subtype.ext (ContinuousMap.ext fun _ ↦ mul_div_cancel₀ _ hc'.1.ne'))
  have hWone : ∀ z, IsWalled z → W z := fun z hz ↦
    ⟨1, ⟨one_pos, le_rfl⟩, by norm_num,
      (congrArg IsWalled (CobordismLow.Tower.trim_one (a := ⦋0⦌) z)).mpr hz⟩
  have htrim : ∀ {a : SimplexCategory}
      (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' a) t,
      atParam (trim (cut a.len) y) t = trim (a := ⦋0⦌) (cut 0) (atParam y t) := fun y t ↦
    CobordismLow.Tower.pullField_trim (a := ⦋0⦌) _ _ y
  have hWopen : ∀ {a : SimplexCategory}
      (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' a),
      IsOpen {t | W (atParam y t)} := fun {a} y ↦
    CobordismLow.Tower.isOpen_exists_trim_mem
      (Excision.hasMargin_sideSub (labelledWallSide (n + 1) L)) (by norm_num)
      (d := Local.Index.mk m fun i ↦ ⦋k' i⦌) (l := a.len) y
  -- properties of the trimmed wall are open
  have hopen : ∀ (Φ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m
        (fun i ↦ k' i.succ) ⦋0⦌ → Prop), (∀ {a : SimplexCategory}
          (w : StructuredFamily (fieldStructure (labelType (n + 1) L)) m (fun i ↦ k' i.succ) a),
            IsOpen {t | Φ (atParam w t)}) →
      ∀ {a : SimplexCategory}
        (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k' a),
        IsOpen {t | W (atParam y t) ∧
          ∀ h : IsWalled (trim (a := ⦋0⦌) (cut 0) (atParam y t)), Φ (wallFamily h)} :=
    fun Φ hΦ {a} y ↦ by
      convert isOpen_setOf_wallFamily Φ (fun w ↦ hΦ w) (trim (cut a.len) y) (hWopen y)
        (fun t ht ↦ (htrim y t).symm ▸ hdown _ ht) using 1
      ext t
      refine and_congr_right fun _ ↦ ⟨fun h' h ↦ ?_, fun h' h ↦ ?_⟩
      · exact wallFamily_congr (htrim y t).symm ((htrim y t) ▸ h) h ▸ h' _
      · exact wallFamily_congr (htrim y t) ((htrim y t).symm ▸ h) h ▸ h' _
  let x₁ := trim (cut b.len) x
  have hx₁ : IsWalled x₁ := hpiece _ x hx
  obtain ⟨G₁, hG₁⟩ := Excision.exists_trimDeformation x hc
  refine ⟨x₁, G₁, hx₁, fun s _ r ↦ ?_, fun s hs r ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨t, ht, -, he⟩ := hG₁ s r
    rw [he]
    exact hpiece (a := ⦋0⦌) _ _ (hx.pullField _)
  · obtain ⟨t, ht, -, he⟩ := hG₁ s r
    rw [he]
    exact (hbd s hs).trim _
  have hat₁ : ∀ s (h : IsWalled (trim (a := ⦋0⦌) (cut 0) (atParam x s))),
      wallFamily h = atParam (wallFamily hx₁) s := fun s h ↦
    (wallFamily_congr (htrim x s).symm h (hx₁.pullField _)).trans (wallFamily_pullField hx₁ _)
  obtain ⟨N₀, hN₀⟩ := CobordismLow.Generic.exists_isChartBound (wallFamily hx₁).family
  obtain ⟨c, hc0, δ, hδ, hsep⟩ := CobordismGeneral.FramedFunctions.exists_isSeparatedAt
    (labelReading L) (wallFamily hx₁) (Fin.last n) hN₀ Fin.le_last hε
  let 𝒰 : Set (Set (Ambient (n + 1))) := range fun w : Coords (n + 1) N₀ ↦
    projLinear (n + 1) N₀ ⁻¹' ball w (δ / 2)
  have h𝒰 : ∀ V ∈ 𝒰, IsOpen V := by
    rintro _ ⟨w, rfl⟩
    exact isOpen_ball.preimage (projLinear (n + 1) N₀).continuous
  have hcov : ⋃₀ 𝒰 = univ := eq_univ_of_forall fun e ↦ mem_sUnion.2
    ⟨_, mem_range_self (projLinear (n + 1) N₀ e), mem_ball_self (half_pos hδ)⟩
  let Sep : StructuredFamily (fieldStructure (labelType (n + 1) L)) m (fun i ↦ k' i.succ) ⦋0⦌ →
      Prop := fun w ↦ ∀ t, IsSeparatedAt (labelReading L) w (Fin.last n) N₀ ε c δ t
  let Clus : StructuredFamily (fieldStructure (labelType (n + 1) L)) m (fun i ↦ k' i.succ) ⦋0⦌ →
      Prop := fun w ↦ ∀ t, HasClustersIn 𝒰 w.family (Fin.last n) t
  have hsep' : ∀ {a : SimplexCategory}
      (w : StructuredFamily (fieldStructure (labelType (n + 1) L)) m (fun i ↦ k' i.succ) a) t,
      Sep (atParam w t) ↔ IsSeparatedAt (labelReading L) w (Fin.last n) N₀ ε c δ t := fun w t ↦
    ⟨fun h ↦ (CobordismGeneral.FramedFunctions.isSeparatedAt_atParam (labelReading L) w _ ε c δ t
        _).1 (h (stdSimplex.vertex 0)),
      fun h u ↦ (CobordismGeneral.FramedFunctions.isSeparatedAt_atParam (labelReading L) w _ ε c δ
        t u).2 h⟩
  have hclus' : ∀ {a : SimplexCategory}
      (w : StructuredFamily (fieldStructure (labelType (n + 1) L)) m (fun i ↦ k' i.succ) a) t,
      Clus (atParam w t) ↔ HasClustersIn 𝒰 w.family (Fin.last n) t := fun w t ↦
    ⟨fun h ↦ (CobordismGeneral.FramedFunctions.hasClustersIn_atParam 𝒰 w _ t _).1
        (h (stdSimplex.vertex 0)),
      fun h u ↦ (CobordismGeneral.FramedFunctions.hasClustersIn_atParam 𝒰 w _ t u).2 h⟩
  -- the window
  let J := trimGrid (cut b.len) x.family.intervals
  let lo : C(TopologicalSimplex b.len, Fin (n + 2) → ℝ) :=
    ⟨fun s i ↦ ((J i).lo 0 s + (J i).hi 0 s) / 2, continuous_pi fun i ↦
      (((J i).continuous_lo 0).add ((J i).continuous_hi 0)).div_const 2⟩
  let hi : C(TopologicalSimplex b.len, Fin (n + 2) → ℝ) :=
    ⟨fun s i ↦ ((J i).lo (Fin.last _) s + (J i).hi (Fin.last _) s) / 2, continuous_pi fun i ↦
      (((J i).continuous_lo _).add ((J i).continuous_hi _)).div_const 2⟩
  have hspan := fun i s ↦ (CobordismLow.Tower.isPiece_trim (cut b.len) x).span i s
  obtain ⟨G, hnat, hfix, hkept, hgood⟩ := Strata.exists_wallThinning_of_keep x lo hi
    (fun s i ↦ by
      have h₁ : (x.family.intervals i).lo 0 s ≤ (J i).lo 0 s := (hspan i s).1
      have h₂ := (J i).lo_lt_hi 0 s
      simp only [lo, ContinuousMap.coe_mk]
      linarith)
    (fun s i ↦ by
      have h₁ : (J i).hi (Fin.last _) s ≤ (x.family.intervals i).hi (Fin.last _) s :=
        (hspan i s).2
      have h₂ := (J i).lo_lt_hi (Fin.last _) s
      simp only [hi, ContinuousMap.coe_mk]
      linarith)
    (fun z ↦ W z ∧ ∀ h : IsWalled (trim (a := ⦋0⦌) (cut 0) z), Sep (wallFamily h))
    (fun z ↦ W z ∧ ∀ h : IsWalled (trim (a := ⦋0⦌) (cut 0) z), Clus (wallFamily h))
    (fun y ↦ hopen Sep (fun w ↦ by
      simp only [hsep']
      exact CobordismGeneral.FramedFunctions.isOpen_setOf_isSeparatedAt (labelReading L) w
        (Fin.last n) Fin.le_last hc0.le) y)
    (fun s ↦ ⟨hWone _ (hx.pullField _), fun h ↦ by
      rw [hat₁ s h, hsep']
      exact hsep s⟩)
    (fun y ↦ hopen Clus (fun w ↦ by
      simp only [hclus']
      exact CobordismGeneral.FramedFunctions.isOpen_setOf_hasClustersIn 𝒰 w.family Fin.le_last) y)
    (fun s z hz hPz hthin hwall ↦ ⟨hPz.1, fun h t ↦
      CobordismGeneral.FramedFunctions.hasClustersIn_of_isTotallyDisconnected h𝒰 hcov
        Fin.le_last <| by
        have hJ : ∀ i, lo s i ≤ ((trim (a := ⦋0⦌) (cut 0) z).family.intervals i).hi 0 t ∧
            ((trim (a := ⦋0⦌) (cut 0) z).family.intervals i).lo (Fin.last _) t ≤ hi s i :=
          fun i ↦ by
            have h₁ := (J i).lo_lt_hi 0 s
            have h₂ := (J i).lo_lt_hi (Fin.last _) s
            change _ ≤ (trimGrid (cut 0) z.family.intervals i).hi 0 t ∧
              (trimGrid (cut 0) z.family.intervals i).lo _ t ≤ _
            rw [hz]
            change _ ≤ (J i).hi 0 s ∧ (J i).lo _ s ≤ _
            simp only [lo, hi, ContinuousMap.coe_mk]
            exact ⟨by linarith, by linarith⟩
        exact CobordismGeneral.FramedFunctions.isTotallyDisconnected_criticalSlice Fin.le_last
          (fun i ↦ (hJ i.succ).1) (fun i ↦ (hJ i.succ).2)
          (isThinOver_wallFamily h (hJ 0).1 (hJ 0).2
            (CobordismLow.Tower.isThinOver_trim _ (hthin t)) ((hwall t).trim _))⟩)
    (fun s hs ↦ ⟨hWone _ (hx.pullField _), fun h t ↦ by
      obtain ⟨h', hd⟩ := (hbd s hs).trim (cut 0)
      exact CobordismGeneral.FramedFunctions.hasClustersIn_of_finite h𝒰 hcov Fin.le_last
        (CobordismGeneral.FramedFunctions.finite_criticalSlice_of_hasCriticalPointsIn hQ hd t)⟩)
  let y₀ := G b (ContinuousMap.id _) (ContinuousMap.const _ 1)
  let H : Deformation x₁ (trim (cut b.len) y₀) :=
    ⟨fun a u r ↦ trim (cut a.len) (G a u r), fun u r v ↦ by
        rw [CobordismLow.Tower.pullField_trim, hnat]
        rfl,
      fun u r hr ↦ by
        rw [hfix u r fun t ↦ .inl (hr t), CobordismLow.Tower.pullField_trim]
        rfl,
      fun u r hr ↦ by
        rw [CobordismLow.Tower.pullField_trim, hnat]
        exact congrArg (fun r ↦ trim _ (G _ u r)) (ContinuousMap.ext fun t ↦ hr t)⟩
  have hmember : ∀ s r, IsWalled (H.member s r) ∧
      ∀ h : IsWalled (H.member s r), Sep (wallFamily h) := fun s r ↦ by
    have h := hkept (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r)
      (stdSimplex.vertex 0)
    rw [show atParam (G ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r))
      (stdSimplex.vertex 0) = G ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r) from
        hnat (a := ⦋0⦌) _ _ _] at h
    exact ⟨hdown _ h.1, h.2⟩
  have hy : IsWalled (trim (cut b.len) y₀) :=
    Strata.isAdmissible_of_atParam _ fun s ↦ H.member_one s ▸ (hmember s 1).1
  refine ⟨_, hy, H, N₀, c, δ, fun s hs P hP t ht r ↦ ?_, fun s _ r ↦ (hmember s r).1, hc0, hδ,
    fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain rfl : t = s := ht
    change P (trim (cut 0) (G ⦋0⦌ _ _))
    rw [hfix (a := ⦋0⦌) (ContinuousMap.const _ t) _ fun _ ↦ .inr hs]
    exact (htrim x t) ▸ hP
  · rw [← hsep', show atParam (wallFamily hy) s = wallFamily
        (hy.pullField (ContinuousMap.const _ s)) from
        (wallFamily_pullField hy _).symm]
    exact (congrArg Sep (wallFamily_congr (H.member_one s) (hmember s 1).1
      (hy.pullField (ContinuousMap.const _ s)))).mp ((hmember s 1).2 _)
  · have h := hgood (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ 1) (fun _ ↦ rfl)
      (stdSimplex.vertex 0)
    rw [show atParam (G ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ 1))
      (stdSimplex.vertex 0) = G ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ 1) from
        hnat (a := ⦋0⦌) _ _ _] at h
    rw [← hclus', show atParam (wallFamily hy) s = wallFamily
        (hy.pullField (ContinuousMap.const _ s)) from
        (wallFamily_pullField hy _).symm]
    exact (congrArg Clus (wallFamily_congr (H.member_one s) (hmember s 1).1
      (hy.pullField (ContinuousMap.const _ s)))).mp (h.2 _)

end CobordismProgram.Wall
