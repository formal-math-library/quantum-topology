/-
The boundary picture of a decomposition as a picture on the boundary of the cut.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Picture
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.SideChart
import Canon.Lemmas.Sutured.CollarLift

/-!
# The picture on the boundary of the cut

The parts that become `R±` are what is left of `R±` and the copy with the same sign; they meet in
the curves that need a band.  Where the annuli meet one of them off the curves they are two half
planes, at an edge, at a copy inside an annulus, or at the corner of both; the ends of the curves
on the annuli are finitely many and not isolated in the curves.  A decomposition gives a picture.

## Main definitions

* `Sutured.DecomposingSurface.keptPart`, `Sutured.DecomposingSurface.cutParts`

## Main results

* `Sutured.DecomposingSurface.exists_picture`: the picture of a decomposition.
* `Sutured.DecomposingSurface.exists_edgeModel`: the models.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

namespace GoodSurface

/-- Coordinates in which two closed sets are half planes give a model. -/
theorem exists_model {X : Type*} [TopologicalSpace X]
    (hX : ∀ f : ℝ × ℝ → X, Continuous f → Injective f → IsOpenEmbedding f) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ U) {g : ℝ × ℝ → X} (hg : ContinuousOn g U)
    (hgi : InjOn g U) {L : ℝ × ℝ → ℝ × ℝ} (hL : ContinuousOn L U) (hLi : InjOn L U) (hL0 : L v₀ = 0)
    {A P : Set X} (hA : ∀ v ∈ U, g v ∈ A ↔ (L v).2 ≤ 0) (hP : ∀ v ∈ U, g v ∈ P ↔ 0 ≤ (L v).2) :
    ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = g v₀ ∧ (∀ q, f q ∈ A ↔ q.2 ≤ 0) ∧
      ∀ q, f q ∈ P ↔ 0 ≤ q.2 := by
  have hLU : IsOpen (L '' U) := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hL hLi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hLU 0 ⟨v₀, hv₀, hL0⟩
  have hsq : ∀ q, squashPlane δ q ∈ L '' U := fun q => hball (by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (abs_squashPlane_lt hδ q).1 (abs_squashPlane_lt hδ q).2)
  let back : ℝ × ℝ → ℝ × ℝ := fun q => invFunOn L U (squashPlane δ q)
  have hback : ∀ q, back q ∈ U ∧ L (back q) = squashPlane δ q := fun q =>
    ⟨invFunOn_mem (hsq q), invFunOn_eq (hsq q)⟩
  have hinv : ContinuousOn (invFunOn L U) (L '' U) := by
    refine continuousOn_open_iff hLU |>.2 fun V hV => ?_
    have he : L '' U ∩ invFunOn L U ⁻¹' V = L '' (U ∩ V) := by
      ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hV'⟩
        rw [mem_preimage, hLi.leftInvOn_invFunOn hv] at hV'
        exact ⟨v, ⟨hv, hV'⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, by rwa [mem_preimage, hLi.leftInvOn_invFunOn hv]⟩
    rw [he]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hU.inter hV)
      (hL.mono inter_subset_left) (hLi.mono inter_subset_left)
  refine ⟨g ∘ back, hX _ (hg.comp_continuous (hinv.comp_continuous (continuous_squashPlane δ) hsq)
    fun q => (hback q).1) ?_, ?_, fun q => ?_, fun q => ?_⟩
  · intro q q' h
    have e := hgi (hback q).1 (hback q').1 h
    exact (isOpenEmbedding_squashPlane hδ).injective (by rw [← (hback q).2, ← (hback q').2, e])
  · refine congrArg g (hLi (hback 0).1 hv₀ ?_)
    rw [(hback 0).2, squashPlane_zero, hL0]
  · rw [comp_apply, hA _ (hback q).1, (hback q).2, squashPlane_snd_nonpos_iff hδ]
  · rw [comp_apply, hP _ (hback q).1, (hback q).2, squashPlane_snd_nonneg_iff hδ]

end GoodSurface

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SuturedManifold

theorem continuousOn_heightAcross (hT : γ.tori = ∅) :
    ContinuousOn γ.heightAcross ((𝓡∂ 3).boundary M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (γ.contMDiff_boundaryCoordinate hT).continuous.congr fun y => (heightAcross_val y).symm

end SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- What becomes `R_σ`: the part left of it and the copy with the same sign. -/
def keptPart (σ : ℤˣ) : Set M :=
  ((if σ = 1 then γ.rPlus else γ.rMinus) ∩ S.cut) ∪ S.side σ

theorem isClosed_keptPart (σ : ℤˣ) : IsClosed (S.keptPart σ) := by
  refine (IsClosed.inter ?_ S.isClosed_cut).union (S.isCompact_side σ).isClosed
  split_ifs
  exacts [γ.isClosed_rPlus, γ.isClosed_rMinus]

theorem keptPart_one : S.keptPart 1 = (γ.rPlus ∩ S.cut) ∪ S.side 1 := by
  simp [keptPart]

theorem keptPart_neg_one : S.keptPart (-1) = (γ.rMinus ∩ S.cut) ∪ S.side (-1) := by
  simp [keptPart]

/-- The kept parts meet in the curves that need a band. -/
theorem keptPart_inter :
    S.keptPart 1 ∩ S.keptPart (-1) = (S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus) := by
  rw [keptPart_one, keptPart_neg_one]
  ext y
  constructor
  · rintro ⟨⟨hp, -⟩ | h1, ⟨hm, -⟩ | h2⟩
    exacts [absurd hm (disjoint_left.1 γ.disjoint_rPlus_rMinus hp), Or.inr ⟨h2, hp⟩,
      Or.inl ⟨h1, hm⟩, absurd h2 (disjoint_left.1 S.disjoint_sides h1)]
  · rintro (⟨h1, hm⟩ | ⟨h2, hp⟩)
    exacts [⟨Or.inr h1, Or.inl ⟨hm, S.side_subset_cut 1 h1⟩⟩,
      ⟨Or.inl ⟨hp, S.side_subset_cut (-1) h2⟩, Or.inr h2⟩]

theorem mem_keptPart_iff (hT : γ.tori = ∅) {y : M} (hy : y ∈ (𝓡∂ 3).boundary M) (hc : y ∈ S.cut)
    (σ : ℤˣ) : y ∈ S.keptPart σ ↔ 1 ≤ ((σ : ℤ) : ℝ) * γ.heightAcross y ∨ y ∈ S.side σ := by
  obtain ⟨-, hp, hm⟩ := γ.heightAcross_iff hT hy
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [keptPart_one]
    simp [hp, hc]
  · rw [keptPart_neg_one]
    simp [hm, hc, le_neg]

/-- **Coordinates of the picture next to a copy.** -/
theorem exists_sideCoords (hT : γ.tori = ∅) {σ : ℤˣ} {x : M} (hx : x ∈ S.side σ)
    (hxb : x ∈ (𝓡∂ 3).boundary M) :
    ∃ (ε : ℝ) (g : ℝ × ℝ → M) (φ : ℝ × ℝ → ℝ), 0 < ε ∧ g 0 = x ∧ φ 0 = γ.heightAcross x ∧
      ContinuousOn g (Metric.ball 0 ε) ∧ InjOn g (Metric.ball 0 ε) ∧
      ContinuousOn φ (Metric.ball 0 ε) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε, g v ∈ S.cutBoundary ∧
        (g v ∈ γ.annuli ↔ 0 ≤ v.2 ∧ |φ v| ≤ 1) ∧
        (g v ∈ S.keptPart σ ↔ v.2 ≤ 0 ∨ 1 ≤ ((σ : ℤ) : ℝ) * φ v) ∧
        (g v ∈ S.keptPart (-σ) ↔ 0 ≤ v.2 ∧ ((σ : ℤ) : ℝ) * φ v ≤ -1)) ∧
      (|φ 0| = 1 → ∀ τ, |τ| < ε → InjOn (fun a => φ (a, τ)) (Ioo (-ε) ε)) := by
  obtain ⟨δ, g, G, hδ, hg0, hgc, hgi, hGs, hGb, hgG, hneg, hside, hfib, hlift⟩ :=
    S.exists_sideChart hx hxb
  have hG0 : G 0 = x := by rw [← hgG 0 le_rfl, hg0]
  obtain ⟨ε, hε, hεδ, hεi⟩ : ∃ ε > 0, ε ≤ δ ∧ (|γ.heightAcross (G 0)| = 1 → ∀ τ, |τ| < ε →
      InjOn (fun a => γ.heightAcross (G (a, τ))) (Ioo (-ε) ε)) := by
    by_cases h1 : |γ.heightAcross (G 0)| = 1
    · obtain ⟨ε, hε, hεδ, -, hi⟩ := exists_edgeSlope hT hδ hGs (fun v hv => (hGb v hv).1) hG0 hfib
        hlift (hG0 ▸ h1)
      exact ⟨ε, hε, hεδ, fun _ => hi⟩
    · exact ⟨δ, hδ, le_rfl, fun h => absurd h h1⟩
  have hsub := Metric.ball_subset_ball (x := (0 : ℝ × ℝ)) hεδ
  refine ⟨ε, g, γ.heightAcross ∘ G, hε, hg0, congrArg γ.heightAcross hG0, hgc.mono hsub,
    hgi.mono hsub, ?_, fun v hv => ?_, hεi⟩
  · exact (SuturedManifold.continuousOn_heightAcross hT).comp (hGs.continuousOn.mono hsub)
      fun v hv => (hGb v (hsub hv)).1
  obtain ⟨hGv, hgX⟩ := hGb v (hsub hv)
  obtain ⟨hsv, hsv'⟩ := hside v (hsub hv)
  have hbd : ∀ {y : M}, y ∈ γ.rPlus ∪ γ.rMinus ∪ γ.annuli → y ∈ (𝓡∂ 3).boundary M := by
    rintro y ((h | h) | h)
    exacts [γ.boundary_eq.superset (.inl (.inl (.inl h))),
      γ.boundary_eq.superset (.inl (.inl (.inr h))), by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact γ.collar_subset i (mem_range_self p)]
  refine ⟨hgX, ?_⟩
  rcases le_or_gt 0 v.2 with h | h
  · have e : g v = G v := hgG v h
    have hc : g v ∈ S.cut := S.cutBoundary_subset_cut hgX
    rw [e] at hc hsv hsv' ⊢
    obtain ⟨hA, -, -⟩ := γ.heightAcross_iff hT hGv
    refine ⟨⟨fun hA' => ⟨h, hA.1 hA'⟩, fun hA' => hA.2 hA'.2⟩, ?_, ?_⟩
    · rw [S.mem_keptPart_iff hT hGv hc, hsv, or_comm]
      rfl
    · rw [S.mem_keptPart_iff hT hGv hc, or_iff_left hsv']
      simp [h, le_neg]
  · have hnb : ∀ {y}, y = g v → y ∉ γ.rPlus ∪ γ.rMinus ∪ γ.annuli := by
      rintro _ rfl hy
      exact hneg v (hsub hv) h (hbd hy)
    refine ⟨iff_of_false (fun hA => hnb rfl (Or.inr hA)) fun h' => h.not_ge h'.1,
      iff_of_true (Or.inr (hsv.2 h.le)) (Or.inl h.le), iff_of_false ?_ fun h' => h.not_ge h'.1⟩
    rintro (⟨hR, -⟩ | hs)
    · split_ifs at hR
      exacts [hnb rfl (Or.inl (Or.inl hR)), hnb rfl (Or.inl (Or.inr hR))]
    · exact hsv' hs

/-- The annuli and the kept parts on the boundary of the cut. -/
def cutParts (σ : ℤˣ) : Set S.cutBoundary :=
  Subtype.val ⁻¹' S.keptPart σ

/-- The annuli on the boundary of the cut. -/
def cutAnnuli : Set S.cutBoundary :=
  Subtype.val ⁻¹' γ.annuli

theorem coe_image_cutParts (σ : ℤˣ) : Subtype.val '' S.cutParts σ = S.keptPart σ := by
  refine (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 ?_)
  rintro y (⟨hR, hc⟩ | hs)
  · refine Or.inl ⟨hc, γ.boundary_eq.superset ?_⟩
    split_ifs at hR
    exacts [.inl (.inl (.inl hR)), .inl (.inl (.inr hR))]
  · exact S.side_subset_cutBoundary σ hs

variable {S}

/-- **Models.**  Where the annuli meet a kept part off the curves they are two half planes. -/
theorem exists_edgeModel (hT : γ.tori = ∅)
    (hX : ∀ f : ℝ × ℝ → S.cutBoundary, Continuous f → Injective f → IsOpenEmbedding f)
    (σ : ℤˣ) (x : S.cutBoundary) (hxA : x ∈ S.cutAnnuli) (hxP : x ∈ S.cutParts σ)
    (hxK : x ∉ S.cutParts 1 ∩ S.cutParts (-1)) :
    ∃ f : ℝ × ℝ → S.cutBoundary, IsOpenEmbedding f ∧ f 0 = x ∧
      (∀ q, f q ∈ S.cutAnnuli ↔ q.2 ≤ 0) ∧ ∀ q, f q ∈ S.cutParts σ ↔ 0 ≤ q.2 := by
  classical
  have hxb : (x : M) ∈ (𝓡∂ 3).boundary M := by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hxA
    exact hp ▸ γ.collar_subset i (mem_range_self p)
  have hns : x ∉ S.cutParts (-σ) := fun h => hxK (by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨hxP, h⟩, ⟨by simpa using h, hxP⟩])
  have hxc := S.cutBoundary_subset_cut x.2
  let s : ℝ := ((σ : ℤ) : ℝ)
  have hs : s = 1 ∨ s = -1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [s]
  have habs : ∀ y : ℝ, |s * y| = |y| := fun y => by
    rcases hs with h | h <;> simp [h]
  have lift : ∀ {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → M}, ContinuousOn g U → InjOn g U →
      (∀ v ∈ U, g v ∈ S.cutBoundary) → ∃ g' : ℝ × ℝ → S.cutBoundary, ContinuousOn g' U ∧
        InjOn g' U ∧ ∀ v ∈ U, (g' v : M) = g v := by
    intro U g hg hgi hgX
    refine ⟨fun v => if h : g v ∈ S.cutBoundary then ⟨g v, h⟩ else x, ?_, ?_, fun v hv => by
      simp [dif_pos (hgX v hv)]⟩
    · rw [IsEmbedding.subtypeVal.continuousOn_iff]
      exact hg.congr fun v hv => by simp [dif_pos (hgX v hv)]
    · intro v hv w hw h
      simp only [dif_pos (hgX v hv), dif_pos (hgX w hw), Subtype.mk.injEq] at h
      exact hgi hv hw h
  by_cases hside : (x : M) ∈ S.side σ
  · obtain ⟨ε, g, φ, hε, hg0, hφ0, hgc, hgi, hφc, hmem, hinj⟩ := S.exists_sideCoords hT hside hxb
    have h0 : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := Metric.mem_ball_self hε
    have hx0 : |φ 0| ≤ 1 := (((hmem 0 h0).2.1).1 (hg0.symm ▸ hxA)).2
    have hlow : -1 < s * φ 0 := lt_of_not_ge fun h =>
      hns (show (x : M) ∈ S.keptPart (-σ) from hg0 ▸ ((hmem 0 h0).2.2.2).2 ⟨le_rfl, h⟩)
    let fold : ℝ × ℝ → ℝ × ℝ := fun v => (v.1, max v.2 0)
    have hfold : Continuous fold := continuous_fst.prodMk (continuous_snd.max continuous_const)
    have hfoldmem : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε, fold v ∈ Metric.ball (0 : ℝ × ℝ) ε := by
      intro v hv
      rw [mem_ball_zero_iff, Prod.norm_def] at hv ⊢
      refine lt_of_le_of_lt (max_le_max le_rfl ?_) hv
      simp only [Real.norm_eq_abs, fold]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hfoldc : ContinuousOn (fun v => φ (fold v)) (Metric.ball 0 ε) :=
      hφc.comp hfold.continuousOn hfoldmem
    have hfold0 : fold 0 = 0 := by simp [fold]
    rcases hx0.eq_or_lt with h1 | h1
    · -- the corner of an edge and the copy
      have hsφ : s * φ 0 = 1 := by
        have := habs (φ 0) ▸ h1
        rcases (abs_eq zero_le_one).1 this with h | h <;> linarith
      let U : Set (ℝ × ℝ) := Metric.ball 0 ε ∩ {v | -1 < s * φ (fold v)}
      have hU : IsOpen U := by
        refine ContinuousOn.isOpen_inter_preimage ?_ Metric.isOpen_ball isOpen_Ioi
        exact continuousOn_const.mul hfoldc
      obtain ⟨g', hg'c, hg'i, hg'⟩ := lift (hgc.mono inter_subset_left)
        (hgi.mono inter_subset_left) (U := U) fun v hv => (hmem v hv.1).1
      let L : ℝ × ℝ → ℝ × ℝ := fun v =>
        ((s * φ (fold v) - 1) + v.2, max (s * φ (fold v) - 1) (-v.2))
      have hkey : ∀ v ∈ U, 0 ≤ v.2 → fold v = v := fun v _ h => by simp [fold, max_eq_left h]
      have hA : ∀ v ∈ U, g' v ∈ S.cutAnnuli ↔ (L v).2 ≤ 0 := by
        intro v hv
        show (g' v : M) ∈ γ.annuli ↔ _
        rw [hg' v hv, (hmem v hv.1).2.1, max_le_iff, neg_nonpos, and_comm, and_congr_left_iff]
        intro h
        have e := hkey v hv h
        have := hv.2
        rw [Set.mem_ofPred_eq, e] at this
        rw [e, sub_nonpos, ← habs, abs_le]
        exact ⟨fun h' => h'.2, fun h' => ⟨this.le, h'⟩⟩
      have hP : ∀ v ∈ U, g' v ∈ S.cutParts σ ↔ 0 ≤ (L v).2 := by
        intro v hv
        show (g' v : M) ∈ S.keptPart σ ↔ _
        rw [hg' v hv, (hmem v hv.1).2.2.1, le_max_iff, neg_nonneg, or_comm (b := v.2 ≤ 0)]
        rcases le_or_gt v.2 0 with h | h
        · simp [h]
        · rw [hkey v hv h.le, sub_nonneg]
      refine (GoodSurface.exists_model hX hU ⟨h0, ?_⟩ hg'c hg'i
        (L := L) ?_ ?_ ?_ hA hP).imp fun f hf => ⟨hf.1, hf.2.1.trans (Subtype.ext ?_), hf.2.2⟩
      · show -1 < s * φ (fold 0)
        rw [hfold0]
        exact hlow
      · exact (((continuousOn_const.mul (hfoldc.mono inter_subset_left)).sub continuousOn_const).add
          continuousOn_snd).prodMk (((continuousOn_const.mul (hfoldc.mono inter_subset_left)).sub
            continuousOn_const).sup continuousOn_snd.neg)
      · intro v hv w hw h
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
        simp only [L] at e₁ e₂
        have hp : s * φ (fold v) - 1 = s * φ (fold w) - 1 ∧ v.2 = w.2 := by
          rcases le_total (s * φ (fold v) - 1) (-v.2) with a | a <;>
            rcases le_total (s * φ (fold w) - 1) (-w.2) with b | b <;>
            simp only [max_eq_right a, max_eq_left a, max_eq_right b, max_eq_left b] at e₂ <;>
            constructor <;> linarith
        obtain ⟨hp, hq⟩ := hp
        have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
        have e : φ (fold v) = φ (fold w) := mul_left_cancel₀ hs0 (by linarith)
        have hmv := hfoldmem v hv.1
        have hmw := hfoldmem w hw.1
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hmv hmw
        simp only [fold, hq] at e hmv hmw
        refine Prod.ext (hinj (by rw [← habs, hsφ, abs_one]) _ hmw.2 (abs_lt.1 hmv.1) (abs_lt.1 hmw.1)
          e) hq
      · simp only [L, hfold0, hsφ, sub_self, Prod.snd_zero, add_zero, neg_zero, max_self]
        rfl
      · rw [hg' 0 ⟨h0, by show -1 < s * φ (fold 0); rw [hfold0]; exact hlow⟩, hg0]
    · -- the copy inside an annulus
      let U : Set (ℝ × ℝ) := Metric.ball 0 ε ∩ {v | |φ (fold v)| < 1}
      have hU : IsOpen U := by
        exact ContinuousOn.isOpen_inter_preimage (f := fun v => |φ (fold v)|) (t := Iio 1)
          hfoldc.abs Metric.isOpen_ball isOpen_Iio
      obtain ⟨g', hg'c, hg'i, hg'⟩ := lift (hgc.mono inter_subset_left)
        (hgi.mono inter_subset_left) (U := U) fun v hv => (hmem v hv.1).1
      have hkey : ∀ v ∈ U, 0 ≤ v.2 → |φ v| < 1 := fun v hv h => by
        simpa [fold, max_eq_left h] using hv.2
      have h0U : (0 : ℝ × ℝ) ∈ U := ⟨h0, by show |φ (fold 0)| < 1; rw [hfold0]; exact h1⟩
      refine (GoodSurface.exists_model hX hU h0U hg'c hg'i
        (L := fun v => (v.1, -v.2)) (continuous_fst.prodMk continuous_snd.neg).continuousOn
        (fun v _ w _ h => Prod.ext (congrArg Prod.fst h :) (neg_injective (congrArg Prod.snd h)))
        (by simp) (A := S.cutAnnuli) (P := S.cutParts σ) ?_ ?_).imp
        fun f hf => ⟨hf.1, hf.2.1.trans (Subtype.ext (by rw [hg' 0 h0U, hg0])), hf.2.2⟩
      · intro v hv
        show (g' v : M) ∈ γ.annuli ↔ _
        rw [hg' v hv, (hmem v hv.1).2.1, neg_nonpos]
        exact ⟨fun h => h.1, fun h => ⟨h, (hkey v hv h).le⟩⟩
      · intro v hv
        show (g' v : M) ∈ S.keptPart σ ↔ _
        rw [hg' v hv, (hmem v hv.1).2.2.1, neg_nonneg]
        refine ⟨fun h => h.elim id fun h' => le_of_not_gt fun hlt => ?_, Or.inl⟩
        have := (le_abs_self _).trans_eq (habs (φ v))
        linarith [hkey v hv hlt.le]
  · -- an edge
    have hside' : (x : M) ∉ S.side (-σ) := fun h => hns (Or.inr h)
    obtain ⟨i, ⟨z, t⟩, ht, hxe⟩ := mem_iUnion.1 hxA
    have hP' := (S.mem_keptPart_iff hT hxb hxc σ).1 hxP
    rw [or_iff_left hside, ← hxe, γ.heightAcross_collar,
      Profile.saturate_of_abs_le ((abs_le.2 ht).trans (by norm_num : (1 : ℝ) ≤ 3 / 2))] at hP'
    have hts : t = s := by
      obtain ⟨ht1, ht2⟩ : -1 ≤ t ∧ t ≤ 1 := ht
      rcases hs with h | h <;> simp only [s] at h <;> simp only [s, h] at hP' ⊢ <;> linarith
    let g : ℝ × ℝ → M := fun v => γ.collar i (z * Circle.exp v.1, s * (1 + v.2))
    have hgc : Continuous g := (γ.collar i).contMDiff.continuous.comp
      ((continuous_const.mul (Circle.exp.continuous.comp continuous_fst)).prodMk
        (continuous_const.mul (continuous_const.add continuous_snd)))
    have hg0 : g 0 = x := by simp [g, ← hxe, hts]
    let O : Set M := (S.side 1 ∪ S.side (-1))ᶜ ∩ interior S.cut
    have hO : IsOpen O :=
      ((S.isCompact_side 1).union (S.isCompact_side (-1))).isClosed.isOpen_compl.inter isOpen_interior
    have h1 : (x : M) ∉ S.side 1 ∧ (x : M) ∉ S.side (-1) := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [⟨hside, hside'⟩, ⟨by simpa using hside', hside⟩]
    have hxO : (x : M) ∈ O := ⟨fun h => h.elim h1.1 h1.2,
      mem_interior_iff_mem_nhds.2 (S.cut_mem_nhds hxc h1.1 h1.2)⟩
    let U : Set (ℝ × ℝ) := g ⁻¹' O ∩ Metric.ball 0 (1 / 2)
    have hU : IsOpen U := (hO.preimage hgc).inter Metric.isOpen_ball
    have h0U : (0 : ℝ × ℝ) ∈ U := ⟨by rw [mem_preimage, hg0]; exact hxO, Metric.mem_ball_self (by norm_num)⟩
    have hball : ∀ v ∈ U, |v.1| < 1 / 2 ∧ |v.2| < 1 / 2 := fun v hv => by
      have := hv.2
      rwa [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have hgb : ∀ v, g v ∈ (𝓡∂ 3).boundary M := fun v => γ.collar_subset i (mem_range_self _)
    obtain ⟨g', hg'c, hg'i, hg'⟩ := lift (U := U) hgc.continuousOn (fun v hv w hw h => by
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective h)
        have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
        refine Prod.ext ?_ (add_left_cancel (mul_left_cancel₀ hs0 e₂))
        have hπ := Real.pi_gt_three
        refine Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith) ?_ ?_ (mul_left_cancel e₁) <;>
          constructor <;> linarith [abs_lt.1 (hball v hv).1, abs_lt.1 (hball w hw).1])
      fun v hv => Or.inl ⟨interior_subset hv.1.2, hgb v⟩
    have hT' : ∀ v ∈ U, γ.heightAcross (g v) = s * (1 + v.2) := fun v hv => by
      rw [γ.heightAcross_collar, Profile.saturate_of_abs_le]
      rw [habs]
      have := abs_lt.1 (hball v hv).2
      rw [abs_le]
      constructor <;> linarith
    refine (GoodSurface.exists_model hX hU h0U hg'c hg'i
      (L := id) continuousOn_id (injOn_id _) rfl (A := S.cutAnnuli) (P := S.cutParts σ) ?_ ?_).imp
      fun f hf => ⟨hf.1, hf.2.1.trans (Subtype.ext (by rw [hg' 0 h0U, hg0])), hf.2.2⟩
    · intro v hv
      show (g' v : M) ∈ γ.annuli ↔ _
      rw [hg' v hv, (γ.heightAcross_iff hT (hgb v)).1, hT' v hv, habs, abs_le]
      have := abs_lt.1 (hball v hv).2
      exact ⟨fun h => by show v.2 ≤ 0; linarith [h.2],
        fun h => ⟨by linarith, by linarith [show v.2 ≤ 0 from h]⟩⟩
    · intro v hv
      show (g' v : M) ∈ S.keptPart σ ↔ _
      have hns' : g v ∉ S.side σ := fun h => hv.1.1 (by
        rcases Int.units_eq_one_or σ with rfl | rfl
        exacts [Or.inl h, Or.inr h])
      rw [hg' v hv, S.mem_keptPart_iff hT (hgb v) (interior_subset hv.1.2), or_iff_left hns', hT' v hv,
        show ((σ : ℤ) : ℝ) = s from rfl, ← mul_assoc,
        show s * s = 1 by rcases hs with h | h <;> simp [h], one_mul]
      exact ⟨fun h => by show 0 ≤ v.2; linarith, fun h => by linarith [show 0 ≤ v.2 from h]⟩

/-- The ends of the curves on the annuli: each has a neighbourhood with no other, and points of
the curves off the annuli arbitrarily near. -/
theorem exists_end_isolated (hT : γ.tori = ∅)
    (hX : ∀ f : ℝ × ℝ → S.cutBoundary, Continuous f → Injective f → IsOpenEmbedding f)
    {x : S.cutBoundary} (hxA : x ∈ S.cutAnnuli) (hxK : x ∈ S.cutParts 1 ∩ S.cutParts (-1)) :
    (∀ᶠ y in 𝓝 x, y ∈ S.cutAnnuli ∩ (S.cutParts 1 ∩ S.cutParts (-1)) → y = x) ∧
      x ∈ closure ((S.cutParts 1 ∩ S.cutParts (-1)) \ S.cutAnnuli) := by
  have hxb : (x : M) ∈ (𝓡∂ 3).boundary M := by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hxA
    exact hp ▸ γ.collar_subset i (mem_range_self p)
  obtain ⟨σ, hside⟩ : ∃ σ, (x : M) ∈ S.side σ := by
    have h : (x : M) ∈ S.keptPart 1 ∩ S.keptPart (-1) := hxK
    rw [S.keptPart_inter] at h
    exact h.elim (fun h => ⟨1, h.1⟩) fun h => ⟨-1, h.1⟩
  have hcur : ∀ (y : S.cutBoundary), (y : M) ∈ S.keptPart σ → (y : M) ∈ S.keptPart (-σ) →
      y ∈ S.cutParts 1 ∩ S.cutParts (-1) := fun y h h' => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨h, h'⟩, ⟨show (y : M) ∈ S.keptPart 1 by simpa using h', h⟩]
  have hpm : ∀ y ∈ S.cutParts 1 ∩ S.cutParts (-1), ∀ τ, (y : M) ∈ S.keptPart τ := fun y hy τ => by
    rcases Int.units_eq_one_or τ with rfl | rfl
    exacts [hy.1, hy.2]
  let s : ℝ := ((σ : ℤ) : ℝ)
  have hs : s = 1 ∨ s = -1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [s]
  obtain ⟨ε, g, φ, hε, hg0, -, hgc, hgi, hφc, hmem, hinj⟩ := S.exists_sideCoords hT hside hxb
  have h0 : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := Metric.mem_ball_self hε
  have hsφ : s * φ 0 = -1 := by
    have h₁ := (((hmem 0 h0).2.2.2).1 (hg0.symm ▸ hpm x hxK _)).2
    have h₂ := (((hmem 0 h0).2.1).1 (hg0.symm ▸ hxA)).2
    refine le_antisymm h₁ ?_
    rcases hs with h | h <;> simp only [s] at h ⊢ <;> rw [h] <;> linarith [abs_le.1 h₂]
  have habs : |φ 0| = 1 := by
    have := congrArg abs hsφ
    rcases hs with h | h <;> simpa [h, abs_mul] using this
  classical
  let G : ℝ × ℝ → S.cutBoundary := fun v =>
    if h : g (GoodSurface.squashPlane ε v) ∈ S.cutBoundary then ⟨_, h⟩ else x
  have hsq : ∀ v, GoodSurface.squashPlane ε v ∈ Metric.ball (0 : ℝ × ℝ) ε := fun v => by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (GoodSurface.abs_squashPlane_lt hε v).1 (GoodSurface.abs_squashPlane_lt hε v).2
  have hG : ∀ v, (G v : M) = g (GoodSurface.squashPlane ε v) := fun v => by
    simp [G, dif_pos (hmem _ (hsq v)).1]
  have hGemb : IsOpenEmbedding G := by
    refine hX G (IsEmbedding.subtypeVal.continuous_iff.2 ?_) fun v w h => ?_
    · exact (hgc.comp_continuous (GoodSurface.continuous_squashPlane ε) hsq).congr fun v => (hG
        v).symm
    · exact (GoodSurface.isOpenEmbedding_squashPlane hε).injective
        (hgi (hsq v) (hsq w) (by rw [← hG, ← hG, h]))
  have hG0 : G 0 = x := Subtype.ext (by rw [hG, GoodSurface.squashPlane_zero, hg0])
  refine ⟨?_, ?_⟩
  · filter_upwards [hGemb.isOpen_range.mem_nhds ⟨0, hG0⟩] with y hy hyK
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨hA, hP, hN⟩ := (hmem _ (hsq v)).2
    rw [← hG] at hA hP hN
    obtain ⟨hv2, hφ1⟩ := hA.1 hyK.1
    obtain ⟨-, hφ2⟩ := hN.1 (hpm _ hyK.2 _)
    have hφv : s * φ (GoodSurface.squashPlane ε v) = -1 := by
      refine le_antisymm hφ2 ?_
      rcases hs with h | h <;> simp only [s] at h ⊢ <;> rw [h] <;> linarith [abs_le.1 hφ1]
    have hv0 : (GoodSurface.squashPlane ε v).2 = 0 := by
      rcases hP.1 (hpm _ hyK.2 _) with h | h
      · exact le_antisymm h hv2
      · linarith
    rw [← hG0]
    refine congrArg G ((GoodSurface.isOpenEmbedding_squashPlane hε).injective ?_)
    rw [GoodSurface.squashPlane_zero]
    have hb := hsq v
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hb
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
    refine Prod.ext (hinj habs 0 (by simpa using hε) (abs_lt.1 hb.1)
      (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩) ?_) hv0
    have e : φ (GoodSurface.squashPlane ε v) = φ 0 := mul_left_cancel₀ hs0 (hφv.trans hsφ.symm)
    show φ ((GoodSurface.squashPlane ε v).1, 0) = φ ((0 : ℝ), (0 : ℝ))
    rw [show ((GoodSurface.squashPlane ε v).1, (0 : ℝ)) = GoodSurface.squashPlane ε v from
      Prod.ext rfl hv0.symm]
    exact e
  · have hc : ContinuousOn (fun a => s * φ (a, 0)) (Ioo (-ε) ε) := by
      refine continuousOn_const.mul (hφc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun a ha => ?_)
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs]
      exact max_lt (abs_lt.2 ha) hε
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
    have hmono := hc.strictMonoOn_of_injOn_Ioo (by linarith) fun a ha b hb e =>
      hinj habs 0 (by simpa using hε) ha hb (mul_left_cancel₀ hs0 e)
    refine mem_closure_iff.2 fun O hO hxO => ?_
    have hg0' : ContinuousAt (fun a : ℝ => G (a, 0)) 0 :=
      (hGemb.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 (hg0'.preimage_mem_nhds (hO.mem_nhds
      (show G ((0 : ℝ), (0 : ℝ)) ∈ O by rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hG0]; exact hxO)))
    obtain ⟨a, ha, hlt⟩ : ∃ a : ℝ, |a| < η ∧
        s * φ ((GoodSurface.squashPlane ε (a, 0)).1, 0) < -1 := by
      have h00 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
      have hmem' : ∀ a : ℝ, (GoodSurface.squashPlane ε (a, 0)).1 ∈ Ioo (-ε) ε := fun a =>
        abs_lt.1 (GoodSurface.abs_squashPlane_lt hε _).1
      have hpos : 0 < (GoodSurface.squashPlane ε (η / 2, 0)).1 :=
        div_pos (mul_pos hε (half_pos hη)) (by positivity)
      have hneg : (GoodSurface.squashPlane ε (-(η / 2), 0)).1 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε (neg_lt_zero.2 (half_pos hη))) (by positivity)
      rcases hmono with h | h
      · refine ⟨-(η / 2), by rw [abs_neg, abs_of_pos (half_pos hη)]; linarith, ?_⟩
        have := h (hmem' _) h00 hneg
        exact this.trans_eq hsφ
      · refine ⟨η / 2, by rw [abs_of_pos (half_pos hη)]; linarith, ?_⟩
        have := h h00 (hmem' _) hpos
        exact this.trans_eq hsφ
    refine ⟨G (a, 0), hsub (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]), ?_, ?_⟩
    · obtain ⟨-, hP, hN⟩ := (hmem _ (hsq (a, 0))).2
      rw [← hG] at hP hN
      have h0' : (GoodSurface.squashPlane ε (a, 0)).2 = 0 := by simp [GoodSurface.squashPlane]
      refine hcur _ (hP.2 (Or.inl h0'.le)) (hN.2 ⟨h0'.ge, ?_⟩)
      rw [show GoodSurface.squashPlane ε (a, 0) = ((GoodSurface.squashPlane ε (a, 0)).1, (0 : ℝ))
          from
        Prod.ext rfl h0']
      exact hlt.le
    · intro hA
      obtain ⟨hA', -, -⟩ := (hmem _ (hsq (a, 0))).2
      rw [← hG] at hA'
      obtain ⟨-, h⟩ := hA'.1 hA
      rw [show GoodSurface.squashPlane ε (a, 0) = ((GoodSurface.squashPlane ε (a, 0)).1, (0 : ℝ))
          from
        Prod.ext rfl (by simp [GoodSurface.squashPlane])] at h
      have := abs_le.1 h
      rcases hs with h' | h' <;> rw [h'] at hlt <;> linarith

/-- The ends of the curves on the annuli are finitely many. -/
theorem finite_ends (hT : γ.tori = ∅)
    (hX : ∀ f : ℝ × ℝ → S.cutBoundary, Continuous f → Injective f → IsOpenEmbedding f) :
    (S.cutAnnuli ∩ (S.cutParts 1 ∩ S.cutParts (-1))).Finite := by
  have : CompactSpace S.cutBoundary := isCompact_iff_compactSpace.1 S.isCompact_cutBoundary
  have hcl : IsClosed (S.cutAnnuli ∩ (S.cutParts 1 ∩ S.cutParts (-1))) := by
    refine IsClosed.inter (IsClosed.preimage continuous_subtype_val ?_)
      (((S.isClosed_keptPart 1).preimage continuous_subtype_val).inter
        ((S.isClosed_keptPart (-1)).preimage continuous_subtype_val))
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
  obtain ⟨F, hFsub, hF⟩ := hcl.isCompact.elim_nhds_subcover
    (fun x => {y | y ∈ S.cutAnnuli ∩ (S.cutParts 1 ∩ S.cutParts (-1)) → y = x})
    fun x hx => (exists_end_isolated hT hX hx.1 hx.2).1
  refine F.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.1 (hF hy)
  exact hyx hy ▸ hxF

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {h : M' → M}

omit [CompactSpace M'] [T2Space M'] in
/-- Continuous injections of the plane into the boundary of the cut are open embeddings. -/
theorem isOpenEmbedding_cutBoundary (hh : IsEmbedding h) (hr : range h = S.cut)
    {f : ℝ × ℝ → S.cutBoundary} (hf : Continuous f) (hfi : Injective f) : IsOpenEmbedding f := by
  let β : (𝓡∂ 3).boundary M' ≃ₜ S.cutBoundary :=
    (hh.homeomorphImage ((𝓡∂ 3).boundary M')).trans (Homeomorph.setCongr (image_boundary_eq hh hr))
  have := β.isOpenEmbedding.comp (GoodSurface.isOpenEmbedding_plane_boundary
    (f := β.symm ∘ f) (β.symm.continuous.comp hf) (β.symm.injective.comp hfi))
  rwa [← comp_assoc, Homeomorph.self_comp_symm, id_comp] at this

/-- **The picture of a decomposition.** -/
theorem exists_picture (hT : γ.tori = ∅) (hh : IsEmbedding h) (hr : range h = S.cut)
    {d : ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1 → M}
    (hd : IsEmbedding d) (hd0 : ∀ z, d (z, ⟨0, by norm_num⟩) = z)
    (hdA : ∀ a, d a ∈ γ.annuli → (a.1 : M) ∈ γ.annuli)
    (hdb : range d ⊆ h '' (𝓡∂ 3).boundary M')
    (hA : h '' (γ'.annuli ∪ γ'.tori) = ((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d) :
    ∃ p : GoodSurface.Picture S.cutBoundary (Fin γ'.numAnnuli × ℤˣ × Circle),
      p.annuli = S.cutAnnuli ∧ p.part = S.cutParts ∧
        ∀ x, x ∈ p.annuli ∪ range p.band ↔ (x : M) ∈ h '' (γ'.annuli ∪ γ'.tori) := by
  classical
  have him := image_boundary_eq hh hr
  let β : (𝓡∂ 3).boundary M' ≃ₜ S.cutBoundary :=
    (hh.homeomorphImage ((𝓡∂ 3).boundary M')).trans (Homeomorph.setCongr him)
  have hβ : ∀ y, (β y : M) = h y := fun _ => rfl
  let toK : ↥(S.cutParts 1 ∩ S.cutParts (-1)) → ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) :=
    fun z => ⟨z.1.1, S.keptPart_inter ▸ z.2⟩
  have htoK : IsEmbedding toK :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
  let band : ↥(S.cutParts 1 ∩ S.cutParts (-1)) × Icc (-1 : ℝ) 1 → S.cutBoundary :=
    fun a => ⟨d (toK a.1, a.2), him.subset (hdb (mem_range_self _))⟩
  have hcore : ∀ x : S.cutBoundary, x ∈ S.cutAnnuli ∪ range band ↔
      (x : M) ∈ h '' (γ'.annuli ∪ γ'.tori) := fun x => by
    rw [hA, hT, union_empty]
    refine or_congr ⟨fun hx => ⟨hx, S.cutBoundary_subset_cut x.2⟩, fun hx => hx.1⟩ ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      exact mem_range_self _
    · rintro ⟨⟨z, t⟩, hz⟩
      have hzX : (z : M) ∈ S.cutBoundary := him.subset (hdb ⟨_, hd0 z⟩)
      exact ⟨(⟨⟨z, hzX⟩, S.keptPart_inter.symm.subset z.2⟩, t), Subtype.ext hz⟩
  -- the collar of the frontier
  let τ : ℤˣ → ℝ → ℝ := fun σ u => ((σ : ℤ) : ℝ) * (1 + u / (1 + |u|))
  have hsq : ∀ u : ℝ, u / (1 + |u|) ∈ Ioo (-1 : ℝ) 1 := fun u => by
    have h0 : 0 < 1 + |u| := by positivity
    refine abs_lt.1 ?_
    rw [abs_div, abs_of_pos h0, div_lt_one h0]
    linarith
  have hsqm : StrictMono fun u : ℝ => u / (1 + |u|) := by
    intro u v huv
    show u / (1 + |u|) < v / (1 + |v|)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rcases abs_cases u with ⟨eu, hu⟩ | ⟨eu, hu⟩ <;> rcases abs_cases v with ⟨ev, hv⟩ | ⟨ev, hv⟩ <;>
      rw [eu, ev] <;> nlinarith
  have hsqc : Continuous fun u : ℝ => u / (1 + |u|) :=
    continuous_id.div (continuous_const.add continuous_abs) fun u => by positivity
  have hτabs : ∀ σ u, |τ σ u| = 1 + u / (1 + |u|) := fun σ u => by
    have := (hsq u).1
    rw [abs_mul, abs_of_pos (show 0 < 1 + u / (1 + |u|) by linarith)]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hτemb : ∀ σ, IsOpenEmbedding (τ σ) := fun σ =>
    Brouwer.isOpenEmbedding_of_injective_of_finrank_eq rfl
      (continuous_const.mul (continuous_const.add hsqc)) fun u v e =>
        hsqm.injective (add_left_cancel (mul_left_cancel₀ (by
          rcases Int.units_eq_one_or σ with rfl | rfl <;> simp) e))
  let slice : Fin γ'.numAnnuli → ℤˣ → Circle × ℝ → S.cutBoundary := fun i σ q =>
    β (γ'.collarToBoundary i (q.1, τ σ q.2))
  have hslice : ∀ i σ, IsOpenEmbedding (slice i σ) := fun i σ => β.isOpenEmbedding.comp
    ((γ'.isOpenEmbedding_collarToBoundary i).comp (IsOpenEmbedding.id.prodMap (hτemb σ)))
  let collar : (Fin γ'.numAnnuli × ℤˣ × Circle) × ℝ → S.cutBoundary := fun q =>
    slice q.1.1 q.1.2.1 (q.1.2.2, q.2)
  have hcollar : IsOpenEmbedding collar := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · have : Continuous fun q : Fin γ'.numAnnuli × ℤˣ × (Circle × ℝ) => slice q.1 q.2.1 q.2.2 :=
        continuous_prod_of_discrete_left.2 fun i => continuous_prod_of_discrete_left.2 fun σ =>
          (hslice i σ).continuous
      exact this.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
    · rintro ⟨⟨i, σ, z⟩, u⟩ ⟨⟨j, σ', z'⟩, v⟩ e
      have e' := β.injective e
      obtain ⟨rfl, hp⟩ := γ'.eq_of_collarToBoundary_eq e'
      have hσ : σ = σ' := by
        have h₂ : τ σ u = τ σ' v := congrArg Prod.snd hp
        have := (hsq u).1
        have := (hsq v).1
        rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
          simp [τ] at h₂ ⊢ <;> linarith
      subst hσ
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hslice i σ).injective (a₁ := (z, u)) (a₂ := (z', v)) e)
      rfl
    · intro U hU
      have he : collar '' U = ⋃ (i : Fin γ'.numAnnuli) (σ : ℤˣ),
          slice i σ '' ((fun q : Circle × ℝ => ((i, σ, q.1), q.2)) ⁻¹' U) := by
        ext x
        simp only [mem_iUnion, mem_image, mem_preimage]
        constructor
        · rintro ⟨⟨⟨i, σ, z⟩, u⟩, hq, rfl⟩
          exact ⟨i, σ, (z, u), hq, rfl⟩
        · rintro ⟨i, σ, q, hq, rfl⟩
          exact ⟨_, hq, rfl⟩
      rw [he]
      exact isOpen_iUnion fun i => isOpen_iUnion fun σ => (hslice i σ).isOpenMap _
        (hU.preimage (by fun_prop))
  have hcol : ∀ (i : Fin γ'.numAnnuli) (p : Circle × ℝ),
      γ'.collar i p ∈ γ'.annuli ∪ γ'.tori ↔ |p.2| ≤ 1 := by
    intro i p
    refine ⟨fun hp => ?_, fun hp => Or.inl (mem_iUnion.2 ⟨i, p, abs_le.1 hp, rfl⟩)⟩
    rcases hp with hp | hp
    · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hp
      obtain ⟨rfl, rfl⟩ := γ'.eq_of_collarToBoundary_eq (i := j) (j := i) (Subtype.ext e)
      exact abs_le.2 hq
    · exact absurd (mem_range_self p) (disjoint_left.1 (γ'.disjoint_tori_collar i) hp)
  refine ⟨{
    annuli := S.cutAnnuli
    part := S.cutParts
    isClosed_annuli := by
      refine IsClosed.preimage continuous_subtype_val (isClosed_iUnion_of_finite fun i => ?_)
      rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext; simp]
      exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
    isClosed_part := fun σ => (S.isClosed_keptPart σ).preimage continuous_subtype_val
    cover := fun x => by
      rcases x.2 with ⟨hc, hb⟩ | h1 | h2
      · rw [γ.boundary_eq, hT, union_empty] at hb
        rcases hb with (hp | hm) | ha
        · exact Or.inr ⟨1, show (x : M) ∈ S.keptPart 1 by
            rw [S.keptPart_one]; exact Or.inl ⟨hp, hc⟩⟩
        · exact Or.inr ⟨-1, show (x : M) ∈ S.keptPart (-1) by
            rw [S.keptPart_neg_one]; exact Or.inl ⟨hm, hc⟩⟩
        · refine Or.inl ?_
          obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 ha
          exact mem_iUnion.2 ⟨i, q, Ioo_subset_Icc_self hq, e⟩
      exacts [Or.inr ⟨1, Or.inr h1⟩, Or.inr ⟨-1, Or.inr h2⟩]
    band := band
    isEmbedding_band := (hd.comp (htoK.prodMap IsEmbedding.id)).codRestrict _ _
    band_zero := fun z => Subtype.ext (hd0 _)
    mem_annuli := fun a => hdA (toK a.1, a.2)
    collar := collar
    isOpenEmbedding_collar := hcollar
    collar_mem_iff := fun q => by
      rw [hcore]
      show h (γ'.collar q.1.1 (q.1.2.2, τ q.1.2.1 q.2)) ∈ h '' _ ↔ _
      rw [hh.injective.mem_set_image, hcol, hτabs, add_le_iff_nonpos_right,
        div_nonpos_iff]
      have : 0 < 1 + |q.2| := by positivity
      constructor
      · rintro (⟨-, h'⟩ | ⟨h', -⟩)
        exacts [absurd h' this.not_ge, h']
      · exact fun h' => Or.inr ⟨h', this.le⟩
    frontier_subset := fun x hx => ?_ }, rfl, rfl, hcore⟩
  obtain ⟨y, hy, hyx⟩ := (hcore x).1 hx
  have hyb : y ∈ (𝓡∂ 3).boundary M' := by
    obtain ⟨y', hy', e⟩ := him.symm.subset x.2
    exact hh.injective (hyx.trans e.symm) ▸ hy'
  have hβy : β ⟨y, hyb⟩ = x := Subtype.ext hyx
  by_cases hedge : ∃ i p, |p.2| = (1 : ℝ) ∧ γ'.collar i p = y
  · obtain ⟨i, p, hp, rfl⟩ := hedge
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, p.2 = ((σ : ℤ) : ℝ) :=
      ((abs_eq zero_le_one).1 hp).elim (fun e => ⟨1, by simpa using e⟩)
        fun e => ⟨-1, by simpa using e⟩
    refine Or.inr ⟨(i, σ, p.1), Subtype.ext ?_⟩
    show h (γ'.collar i (p.1, τ σ 0)) = _
    rw [show τ σ 0 = p.2 by simp [τ, hσ], Prod.mk.eta, hyx]
  · push Not at hedge
    refine Or.inl ?_
    let core' : Set ((𝓡∂ 3).boundary M') := Subtype.val ⁻¹' (γ'.annuli ∪ γ'.tori)
    suffices core' ∈ 𝓝 (⟨y, hyb⟩ : (𝓡∂ 3).boundary M') by
      have h' := β.symm.continuous.continuousAt.preimage_mem_nhds
        (show core' ∈ 𝓝 (β.symm x) by rwa [← hβy, β.symm_apply_apply])
      refine mem_of_superset h' fun w hw => (hcore w).2 ⟨β.symm w, hw, ?_⟩
      rw [← hβ, β.apply_symm_apply]
    rcases hy with ha | ht
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 ha
      have hlt : |q.2| < 1 := lt_of_le_of_ne (abs_le.2 hq) fun e => hedge i q e rfl
      refine mem_of_superset (((γ'.isOpenEmbedding_collarToBoundary i).isOpenMap _
        (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds ⟨q, hlt, rfl⟩) ?_
      rintro _ ⟨q', hq', rfl⟩
      exact (hcol i q').2 (show |q'.2| < 1 from hq').le
    · have hO : IsOpen (Subtype.val ⁻¹' (γ'.rPlus ∪ γ'.rMinus ∪ γ'.annuli) :
          Set ((𝓡∂ 3).boundary M'))ᶜ := by
        refine (IsClosed.preimage continuous_subtype_val ((γ'.isClosed_rPlus.union
          γ'.isClosed_rMinus).union (isClosed_iUnion_of_finite fun i => ?_))).isOpen_compl
        rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext; simp]
        exact ((isCompact_univ.prod isCompact_Icc).image (γ'.collar i).contMDiff.continuous).isClosed
      refine mem_of_superset (hO.mem_nhds ?_) fun w hw => ?_
      · rintro (h' | h')
        · exact disjoint_left.1 γ'.disjoint_tori ht h'
        · obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h'
          exact disjoint_left.1 (γ'.disjoint_tori_collar i) ht ⟨q, e⟩
      · have hb := γ'.boundary_eq.subset w.2
        rcases hb with (h' | h') | h'
        · exact absurd (Or.inl h') hw
        · exact Or.inr h'
        · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h'
          exact Or.inl (mem_iUnion.2 ⟨i, q, Ioo_subset_Icc_self hq, e⟩)

end DecomposingSurface

end Sutured
