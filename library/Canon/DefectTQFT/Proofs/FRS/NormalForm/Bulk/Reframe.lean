/-
Prepared networks carried into other frames.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.LevelMotion
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.MovedPrepared
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Straighten
import Canon.DefectTQFT.Proofs.FRS.Transport.Differential
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.GermIsotopy

/-!
# Change of frames of prepared networks

An isotopy of the world sheet which carries frames onto others, keeping the insertions and their
germs, is run below the levels over which the vertical ribbons stand over their insertions.  The
moved network is prepared in the new frames and has the same vectors.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.exists_reframed`.
-/

open CategoryTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {h : X.carrier → ℝ} {K : Set X.carrier} {m : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}

omit [RightRigidCategory C] in
/-- A positive diffeomorphism which keeps the germ keeps the sides at the insertion. -/
theorem BulkFrame.pos_of_keepsGerm (F F' : BulkFrame X b) {f : X.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ X.carrier}
    (hpres : X.orientation.Preserves X.orientation f) (hf : KeepsGerm f b) {v v' : ℝ × ℝ}
    (hv : 0 < v.1)
    (h : (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (F (0, 0)) (F.diff (0, 0) v) : EuclideanSpace ℝ (Fin 2)) =
      F'.diff (0, 0) v') : 0 < v'.1 := by
  obtain ⟨hp, c, hc, hvec⟩ := hf
  obtain ⟨r, hr, er⟩ := F.germ
  obtain ⟨r', hr', er'⟩ := F'.germ
  have h0 : F (0, 0) = X.bulkPt b := F.map_zero
  have h0' : F' (0, 0) = X.bulkPt b := F'.map_zero
  have hpair := (isPositivePair_map_iff hpres).2 ((F.isPositivePair_germ_iff v).2 hv)
  have hdir : (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (F (0, 0)) (F.diff (0, 0) (0, 1)) :
      EuclideanSpace ℝ (Fin 2)) = (r * c / r') • F'.diff (0, 0) (0, 1) := by
    rw [show F.diff (0, 0) (0, 1) = r • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)) from er,
      show F'.diff (0, 0) (0, 1) = r' • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)) from er', h0]
    refine ((mfderiv (𝓡∂ 2) (𝓡∂ 2) f (X.bulkPt b)).map_smul r (X.bulkVec b)).trans ?_
    refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => r • w) hvec).trans ?_
    exact (smul_smul r c (X.bulkVec b : EuclideanSpace ℝ (Fin 2))).trans
      ((congrArg (· • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)))
        (div_mul_cancel₀ (r * c) hr'.ne').symm).trans
        (smul_smul (r * c / r') r' (X.bulkVec b : EuclideanSpace ℝ (Fin 2))).symm)
  refine (F'.isPositivePair_germ_iff v').1 ?_
  have key : ∀ (x : X.carrier) (e : x = F' (0, 0)) (u w : EuclideanSpace ℝ (Fin 2)),
      IsPositivePair X.orientation x (u : TangentSpace (𝓡∂ 2) x) w →
        IsPositivePair X.orientation (F' (0, 0)) (u : TangentSpace (𝓡∂ 2) (F' (0, 0))) w := by
    rintro x rfl u w hw
    exact hw
  have h2 := key _ (by rw [h0, hp, h0']) _ _ hpair
  refine (isPositivePair_smul_iff (a := 1) (b := r * c / r') one_pos (by positivity)).1 ?_
  exact (_root_.one_smul ℝ (F'.diff (0, 0) v')).symm ▸ h ▸ hdir ▸ h2

omit [RightRigidCategory C] in
/-- Over a point fixed at all times an isotopy run by the level acts on the projections of vectors
by its differential at the time of the level. -/
theorem mfderiv_levelLift_fst {F : BulkFrame X b} (hΦ : IsLevelCoord h K m Φ)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {z : (ℝ × ℝ) × ℝ} (hz : z.1 ∈ F.dom) (hfix : ∀ t, ψ.toFun t (F z.1) = F z.1)
    (w : (ℝ × ℝ) × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelLift ψ hχ Φ 1)
      (levelChart F Φ z) (levelDiff F Φ z w) : EuclideanSpace ℝ (Fin 2) × ℝ).1 =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ.toFun (χ z.2)) (F z.1) (F.diff z.1 w.1) :
        EuclideanSpace ℝ (Fin 2)) := by
  set Mo := levelLift ψ hχ Φ 1
  set P : ℝ × X.carrier → X.carrier := fun p => ψ.toFun p.1 p.2
  set q : (ℝ × ℝ) × ℝ → ℝ × X.carrier := fun z => (χ z.2, F z.1)
  have hΘ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelChart F Φ) z :=
    (contMDiffAt_levelChart F hz).mdifferentiableAt (by simp)
  have hP : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) P p := fun p =>
    ψ.contMDiff_toFun.mdifferentiable (by simp) p
  have hq1 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) (fun z : (ℝ × ℝ) × ℝ => χ z.2) z
      ((fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) :=
    (((hχ.differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd).hasMFDerivAt
  have hq2 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ 2) (fun z : (ℝ × ℝ) × ℝ => F z.1) z
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) :=
    HasMFDerivAt.comp z
      ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hz)).mdifferentiableAt
        (by simp)).hasMFDerivAt hasFDerivAt_fst.hasMFDerivAt
  have hq := hq1.prodMk hq2
  have h1 := mfderiv_comp_apply z (g := (Prod.fst : X.carrier × ℝ → X.carrier))
    (f := Mo ∘ levelChart F Φ) mdifferentiableAt_fst
    ((Mo.mdifferentiable (by simp) _).comp z hΘ) w
  have h2 := mfderiv_comp_apply z (g := Mo) (f := levelChart F Φ) (Mo.mdifferentiable (by simp) _)
    hΘ w
  have e : (Prod.fst ∘ Mo ∘ levelChart F Φ : (ℝ × ℝ) × ℝ → X.carrier) = P ∘ q := funext fun y => by
    show (levelLift ψ hχ Φ 1 (Φ (F y.1, y.2))).1 = _
    rw [levelLift_apply_coord, hΦ.fst]
    rfl
  rw [mfderiv_fst, e] at h1
  refine (congrArg Prod.fst h2).symm.trans (h1.symm.trans ?_)
  refine (mfderiv_comp_apply z (hP _) hq.mdifferentiableAt w).trans ?_
  rw [hq.mfderiv]
  refine (mfderiv_prod_eq_add_apply (hP (q z))).trans ?_
  rw [show (fun t : ℝ => P (t, (q z).2)) = fun _ => F z.1 from funext hfix, mfderiv_const]
  exact zero_add _

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A prepared network with straight starts is carried into other frames at the insertions.** -/
theorem Network.IsPrepared.exists_reframed {N : Network X} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} {F F₀ : ∀ b, BulkFrame X b} {m a : X.Bulk → ℝ}
    (hN : N.IsPrepared D depth proj F) (h₀ : IsColumnData D F₀ m a)
    (hstart : ∀ b above r, N.IsVertical b above r → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 δ,
      (N.strand r s).1 = X.bulkPt b ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
        (N.framing r s).1 = c • (F₀ b).diff (0, 0) (1, a b)) :
    ∃ (N' : Network X) (depth' : X.carrier → ℝ) (proj' : X.carrier → X.carrier),
      N'.IsPrepared D depth' proj' F₀ ∧ HaveEqualVectors Z.map Z.unit D N N' ∧
      ∀ b above r, N'.IsVertical b above r → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 δ,
        (N'.strand r s).1 = X.bulkPt b ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
          (N'.framing r s).1 = c • (F₀ b).diff (0, 0) (1, a b) := by
  classical
  obtain ⟨Ψ, hend, hgerm⟩ := BulkFrame.exists_frameChange F F₀ hN.disjoint h₀.disjoint
  -- level coordinates
  set K : Set X.carrier :=
    Ψ.support ∪ ⋃ b, (F b '' frameRect ∪ F₀ b '' frameRect) with hKdef
  have hKc : IsCompact K := Ψ.isCompact_support.union (isCompact_iUnion fun b =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((F b).contMDiffOn.continuousOn.mono (F b).rect_subset)).union
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((F₀ b).contMDiffOn.continuousOn.mono (F₀ b).rect_subset)))
  have hKpos : ∀ x ∈ K, 0 < D.height x := fun x hx => by
    have hint : x ∈ (𝓡∂ 2).interior X.carrier := by
      rcases hx with hx | hx
      · exact Ψ.support_subset_interior hx
      · obtain ⟨b, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 hx
        · exact (F b).mapsTo_interior ((F b).rect_subset hq)
        · exact (F₀ b).mapsTo_interior ((F₀ b).rect_subset hq)
    refine (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h => ?_
    have h1 : x ∈ (𝓡∂ 2).boundary X.carrier := (D.isBoundaryDefining.eq_zero_iff _).1 h
    rw [← (𝓡∂ 2).compl_interior] at h1
    exact h1 hint
  obtain ⟨m₀, Φ, hΦ⟩ := exists_levelCoord D.isBoundaryDefining.contMDiff hKc hKpos
  have hKF : ∀ b, F b '' frameRect ⊆ K := fun b x hx =>
    Or.inr (mem_iUnion.2 ⟨b, Or.inl hx⟩)
  have hKF₀ : ∀ b, F₀ b '' frameRect ⊆ K := fun b x hx =>
    Or.inr (mem_iUnion.2 ⟨b, Or.inr hx⟩)
  -- coordinates of the columns
  have hcols : ∀ r : Fin N.graph.ribbons, ∀ b above, N.IsVertical b above r → ∃ g τ : ℝ → ℝ,
      IsColumnCoords (F b) Φ above (N.strand r) (N.framing r) g τ := fun r b above hr =>
    ((hN.clear b).column above r hr).exists_coords hΦ (hKF b) (N.strand_contMDiffOn r)
  -- a level below which all slanted parts lie
  have hbound : ∀ i : Fin N.graph.ribbons × X.Bulk × Bool, ∃ c < (1 : ℝ),
      ∀ g τ, N.IsVertical i.2.1 i.2.2 i.1 →
        IsColumnCoords (F i.2.1) Φ i.2.2 (N.strand i.1) (N.framing i.1) g τ →
        ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 → |τ s| < c := by
    rintro ⟨r, b, above⟩
    by_cases hr : N.IsVertical b above r
    swap
    · exact ⟨0, zero_lt_one, fun _ _ h => absurd h hr⟩
    obtain ⟨δ, hδ, hvert⟩ := hstart b above r hr
    set fτ : ℝ → ℝ := fun s => |(Φ.symm (N.strand r s)).2|
    have hfτ : ContinuousOn fτ (Icc δ 1) :=
      (continuous_snd.comp Φ.symm.continuous).abs.comp_continuousOn
        ((N.strand_contMDiffOn r).continuousOn.mono (Icc_subset_Icc hδ.1.le le_rfl))
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hδ.2.le) hfτ
    have hlt : fτ s₀ < 1 := by
      obtain ⟨g, τ, hc⟩ := hcols r b above hr
      have hs₀I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le.trans hs₀.1, hs₀.2⟩
      have e : fτ s₀ = |τ s₀| := by
        show |(Φ.symm (N.strand r s₀)).2| = _
        rw [hc.eq s₀ hs₀I]
        exact congrArg abs (congrArg Prod.snd (Φ.symm_apply_apply _))
      rcases eq_or_lt_of_le hs₀.2 with h1 | h1
      · have hτ1 : (Φ.symm (N.strand r s₀)).2 = 0 := by
          refine (hΦ.mono (Φ.symm (N.strand r s₀)).1).injective ?_
          show (Φ (Φ.symm (N.strand r s₀))).2 = (Φ ((Φ.symm (N.strand r s₀)).1, (0 : ℝ))).2
          rw [Φ.apply_symm_apply, hΦ.slice _ (by simp), h1]
          simp [hr.end_snd]
        show |(Φ.symm (N.strand r s₀)).2| < 1
        rw [hτ1, abs_zero]
        exact one_pos
      · rw [e]; exact (hc.side s₀ ⟨hδ.1.trans_le hs₀.1, h1⟩).2
    refine ⟨(fτ s₀ + 1) / 2, by linarith, fun g τ _ hc s hs hg => ?_⟩
    have hsδ : δ ≤ s := by
      by_contra hlt'
      refine hg ?_
      have h1 := (hvert s ⟨hs.1, (not_le.1 hlt').le⟩).1
      rw [hc.eq s hs, show (levelChart (F b) Φ (columnPoint above (g s), τ s)).1 =
        F b (columnPoint above (g s)) from hΦ.fst _, ← (F b).map_zero] at h1
      exact congrArg Prod.snd ((F b).injOn (hc.mem_dom hs) (F b).zero_mem_dom h1)
    have e : fτ s = |τ s| := by
      show |(Φ.symm (N.strand r s)).2| = _
      rw [hc.eq s hs]
      exact congrArg abs (congrArg Prod.snd (Φ.symm_apply_apply _))
    have hm : fτ s ≤ fτ s₀ := hmax ⟨hsδ, hs.2⟩
    rw [← e]
    linarith
  choose cb hcb hcb' using hbound
  obtain ⟨a₁, ha₁, ha₁', hle⟩ : ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ < 1 ∧ ∀ i, cb i ≤ a₁ := by
    refine ⟨Finset.univ.sup' ⟨(none : Option (Fin N.graph.ribbons × X.Bulk × Bool)),
      Finset.mem_univ _⟩ fun o => o.elim (1 / 4) cb, ?_, (Finset.sup'_lt_iff _).2 ?_, fun i =>
      Finset.le_sup' (fun o => o.elim (1 / 4) cb) (Finset.mem_univ (some i))⟩
    · exact (show (0 : ℝ) < 1 / 4 by norm_num).trans_le
        (Finset.le_sup' (fun o => o.elim (1 / 4) cb) (Finset.mem_univ none))
    · rintro (- | i) -
      · show (1 / 4 : ℝ) < 1
        norm_num
      · exact hcb i
  set b₁ := (a₁ + 1) / 2 with hb₁
  set χ : ℝ → ℝ := heightCutoff a₁ b₁
  have hab : a₁ < b₁ := by linarith
  have hχ : ContDiff ℝ ∞ χ := contDiff_heightCutoff _ _
  have hc1 : χ =ᶠ[𝓝 0] fun _ => 1 := heightCutoff_eventuallyEq ha₁.le hab (by simpa using ha₁)
  have h1 : ∀ x, Ψ.toFun (χ 1) x = x := fun x => by
    rw [show χ 1 = 0 from heightCutoff_of_le_abs ha₁.le hab (by rw [abs_one]; linarith), Ψ.map_zero]
  have hneg : ∀ x, Ψ.toFun (χ (-1)) x = x := fun x => by
    rw [show χ (-1) = 0 from heightCutoff_of_le_abs ha₁.le hab
      (by rw [abs_neg, abs_one]; linarith), Ψ.map_zero]
  have hΨK : Ψ.support ⊆ K := subset_union_left
  set Mo := N.levelMotion hΦ Ψ hχ hc1 with hMo
  obtain ⟨hreg, hfix⟩ := N.levelMotion_keeps hΦ Ψ hΨK hχ hc1 h1 hneg
  have hbase : ∀ b, ∀ q ∈ frameRect, Mo.base (F b q) = F₀ b q := fun b q hq =>
    ((hend b).filter_mono (nhds_le_nhdsSet hq)).self_of_nhds
  have hp : ∀ t b, Ψ.toFun t (F b (0, 0)) = F b (0, 0) := fun t b => by
    rw [(F b).map_zero]; exact (hgerm t b).1
  have hpres : ∀ t, X.orientation.Preserves X.orientation (Ψ.diffeo t) :=
    X.orientation.preserves_of_diffeomorph_family Ψ.diffeo Ψ.contMDiff_toFun Ψ.diffeo_zero
  have hcoords : ∀ b above r, N.IsVertical b above r → ∀ g τ,
      IsColumnCoords (F b) Φ above (N.strand r) (N.framing r) g τ →
      IsColumnCoords (F₀ b) Φ above (Mo.moved.strand r) (Mo.moved.framing r) g τ := by
    intro b above r hr g τ hc
    have happ : ∀ z : (ℝ × ℝ) × ℝ, Mo.toDiffeomorph (levelChart (F b) Φ z) =
        Φ (Ψ.toFun (χ z.2) (F b z.1), z.2) := fun z => levelLift_apply_coord Ψ hχ (F b z.1, z.2)
    have hmove : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 →
        Mo.toDiffeomorph ∘ levelChart (F b) Φ =ᶠ[𝓝 (columnPoint above (g s), τ s)]
          levelChart (F₀ b) Φ := fun s hs hg => by
      have hτs : |τ s| < a₁ := (hcb' (r, b, above) g τ hr hc s hs hg).trans_le (hle _)
      filter_upwards [(continuous_fst.tendsto _).eventually
          ((hend b).filter_mono (nhds_le_nhdsSet (columnPoint_mem above (hc.mem_Icc hs)))),
        (continuous_snd.abs.tendsto _).eventually (gt_mem_nhds hτs)] with z hz hzt
      rw [Function.comp_apply, happ, show χ z.2 = 1 from
        heightCutoff_of_abs_le ha₁.le hab hzt.le, hz]
      rfl
    refine ⟨hc.place_smooth, hc.level_smooth, hc.mono, hc.zero, hc.one, hc.level_zero,
      fun s hs => ?_, hc.side, fun s hs α' β' p' hν' => ?_⟩
    · show Mo.toDiffeomorph (N.strand r s) = _
      rw [hc.eq s hs]
      by_cases hg : g s = 0
      · rw [happ]
        simp only [hg, columnPoint, mul_zero]
        rw [hp, (F b).map_zero]
        exact congrArg (fun x => Φ (x, τ s)) (F₀ b).map_zero.symm
      · exact (hmove s hs hg).self_of_nhds
    have hsI := Ioo_subset_Icc_self hs
    set z : (ℝ × ℝ) × ℝ := (columnPoint above (g s), τ s)
    obtain ⟨⟨⟨α, β⟩, p⟩, hν⟩ :=
      ((levelDiff (F b) Φ z).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).1 (hΦ.injective_levelDiff (z := z) (hc.mem_dom hsI))
        (N.framing r s)
    have hν'' : N.framing r s = levelDiff (F b) Φ z ((α, β), p) := hν.symm
    have hdM : Mo.moved.framing r s =
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Mo.toDiffeomorph
          (levelChart (F b) Φ z) (levelDiff (F b) Φ z ((α, β), p)) :
          EuclideanSpace ℝ (Fin 2) × ℝ) := by
      show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Mo.toDiffeomorph (N.strand r s)
        (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
      rw [hν'', hc.eq s hsI]
    rw [hdM] at hν'
    obtain ⟨hz0, hzn⟩ := hc.frame s hs α β p hν''
    have hy₀ : columnPoint above (g s) ∈ (F₀ b).dom :=
      (F₀ b).rect_subset (columnPoint_mem above (hc.mem_Icc hsI))
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have hy : columnPoint above (g s) = (0, 0) := by simp [columnPoint, hg]
      have h := congrArg Prod.fst hν'
      have h' := mfderiv_levelLift_fst (F := F b) hΦ Ψ hχ (z := z) (hc.mem_dom hsI)
        (fun t => by simp only [z, hy]; exact hp t b) ((α, β), p)
      rw [show (Mo.toDiffeomorph : X.carrier × ℝ → X.carrier × ℝ) = levelLift Ψ hχ Φ 1 from rfl]
        at h
      rw [h', hΦ.levelDiff_fst hy₀] at h
      have hpos := hz0 hg
      have hside : ∀ y : ℝ × ℝ, y = (0, 0) → ∀ v v' : ℝ × ℝ,
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Ψ.diffeo (χ (τ s))) (F b y) ((F b).diff y v) :
            EuclideanSpace ℝ (Fin 2)) = (F₀ b).diff y v' → 0 < v.1 → 0 < v'.1 := by
        rintro y rfl v v' e hv
        exact (F b).pos_of_keepsGerm (F₀ b) (hpres _) (hgerm _ b) hv e
      cases above
      · simp only [columnSide, Bool.false_eq_true, if_false, neg_one_mul, neg_pos] at hpos ⊢
        have := hside _ hy (-(α, β)) (-(α', β')) (by
          rw [map_neg, map_neg]
          exact (ContinuousLinearMap.map_neg
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Ψ.diffeo (χ (τ s))) (F b _)) _).trans (congrArg Neg.neg h))
          (by simpa using hpos)
        simpa using this
      · simp only [columnSide, if_true, _root_.one_mul] at hpos ⊢
        exact hside _ hy (α, β) (α', β') h hpos
    · have hd := mfderiv_levelChart (F := F b) (F' := F₀ b) (Φ := Φ) (Φ' := Φ) (z := z)
        (M := Mo.toDiffeomorph) (Mo.toDiffeomorph.mdifferentiable (by simp) _)
        (hasFDerivAt_id z) (hc.mem_dom hsI) hy₀ (hmove s hsI hg) ((α, β), p)
      rw [hd] at hν'
      have he := (hΦ.injective_levelDiff (z := z) hy₀ hν' :
        ((α, β), p) = ((α', β'), p'))
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact hzn hg
  have hcol : ∀ b above r, N.IsVertical b above r →
      IsPlainColumn D.height (F₀ b) above (Mo.moved.strand r) (Mo.moved.framing r) :=
    fun b above r hr => by
      obtain ⟨g, τ, hc⟩ := hcols r b above hr
      exact (hcoords b above r hr g τ hc).isPlainColumn hΦ (hKF₀ b)
  refine ⟨Mo.moved, _, _, (N.isFlatOnPlanar_levelMotion hΦ Ψ hχ hc1 hN.slice).isPrepared_moved hN
    hbase h₀.disjoint hreg hfix hcol, N.haveEqualVectors_levelMotion Z hΦ Ψ hΨK hχ hc1 h1 hneg,
    fun b above r hr => ?_⟩
  obtain ⟨g, τ, hc⟩ := hcols r b above hr
  obtain ⟨δ, hδ, hvert⟩ := hstart b above r hr
  obtain ⟨ε, hε, hhigh⟩ : ∃ ε > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, s < ε → b₁ < |τ s| := by
    have hcont := hc.level_smooth.continuousOn.abs 0 (left_mem_Icc.2 zero_le_one)
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨e, he, h⟩ := hcont (1 - b₁) (by linarith)
    refine ⟨e, he, fun s hs hse => ?_⟩
    have := h hs (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hse)
    rw [hc.level_zero, abs_columnSide, Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  refine ⟨min δ (ε / 2), ⟨lt_min hδ.1 (half_pos hε), (min_le_left _ _).trans_lt hδ.2⟩,
    fun s hs => ?_⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((min_le_left _ _).trans hδ.2.le)⟩
  obtain ⟨hproj, c, hcσ, hν⟩ := hvert s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hg : columnPoint above (g s) = (0, 0) := by
    rw [hc.eq s hsI, show (levelChart (F b) Φ (columnPoint above (g s), τ s)).1 =
      F b (columnPoint above (g s)) from hΦ.fst _, ← (F b).map_zero] at hproj
    exact (F b).injOn (hc.mem_dom hsI) (F b).zero_mem_dom hproj
  refine ⟨?_, c, hcσ, ?_⟩
  · rw [(hcoords b above r hr g τ hc).eq s hsI, hg]
    exact (hΦ.fst _).trans (F₀ b).map_zero
  set z : (ℝ × ℝ) × ℝ := (columnPoint above (g s), τ s)
  obtain ⟨v, hv⟩ := ((levelDiff (F b) Φ
    z).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 (hΦ.injective_levelDiff (z := z) (hc.mem_dom hsI))
      (N.framing r s)
  have hv' : levelDiff (F b) Φ z v = N.framing r s := hv
  have h := mfderiv_levelLift_fst (F := F b) hΦ Ψ hχ (z := z) (hc.mem_dom hsI)
    (fun t => by simp only [z, hg]; exact hp t b) v
  rw [show χ z.2 = 0 from heightCutoff_of_le_abs ha₁.le hab (hhigh s hsI
      (by linarith [hs.2.trans (min_le_right δ (ε / 2))])).le,
    show Ψ.toFun 0 = id from funext Ψ.map_zero, mfderiv_id, hv', ← hc.eq s hsI] at h
  refine h.trans ?_
  rw [← hν, ← hv', hΦ.levelDiff_fst (hc.mem_dom hsI)]
  rfl

end DefectTQFT.FRS

end
