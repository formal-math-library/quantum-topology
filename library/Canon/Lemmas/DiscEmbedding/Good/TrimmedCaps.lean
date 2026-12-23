/-
The caps of a storey as one trimmed family.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.MeridianNegligible
import Canon.Lemmas.DiscEmbedding.Good.SeparatedPiece
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Drag
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict
import Canon.Lemmas.DiscEmbedding.Plumbing.Trim
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Trimmed caps

The caps of a storey have disjoint open discs, so after a collar has been cut off each of them they
form one family of plumbed discs.  If the caps are negligible in an open set whose loops die off the
base and the body, then the trimmed family is negligible in that set less the collars, and the
loops of this smaller set die off the collars too.

## Main results

* `DiscEmbedding.PlumbedDiscs.isSurfaceCovered_support`: plumbed discs are covered by surfaces.
* `DiscEmbedding.IsStorey.caps_disjoint`: the open caps of different families are disjoint.
* `DiscEmbedding.IsStorey.exists_trimmedCaps`: the trimmed family, a scaled copy of the caps.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The discs of a plumbed family are covered by surfaces. -/
theorem PlumbedDiscs.isSurfaceCovered_support {ι : Type*} [Countable ι]
    (D : PlumbedDiscs J M ι) : IsSurfaceCovered J D.support :=
  .iUnion fun i => ⟨{(fun x => D.toFun i (x, 0), ball 0 2)}, countable_singleton _, by
    rintro _ rfl
    exact ⟨isOpen_ball, (D.contMDiffOn i).comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun x hx => ⟨hx, mem_ball_self D.radius_pos⟩⟩, by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨_, rfl, x, closedBall_subset_ball one_lt_two hx, rfl⟩⟩

variable {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
  {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}

/-- The open caps of different families are disjoint. -/
theorem IsStorey.caps_disjoint (h : IsStorey J X C n P S) :
    ∀ d ∈ P, ∀ e ∈ P, d ≠ e → Disjoint (⋃ i, (fun x => d.2.toFun i (x, 0)) '' ball 0 1)
      (⋃ i, (fun x => e.2.toFun i (x, 0)) '' ball 0 1) := by
  induction h with
  | caps D _ _ _ => exact fun d hd e he hne => absurd (hd.trans he.symm) hne
  | @stage X κ _ C n A B PA PB T _ _ _ _ hA hB ihA ihB =>
    have hAB : ∀ d ∈ PA, ∀ e ∈ PB, Disjoint (⋃ i, (fun x => d.2.toFun i (x, 0)) '' ball 0 1)
        (⋃ i, (fun x => e.2.toFun i (x, 0)) '' ball 0 1) := fun d hd e he =>
      disjoint_left.2 fun y hy hy' => (hB.mem_of_mem_cap_inside y (mem_biUnion he hy')).2
        (Or.inr (hA.mem_of_mem_cap_inside y (mem_biUnion hd hy)).1)
    rintro d (hd | hd) e (he | he) hne
    exacts [ihA d hd e he hne, hAB d hd e he, (hAB e he d hd).symm, ihB d hd e he hne]

/-- The index types of the caps are finite. -/
theorem IsStorey.finite_cap (h : IsStorey J X C n P S) : ∀ d ∈ P, Finite d.1 := by
  induction h with
  | @caps X κ hfin C D _ _ _ => rintro d rfl; exact hfin
  | stage T _ _ _ _ _ _ ihA ihB => exact fun d hd => hd.elim (ihA d) (ihB d)

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [LocallyPathConnectedSpace M]

/-- **The caps as one trimmed family.**  The discs are the caps scaled by `c`, with their crossings
and double point loops.  The collars `A` cut off are compact; the open discs lie in the given set
less `A`, where the family is negligible and the loops die in what is left of `W`. -/
theorem IsStorey.exists_trimmedCaps (hdim : Module.finrank ℝ EM = 4) (h : IsStorey J X C n P S)
    (hPfin : P.Finite) {W U : Set M} (hW : IsOpen W) (hWJ : W ⊆ J.interior M)
    (hWc : IsPathConnected W) (hU : IsOpen U) (hUW : U ⊆ W) (hUc : IsPathConnected U)
    (hrim : ∀ d ∈ P, ∀ i x, ‖x‖ = 1 → d.2.toFun i (x, 0) ∉ W)
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (hneg : IsNegligible U (⋃ d ∈ P, d.2.support))
    (hnegW : IsNegligible W (⋃ d ∈ P, d.2.support)) :
    ∃ (N : ℕ) (g : Fin N ≃ P) (c : ℝ) (E : PlumbedDiscs J M (Σ a, (g a).1.1)) (A : Set M),
      0 < c ∧ c < 1 ∧ (∀ a i p, E.toFun ⟨a, i⟩ p = (g a).1.2.toFun i (c • p)) ∧
      (∀ a, E.radius ≤ (g a).1.2.radius / c) ∧
      (∀ z, z ∈ E.pairs ↔ ∃ a, ∃ w ∈ (g a).1.2.pairs,
        z = ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2))) ∧
      (∀ a, ∀ w ∈ (g a).1.2.pairs, E.sign ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)) =
        (g a).1.2.sign w) ∧
      (∀ a i x, c ≤ ‖x‖ → ‖x‖ ≤ 1 → (g a).1.2.toFun i (x, 0) ∈ A) ∧
      (∀ ν o, (∀ d ∈ P, d.2.PreservesOrientation ν o) → E.PreservesOrientation ν o) ∧
      (∀ V, E.HasNullDoubleLoops V ↔ ∀ d ∈ P, d.2.HasNullDoubleLoops V) ∧
      IsCompact A ∧ IsSurfaceCovered J A ∧ A ∪ E.support = ⋃ d ∈ P, d.2.support ∧
      ((∀ d ∈ P, ∀ pq ∈ d.2.pairs, pq.1.1 = pq.2.1) → ∀ pq ∈ E.pairs, pq.1.1 = pq.2.1) ∧
      (∀ i x, ‖x‖ = 1 → E.toFun i (x, 0) ∈ A) ∧
      (∀ i x, ‖x‖ < 1 → E.toFun i (x, 0) ∈ U \ A) ∧
      IsPathConnected (U \ A) ∧ IsPathConnected (W \ A) ∧
      IsNegligible (U \ A) E.support ∧ IsNegligible (W \ A) E.support ∧
      ((∀ (p : ↥U) (c : Path p p),
          (c.map (continuous_inclusion hUW)).Homotopic (Path.refl _)) →
        ∀ (x : ↥(W \ A)) (c : Path x x), (∀ t, (c t : M) ∈ U \ A) →
          c.Homotopic (Path.refl x)) := by
  classical
  have : Finite P := hPfin.to_subtype
  obtain ⟨N, ⟨g'⟩⟩ := Finite.exists_equiv_fin P
  let g : Fin N ≃ P := g'.symm
  have : ∀ a, Finite (g a).1.1 := fun a => h.finite_cap _ (g a).2
  have hg : ∀ a b, a ≠ b → (g a).1 ≠ (g b).1 := fun a b hne =>
    Subtype.coe_injective.ne (g.injective.ne hne)
  obtain ⟨c₀, hc₀, hE⟩ := PlumbedDiscs.exists_trim_sigma (fun a => (g a).1.2)
    fun a b hne => h.caps_disjoint _ (g a).2 _ (g b).2 (hg a b hne)
  obtain ⟨c, hc₀c, hc1⟩ := exists_between (max_lt hc₀ one_pos)
  have hc0 : 0 < c := (le_max_right _ _).trans_lt hc₀c
  obtain ⟨E, hEf, hEr, hEp, hEσ, hEo⟩ := hE c ((le_max_left _ _).trans_lt hc₀c) hc1
  set A := ⋃ a : Fin N, ⋃ i, (fun x => (g a).1.2.toFun i (x, 0)) '' {x : ℂ | c ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  set T := ⋃ d ∈ P, d.2.support
  have hnc : ∀ x : ℂ, ‖c • x‖ = c * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
  have hEmem : ∀ a i (x : ℂ), E.toFun ⟨a, i⟩ (x, 0) = (g a).1.2.toFun i (c • x, 0) :=
    fun a i x => by rw [hEf, Prod.smul_mk, smul_zero]
  have hAT : A ∪ E.support = T := by
    ext y
    constructor
    · rintro (hy | hy)
      · obtain ⟨a, i, x, hx, rfl⟩ := by simpa only [A, mem_iUnion] using hy
        exact mem_biUnion (g a).2 (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.2, rfl⟩)
      · obtain ⟨⟨a, i⟩, x, hx, rfl⟩ := mem_iUnion.1 hy
        rw [mem_closedBall_zero_iff] at hx
        refine mem_biUnion (g a).2 (mem_iUnion.2 ⟨i, c • x, mem_closedBall_zero_iff.2 ?_,
          (hEmem a i x).symm⟩)
        rw [hnc]
        nlinarith [norm_nonneg x]
    · intro hy
      obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
      obtain ⟨a, ha⟩ := g.surjective ⟨d, hd⟩
      obtain rfl : (g a).1 = d := congrArg Subtype.val ha
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      rcases le_total c ‖x‖ with h' | h'
      · exact Or.inl (mem_iUnion₂.2 ⟨a, i, x, ⟨h', mem_closedBall_zero_iff.1 hx⟩, rfl⟩)
      · refine Or.inr (mem_iUnion.2 ⟨⟨a, i⟩, c⁻¹ • x, mem_closedBall_zero_iff.2 ?_, ?_⟩)
        · rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_le_iff₀ hc0, mul_one]
          exact h'
        · exact (hEmem a i _).trans (by rw [smul_inv_smul₀ hc0.ne'])
  have hAc : IsCompact A := isCompact_iUnion fun a => isCompact_iUnion fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun x hx => mem_closedBall_zero_iff.2 hx.2).image_of_continuousOn
      (((g a).1.2.contMDiffOn i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => ⟨mem_ball_zero_iff.2 (hx.2.trans_lt one_lt_two),
          mem_ball_self (g a).1.2.radius_pos⟩)
  have hTcov : IsSurfaceCovered J T := by
    refine (IsSurfaceCovered.iUnion fun a => (g a).1.2.isSurfaceCovered_support).mono
      fun y hy => ?_
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨g.symm ⟨d, hd⟩, by rwa [g.apply_symm_apply]⟩
  have hTA : A ⊆ T := hAT ▸ subset_union_left
  have hTE : E.support ⊆ T := hAT ▸ subset_union_right
  -- the open discs miss the collars
  have hout : ∀ a i (x : ℂ), ‖x‖ < c → (g a).1.2.toFun i (x, 0) ∉ A := by
    intro a i x hx hm
    obtain ⟨b, j, y, ⟨hy, hy1⟩, he⟩ := by simpa only [A, mem_iUnion] using hm
    rcases hy1.lt_or_eq with hy1' | hy1'
    swap
    · exact hrim _ (g b).2 j y hy1'
        (by rw [show (g b).1.2.toFun j (y, 0) = _ from he]
            exact hUW (hball _ (g a).2 i x (hx.trans hc1)))
    obtain rfl : b = a := by
      by_contra hne
      exact disjoint_left.1 (h.caps_disjoint _ (g b).2 _ (g a).2 (hg b a hne))
        (mem_iUnion.2 ⟨j, y, mem_ball_zero_iff.2 hy1', he⟩)
        (mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 (hx.trans hc1), rfl⟩)
    have h0 : ‖(0 : ℂ)‖ < (g b).1.2.radius := by simpa using (g b).1.2.radius_pos
    have hsmall : ∀ w ∈ (g b).1.2.pairs, ‖w.1.2‖ < c ∧ ‖w.2.2‖ < c := fun w hw => by
      obtain ⟨h1, h2⟩ := E.norm_pairs _ ((hEp _).2 ⟨b, w, hw, rfl⟩)
      simp only [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le] at h1 h2
      constructor
      · have := lt_of_le_of_lt (le_add_of_nonneg_right E.radius_pos.le) h1
        rwa [inv_mul_lt_iff₀ hc0, mul_one] at this
      · have := lt_of_le_of_lt (le_add_of_nonneg_right E.radius_pos.le) h2
        rwa [inv_mul_lt_iff₀ hc0, mul_one] at this
    rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hy1)
        (mem_closedBall_zero_iff.2 (hx.trans hc1).le) h0 h0 he with
      ⟨-, rfl, -⟩ | ⟨w, hw, ⟨-, -, rfl, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact hy.not_gt hx
    · exact hy.not_gt (by simpa [sheetFlip_zero] using (hsmall w hw).1)
    · exact hy.not_gt (by simpa [sheetFlip_zero] using (hsmall w hw).2)
  have hopen : ∀ (i : Σ a, (g a).1.1) (x : ℂ), ‖x‖ < 1 → E.toFun i (x, 0) ∈ U \ A := by
    rintro ⟨a, i⟩ x hx
    have hcx : ‖c • x‖ < c := by rw [hnc]; exact (mul_lt_iff_lt_one_right hc0).2 hx
    rw [hEmem]
    exact ⟨hball _ (g a).2 i _ (hcx.trans hc1), hout a i _ hcx⟩
  have hErim : ∀ (i : Σ a, (g a).1.1) (x : ℂ), ‖x‖ = 1 → E.toFun i (x, 0) ∈ A := by
    rintro ⟨a, i⟩ x hx
    rw [hEmem]
    exact mem_iUnion₂.2 ⟨a, i, c • x,
      ⟨by rw [hnc, hx, mul_one], by rw [hnc, hx, mul_one]; exact hc1.le⟩, rfl⟩
  -- what is left is connected
  obtain ⟨S₀, _, hS₀, hu, hcov⟩ := hTcov.exists_family
  have hconn : ∀ Z, IsOpen Z → Z ⊆ W → IsPathConnected Z → IsPathConnected (Z \ A) :=
    fun Z hZ hZW hZc => isPathConnected_diff_surfaces (by omega) hS₀ hu hAc.isClosed
      (hTA.trans hcov) hZ (fun x hx => hWJ (hZW hx)) hZc
  have hU' : IsOpen (U \ A) := hU.sdiff hAc.isClosed
  have hW' : IsOpen (W \ A) := hW.sdiff hAc.isClosed
  have hU'c := hconn U hU hUW hUc
  -- negligible
  have hdiff : ∀ Z : Set M, (Z \ A) \ E.support = Z \ T := fun Z => by
    rw [Set.sdiff_sdiff, hAT]
  have hnegU' : IsNegligible (U \ A) E.support := fun γ hγ => by
    let γ' : C(Circle, ↥(U \ T)) := (ContinuousMap.inclusion (hdiff U).subset).comp γ
    have h1 : γ'.Nullhomotopic :=
      hneg γ' (hγ.comp_right (ContinuousMap.inclusion (sdiff_subset : U \ A ⊆ U)))
    exact h1.comp_right (ContinuousMap.inclusion (hdiff U).symm.subset)
  have hW'c := hconn W hW subset_rfl hWc
  have hseg : ∀ (p q : ℂ) (t : ℝ),
      c • ((1 - t) • c⁻¹ • p + t • c⁻¹ • q) = (1 - t) • p + t • q := fun p q t => by
    rw [smul_add, smul_comm c (1 - t), smul_comm c t, smul_inv_smul₀ hc0.ne',
      smul_inv_smul₀ hc0.ne']
  have hloop : ∀ V, E.HasNullDoubleLoops V ↔ ∀ d ∈ P, d.2.HasNullDoubleLoops V := fun V => by
    constructor
    · intro hV d hd w hw hs x γ hγ
      obtain ⟨a, ha⟩ := g.surjective ⟨d, hd⟩
      obtain rfl : (g a).1 = d := congrArg Subtype.val ha
      refine hV _ ((hEp _).2 ⟨a, w, hw, rfl⟩) (by rw [hs]) x γ fun t => ?_
      rw [hγ t, hEmem, hseg]
    · intro hV pq hpq hs x γ hγ
      obtain ⟨a, w, hw, rfl⟩ := (hEp pq).1 hpq
      refine hV _ (g a).2 w hw (eq_of_heq (Sigma.mk.inj_iff.1 hs).2) x γ fun t => ?_
      rw [hγ t, hEmem, hseg]
  refine ⟨N, g, c, E, A, hc0, hc1, hEf, hEr, hEp, hEσ,
    fun a i x hx hx' => mem_iUnion₂.2 ⟨a, i, x, ⟨hx, hx'⟩, rfl⟩, fun ν o ho => hEo ν o fun a => ho _ (g a).2, hloop,
    hAc, hTcov.mono hTA, hAT, fun hs pq hpq => ?_, hErim, hopen, hU'c, hW'c, hnegU',
    PlumbedDiscs.isNegligible_support_mono hU' hW' (sdiff_subset_sdiff_left hUW)
      (fun i x hx h' => h'.2 (hErim i x hx)) hW'c hopen hnegU', fun hnull x p hp => ?_⟩
  · obtain ⟨a, w, hw, rfl⟩ := (hEp pq).1 hpq
    show (⟨a, w.1.1⟩ : Σ a, (g a).1.1) = ⟨a, w.2.1⟩
    rw [hs _ (g a).2 w hw]
  -- loops are pushed off the caps and die there
  have hx : (x : M) ∈ U \ A := by simpa using hp 0
  obtain ⟨y, hy⟩ : (U \ T).Nonempty := by
    rw [← hdiff U]
    exact (E.isPathConnected_diff_support_of_isOpen hU'
      (fun i z hz h' => h'.2 (hErim i z hz)) hU'c).nonempty
  have hy' : y ∈ U \ A := ⟨hy.1, fun h' => hy.2 (hTA h')⟩
  obtain ⟨q, hq⟩ := hU'c.joinedIn _ hx y hy'
  let p₁ : Path (⟨x, hx⟩ : ↥(U \ A)) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let q₁ : Path (⟨x, hx⟩ : ↥(U \ A)) ⟨y, hy'⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨Q, hQ, hQh⟩ := exists_homotopic_off_surfaces (C := U \ A) (by omega) hS₀ hu
    E.isClosed_support (hTE.trans hcov) hU' (fun z hz => hWJ (hUW hz.1))
    (a := ⟨y, hy'⟩) (b := ⟨y, hy'⟩) (fun h' => hy.2 (hTE h')) (fun h' => hy.2 (hTE h'))
    (q₁.symm.trans (p₁.trans q₁))
  let incl : C(↥(U \ A), ↥(W \ A)) := ContinuousMap.inclusion (sdiff_subset_sdiff_left hUW)
  refine homotopic_refl_of_conj (p := q₁.map incl.continuous) ?_
  have hQT : ∀ t, (Q t : M) ∈ U \ T := fun t => (hdiff U).subset ⟨(Q t).2, hQ t⟩
  let Q₀ : Path (⟨y, hy⟩ : ↥(U \ T)) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨Q t, hQT t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap Q₀
  have hrep := FundamentalGroup.representsLoop_fromPath Q₀ ℓ hℓ
  let j : C(↥(U \ T), ↥(W \ T)) := ContinuousMap.inclusion (sdiff_subset_sdiff_left hUW)
  let ℓU : C(Circle, ↥U) := (ContinuousMap.inclusion sdiff_subset).comp ℓ
  have hdead : (j.comp ℓ).Nullhomotopic :=
    hnegW _ ((FundamentalGroup.circleLoop_homotopic_refl_iff
      ((ContinuousMap.inclusion hUW).comp ℓU)).1
      (hnull (ℓU 1) (FundamentalGroup.circleLoop ℓU)))
  let k : C(↥(W \ T), ↥(W \ A)) :=
    ContinuousMap.inclusion (sdiff_subset_sdiff_right hTA)
  have h1 := (((hrep.map j).map k).eq_one_iff_nullhomotopic.2 (hdead.comp_right k))
  have h2 : ((Q₀.map j.continuous).map k.continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 h1
  have h3 := (hQh.map incl)
  have h4 := h3.trans h2
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h4
  exact h4

end DiscEmbedding
