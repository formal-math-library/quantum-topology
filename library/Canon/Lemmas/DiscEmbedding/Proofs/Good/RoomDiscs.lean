/-
Discs on the circles of the corners in a room.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.DoubleLoop
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerMeridian
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerMeridian

/-!
# Discs in a room

Let discs with a corner plan be trimmed from larger ones, cutting off collars `A`, and let `U` be
open, hold the larger open discs and the filled corners, and have the larger discs negligible, the
loops of the double points dying and dual tori of the larger discs.  In `U \ A` the small pushes of
the circles of the corners die off discs and corners, and the tori give meridian discs, so the
circles bound discs crossing only themselves, with dual tori.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.eventually_isNullIn_gatheredCircle`: the pushes die.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_roomDiscs`: the discs.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

universe u'

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {V A : Set M} {η : ℝ}

/-- The gathered circle of a corner dies where the loops of the double points die. -/
theorem isNullIn_gatheredCircle_line (h : pq ∈ C.pairs)
    (hdisc : ∀ x : ℂ, ‖x‖ < 1 → C.toFun pq.1.1 (x, 0) ∈ V) (hfin : P.fin pq ⊆ V)
    (hnull : C.HasNullDoubleLoops V) :
    IsNullIn V (P.gatheredCircle η pq) 0 1 0 := by
  obtain ⟨α, β, hα, hβ, hαβ⟩ := P.exists_homotopic_doubleLoop h hdisc hfin
  obtain ⟨y, hy⟩ := (FundamentalGroup.circleLoop_homotopic_refl_iff β).1
    (hnull pq h (P.self pq h) _ (FundamentalGroup.circleLoop β) fun t => hβ t)
  have hline : ∀ x : ℝ, P.loop pq ((x : ℂ), 0) ∈ V := fun x => hα x ▸ (α _).2
  have hloop : IsNullIn V (P.loop pq) 0 1 0 :=
    ⟨α, fun s => by simpa using hα s, y, hαβ.trans hy⟩
  refine hloop.of_homotopy (fun q => P.loop pq
    ((((1 - q.1) * q.2 + q.1 * cornerGather q.2 : ℝ) : ℂ), 0)) ?_ (fun t _ s => hline _)
    (fun t _ s => ?_) (fun s => by simp) fun s => ?_
  · have hc : Continuous fun q : ℝ × ℝ => (1 - q.1) * q.2 + q.1 * cornerGather q.2 :=
      ((continuous_const.sub continuous_fst).mul continuous_snd).add
        (continuous_fst.mul (contDiff_cornerGather.continuous.comp continuous_snd))
    have hl : Continuous fun x : ℝ => P.loop pq ((x : ℂ), 0) := by
      have : Continuous fun x : ℝ => (α (Circle.exp (2 * Real.pi * x)) : M) :=
        continuous_subtype_val.comp (α.continuous.comp (by fun_prop))
      simpa only [hα] using this
    exact (hl.comp hc).continuousOn
  · have hper : ∀ x : ℝ, P.loop pq (((x + 1 : ℝ) : ℂ), 0) = P.loop pq ((x : ℂ), 0) := fun x => by
      rw [← hα, ← hα]
      congr 2
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [show (1 - t) * (s + 1) + t * cornerGather (s + 1) =
      (1 - t) * s + t * cornerGather s + 1 by
        rw [show s + 1 = s + ((1 : ℤ) : ℝ) by simp, cornerGather_add_int]
        push_cast; ring]
    exact hper _
  · rw [show (0 : ℂ) + (s : ℂ) * 1 = (s : ℂ) by simp, gatheredCircle_line]
    simp

variable [T2Space M] [Finite ι]

/-- **The small pushes die off discs and corners.** -/
theorem eventually_isNullIn_gatheredCircle (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale)
    (htube : IsTube J circlePeriods (P.circle η pq)) (hV : IsOpen V)
    (hA : IsClosed A) (hdisc : ∀ x : ℂ, ‖x‖ < 1 → C.toFun pq.1.1 (x, 0) ∈ V \ A)
    (hfin : P.fin pq ⊆ V \ A) (hnull : C.HasNullDoubleLoops V)
    (hneg : IsNegligible V (A ∪ C.support ∪ P.fins)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsNullIn ((V \ A) \ (C.support ∪ P.fins)) (P.gatheredCircle η pq) 0 1 (r : ℂ) := by
  obtain ⟨α, -, hα, -, -⟩ := P.exists_homotopic_doubleLoop h hdisc hfin
  have hn := P.isNullIn_gatheredCircle_line (η := η) h (fun x hx => (hdisc x hx).1)
    (hfin.trans sdiff_subset) hnull
  have hline : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ V \ A := fun s => by
    rw [gatheredCircle_line, ← hα]
    exact (α _).2
  obtain ⟨r₁, hr₁, hcone⟩ := P.exists_gatheredCircle_notMem h hη hηt htube
  obtain ⟨r₂, hr₂, hnear⟩ := P.exists_gatheredCircle_mem_of_line htube (hV.sdiff hA) hline
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁ hr₂)] with r ⟨hr, hr'⟩
  have hr1 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [Set.sdiff_sdiff, ← union_assoc]
  refine ((P.isTube_gatheredCircle htube).isNullIn_pushOff hr₂
    (fun z w hz hw => (hnear z w hz.le hw.le).1) hn
    (by rw [hr1]; exact hr'.trans_le (min_le_right _ _))).of_isNegligible hneg fun s => ?_
  rw [union_assoc]
  refine fun hm => hm.elim (hnear _ _ (by simpa using hr₂.le)
    (by rw [hr1]; exact (hr'.trans_le (min_le_right _ _)).le)).2 ?_
  refine hcone _ _ (by simpa using hr₁.le) (by exact_mod_cast hr.ne')
    (by rw [hr1]; exact (hr'.trans_le (min_le_left _ _)).le) fun n _ => ?_
  simp [hr]

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M]
  [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- **Discs in a room.**  Trimmed discs `C`, the collars `A` cut off and an open `U` with dual
tori of the discs they come from: on the circles of the corners there are discs crossing only
themselves inside `U \ A`, off discs and filled corners, negligible there, with dual tori, for
widths as small as wished; their collars are exact on the turned gathered circles. -/
theorem exists_roomDiscs (hdim : finrank ℝ EM = 4) (hC : C.PreservesOrientation ν o)
    {U A : Set M} (hU : IsOpen U) (hUi : U ⊆ J.interior M) (hA : IsClosed A)
    (hc : IsPathConnected (U \ A)) (hrim : ∀ i x, ‖x‖ = 1 → C.toFun i (x, 0) ∈ A)
    (hdisc : ∀ i x, ‖x‖ < 1 → C.toFun i (x, 0) ∈ U \ A) (hfins : P.fins ⊆ U \ A)
    (hnegC : IsNegligible (U \ A) C.support) (hneg : IsNegligible U (A ∪ C.support))
    (hnull : C.HasNullDoubleLoops U)
    (hcap : ∀ i, ∃ (κ : Type u') (_ : Finite κ) (F : PlumbedDiscs J M κ) (k : κ) (c : ℝ)
      (O : Set M) (T : DualTori J Uᶜ F), 0 < c ∧ c ≤ 1 ∧
        (∀ x : ℂ, ‖x‖ ≤ 1 → C.toFun i (x, 0) = F.toFun k (c • x, 0)) ∧
        (∀ y ∈ F.centres k, ∃ x ∈ C.centres i, y = c • x) ∧
        (∀ x : ℂ, c ≤ ‖x‖ → ‖x‖ < 1 → F.toFun k (x, 0) ∈ A) ∧
        F.support ⊆ A ∪ C.support ∧ IsClosed O ∧ A ∪ C.support ⊆ F.support ∪ O ∧
        (∀ x : ℂ, ‖x‖ < 1 → F.toFun k (x, 0) ∈ U \ O) ∧
        ∀ z w, w.re ≤ 0 → T.torus k (z, w) ∉ O) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ η > (0 : ℝ), η ≤ η₁ ∧ 4 * η ≤ P.scale ∧
      (∀ pq ∈ C.pairs, IsTube J circlePeriods (P.circle η pq)) ∧
      ∃ (D : PlumbedDiscs J M C.pairs) (j : C.pairs → ℤ),
        (∀ k, j k = 0 ∨ j k = 1 ∨ j k = -1) ∧ (∀ uv ∈ D.pairs, uv.1.1 = uv.2.1) ∧
        D.AttachedTo ((U \ A)ᶜ ∪ (C.support ∪ P.fins)) ∧ D.PreservesOrientation ν o ∧
        (∀ k : C.pairs, D.HasCollar k (P.turnedCircle η (j k) k.1)) ∧
        IsNegligible ((U \ A) \ (C.support ∪ P.fins)) D.support ∧
        Nonempty (DualTori J ((U \ A)ᶜ ∪ (C.support ∪ P.fins)) D) := by
  have ht := P.scale_pos.1
  obtain ⟨η₀, hη₀, hdiscs⟩ := P.exists_gatheredDiscs hdim hC
  obtain ⟨η₂, hη₂, hturned⟩ := P.exists_turned_gathered ν o
  obtain ⟨η, htube, hη, hηt⟩ := (P.eventually_isTube.and (Ioo_mem_nhdsGT (lt_min
    (lt_min hη₁ (lt_min hη₀.1 hη₂.1)) (show (0 : ℝ) < P.scale / 4 by linarith)))).exists
  obtain ⟨hη', hηt⟩ := lt_min_iff.1 hηt
  obtain ⟨hη', hηη₀⟩ := lt_min_iff.1 hη'
  obtain ⟨hηη₀, hηη₂⟩ := lt_min_iff.1 hηη₀
  replace hηt : 4 * η ≤ P.scale := by linarith
  refine ⟨η, hη, hη'.le, hηt, fun pq h => (htube pq h).1, ?_⟩
  have hV : IsOpen (U \ A) := hU.sdiff hA
  have hVi : U \ A ⊆ J.interior M := sdiff_subset.trans hUi
  have hX := hnegC.union (P.isNegligible_fins hV hfins)
  have hX' : IsNegligible U (A ∪ C.support ∪ P.fins) := hneg.union (by
    rw [← Set.sdiff_sdiff]; exact P.isNegligible_fins hV hfins)
  have hpc := P.isPathConnected_diff_fins hV (fun i x hx h => h.2 (hrim i x hx)) hc hfins
  have hfin : ∀ pq ∈ C.pairs, P.fin pq ⊆ U \ A := fun pq h =>
    (subset_biUnion_of_mem (u := P.fin) (Finset.mem_coe.2 h)).trans hfins
  have hloop : ∀ pq ∈ C.pairs, ∀ s : ℝ, P.loop pq ((s : ℂ), 0) ∈ U \ A := fun pq h s => by
    obtain ⟨α, -, hα, -, -⟩ := P.exists_homotopic_doubleLoop h (hdisc _) (hfin pq h)
    exact hα s ▸ (α _).2
  have hline : ∀ pq ∈ C.pairs, ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ U \ A :=
    fun pq h s => by rw [gatheredCircle_line]; exact hloop pq h _
  have hsheet : ∀ pq ∈ C.pairs, ∀ a : ℂ, ‖a‖ ≤ 3 * P.scale →
      C.toFun pq.1.1 (pq.1.2 + a, 0) ∈ U \ A := fun pq h a ha => hdisc _ _
    ((norm_add_le _ _).trans_lt (by linarith [(C.norm_pairs pq h).1, P.scale_pos.2.1]))
  have hJU : J.interior M \ Uᶜ = U := by rw [Set.sdiff_compl]; exact inter_eq_right.2 hUi
  have hone : (1 : ℂ) ∈ gaussLattice ∧ Complex.I ∈ gaussLattice :=
    ⟨AddSubgroup.subset_closure (by simp), AddSubgroup.subset_closure (by simp)⟩
  have hclosed : IsClosed (A ∪ C.support ∪ P.fins) := by
    rw [union_assoc]; exact hA.union P.isClosed_support_union_fins
  obtain ⟨D, j, hj, hself, hatt, hor, hcol, hDn, -⟩ := hdiscs η ⟨hη, hηη₀.le⟩ hηt
    htube hV hVi P.isClosed_support_union_fins subset_rfl subset_union_left isClosed_empty
    hsheet (fun _ _ _ _ _ => id) (fun pq h s => ⟨hline pq h s, id⟩) hpc hX
    (fun pq h => (P.eventually_isNullIn_gatheredCircle h hη (by linarith) (htube pq h).1 hU hA
      (hdisc _) (hfin pq h) hnull hX').frequently) fun pq h E hEc hEW hEn hEX hlE => by
      obtain ⟨κ, hκ, F, k, c, O, T, hc0, hc1, hF, hFc, hFA, hFX, hO, hXO, hFU, hTO⟩ := hcap pq.1.1
      have hTU : ∀ q, T.torus k q ∈ U := fun q => not_not.1 (T.notMem k q)
      have hset : U \ (A ∪ C.support ∪ P.fins) = (U \ A) \ (C.support ∪ P.fins) := by
        rw [Set.sdiff_sdiff, union_assoc]
      have hmer := P.eventually_meridian_of_scaled hdim o h hη (by linarith) (htube pq h).1 F k
        hc0 hc1 hF hFc (X₀ := Uᶜ) (W := U) (X := A ∪ C.support ∪ P.fins) (Y := O) (Y₁ := A)
        (E := E) (fun x hx hx1 hm => by
          rcases hm with hm | hm
          · exact (hfins hm).2 (hFA x hx hx1)
          · obtain ⟨q, hq, s, he⟩ := mem_iUnion₂.1 hm
            exact (hloop q hq s).2 ((show P.loop q ((s : ℂ), 0) = _ from he) ▸ hFA x hx hx1))
        hU (fun p hp => ⟨hUi hp, fun h' => h' hp⟩) hclosed
        (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
        (hFX.trans subset_union_left)
        (union_subset (hXO.trans (by rintro p (hp | hp); exacts [Or.inl (Or.inl hp), Or.inr hp]))
          (subset_union_right.trans subset_union_left)) hO
        (by rintro p ((hp | hp) | hp); exacts [Or.inr hp, Or.inl (Or.inl hp), Or.inl (Or.inr hp)])
        hA (hfins.trans sdiff_subset) hFU (hline pq h) T (N := 0)
        (fun z w hw => ⟨hTU _, hTO z w hw.le⟩) (fun w _ =>
          ⟨(hJU ▸ T.null_fst k).translate (T.isTube k) hTU hone.1 _ _,
            (hJU ▸ T.null_snd k).translate (T.isTube k) hTU hone.2 _ _⟩)
        hX' hEc (hEW.trans sdiff_subset) (hset ▸ hEn)
        (fun y hy => hEX ⟨hy.1, hy.2.elim (fun h' => h'.elim
          (fun hyA => absurd hyA (hEW hy.1).2) Or.inl) Or.inr⟩) hlE
      refine (hmer.mono fun t ht => ?_).frequently
      rwa [show (U \ A) \ (C.support ∪ P.fins ∪ E) = U \ (A ∪ C.support ∪ P.fins ∪ E) by
        rw [Set.sdiff_sdiff, union_assoc A, union_assoc A]]
  refine ⟨D, j, hj, hself, hatt, hor, hcol, hDn, ?_⟩
  have hopen : ∀ k x, ‖x‖ < 1 → D.toFun k (x, 0) ∉ C.support ∪ P.fins := fun k x hx hm =>
    hx.ne ((hatt k x (mem_closedBall_zero_iff.2 hx.le)).1 (Or.inr hm))
  have hY : C.support ∪ P.fins ∪ (∅ : Set M) = C.support ∪ P.fins := union_empty _
  have hset : (U \ A)ᶜ ∪ (C.support ∪ P.fins) =
      ((U \ A) \ (C.support ∪ P.fins ∪ ∅))ᶜ := by
    rw [hY, Set.compl_sdiff (s := C.support ∪ P.fins) (t := U \ A), union_comm]
  rw [hset]
  classical
  obtain ⟨C', P', ⟨hpairs, -, -⟩, ⟨-, -, -, hscale⟩, hcore, hsets, -, -, -, hcirc⟩ :=
    hturned fun q => if hq : q ∈ C.pairs then j ⟨q, hq⟩ else 0
  rw [← hsets.1, ← hsets.2] at hopen hY hX ⊢
  refine P'.nonempty_dualTori hV hVi (fun q hq a ha => by
      rw [hcore]; exact hsheet q (hpairs ▸ hq) a (hscale ▸ ha)) D
    (fun k => ⟨k.1, hpairs.symm ▸ k.2⟩) (fun k l h => Subtype.ext (congrArg Subtype.val h :))
    isClosed_empty (fun _ _ _ _ => id) (by rwa [hY]) hη (hscale.symm ▸ hηt) (fun _ => 0)
    (fun k => by rw [(hcirc η ⟨hη, hηη₂.le⟩ _ k.2).1]; exact (htube _ k.2).2 0)
    (fun k => by
      rw [(hcirc η ⟨hη, hηη₂.le⟩ _ k.2).2, dif_pos k.2, turnCircle_zero]
      exact hcol k)
    fun k l x hx s he => hopen k x hx (he ▸ Or.inl ?_)
  simp only [crossMap, mul_zero, map_zero]
  refine mem_support_of_fst (hpairs.symm ▸ l.2) ?_
  linarith [(P'.norm_crossPlace (z := (s : ℂ)) (by simpa using P'.scale_pos.1)).2.2,
    P'.scale_pos.1, P'.scale_pos.2.1]

end DiscEmbedding.PlumbedDiscs.CornerPlan
