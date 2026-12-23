/-
The segments of a drawn link that lead to the rim of a fitted disc.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.Collapse
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimPoints
import Canon.Lemmas.FloerLinks.Adapted.RunsSides
import Canon.Lemmas.FoamCategories.Lasagna.Placement

/-!
# Rim segments of a fitted drawing

Let a drawing fit a round disc that its chart takes onto a disc whose rim the link crosses.  A
smaller disc then holds all of the picture in the disc but the outer halves of the segments to the
rim, and those meet only in it; their ends on the rim are different, and there are none or two at
least, as every component crosses the rim an even number of times.

## Main results

* `FloerLinks.LocalMaps.exists_other_rimZero`: a component that crosses a rim crosses it again.
* `FloerLinks.LocalMaps.exists_collapseData`: **the small disc and the segments to the rim.**
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.LocalMaps

/-- **A component that crosses a rim crosses it again** at another point. -/
theorem exists_other_rimZero {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {c : ℝ × ℝ}
    {r : ℝ} (hL : CrossesRim L c r) {i : Fin n} {θ : ℝ} (h0 : rimFun L c r i θ = 0) :
    ∃ θ', rimFun L c r i θ' = 0 ∧ L i θ' ≠ L i θ := by
  set d := deriv (rimFun L c r i) θ
  set g : ℝ → ℝ := fun t => d * rimFun L c r i t
  have hgc : Continuous g := continuous_const.mul (differentiable_rimFun i).continuous
  have hd : HasDerivAt g (d * d) θ := ((differentiable_rimFun i) θ).hasDerivAt.const_mul d
  have hd0 : 0 < d * d := mul_self_pos.2 (hL.deriv_ne h0)
  have hg0 : g θ = 0 := by simp [g, h0]
  have hper : ∀ t, g (t + 2 * Real.pi) = g t := fun t => by
    simp only [g, rimFun, (L.periodic i) t]
  have hπ := Real.pi_pos
  obtain ⟨a, ha, haI⟩ := (((hd.tendsto_slope.mono_left (nhdsWithin_mono (s := Ioi θ) _
    fun x hx => ne_of_gt hx)).eventually_const_lt hd0).and
      (Ioo_mem_nhdsGT (show θ < θ + Real.pi by linarith))).exists
  obtain ⟨b, hb, hbI⟩ := (((hd.tendsto_slope.mono_left (nhdsWithin_mono (s := Iio θ) _
    fun x hx => ne_of_lt hx)).eventually_const_lt hd0).and
      (Ioo_mem_nhdsLT (show θ - Real.pi < θ by linarith))).exists
  rw [slope_def_field, hg0, sub_zero] at ha hb
  rw [lt_div_iff₀ (sub_pos.2 haI.1), zero_mul] at ha
  rw [lt_div_iff_of_neg (sub_neg.2 hbI.2), zero_mul] at hb
  have hab : a ≤ b + 2 * Real.pi := by linarith [haI.2, hbI.1]
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hab hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (g (b + 2 * Real.pi)) (g a) from ⟨by rw [hper]; exact hb.le, ha.le⟩)
  refine ⟨t, (mul_eq_zero.1 htz).resolve_left (hL.deriv_ne h0), fun he => ?_⟩
  obtain ⟨-, k, hk⟩ := L.injective he
  have h₁ : θ < t := haI.1.trans_le ht.1
  have h₂ : t < θ + 2 * Real.pi := by linarith [ht.2, hbI.2]
  rcases lt_trichotomy k 0 with h | rfl | h
  · have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h
    nlinarith
  · simp at hk
    linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

variable {L : Canon.Link} {o c : ℝ × ℝ} {ρ r : ℝ} {m : ℕ}

/-- A compact set in the interior of a round disc is in a smaller one. -/
theorem exists_roundDisc_of_subset_interior {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hρ : 0 < ρ)
    (hsub : S ⊆ interior (FoamCat.roundDisc o ρ)) :
    ∃ κ, 0 < κ ∧ κ < ρ ∧ S ⊆ interior (FoamCat.roundDisc o κ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨ρ / 2, by linarith, by linarith, empty_subset _⟩
  obtain ⟨w, hw, hmax⟩ := hS.exists_isMaxOn hne
    (f := fun z : ℝ × ℝ => √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)) (by fun_prop)
  have hlt : √((w.1 - o.1) ^ 2 + (w.2 - o.2) ^ 2) < ρ := (Real.sqrt_lt' hρ).2
    (sub_neg.1 ((mem_interior_iff_discFun hρ.ne').1 (hsub hw)))
  obtain ⟨κ, h₁, h₂⟩ := exists_between hlt
  have hκ : 0 < κ := (Real.sqrt_nonneg _).trans_lt h₁
  refine ⟨κ, hκ, h₂, fun z hz => lt_mem_interior ?_⟩
  exact (Real.sqrt_lt' hκ).1 (lt_of_le_of_lt (show √_ ≤ √_ from hmax hz) h₁)

/-- **The small disc and the segments to the rim.**  In a smaller disc are the crossings in the
disc, where the segments to the rim start and meet, and every segment in the disc but their
parts. -/
theorem exists_collapseData (A : Drawn L) (hρ : 0 < ρ)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (hfit : FitsDisc A.diagram (FoamCat.roundDisc o ρ) m)
    (himg : A.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r) :
    ∃ (ι : Type) (_ : Finite ι) (a q : ι → ℝ × ℝ) (κ : ℝ), 0 < κ ∧ κ < ρ ∧
      (∀ l, a l ∈ interior (FoamCat.roundDisc o κ)) ∧
      (∀ l, q l ∈ frontier (FoamCat.roundDisc o ρ)) ∧ Function.Injective q ∧
      (∀ l l', l ≠ l' → segment ℝ (a l) (q l) ∩ segment ℝ (a l') (q l') ⊆
        interior (FoamCat.roundDisc o κ)) ∧
      (∀ l : ι, ∃ l' : ι, l' ≠ l) ∧
      (∀ l, ∃ e, InDisc A.diagram (FoamCat.roundDisc o ρ) e ∧
        (q l = A.diagram.tail e ∨ q l = A.diagram.head e) ∧
        segment ℝ (a l) (q l) ⊆ segment ℝ (A.diagram.tail e) (A.diagram.head e)) ∧
      (∀ x : Fin A.diagram.numCrossings, m ≤ (x : ℕ) → ∀ p,
        Placement.IsCrossPoint A.diagram x p → p ∈ interior (FoamCat.roundDisc o κ)) ∧
      ∀ e, InDisc A.diagram (FoamCat.roundDisc o ρ) e →
        ∃ b ∈ segment ℝ (A.diagram.tail e) (A.diagram.head e), ∀ w,
          w = A.diagram.tail e ∨ w = A.diagram.head e →
            (w ∈ frontier (FoamCat.roundDisc o ρ) → ∃ l, a l = b ∧ q l = w) ∧
            (w ∉ frontier (FoamCat.roundDisc o ρ) →
              segment ℝ b w ⊆ FoamCat.roundDisc o κ) := by
  classical
  set U := FoamCat.roundDisc o ρ with hU
  set D := A.diagram
  have hsc : StrictConvex ℝ U := strictConvex_roundDisc o ρ
  have hr := hcr.radius_pos
  -- the middles and where the segments reach the rim
  set mid : Fin D.numEdges → ℝ × ℝ := fun e => lineMap (D.tail e) (D.head e) (1 / 2 : ℝ)
  have hmidseg : ∀ e, mid e ∈ segment ℝ (D.tail e) (D.head e) := fun e =>
    segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  have hsegU : ∀ e, InDisc D U e → segment ℝ (D.tail e) (D.head e) ⊆ U :=
    fun e he => hsc.convex.segment_subset he.1 he.2
  have hopen : ∀ e, InDisc D U e → openSegment ℝ (D.tail e) (D.head e) ⊆ interior U :=
    fun e he => hsc.openSegment_subset he.1 he.2 (D.tail_ne_head e)
  have hrim : ∀ e, InDisc D U e → ∀ x ∈ segment ℝ (D.tail e) (D.head e), x ∈ frontier U →
      x = D.tail e ∨ x = D.head e := fun e he x hx hf => by
    by_contra h
    rw [not_or] at h
    exact hf.2 (hopen e he (mem_openSegment_of_ne_left_right (Ne.symm h.1) (Ne.symm h.2) hx))
  have hfr : ∀ x ∈ U, x ∉ frontier U → x ∈ interior U := fun x hx h =>
    by_contra fun hn => h ⟨subset_closure hx, hn⟩
  -- one segment at each rim point
  have huniq : ∀ e e', InDisc D U e → InDisc D U e' → ∀ w ∈ frontier U,
      (w = D.tail e ∨ w = D.head e) → (w = D.tail e' ∨ w = D.head e') → e = e' := by
    intro e e' he he' w hw h h'
    have hrest : ∀ g g', InDisc D U g → InDisc D U g' → D.tail g' = D.head g →
        D.head g ∉ frontier U := fun g g' hg hg' hgg hf => by
      obtain ⟨q', hq', ⟨hq, -⟩ | ⟨-, h01⟩⟩ := end_of_side A.draws hcr
        (S := InDisc D U) (σ := -1) (by norm_num) (fun f hf' v hv => by
          linarith [(discFun_map hr.ne' himg _).1 (hsegU f hf'
            (segment_eq_image_lineMap ℝ (D.tail f) (D.head f) ▸ mem_image_of_mem _ hv))])
        g hg 1 (right_mem_Icc.2 zero_le_one) (by
          rw [AffineMap.lineMap_apply_one]
          exact discFun_map_eq_zero hr.ne' himg hg.2 hf.2)
      · exact hq' ((D.existsUnique_next g).unique hgg hq ▸ hg')
      · exact one_ne_zero h01
    rcases h with rfl | rfl <;> rcases h' with h' | h'
    · exact D.tail_injective h'
    · exact absurd (h' ▸ hw) (hrest e' e he' he h')
    · exact absurd hw (hrest e e' he he' h'.symm)
    · exact D.head_injective h'
  let P : Fin D.numEdges → Bool → ℝ × ℝ := fun e b => bif b then D.head e else D.tail e
  have hP : ∀ e b, P e b = D.tail e ∨ P e b = D.head e := fun e b => by cases b <;> simp [P]
  let ι := {x : Fin D.numEdges × Bool // InDisc D U x.1 ∧ P x.1 x.2 ∈ frontier U}
  let a : ι → ℝ × ℝ := fun l => mid l.1.1
  let q : ι → ℝ × ℝ := fun l => P l.1.1 l.1.2
  have hsub : ∀ e b, segment ℝ (mid e) (P e b) ⊆ segment ℝ (D.tail e) (D.head e) := fun e b =>
    (convex_segment _ _).segment_subset (hmidseg e) (by
      rcases hP e b with h | h <;> rw [h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _])
  have hinj : Function.Injective q := fun l l' h => by
    have he := huniq l.1.1 l'.1.1 l.2.1 l'.2.1 (q l) l.2.2 (hP _ _) (h ▸ hP _ _)
    refine Subtype.ext (Prod.ext he ?_)
    simp only [q, P, he] at h
    revert h
    cases l.1.2 <;> cases l'.1.2 <;> simp [D.tail_ne_head, (D.tail_ne_head _).symm]
  have hmid : ∀ e, InDisc D U e → mid e ∈ interior U := fun e he =>
    hopen e he (lineMap_mem_openSegment ℝ _ _ ⟨by norm_num, by norm_num⟩)
  have hmeet : ∀ l l' : ι, l ≠ l' →
      segment ℝ (a l) (q l) ∩ segment ℝ (a l') (q l') ⊆ interior U := by
    rintro l l' hne x ⟨hx, hx'⟩
    have hxs := hsub _ _ hx
    refine hfr x (hsegU _ l.2.1 hxs) fun hxf => hne (hinj ?_)
    have hh : ∀ k : ι, x ∈ segment ℝ (a k) (q k) → x = q k := fun k hk => by
      by_contra hne'
      have hxa : x ≠ a k := fun h => hxf.2 (h ▸ hmid _ k.2.1)
      exact hxf.2 (hsc.openSegment_subset (interior_subset (hmid _ k.2.1))
        (hsegU _ k.2.1 (hsub _ _ (right_mem_segment ℝ _ _)))
        (fun h : a k = q k => k.2.2.2 (show q k ∈ interior U from h ▸ hmid _ k.2.1))
        (mem_openSegment_of_ne_left_right (Ne.symm hxa) (Ne.symm hne') hk))
    exact (hh l hx).symm.trans (hh l' hx')
  -- what the small disc has to hold
  set S₁ := ⋃ l : ι, {a l}
  set S₂ := ⋃ p : {p : ι × ι // p.1 ≠ p.2},
    segment ℝ (a p.1.1) (q p.1.1) ∩ segment ℝ (a p.1.2) (q p.1.2)
  set S₃ := ⋃ y : {y : Fin D.numEdges × Bool // InDisc D U y.1 ∧ P y.1 y.2 ∉ frontier U},
    segment ℝ (mid y.1.1) (P y.1.1 y.1.2)
  set S₄ := ⋃ y : {y : Fin D.numCrossings // m ≤ (y : ℕ)},
    segment ℝ (D.tail (D.overEdge y.1)) (D.head (D.overEdge y.1)) ∩
      segment ℝ (D.tail (D.underEdge y.1)) (D.head (D.underEdge y.1))
  have hcpt : ∀ x y : ℝ × ℝ, IsCompact (segment ℝ x y) := fun x y =>
    segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image AffineMap.lineMap_continuous
  have hScpt : IsCompact (S₁ ∪ S₂ ∪ S₃ ∪ S₄) :=
    (((isCompact_iUnion fun _ => isCompact_singleton).union
      (isCompact_iUnion fun _ => (hcpt _ _).inter_right (hcpt _ _).isClosed)).union
        (isCompact_iUnion fun _ => hcpt _ _)).union
      (isCompact_iUnion fun _ => (hcpt _ _).inter_right (hcpt _ _).isClosed)
  have hSsub : S₁ ∪ S₂ ∪ S₃ ∪ S₄ ⊆ interior U := by
    rintro x (((hx | hx) | hx) | hx) <;> obtain ⟨y, hy⟩ := mem_iUnion.1 hx
    · exact hy ▸ hmid _ y.2.1
    · exact hmeet _ _ y.2 hy
    · have hin := y.2.1
      exact hsc.convex.interior.segment_subset (hmid _ hin)
        (hfr _ (hsegU _ hin (hsub _ _ (right_mem_segment ℝ _ _))) y.2.2) hy
    · obtain ⟨ho, hu⟩ := hfit.2.2.2 y.1 y.2
      refine hfr x (hsegU _ ho hy.1) fun hxf => ?_
      obtain h := hrim _ ho x hy.1 hxf
      obtain h' := hrim _ hu x hy.2 hxf
      exact D.crossing_injective.ne (a₁ := .inl y.1) (a₂ := .inr y.1) (by simp)
        (huniq _ _ ho hu x hxf h h')
  obtain ⟨κ, hκ, hκρ, hS⟩ := exists_roundDisc_of_subset_interior hScpt hρ hSsub
  refine ⟨ι, inferInstance, a, q, κ, hκ, hκρ,
    fun l => hS (.inl (.inl (.inl (mem_iUnion.2 ⟨l, rfl⟩)))), fun l => l.2.2, hinj,
    fun l l' hne => fun x hx => hS (.inl (.inl (.inr (mem_iUnion.2 ⟨⟨(l, l'), hne⟩, hx⟩)))), ?_,
    fun l => ⟨l.1.1, l.2.1, hP _ _, hsub _ _⟩,
    fun y hy p hp => hS (.inr (mem_iUnion.2 ⟨⟨y, hy⟩, hp.1, hp.2⟩)), ?_⟩
  · intro l
    obtain ⟨comp, u, hrun⟩ := exists_runsAlong_inDisc A.draws hcr himg hfit.2.1
    obtain ⟨t, ht, hte⟩ : ∃ t ∈ Icc (0 : ℝ) 1, lineMap (D.tail l.1.1) (D.head l.1.1) t = q l := by
      rcases hP l.1.1 l.1.2 with h | h
      exacts [⟨0, left_mem_Icc.2 zero_le_one, (AffineMap.lineMap_apply_zero _ _).trans h.symm⟩,
        ⟨1, right_mem_Icc.2 zero_le_one, (AffineMap.lineMap_apply_one _ _).trans h.symm⟩]
    have hproj := (hrun.1 _ l.2.1).2.2 t ht
    rw [hte] at hproj
    have hzero : discFun c r (A.chart (q l)) = 0 := discFun_map_eq_zero hr.ne' himg
      (hsegU _ l.2.1 (hsub _ _ (right_mem_segment ℝ _ _))) l.2.2.2
    obtain ⟨θ', hθ', hne⟩ := exists_other_rimZero hcr
      (i := comp l.1.1) (θ := u l.1.1 t) (by show discFun c r _ = 0; rw [hproj, hzero])
    obtain ⟨e, he, s, hs, hes⟩ := hrun.2.2.1 (comp l.1.1) θ'
      (mem_roundDisc_iff_discFun.2 hθ'.le)
    have hp := congrArg planeProj hes
    rw [(hrun.1 e he).2.2 s hs] at hp
    set w := lineMap (D.tail e) (D.head e) s with hw
    have hwseg : w ∈ segment ℝ (D.tail e) (D.head e) :=
      segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs
    have hwf : w ∈ frontier U := by
      refine ⟨subset_closure (hsegU e he hwseg), fun hin => ?_⟩
      have h₂ := (mem_interior_iff_discFun hr.ne').1 (show A.chart w ∈
          interior (FoamCat.roundDisc c r) by
        rw [← himg, ← A.chart.image_interior]
        exact mem_image_of_mem _ hin)
      rw [← hp] at h₂
      exact h₂.ne hθ'
    obtain ⟨b, hb⟩ : ∃ b, P e b = w := by
      rcases hrim e he w hwseg hwf with h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
    refine ⟨⟨(e, b), he, hb.symm ▸ hwf⟩, fun h => hne ?_⟩
    refine hcr.injective _ _ _ _ ?_ ((mem_frontier_iff_discFun hr.ne').2 hθ')
    rw [hp, hproj, ← hb, ← h]
  · intro e he
    refine ⟨mid e, hmidseg e, fun w hw => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, P e b = w := hw.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
    exact ⟨fun hf => ⟨⟨(e, b), he, hf⟩, rfl, rfl⟩, fun hf x hx =>
      interior_subset (hS (.inl (.inr (mem_iUnion.2 ⟨⟨(e, b), he, hf⟩, hx⟩))))⟩

end FloerLinks.LocalMaps

end
