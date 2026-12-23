/-
A short pair inserted into an axis of the upper side.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Exchange
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Family
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Start
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# A short pair on an upper axis

A free stabilisation at the end of an upper axis is pushed along it to any segment of the axis
which the lower axes miss.  The push never meets the upper circles.  Where it would cross lower
axes there are no lower circles, and the lower family which earlier pushes dragged along is
exchanged for the first one with a round circle about the short pair, along the pushed axes.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.canReach_lower`: the inserted pair.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed.IsPlacedFor

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- **A short pair on an upper axis.**  A short pair is placed on a segment of an upper axis that
the lower axes miss, when they also miss a germ of the axis at its end: afterwards the lower
circles miss all lower axes with the segment, the upper ones the split upper axes. -/
theorem canReach_lower (h : P.IsPlacedFor L comp U e) {π : Equiv.Perm (Fin k)}
    {ξ η : Fin k → ℂ → P.D.Surface} (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) (j : Fin k) {s t : ℝ} (hs : -1 < s)
    (hst : s < t) (ht : t < 1)
    (hoff : ∀ i, Disjoint (η j '' (((↑) : ℝ → ℂ) '' Icc s t)) (ξ i '' axisSeg))
    {d : ℝ} (hd : d < 1)
    (hend : ∀ i, Disjoint (η j '' (((↑) : ℝ → ℂ) '' Ioo d 1)) (ξ i '' axisSeg)) :
    P.CanReach comp L U e (comp (π j)) (Fin.snoc P.w (η j t)) (Fin.snoc P.z (η j s))
      (axisSet ξ ∪ axisImage (η j) s t) (splitAxisSet η j s t) := by
  obtain ⟨O, hγ, hseg⟩ := hη.isDisc j
  set γ := η j
  have hI : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ O := fun x hx => hseg ⟨x, hx, rfl⟩
  have hIo : ∀ x ∈ Ioo (-1 : ℝ) 1, (x : ℂ) ∈ O := fun x hx => hI x (Ioo_subset_Icc_self hx)
  set others : Set P.D.Surface := ⋃ i ∈ ({j}ᶜ : Set (Fin k)), η i '' axisSeg
  set lo : Set P.D.Surface := ⋃ j, range (P.D.lower j)
  set up : Set P.D.Surface := ⋃ j, range (P.D.upper j)
  have hlo : IsClosed lo := (isCompact_iUnion fun i =>
    isCompact_range (P.D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hup : IsClosed up := (isCompact_iUnion fun i =>
    isCompact_range (P.D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hξc : IsCompact (axisSet ξ) := hξ.isCompact_axisSet
  have hoc : IsClosed others := (Set.toFinite _).isClosed_biUnion fun i _ =>
    let ⟨_, hO, hs⟩ := hη.isDisc i
    (isCompact_image_axisSeg hO hs).isClosed
  set F : Set P.D.Surface := up ∪ others ∪ range P.w ∪ range P.z
  have hFc : IsClosed F :=
    ((hup.union hoc).union (finite_range _).isClosed).union (finite_range _).isClosed
  have hγmem : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → γ x ∈ γ '' axisSeg := fun hx =>
    mem_image_of_mem γ ⟨_, hx, rfl⟩
  have hothers : ∀ x ∈ Icc (-1 : ℝ) 1, γ x ∉ others := fun x hx hm => by
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (hη.disjoint (Ne.symm hi)) (hγmem hx) hm
  have hup' : ∀ x ∈ Icc (-1 : ℝ) 1, γ x ∉ up := fun x hx =>
    disjoint_left.1 (hη.avoids j) (hγmem hx)
  have hzr : range (P.z ∘ π) = range P.z := π.surjective.range_comp _
  have hFγ : ∀ x ∈ Ioo (-1 : ℝ) 1, γ x ∉ F := fun x hx hm => by
    have hm' := hη.notMem_ends j hx
    rw [hzr] at hm'
    rcases hm with ((hm | hm) | hm) | hm
    · exact hup' x (Ioo_subset_Icc_self hx) hm
    · exact hothers x (Ioo_subset_Icc_self hx) hm
    · exact hm' (Or.inl hm)
    · exact hm' (Or.inr hm)
  have hξlo : Disjoint (axisSet ξ) lo := disjoint_iUnion_left.2 hξ.avoids
  let pre : Set P.D.Surface → Set ℝ := fun A => Icc (-1 : ℝ) 1 ∩ (fun x : ℝ => γ x) ⁻¹' A
  have hpre : ∀ {A}, IsClosed A → IsClosed (pre A) := fun {A} hA =>
    (hγ.contMDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => hI x hx).preimage_isClosed_of_isClosed isClosed_Icc hA
  have hoffA : ∀ {A} {a b : ℝ}, -1 ≤ a → b ≤ 1 → Disjoint (Icc a b) (pre A) →
      Disjoint (axisImage γ a b) A := fun {A a b} ha hb hd => disjoint_left.2 <|
    forall_mem_axisImage.2 fun x hx hm =>
      disjoint_left.1 hd hx ⟨⟨ha.trans hx.1, hx.2.trans hb⟩, hm⟩
  set X := pre (axisSet ξ)
  set Y := pre lo
  let R : ℝ → ℝ → Prop := fun a b => P.CanReach comp L U e (comp (π j)) (Fin.snoc P.w (γ b))
    (Fin.snoc P.z (γ a)) (axisSet ξ ∪ axisImage γ a b) (splitAxisSet η j a b)
  have hmove : ∀ {u v u' v' : ℝ}, -1 < u → u < v → v < 1 → -1 < u' → u' < v' → v' < 1 →
      Disjoint (Icc u v) X → Disjoint (Icc u' v') X →
      (Disjoint (Icc (min u u') (max v v')) X ∨ Disjoint (Icc (min u u') (max v v')) Y) →
      R u v → R u' v' := by
    intro u v u' v' hu huv hv hu' huv' hv' hX hX' hfree hR
    have hslide : ∀ A : Set P.D.Surface, IsClosed A →
        Disjoint (Icc (min u u') (max v v')) (pre A) →
        ∃ g : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface, IsSidePush U e g ∧
          (∀ y ∈ F ∪ A, g y = y) ∧ g (γ u) = γ u' ∧ g (γ v) = γ v' ∧
          g '' axisImage γ u v = axisImage γ u' v' ∧
          g '' axisImage γ (-1) u = axisImage γ (-1) u' ∧
          g '' axisImage γ v 1 = axisImage γ v' 1 := fun A hA hd =>
      exists_segmentSlide h.isSide h.isEmbedding h.contMDiff h.injective_mfderiv h.range_eq hγ
        (hFc.union hA) hI hu huv hv hu' huv' hv' fun x hx => by
          have hx' : x ∈ Ioo (-1 : ℝ) 1 :=
            ⟨(lt_min hu hu').trans_le hx.1, hx.2.trans_lt (max_lt hv hv')⟩
          exact not_or.2 ⟨hFγ x hx', fun hm =>
            disjoint_left.1 hd hx ⟨Ioo_subset_Icc_self hx', hm⟩⟩
    have hpush : ∀ {A : Set P.D.Surface} {g : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface},
        IsSidePush U e g → (∀ y ∈ F ∪ A, g y = y) → g (γ u) = γ u' → g (γ v) = γ v' →
        g '' axisImage γ u v = axisImage γ u' v' →
        g '' axisImage γ (-1) u = axisImage γ (-1) u' →
        g '' axisImage γ v 1 = axisImage γ v' 1 →
        P.CanReach comp L U e (comp (π j)) (Fin.snoc P.w (γ v')) (Fin.snoc P.z (γ u'))
          (g '' axisSet ξ ∪ axisImage γ u' v') (splitAxisSet η j u' v') := by
      intro A g hg hfix hgu hgv hI1 hI2 hI3
      have hothers' : g '' others = others := (image_congr fun x hx =>
        hfix x (Or.inl (Or.inl (Or.inl (Or.inr hx))))).trans (image_id' _)
      refine (CanReach.push hR hg).mono ?_ ?_ ?_ ?_
      · rw [Fin.comp_snoc, hgv]
        exact congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _)
          (funext fun i => hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self i)))))
      · rw [Fin.comp_snoc, hgu]
        exact congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _)
          (funext fun i => hfix _ (Or.inl (Or.inr (mem_range_self i))))
      · rw [image_union, hI1]
      · rw [splitAxisSet, splitAxisSet, image_union, image_union, hI2, hI3]
        exact union_subset_union_left _ (union_subset_union_left _ hothers'.superset)
    rcases hfree with hd | hd
    · obtain ⟨g, hg, hfix, hgu, hgv, hI1, hI2, hI3⟩ := hslide _ hξc.isClosed hd
      refine (hpush hg hfix hgu hgv hI1 hI2 hI3).mono rfl rfl ?_ subset_rfl
      exact union_subset_union_left _
        ((image_congr fun x hx => hfix x (Or.inr hx)).trans (image_id' _)).superset
    · obtain ⟨g, hg, hfix, hgu, hgv, hI1, hI2, hI3⟩ := hslide _ hlo hd
      have hsegX : Disjoint (axisImage γ u' v') (axisSet ξ) := hoffA hu'.le hv'.le hX'
      have hsegX₀ : Disjoint (axisImage γ u' v') (g '' axisSet ξ) :=
        hI1 ▸ disjoint_image_of_injective g.injective (hoffA hu.le hv.le hX)
      have hsegY : Disjoint (axisImage γ u' v') lo := hoffA hu'.le hv'.le
        (hd.mono_left (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))
      have hsegF : Disjoint (axisImage γ u' v') F := disjoint_left.2 <| forall_mem_axisImage.2
        fun x hx => hFγ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hgξ : axisSet (fun i => g ∘ ξ i) = g '' axisSet ξ := by
        simp only [axisSet, image_iUnion, image_comp]
      obtain ⟨a, cl, ha, hclC, hclI, haU, hnull⟩ := h.exists_lowerFamily hγ huv'
        (fun x hx => hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (((hFc.union hlo).union hξc.isClosed).union (hξc.image g.continuous).isClosed)
        (((hsegF.union_right hsegY).union_right hsegX).union_right hsegX₀) (by
          rintro x (((hx | hx) | hx) | hx)
          · exact .inl (.inl (.inr hx))
          · exact .inl (.inl (.inl (.inl (.inl (.inl hx)))))
          · exact .inl (.inl (.inl (.inl (.inr (P.range_w ▸ hx)))))
          · exact .inl (.inl (.inl (.inr hx))))
      obtain ⟨ζ, Oζ, hζ, hζO, hζl, hζr, hζI⟩ := exists_subAxis hγ huv'
        fun x hx => hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmap : IsAxes P.z P.w (cl ∪ lo) fun i => g ∘ ξ i := by
        have h1 := hξ.map g fun x _ => hg.1 x
        have hz : g ∘ P.z = P.z := funext fun i => hfix _ (Or.inl (Or.inr (mem_range_self i)))
        have hw : g ∘ P.w = P.w :=
          funext fun i => hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self i))))
        rw [hz, hw, show g '' lo = lo from
          (image_congr fun x hx => hfix x (Or.inr hx)).trans (image_id' _)] at h1
        refine { h1 with avoids := fun i => disjoint_union_right.2 ⟨?_, h1.avoids i⟩ }
        refine (hclC.mono_right (Subset.trans ?_ subset_union_right)).symm
        exact hgξ ▸ subset_iUnion (fun i => (g ∘ ξ i) '' axisSeg) i
      have haxes : IsAxes (Fin.snoc P.z (γ u')) (Fin.snoc P.w (γ v')) (⋃ l, range (a l))
          (Fin.snoc (fun i => g ∘ ξ i) ζ) := by
        rw [haU]
        refine hmap.snoc hζ hζO hζl hζr (fun i => ?_) ?_
        · rw [hζI]
          exact (hsegX₀.mono_right
            (hgξ ▸ subset_iUnion (fun i => (g ∘ ξ i) '' axisSeg) i)).symm
        · rw [hζI]
          exact hclI.symm.union_right hsegY
      refine (hpush hg hfix hgu hgv hI1 hI2 hI3).exchange_lower ha (fun i hm => ?_) hnull haxes ?_
        (hξc.isClosed.union ?_) ?_
      · rw [haU] at hm
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last] at hm
          exact hm.elim (fun hc => disjoint_left.1 hclI hc (mem_axisImage (left_mem_Icc.2 huv'.le)))
            (disjoint_left.1 hsegY (mem_axisImage (left_mem_Icc.2 huv'.le)))
        | cast i =>
          rw [Fin.snoc_castSucc] at hm
          exact hm.elim (fun hc => disjoint_left.1 hclC hc
              (.inl (.inl (.inl (.inr (mem_range_self i))))))
            (disjoint_left.1 (hξ.avoids i) ⟨-1, ⟨-1, by norm_num, by norm_num⟩, hξ.left i⟩)
      · rw [axisSet_snoc, hζI, hgξ]
      · exact isClosed_axisImage hγ fun x hx =>
          hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [haU]
        exact (Disjoint.union_right (hclC.mono_right fun x hx => Or.inl (Or.inr hx)).symm
          hξlo).union_left (hclI.symm.union_right hsegY)
  -- the first position, near the end
  have hγ1 : γ (1 : ℝ) = P.z (π j) := by rw [Complex.ofReal_one]; exact hη.right j
  have h1Y : (1 : ℝ) ∉ Y := fun hm => disjoint_left.1 (hξ.avoids (π j))
    ⟨-1, ⟨-1, by norm_num, by norm_num⟩, (hξ.left (π j)).trans hγ1.symm⟩ hm.2
  obtain ⟨l₁, hl₁, r₁, hr₁, hlY⟩ := exists_Icc_subset_of_isOpen (hpre hlo).isOpen_compl
    (le_refl (1 : ℝ)) (by rintro x ⟨h1, h2⟩; rwa [le_antisymm h2 h1])
  set q : ℝ := (max (max l₁ d) t + 1) / 2
  have hm1 : max (max l₁ d) t < 1 := max_lt (max_lt hl₁ hd) ht
  have hqm : max (max l₁ d) t < q ∧ q < 1 := by
    constructor <;> simp only [q] <;> linarith
  have hqd : l₁ < q ∧ d < q ∧ t < q :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hqm.1,
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hqm.1,
      (le_max_right _ _).trans_lt hqm.1⟩
  set C₁ : Set P.D.Surface := lo ∪ up ∪ others ∪ range P.w ∪ (range P.z \ {P.z (π j)})
  have hC₁ : IsClosed C₁ := (((hlo.union hup).union hoc).union (finite_range _).isClosed).union
    ((finite_range _).sdiff).isClosed
  have hqC₁ : ∀ x ∈ Icc q 1, γ x ∉ C₁ := fun x hx hm => by
    have hxI : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    rcases hm with ((((hm | hm) | hm) | hm) | hm)
    · exact hlY ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hxI, hm⟩
    · exact hup' x hxI hm
    · exact hothers x hxI hm
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · obtain ⟨i, hi⟩ := hm
        exact h.w_ne_z i (π j) (hi.trans hγ1)
      · exact hFγ x ⟨by linarith [hx.1], hx1⟩ (Or.inl (Or.inr hm))
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact hm.2 hγ1
      · exact hFγ x ⟨by linarith [hx.1], hx1⟩ (Or.inr hm.1)
  obtain ⟨l₀, hl₀, r₀, hr₀, hlr₀⟩ := exists_Icc_subset_of_isOpen
    (((hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen hC₁.isOpen_compl).preimage
      Complex.continuous_ofReal).inter isOpen_Ioi) hqm.2.le
    fun x hx => show x ∈ (((↑) : ℝ → ℂ) ⁻¹' (O ∩ γ ⁻¹' C₁ᶜ)) ∩ Ioi t from
      ⟨⟨hI x ⟨by linarith [hx.1], hx.2⟩, hqC₁ x hx⟩, lt_of_lt_of_le hqd.2.2 hx.1⟩
  have hlt0 : t < l₀ := (hlr₀ (left_mem_Icc.2 (by linarith))).2
  have hend' : γ q ∉ axisSet ξ := fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hend i) (mem_image_of_mem γ ⟨q, ⟨hqd.2.1, hqm.2⟩, rfl⟩) hi
  obtain ⟨u, v, cl, cu, huq, hqv, hlu, hvr, hN, hclc, hcuc, hclN, hcuN, hclC, hcuC, hcl, hcu,
    hstart⟩ := h.exists_start (π j) hγ (p := 1) (q := q) (l := l₀) (b₀ := r₀)
      ⟨by linarith, hr₀⟩ ⟨hl₀, by linarith⟩ (fun x hx => (hlr₀ hx).1.1) hγ1 hC₁
      (fun x hx => (hlr₀ hx).1.2) (by
        rintro x (((hx | hx) | hx) | hx)
        · exact .inl (.inl (.inl (.inl hx)))
        · exact .inl (.inl (.inl (.inr hx)))
        · exact .inl (.inr (P.range_w ▸ hx))
        · exact .inr hx)
      (N := (axisSet ξ)ᶜ ∩ {γ (1 : ℝ)}ᶜ) (hξc.isClosed.isOpen_compl.inter isOpen_compl_singleton)
      ⟨hend', fun hq1 => hqm.2.ne (Complex.ofReal_injective
        (hγ.injOn (hI q ⟨by linarith, hqm.2.le⟩) (hI 1 (by norm_num)) hq1))⟩
  have hv1 : v < 1 := by
    by_contra hv
    exact (hN (mem_axisImage (show (1 : ℝ) ∈ Icc u v from ⟨by linarith, not_lt.1 hv⟩))).2 rfl
  obtain ⟨l₂, hl₂, r₂, hr₂, hlr₂⟩ := exists_Icc_subset_of_isOpen
    ((((hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen
      (hC₁.union hclc).isOpen_compl).preimage Complex.continuous_ofReal).inter isOpen_Ioo)) hv1.le
    fun x hx => show x ∈ (((↑) : ℝ → ℂ) ⁻¹' (O ∩ γ ⁻¹' (C₁ ∪ cl)ᶜ)) ∩ Ioo q r₀ from by
      have hx' := hlr₀ ⟨by linarith [hx.1], hx.2.trans hr₀.le⟩
      exact ⟨⟨hx'.1.1, not_or.2 ⟨hx'.1.2, fun hm => not_lt.2 hx.1 (hcl x hx'.1.1 hm).1⟩⟩,
        by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨g, θ, hg, hgC, -, hθp, hθfix, hgγ, hgI⟩ := exists_axisSlide h.isSide h.isEmbedding
    h.contMDiff h.injective_mfderiv h.range_eq hγ (n := 1) (l := l₂) (r := r₂) (by linarith)
    (fun x hx => (hlr₂ hx).1.1) (hC₁.union hclc) (fun x hx => (hlr₂ hx).1.2)
    (p := fun _ => v) (q := fun _ => 1) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (fun _ => ⟨hl₂, by linarith⟩) fun _ => ⟨by linarith, hr₂⟩
  have hl₂q : q < l₂ := (hlr₂ (left_mem_Icc.2 (by linarith))).2.1
  have hfixlow : ∀ x : ℝ, x ≤ q → (x : ℂ) ∈ O → g (γ x) = γ x := fun x hx hxO => by
    rw [hgγ x hxO, hθfix x fun hh => by linarith [hh.1]]
  have huI : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hstart' : R u q := by
    refine (hstart.push hg).mono ?_ ?_ ?_ ?_
    · rw [Fin.comp_snoc, hfixlow q le_rfl (hI q ⟨by linarith, hqm.2.le⟩)]
      exact congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _)
        (funext fun i => hgC _ (Or.inl (Or.inl (Or.inr (mem_range_self i)))))
    · rw [Fin.comp_snoc, hfixlow u huq.le (hI u huI)]
      refine congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _) (funext fun i => ?_)
      rcases eq_or_ne i (π j) with rfl | hi
      · rw [comp_apply, update_self, hgγ v (hI v ⟨by linarith, hv1.le⟩), hθp 0, hγ1]
      · rw [comp_apply, update_of_ne hi]
        exact hgC _ (Or.inl (Or.inr ⟨mem_range_self i, fun hm => hi (h.z_injective hm)⟩))
    · rw [image_compl_eq (f := g) g.bijective, (image_congr fun x hx => hgC x
        (hx.imp (fun hx => .inl (.inl (.inl (.inl hx)))) id)).trans (image_id' _)]
      rintro x hx (hm | hm)
      · rcases hx with hx | hx
        · exact disjoint_left.1 hξlo hx hm
        · obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
          exact (hlr₀ ⟨hlu.le.trans hy.1, hy.2.trans (by linarith)⟩).1.2
            (.inl (.inl (.inl (.inl hm))))
      · rcases hx with hx | hx
        · exact (hclN hm).1 hx
        · obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
          exact (hcl y (hI y ⟨huI.1.trans hy.1, hy.2.trans hqm.2.le⟩) hm).2 hy
    · rw [image_compl_eq (f := g) g.bijective, image_union, (image_congr fun x hx => hgC x
        (.inl (.inl (.inl (.inl (.inr hx)))))).trans (image_id' up)]
      rintro x hx (hm | ⟨y, hy, rfl⟩)
      · rcases hx with (hx | hx) | hx
        · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
          exact disjoint_left.1 (hη.avoids i) hx hm
        all_goals
          obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
          exact hup' y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hm
      · rcases hx with (hx | hx) | hx
        · have hx' : g y ∈ C₁ := .inl (.inl (.inr hx))
          exact disjoint_left.1 hcuC hy (g.injective (hgC _ (Or.inl hx')) ▸ hx')
        · obtain ⟨_, ⟨x, hx', rfl⟩, hxy⟩ := hx
          have hxO := hI x ⟨hx'.1, hx'.2.trans huI.2⟩
          have hyx : y = γ x :=
            g.injective (hxy.symm.trans (hfixlow x (hx'.2.trans huq.le) hxO).symm)
          exact not_lt.2 hx'.2 (hcu x hxO (hyx ▸ hy)).1
        · have h1 : g '' axisImage γ q v = axisImage γ q 1 := by
            rw [hgI q v hqv.le fun x hx => hI x ⟨by linarith [hx.1], hx.2.trans hv1.le⟩,
              hθfix q (fun hh => by linarith [hh.1]), hθp 0]
          rw [← h1] at hx
          obtain ⟨_, ⟨_, ⟨x, hx', rfl⟩, rfl⟩, hxy⟩ := hx
          exact (hcu x (hI x ⟨by linarith [hx'.1], hx'.2.trans hv1.le⟩)
            (g.injective hxy ▸ hy)).2 hx'
  -- the way to the segment
  refine rel_of_moves (R := R) (hpre hξc.isClosed) (hpre hlo)
    (disjoint_left.2 fun x hx hy => disjoint_left.1 hξlo hx.2 hy.2) hmove (u := u) (by linarith)
    huq hqm.2 ?_ hs hst ht ?_ hstart'
  · exact disjoint_left.2 fun x hx hm =>
      (hN (mem_axisImage (show x ∈ Icc u v from ⟨hx.1, hx.2.trans hqv.le⟩))).1 hm.2
  · refine disjoint_left.2 fun x hx hm => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm.2
    exact disjoint_left.1 (hoff i) (mem_image_of_mem γ (mem_image_of_mem _ hx)) hi

end FloerAnalysis.Link.LinkPointed.IsPlacedFor

end
