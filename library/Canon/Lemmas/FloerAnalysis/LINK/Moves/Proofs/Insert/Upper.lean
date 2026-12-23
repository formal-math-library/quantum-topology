/-
A short pair inserted into an axis of the lower side.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Exchange
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Family
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Start
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# A short pair on a lower axis

A free stabilisation at the start of a lower axis is pushed along it to any segment of the axis
which the upper axes miss.  The push never meets the lower circles.  Where it would cross upper
axes there are no upper circles, and the upper family which earlier pushes dragged along is
exchanged for the first one with a round circle about the short pair, along the pushed axes.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.canReach_upper`: the inserted pair.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed.IsPlacedFor

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- **A short pair on a lower axis.**  A short pair is placed on a segment of a lower axis that the
upper axes miss, when they also miss a germ of the axis at its start: afterwards the upper circles
miss all upper axes with the segment, the lower ones the split lower axes. -/
theorem canReach_upper (h : P.IsPlacedFor L comp U e) {π : Equiv.Perm (Fin k)}
    {ξ η : Fin k → ℂ → P.D.Surface} (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) (j : Fin k) {s t : ℝ} (hs : -1 < s)
    (hst : s < t) (ht : t < 1)
    (hoff : ∀ i, Disjoint (ξ j '' (((↑) : ℝ → ℂ) '' Icc s t)) (η i '' axisSeg))
    {d : ℝ} (hd : -1 < d)
    (hend : ∀ i, Disjoint (ξ j '' (((↑) : ℝ → ℂ) '' Ioo (-1) d)) (η i '' axisSeg)) :
    P.CanReach comp L U e (comp j) (Fin.snoc P.w (ξ j s))
      (Fin.snoc (Function.update P.z j (ξ j t)) (P.z j)) (splitAxisSet ξ j s t)
      (axisSet η ∪ axisImage (ξ j) s t) := by
  obtain ⟨O, hγ, hseg⟩ := hξ.isDisc j
  set γ := ξ j
  have hI : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ O := fun x hx => hseg ⟨x, hx, rfl⟩
  set others : Set P.D.Surface := ⋃ i ∈ ({j}ᶜ : Set (Fin k)), ξ i '' axisSeg
  set lo : Set P.D.Surface := ⋃ j, range (P.D.lower j)
  set up : Set P.D.Surface := ⋃ j, range (P.D.upper j)
  have hlo : IsClosed lo := (isCompact_iUnion fun i =>
    isCompact_range (P.D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hup : IsClosed up := (isCompact_iUnion fun i =>
    isCompact_range (P.D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hηc : IsCompact (axisSet η) := hη.isCompact_axisSet
  have hoc : IsClosed others := (Set.toFinite _).isClosed_biUnion fun i _ =>
    let ⟨_, hO, hs⟩ := hξ.isDisc i
    (isCompact_image_axisSeg hO hs).isClosed
  set F : Set P.D.Surface := lo ∪ others ∪ range P.w ∪ range P.z
  have hFc : IsClosed F :=
    ((hlo.union hoc).union (finite_range _).isClosed).union (finite_range _).isClosed
  have hγmem : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → γ x ∈ γ '' axisSeg := fun hx =>
    mem_image_of_mem γ ⟨_, hx, rfl⟩
  have hothers : ∀ x ∈ Icc (-1 : ℝ) 1, γ x ∉ others := fun x hx hm => by
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (hξ.disjoint (Ne.symm hi)) (hγmem hx) hm
  have hlo' : ∀ x ∈ Icc (-1 : ℝ) 1, γ x ∉ lo := fun x hx =>
    disjoint_left.1 (hξ.avoids j) (hγmem hx)
  have hFγ : ∀ x ∈ Ioo (-1 : ℝ) 1, γ x ∉ F := fun x hx hm => by
    have hm' := hξ.notMem_ends j hx
    rcases hm with ((hm | hm) | hm) | hm
    · exact hlo' x (Ioo_subset_Icc_self hx) hm
    · exact hothers x (Ioo_subset_Icc_self hx) hm
    · exact hm' (Or.inr hm)
    · exact hm' (Or.inl hm)
  have hηup : Disjoint (axisSet η) up := disjoint_iUnion_left.2 hη.avoids
  have hzup : ∀ i, P.z i ∉ up := fun i =>
    disjoint_left.1 (hη.avoids (π.symm i))
      ⟨1, ⟨1, by norm_num, by norm_num⟩, (hη.right (π.symm i)).trans (by simp)⟩
  let pre : Set P.D.Surface → Set ℝ := fun A => Icc (-1 : ℝ) 1 ∩ (fun x : ℝ => γ x) ⁻¹' A
  have hpre : ∀ {A}, IsClosed A → IsClosed (pre A) := fun {A} hA =>
    (hγ.contMDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => hI x hx).preimage_isClosed_of_isClosed isClosed_Icc hA
  have hoffA : ∀ {A} {a b : ℝ}, -1 ≤ a → b ≤ 1 → Disjoint (Icc a b) (pre A) →
      Disjoint (axisImage γ a b) A := fun {A a b} ha hb hd => disjoint_left.2 <|
    forall_mem_axisImage.2 fun x hx hm =>
      disjoint_left.1 hd hx ⟨⟨ha.trans hx.1, hx.2.trans hb⟩, hm⟩
  let R : ℝ → ℝ → Prop := fun a b => P.CanReach comp L U e (comp j) (Fin.snoc P.w (γ a))
    (Fin.snoc (Function.update P.z j (γ b)) (P.z j)) (splitAxisSet ξ j a b)
    (axisSet η ∪ axisImage γ a b)
  have hmove : ∀ {u v u' v' : ℝ}, -1 < u → u < v → v < 1 → -1 < u' → u' < v' → v' < 1 →
      Disjoint (Icc u v) (pre (axisSet η)) → Disjoint (Icc u' v') (pre (axisSet η)) →
      (Disjoint (Icc (min u u') (max v v')) (pre (axisSet η)) ∨
        Disjoint (Icc (min u u') (max v v')) (pre up)) →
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
        P.CanReach comp L U e (comp j) (Fin.snoc P.w (γ u'))
          (Fin.snoc (Function.update P.z j (γ v')) (P.z j)) (splitAxisSet ξ j u' v')
          (g '' axisSet η ∪ axisImage γ u' v') := by
      intro A g hg hfix hgu hgv hI1 hI2 hI3
      have hothers' : g '' others = others := (image_congr fun x hx =>
        hfix x (Or.inl (Or.inl (Or.inl (Or.inr hx))))).trans (image_id' _)
      have hgz : ∀ i, g (P.z i) = P.z i := fun i => hfix _ (Or.inl (Or.inr (mem_range_self i)))
      refine (CanReach.push hR hg).mono ?_ ?_ ?_ ?_
      · rw [Fin.comp_snoc, hgu]
        exact congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _)
          (funext fun i => hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self i)))))
      · rw [Fin.comp_snoc, hgz]
        refine congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _) (funext fun i => ?_)
        rcases eq_or_ne i j with rfl | hi
        · simp [hgv]
        · simp [hi, hgz]
      · rw [splitAxisSet, splitAxisSet, image_union, image_union, hI2, hI3]
        exact union_subset_union_left _ (union_subset_union_left _ hothers'.superset)
      · rw [image_union, hI1]
    rcases hfree with hd | hd
    · obtain ⟨g, hg, hfix, hgu, hgv, hI1, hI2, hI3⟩ := hslide _ hηc.isClosed hd
      refine (hpush hg hfix hgu hgv hI1 hI2 hI3).mono rfl rfl subset_rfl ?_
      exact union_subset_union_left _
        ((image_congr fun x hx => hfix x (Or.inr hx)).trans (image_id' _)).superset
    · obtain ⟨g, hg, hfix, hgu, hgv, hI1, hI2, hI3⟩ := hslide _ hup hd
      have hsegX : Disjoint (axisImage γ u' v') (axisSet η) := hoffA hu'.le hv'.le hX'
      have hsegX₀ : Disjoint (axisImage γ u' v') (g '' axisSet η) :=
        hI1 ▸ disjoint_image_of_injective g.injective (hoffA hu.le hv.le hX)
      have hsegY : Disjoint (axisImage γ u' v') up := hoffA hu'.le hv'.le
        (hd.mono_left (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))
      have hsegF : Disjoint (axisImage γ u' v') F := disjoint_left.2 <| forall_mem_axisImage.2
        fun x hx => hFγ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hgη : axisSet (fun i => g ∘ η i) = g '' axisSet η := by
        simp only [axisSet, image_iUnion, image_comp]
      obtain ⟨b, cu, hb, hcuC, hcuI, hbU, hnull⟩ := h.exists_upperFamily hγ huv'
        (fun x hx => hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (((hFc.union hup).union hηc.isClosed).union (hηc.image g.continuous).isClosed)
        (((hsegF.union_right hsegY).union_right hsegX).union_right hsegX₀) (by
          rintro x (((hx | hx) | hx) | hx)
          · exact .inl (.inl (.inl (.inl (.inl (.inl hx)))))
          · exact .inl (.inl (.inr hx))
          · exact .inl (.inl (.inl (.inl (.inr (P.range_w ▸ hx)))))
          · exact .inl (.inl (.inl (.inr hx))))
      obtain ⟨ζ, Oζ, hζ, hζO, hζl, hζr, hζI⟩ := exists_subAxis hγ huv'
        fun x hx => hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmap : IsAxes P.w (P.z ∘ π) (cu ∪ up) fun i => g ∘ η i := by
        have h1 := hη.map g fun x _ => hg.1 x
        have hz : g ∘ (P.z ∘ π) = P.z ∘ π :=
          funext fun i => hfix _ (Or.inl (Or.inr (mem_range_self (π i))))
        have hw : g ∘ P.w = P.w :=
          funext fun i => hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self i))))
        rw [hz, hw, show g '' up = up from
          (image_congr fun x hx => hfix x (Or.inr hx)).trans (image_id' _)] at h1
        refine { h1 with avoids := fun i => disjoint_union_right.2 ⟨?_, h1.avoids i⟩ }
        refine (hcuC.mono_right (Subset.trans ?_ subset_union_right)).symm
        exact hgη ▸ subset_iUnion (fun i => (g ∘ η i) '' axisSeg) i
      have haxes : IsAxes (Fin.snoc P.w (γ u'))
          ((Fin.snoc (Function.update P.z j (γ v')) (P.z j) : Fin (k + 1) → P.D.Surface) ∘
            splitPerm π j) (⋃ l, range (b l)) (Fin.snoc (fun i => g ∘ η i) ζ) := by
        rw [snoc_update_comp_splitPerm, hbU]
        refine hmap.snoc hζ hζO hζl hζr (fun i => ?_) ?_
        · rw [hζI]
          exact (hsegX₀.mono_right
            (hgη ▸ subset_iUnion (fun i => (g ∘ η i) '' axisSeg) i)).symm
        · rw [hζI]
          exact hcuI.symm.union_right hsegY
      refine (hpush hg hfix hgu hgv hI1 hI2 hI3).exchange_upper hb (fun i hm => ?_) hnull haxes ?_
        (hηc.isClosed.union ?_) ?_
      · rw [hbU] at hm
        have hzj : ∀ i, P.z i ∉ cu ∪ up := fun i hm => hm.elim
          (fun hc => disjoint_left.1 hcuC hc (.inl (.inl (.inl (.inr (mem_range_self i))))))
          (hzup i)
        induction i using Fin.lastCases with
        | last => exact hzj j (by rwa [Fin.snoc_last] at hm)
        | cast i =>
          rw [Fin.snoc_castSucc] at hm
          rcases eq_or_ne i j with rfl | hi
          · rw [update_self] at hm
            exact hm.elim
              (fun hc => disjoint_left.1 hcuI hc (mem_axisImage (right_mem_Icc.2 huv'.le)))
              (disjoint_left.1 hsegY (mem_axisImage (right_mem_Icc.2 huv'.le)))
          · exact hzj i (by rwa [update_of_ne hi] at hm)
      · rw [axisSet_snoc, hζI, hgη]
      · exact isClosed_axisImage hγ fun x hx =>
          hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [hbU]
        exact (Disjoint.union_right (hcuC.mono_right fun x hx => Or.inl (Or.inr hx)).symm
          hηup).union_left (hcuI.symm.union_right hsegY)
  -- the first position, near the start
  have hγ1 : γ (-1 : ℝ) = P.z j := by rw [Complex.ofReal_neg, Complex.ofReal_one]; exact hξ.left j
  have h1Y : (-1 : ℝ) ∉ pre up := fun hm => hzup j (hγ1 ▸ hm.2)
  obtain ⟨l₁, hl₁, r₁, hr₁, hlY⟩ := exists_Icc_subset_of_isOpen (hpre hup).isOpen_compl
    (le_refl (-1 : ℝ)) (by rintro x ⟨h1, h2⟩; rwa [le_antisymm h2 h1])
  set q : ℝ := (min (min r₁ d) s + -1) / 2
  have hm1 : -1 < min (min r₁ d) s := lt_min (lt_min hr₁ hd) hs
  have hqm : -1 < q ∧ q < min (min r₁ d) s := by constructor <;> simp only [q] <;> linarith
  have hqd : q < r₁ ∧ q < d ∧ q < s :=
    ⟨hqm.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hqm.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hqm.2.trans_le (min_le_right _ _)⟩
  set C₁ : Set P.D.Surface := lo ∪ up ∪ others ∪ range P.w ∪ (range P.z \ {P.z j})
  have hC₁ : IsClosed C₁ := (((hlo.union hup).union hoc).union (finite_range _).isClosed).union
    ((finite_range _).sdiff).isClosed
  have hqC₁ : ∀ x ∈ Icc (-1) q, γ x ∉ C₁ := fun x hx hm => by
    have hxI : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    rcases hm with ((((hm | hm) | hm) | hm) | hm)
    · exact hlo' x hxI hm
    · exact hlY ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hxI, hm⟩
    · exact hothers x hxI hm
    · rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · obtain ⟨i, hi⟩ := hm
        exact h.w_ne_z i j (hi.trans hγ1)
      · exact hFγ x ⟨hx1, by linarith [hx.2]⟩ (Or.inl (Or.inr hm))
    · rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · exact hm.2 hγ1
      · exact hFγ x ⟨hx1, by linarith [hx.2]⟩ (Or.inr hm.1)
  obtain ⟨l₀, hl₀, r₀, hr₀, hlr₀⟩ := exists_Icc_subset_of_isOpen
    (((hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen hC₁.isOpen_compl).preimage
      Complex.continuous_ofReal).inter isOpen_Iio) hqm.1.le
    fun x hx => show x ∈ (((↑) : ℝ → ℂ) ⁻¹' (O ∩ γ ⁻¹' C₁ᶜ)) ∩ Iio s from
      ⟨⟨hI x ⟨hx.1, by linarith [hx.2]⟩, hqC₁ x hx⟩, lt_of_le_of_lt hx.2 hqd.2.2⟩
  have hr0s : r₀ < s := (hlr₀ (right_mem_Icc.2 (by linarith))).2
  have hend' : γ q ∉ axisSet η := fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hend i) (mem_image_of_mem γ ⟨q, ⟨hqm.1, hqd.2.1⟩, rfl⟩) hi
  obtain ⟨u, v, cl, cu, huq, hqv, hlu, hvr, hN, hclc, hcuc, hclN, hcuN, hclC, hcuC, hcl, hcu,
    hstart⟩ := h.exists_start j hγ (p := -1) (q := q) (l := l₀) (b₀ := r₀)
      ⟨hl₀, by linarith⟩ ⟨by linarith, hr₀⟩ (fun x hx => (hlr₀ hx).1.1) hγ1 hC₁
      (fun x hx => (hlr₀ hx).1.2) (by
        rintro x (((hx | hx) | hx) | hx)
        · exact .inl (.inl (.inl (.inl hx)))
        · exact .inl (.inl (.inl (.inr hx)))
        · exact .inl (.inr (P.range_w ▸ hx))
        · exact .inr hx)
      (N := (axisSet η)ᶜ ∩ {γ (-1 : ℝ)}ᶜ) (hηc.isClosed.isOpen_compl.inter isOpen_compl_singleton)
      ⟨hend', fun hq1 => hqm.1.ne' (Complex.ofReal_injective
        (hγ.injOn (hI q ⟨hqm.1.le, by linarith⟩) (hI (-1) (by norm_num)) hq1))⟩
  have hu1 : -1 < u := by
    by_contra hu
    exact (hN (mem_axisImage (show (-1 : ℝ) ∈ Icc u v from ⟨not_lt.1 hu, by linarith⟩))).2 rfl
  have hv1 : v < 1 := by linarith
  obtain ⟨l₂, hl₂, r₂, hr₂, hlr₂⟩ := exists_Icc_subset_of_isOpen
    ((((hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen
      (hC₁.union hcuc).isOpen_compl).preimage Complex.continuous_ofReal).inter isOpen_Ioo)) hu1.le
    fun x hx => show x ∈ (((↑) : ℝ → ℂ) ⁻¹' (O ∩ γ ⁻¹' (C₁ ∪ cu)ᶜ)) ∩ Ioo l₀ q from by
      have hx' := hlr₀ ⟨hl₀.le.trans hx.1, by linarith [hx.2]⟩
      exact ⟨⟨hx'.1.1, not_or.2 ⟨hx'.1.2, fun hm => not_lt.2 hx.2 (hcu x hx'.1.1 hm).1⟩⟩,
        by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨g, θ, hg, hgC, -, hθp, hθfix, hgγ, hgI⟩ := exists_axisSlide h.isSide h.isEmbedding
    h.contMDiff h.injective_mfderiv h.range_eq hγ (n := 1) (l := l₂) (r := r₂) (by linarith)
    (fun x hx => (hlr₂ hx).1.1) (hC₁.union hcuc) (fun x hx => (hlr₂ hx).1.2)
    (p := fun _ => u) (q := fun _ => -1) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (fun _ => ⟨by linarith, hr₂⟩) fun _ => ⟨hl₂, by linarith⟩
  have hr₂q : r₂ < q := (hlr₂ (right_mem_Icc.2 (by linarith))).2.2
  have hfixhigh : ∀ x : ℝ, q ≤ x → (x : ℂ) ∈ O → g (γ x) = γ x := fun x hx hxO => by
    rw [hgγ x hxO, hθfix x fun hh => by linarith [hh.2]]
  have hvI : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hv1.le⟩
  have hstart' : R q v := by
    refine (hstart.push hg).mono ?_ ?_ ?_ ?_
    · rw [Fin.comp_snoc, hfixhigh q le_rfl (hI q ⟨hqm.1.le, by linarith⟩)]
      exact congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _)
        (funext fun i => hgC _ (Or.inl (Or.inl (Or.inr (mem_range_self i)))))
    · rw [Fin.comp_snoc, hgγ u (hI u ⟨hu1.le, by linarith⟩), hθp 0, hγ1]
      refine congrArg (Fin.snoc (α := fun _ => P.D.Surface) · _) (funext fun i => ?_)
      rcases eq_or_ne i j with rfl | hi
      · simp [hfixhigh v hqv.le (hI v hvI)]
      · rw [comp_apply, update_of_ne hi]
        exact hgC _ (Or.inl (Or.inr ⟨mem_range_self i, fun hm => hi (h.z_injective hm)⟩))
    · rw [image_compl_eq (f := g) g.bijective, image_union, (image_congr fun x hx => hgC x
        (.inl (.inl (.inl (.inl (.inl hx)))))).trans (image_id' lo)]
      rintro x hx (hm | ⟨y, hy, rfl⟩)
      · rcases hx with (hx | hx) | hx
        · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
          exact disjoint_left.1 (hξ.avoids i) hx hm
        all_goals
          obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
          exact hlo' y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hm
      · rcases hx with (hx | hx) | hx
        · have hx' : g y ∈ C₁ := .inl (.inl (.inr hx))
          exact disjoint_left.1 hclC hy (g.injective (hgC _ (Or.inl hx')) ▸ hx')
        · have h1 : g '' axisImage γ u q = axisImage γ (-1) q := by
            rw [hgI u q huq.le fun x hx => hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              hθfix q (fun hh => by linarith [hh.2]), hθp 0]
          rw [← h1] at hx
          obtain ⟨_, ⟨_, ⟨x, hx', rfl⟩, rfl⟩, hxy⟩ := hx
          exact (hcl x (hI x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
            (g.injective hxy ▸ hy)).2 hx'
        · obtain ⟨_, ⟨x, hx', rfl⟩, hxy⟩ := hx
          have hxO := hI x ⟨hvI.1.trans hx'.1, hx'.2⟩
          have hyx : y = γ x :=
            g.injective (hxy.symm.trans (hfixhigh x (hqv.le.trans hx'.1) hxO).symm)
          exact not_lt.2 hx'.1 (hcl x hxO (hyx ▸ hy)).1
    · rw [image_compl_eq (f := g) g.bijective, (image_congr fun x hx => hgC x
        (hx.imp (fun hx => .inl (.inl (.inl (.inr hx)))) id)).trans (image_id' _)]
      rintro x hx (hm | hm)
      · rcases hx with hx | hx
        · exact disjoint_left.1 hηup hx hm
        · obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
          exact (hlr₀ ⟨by linarith [hy.1], hy.2.trans hvr.le⟩).1.2 (.inl (.inl (.inl (.inr hm))))
      · rcases hx with hx | hx
        · exact (hcuN hm).1 hx
        · obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
          exact (hcu y (hI y ⟨by linarith [hy.1], hy.2.trans hvI.2⟩) hm).2 hy
  -- the way to the segment
  refine rel_of_moves (R := R) (hpre hηc.isClosed) (hpre hup)
    (disjoint_left.2 fun x hx hy => disjoint_left.1 hηup hx.2 hy.2) hmove (u := q) hqm.1
    hqv hv1 ?_ hs hst ht ?_ hstart'
  · exact disjoint_left.2 fun x hx hm =>
      (hN (mem_axisImage (show x ∈ Icc u v from ⟨huq.le.trans hx.1, hx.2⟩))).1 hm.2
  · refine disjoint_left.2 fun x hx hm => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm.2
    exact disjoint_left.1 (hoff i) (mem_image_of_mem γ (mem_image_of_mem _ hx)) hi

end FloerAnalysis.Link.LinkPointed.IsPlacedFor

end
