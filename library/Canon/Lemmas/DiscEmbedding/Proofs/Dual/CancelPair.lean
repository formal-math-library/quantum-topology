/-
Cancelling two intersections of two families of surfaces along an immersed Whitney disc.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.ImmersedWhitney
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.WhitneyPosition

/-!
# Cancelling a pair of intersections

Two families of immersed surfaces `f a` and `g b` meet in the two corners of an immersed Whitney
disc in general position to them. Finger moves first clear the inside of the disc: the first
family is pushed off across the bottom edge, which makes intersections only within that family,
and the second across the top edge. The Whitney move along the disc then removes the two corners.
All of it is a chain of implants in each member inside the given open set of its domain, and at
the other intersections of the two families neither is changed.

## Main results

* `DiscEmbedding.exists_cancelPair`: the cancellation.
-/

open Set Function Filter Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X]
  [LocallyCompactSpace X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {J' : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [T2Space Y]
  [LocallyCompactSpace Y]
  {q : ℂ × ℂ → M} {N : Set (ℂ × ℂ)}

omit [T2Space M] [TopologicalSpace M] in
/-- A point of the disc is over an interior point or over the edge. -/
theorem exists_of_mem_image_plate {p : M} (hp : p ∈ q '' whitneyPlate) :
    ∃ w, p = q (w, 0) ∧ (w ∈ interior whitneyDisc ∨ w ∈ bottomEdge ∪ topEdge) := by
  obtain ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := hp
  obtain rfl : z = 0 := hz
  refine ⟨w, rfl, ?_⟩
  by_cases h : w ∈ bottomEdge ∪ topEdge
  exacts [Or.inr h, Or.inl (mem_interior_whitneyDisc hw (fun hb => h (Or.inl hb))
    fun ht => h (Or.inr ht))]

/-- A point over the interior of the disc is isolated over the disc when there are finitely many
of them. -/
theorem IsWhitneyPosition.eventually_eq_of_finite {F G : Set M}
    (h : IsWhitneyPosition I q N F G) {Z : Type*} [TopologicalSpace Z] [T1Space Z] {f : Z → M}
    {s : Set Z} {x : Z} (hs : s ∈ 𝓝 x) (hf : ContinuousAt f x)
    (hfin : {y | y ∈ s ∧ f y ∈ (fun w => q (w, 0)) '' interior whitneyDisc}.Finite)
    (hx : f x ∈ (fun w => q (w, 0)) '' interior whitneyDisc)
    (hFG : f x ∈ F ∪ G) : ∀ᶠ y in 𝓝 x, f y ∈ q '' whitneyPlate → y = x := by
  obtain ⟨w₀, hw₀, hxw⟩ := hx
  set S := {y | y ∈ s ∧ f y ∈ (fun w => q (w, 0)) '' interior whitneyDisc} \ {x}
  have hSc : IsClosed S := (hfin.sdiff).isClosed
  have hcomp : IsCompact (bottomEdge ∪ topEdge) :=
    (isCompact_whitneyDisc.inter_right (isClosed_eq Complex.continuous_im continuous_const)).union
      (isCompact_whitneyDisc.inter_right
        (isClosed_eq Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2))))
  have hedge : IsCompact ((fun w => q (w, 0)) '' (bottomEdge ∪ topEdge)) :=
    hcomp.image_of_continuousOn fun w hw =>
      (ContinuousAt.comp (g := q) (f := fun u : ℂ => ((u, 0) : ℂ × ℂ))
        (h.isLocalDiffeomorphAt ((w, 0) : ℂ × ℂ)
          (h.plate_subset ⟨hw.elim And.left And.left, rfl⟩)).contMDiffAt.continuousAt
        (by fun_prop)).continuousWithinAt
  have hout : f x ∉ (fun w => q (w, 0)) '' (bottomEdge ∪ topEdge) := by
    rintro ⟨w, hw, hwx⟩
    have heq := h.single w₀ hw₀ ((show q (w₀, 0) = f x from hxw) ▸ hFG) (w, 0) ⟨hw.elim And.left And.left, rfl⟩
      (hwx.trans hxw.symm)
    exact notMem_interior_of_mem_edge hw ((Prod.mk.inj heq).1 ▸ hw₀)
  filter_upwards [hs, hSc.isOpen_compl.mem_nhds (fun hxS : x ∈ S => hxS.2 rfl),
    hf.preimage_mem_nhds (hedge.isClosed.isOpen_compl.mem_nhds hout)] with y hy hyS hye hyZ
  obtain ⟨w, hyw, hw | hw⟩ := exists_of_mem_image_plate hyZ
  · by_contra hne
    exact hyS ⟨⟨hy, w, hw, hyw.symm⟩, hne⟩
  · exact absurd ⟨w, hw, hyw.symm⟩ hye

variable {α β : Type*} [Finite α] [Finite β] {sX OX : Set X} {sY OY : Set Y}

/-- **Cancelling a pair of intersections** of two families along an immersed Whitney disc. -/
theorem exists_cancelPair (hsX : UniqueMDiffOn J sX) (hsY : UniqueMDiffOn J' sY)
    (hcX : IsCompact sX) (hcY : IsCompact sY) (hOX : IsOpen OX) (hOXs : OX ⊆ sX)
    (hOY : IsOpen OY) (hOYs : OY ⊆ sY) {f : α → X → M} {g : β → Y → M}
    (hf : ∀ a, ContMDiffOn J I ∞ (f a) sX)
    (hfi : ∀ a, ∀ x ∈ sX, Injective (mfderivWithin J I (f a) sX x))
    (hg : ∀ b, ContMDiffOn J' I ∞ (g b) sY)
    (hgi : ∀ b, ∀ y ∈ sY, Injective (mfderivWithin J' I (g b) sY y))
    (h : IsWhitneyPosition I q N (⋃ a, f a '' sX) (⋃ b, g b '' sY))
    (hfstray : ∀ a,
      {x | x ∈ sX ∧ f a x ∈ (fun w => q (w, 0)) '' interior whitneyDisc}.Finite ∧
      {x | x ∈ sX ∧ f a x ∈ (fun w => q (w, 0)) '' interior whitneyDisc} ⊆ OX)
    (hgstray : ∀ b,
      {y | y ∈ sY ∧ g b y ∈ (fun w => q (w, 0)) '' interior whitneyDisc}.Finite ∧
      {y | y ∈ sY ∧ g b y ∈ (fun w => q (w, 0)) '' interior whitneyDisc} ⊆ OY)
    {b₀ : β} {U : Set Y} {ι : Y → ℂ × ℂ} (hι : IsLiftOn q N (g b₀) U ι) (hUO : U ⊆ OY)
    (hsheet : ∀ y ∈ U, ι y ∈ sheet') (hA : IsCompact {y | y ∈ U ∧ ι y ∈ whitneyPlate})
    (hbranch : ∀ b, ∀ y ∈ sY, g b y ∈ (fun w => q (w, 0)) '' topEdge →
      b = b₀ ∧ y ∈ U ∧ ι y ∈ whitneyPlate) :
    ∃ (f' : α → X → M) (g' : β → Y → M),
      (∀ a, IsImplantChain (ℂ × ℂ) I OX (f a) (f' a)) ∧
      (∀ b, IsImplantChain (ℂ × ℂ) I OY (g b) (g' b)) ∧
      ∀ a, ∀ x ∈ sX, ∀ b, ∀ y ∈ sY,
        (f' a x = g' b y ↔ f a x = g b y ∧ f a x ∉ q '' (sheet ∩ sheet')) ∧
        (f' a x = g' b y → f' a =ᶠ[𝓝 x] f a ∧ g' b =ᶠ[𝓝 y] g b) := by
  classical
  have hZ : IsCompact whitneyPlate := isCompact_whitneyDisc.prod isCompact_singleton
  have hG : IsClosed (⋃ b, g b '' sY) :=
    isClosed_iUnion_of_finite fun b => (hcY.image_of_continuousOn (hg b).continuousOn).isClosed
  -- the first family leaves the inside of the disc
  have hstepF : ∀ a, ∃ k, IsImplantChain (ℂ × ℂ) I OX (f a) k ∧
      (∀ x, k x ∈ (⋃ b, g b '' sY) ∪ q '' whitneyPlate →
        ¬(x ∈ sX ∧ f a x ∈ (fun w => q (w, 0)) '' interior whitneyDisc) ∧ k =ᶠ[𝓝 x] f a) ∧
      ∀ x, f a x ∈ (⋃ b, g b '' sY) ∨ (f a x ∈ q '' whitneyPlate ∧
        ¬(x ∈ sX ∧ f a x ∈ (fun w => q (w, 0)) '' interior whitneyDisc)) →
        k =ᶠ[𝓝 x] f a := by
    intro a
    have hmemF : ∀ x ∈ sX, f a x ∈ ⋃ a, f a '' sX := fun x hx => mem_iUnion.2 ⟨a, x, hx, rfl⟩
    refine exists_isImplantChain_clean h.isOpen h.isLocalDiffeomorphAt hZ h.plate_subset
      (fun d hd => hd.2) hG hOX hOXs hsX (hf a) (hfi a) (hfstray a).1 (hfstray a).2 ?_ ?_
    · rintro x ⟨hx, w, hw, hwx⟩
      obtain ⟨v, hv⟩ := h.exists_fingerPath_bottom hG hw
        ((show q (w, 0) = f a x from hwx) ▸ hmemF x hx)
      exact ⟨w, v, hwx.symm, hv⟩
    · rintro x ⟨hx, hxd⟩
      have hnhds := mem_of_superset (hOX.mem_nhds ((hfstray a).2 ⟨hx, hxd⟩)) hOXs
      exact h.eventually_eq_of_finite hnhds ((hf a).continuousOn.continuousAt hnhds)
        (hfstray a).1 hxd (Or.inl (hmemF x hx))
  choose f₁ hf₁ hkeepF hweakF using hstepF
  have hf₁c : ∀ a, ContMDiffOn J I ∞ (f₁ a) sX := fun a =>
    ((hf₁ a).isRegularHomotopicOn hsX (hf a) (hfi a)).contMDiffOn
  set F₁ := ⋃ a, f₁ a '' sX with hF₁def
  have hF₁ : IsClosed F₁ := isClosed_iUnion_of_finite fun a =>
    (hcX.image_of_continuousOn (hf₁c a).continuousOn).isClosed
  have honly : ∀ u ∈ whitneyDisc, q (u, 0) ∈ F₁ → u ∈ bottomEdge := by
    intro u hu hF
    obtain ⟨a, x, hx, hxu⟩ := mem_iUnion.1 hF
    obtain ⟨hnB, heq⟩ := hkeepF a x (Or.inr ⟨(u, 0), ⟨hu, rfl⟩, hxu.symm⟩)
    rw [heq.self_of_nhds] at hxu
    by_contra hb
    by_cases ht : u ∈ topEdge
    · exact hb (h.top_corner u ht (hxu ▸ mem_iUnion.2 ⟨a, x, hx, rfl⟩))
    · exact hnB ⟨hx, u, mem_interior_whitneyDisc hu hb ht, hxu.symm⟩
  -- the second family leaves the inside of the disc
  have hstepG : ∀ b, ∃ k, IsImplantChain (ℂ × ℂ) I OY (g b) k ∧
      (∀ y, k y ∈ F₁ ∪ q '' whitneyPlate →
        ¬(y ∈ sY ∧ g b y ∈ (fun w => q (w, 0)) '' interior whitneyDisc) ∧ k =ᶠ[𝓝 y] g b) ∧
      ∀ y, g b y ∈ F₁ ∨ (g b y ∈ q '' whitneyPlate ∧
        ¬(y ∈ sY ∧ g b y ∈ (fun w => q (w, 0)) '' interior whitneyDisc)) →
        k =ᶠ[𝓝 y] g b := by
    intro b
    have hmemG : ∀ y ∈ sY, g b y ∈ ⋃ b, g b '' sY := fun y hy => mem_iUnion.2 ⟨b, y, hy, rfl⟩
    refine exists_isImplantChain_clean h.isOpen h.isLocalDiffeomorphAt hZ h.plate_subset
      (fun d hd => hd.2) hF₁ hOY hOYs hsY (hg b) (hgi b) (hgstray b).1 (hgstray b).2 ?_ ?_
    · rintro y ⟨hy, w, hw, hwy⟩
      obtain ⟨v, hv⟩ := exists_fingerPath_top h hF₁ honly hw
        ((show q (w, 0) = g b y from hwy) ▸ hmemG y hy)
      exact ⟨w, v, hwy.symm, hv⟩
    · rintro y ⟨hy, hyd⟩
      have hnhds := mem_of_superset (hOY.mem_nhds ((hgstray b).2 ⟨hy, hyd⟩)) hOYs
      exact h.eventually_eq_of_finite hnhds ((hg b).continuousOn.continuousAt hnhds)
        (hgstray b).1 hyd (Or.inr (hmemG y hy))
  choose g₁ hg₁ hkeepG hweakG using hstepG
  -- the neighbourhood in which the first family is the first sheet
  set OW := interior {p | q p ∈ F₁ → p ∈ sheet} ∩ N with hOWdef
  have hOW : whitneyPlate ⊆ OW := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    obtain rfl : z = 0 := hz
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, h.plate_subset ⟨hu, rfl⟩⟩
    have hall : ∀ a, ∀ᶠ p in 𝓝 ((u, 0) : ℂ × ℂ),
        ∀ x ∈ sX, x ∈ sX → q p = f₁ a x → p ∈ sheet := by
      intro a
      refine hcX.eventually_forall_of_forall_eventually fun x hx => ?_
      have hq : ContinuousAt q (u, 0) :=
        (h.isLocalDiffeomorphAt _ (h.plate_subset ⟨hu, rfl⟩)).contMDiffAt.continuousAt
      have hc : ∀ᶠ z in 𝓝[univ ×ˢ sX] (((u, 0) : ℂ × ℂ), x),
          q z.1 = f₁ a z.2 → z.1 ∈ sheet := by
        by_cases heq : q (u, 0) = f₁ a x
        · have hbot := honly u hu (mem_iUnion.2 ⟨a, x, hx, heq.symm⟩)
          have hnear := (hkeepF a x (Or.inr ⟨(u, 0), ⟨hu, rfl⟩, heq⟩)).2
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (continuousAt_fst.eventually (h.bottom_sheet u hbot)),
            eventually_nhdsWithin_of_eventually_nhds
              ((continuous_snd.continuousAt (x := (((u, 0) : ℂ × ℂ), x))).eventually hnear),
            self_mem_nhdsWithin] with z h1 h2 hzs h3
          exact h1 (mem_iUnion.2 ⟨a, z.2, hzs.2, (h3.trans h2).symm⟩)
        · have hcont : ContinuousWithinAt (fun z : (ℂ × ℂ) × X => (q z.1, f₁ a z.2))
              (univ ×ˢ sX) (((u, 0) : ℂ × ℂ), x) :=
            (ContinuousAt.comp (f := fun z : (ℂ × ℂ) × X => z.1) (x := (((u, 0) : ℂ × ℂ), x)) hq
              continuousAt_fst).continuousWithinAt.prodMk
            (ContinuousWithinAt.comp (f := fun z : (ℂ × ℂ) × X => z.2)
              (x := (((u, 0) : ℂ × ℂ), x)) ((hf₁c a).continuousOn x hx)
              continuous_snd.continuousWithinAt fun z hz => hz.2)
          filter_upwards [hcont.preimage_mem_nhdsWithin
            (isClosed_diagonal.isOpen_compl.mem_nhds (x := (q (u, 0), f₁ a x)) heq)]
            with z hz hzq
          exact absurd hzq hz
      rw [eventually_nhdsWithin_iff] at hc
      exact hc.mono fun z hz hzs => hz ⟨mem_univ _, hzs⟩
    filter_upwards [eventually_all.2 hall] with p hp hpF
    obtain ⟨a, x, hx, hxp⟩ := mem_iUnion.1 hpF
    exact hp a x hx hx hxp.symm
  -- the lift of the branch at the top edge
  set A := {y | y ∈ U ∧ ι y ∈ whitneyPlate} with hAdef
  have htop : ∀ y ∈ A, g₁ b₀ =ᶠ[𝓝 y] g b₀ := by
    rintro y ⟨hyU, hyP⟩
    refine hweakG b₀ y (Or.inr ⟨⟨ι y, hyP, hι.apply_eq y hyU⟩, ?_⟩)
    rintro ⟨-, w, hw, hwy⟩
    have hs := hsheet y hyU
    have hedge : (ι y).1 ∈ topEdge := ⟨hyP.1, hs.1⟩
    have hwy' : q (w, 0) = q ((ι y).1, 0) := by
      rw [show ((ι y).1, (0 : ℂ)) = ι y from Prod.ext rfl (hyP.2).symm, hι.apply_eq y hyU]
      exact hwy
    have := h.edge_single _ (Or.inr hedge) (w, 0) ⟨interior_subset hw, rfl⟩ hwy'
    exact notMem_interior_of_mem_edge (Or.inr hedge) ((Prod.mk.inj this).1 ▸ hw)
  set U₁ := (U ∩ interior {y | g₁ b₀ y = g b₀ y}) ∩ ι ⁻¹' OW with hU₁def
  have hU₁ : IsLiftOn q OW (g₁ b₀) U₁ ι :=
    ⟨(hι.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hι.isOpen.inter isOpen_interior) (isOpen_interior.inter h.isOpen),
      hι.continuousOn.mono fun y hy => hy.1.1, fun y hy => hy.2,
      fun y hy => (hι.apply_eq y hy.1.1).trans (interior_subset hy.1.2).symm⟩
  have hAU₁ : A ⊆ U₁ := fun y hy =>
    ⟨⟨hy.1, mem_interior_iff_mem_nhds.2 (htop y hy)⟩, hOW hy.2⟩
  have hA₁ : {y | y ∈ U₁ ∧ ι y ∈ whitneyDisc ×ˢ ({0} : Set ℂ)} = A :=
    Subset.antisymm (fun y hy => ⟨hy.1.1.1, hy.2⟩) fun y hy => ⟨hAU₁ hy, hy.2⟩
  obtain ⟨C, Θ, U', K, -, hCO, hΘ, h0, hadd, hfix, hι', hK, hKU, hU'U, hAU', hfixE, -, hmiss⟩ :=
    exists_immersedWhitneyMove (isOpen_interior.inter h.isOpen) hOW
      (F := F₁) (fun p hp => interior_subset hp.1) hU₁ (fun y hy => hsheet y hy.1.1)
      (hA₁ ▸ hA)
  set k := domainImplant (g₁ b₀) q U' ι (Θ 1) with hkdef
  have hk : IsImplantStep (ℂ × ℂ) I OY (g₁ b₀) k :=
    ⟨q, _, C, Θ, U', K, ι, isOpen_interior.inter h.isOpen,
      fun p hp => h.isLocalDiffeomorphAt p hp.2, hCO, hΘ, h0, hadd, hfix, hι', hK, hKU,
      fun y hy => hUO (hU'U hy).1.1, hfixE, hkdef⟩
  have hfixU : ∀ t, ∀ y ∈ U', y ∉ K → Θ t (ι y) = ι y := fun t y hy hyK =>
    (hfixE y hy hyK).self_of_nhds t
  refine ⟨f₁, update g₁ b₀ k, hf₁, fun b => ?_, fun a x hx b y hy => ?_⟩
  · by_cases hb : b = b₀
    · subst hb
      rw [update_self]
      exact (hg₁ b).tail hk
    · simpa [hb] using hg₁ b
  -- the points over both families
  have hpair : f₁ a x = update g₁ b₀ k b y →
      f₁ a x = g₁ b y ∧ update g₁ b₀ k b =ᶠ[𝓝 y] g₁ b := by
    intro hxy
    by_cases hb : b = b₀
    · subst hb
      rw [update_self] at hxy ⊢
      have hyU : y ∉ U' := fun hyU => by
        refine hmiss y hyU (mem_iUnion.2 ⟨a, x, hx, ?_⟩)
        rw [hxy, hkdef, domainImplant_of_mem _ hyU]
      have heq : k =ᶠ[𝓝 y] g₁ b :=
        mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds fun hyK => hyU (hKU hyK))
          fun z hz => hι'.domainImplant_eq (hfixU 1) hz
      exact ⟨hxy.trans heq.self_of_nhds, heq⟩
    · rw [update_of_ne hb] at hxy ⊢
      exact ⟨hxy, .rfl⟩
  have hback : f₁ a x = update g₁ b₀ k b y →
      f₁ a =ᶠ[𝓝 x] f a ∧ update g₁ b₀ k b =ᶠ[𝓝 y] g b := by
    intro hxy
    obtain ⟨h1, h2⟩ := hpair hxy
    have hgy := (hkeepG b y (Or.inl (mem_iUnion.2 ⟨a, x, hx, h1⟩))).2
    refine ⟨(hkeepF a x (Or.inl (mem_iUnion.2 ⟨b, y, hy, ?_⟩))).2, h2.trans hgy⟩
    rw [h1, hgy.self_of_nhds]
  have hcorner : ∀ p ∈ sheet ∩ sheet', ∃ u, p = ((u, 0) : ℂ × ℂ) ∧ u ∈ bottomEdge ∧ u ∈ topEdge := by
    intro p hp
    rw [sheet_inter_sheet'] at hp
    rcases hp with rfl | rfl
    · exact ⟨-1, rfl, ⟨⟨by simp, by simp⟩, by simp⟩, ⟨⟨by simp, by simp⟩, by simp⟩⟩
    · exact ⟨1, rfl, ⟨⟨by simp, by simp⟩, by simp⟩, ⟨⟨by simp, by simp⟩, by simp⟩⟩
  refine ⟨⟨fun hxy => ⟨?_, ?_⟩, fun ⟨hxy, hnc⟩ => ?_⟩, hback⟩
  · obtain ⟨h1, h2⟩ := hback hxy
    rw [← h1.self_of_nhds, hxy, h2.self_of_nhds]
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨h1, h2⟩ := hback hxy
    obtain ⟨u, rfl, -, ht⟩ := hcorner p hp
    have hgy : g b y = q (u, 0) := by
      rw [← h2.self_of_nhds, ← hxy, h1.self_of_nhds, hpx]
    obtain ⟨rfl, hyU, hyP⟩ := hbranch b y hy ⟨u, ht, hgy.symm⟩
    rw [update_self] at hxy
    refine hmiss y (hAU' ⟨hAU₁ ⟨hyU, hyP⟩, hyP⟩) (mem_iUnion.2 ⟨a, x, hx, ?_⟩)
    rw [hxy, hkdef, domainImplant_of_mem _ (hAU' ⟨hAU₁ ⟨hyU, hyP⟩, hyP⟩)]
  · have hf1 : f₁ a x = f a x :=
      (hweakF a x (Or.inl (mem_iUnion.2 ⟨b, y, hy, hxy.symm⟩))).self_of_nhds
    have hg1 : g₁ b y = g b y :=
      (hweakG b y (Or.inl (mem_iUnion.2 ⟨a, x, hx, hf1.trans hxy⟩))).self_of_nhds
    by_cases hb : b = b₀
    · subst hb
      rw [update_self]
      have hyK : y ∉ K := fun hyK => by
        have hyU₁ := hU'U (hKU hyK)
        have hp : ι y ∈ OW := hyU₁.2
        have hq : q (ι y) = f a x := (hι.apply_eq y hyU₁.1.1).trans hxy.symm
        exact hnc ⟨ι y, ⟨interior_subset hp.1 (mem_iUnion.2 ⟨a, x, hx, hf1.trans hq.symm⟩),
          hsheet y hyU₁.1.1⟩, hq⟩
      rw [hkdef, hι'.domainImplant_eq (hfixU 1) hyK, hg1, hf1, hxy]
    · rw [update_of_ne hb, hg1, hf1, hxy]

end DiscEmbedding
