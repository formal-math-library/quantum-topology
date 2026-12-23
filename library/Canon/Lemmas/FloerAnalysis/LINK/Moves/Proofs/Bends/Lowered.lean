/-
A diagram at a bend with cleared axes is a stabilisation of one at the side.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.BendMap
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Families
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Moved
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Transfer
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Exchange
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Squeeze
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Stabilisation

/-!
# Down a bend from cleared axes

When the axes of a diagram placed at a bend of a side miss the chart and two systems of the side,
crossing families of the side made of the systems and round circles about the axes lift to the
bend.  An exchange brings the diagram to the lifts, the link is squeezed out of the chart, and the
diagram of the families is placed at the side with the lifts as its stabilisation.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.reaches_of_clearedAxes`.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon Canon.BirthModel MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3}

/-- A shadow whose homotopy stays in a set missing `O` keeps off what is sent into `O`. -/
theorem hasShadow_off {S : Type*} [TopologicalSpace S] {c : Circle → M.carrier}
    {A W O : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ}
    (h : BP.HasShadow c (A ∩ W) e avoid θ θ') (hWO : Disjoint W O) :
    BP.HasShadow c A e (avoid ∪ e ⁻¹' O) θ θ' := by
  obtain ⟨σ, G, hσ, hG, hσav, hends, hcorner, hGA, hoff⟩ := h
  refine ⟨σ, G, hσ, hG, fun s hs hm => hm.elim (hσav s hs) fun hO => ?_, hends, hcorner,
    fun p hp => (hGA p hp).1, hoff⟩
  refine disjoint_left.1 hWO ?_ hO
  rw [← (hends s hs).1]
  exact (hGA (s, 0) ⟨hs, left_mem_Icc.2 zero_le_one⟩).2

/-- The circle after the one in front. -/
theorem bendFamily_succ {X Y : Type*} {n m : ℕ} (φ : X → Y) (a : Circle → Y)
    (G : Fin n → Circle → X) (h : m = n + 1) (j : Fin n) :
    bendFamily φ a G h (Fin.cast h.symm j.succ) = φ ∘ G j := by
  subst h
  rfl

/-- A disc in the closed bend off `K` is pulled into the closed side, as is one in the
complement. -/
theorem exists_disc_pulled {K U V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
    (h : IsBendChart K U V ψ) (c : Circle → M.carrier) (hc : ∀ u, c u ∉ ψ.source) :
    ((∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure V \ K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) →
      ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U \ K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) ∧
    ((∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Vᶜ \ K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) →
      ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ \ K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) := by
  have key : ∀ {X Y : Set M.carrier} {r : M.carrier → M.carrier}, ContinuousOn r X →
      MapsTo r X Y → (∀ x ∉ ψ.source, r x = x) → (∀ x ∈ X, r x ∈ K → x ∈ K) →
      (∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ X \ K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) →
      ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Y \ K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u := by
    intro X Y r hr hmap hid hrK hF
    obtain ⟨F, hFr, hFc⟩ := hF
    refine ⟨⟨fun ζ => r (F ζ),
        hr.comp_continuous F.continuous fun ζ => (hFr (mem_range_self ζ)).1⟩,
      range_subset_iff.2 fun ζ => ⟨hmap (hFr (mem_range_self ζ)).1, fun hm =>
        (hFr (mem_range_self ζ)).2 (hrK _ (hFr (mem_range_self ζ)).1 hm)⟩, fun ζ u hu => ?_⟩
    show r (F ζ) = c u
    rw [hFc ζ u hu, hid _ (hc u)]
  obtain ⟨r, h1, h2, h3, h4⟩ := h.exists_pullDown
  obtain ⟨r', h1', h2', h3', h4'⟩ := h.exists_pullUp
  exact ⟨key h1 h2 h3 h4, key h1' h2' h3' h4'⟩

variable {r k : ℕ} {P : LinkPointed k} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}
  {V : Set M.carrier} {e : P.D.Surface → M.carrier} {A : SplittingNode M}
  {ψ : OpenPartialHomeomorph M.carrier Space}
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [Nonempty S₀]
  [CompactSpace S₀] [ConnectedSpace S₀] {e₀ : S₀ → M.carrier}

/-- **Down from cleared axes.**  A diagram placed at a bend of the side of a node, with its axes
out of the chart and off two systems of the side, reaches the side. -/
theorem LinkPointed.IsPlacedFor.reaches_of_clearedAxes
    (h : P.IsPlacedFor L comp V e) (hk : 2 ≤ k) (hcomp : Surjective comp)
    (hgen : P.D.genus = A.genus + 1)
    (hψ : IsBendChart ∅ A.middle.lowSide V ψ) (h₀ : IsFrontierSurface A.middle.lowSide e₀)
    (hS : Surface.IsOfType S₀ A.genus 0 0)
    {G H : Fin A.genus → Circle → S₀} (hG : IsSystem ∅ G) (hH : IsSystem ∅ H)
    (hGnull : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure A.middle.lowSide ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G i u))
    (hHnull : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A.middle.lowSideᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (H i u))
    {C : Set M.carrier} (hCc : IsClosed C) (hC : ψ.source ⊆ C)
    (hGC : ∀ x ∈ (⋃ i, range (G i)) ∪ ⋃ i, range (H i), e₀ x ∉ C)
    {π : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w (⋃ i, range (P.D.lower i)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ i, range (P.D.upper i)) η)
    (hax : Disjoint (e '' (axisSet ξ ∪ axisSet η)) C)
    (haxG : Disjoint (e '' axisSet ξ) (e₀ '' ⋃ i, range (G i)))
    (haxH : Disjoint (e '' axisSet η) (e₀ '' ⋃ i, range (H i))) :
    Reaches ⟨k, P, comp⟩ L A.middle.lowSide := by
  set U := A.middle.lowSide
  have hflat : IsFlatSide U := isFlatSide_lowSide A
  have h₁ : IsFrontierSurface V e := .of_isPlaced h.toIsPlaced
  obtain ⟨q, φ, a, b, hm⟩ := exists_isBendMap hflat hψ h₀ h₁
  -- the axes on the old surface
  have hout : ∀ y, e y ∉ C → y ∈ φ.target ∧ e₀ (φ.symm y) = e y := fun y hy =>
    hm.symm_apply_eq hψ h₀ h₁ fun hs => hy (hC hs)
  have hyC : ∀ y ∈ axisSet ξ ∪ axisSet η, e y ∉ C := fun y hy hyC =>
    disjoint_left.1 hax (mem_image_of_mem e hy) hyC
  set D : Set S₀ := e₀ ⁻¹' C
  have hD : IsClosed D := hCc.preimage h₀.isEmbedding.continuous
  have hqD : q ∈ D := hC (hm.center_mem hψ)
  have hDG : Disjoint D (⋃ i, range (G i)) :=
    disjoint_left.2 fun x hx hx' => hGC x (.inl hx') hx
  have hDH : Disjoint D (⋃ i, range (H i)) :=
    disjoint_left.2 fun x hx hx' => hGC x (.inr hx') hx
  have haxes : ∀ {x y : Fin k → P.D.Surface} {B : Set P.D.Surface} {ζ : Fin k → ℂ → P.D.Surface}
      {G : Set S₀}, IsAxes x y B ζ → axisSet ζ ⊆ axisSet ξ ∪ axisSet η →
      Disjoint (e '' axisSet ζ) (e₀ '' G) →
      IsAxes (φ.symm ∘ x) (φ.symm ∘ y) (G ∪ D) fun i => φ.symm ∘ ζ i := by
    intro x y B ζ G hζ hsub hd
    have hmem : ∀ i, ∀ t ∈ axisSeg, ζ i t ∈ φ.target ∧ e₀ (φ.symm (ζ i t)) = e (ζ i t) ∧
        e (ζ i t) ∉ C := fun i t ht =>
      have hy := hyC _ (hsub (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
      ⟨(hout _ hy).1, (hout _ hy).2, hy⟩
    refine ⟨fun i => ?_, fun i => congrArg φ.symm (hζ.left i),
      fun i => congrArg φ.symm (hζ.right i),
      fun i j hij => ?_, fun i => ?_⟩
    · obtain ⟨O, hO, hs⟩ := hζ.isDisc i
      exact ⟨_, hm.isDisc_symm_comp hO, fun t ht => ⟨hs ht, (hmem i t ht).1⟩⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      exact disjoint_left.1 (hζ.disjoint hij) (mem_image_of_mem _ hs)
        ⟨t, ht, φ.symm.injOn (hmem j t ht).1 (hmem i s hs).1 hst⟩
    · rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ (hx | hx)
      · exact disjoint_left.1 hd (mem_image_of_mem e (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
          ⟨_, hx, (hmem i t ht).2.1⟩
      · exact (hmem i t ht).2.2 ((hmem i t ht).2.1 ▸ hx)
  have hξ₀ := haxes hξ subset_union_left haxG
  have hη₀ : IsAxes (φ.symm ∘ P.w) ((φ.symm ∘ P.z) ∘ π) ((⋃ i, range (H i)) ∪ D)
      fun i => φ.symm ∘ η i := haxes hη subset_union_right haxH
  have hwξ : ∀ i, P.w i ∈ axisSet ξ := fun i =>
    mem_iUnion.2 ⟨i, _, ⟨1, by norm_num, by simp⟩, hξ.right i⟩
  have hzξ : ∀ i, P.z i ∈ axisSet ξ := fun i =>
    mem_iUnion.2 ⟨i, _, ⟨-1, by norm_num, by simp⟩, hξ.left i⟩
  have hw : ∀ i, P.w i ∈ φ.target ∧ e₀ (φ.symm (P.w i)) = e (P.w i) := fun i =>
    hout _ (hyC _ (.inl (hwξ i)))
  have hz : ∀ i, P.z i ∈ φ.target ∧ e₀ (φ.symm (P.z i)) = e (P.z i) := fun i =>
    hout _ (hyC _ (.inl (hzξ i)))
  -- the families of the side
  set d := A.genus + k - 1
  have hd : d + 1 = A.genus + k := by omega
  obtain ⟨γ, γ', hγ, hγ', hγx, hγD, hγ'D, hγnull, hγ'null⟩ :=
    exists_crossingFamilies hd h₀.isEmbedding
      (fun x => frontier_subset_closure (h₀.range_eq.le (mem_range_self x)))
      (fun x hx => disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hflat.isOpen)
        (h₀.range_eq.le (mem_range_self x)) hx)
      hG hH hGnull hHnull hD hDG hDH hξ₀ hη₀ ⟨0, by omega⟩
  have hqγ : q ∉ (⋃ i, range (γ i)) ∪ ⋃ i, range (γ' i) := fun hx => hx.elim
    (fun hx => disjoint_left.1 hγD (.inl hqD) hx) fun hx => disjoint_left.1 hγ'D (.inl hqD) hx
  have hwq : ∀ i, φ.symm (P.w i) ≠ q := fun i => hm.source_eq.le (φ.map_target (hw i).1)
  have hn : P.D.d = d + 1 := by
    have := P.D.d_add_one
    rw [hgen, P.k_eq] at this
    omega
  have hwinj : Injective (φ.symm ∘ P.w) := fun i j hij =>
    P.w_injective (φ.symm.injOn (hw i).1 (hw j).1 hij)
  have hcarry : (φ ∘ φ.symm ∘ P.w : Fin k → P.D.Surface) = P.w :=
    funext fun i => φ.right_inv (hw i).1
  -- the lifts
  have hA : INV.IsPointedFamily P.D.w (bendFamily φ a γ hn) :=
    isPointedFamily_of_range_eq
      (hcarry ▸ hm.isPointedFamily_left hn hγ (fun hx => hqγ (.inl hx)) hwq)
      P.w_injective P.D.w_injective P.range_w.symm
  have hB : INV.IsPointedFamily P.D.w (bendFamily φ b γ' hn) :=
    isPointedFamily_of_range_eq
      (hcarry ▸ hm.isPointedFamily_right hn hγ' (fun hx => hqγ (.inr hx)) hwq)
      P.w_injective P.D.w_injective P.range_w.symm
  have hX := hm.crosses_bendFamily hn (fun i => (hγ.isSmoothEmbedding i).contMDiff)
    (fun i => (hγ'.isSmoothEmbedding i).contMDiff) (fun hx => hqγ (.inl hx))
    (fun hx => hqγ (.inr hx)) hγx
  have hlift : ∀ {c : Circle → P.D.Surface} {F : Fin d → Circle → S₀}
      {ζ : Fin k → ℂ → P.D.Surface}, (∀ u, e (c u) ∈ ψ.source) → q ∉ ⋃ i, range (F i) →
      axisSet ζ ⊆ axisSet ξ ∪ axisSet η →
      Disjoint (D ∪ axisSet fun i => φ.symm ∘ ζ i) (⋃ i, range (F i)) →
      ∀ y ∈ axisSet ζ, y ∉ ⋃ i, range (bendFamily φ c F hn i) := by
    intro c F ζ hc hqF hsub hd y hy hm'
    rw [iUnion_bendFamily] at hm'
    rcases hm' with ⟨x, hx, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨i, t, ht, hty⟩ := mem_iUnion.1 hy
      refine disjoint_left.1 hd (.inr (mem_iUnion.2 ⟨i, t, ht, ?_⟩)) hx
      show φ.symm (ζ i t) = x
      rw [hty, φ.left_inv (hm.mem_source fun h' => hqF (h' ▸ hx))]
    · exact hyC _ (hsub hy) (hC (hc u))
  have hAξ := hlift (ζ := ξ) (hm.left_mem hψ) (fun hx => hqγ (.inl hx)) subset_union_left hγD
  have hBη := hlift (ζ := η) (hm.right_mem hψ) (fun hx => hqγ (.inr hx)) subset_union_right hγ'D
  have hoffψ : ∀ {F : Fin d → Circle → S₀} {T : Set S₀},
      Disjoint (D ∪ T) (⋃ i, range (F i)) → ∀ i u, e₀ (F i u) ∉ ψ.source := fun hd i u hs =>
    disjoint_left.1 hd (.inl (hC hs)) (mem_iUnion.2 ⟨i, u, rfl⟩)
  obtain ⟨hst, hQ⟩ := h.exists_exchange_both hA hB hX
    (fun j => by
      obtain ⟨F, hF, hFb⟩ := hm.null_left hψ hn (hoffψ hγD) (by simpa using hγnull) j
      exact ⟨F, hF.trans sdiff_subset, hFb⟩)
    (fun j => by
      obtain ⟨F, hF, hFb⟩ := hm.null_right hψ hn (hoffψ hγ'D) (by simpa using hγ'null) j
      exact ⟨F, hF.trans sdiff_subset, hFb⟩)
    (π := π) (ξ := ξ) (η := η)
    ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint, fun i => disjoint_union_right.2
      ⟨hξ.avoids i, disjoint_left.2 fun y hy => hAξ y (mem_iUnion.2 ⟨i, hy⟩)⟩⟩
    ⟨hη.isDisc, hη.left, hη.right, hη.disjoint, fun i => disjoint_union_right.2
      ⟨hη.avoids i, disjoint_left.2 fun y hy => hBη y (mem_iUnion.2 ⟨i, hy⟩)⟩⟩
  set Q := P.withFamilies hA hB hX
  -- the link squeezed out of the chart
  obtain ⟨L', hL, hQ', hL'W, hsh⟩ := hQ.exists_squeezed (P := Q) (π := π) (ξ := ξ) (η := η) hcomp
    ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint, fun i =>
      disjoint_left.2 fun y hy => hAξ y (mem_iUnion.2 ⟨i, hy⟩)⟩
    ⟨hη.isDisc, hη.left, hη.right, hη.disjoint, fun i =>
      disjoint_left.2 fun y hy => hBη y (mem_iUnion.2 ⟨i, hy⟩)⟩
    hCc.isOpen_compl (fun _ hy hyC => disjoint_left.1 hax hy hyC)
  have hψL : IsBendChart L'.carrier U V ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1,
    disjoint_left.2 fun x hx hxL => hL'W hxL (hC hx)⟩
  -- the diagram of the side
  let E : PointedDiagram :=
    { genus := A.genus
      k := k
      d := d
      d_add_one := hd
      d_pos := by omega
      Surface := S₀
      isOfType := hS
      lower := γ
      upper := γ'
      w := φ.symm ∘ P.w
      lower_isSmoothEmbedding := hγ.isSmoothEmbedding
      upper_isSmoothEmbedding := hγ'.isSmoothEmbedding
      lower_disjoint := hγ.disjoint
      upper_disjoint := hγ'.disjoint
      transverse := hγx
      w_injective := hwinj
      w_notMem := fun m hx => hx.elim (hγ.notMem m) (hγ'.notMem m)
      lower_component := hγ.component
      upper_component := hγ'.component }
  let R : LinkPointed k :=
    { D := E
      w := φ.symm ∘ P.w
      z := φ.symm ∘ P.z
      w_injective := hwinj
      range_w := rfl }
  have hpl : IsPlaced R.D L'.carrier U e₀ :=
    { isEmbedding := h₀.isEmbedding
      contMDiff := h₀.contMDiff
      injective_mfderiv := h₀.injective_mfderiv
      range_eq := h₀.range_eq
      oriented := h₀.oriented
      lower_null := fun j => (exists_disc_pulled hψL (fun u => e₀ (γ j u)) (hoffψ hγD j)).1 (by
        obtain ⟨F, hF, hFb⟩ := hQ'.lower_null (Fin.cast hn.symm j.succ)
        exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans (by
          show e (bendFamily φ a γ hn (Fin.cast hn.symm j.succ) u) = _
          rw [bendFamily_succ]
          exact (hm.fix _ (hoffψ hγD j u)).2)⟩)
      upper_null := fun j => (exists_disc_pulled hψL (fun u => e₀ (γ' j u)) (hoffψ hγ'D j)).2 (by
        obtain ⟨F, hF, hFb⟩ := hQ'.upper_null (Fin.cast hn.symm j.succ)
        exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans (by
          show e (bendFamily φ b γ' hn (Fin.cast hn.symm j.succ) u) = _
          rw [bendFamily_succ]
          exact (hm.fix _ (hoffψ hγ'D j u)).2)⟩) }
  have hav : ∀ {c : Circle → P.D.Surface} {F : Fin d → Circle → S₀} (x : P.D.Surface),
      e x ∉ ψ.source → x ∉ ⋃ i, range (bendFamily φ c F hn i) →
      φ.symm x ∉ ⋃ i, range (F i) := fun x hx hav hm' => hav (by
    rw [iUnion_bendFamily]
    exact .inl ⟨_, hm', φ.right_inv (hm.symm_apply_eq hψ h₀ h₁ hx).1⟩)
  have hWψ : Disjoint Cᶜ ψ.source := disjoint_left.2 fun x hx hs => hx (hC hs)
  obtain ⟨g, hgc, hgm, hgid, hgK⟩ := hψL.exists_pullDown
  obtain ⟨g', hgc', hgm', hgid', hgK'⟩ := hψL.exists_pullUp
  have hR : R.IsPlacedFor L' comp U e₀ := hQ'.transfer ⟨A, Relation.ReflTransGen.refl⟩ hpl
    hψL.2.2.2.2 (fun x hx => (hψ.eventually_iff hx).mono fun y hy => hy.symm)
    (f := φ.symm) (fun i => ⟨rfl, rfl⟩)
    (φ.continuousOn_symm.mono fun x hx => (hm.symm_apply_eq hψ h₀ h₁ hx).1)
    (fun x hx => (hm.symm_apply_eq hψ h₀ h₁ hx).2) hav hav hgc hgm hgid hgK hgc' hgm' hgid' hgK'
    (fun i => by
      obtain ⟨θ, θ', hlt, h0, h1, hin, hs⟩ := hsh.1 i
      exact ⟨θ, θ', hlt, h0, h1, hin, hasShadow_off hs hWψ⟩)
    (fun i => by
      obtain ⟨θ, θ', hlt, h0, h1, hin, hs⟩ := hsh.2 i
      exact ⟨θ, θ', hlt, h0, h1, hin, hasShadow_off hs hWψ⟩)
  obtain ⟨c, hc⟩ := hm.inter
  have hst' : R.IsStabilisation Q := by
    refine ⟨q, Fin.cast hn.symm 0, Fin.cast hn.symm 0, c, φ, ?_, ?_, hm.source_eq, ?_,
      hm.contMDiffOn, hm.contMDiffOn_symm, hm.orientation, ?_, ?_,
      fun i => ⟨φ.right_inv (hw i).1, φ.right_inv (hz i).1⟩⟩
    · rintro ((hx | ⟨i, hi⟩) | ⟨i, hi⟩)
      · exact hqγ hx
      · exact hwq i hi
      · exact hm.source_eq.le (φ.map_target (hz i).1) hi
    all_goals simp only [Q, bendFamily_zero]
    · exact hc
    · exact hm.target_eq
    · exact range_range_bendFamily φ a γ hn
    · exact range_range_bendFamily φ b γ' hn
  exact ⟨k, R, comp, L', e₀, hk, hst.tail (.move (.inr (.inr (.inr (.inr hst'))))), hL, hR⟩

end FloerAnalysis.Link

end
