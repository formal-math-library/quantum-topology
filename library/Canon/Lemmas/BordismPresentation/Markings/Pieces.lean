/-
The pieces of a piece of a marked surface cut along some of the curves of a marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.RelComplex

/-!
# Pieces of a piece

Let `U` be a piece of the marking `M` and `D` a family of curves of `M` containing those which
are not inside `U`.  The markings of the star of `D` agree with `M` outside `U` and contain the
curves of `D` with the same points; such a marking is determined by what it is inside the pieces
of `U` cut along `D`, and a step which moves no curve of `D` happens inside one of them.

## Main results

* `BordismPresentation.Markings.InsideEq`: two markings are equal inside a set.
* `BordismPresentation.Markings.IsCut`, `InStar`, `piecesIn`: the data above.
* `BordismPresentation.Markings.IsCut.eq_of_insideEq`: a marking of the star is determined by
  its parts.
* `BordismPresentation.Markings.IsCut.exists_piece_of_isStepIn`: a step lies in one piece.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' M'' : Marking X} {D : Set (Set S)} {U V W : Set S}

/-- Two markings have the same curves, points and seams inside a set. -/
def InsideEq (W : Set S) (M M' : Marking X) : Prop :=
  {c ∈ M.curves | c ⊆ W} = {c ∈ M'.curves | c ⊆ W} ∧ M.points ∩ W = M'.points ∩ W ∧
    seamsIn M.seams W = seamsIn M'.seams W

/-- Equality inside a set is reflexive. -/
theorem InsideEq.refl (W : Set S) (M : Marking X) : InsideEq W M M :=
  ⟨rfl, rfl, rfl⟩

/-- Equality inside a set is symmetric. -/
theorem InsideEq.symm (h : InsideEq W M M') : InsideEq W M' M :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Equality inside a set is transitive. -/
theorem InsideEq.trans (h : InsideEq W M M') (h' : InsideEq W M' M'') : InsideEq W M M'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

/-- Markings equal inside and outside a piece are equal. -/
theorem eq_of_agreeOutside_of_insideEq (h : Marking.AgreeOutside U M M') (h' : InsideEq U M M') :
    M = M' := by
  obtain ⟨-, -, hc, hp, hs⟩ := h
  obtain ⟨hc', hp', hs'⟩ := h'
  refine Marking.ext ?_ ?_ ?_
  · ext c
    have h1 := Set.ext_iff.1 hc c
    have h2 := Set.ext_iff.1 hc' c
    simp only [mem_ofPred_eq] at h1 h2
    tauto
  · rw [← inter_union_sdiff M.points U, ← inter_union_sdiff M'.points U, hp, hp']
  · rw [← union_sdiff_cancel (show seamsIn M.seams U ⊆ M.seams from fun A hA => hA.1),
      ← union_sdiff_cancel (show seamsIn M'.seams U ⊆ M'.seams from fun A hA => hA.1), hs, hs']

/-- A change inside a piece leaves a disjoint piece as it is. -/
theorem insideEq_of_agreeOutside (h : Marking.AgreeOutside V M M') (hM : M.IsAdapted W)
    (hM' : M'.IsAdapted W) (hd : Disjoint V W) : InsideEq W M M' := by
  obtain ⟨hV, hV', hc, hp, hs⟩ := h
  have hcW : ∀ N : Marking X, ∀ c ∈ N.curves, c ⊆ W → ¬ c ⊆ V := fun N c hc hW hV => by
    obtain ⟨p, hp⟩ := curve_nonempty N hc
    exact disjoint_left.1 hd (hV hp) (hW hp)
  have hsW : ∀ N : Marking X, N.IsAdapted W → N.IsAdapted V → ∀ A ∈ seamsIn N.seams W,
      A ∉ seamsIn N.seams V := fun N hW hV A hA hA' => by
    obtain ⟨P, hP, hPW, hAP⟩ := (mem_seamsIn_iff_exists_isPants hW).1 hA
    obtain ⟨Q, hQ, hQV, hAQ⟩ := (mem_seamsIn_iff_exists_isPants hV).1 hA'
    obtain ⟨R, -, hu⟩ := existsUnique_pants_of_seam N hA.1
    have he : P = Q := (hu P ⟨hP, hAP.2⟩).trans (hu Q ⟨hQ, hAQ.2⟩).symm
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
    exact disjoint_left.1 hd (hQV (he ▸ hy)) (hPW hy)
  refine ⟨?_, ?_, ?_⟩
  · ext c
    exact ⟨fun h => ⟨((Set.ext_iff.1 hc c).1 ⟨h.1, hcW M c h.1 h.2⟩).1, h.2⟩,
      fun h => ⟨((Set.ext_iff.1 hc c).2 ⟨h.1, hcW M' c h.1 h.2⟩).1, h.2⟩⟩
  · ext x
    exact ⟨fun h => ⟨((Set.ext_iff.1 hp x).1 ⟨h.1, disjoint_right.1 hd h.2⟩).1, h.2⟩,
      fun h => ⟨((Set.ext_iff.1 hp x).2 ⟨h.1, disjoint_right.1 hd h.2⟩).1, h.2⟩⟩
  · ext A
    exact ⟨fun h => ⟨((Set.ext_iff.1 hs A).1 ⟨h.1, hsW M hM hV A h⟩).1, h.2⟩,
      fun h => ⟨((Set.ext_iff.1 hs A).2 ⟨h.1, hsW M' hM' hV' A h⟩).1, h.2⟩⟩

/-- The curves in `D` cut the piece `U` of `M`: they are curves of `M` and contain those which
are not inside `U`. -/
structure IsCut (M : Marking X) (U : Set S) (D : Set (Set S)) : Prop where
  /-- The piece is adapted. -/
  adapted : M.IsAdapted U
  /-- The curves outside are cut. -/
  outer_subset : outer M U ⊆ D
  /-- The cut is along curves of the marking. -/
  subset_curves : D ⊆ M.curves

/-- The markings which agree with `M` outside `U` and contain the curves of `D` with their
points. -/
def InStar (M : Marking X) (U : Set S) (D : Set (Set S)) (N : Marking X) : Prop :=
  Marking.AgreeOutside U M N ∧ D ⊆ N.curves ∧ ∀ c ∈ D, c ∩ M.points = c ∩ N.points

/-- The pieces of `U` cut along `D`. -/
def piecesIn (I : ModelWithCorners ℝ E H) (U : Set S) (D : Set (Set S)) : Set (Set S) :=
  {W | IsCutComponent I D W ∧ W ⊆ U}

namespace IsCut

variable {N N' : Marking X}

/-- The marking itself is in the star. -/
theorem inStar_self (hC : IsCut M U D) : InStar M U D M :=
  ⟨⟨hC.adapted, hC.adapted, rfl, rfl, rfl⟩, hC.subset_curves, fun _ _ => rfl⟩

/-- Two markings of the star may be spliced along every piece. -/
theorem compatible (hN : InStar M U D N) (hN' : InStar M U D N') (hW : W ∈ piecesIn I U D) :
    Compatible D W N N' where
  cut := hW.1
  left := hN.2.1
  right := hN'.2.1
  points_eq c hc := (hN.2.2 c hc).symm.trans (hN'.2.2 c hc)

/-- A piece is adapted to every marking of the star. -/
theorem isAdapted_piece (hN : InStar M U D N) (hW : W ∈ piecesIn I U D) : N.IsAdapted W :=
  ⟨D, hN.2.1, hW.1⟩

omit [IsManifold I ∞ S] in
/-- The curves of the cut are not inside the pieces, and miss them. -/
theorem disjoint_piece {c : Set S} (hc : c ∈ D) (hW : W ∈ piecesIn I U D) : Disjoint c W :=
  disjoint_right.2 fun _ hxW hxc => (mem_region.1 (subset_region hW.1 hxW)).2 c hc hxc

omit [IsManifold I ∞ S] in
/-- Two pieces are equal or disjoint. -/
theorem piece_eq_or_disjoint {W' : Set S} (hW : W ∈ piecesIn I U D) (hW' : W' ∈ piecesIn I U D) :
    W' = W ∨ Disjoint W' W :=
  eq_or_disjoint hW.1 hW'.1

/-- Through every point of `U` off the cut passes a piece. -/
theorem exists_piece_mem (hC : IsCut M U D) {x : S} (hx : x ∈ U) (hxD : x ∈ region I D) :
    ∃ W ∈ piecesIn I U D, x ∈ W := by
  refine ⟨_, ⟨⟨x, hxD, rfl⟩, ?_⟩, mem_connectedComponentIn hxD⟩
  exact subset_of_isPreconnected (isCutComponent_outer hC.adapted)
    isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (region_anti hC.outer_subset))
    ⟨x, mem_connectedComponentIn hxD, hx⟩

/-- A preconnected part of `U` off the cut lies in one piece. -/
theorem exists_piece_superset (hC : IsCut M U D) {s : Set S} (hs : IsConnected s) (hsU : s ⊆ U)
    (hsD : s ⊆ region I D) : ∃ W ∈ piecesIn I U D, s ⊆ W := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨W, hW, hxW⟩ := hC.exists_piece_mem (hsU hx) (hsD hx)
  exact ⟨W, hW, subset_of_isPreconnected hW.1 hs.isPreconnected hsD ⟨x, hx, hxW⟩⟩

/-- A curve inside `U` which is not cut lies in a piece. -/
theorem exists_piece_curve (hC : IsCut M U D) (hN : InStar M U D N) {c : Set S}
    (hc : c ∈ N.curves) (hcU : c ⊆ U) (hcD : c ∉ D) : ∃ W ∈ piecesIn I U D, c ⊆ W :=
  hC.exists_piece_superset (N.isSimpleClosedCurve c hc).isConnected hcU fun _ hx =>
    mem_region.2 ⟨disjoint_left.1 (N.disjoint_boundary c hc) hx, fun _ hd hxd =>
      disjoint_left.1 (N.pairwise_disjoint hc (hN.2.1 hd) fun e => hcD (e ▸ hd)) hx hxd⟩

/-- A marking of the star is determined by its parts in the pieces. -/
theorem eq_of_insideEq (hC : IsCut M U D) (hN : InStar M U D N) (hN' : InStar M U D N')
    (h : ∀ W ∈ piecesIn I U D, InsideEq W N N') : N = N' := by
  have key : ∀ {N N' : Marking X}, InStar M U D N → InStar M U D N' →
      (∀ W ∈ piecesIn I U D, InsideEq W N N') →
      {c ∈ N.curves | c ⊆ U} ⊆ {c ∈ N'.curves | c ⊆ U} ∧
        N.points ∩ U ⊆ N'.points ∩ U ∧ seamsIn N.seams U ⊆ seamsIn N'.seams U := by
    intro N N' hN hN' h
    refine ⟨?_, ?_, ?_⟩
    · rintro c ⟨hc, hcU⟩
      by_cases hcD : c ∈ D
      · exact ⟨hN'.2.1 hcD, hcU⟩
      obtain ⟨W, hW, hcW⟩ := hC.exists_piece_curve hN hc hcU hcD
      exact ⟨((Set.ext_iff.1 (h W hW).1 c).1 ⟨hc, hcW⟩).1, hcU⟩
    · rintro x ⟨hx, hxU⟩
      obtain ⟨c, hc, hxc⟩ := N.points_subset hx
      have hcU : c ⊆ U := (curve_subset_or_disjoint hN.1.2.1 hc).resolve_right
        fun hd => disjoint_left.1 hd hxc hxU
      by_cases hcD : c ∈ D
      · exact ⟨(Set.ext_iff.1 ((hN.2.2 c hcD).symm.trans (hN'.2.2 c hcD)) x |>.1 ⟨hxc, hx⟩).2,
          hxU⟩
      obtain ⟨W, hW, hcW⟩ := hC.exists_piece_curve hN hc hcU hcD
      exact ⟨((Set.ext_iff.1 (h W hW).2.1 x).1 ⟨hx, hcW hxc⟩).1, hxU⟩
    · intro A hA
      obtain ⟨P, hP, hPU, hAP⟩ := (mem_seamsIn_iff_exists_isPants hN.1.2.1).1 hA
      obtain ⟨W, hW, hPW⟩ := hC.exists_piece_superset (isConnected_of_isCutComponent hP) hPU
        ((subset_region hP).trans (region_anti hN.2.1))
      have hA' := (Set.ext_iff.1 (h W hW).2.2 A).1 ⟨hA.1, hAP.2.mono
        (inter_subset_inter_right A hPW)⟩
      exact ⟨hA'.1, hA.2⟩
  refine eq_of_agreeOutside_of_insideEq (agreeOutside_trans (agreeOutside_symm hN.1) hN'.1) ?_
  obtain ⟨a₁, a₂, a₃⟩ := key hN hN' h
  obtain ⟨b₁, b₂, b₃⟩ := key hN' hN fun W hW => (h W hW).symm
  exact ⟨a₁.antisymm b₁, a₂.antisymm b₂, a₃.antisymm b₃⟩

/-- A change inside a piece stays in the star. -/
theorem inStar_of_agreeOutside (hN : InStar M U D N) (hW : W ∈ piecesIn I U D) (hVW : V ⊆ W)
    (h : Marking.AgreeOutside V N N') : InStar M U D N' := by
  have hd : ∀ c ∈ D, Disjoint c V := fun c hc => (disjoint_piece hc hW).mono_right hVW
  refine ⟨agreeOutside_trans hN.1 (agreeOutside_mono hN.1.2.1 (hVW.trans hW.2) h),
    fun c hc => ((Set.ext_iff.1 h.2.2.1 c).1 ⟨hN.2.1 hc, fun hs => ?_⟩).1, fun c hc => ?_⟩
  · obtain ⟨p, hp⟩ := curve_nonempty N (hN.2.1 hc)
    exact disjoint_left.1 (hd c hc) hp (hs hp)
  · rw [hN.2.2 c hc]
    have key : ∀ P : Set S, c ∩ P = c ∩ (P \ V) := fun P => by
      rw [← inter_sdiff_assoc]
      exact ((hd c hc).mono_left inter_subset_left).sdiff_eq_left.symm
    rw [key N.points, key N'.points, h.2.2.2.1]

/-- A change inside `U` which moves no curve of the cut happens inside one piece. -/
theorem exists_piece_of_isStepIn (hC : IsCut M U D) (hN : InStar M U D N) (hVU : V ⊆ U)
    (hV : N.IsAdapted V) (hVD : ∀ c ∈ D, ¬ c ⊆ V) : ∃ W ∈ piecesIn I U D, V ⊆ W := by
  have hVc : IsConnected V := by
    obtain ⟨D', -, hV'⟩ := hV
    exact isConnected_of_isCutComponent hV'
  refine hC.exists_piece_superset hVc hVU fun x hx => mem_region.2
    ⟨notMem_boundary_of_isAdapted hV hx, fun c hc hxc => disjoint_left.1 ?_ hxc hx⟩
  exact (curve_subset_or_disjoint hV (hN.2.1 hc)).resolve_left (hVD c hc)

end IsCut

end BordismPresentation.Markings
