/-
Handle slides of framed links are framed band sums of their diagrams.
-/
import Canon.Bridge.Proofs.FoamCategories.BandSum.ClosedBand
import Canon.Bridge.Proofs.FoamCategories.BandSum.DrawnLink
import Canon.Bridge.Proofs.FoamCategories.BandSum.LabelledClosure
import Canon.Lemmas.Links2.Proofs.Kirby.OrientedSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.OrientedBraidForm

/-!
# Band sums along any band

In a framed band sum of diagrams, `FoamCat.IsFramedBandSum`, a component is banded to the push-off
of another one by a short band at one level of the diagram.  A handle slide of framed links in space
uses any band, which may be knotted, twisted and linked with the link.  Up to framed isotopy of the
diagrams there is no difference: all handle slides are framed band sums.

## Main results

* `FoamCat.FramedTangle.Draws.isFramedBandSum`
-/

open Canon (SpatialFramedLink TangleEnd)
open Canon.SlicedTangle Canon.BraidGroup Canon.BraidLine Canon.BraidWord Canon.CableFormula
open Published2.KirbyMoves (IsOrientedHandleSlide)
open Published2.Links.SpatialFramedLink (sphereLink)

namespace FoamCat.FramedTangle

variable {r : ℕ} {T T' : FramedTangle r [] []} {A B : SpatialFramedLink}
  {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents}
  {α : Fin A.numComponents ≃ Fin r}

/-- A component that is banded along another one, by a flat band in a chart. -/
theorem Draws.isFramedBandSum_of_isOrientedBandSlide (h : A.IsOrientedBandSlide B e i j)
    (hT : T.Draws A α) (hT' : T'.Draws B (e.symm.trans α)) :
    IsFramedBandSum T T' (α j) (some (α i)) := by
  obtain ⟨_, _, h, hk⟩ := h
  obtain ⟨dA, hA, hTA⟩ := hT
  obtain ⟨dB, hB, hTB⟩ := hT'
  obtain ⟨n, u, w, e₀, M, f, s, N, d, C, g, φ, hφ, ρ, e₁, ρ', e₂, χ, hAM, hBC, hχ, hρ, hρi, hcl,
    hfj, hfi, hs, hN, hd, hC, hlab, hfr⟩ := h.exists_word
  have hij : i ≠ j := h.1
  replace hρ : ∀ k, ρ' (e k) = ρ k := fun k => by
    by_cases hk' : k = i
    · exact hk' ▸ hρi hk
    · exact hρ k hk'
  -- the ends of the strands of the two closed braids
  set τ : Fin M.numComponents → TangleEnd (Option (Fin r)) :=
    fun x => (some (α (e₁.symm x)), !ρ (e₁.symm x)) with hτ
  set τ' : Fin C.numComponents → TangleEnd (Option (Fin r)) :=
    fun x => (some ((e.symm.trans α) (e₂.symm x)), !ρ' (e₂.symm x)) with hτ'
  have hχτ : ∀ x, τ' (χ x) = τ x := fun x => by
    obtain ⟨k, rfl⟩ := e₁.surjective x
    simp [τ, τ', ← hχ, hρ]
  have hi : (τ (e₁ i)).1 = some (α i) := by simp [τ]
  have hj : (τ (e₁ j)).1 = some (α j) := by simp [τ]
  have ha : (τ (e₁ i)).1 ≠ some (α j) := by simpa [hi] using hij
  -- the component `j` is doubled
  set D := doubleBeside (α j) (τ (e₁ i)) (τ (e₁ j)) (d == 1) with hD
  have hDj : D (τ (e₁ j)) = bif d == 1 then [τ (e₁ j), τ (e₁ i)] else [τ (e₁ i), τ (e₁ j)] := by
    rcases hd with rfl | rfl
    exacts [doubleLeft_self hj, doubleRight_self hj]
  have hDx : ∀ x, x ≠ e₁ j → D (τ x) = [τ x] := fun x hx => by
    have hne : (τ x).1 ≠ some (α j) := by simpa [τ, Equiv.symm_apply_eq] using hx
    rcases hd with rfl | rfl
    exacts [doubleLeft_of_ne hne, doubleRight_of_ne hne]
  have hlen : ∀ x, (D (τ x)).length = if x = e₁ j then 2 else 1 := fun x => by
    split_ifs with hx
    · rw [hx, hDj]
      cases d == 1 <;> rfl
    · rw [hDx x hx]
      rfl
  have hends : (List.ofFn (g ∘ Fin.rev)).map τ' = ((List.ofFn (f ∘ Fin.rev)).map τ).flatMap D := by
    have h₁ : (List.ofFn g).map τ' = (List.ofFn f).flatMap fun x => (D (τ x)).reverse := by
      rw [List.map_ofFn]
      refine ofFn_eq_flatMap f s (fun x => (D (τ x)).reverse) (fun p => by simp [hlen, hs]) hN _
        fun P p a ha hP => ?_
      rw [Function.comp_apply, hlab P p a ha hP, hχτ]
      rw [hs] at ha
      by_cases hf : f p = e₁ j
      · rw [if_pos hf] at ha
        rw [hf, hDj]
        rcases hd with rfl | rfl <;> interval_cases a <;> simp
      · rw [if_neg hf] at ha
        obtain rfl : a = 0 := by omega
        simp [hDx _ hf, hf]
    rw [ofFn_comp_rev, List.map_reverse, h₁, ofFn_reverse_flatMap, List.flatMap_map]
    simp
  -- the words of the two closed braids
  obtain ⟨l, q, U, V, hU, hV, htop, htop', hletters, hblocks⟩ := exists_slideLines
    (κ := Option (Fin r)) f u w e₀ (e₁.injective.ne hij) hcl.topColours_rev hfj hfi s hs hN hd
  replace hblocks := hblocks (fun x => D (τ x)) hlen
  generalize toWord (N + 1) _ = W at hC hblocks
  have hline : l.map τ ++ τ (e₁ j) :: τ (e₁ i) :: q.map τ = (l ++ e₁ j :: e₁ i :: q).map τ := by
    simp
  have hU' : ∀ y ∈ U, y.1 + 1 < ((List.ofFn (f ∘ Fin.rev)).map τ).length := fun y hy => by
    rw [List.length_map]
    exact hU y hy
  have hV' : ∀ y ∈ V, y.1 + 1 < (l.map τ ++ τ (e₁ j) :: τ (e₁ i) :: q.map τ).length :=
    fun y hy => by simpa using hV y hy
  have hcab : closedWord τ' g W = cabledClosure D ((List.ofFn (f ∘ Fin.rev)).map τ) U (l.map τ)
      (τ (e₁ i)) (τ (e₁ j)) (q.map τ) V [slideLetter (d == 1)] := by
    rw [closedWord, hblocks, cabledClosure, ← hends, blockWord_map, List.flatMap_map, hline,
      blockWord_map]
  have hw := hcl.wordIsotopic_closedWord hA hAM fun k => some (α k)
  rw [closedWord, hletters, ← List.length_map τ] at hw
  have hw' := hC.plainIsotopic_closedWord hB hBC fun k => some ((e.symm.trans α) k)
  rw [hcab] at hw'
  have hα : Function.Injective fun k => some ((e.symm.trans α) k) :=
    (Option.some_injective _).comp (e.symm.trans α).injective
  refine hi ▸ isFramedBandSum_of_closedWord (d == 1) ha hj hU' hV' ?_ ?_ hTA hTB hw hw' ?_
    fun c => ?_
  · rw [natEnds_eq_top _ _ hU', top_map, htop]
    simp
  · rw [natEnds_eq_top _ _ hV', hline, top_map, htop']
  · exact hB.colourConnected.recolour_of_leftInverse _
      (g' := fun o : Option (Fin r) => o.elim (e j) fun k => (e.symm.trans α).symm k)
      fun k => (e.symm.trans α).symm_apply_apply k
  · rw [← hcab, funext fun x => (Slice.redirect_false (fun k => some ((e.symm.trans α) k)) x).symm]
    rcases c with _ | c
    · rw [selfWrithe_redirect_of_ne _ fun k => Option.some_ne_none _,
        hC.selfWrithe_closedWord_of_ne fun k => Option.some_ne_none _, hi]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, (e.symm.trans α) (e k) = c := ⟨α.symm c, by simp⟩
      have h₁ : B.framingNumber (e k) =
          (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ (e₁ k)) :=
        ((hBC.framingNumber_eq (e k)).trans (B.framingNumber_reverseComponents ρ' (e k))).symm.trans
          (congrArg _ (hχ k))
      rw [selfWrithe_redirect _ hα (e k), hB.selfWrithe_eq, hC.selfWrithe_closedWord hα (e k), hi,
        hχ, h₁, hfr (e₁ k)]
      simp [e₁.injective.eq_iff, eq_comm]

/-- **All handle slides are framed band sums.**  Let `T` and `T'` be diagrams of the framed links
`A` and `B`, and let `B` arise from `A` by a handle slide of the component `i` over the component
`j`, along any band in space.  Then `T'` is a framed band sum of `T`. -/
theorem Draws.isFramedBandSum (h : IsOrientedHandleSlide e i j (sphereLink A) (sphereLink B))
    (hT : T.Draws A α) (hT' : T'.Draws B (e.symm.trans α)) :
    IsFramedBandSum T T' (α j) (some (α i)) := by
  obtain ⟨A', B', a, b, hA, h, hB⟩ := Published2.Links.KirbyMoves.isOrientedHandleSlide_iff.1 h
  have hE : ((a.symm.trans e).trans b).symm.trans (a.symm.trans α) =
      b.symm.trans (e.symm.trans α) := Equiv.ext fun k => by simp
  simpa using (hT.of_isIsotopicVia hA).isFramedBandSum_of_isOrientedBandSlide h
    (hE ▸ hT'.of_isIsotopicVia hB)

end FoamCat.FramedTangle
