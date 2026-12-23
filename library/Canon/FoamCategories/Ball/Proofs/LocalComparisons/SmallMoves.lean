/-
Small moves inside a disc as tangle maps.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.CutMaps
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.CarriedFoams
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.CarriedPieces
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Completions
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.CutOff

/-!
# Small moves inside a disc give tangle maps

Two positions of the corners of a diagram near a third, all agreeing outside a disc, are joined by
an isotopy that fixes what is off the interior.  Its traces are made of the moved straight pieces
inside and walls outside, the same in every completion, so its map is a tangle map.

## Main definitions

* `FloerLinks.InnerMoves.movedTerms`: the pieces.

## Main results

* `FloerLinks.InnerMoves.exists_completion_map`: their map in any surroundings.
* `FloerLinks.InnerMoves.exists_small_move`: **small moves are tangle maps.**
-/

open Set AffineMap Metric GlFoam GlFoam.FoamBetween FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink SmallMove TraceMatching TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D₁ D₂ : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

open Classical in
/-- The straight pieces over the disc of the resolutions of `D`, moved by a bijection of the plane
and an isotopy, between equal choices inside. -/
def movedTerms (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (π : ℝ × ℝ ≃ ℝ × ℝ)
    (ψ : PlaneIsotopy) (x y : ℕ → ℕ) : List (LocalTerm N) :=
  if h : x = y ∧ ∃ r₀ : D.State, innerState D m r₀ = x then
    [(1, (fun q => (trackMap π ψ ∘ q.1, q.2)) '' localPieces U
      (IsSubdivision.refl (D.resolution h.2.choose)).downFoam, [])]
  else []

/-- Choices at crossings of equal numbers are equal choices inside. -/
theorem innerState_congr {E F : DrawnDiagram} {σ : Fin E.numCrossings ≃ Fin F.numCrossings}
    (hσ : ∀ c, (σ c : ℕ) = c) {r : E.State} {s : F.State} (h : ∀ c, (s (σ c) : ℕ) = r c)
    (m : ℕ) : innerState E m r = innerState F m s := by
  funext i
  have hn := Fin.equiv_iff_eq.1 ⟨σ⟩
  by_cases hi : m + i < E.numCrossings
  · rw [innerState, dif_pos hi, innerState, dif_pos (hn ▸ hi), ← h ⟨m + i, hi⟩]
    exact congrArg (fun c => (s c : ℕ)) (Fin.ext (hσ _))
  · rw [innerState, dif_neg hi, innerState, dif_neg (hn ▸ hi)]

set_option maxHeartbeats 400000 in
/-- **The map of a carried small move in any surroundings.** -/
theorem exists_completion_map {π : (ℝ × ℝ) ≃ₜ ℝ × ℝ} {ψ : PlaneIsotopy}
    {ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges} {σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings}
    {ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges} {σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings}
    (h₁ : IsCarrying π.toEquiv ε₁ σ₁)
    (h₂ : IsCarrying (π.toEquiv.trans (ψ.toFun 1).toEquiv) ε₂ σ₂)
    (hσ₁ : ∀ c, (σ₁ c : ℕ) = c) (hσ₂ : ∀ c, (σ₂ c : ℕ) = c)
    (hA₁ : AgreeOutside D D₁ U m) (hA₂ : AgreeOutside D D₂ U m) (hrim : TouchesRimAtEnds D U)
    (hlow : ∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x)
    (hhigh : ∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) {η : ℝ} (hη : 0 < η)
    (hinside : ∀ (Γ Δ₀ Δ₁ : PlaneWeb) (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy),
      IsClearOutside U Γ → innerSegments U Γ ⊆ ⋃ r : D.State, innerSegments U (D.resolution r) →
      (∀ p ∈ U, p ∉ interior U → ∀ e : Fin 3 → Fin Γ.numEdges, Function.Injective e →
        ¬∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a)) →
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) →
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) →
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        π (lineMap (Γ.tail e) (Γ.head e) s) = lineMap (π (Γ.tail e)) (π (Γ.head e)) s) →
      (∀ e, MovesAsFan ψ (π (Γ.tail e)) (π (Γ.head e)) (ψ.toFun 1 (π (Γ.tail e)))
        (ψ.toFun 1 (π (Γ.head e)))) →
      (∀ x ∉ interior U, π x = x ∧ ∀ z, ψ.toFun z x = x) →
      (∀ e v, Γ.tail e ∈ U → Γ.head e ∈ U → v = Γ.tail e ∨ v = Γ.head e →
        ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η) →
      ∀ (h₀ : PlaneWeb.IsRenaming π Γ Δ₀)
        (h₁ : PlaneWeb.IsRenaming (π.trans (ψ.toFun 1).toEquiv) Γ Δ₁),
      ∃ W : FoamBetween Δ₀ Δ₁, IsTraceFoam ψ W ∧ IsWallsOutside U W ∧
        localPieces U W = (fun q => (trackMap π ψ ∘ q.1, q.2)) ''
          localPieces U (IsSubdivision.refl Γ).downFoam ∧
        ∀ (N : ℕ) (hΓ : IsDualWeb N Γ) (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁),
          (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΔ₀ h₀).toLinearMap =
            (renameEquiv hΓ hΔ₁ h₁).toLinearMap.comp
              ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap)
    (hpiece : ∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) →
      (∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (D.pieceTail x) (D.pieceHead x) s) =
        lineMap (π (D.pieceTail x)) (π (D.pieceHead x)) s) ∧
      MovesAsFan ψ (π (D.pieceTail x)) (π (D.pieceHead x))
          (ψ.toFun 1 (π (D.pieceTail x))) (ψ.toFun 1 (π (D.pieceHead x))) ∧
        ∀ v, v = D.pieceTail x ∨ v = D.pieceHead x →
          ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η)
    (hfix : ∀ x ∈ (interior U)ᶜ, π x = x ∧ ∀ z, ψ.toFun z x = x)
    {E₁ E₂ : DrawnDiagram} (hA : AgreeOutside E₁ E₂ U m') (hs₁ : SameInside D₁ E₁ U m m')
    (hs₂ : SameInside D₂ E₂ U m m') :
    ∃ (f : GradedChainMap N E₁ E₂ 0) (σ : Fin E₁.numCrossings ≃ Fin E₂.numCrossings),
      IsTraceMap ψ σ f ∧ (∀ c, (σ c : ℕ) = c) ∧
        IsLocalMapWith U m' (movedTerms D U m π.toEquiv ψ) f ∧
        ∀ (r : E₁.State) (r' : E₂.State), (∀ c, (r c : ℕ) = r' (σ c)) →
          ∃ (r₀ : D.State) (W : FoamBetween (E₁.resolution r) (E₂.resolution r')),
            IsTraceFoam ψ W ∧ IsWallsOutside U W ∧ localPieces U W =
              (fun q => (trackMap π.toEquiv ψ ∘ q.1, q.2)) ''
                localPieces U (IsSubdivision.refl (D.resolution r₀)).downFoam := by
  classical
  obtain ⟨hU, -, hint, hDu, -, hD, -, -, -⟩ := id hA₁
  obtain ⟨-, -, -, hE₁u, hE₂u, hE₁, hE₂, -, -⟩ := id hA
  obtain ⟨E₀, hE₀, hs₀⟩ := exists_insertion hA₁.symm hs₁ hrim hE₁u hE₁
  obtain ⟨-, -, -, -, hE₀u, -, hE₀f, -, -⟩ := id hE₀
  have hfix₁ : ∀ x ∉ interior U, π.toEquiv x = x := fun x hx => (hfix x hx).1
  have hfix₂ : ∀ x ∉ interior U, (π.toEquiv.trans (ψ.toFun 1).toEquiv) x = x := fun x hx => by
    show ψ.toFun 1 (π x) = x
    rw [(hfix x hx).1, (hfix x hx).2]
  obtain ⟨ε₁', σ₁', k₁, hk₁⟩ := exists_isCarrying_completion hA₁ hE₀.symm hs₀ hs₁ hfix₁ h₁ hσ₁
    fun x hx => (hpiece x hx).1
  obtain ⟨ε₂', σ₂', k₂, hk₂⟩ := exists_isCarrying_completion hA₂ (hE₀.symm.trans hA) hs₀ hs₂
    hfix₂ h₂ hσ₂ fun x hx s hs => by
      show ψ.toFun 1 (π (lineMap _ _ s)) = _
      rw [(hpiece x hx).1 s hs, (hpiece x hx).2.1.apply_one hs]
      rfl
  -- the pieces of the completion move like those of the tangle, or not at all
  have hpiece' : ∀ x : E₀.Piece, (∀ e, x = .inl e → E₀.IsPlain e) →
      (∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (E₀.pieceTail x) (E₀.pieceHead x) s) =
        lineMap (π (E₀.pieceTail x)) (π (E₀.pieceHead x)) s) ∧
      MovesAsFan ψ (π (E₀.pieceTail x)) (π (E₀.pieceHead x))
          (ψ.toFun 1 (π (E₀.pieceTail x))) (ψ.toFun 1 (π (E₀.pieceHead x))) ∧
        ∀ v, v = E₀.pieceTail x ∨ v = E₀.pieceHead x →
          ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η := fun x hx => by
    rcases completion_piece_cases hU.convex hint hD hE₀f hs₀ x hx with
      ⟨x₀, hx₀, ht, hh, -, -⟩ | hout
    · rw [← ht, ← hh]
      exact hpiece x₀ hx₀
    · have hat : ∀ s ∈ Icc (0 : ℝ) 1,
          π (lineMap (E₀.pieceTail x) (E₀.pieceHead x) s) =
              lineMap (E₀.pieceTail x) (E₀.pieceHead x) s ∧
            ∀ z, ψ.toFun z (lineMap (E₀.pieceTail x) (E₀.pieceHead x) s) =
              lineMap (E₀.pieceTail x) (E₀.pieceHead x) s := fun s hs =>
        hfix _ (hout _ (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs))
      obtain ⟨e₀, e₀'⟩ := hfix _ (hout _ (left_mem_segment ℝ _ _))
      obtain ⟨e₁, e₁'⟩ := hfix _ (hout _ (right_mem_segment ℝ _ _))
      rw [e₀, e₁]
      refine ⟨fun s hs => (hat s hs).1, fun z s hs => ?_, ?_⟩
      · rw [e₀', e₁', (hat s hs).2, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero]
      · rintro v (rfl | rfl) <;> simp [e₀, e₁, e₀', e₁', hη]
  have hline : ∀ e, E₀.IsPlain e → ∀ u ∈ Icc (0 : ℝ) 1,
      ψ.toFun 1 (lineMap (E₁.tail (ε₁' e)) (E₁.head (ε₁' e)) u) =
        lineMap (E₂.tail (ε₂' e)) (E₂.head (ε₂' e)) u := fun e he u hu => by
    obtain ⟨-, hfan, -⟩ := hpiece' (.inl e) fun e' h' => by cases h'; exact he
    have := hfan.apply_one hu
    change ψ.toFun 1 (lineMap (π (E₀.tail e)) (π (E₀.head e)) u) =
      lineMap (ψ.toFun 1 (π (E₀.tail e))) (ψ.toFun 1 (π (E₀.head e))) u at this
    rwa [show π (E₀.tail e) = _ from k₁.tail e, show π (E₀.head e) = _ from k₁.head e,
      show ψ.toFun 1 (E₁.tail (ε₁' e)) = _ from (congrArg (ψ.toFun 1) (k₁.tail e)).symm.trans
        (k₂.tail e),
      show ψ.toFun 1 (E₁.head (ε₁' e)) = _ from (congrArg (ψ.toFun 1) (k₁.head e)).symm.trans
        (k₂.head e)] at this
  have hclear : ∀ s, IsClearOutside U (E₀.resolution s) := fun s =>
    isClearOutside_resolution hU.convex hint hE₀f
      (hasClearSegments_of_strictConvex hU hE₀f) s
  have hseg : ∀ r i, ∀ e, E₀.pieceAt r i = .inl e → E₀.IsPlain e := fun r i e he =>
    E₀.isPlain_of_present r (he ▸ E₀.pieceThickness_pieceAt r i)
  have hfoam : ∀ r : E₀.State, ∃ W : FoamBetween
      (E₁.resolution (k₁.codeMatch.stateEquiv hE₀u hE₁u r))
      (E₂.resolution (k₂.codeMatch.stateEquiv hE₀u hE₂u r)),
      IsTraceFoam ψ W ∧ IsWallsOutside U W ∧
        localPieces U W = (fun q => (trackMap π.toEquiv ψ ∘ q.1, q.2)) ''
          localPieces U (IsSubdivision.refl (E₀.resolution r)).downFoam ∧ _ := fun r => by
    obtain ⟨r₀, hr₀⟩ := exists_state_innerState hDu hE₀u hs₀ r
    refine hinside _ _ _ π.toEquiv ψ (hclear r) ?_ (fun p hp hp' e he hall => ?_) hlow hhigh
      (fun i => (hpiece' _ (hseg r i)).1) (fun i => (hpiece' _ (hseg r i)).2.1) hfix
      (fun i v _ _ hv => (hpiece' _ (hseg r i)).2.2 v hv)
      (k₁.isRenaming_resolution hE₀u hE₁u r) (k₂.isRenaming_resolution hE₀u hE₂u r)
    · rw [← innerSegments_resolution_congr hU.convex hint hDu hE₀u hs₀ hD hE₀f r₀ r
        fun i => congrFun hr₀ i]
      exact subset_iUnion (fun r => innerSegments U (D.resolution r)) r₀
    · have hne : ∀ a b : Fin 3, a ≠ b →
          (⟨e a, by grind⟩ : (E₀.resolution r).SegmentsAt p) ≠ ⟨e b, by grind⟩ := fun a b hab h =>
        hab (he (congrArg Subtype.val h))
      obtain ⟨c, k, hk, rfl⟩ := exists_inner_of_three E₀ r p (hne 0 1 (by decide))
        (hne 1 2 (by decide)) (hne 2 0 (by decide))
      rcases le_or_gt m' (c : ℕ) with hc | hc
      · obtain ⟨⟨a, b⟩, a', b'⟩ := hE₀f.2.2.2 c hc
        exact hp' (interior_mono (convexHull_min (by
          rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex) (node_mem_interior c hk))
      · exact notMem_of_mem_interior hU.convex hint (hE₀f.2.2.1 c hc)
          (node_mem_interior c hk) hp
  choose W hW hwall hpieces hmap using hfoam
  obtain ⟨F, hF⟩ := exists_isTracingMap_of_carried hE₀u hE₁u hE₂u N k₁ k₂ hline
    fun r => ⟨W r, hW r, hmap r⟩
  have hσ : ∀ c, ((σ₁'.symm.trans σ₂') c : ℕ) = c := fun c => by
    obtain ⟨c, rfl⟩ := σ₁'.surjective c
    simp [hk₁, hk₂]
  have hF' := isTraceMap_of_isTracingMap hF
  have key : ∀ (r : E₁.State) (r' : E₂.State), (∀ c, (r c : ℕ) = r' ((σ₁'.symm.trans σ₂') c)) →
      innerState E₁ m' r = innerState E₂ m' r' ∧
      (∃ r₀ : D.State, innerState D m r₀ = innerState E₁ m' r) ∧
      ∃ V : FoamBetween (E₁.resolution r) (E₂.resolution r'),
        IsTraceFoam ψ V ∧ IsWallsOutside U V ∧
          ∀ r₀ : D.State, innerState D m r₀ = innerState E₁ m' r → localPieces U V =
            (fun q => (trackMap π.toEquiv ψ ∘ q.1, q.2)) ''
              localPieces U (IsSubdivision.refl (D.resolution r₀)).downFoam := fun r r' hm => by
    obtain ⟨t, rfl⟩ := (k₁.codeMatch.stateEquiv hE₀u hE₁u).surjective r
    have hval : ∀ c, (k₁.codeMatch.stateEquiv hE₀u hE₁u t (σ₁' c) : ℕ) = t c :=
      k₁.codeMatch.val_stateEquiv hE₀u hE₁u t
    obtain rfl : r' = k₂.codeMatch.stateEquiv hE₀u hE₂u t := funext fun c' => by
      obtain ⟨c, rfl⟩ := σ₂'.surjective c'
      refine Fin.ext (Eq.trans ?_ (k₂.codeMatch.val_stateEquiv hE₀u hE₂u t c).symm)
      have := hm (σ₁' c)
      simp only [Equiv.trans_apply, hval] at this
      exact (this.trans
        (congrArg (fun d => (r' (σ₂' d) : ℕ)) (σ₁'.symm_apply_apply c))).symm
    have hx₁ : innerState E₀ m' t = innerState E₁ m' (k₁.codeMatch.stateEquiv hE₀u hE₁u t) :=
      innerState_congr hk₁ hval m'
    have hx₂ : innerState E₀ m' t = innerState E₂ m' (k₂.codeMatch.stateEquiv hE₀u hE₂u t) :=
      innerState_congr hk₂ (k₂.codeMatch.val_stateEquiv hE₀u hE₂u t) m'
    refine ⟨hx₁.symm.trans hx₂, (exists_state_innerState hDu hE₀u hs₀ t).imp fun _ h => h.trans hx₁,
      W t, hW t, hwall t, fun r₀ hr₀ => (hpieces t).trans (image_localPieces_downFoam_congr
        (hclear t) (isClearOutside_resolution hU.convex hint hD
          (hasClearSegments_of_strictConvex hU hD) _) ?_ _)⟩
    exact (innerSegments_resolution_congr hU.convex hint hDu hE₀u hs₀ hD hE₀f r₀ t
      fun i => congrFun (hr₀.trans hx₁.symm) i).symm
  refine ⟨F, _, hF', hσ, fun r r' => ⟨fun hno => ?_, fun hr => ?_⟩, fun r r' hm => ?_⟩
  rotate_left 2
  · obtain ⟨-, ⟨r₀, hr₀⟩, V, hV, hVwall, hP⟩ := key r r' hm
    exact ⟨r₀, V, hV, hVwall, hP r₀ hr₀⟩
  · simp only [SameOuter, not_forall] at hno
    obtain ⟨c, c', e, hc, hne⟩ := hno
    refine hF'.component_eq_zero r r' ⟨c, ?_⟩
    rwa [show (σ₁'.symm.trans σ₂') c = c' from Fin.ext ((hσ c).trans e)]
  by_cases hm : ∀ c, (r c : ℕ) = r' ((σ₁'.symm.trans σ₂') c)
  · obtain ⟨hxx, hr₀, V, hV, hVwall, hP⟩ := key r r' hm
    have hx : innerState E₁ m' r = innerState E₂ m' r' ∧
        ∃ r₀ : D.State, innerState D m r₀ = innerState E₁ m' r := ⟨hxx, hr₀⟩
    refine exists_realisation_of_singleton (dif_pos hx)
      (isRealizedBy_of_localPieces _ rfl ?_ hVwall hV.1) ?_
    · exact (hP _ hx.2.choose_spec).symm
    obtain ⟨W', hW', hcomp⟩ := hF'.component_eq _ _ hm
    rw [hcomp, OrientedAffine.renumberSign_refl _ hσ, one_smul,
      Trace.foamMap_eq_of_isTraceFoam ψ hW' hV]
    exact (one_smul _ _).symm
  · push Not at hm
    obtain ⟨c, hc⟩ := hm
    refine exists_realisation_of_empty (dif_neg fun hx => hc ?_)
      (hF'.component_eq_zero r r' ⟨c, hc⟩)
    rcases le_or_gt m' (c : ℕ) with hcm | hcm
    · rw [← innerState_sub E₁ r hcm, hx.1,
        ← innerState_sub E₂ r' (c := (σ₁'.symm.trans σ₂') c) (m := m') (by rw [hσ]; exact hcm),
        hσ]
    · exact hr c _ (hσ c).symm hcm

/-- **Small moves inside a disc are tangle maps.** -/
theorem exists_small_move {T₀ : Fin D.numEdges → ℝ × ℝ} (hT₀ : IsPosition D T₀)
    (hA₀ : AgreeOutside (reposition D T₀ hT₀) (reposition D T₀ hT₀) U m)
    (hrim : TouchesRimAtEnds (reposition D T₀ hT₀) U) (N : ℕ) :
    ∃ η > 0, ∀ (T T' : Fin D.numEdges → ℝ × ℝ) (hT : IsPosition D T) (hT' : IsPosition D T'),
      (∀ e, ‖T e - T₀ e‖ < η) → (∀ e, ‖T' e - T₀ e‖ < η) →
      AgreeOutside (reposition D T₀ hT₀) (reposition D T hT) U m →
      AgreeOutside (reposition D T₀ hT₀) (reposition D T' hT') U m →
      ∃ (f : GradedChainMap N (reposition D T hT) (reposition D T' hT') 0) (ψ : PlaneIsotopy),
        IsTangleMap U m f ∧
          IsTraceMap (A := reposition D T hT) (B := reposition D T' hT') ψ (Equiv.refl _) f ∧
          (∀ e, D.IsPlain e → MapsTo (ψ.toFun 1) (movedSegment D T e) (movedSegment D T' e)) ∧
          (D.numCrossings = m →
            IsCarriedPiece U (reposition D T hT) (reposition D T' hT') ψ f) := by
  classical
  obtain ⟨hU, hcpt, hint, hD₀, -, hf₀, -, -, -⟩ := id hA₀
  set D₀ := reposition D T₀ hT₀ with hD₀def
  obtain ⟨η₀, hη₀, hinside⟩ := exists_carriedFoam hU.convex
    (S := ⋃ r : D₀.State, innerSegments U (D₀.resolution r))
    (finite_iUnion fun r => (finite_range fun e => ((D₀.resolution r).tail e,
      (D₀.resolution r).head e, (D₀.resolution r).thickness e)).subset
      (by rintro _ ⟨e, -, -, rfl⟩; exact ⟨e, rfl⟩))
  obtain ⟨η₁, hη₁, hcarrier⟩ := exists_carrier_fixing (D := D₀) hD₀ hη₀
    (X := (interior U)ᶜ) (δ := fun x => infDist x (interior U)ᶜ) (lipschitz_infDist_pt _)
    (fun x hx => infDist_zero_of_mem hx) (infDist_cutoff hU.convex hcpt hf₀)
  obtain ⟨η₂, hη₂, hstill⟩ := exists_eq_outside hA₀
  obtain ⟨η₃, hη₃, hsign⟩ := exists_positive_iff D₀
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃),
    fun T T' hT hT' hn hn' hA₁ hA₂ => ?_⟩
  have hkeep : ∀ {T : Fin D.numEdges → ℝ × ℝ} (hT : IsPosition D T),
      (∀ e, ‖T e - T₀ e‖ < min η₁ (min η₂ η₃)) →
      AgreeOutside D₀ (reposition D T hT) U m →
      (∀ e : Fin D₀.numEdges, ‖(reposition D T hT).tail e - D₀.tail e‖ < η₁ ∧
        ‖(reposition D T hT).head e - D₀.head e‖ < η₁) ∧
      KeepsPoints D₀ (reposition D T hT) (interior U)ᶜ (Equiv.refl _) (Equiv.refl _) :=
    fun {T} hT hn hA => by
      have l₃ : min η₁ (min η₂ η₃) ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨fun e => ⟨(hn e).trans_le (min_le_left _ _), (hn _).trans_le (min_le_left _ _)⟩,
        (keepsPoints_of_near hA₀ hrim hA (hstill T hT
          (fun e => (hn e).trans_le ((min_le_right _ _).trans (min_le_left _ _))) hA)).2
          fun c => hsign c _ _ _ _ ?_ ?_ ?_ ?_⟩ <;> exact (hn _).trans_le l₃
  obtain ⟨hc₁, hk₁⟩ := hkeep hT hn hA₁
  obtain ⟨hc₂, hk₂⟩ := hkeep hT' hn' hA₂
  obtain ⟨π, ψ, hlow, hhigh, h₁, h₂, hpiece, hfix⟩ :=
    hcarrier (reposition D T hT) (reposition D T' hT') (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hc₁ (fun _ => rfl)
      (fun _ => rfl) hc₂ hk₁ hk₂
  have hA := hA₁.symm.trans hA₂
  obtain ⟨f, σ, hf, hσ, hloc, hP⟩ := exists_completion_map (N := N) h₁ h₂ (fun _ => rfl)
    (fun _ => rfl) hA₁ hA₂ hrim hlow hhigh hη₀ hinside hpiece hfix hA
    (TangleMaps.sameInside_refl _ U m) (TangleMaps.sameInside_refl _ U m)
  obtain rfl : σ = Equiv.refl _ := Equiv.ext fun c => Fin.ext (hσ c)
  refine ⟨f, ψ, ⟨hA, _, hloc, fun E E' m' hE hs hs' => ?_⟩, hf, fun e he => ?_, fun hm => ?_⟩
  · obtain ⟨g, -, -, -, hg, -⟩ := exists_completion_map (N := N) h₁ h₂ (fun _ => rfl) (fun _ => rfl)
      hA₁ hA₂ hrim hlow hhigh hη₀ hinside hpiece hfix hE hs hs'
    exact ⟨g, hg⟩
  · obtain ⟨-, hfan, -⟩ := hpiece (.inl e) fun e' h' => by cases h'; exact he
    have e₁ : π (T₀ e) = T e := h₁.tail e
    have e₂ : π (T₀ (D.succEdge e)) = T (D.succEdge e) := h₁.head e
    have e₃ : ψ.toFun 1 (π (T₀ e)) = T' e := h₂.tail e
    have e₄ : ψ.toFun 1 (π (T₀ (D.succEdge e))) = T' (D.succEdge e) := h₂.head e
    have himg := hfan.image_segment
    change ψ.toFun 1 '' segment ℝ (π (T₀ e)) (π (T₀ (D.succEdge e))) =
      segment ℝ (ψ.toFun 1 (π (T₀ e))) (ψ.toFun 1 (π (T₀ (D.succEdge e)))) at himg
    rw [e₃, e₄, e₁, e₂] at himg
    exact mapsTo_iff_image_subset.2 himg.subset
  · have hm₀ : D₀.numCrossings = m := hm
    subst hm₀
    obtain ⟨-, -, -, hD₁u, hD₂u, hf₁, hf₂, -, hcross⟩ := id hA
    have hclear₀ := fun r => isClearOutside_resolution hU.convex hint hf₀
      (hasClearSegments_of_strictConvex hU hf₀) r
    let P₀ := (fun q : (Fin 3 → Trace.Space) × ℕ => (trackMap π.toEquiv ψ ∘ q.1, q.2)) ''
      localPieces U (IsSubdivision.refl (D₀.resolution fun _ => 0)).downFoam
    refine isCarriedPiece_of_traces hA hf (fun _ => rfl) (fun x hx => (hfix x hx).2) (P := P₀) ?_
      (fun r r' hrr => ?_) fun n L k hk => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact (thickness_localPieces_straight _ (hclear₀ _) (hclear₀ _)
        (thickness_of_inner hU.convex hint hD₀ hf₀ _)
        (thickness_of_inner hU.convex hint hD₀ hf₀ _)).1 q hq
    · obtain ⟨r₀, W, hW, hwall, hWP⟩ := hP r r' hrr
      exact ⟨W, hW, hwall, hWP.trans (image_localPieces_downFoam_congr (hclear₀ _) (hclear₀ _)
        (innerSegments_resolution_eq hU hint hD₀ hf₀ _ _) _)⟩
    -- plain segments are moved affinely, those in crossings not at all
    have hmove : ∀ e : Fin D.numEdges, ∀ s ∈ Icc (0 : ℝ) 1,
        ψ.toFun 1 (lineMap ((reposition D T hT).tail e) ((reposition D T hT).head e) s) =
          lineMap ((reposition D T' hT').tail e) ((reposition D T' hT').head e) s := by
      intro e s hs
      by_cases he : D.IsPlain e
      · obtain ⟨-, hfan, -⟩ := hpiece (.inl e) fun e' h' => by cases h'; exact he
        have := hfan.apply_one hs
        change ψ.toFun 1 (lineMap (π (T₀ e)) (π (T₀ (D.succEdge e))) s) = lineMap
          (ψ.toFun 1 (π (T₀ e))) (ψ.toFun 1 (π (T₀ (D.succEdge e)))) s at this
        rwa [show ψ.toFun 1 (π (T₀ e)) = T' e from h₂.tail e,
          show ψ.toFun 1 (π (T₀ (D.succEdge e))) = T' (D.succEdge e) from h₂.head e,
          show π (T₀ e) = T e from h₁.tail e,
          show π (T₀ (D.succEdge e)) = T (D.succEdge e) from h₁.head e] at this
      · simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
        obtain ⟨c, hc⟩ := he
        obtain ⟨a, b, p, q⟩ := hcross c c rfl c.isLt
        have hout := hf₁.2.2.1 c c.isLt
        have hsub : lineMap ((reposition D T hT).tail e) ((reposition D T hT).head e) s ∈
            convexHull ℝ (FoamCat.corners (reposition D T hT) c) := by
          have hmem := lineMap_mem_segment ℝ ((reposition D T hT).tail e)
            ((reposition D T hT).head e) hs
          refine (convex_convexHull ℝ _).segment_subset ?_ ?_ hmem <;>
            rcases hc with rfl | rfl <;>
              exact subset_convexHull ℝ _ (by simp [FoamCat.corners, reposition])
        rw [(hfix _ fun h => eq_empty_iff_forall_notMem.1 hout _ ⟨hsub, h⟩).2 1]
        rcases hc with rfl | rfl
        · exact congrArg₂ (fun u v => lineMap u v s) a b
        · exact congrArg₂ (fun u v => lineMap u v s) p q
    refine IsCarriedInto.draws (D := reposition D T hT) (E := reposition D T' hT') (h := k)
      (p := id) (φ := fun _ => id) (σ := Equiv.refl _)
      ⟨fun _ => continuousOn_id, fun _ => strictMono_id.strictMonoOn _, fun _ => mapsTo_id _,
        fun e s hs => ?_, fun e e' he => ?_, fun e s hs => ⟨e, s, hs, rfl, rfl⟩, fun _ => rfl,
        fun _ => rfl⟩ (exists_isotopy_trans_symm hk.1 ψ) hk
    · show k ((ψ.toFun 1).symm _) = k _
      exact congrArg k ((ψ.toFun 1).symm_apply_eq.2 (hmove e s hs).symm)
    · obtain rfl : e' = D.succEdge e := hT'.1 he
      exact Or.inr ⟨rfl, rfl, rfl⟩

end FloerLinks.InnerMoves

end
