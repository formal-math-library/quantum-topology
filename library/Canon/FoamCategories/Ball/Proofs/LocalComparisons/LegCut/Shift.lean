/-
Resolutions of a diagram with a leg cut as moved subdivided resolutions.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Chain
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Lifts
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.SquareSteps
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.SmallMoves
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame

/-!
# Shifts of the inner nodes at a cut leg

A homeomorphism that takes the inner nodes and centres of a diagram to those of the diagram with
one leg cut, fixes the corners and the plain segments and takes the pieces straight, renames every
resolution into its image, of which the resolution with the same choices of the other diagram is a
subdivision.  The renamings followed by the subdivisions commute with the steps, so foams with
these maps, and back with the inverses, make chain maps there and back.

## Main definitions

* `FloerLinks.InnerMoves.IsLegShift`: such a homeomorphism.

## Main results

* `FloerLinks.InnerMoves.exists_legShift`: the motion at a leg gives one in every completion.
* `FloerLinks.InnerMoves.IsLegShift.isRenaming`: the renamings.
* `FloerLinks.InnerMoves.IsLegShift.exists_maps`: the chain maps.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.FoamBetween FoamCat

namespace FloerLinks.InnerMoves

open SmallMove
open TraceMatching hiding corners

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {A A' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- The homeomorphism takes inner nodes and centres of `E` to those of `E'`, keeps corners and
plain segments, and takes the pieces straight. -/
structure IsLegShift (E E' : DrawnDiagram) (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- Pieces go straight. -/
  line : ∀ x : E.Piece, (∀ e, x = .inl e → E.IsPlain e) → ∀ s ∈ Icc (0 : ℝ) 1,
    φ (lineMap (E.pieceTail x) (E.pieceHead x) s) =
      lineMap (φ (E.pieceTail x)) (φ (E.pieceHead x)) s
  /-- Inner nodes go to inner nodes. -/
  node : ∀ (d : Fin E.numCrossings) (d' : Fin E'.numCrossings), (d : ℕ) = d' →
    ∀ j : Fin 8, 4 ≤ j → φ (E.node d j) = E'.node d' j
  /-- Centres go to centres. -/
  mid : ∀ (d : Fin E.numCrossings) (d' : Fin E'.numCrossings), (d : ℕ) = d' →
    φ (E.ladderMid d) = E'.ladderMid d'
  /-- The corners stay. -/
  corner : ∀ (d : Fin E.numCrossings) (j : Fin 8), j < 4 → φ (E.node d j) = E.node d j
  /-- The plain segments stay. -/
  plain : ∀ x ∈ plainSupport E, φ x = x

/-- **The motion at a leg in a completion.**  What the motion of the tangle does, it does in every
completion: it shifts the diagram to the cut one and moves its pieces as fans, little. -/
theorem exists_legShift (hA : AgreeOutside A A' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside A E U m m') {c : Fin A.numCrossings} {k : Fin 8} {v : ℝ × ℝ} {ψ : PlaneIsotopy}
    {ρ : ℝ} (hρ : 0 < ρ) (hfix : ∀ x ∉ interior U, ∀ z, ψ.toFun z x = x)
    (hnode : ∀ (d : Fin A.numCrossings) (j : Fin 8), 4 ≤ j → ψ.toFun 1 (A.node d j) =
      A.node d j + (if d = c then legWeight k j else 0) • (v - A.node c k))
    (hmid : ∀ d, ψ.toFun 1 (A.ladderMid d) =
      A.ladderMid d + (if d = c then (1 / 4 : ℝ) else 0) • (v - A.node c k))
    (hcorner : ∀ (d : Fin A.numCrossings) (j : Fin 8), j < 4 →
      ψ.toFun 1 (A.node d j) = A.node d j)
    (hplain : ∀ x ∈ plainSupport A, ψ.toFun 1 x = x)
    (hpiece : ∀ x : A.Piece, (∀ e, x = .inl e → A.IsPlain e) →
      MovesAsFan ψ (A.pieceTail x) (A.pieceHead x) (ψ.toFun 1 (A.pieceTail x))
        (ψ.toFun 1 (A.pieceHead x)) ∧
      ∀ u, u = A.pieceTail x ∨ u = A.pieceHead x → ‖ψ.toFun 1 u - u‖ < ρ)
    {c' : Fin E.numCrossings} (hc' : m' ≤ (c' : ℕ)) (hcc : (c' : ℕ) + m = c + m')
    (hcn : E.node c' = A.node c) (h : IsLegCut E E' c' k v) :
    IsLegShift E E' (ψ.toFun 1) ∧ ∀ x : E.Piece, (∀ e, x = .inl e → E.IsPlain e) →
      MovesAsFan ψ (E.pieceTail x) (E.pieceHead x) (ψ.toFun 1 (E.pieceTail x))
        (ψ.toFun 1 (E.pieceHead x)) ∧
      ∀ u, u = E.pieceTail x ∨ u = E.pieceHead x → ‖ψ.toFun 1 u - u‖ < ρ := by
  classical
  obtain ⟨hU, -, hint, -, -, hD, -, -, -⟩ := id hA
  obtain ⟨-, -, -, -, -, hE, -, -, -⟩ := id hA'
  set w := v - A.node c k with hw
  have hmove : ∀ x : E.Piece, (∀ e, x = .inl e → E.IsPlain e) →
      MovesAsFan ψ (E.pieceTail x) (E.pieceHead x) (ψ.toFun 1 (E.pieceTail x))
        (ψ.toFun 1 (E.pieceHead x)) ∧
      ∀ u, u = E.pieceTail x ∨ u = E.pieceHead x → ‖ψ.toFun 1 u - u‖ < ρ := fun x hx => by
    rcases completion_piece_cases hU.convex hint hD hE hs x hx with
      ⟨x₀, hx₀, ht, hh, -, -⟩ | hout
    · rw [← ht, ← hh]
      exact hpiece x₀ hx₀
    · have hat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z,
          ψ.toFun z (lineMap (E.pieceTail x) (E.pieceHead x) s) =
            lineMap (E.pieceTail x) (E.pieceHead x) s := fun s hs' =>
        hfix _ (hout _ (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs'))
      have e₀ := hfix _ (hout _ (left_mem_segment ℝ _ _)) 1
      have e₁ := hfix _ (hout _ (right_mem_segment ℝ _ _)) 1
      refine ⟨fun z s hs' => ?_, ?_⟩
      · rw [hat s hs', e₀, e₁, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero]
      · rintro u (rfl | rfl) <;> simp [e₀, e₁, hρ]
  -- the ladders of the completion
  have hladder : ∀ d : Fin E.numCrossings,
      (∀ j : Fin 8, 4 ≤ j → ψ.toFun 1 (E.node d j) =
        E.node d j + (if d = c' then legWeight k j else 0) • w) ∧
      ψ.toFun 1 (E.ladderMid d) = E.ladderMid d + (if d = c' then (1 / 4 : ℝ) else 0) • w ∧
      ∀ j : Fin 8, j < 4 → ψ.toFun 1 (E.node d j) = E.node d j := fun d => by
    rcases le_or_gt m' (d : ℕ) with hd | hd
    · obtain ⟨d₀, -, hd₀, a, b, p, q⟩ := exists_crossing_of_sameInside (sameInside_symm hs) hd
      obtain ⟨hn, -⟩ := node_congr a b p q
      have hdc : d = c' ↔ d₀ = c := by
        simp only [Fin.ext_iff]
        omega
      have hmd : E.ladderMid d = A.ladderMid d₀ := by
        simp only [DrawnDiagram.ladderMid, hn]
      simp only [hn, hmd, hdc]
      exact ⟨hnode d₀, hmid d₀, hcorner d₀⟩
    · have hne : d ≠ c' := fun e => by
        subst e
        omega
      have hout : ∀ x ∈ convexHull ℝ (corners E d), ψ.toFun 1 x = x := fun x hx =>
        hfix x (fun hx' => eq_empty_iff_forall_notMem.1 (hE.2.2.1 d hd) x ⟨hx, hx'⟩) 1
      simp only [if_neg hne, zero_smul, add_zero]
      exact ⟨fun j _ => hout _ (E.node_mem_hull d j), hout _ (SmallMove.ladderMid_mem_hull E d),
        fun j _ => hout _ (E.node_mem_hull d j)⟩
  refine ⟨⟨fun x hx s hs' => (hmove x hx).1.apply_one hs', fun d d' e j hj => ?_,
    fun d d' e => ?_, fun d => (hladder d).2.2, fun x hx => ?_⟩, hmove⟩
  · rw [(hladder d).1 j hj, h.node_eq d d' e j, hcn]
  · rw [(hladder d).2.1, h.ladderMid_eq d d' e, hcn]
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    rcases completion_piece_cases hU.convex hint hD hE hs (.inl e)
      (fun e' he' => by cases he'; exact he) with ⟨x₀, hx₀, ht, hh, -, -⟩ | hout
    · change x ∈ segment ℝ (E.pieceTail (.inl e)) (E.pieceHead (.inl e)) at hxe
      rw [← ht, ← hh] at hxe
      rcases x₀ with e₀ | ⟨d₀, i⟩
      · exact hplain x (mem_iUnion₂.2 ⟨e₀, hx₀ e₀ rfl, hxe⟩)
      · -- a plain segment is no piece of a ladder
        have key : ∀ i : Fin 8, ∃ j : Fin 8, 4 ≤ j ∧
            (ladderSource i = j ∨ ladderTarget i = j) := by decide
        obtain ⟨j, hj, hj'⟩ := key i
        rcases le_or_gt m (d₀ : ℕ) with hd₀ | hd₀
        · obtain ⟨d, -, -, a, b, p, q⟩ := exists_crossing_of_sameInside hs hd₀
          obtain ⟨hn, -⟩ := node_congr a b p q
          rcases hj' with hj' | hj'
          · exact absurd (show E.node d j = E.tail e by rw [← hn, ← hj']; exact ht)
              (E.inner_ne_end d hj e).1
          · exact absurd (show E.node d j = E.head e by rw [← hn, ← hj']; exact hh)
              (E.inner_ne_end d hj e).2
        · have hout : ∀ y ∈ convexHull ℝ (corners A d₀), y ∉ interior U := fun y hy hy' =>
            eq_empty_iff_forall_notMem.1 (hD.2.2.1 d₀ hd₀) y ⟨hy, hy'⟩
          exact hfix x (hout x ((convex_convexHull ℝ _).segment_subset
            (A.node_mem_hull d₀ _) (A.node_mem_hull d₀ _) hxe)) 1
    · exact hfix x (hout x hxe) 1

namespace IsLegShift

variable {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hφ : IsLegShift E E' φ)
include hφ

/-- The segments of the resolutions go straight. -/
theorem image_segment (r : E.State) (e : Fin (E.resolution r).numEdges) :
    φ '' segment ℝ ((E.resolution r).tail e) ((E.resolution r).head e) =
      segment ℝ (φ ((E.resolution r).tail e)) (φ ((E.resolution r).head e)) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
  exact image_congr fun s hs => hφ.line _
    (fun e' he => E.isPlain_of_present r (he ▸ E.pieceThickness_pieceAt r e)) s hs

variable {c : Fin E.numCrossings} {k : Fin 8} {v : ℝ × ℝ} (h : IsLegCut E E' c k v)
include h

/-- Round an inner node the images run in the directions of the ladder of the cut diagram. -/
theorem exists_smul (d : Fin E.numCrossings) (d' : Fin E'.numCrossings) (e : (d : ℕ) = d')
    {i : Fin 8} (hi : 4 ≤ i) (l : Fin 3) :
    ∃ s : ℝ, 0 < s ∧ φ (E.node d (ladderAround i l)) - φ (E.node d i) =
      s • (E'.node d' (ladderAround i l) - E'.node d' i) := by
  rcases le_or_gt 4 (ladderAround i l) with hj | hj
  · exact ⟨1, one_pos, by rw [one_smul, hφ.node d d' e _ hj, hφ.node d d' e i hi]⟩
  rw [hφ.corner d _ hj, hφ.node d d' e i hi, h.corner d d' e _ hj]
  split_ifs with hdj
  · obtain ⟨rfl, hjk⟩ := hdj
    have key : ∀ (i : Fin 8) (l : Fin 3), 4 ≤ i → ladderAround i l < 4 →
        i = ladderAround i l + 4 := by decide
    have hik : i = k + 4 := hjk ▸ key i l hi hj
    subst hik
    have hmem := h.mem
    rw [openSegment_eq_image'] at hmem
    obtain ⟨θ, ⟨hθ₀, hθ₁⟩, hθ⟩ := hmem
    have hk := h.index_lt
    have key' : ∀ i : Fin 8, i < 4 → i + 4 ≠ i := by decide
    have hne := key' k hk
    rw [hjk, h.node_eq d d' e (k + 4), if_pos rfl,
      show legWeight k (k + 4) = 5 / 8 by simp [legWeight, hne], ← hθ]
    refine ⟨(1 + 5 * θ / 8) / (1 - 3 * θ / 8), div_pos (by positivity) (by linarith), ?_⟩
    set a := E.node d k
    set n := E.node d (k + 4)
    rw [show a - (n + (5 / 8 : ℝ) • (a + θ • (n - a) - a)) = (1 + 5 * θ / 8) • (a - n) by module,
      show a + θ • (n - a) - (n + (5 / 8 : ℝ) • (a + θ • (n - a) - a)) =
        (1 - 3 * θ / 8) • (a - n) by module, smul_smul, div_mul_cancel₀ _ (by linarith)]
  · exact ⟨1, one_pos, (one_smul ℝ _).symm⟩

/-- **The resolutions are renamed into their images.** -/
theorem isRenaming (r : E.State) :
    PlaneWeb.IsRenaming φ.toEquiv (E.resolution r)
      (imageWeb (E.resolution r) φ (hφ.image_segment r)) := by
  refine isRenaming_imageWeb _ φ _ (fun e => ?_) fun p a b e hab hbe hea => ?_
  · have hpl : ∀ e', E.pieceAt r e = .inl e' → E.IsPlain e' := fun e' he =>
      E.isPlain_of_present r (he ▸ E.pieceThickness_pieceAt r e)
    show φ ((1 / 2 : ℝ) • (E.pieceTail (E.pieceAt r e) + E.pieceHead (E.pieceAt r e))) =
      (1 / 2 : ℝ) • (φ (E.pieceTail (E.pieceAt r e)) + φ (E.pieceHead (E.pieceAt r e)))
    have hline := hφ.line _ hpl (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [lineMap_apply_module] at hline
    convert hline using 2 <;> module
  · obtain ⟨d, i, hi, rfl⟩ := exists_inner_of_three E r p hab hbe hea
    obtain ⟨x, hx⟩ := exists_farEnd_eq_around E r d hi a
    obtain ⟨y, hy⟩ := exists_farEnd_eq_around E r d hi b
    obtain ⟨z, hz⟩ := exists_farEnd_eq_around E r d hi e
    have hne : ∀ {x y : (E.resolution r).SegmentsAt (E.node d i)} {u w : Fin 3}, x ≠ y →
        (E.resolution r).farEnd x = E.node d (ladderAround i u) →
        (E.resolution r).farEnd y = E.node d (ladderAround i w) → u ≠ w := by
      rintro x y u w hxy hu hw rfl
      exact hxy ((E.resolution r).farEnd_injective (hu.trans hw.symm))
    let d' : Fin E'.numCrossings := Fin.cast h.numCrossings_eq.symm d
    obtain ⟨s₁, hs₁, e₁⟩ := hφ.exists_smul h d d' rfl hi x
    obtain ⟨s₂, hs₂, e₂⟩ := hφ.exists_smul h d d' rfl hi y
    obtain ⟨s₃, hs₃, e₃⟩ := hφ.exists_smul h d d' rfl hi z
    simp only [hx, hy, hz, e₁, e₂, e₃]
    rw [turnsLeft_smul_each hs₁ hs₂ hs₃]
    exact turnsLeft_around_iff E E' d d' hi (hne hab hx hy) (hne hbe hy hz) (hne hea hz hx)

omit h in
/-- An image with a subdivision by a resolution is a dual web. -/
theorem isDualWeb {r : E.State} {r' : E'.State}
    {p : Fin (E'.resolution r').numEdges →
      Fin (imageWeb (E.resolution r) φ (hφ.image_segment r)).numEdges}
    (hp : IsSubdivision (imageWeb (E.resolution r) φ (hφ.image_segment r)) (E'.resolution r') p) :
    IsDualWeb N (imageWeb (E.resolution r) φ (hφ.image_segment r)) :=
  ((hp.hasIntegralSplitting_iff N).2 (E'.hasIntegralSplitting_resolution N r')).isDualWeb

/-- The isomorphism of a resolution with that of the cut diagram with the same choices. -/
def shiftEquiv {r : E.State} {r' : E'.State}
    {p : Fin (E'.resolution r').numEdges →
      Fin (imageWeb (E.resolution r) φ (hφ.image_segment r)).numEdges}
    (hp : IsSubdivision (imageWeb (E.resolution r) φ (hφ.image_segment r)) (E'.resolution r') p) :
    StateSpace N ℤ (E.resolution r) ≃ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution r') :=
  renameEquiv (DrawnDiagram.isDualWeb_resolution E N r) (hφ.isDualWeb hp)
      (hφ.isRenaming h r) ≪≫ₗ hp.stateSpaceEquiv (N := N) (k := ℤ)

variable (hE : E.IsUncoloured) (hE' : E'.IsUncoloured)
include hE hE'

omit hE' in
/-- **The isomorphisms commute with the steps.** -/
theorem foamMap_stepFoam_shiftEquiv {d : Fin E.numCrossings} {d' : Fin E'.numCrossings}
    (e : (d : ℕ) = d') {r t : E.State} {r' t' : E'.State}
    {p : Fin (E'.resolution r').numEdges →
      Fin (imageWeb (E.resolution r) φ (hφ.image_segment r)).numEdges}
    (hp : IsSubdivision (imageWeb (E.resolution r) φ (hφ.image_segment r)) (E'.resolution r') p)
    {q : Fin (E'.resolution t').numEdges →
      Fin (imageWeb (E.resolution t) φ (hφ.image_segment t)).numEdges}
    (hq : IsSubdivision (imageWeb (E.resolution t) φ (hφ.image_segment t)) (E'.resolution t') q)
    (hu : E.IsStepAt d r t) (hu' : E'.IsStepAt d' r' t') :
    (StateSpace.foamMap N ℤ (E'.stepFoam hu')).comp
        (hφ.shiftEquiv (N := N) h hp).toLinearMap =
      (hφ.shiftEquiv (N := N) h hq).toLinearMap.comp
        (StateSpace.foamMap N ℤ (E.stepFoam hu)) := by
  classical
  have key : ∀ {P Q : Fin 4 → ℝ × ℝ} (hs : IsSquareStep (E.resolution r) (E.resolution t) P)
      (hs' : IsSquareStep (E'.resolution r') (E'.resolution t') Q), φ ∘ P = Q →
      φ (quadCentre P) = quadCentre Q →
      (∀ j, 0 < det2 (P (j + 1) - P j) (quadCentre P - P j) ↔
        0 < det2 (Q (j + 1) - Q j) (quadCentre Q - Q j)) →
      (∃ l x, unionTail (E.resolution r) (E.resolution t) x = P l ∧
        unionHead (E.resolution r) (E.resolution t) x = P (l + 1)) →
      (∃ l x, unionTail (E.resolution r) (E.resolution t) x = P (l + 1) ∧
        unionHead (E.resolution r) (E.resolution t) x = P l) →
      (StateSpace.foamMap N ℤ (membrane hs')).comp
          (hφ.shiftEquiv (N := N) h hp).toLinearMap =
        (hφ.shiftEquiv (N := N) h hq).toLinearMap.comp
          (StateSpace.foamMap N ℤ (membrane hs)) := by
    rintro P Q hs hs' rfl hC hturn ⟨l₁, x₁, a₁, b₁⟩ ⟨l₂, x₂, a₂, b₂⟩
    have hsm := isSquareStep_imageWeb φ (hφ.image_segment r) (hφ.image_segment t) hs hp hq hs'
    have hren := foamMap_comp_renameEquiv (DrawnDiagram.isDualWeb_resolution E N r)
      (DrawnDiagram.isDualWeb_resolution E N t) (hφ.isDualWeb (N := N) hp)
      (hφ.isDualWeb (N := N) hq) (hφ.isRenaming h r) (hφ.isRenaming h t) (membrane hs)
      (membrane hsm) (isRenamed_membrane hs hsm (hφ.isRenaming h r) (hφ.isRenaming h t)
        (fun _ => rfl) hC hturn)
    have hsub := hp.foamMap_membrane_comm (N := N) (k := ℤ) hq hsm hs'
      ⟨l₁, x₁, (union_imageWeb x₁).1.trans (congrArg φ a₁),
        (union_imageWeb x₁).2.1.trans (congrArg φ b₁)⟩
      ⟨l₂, x₂, (union_imageWeb x₂).1.trans (congrArg φ a₂),
        (union_imageWeb x₂).2.1.trans (congrArg φ b₂)⟩
    refine LinearMap.ext fun y => ?_
    have a₀ := LinearMap.congr_fun hren y
    have a₃ := LinearMap.congr_fun hsub (renameEquiv (DrawnDiagram.isDualWeb_resolution E N r)
      (hφ.isDualWeb hp) (hφ.isRenaming h r) y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at a₀ a₃
    simp only [shiftEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [a₃, a₀]
  have hlt : ∀ s : E.State, (s d : ℕ) < 2 := fun s => by
    have := (s d).2
    have e1 : E.leftColour d = 1 := hE _
    have e2 : E.rightColour d = 1 := hE _
    omega
  have := hlt r
  have := hlt t
  have hQ : ∀ a b f g : Fin 8, 4 ≤ a → 4 ≤ b → 4 ≤ f → 4 ≤ g →
      φ ∘ ![E.node d a, E.node d b, E.node d f, E.node d g] =
        ![E'.node d' a, E'.node d' b, E'.node d' f, E'.node d' g] := fun a b f g ha hb hf hg => by
    funext j
    fin_cases j
    exacts [hφ.node d d' e a ha, hφ.node d d' e b hb, hφ.node d d' e f hf, hφ.node d d' e g hg]
  by_cases hpos : E.IsPositive d
  · have hv : (r d : ℕ) = t d + 1 := (if_pos hpos).mp hu.2
    obtain ⟨i, hit, hih⟩ := E.exists_segment_of_piece t (x := .inr (d, 3))
      (by rw [E.pieceThickness_inr_of_one hE, show (t d : ℕ) = 0 by omega]; decide)
    obtain ⟨j, hjt, hjh⟩ := E.exists_segment_of_piece r (x := .inr (d, 5))
      (by rw [E.pieceThickness_inr_of_one hE, show (r d : ℕ) = 1 by omega]; decide)
    rw [DrawnDiagram.stepFoam, dif_pos ((h.positive d d' e).2 hpos), DrawnDiagram.stepFoam,
      dif_pos hpos]
    refine key _ _ (hQ 6 7 4 5 (by decide) (by decide) (by decide) (by decide)) ?_ (fun l => ?_)
      ⟨3, .inr i, hit, hih⟩ ⟨0, .inl j, hjt, hjh⟩
    · rw [(E.quadCentre_inner d).2, (E'.quadCentre_inner d').2]
      exact hφ.mid d d' e
    · exact iff_of_true (E.det2_inner_centre d l).2 (E'.det2_inner_centre d' l).2
  · have hv : (t d : ℕ) = r d + 1 := (if_neg hpos).mp hu.2
    obtain ⟨i, hit, hih⟩ := E.exists_segment_of_piece r (x := .inr (d, 3))
      (by rw [E.pieceThickness_inr_of_one hE, show (r d : ℕ) = 0 by omega]; decide)
    obtain ⟨j, hjt, hjh⟩ := E.exists_segment_of_piece t (x := .inr (d, 4))
      (by rw [E.pieceThickness_inr_of_one hE, show (t d : ℕ) = 1 by omega]; decide)
    rw [DrawnDiagram.stepFoam, dif_neg (mt (h.positive d d' e).1 hpos), DrawnDiagram.stepFoam,
      dif_neg hpos]
    refine key _ _ (hQ 5 4 7 6 (by decide) (by decide) (by decide) (by decide)) ?_ (fun l => ?_)
      ⟨0, .inr j, hjt, hjh⟩ ⟨3, .inl i, hit, hih⟩
    · rw [(E.quadCentre_inner d).1, (E'.quadCentre_inner d').1]
      exact hφ.mid d d' e
    · exact iff_of_false (E.det2_inner_centre d l).1.not_gt
        (E'.det2_inner_centre d' l).1.not_gt

omit hE hE' in
/-- The isomorphisms keep the degrees. -/
theorem shiftEquiv_mem_part {r : E.State} {r' : E'.State}
    {p : Fin (E'.resolution r').numEdges →
      Fin (imageWeb (E.resolution r) φ (hφ.image_segment r)).numEdges}
    (hp : IsSubdivision (imageWeb (E.resolution r) φ (hφ.image_segment r)) (E'.resolution r') p)
    {j : ℤ} {x : StateSpace N ℤ (E.resolution r)} :
    hφ.shiftEquiv (N := N) h hp x ∈ StateSpace.part N ℤ (E'.resolution r') j ↔
      x ∈ StateSpace.part N ℤ (E.resolution r) j := by
  unfold shiftEquiv
  rw [LinearEquiv.trans_apply, hp.stateSpaceEquiv_mem_part_iff,
    ← map_part_renameEquiv (DrawnDiagram.isDualWeb_resolution E N r) (hφ.isDualWeb hp)
      (hφ.isRenaming h r) j]
  exact ⟨fun ⟨y, hy, e⟩ => (renameEquiv _ _ (hφ.isRenaming h r)).injective e ▸ hy,
    fun hx => ⟨x, hx, rfl⟩⟩

/-- **The chain maps.**  Foams with the maps of the isomorphisms and of their inverses form chain
maps there and back. -/
theorem exists_maps
    (P : ∀ (r : E.State) (r' : E'.State), FoamBetween (E.resolution r) (E'.resolution r') → Prop)
    (Q : ∀ (r' : E'.State) (r : E.State), FoamBetween (E'.resolution r') (E.resolution r) → Prop)
    (hfoam : ∀ (r : E.State) (r' : E'.State), SameChoices r r' → ∃ (p : Fin
        (E'.resolution r').numEdges →
          Fin (imageWeb (E.resolution r) φ (hφ.image_segment r)).numEdges)
      (hp : IsSubdivision (imageWeb (E.resolution r) φ (hφ.image_segment r)) (E'.resolution r') p)
      (W : FoamBetween (E.resolution r) (E'.resolution r'))
      (W' : FoamBetween (E'.resolution r') (E.resolution r)), P r r' W ∧ Q r' r W' ∧
        StateSpace.foamMap N ℤ W = (hφ.shiftEquiv (N := N) h hp).toLinearMap ∧
        StateSpace.foamMap N ℤ W' = (hφ.shiftEquiv (N := N) h hp).symm.toLinearMap) :
    ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0),
      (∀ r r', ¬SameChoices r r' → f.component r r' = 0) ∧
      (∀ r r', SameChoices r r' →
        ∃ W, P r r' W ∧ f.component r r' = StateSpace.foamMap N ℤ W) ∧
      (∀ r' r, ¬SameChoices r' r → g.component r' r = 0) ∧
      ∀ r' r, SameChoices r' r →
        ∃ W', Q r' r W' ∧ g.component r' r = StateSpace.foamMap N ℤ W' := by
  choose p hp W W' hP hQ hW hW' using hfoam
  have symm : ∀ {r' : E'.State} {r : E.State}, SameChoices r' r → SameChoices r r' :=
    fun {r' r} er d d' e => (er d' d e.symm).symm
  obtain ⟨f, hf₀, hf⟩ := exists_numberedMap (N := N) hE hE' h.numCrossings_eq h.positive
    (fun r r' er => (hφ.shiftEquiv (N := N) h (hp r r' er)).toLinearMap)
    (fun d d' e r t r' t' er et hu hu' =>
      hφ.foamMap_stepFoam_shiftEquiv h hE e (hp r r' er) (hp t t' et) hu hu')
    (fun r r' er j x hx => (hφ.shiftEquiv_mem_part h (hp r r' er)).2 hx)
  obtain ⟨g, hg₀, hg⟩ := exists_numberedMap (N := N) hE' hE h.numCrossings_eq.symm
    (fun d' d e => (h.positive d d' e.symm).symm)
    (fun r' r er => (hφ.shiftEquiv (N := N) h (hp r r' (symm er))).symm.toLinearMap)
    (fun d' d e r' t' r t er et hu' hu => LinearMap.ext fun y => by
      have hc := LinearMap.congr_fun (hφ.foamMap_stepFoam_shiftEquiv h hE e.symm
        (hp r r' (symm er)) (hp t t' (symm et)) hu hu')
        ((hφ.shiftEquiv (N := N) h (hp r r' (symm er))).symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hc
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hc, LinearEquiv.symm_apply_apply])
    (fun r' r er j x hx => (hφ.shiftEquiv_mem_part h (hp r r' (symm er))).1
      (by simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hx))
  exact ⟨f, g, hf₀, fun r r' er => ⟨W r r' er, hP r r' er, (hf r r' er).trans (hW r r' er).symm⟩,
    hg₀, fun r' r er => ⟨W' r r' (symm er), hQ r r' (symm er),
      (hg r' r er).trans (hW' r r' (symm er)).symm⟩⟩

end IsLegShift

end FloerLinks.InnerMoves

end
