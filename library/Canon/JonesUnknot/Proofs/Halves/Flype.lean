/-
A crossing is moved from one side of a disc with four ends to the other.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype.TwistedHalves
import Canon.JonesUnknot.Proofs.Halves.Flype.TwistedPart
import Canon.JonesUnknot.Proofs.Halves.OrientedHalves
import Canon.JonesUnknot.Proofs.Halves.SweepDisc
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# The flype

A disc of a knot diagram with four arcs on its rim and a crossing of two of these arcs may be turned
over together, and then the crossing lies on the other two arcs.  In diagrams with the least number
of crossings this replaces one disc by another, since the half twist of the two arcs is pushed
through the disc.

## Main results

* `RefinedNotions.JonesUnknot.Disc.IsGrown.isTwisted`: a half twist is pushed through a disc.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.flype`: the flype.
* `RefinedNotions.JonesUnknot.isRelation_flype`: the flype in letters.
-/

open Canon Diagram RefinedNotions.PassMove RefinedNotions.HalfTwist
open scoped Manifold

namespace RefinedNotions.JonesUnknot

namespace Disc

variable {A B T : Disc} {b : Bool}

/-- A half twist is pushed through a disc. -/
theorem IsGrown.isTwisted {D : LinkDiagram} {hD : D.IsPlanar} {φ : ℕ → Fin D.numCrossings × Fin 4}
    {m : ℕ} (hT : T.IsGrown m) (h : T.IsPlaced (PD.ofUnoriented D.toUnorientedDiagram hD) φ)
    {w : List (Fin D.numCrossings × Bool)} (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {d : Fin D.numCrossings} (hd : ∀ c < T.size, (φ (4 * c)).1 ≠ d)
    {x y : Fin D.numCrossings × Fin 4} {Y : List (Fin D.numCrossings × Fin 4)}
    (hx : T.rim.map φ = D.edge x :: D.edge y :: Y) (h0 : IsTwisted D b w d {d} [x, y]) :
    ∃ S : Finset (Fin D.numCrossings), (∀ c, c ∈ S ↔ c = d ∨ ∃ i < T.size, (φ (4 * i)).1 = c) ∧
      IsTwisted D b w d S Y.reverse := by
  let p : Set (Fin D.numCrossings) → List (Fin D.numCrossings × Fin 4) → Prop := fun S L =>
    ∃ F : Finset (Fin D.numCrossings), (∀ c, c ∈ F ↔ c ∈ S) ∧ IsTwisted D b w d F L
  have hjoin : ∀ (S : Set (Fin D.numCrossings)) (A : List (Fin D.numCrossings × Fin 4)) x C,
      (D.edge x).1 ∉ S → p S (A ++ x :: C) → p (insert (D.edge x).1 S)
        (A ++ ([((D.edge x).1, (D.edge x).2 + 3), ((D.edge x).1, (D.edge x).2 + 2),
          ((D.edge x).1, (D.edge x).2 + 1)] ++ C)) := by
    rintro S A x C hx ⟨F, hF, h⟩
    exact ⟨insert (D.edge x).1 F, fun c => by simp [hF], h.join hw fun h => hx ((hF _).1 h)⟩
  obtain ⟨F, hF, hs⟩ := hT.sweep (P := PD.ofUnoriented D.toUnorientedDiagram hD) h (p := p) hjoin
    (fun S A x C ⟨F, hF, h⟩ => ⟨F, hF, h.cap hw⟩) (S := {d}) (A := []) (B := []) (X := [])
    (Set.disjoint_singleton_left.2 fun ⟨c, hc, e⟩ => hd c hc e) (xs := [y]) hx
    ⟨{d}, fun c => Finset.mem_singleton, h0⟩
  have e : [] ++ ((Y ++ []).reverse ++ []) = Y.reverse := by simp
  exact ⟨F, hF, e ▸ hs⟩

/-- **The flype**, in one direction. -/
theorem _root_.RefinedNotions.JonesUnknot.Draws.flype
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
    (h : Draws K (T.attach 2 b) B) (hT : T.IsGrown m) (h4 : T.rim.length = 4) :
    Draws K ((T.turnOver.attach 2 b).rotate 2) B := by
  obtain ⟨K', hK', D, hD, φ, ψ, -, hK, hh, hmin⟩ := h.exists_linkDiagram 0
  suffices h : Draws K' ((T.turnOver.attach 2 b).rotate 2) B by
    rcases hK' with e | e
    exacts [e ▸ h, K.reverse_reverse ▸ e ▸ h.reverse]
  obtain ⟨t₀, t₁, t₂, t₃, hl⟩ : ∃ t₀ t₁ t₂ t₃, T.rim = [t₀, t₁, t₂, t₃] := by
    match T.rim, h4 with
    | [t₀, t₁, t₂, t₃], _ => exact ⟨t₀, t₁, t₂, t₃, rfl⟩
  obtain ⟨h1, h2, h3, h5, h6⟩ :=
    (isPlaced_attach_iff hT.isWellFormed (by norm_num) (by simp [hl])).1 hh.left
  -- the word of the diagram
  have hc : D.gaussDiagram.numCircles = 1 := by
    obtain ⟨L, -, hL⟩ := hK
    exact D.numCircles_gaussDiagram.trans ((PD.isDiagramOf_iff_represents.1 hL).of_isIso
      (D.isIso_toLinkDiagram_ofUnoriented hD)).numComponents_eq
  obtain ⟨l, hl', hm, he⟩ := exists_visits hc ((φ 0).1, true)
  have hw : IsOfWord D.gaussDiagram (((φ 0).1, true) :: l) D.isPositive id :=
    ⟨hl', Function.injective_id, fun v => iff_of_true (hm v) ⟨v.1, rfl⟩, fun _ => rfl,
      fun v => congrArg (· v) he, hc⟩
  -- the half twist is pushed through the disc
  have h6' : [φ (4 * T.size), φ (4 * T.size + 1)] = [D.edge (φ t₁), D.edge (φ t₀)] := by
    rw [hl] at h6
    exact h6
  simp only [List.cons.injEq, and_true] at h6'
  have hm : T.rim.map φ =
      D.edge (φ (4 * T.size + 1)) :: D.edge (φ (4 * T.size)) :: [φ t₂, φ t₃] := by
    rw [hl, h6'.1, h6'.2, D.edge_edge, D.edge_edge]
    rfl
  have h0 : IsTwisted D b (((φ 0).1, true) :: l) (φ (4 * T.size)).1 {(φ (4 * T.size)).1}
      [φ (4 * T.size + 1), φ (4 * T.size)] := by
    have key : ∀ k : Fin 4, k = k + 1 + 3 ∧ (decide (k + 1 = 1 ∨ k + 1 = 3) == true) =
      (![false, true, false, true] : Fin 4 → Bool) (k + 1) := by decide
    have h := h3 1 (by norm_num)
    have hb : (D.visitOfSlot ((φ (4 * T.size)).1, (φ (4 * T.size)).2 + 1)).2 = b :=
      (key _).2.symm.trans
        ((congrArg (PD.ofUnoriented D.toUnorientedDiagram hD).isOver h).symm.trans h5)
    have := isTwisted_start hw (φ (4 * T.size)).1 ((φ (4 * T.size)).2 + 1)
    rw [hb, ← (key _).1] at this
    rw [h]
    exact this
  obtain ⟨S, hS, hs⟩ := hT.isTwisted h1 hw h2 hm h0
  have hne : φ t₃ ≠ φ t₂ := by simpa using hs.nodup
  obtain ⟨G, e, hG, hn⟩ := exists_isOfWord_numArrows_eq (o := b) (d := (φ (4 * T.size)).1) (S := S)
    hw hne
  exact draws_of_isVirtuallyEquivalent hK hmin (hs.isVirtuallyEquivalent hG) hn.le
    (hh.exists_of_twistedWord hT.isWellFormed hl hw rfl hS hG hne hn)

/-- A crossing on two ends of a disc that is turned over, seen from behind. -/
theorem turnOver_attach_turnOver (hA : A.IsWellFormed) (h4 : A.rim.length = 4) (b : Bool) :
    ((A.turnOver.attach 2 b).rotate 2).turnOver ≈ (A.rotate 2).attach 2 b := by
  have h := A.length_rim_turnOver.trans h4
  have e := rotate_equiv (turnOver_attach (r := 2) hA.turnOver (by norm_num) (by norm_num)
    (by lia) b) 2
  have e₁ : (A.turnOver.attach 2 b).rim.length = 4 := by rw [length_rim_attach, h]
  have e₂ : ((A.rotate 2).attach 2 (b ^^ false)).rotate 4 = (A.rotate 2).attach 2 b := by
    rw [Bool.xor_false]
    exact rotate_eq_self _ (by rw [length_rim_attach, length_rim_rotate, h4])
  rw [h, turnOver_turnOver, rotate_rotate] at e
  rw [turnOver_rotate, e₁, ← e₂]
  exact e

/-- **The flype.**  A crossing on two ends of a disc with four ends may be moved to the other two
ends when the disc is turned over. -/
theorem IsGrown.flype {m : ℕ} (hT : T.IsGrown m) (h4 : T.rim.length = 4) (b : Bool) :
    T.attach 2 b ≈ ((T.rotate 2).attach 2 b).turnOver := by
  have key : ∀ {T : Disc}, T.IsGrown m → T.rim.length = 4 → ∀ {K B}, Draws K (T.attach 2 b) B →
      Draws K ((T.rotate 2).attach 2 b).turnOver B := fun {T} hT h4 {K B} h => by
    have e := turnOver_equiv (turnOver_attach_turnOver hT.isWellFormed h4 b)
    rw [turnOver_turnOver] at e
    exact (h.flype hT h4).congr e (Setoid.refl _)
  refine ⟨?_, fun K B => ⟨key hT h4, fun h => ?_⟩⟩
  · rw [length_rim_turnOver, length_rim_attach, length_rim_attach, length_rim_rotate]
  · have h1 := h.turnOver
    rw [turnOver_turnOver] at h1
    have h2 := (key (hT.rotate 2) ((T.length_rim_rotate 2).trans h4) h1).turnOver
    rwa [turnOver_turnOver, turnOver_turnOver, rotate_rotate, T.rotate_eq_self (by rw [h4])] at h2

end Disc

open Disc

/-- The flype in letters. -/
theorem isRelation_flype {g : ℕ} (hg : g % 6 / 2 = 1) :
    IsRelation 4 [] g [(g + 12) % 24] 2 := fun A m hA h4 => by
  refine ⟨⟨by lia, trivial⟩, ⟨by omega, trivial⟩, fun _ => ?_, fun h => by lia⟩
  have h := (hA.rotate (g / 6)).flype ((A.length_rim_rotate _).trans h4) (g % 2 == 1)
  rw [rotate_rotate] at h
  have e₁ : (g + 12) % 24 / 6 = (g / 6 + 2) % A.rim.length := by
    rw [h4]
    omega
  have e₂ : (g + 12) % 24 % 6 = g % 6 := by omega
  have e₃ : (g + 12) % 24 % 2 = g % 2 := by omega
  have e₄ : ∀ X : Disc, X.turn 2 = X.turnOver := fun X => X.turnOver.rotate_eq_self (dvd_zero _)
  change A.act g ≈ (A.act _).turn 2
  rw [act, act, e₁, e₂, e₃, hg, rotate_mod, e₄]
  exact h

end RefinedNotions.JonesUnknot
