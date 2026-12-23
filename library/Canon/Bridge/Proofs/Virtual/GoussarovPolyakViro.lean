/-
Gauss diagrams, their moves and the virtual links of diagrams with virtual crossings.
-/
import Canon.Bridge.Proofs.Virtual.GaussMoves
import Canon.Lemmas.Links2.Proofs.Diagram.VirtualCode
import Canon.Lemmas.Virtual.Arrow.Deletion
import Canon.Lemmas.Virtual.Arrow.Neighbours
import Canon.Lemmas.Virtual.Word.GaussMoves

/-!
# The theorem of Goussarov, Polyak and Viro

A virtual link diagram has a Gauss diagram, in which its virtual crossings are passed unnoticed.
Two virtual link diagrams represent the same virtual link exactly when their Gauss diagrams are
joined by Reidemeister moves.

## Main results

* `Canon.GaussDiagram.isMove_iff_step`: the moves of Gauss diagrams are the moves of their codes.
* `Virtual.equivalent_iff_isVirtuallyEquivalent`: the theorem of Goussarov, Polyak and Viro.
-/

open Function Reidemeister Virtual Virtual.Arrow
open Published2.Links.Diagram (eq_map_iff)

namespace Reidemeister.GaussCode

/-- The moves of codes do not depend on the names of the crossings. -/
theorem Step.congr {C C' D D' : Type*} [DecidableEq C] [DecidableEq D] {G : GaussCode C}
    {G' : GaussCode C'} {H : GaussCode D} {H' : GaussCode D'} (h : G.Step G') (hG : G.Iso H)
    (hG' : G'.Iso H') : H.Step H' := by
  obtain ⟨e, rfl⟩ := hG
  have key : ∀ (l : List C) (f : C' → C), G'.Embeds (G.killList l) f →
      (∀ b, b ∈ l ↔ ∀ c, f c ≠ b) → ∃ g : D' → D, H'.Embeds ((G.map e).killList (l.map e)) g ∧
        ∀ b, b ∈ l.map e ↔ ∀ c, g c ≠ b := fun l f hf hl => by
    obtain ⟨e', he'⟩ := hG'.symm
    have h' := embeds_map H' e'
    rw [← he'] at h'
    refine ⟨_, (h'.trans hf).trans ((embeds_map G e).killList l), fun b => ?_⟩
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [List.mem_map_of_injective e.injective, hl, e'.forall_congr_left]
    simp
  rcases h with h | ⟨x, f, hx, he, hf⟩ | ⟨x, y, f, hxy, he, hf⟩ | ⟨x, y, z, dT, dM, dB, hT, h⟩
  · exact .inl (.trans (.symm ⟨e, rfl⟩) (h.trans hG'))
  · obtain ⟨g, hg, hr⟩ := key [x] f he (by simpa using hf)
    exact .inr (.inl ⟨e x, g, by simpa [IsKink, Prod.ext_iff] using hx, hg, by simpa using hr⟩)
  · obtain ⟨g, hg, hr⟩ := key [x, y] f he (by simpa using hf)
    exact .inr (.inr (.inl ⟨e x, e y, g, by simpa [IsBigon, Prod.ext_iff] using hxy, hg,
      by simpa using hr⟩))
  · refine .inr (.inr (.inr ⟨e x, e y, e z, dT, dM, dB, ?_, ?_⟩))
    · simpa [IsTriangle, Prod.ext_iff] using hT
    · rw [triangleFlip_map]
      exact .trans (.symm ⟨e, rfl⟩) (h.trans hG')

end Reidemeister.GaussCode

namespace Canon.GaussDiagram

variable {G H : GaussDiagram}

/-- The signed Gauss code of a Gauss diagram: the tail of an arrow is the passage of the upper
strand. -/
abbrev signedCode (G : GaussDiagram) : GaussCode (Fin G.numArrows) :=
  ⟨G.next, G.isPositive, G.numEmptyCircles⟩

/-- The circles of a Gauss diagram are the components of its code. -/
theorem componentCount_signedCode (G : GaussDiagram) :
    componentCount G.signedCode = G.numCircles := by
  rw [componentCount, numCircles_eq_card_quotient, Diagram.numCycles_eq_natCard]
  refine congrArg (· + G.numEmptyCircles) (Nat.card_congr (Quotient.congr (Equiv.refl _) ?_))
  intro x y
  refine Iff.trans ?_ circleSetoid_iff.symm
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Equiv.Perm.SameCycle.exists_pow_eq' h
    exact ⟨k, by rw [← Equiv.Perm.coe_pow]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hk⟩

/-- Erasing arrows is deleting crossings of the code. -/
theorem isErasure_iff_embeds {S : Finset (Fin G.numArrows)} {cs : List (Fin G.numArrows)}
    (hcs : cs.Nodup) (hS : ∀ a, a ∈ S ↔ a ∈ cs) : G.IsErasure H S ↔
      ∃ f, H.signedCode.Embeds (G.signedCode.killList cs) f ∧ ∀ a, a ∈ cs ↔ ∀ b, f b ≠ a := by
  constructor
  · rintro ⟨hc, e, he, hs, hn⟩
    have hrange : ∀ a, a ∈ cs ↔ ∀ b, e b ≠ a := fun a => by
      rw [← hS, ← not_iff_not, ← he]
      simp
    refine ⟨e, (GaussCode.embeds_killList_iff hcs e.injective hrange).2 ⟨hs, fun p => ?_, ?_⟩,
      hrange⟩
    · obtain ⟨k, hk, hk', hj⟩ := hn p
      exact ⟨k, hk, hk', fun j h0 h1 => (hS _).1 (hj j h0 h1)⟩
    · rw [componentCount_signedCode, componentCount_signedCode, hc]
  · rintro ⟨f, h, hrange⟩
    obtain ⟨hs, hn, hc⟩ := (GaussCode.embeds_killList_iff hcs h.1 hrange).1 h
    rw [componentCount_signedCode, componentCount_signedCode] at hc
    refine ⟨hc, ⟨f, h.1⟩, fun a => ?_, hs, fun p => ?_⟩
    · rw [hS, hrange]
      simp
    · obtain ⟨k, hk, hk', hj⟩ := hn p
      exact ⟨k, hk, hk', fun j h0 h1 => (hS _).2 (hj j h0 h1)⟩

/-- Isomorphic Gauss diagrams are those whose codes differ by a renaming. -/
theorem isIso_iff_iso : G.IsIso H ↔ G.signedCode.Iso H.signedCode :=
  ⟨fun ⟨he, e, h⟩ => ⟨e, eq_map_iff.2 ⟨he, h⟩⟩,
    fun ⟨e, h⟩ => ⟨(eq_map_iff.1 h).1, e, (eq_map_iff.1 h).2⟩⟩

/-- The first move deletes a kink of the code. -/
theorem isFirstMove_iff_isKink : G.IsFirstMove H ↔ ∃ x f, G.signedCode.IsKink x ∧
    H.signedCode.Embeds (G.signedCode.kill x) f ∧ ∀ a, a = x ↔ ∀ b, f b ≠ a := by
  have key : ∀ x, G.IsErasure H {x} ↔ ∃ f, H.signedCode.Embeds (G.signedCode.kill x) f ∧
      ∀ a, a = x ↔ ∀ b, f b ≠ a := fun x => by
    simpa using isErasure_iff_embeds (H := H) (S := {x}) (List.nodup_singleton x) (by simp)
  constructor
  · rintro ⟨x, b, hb, h⟩
    obtain ⟨f, hf, hx⟩ := (key x).1 h
    exact ⟨x, f, by cases b; exacts [.inr hb, .inl hb], hf, hx⟩
  · rintro ⟨x, f, hk, hf, hx⟩
    have h := (key x).2 ⟨f, hf, hx⟩
    exact ⟨x, hk.elim (fun hk => ⟨true, hk, h⟩) fun hk => ⟨false, hk, h⟩⟩

/-- The second move deletes a bigon of the code. -/
theorem isSecondMove_iff_isBigon : G.IsSecondMove H ↔ ∃ x y f, G.signedCode.IsBigon x y ∧
    H.signedCode.Embeds ((G.signedCode.kill y).kill x) f ∧ ∀ a, (a = x ∨ a = y) ↔ ∀ b, f b ≠ a := by
  have key : ∀ x y, x ≠ y → (G.IsErasure H {x, y} ↔ ∃ f,
      H.signedCode.Embeds ((G.signedCode.kill y).kill x) f ∧ ∀ a, (a = x ∨ a = y) ↔ ∀ b, f b ≠ a) :=
    fun x y h => by
      simpa using isErasure_iff_embeds (H := H) (S := {x, y}) (cs := [x, y]) (by simp [h]) (by simp)
  constructor
  · rintro ⟨x, y, hxy, hs, hT, hB, h⟩
    rcases hT with hT | hT
    · obtain ⟨f, hf, hx⟩ := (key x y hxy).1 h
      exact ⟨x, y, f, ⟨hxy, hs, hT, hB⟩, hf, hx⟩
    · rw [Finset.pair_comm] at h
      obtain ⟨f, hf, hx⟩ := (key y x hxy.symm).1 h
      exact ⟨y, x, f, ⟨hxy.symm, hs.symm, hT, hB.symm⟩, hf, hx⟩
  · rintro ⟨x, y, f, ⟨hxy, hs, hT, hB⟩, hf, hx⟩
    exact ⟨x, y, hxy, hs, .inl hT, hB, (key x y hxy).2 ⟨f, hf, hx⟩⟩

/-- The third move exchanges the passages along the sides of a triangle of the code. -/
theorem isThirdMove_iff_isTriangle : G.IsThirdMove H ↔ ∃ x y z dT dM dB,
    G.signedCode.IsTriangle x y z dT dM dB ∧
      (G.signedCode.triangleFlip x y z).Iso H.signedCode := by
  have hs : ∀ oT oM oB sx sy sz : Bool, ((oM = oB ↔ sx = sy) ∧ (oT = oM ↔ sy = sz)) ↔
      ((sx != sy) = ((!oM) != !oB)) ∧ ((sx != sz) = ((!oT) != !oB)) := by decide
  have hn : ∀ (o : Bool) (p q : Prop), (if o then p else q) ↔ if !o then q else p := fun o p q => by
    cases o <;> rfl
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, oT, oM, oB, hT, hM, hB, h1, h2, h⟩
    have h' := (hs _ _ _ _ _ _).1 ⟨h1, h2⟩
    exact ⟨x, y, z, !oT, !oM, !oB, ⟨hxy, hxz, hyz, (hn _ _ _).1 hT, (hn _ _ _).1 hM,
      (hn _ _ _).1 hB, h'.1, h'.2⟩, isIso_iff_iso.1 h⟩
  · rintro ⟨x, y, z, dT, dM, dB, ⟨hxy, hxz, hyz, hT, hM, hB, h1, h2⟩, h⟩
    have h' := (hs (!dT) (!dM) (!dB) (G.isPositive x) (G.isPositive y) (G.isPositive z)).2
      (by simpa using ⟨h1, h2⟩)
    exact ⟨x, y, z, hxy, hyz, hxz, !dT, !dM, !dB, (hn _ _ _).1 hT, (hn _ _ _).1 hM,
      (hn _ _ _).1 hB, h'.1, h'.2, isIso_iff_iso.2 h⟩

/-- The moves of Gauss diagrams are the moves of their codes. -/
theorem isMove_iff_step : G.IsIso H ∨ G.IsFirstMove H ∨ G.IsSecondMove H ∨ G.IsThirdMove H ↔
    G.signedCode.Step H.signedCode :=
  or_congr isIso_iff_iso (or_congr isFirstMove_iff_isKink
    (or_congr isSecondMove_iff_isBigon isThirdMove_iff_isTriangle))

end Canon.GaussDiagram

namespace Virtual

open Canon.GaussDiagram SharedLemmas.CodeRealisation

variable {X Y : OrientedDiagram} {G H : Canon.GaussDiagram}

/-- Every virtual link diagram has a Gauss diagram. -/
theorem exists_signedCode_iso (X : OrientedDiagram) :
    ∃ G : Canon.GaussDiagram, G.signedCode.Iso (diagramCode X) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.ClassicalCrossing
  exact ⟨⟨n, ((diagramCode X).map e).loops, ((diagramCode X).map e).nxt,
    ((diagramCode X).map e).sgn⟩, GaussCode.Iso.symm ⟨e, rfl⟩⟩

/-- Diagrams whose Gauss diagrams are joined by moves represent the same virtual link. -/
theorem equivalent_of_isVirtuallyEquivalent (h : G.IsVirtuallyEquivalent H)
    (hX : G.signedCode.Iso (diagramCode X)) (hY : H.signedCode.Iso (diagramCode Y)) :
    X.Equivalent Y := by
  induction h generalizing X Y with
  | rel A B h => exact equivalent_of_step (isMove_iff_step.1 h) hX hY
  | refl A => exact equivalent_of_iso_diagramCode (hX.symm.trans hY)
  | symm A B _ ih => exact .symm _ _ (ih hY hX)
  | trans A B C _ _ ih ih' =>
    obtain ⟨Z, e, he⟩ := exists_diagramCode_eq_map B.signedCode
    exact .trans _ _ _ (ih hX ⟨e, he⟩) (ih' ⟨e, he⟩ hY)

/-- Diagrams of the same virtual link have Gauss diagrams that are joined by moves. -/
theorem isVirtuallyEquivalent_of_equivalent (h : X.Equivalent Y)
    (hX : G.signedCode.Iso (diagramCode X)) (hY : H.signedCode.Iso (diagramCode Y)) :
    G.IsVirtuallyEquivalent H := by
  induction h generalizing G H with
  | rel U V h =>
    rcases step_diagramCode_of_move h with h | h
    · exact .rel _ _ (isMove_iff_step.2 (h.congr hX.symm hY.symm))
    · exact .symm _ _ (.rel _ _ (isMove_iff_step.2 (h.congr hY.symm hX.symm)))
  | refl U => exact .rel _ _ (.inl (isIso_iff_iso.2 (hX.trans hY.symm)))
  | symm U V _ ih => exact .symm _ _ (ih hY hX)
  | trans U V W _ _ ih ih' =>
    obtain ⟨K, hK⟩ := exists_signedCode_iso V
    exact .trans _ _ _ (ih hX hK) (ih' hK hY)

/-- **The theorem of Goussarov, Polyak and Viro.**  Two virtual link diagrams represent the same
virtual link exactly when their Gauss diagrams are joined by Reidemeister moves. -/
theorem equivalent_iff_isVirtuallyEquivalent (hX : G.signedCode.Iso (diagramCode X))
    (hY : H.signedCode.Iso (diagramCode Y)) : X.Equivalent Y ↔ G.IsVirtuallyEquivalent H :=
  ⟨fun h => isVirtuallyEquivalent_of_equivalent h hX hY,
    fun h => equivalent_of_isVirtuallyEquivalent h hX hY⟩

end Virtual
