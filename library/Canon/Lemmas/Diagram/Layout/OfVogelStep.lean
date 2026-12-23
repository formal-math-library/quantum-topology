/-
The two sides of a Vogel step as layouts of one frame.
-/
import Canon.Lemmas.Diagram.Layout.OfSubdivision
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.Vogel.DefectArcs

/-!
# A Vogel step on layouts

In a diagram of the pushed code each of the two arcs of the defect passes through both new
crossings, and nothing else is new.  So this diagram is a layout of the frame of the old code in
which the two arcs are free, the pushed one ranked above the other exactly when it passes over.
As the two arcs do not separate, a spanning forest avoids both.

## Main results

* `Diagram.PD.exists_layouts_of_isVogelStep`: diagrams of the two sides of a Vogel step are
  layouts of one frame whose forest spans, over links equivalent to the given ones.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

namespace PD

variable {k : ℕ}

namespace IsDefectPair

variable {P : PD} {o : P.Orientation} {x e : P.Dart} (h : P.IsDefectPair o x e) (ov : Bool)

/-- An old dart and a dart at a new crossing are different. -/
theorem old_ne_new {z : (h.push ov).Dart}
    (hz : (∃ i, z = h.near ov i) ∨ ∃ i, z = h.far ov i) (d : P.Dart) : z ≠ h.old ov d := by
  intro he
  have := congrArg (fun w : (h.push ov).Dart => (w.1 : ℕ)) he
  have hd := d.1.isLt
  rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [old, near, far, liftDart] at this <;> omega

/-- The two strands of the defect in the pushed code: the arc of each now passes through two new
darts, which are over exactly as the move says, and every new dart is one of them or opposite. -/
theorem exists_strands :
    ∃ (d : Bool → P.Dart) (z : Bool → Bool → (h.push ov).Dart),
      (d false = x ∨ d false = P.edge x) ∧ (d true = e ∨ d true = P.edge e) ∧
      (∀ b, o.out (d b) = true ∧ (h.push ov).edge (h.old ov (d b)) = z b false ∧
        (h.push ov).edge ((h.push ov).opp (z b false)) = z b true ∧
        (h.push ov).edge ((h.push ov).opp (z b true)) = h.old ov (P.edge (d b))) ∧
      (∀ b i d', z b i ≠ h.old ov d' ∧ (h.push ov).opp (z b i) ≠ h.old ov d') ∧
      (∀ b i, (h.push ov).isOver (z b i) = (b != ov) ∧
        (h.push ov).isOver ((h.push ov).opp (z b i)) = (b != ov)) ∧
      ∀ w, (∀ d', w ≠ h.old ov d') → ∃ b i, w = z b i ∨ w = (h.push ov).opp (z b i) := by
  have hno : ∀ i, (h.push ov).opp (h.near ov i) = h.near ov (i + 2) := fun i => rfl
  have hfo : ∀ i, (h.push ov).opp (h.far ov i) = h.far ov (i + 2) := fun i => rfl
  have hnov : ∀ i, (h.push ov).isOver (h.near ov i) = (decide (i = 1 ∨ i = 3) == !ov) := fun i =>
    insertBigon_isOver_last _ _ _ _ _ _ i
  have hfov : ∀ i, (h.push ov).isOver (h.far ov i) = (decide (i = 1 ∨ i = 3) == ov) := fun i =>
    insertBigon_isOver_inner _ _ _ _ _ _ i
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := zmod_four_cases
  have h2 : (0 : ZMod 4) + 2 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧
      (3 : ZMod 4) + 2 = 1 := by decide
  obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
  obtain ⟨f0, f1, f2, f3⟩ := h.edge_far ov
  cases ho : o.out x
  · refine ⟨fun b => bif b then P.edge e else P.edge x,
      fun b i => bif b then bif i then h.far ov 0 else h.near ov 1
        else bif i then h.near ov 2 else h.far ov 3, Or.inr rfl, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      · refine ⟨by simp [o.out_edge, ho], h.edge_old_left' ov, ?_, ?_⟩ <;>
          simp [hfo, hno, h2, f1, n0, P.edge_edge]
      · refine ⟨by simp [o.out_edge, ← h.2.1, ho], h.edge_old_right ov, ?_, ?_⟩ <;>
          simp [hfo, hno, h2, n3, f2, P.edge_edge]
    · rintro (_ | _) (_ | _) d' <;>
        refine ⟨h.old_ne_new ov ?_ d', h.old_ne_new ov ?_ d'⟩ <;> simp [hno, hfo]
    · rintro (_ | _) (_ | _) <;> simp [hno, hfo, hnov, hfov, h2] <;> cases ov <;> decide
    · intro w hw
      rcases h.dart_cases ov w with ⟨d', rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact absurd rfl (hw d')
      · rcases h4 i with rfl | rfl | rfl | rfl
        exacts [⟨false, true, Or.inr (by simp [hno, h2])⟩, ⟨true, false, Or.inl rfl⟩,
          ⟨false, true, Or.inl rfl⟩, ⟨true, false, Or.inr (by simp [hno, h2])⟩]
      · rcases h4 i with rfl | rfl | rfl | rfl
        exacts [⟨true, true, Or.inl rfl⟩, ⟨false, false, Or.inr (by simp [hfo, h2])⟩,
          ⟨true, true, Or.inr (by simp [hfo, h2])⟩, ⟨false, false, Or.inl rfl⟩]
  · refine ⟨fun b => bif b then e else x,
      fun b i => bif b then bif i then h.near ov 3 else h.far ov 2
        else bif i then h.far ov 1 else h.near ov 0, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      · refine ⟨ho, h.edge_old_left ov, ?_, ?_⟩ <;> simp [hfo, hno, h2, n2, f3]
      · refine ⟨h.2.1 ▸ ho, h.edge_old_right' ov, ?_, ?_⟩ <;> simp [hfo, hno, h2, f0, n1]
    · rintro (_ | _) (_ | _) d' <;>
        refine ⟨h.old_ne_new ov ?_ d', h.old_ne_new ov ?_ d'⟩ <;> simp [hno, hfo]
    · rintro (_ | _) (_ | _) <;> simp [hno, hfo, hnov, hfov, h2] <;> cases ov <;> decide
    · intro w hw
      rcases h.dart_cases ov w with ⟨d', rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact absurd rfl (hw d')
      · rcases h4 i with rfl | rfl | rfl | rfl
        exacts [⟨false, false, Or.inl rfl⟩, ⟨true, true, Or.inr (by simp [hno, h2])⟩,
          ⟨false, false, Or.inr (by simp [hno, h2])⟩, ⟨true, true, Or.inl rfl⟩]
      · rcases h4 i with rfl | rfl | rfl | rfl
        exacts [⟨true, false, Or.inr (by simp [hfo, h2])⟩, ⟨false, true, Or.inl rfl⟩,
          ⟨true, false, Or.inl rfl⟩, ⟨false, true, Or.inr (by simp [hfo, h2])⟩]

/-- **The pushed code subdivides the code at the two arcs of the defect.** -/
theorem exists_isSubdivision :
    ∃ (d : Bool → P.Dart) (z : Bool → Bool → (h.push ov).Dart),
      (d false = x ∨ d false = P.edge x) ∧ (d true = e ∨ d true = P.edge e) ∧
      IsSubdivision o (h.pushOrientation ov) (fun c => c.castSucc.castSucc) d z ov := by
  obtain ⟨d, z, hdx, hde, hchain, hnew, hzov, hcover⟩ := h.exists_strands ov
  refine ⟨d, z, hdx, hde, fun a b hab => Fin.castSucc_inj.1 (Fin.castSucc_inj.1 hab),
    fun a => h.out_old ov a, fun a => insertBigon_isOver_liftDart _ _ _ _ _ _ a,
    fun a ha hda => ?_, hchain, ?_, fun b i a hfst => (hnew b i (a, (z b i).2)).1 ?_,
    fun b i => (hzov b i).1, fun w hw => hcover w fun d' hd' => hw d'.1 (congrArg Prod.fst hd')⟩
  · have hne : ∀ b w, (d b = w ∨ d b = P.edge w) → a ≠ w ∧ a ≠ P.edge w := by
      intro b w hb
      have hob := (hchain b).1
      rcases hb with hb | hb <;> refine ⟨fun haw => ?_, fun haw => ?_⟩ <;>
        rw [hb] at hob <;> rw [haw] at ha
      · exact hda b (hb.trans haw.symm)
      · rw [o.out_edge, hob] at ha
        simp at ha
      · rw [o.out_edge, ha] at hob
        simp at hob
      · exact hda b (hb.trans haw.symm)
    obtain ⟨h1, h2⟩ := hne false x hdx
    obtain ⟨h3, h4⟩ := hne true e hde
    exact h.edge_old ov h1 h2 h3 h4
  · intro hb
    rcases hdx with hx | hx <;> rcases hde with he | he <;> rw [hx, he] at hb
    · exact h.left_ne_right hb
    · exact h.ne_edge hb
    · exact h.ne_edge (by rw [← P.edge_edge x, hb])
    · exact h.edge_left_ne hb
  · exact Prod.ext hfst rfl

end IsDefectPair

/-- **The two sides of a Vogel step are layouts of one frame**, with a spanning forest, over links
equivalent to the given ones. -/
theorem exists_layouts_of_isVogelStep {X Y : Σ D : PD, D.Orientation} (hXY : IsVogelStep X Y)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : X.1.IsDiagramOf X.2 L) (hL' : Y.1.IsDiagramOf Y.2 L') :
    ∃ (F : Layout.Frame k) (η : ℝ) (rank : F.Arc → ℕ)
      (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ)
      (q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (w : Fin k → ℝ → ℝ),
      F.IsForest ∧ F.IsSpanning ∧ Layout.IsLayout F η rank p z ∧
        Layout.IsLayout F η rank q w ∧
        (∃ hp : IsSpatial p z, hp.link.Equivalent L) ∧
          ∃ hq : IsSpatial q w, hq.link.Equivalent L' := by
  classical
  obtain ⟨x, e, ov, h, rfl⟩ := hXY
  obtain ⟨P, o⟩ := X
  change P.IsDiagramOf o L at hL
  change (h.push ov).IsDiagramOf (h.pushOrientation ov) L' at hL'
  obtain ⟨D, ⟨comp, par, hm⟩, L₁, hL₁, hD⟩ := hL
  obtain ⟨D', ⟨comp', par', hm'⟩, L₂, hL₂, hD'⟩ := hL'
  obtain ⟨d, z, hdx, hde, hsub⟩ := h.exists_isSubdivision ov
  obtain ⟨σ, φ, -, hplace⟩ := hm.isCourse.exists_reparam (hsub.isCourse_old hm'.isCourse)
  have hedges : ∀ a, a ≠ x ∧ a ≠ P.edge x ∧ a ≠ e ∧ a ≠ P.edge e →
      ∀ b, a ≠ d b ∧ a ≠ P.edge (d b) := by
    rintro a ⟨a1, a2, a3, a4⟩ (_ | _)
    · rcases hdx with hd | hd <;> rw [hd]
      exacts [⟨a1, a2⟩, ⟨a2, by rwa [P.edge_edge]⟩]
    · rcases hde with hd | hd <;> rw [hd]
      exacts [⟨a3, a4⟩, ⟨a4, by rwa [P.edge_edge]⟩]
  have hjoin : ∀ c c' : P.Crossing, Relation.EqvGen (fun c c' : P.Crossing => ∃ a : P.Dart,
      a.1 = c ∧ (P.edge a).1 = c' ∧ a ≠ x ∧ a ≠ P.edge x ∧ a ≠ e ∧ a ≠ P.edge e) c c' →
      Relation.EqvGen (fun c c' : P.Crossing => ∃ a : P.Dart,
        a.1 = c ∧ (P.edge a).1 = c' ∧ ∀ b, a ≠ d b ∧ a ≠ P.edge (d b)) c c' :=
    fun c c' => Relation.EqvGen.mono
      (fun _ _ ⟨a, h1, h2, h3⟩ => ⟨a, h1, h2, hedges a h3⟩) c c'
  obtain ⟨F, η, rank, p, w, q, w', hT, hT', hp, hq, ⟨hs, hpe⟩, hs', hqe⟩ :=
    hsub.exists_layouts hm hm' (fun b => by
      cases b
      · rcases hdx with hd | hd <;> rw [hd]
        · exact hjoin _ _ h.joined_left
        · rw [P.edge_edge]
          exact Relation.EqvGen.symm _ _ (hjoin _ _ h.joined_left)
      · rcases hde with hd | hd <;> rw [hd]
        · exact hjoin _ _ h.joined_right
        · rw [P.edge_edge]
          exact Relation.EqvGen.symm _ _ (hjoin _ _ h.joined_right))
      hD hD' (fun a => (hplace a).1)
  exact ⟨F, η, rank, p, w, q, w', hT, hT', hp, hq,
    ⟨hs, hpe.equivalent.trans hL₁.equivalent.symm⟩, hs',
    (hqe.equivalent.trans (Knot.Link.equivalent_reindex L₂ σ).symm).trans hL₂.equivalent.symm⟩

end PD

end Diagram
