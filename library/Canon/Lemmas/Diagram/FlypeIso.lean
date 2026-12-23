/-
Flypes and relabellings.
-/
import Canon.Diagram.Flype
import Canon.Lemmas.Diagram.FlypeLabels
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Raw.Relabel

/-!
# Flypes and relabellings

A relabelling of a diagram code (`Diagram.PD.IsIsoVia`) carries a flyping circle to a flyping
circle, the second tangle to the second tangle and the arcs of the flyped diagram to the arcs of
the flyped diagram.  So the flype of a relabelled code, along the corresponding curve and with the
corresponding second tangle, gives a relabelling of the flyped code: a flype does not depend on
the names of the crossings and of the darts of the diagram that is flyped.

The names of the darts of the flyped code turn with those of the code at the crossings of the
first tangle and at the crossing through which the curve passes, and the other way at the
crossings of the second tangle, which is seen from its other side (`Diagram.PD.flypeRot`).

## Main results

* `Diagram.PD.exists_isIsoVia`: every rotation of the names of the darts at the crossings is
  realised by a relabelling.
* `Diagram.PD.IsIsoVia.isFlypingCircle`, `Diagram.PD.IsIsoVia.flypeSide_dartEquiv`,
  `Diagram.PD.IsIsoVia.flypeEdge_dartEquiv`, `Diagram.PD.IsIsoVia.flypeReflect_dartEquiv`: a
  relabelling carries each piece of the description of a flype to the same piece for the
  relabelled code.
* `Diagram.PD.IsFlypeVia.of_isIsoVia`, `Diagram.PD.IsFlypeAcross.of_isIsoVia`,
  `Diagram.PD.IsFlypeAcrossLoop.of_isIsoVia`: the flype of a relabelled code gives a relabelling
  of the flyped code.
* `Diagram.PD.IsFlypeVia.isFlype`, `Diagram.PD.IsFlypeAcross.isFlype`,
  `Diagram.PD.IsFlypeAcrossLoop.isFlype`: the results of the three kinds of flypes are flypes.
* `Diagram.PD.IsFlype.iso`, `Diagram.PD.IsFlype.of_iso`: being a flype does not depend on the codes
  of the two diagrams.
-/

namespace Diagram

/-- Two permutations intertwined by a bijection have corresponding cycles. -/
theorem sameCycle_iff_of_conj {α β : Type*} (φ : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ a, τ (φ a) = φ (σ a)) (a b : α) : τ.SameCycle (φ a) (φ b) ↔ σ.SameCycle a b := by
  have hτ : τ = φ.permCongr σ := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.permCongr_apply]
    have := h (φ.symm b)
    rwa [Equiv.apply_symm_apply] at this
  have hpow : ∀ (k : ℤ) (a : α), (τ ^ k) (φ a) = φ ((σ ^ k) a) := by
    intro k a
    have : τ ^ k = φ.permCongr (σ ^ k) := by
      rw [hτ]
      exact (map_zpow φ.permCongrHom σ k).symm
    rw [this, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨k, hk⟩
    rw [hpow] at hk
    exact ⟨k, φ.injective hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hpow, hk]⟩

namespace PD

/-- Every rotation of the names of the darts at the crossings is realised by a relabelling: there
is a code in which the dart `a` of the crossing `c` of `D` has the name `a + r c`. -/
theorem exists_isIsoVia (D : PD) (r : D.Crossing → ZMod 4) :
    ∃ (D' : PD) (e : D.Crossing ≃ D'.Crossing), D.IsIsoVia D' e r := by
  refine ⟨{ numCrossings := D.numCrossings
            edge := fun d => ((D.edge (d.1, d.2 - r d.1)).1,
              (D.edge (d.1, d.2 - r d.1)).2 + r (D.edge (d.1, d.2 - r d.1)).1)
            edge_edge := fun d => by simp [D.edge_edge]
            edge_ne := fun d h => by
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              simp only at h1 h2
              rw [h1] at h2
              exact D.edge_ne (d.1, d.2 - r d.1) (Prod.ext h1 (eq_sub_of_add_eq h2))
            isOver := fun d => D.isOver (d.1, d.2 - r d.1)
            isOver_rot := fun c i => by
              rw [show i + 1 - r c = i - r c + 1 by ring, D.isOver_rot]
            loops := D.loops
            planar := ⟨⟨fun d => by simp [D.edge_edge],
              planar_of_relabel D.edge_edge _ (Equiv.refl _) r (fun c i => by
              change ((D.edge (c, i + r c - r c)).1,
                (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1) = _
              rw [add_sub_cancel_right]
              rfl) ((isPlanarPairing_iff D.edge_edge).1 D.planar.out)⟩⟩ },
      Equiv.refl _, rfl, fun c i => ?_, fun c i => ?_⟩
  · change ((D.edge (c, i + r c - r c)).1,
      (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1) = _
    rw [add_sub_cancel_right]
    rfl
  · change D.isOver (c, i + r c - r c) = _
    rw [add_sub_cancel_right]

namespace IsIsoVia

variable {D E : PD} {f : D.Crossing ≃ E.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling carries the faces to the faces. -/
theorem sameCycle_face_dartEquiv (hf : D.IsIsoVia E f r) (a b : D.Dart) :
    (E.rotPerm * E.edgePerm).SameCycle (hf.dartEquiv a) (hf.dartEquiv b) ↔
      (D.rotPerm * D.edgePerm).SameCycle a b :=
  sameCycle_iff_of_conj hf.dartEquiv _ _ (fun d => by
    change E.rot (E.edge (hf.dartEquiv d)) = hf.dartEquiv (D.rot (D.edge d))
    rw [hf.edge_dartEquiv, hf.rot_dartEquiv]) a b

/-- The image of the dart `j + k` of a crossing under a relabelling. -/
theorem dartEquiv_add (hf : D.IsIsoVia E f r) (c : D.Crossing) (j k : ZMod 4) :
    hf.dartEquiv (c, j + k) = (f c, j + r c + k) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- A relabelling carries a flyping circle to a flyping circle. -/
theorem isFlypingCircle (hf : D.IsIsoVia E f r) {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart}
    (h : D.IsFlypingCircle c j y₁ y₂) :
    E.IsFlypingCircle (f c) (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun h => h1 (hf.dartEquiv.injective h), ?_, ?_, ?_⟩
  · rw [← hf.dartEquiv_add]
    exact (hf.sameCycle_face_dartEquiv _ _).2 h2
  · rw [hf.edge_dartEquiv]
    exact (hf.sameCycle_face_dartEquiv _ _).2 h3
  · rw [← hf.dartEquiv_add, hf.edge_dartEquiv]
    exact (hf.sameCycle_face_dartEquiv _ _).2 h4

/-- A relabelling carries the side of the second tangle to the side of the second tangle. -/
theorem flypeSide_dartEquiv (hf : D.IsIsoVia E f r) (c : D.Crossing) (j : ZMod 4)
    (S : Finset D.Crossing) (d : D.Dart) :
    E.flypeSide (f c) (j + r c) (S.image f) (hf.dartEquiv d) = D.flypeSide c j S d := by
  have hS : (hf.dartEquiv d).1 ∈ S.image f ↔ d.1 ∈ S := by
    change f d.1 ∈ S.image f ↔ _
    simp
  unfold flypeSide
  rw [← hf.dartEquiv_add, ← hf.dartEquiv_add]
  simp only [hS, EmbeddingLike.apply_eq_iff_eq]

/-- A relabelling carries the set of crossings of the second tangle to the set of crossings of the
second tangle. -/
theorem isFlypeTangle (hf : D.IsIsoVia E f r) {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart}
    {S : Finset D.Crossing} (h : D.IsFlypeTangle c j y₁ y₂ S) :
    E.IsFlypeTangle (f c) (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) (S.image f) := by
  obtain ⟨hcS, hside, hends⟩ := h
  have hside' := hf.flypeSide_dartEquiv c j S
  refine ⟨by simpa using hcS, fun d' => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := hf.dartEquiv.surjective d'
    rw [hf.edge_dartEquiv, hf.edge_dartEquiv, hf.edge_dartEquiv, hside', hside']
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact hside d
  · rw [hf.edge_dartEquiv, hf.edge_dartEquiv, hside', hside', hside', hside']
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact hends

/-- A relabelling carries the arcs after the new crossing has been put in to the arcs after the
new crossing has been put in; the darts of the new crossing turn with those of the crossing `c`. -/
theorem flypeInsert_dartEquiv (hf : D.IsIsoVia E f r) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (inner : Bool) (x : D.Dart ⊕ ZMod 4) :
    E.flypeInsert (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) inner
        (Sum.map hf.dartEquiv (· + r c) x) =
      Sum.map hf.dartEquiv (· + r c) (D.flypeInsert j y₁ y₂ inner x) := by
  have hy : hf.dartEquiv y₂ = E.edge (hf.dartEquiv y₁) ↔ y₂ = D.edge y₁ := by
    rw [hf.edge_dartEquiv, EmbeddingLike.apply_eq_iff_eq]
  have ha : ∀ a k : ZMod 4, a + r c = j + r c + k ↔ a = j + k := fun a k => by
    rw [add_right_comm j (r c) k, add_left_inj]
  have ha0 : ∀ a : ZMod 4, a + r c = j + r c ↔ a = j := fun a => add_left_inj _
  rcases x with d | a
  · simp only [Sum.map_inl, flypeInsert, hf.edge_dartEquiv, EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp [add_right_comm]
  · simp only [Sum.map_inr, flypeInsert, hy, ha, ha0]
    split_ifs <;> simp [add_right_comm, hf.edge_dartEquiv]

/-- A relabelling carries the passage straight across the old crossing to the passage straight
across the old crossing. -/
theorem flypeThrough_dartEquiv (hf : D.IsIsoVia E f r) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (inner : Bool) (x : D.Dart ⊕ ZMod 4) :
    E.flypeThrough (f c) (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) inner
        (Sum.map hf.dartEquiv (· + r c) x) =
      Sum.map hf.dartEquiv (· + r c) (D.flypeThrough c j y₁ y₂ inner x) := by
  rcases x with d | a
  · by_cases hd : d.1 = c
    · have hd' : (hf.dartEquiv d).1 = f c := congrArg f hd
      simp only [Sum.map_inl, flypeThrough, if_pos hd, if_pos hd']
      rw [hf.opp_dartEquiv]
      exact hf.flypeInsert_dartEquiv c j y₁ y₂ inner (Sum.inl (D.opp d))
    · have hd' : ¬ (hf.dartEquiv d).1 = f c := fun h => hd (f.injective h)
      simp only [Sum.map_inl, flypeThrough, if_neg hd, if_neg hd']
  · rfl

/-- A relabelling carries the arcs of the flyped diagram, before the second tangle is turned over,
to the arcs of the flyped diagram. -/
theorem flypeEdge_dartEquiv (hf : D.IsIsoVia E f r) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (inner : Bool) (d : D.Dart) :
    E.flypeEdge (f c) (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) inner (hf.dartEquiv d) =
      hf.dartEquiv (D.flypeEdge c j y₁ y₂ inner d) := by
  have h0 : (if (hf.dartEquiv d).1 = f c then Sum.inr (hf.dartEquiv d).2
      else Sum.inl (hf.dartEquiv d) : E.Dart ⊕ ZMod 4) =
      Sum.map hf.dartEquiv (· + r c) (if d.1 = c then Sum.inr d.2 else Sum.inl d) := by
    by_cases hd : d.1 = c
    · have hd' : (hf.dartEquiv d).1 = f c := congrArg f hd
      rw [if_pos hd, if_pos hd']
      change Sum.inr (d.2 + r d.1) = Sum.inr (d.2 + r c)
      rw [hd]
    · have hd' : ¬ (hf.dartEquiv d).1 = f c := fun h => hd (f.injective h)
      rw [if_neg hd, if_neg hd']
      rfl
  have h1 : ∀ x : D.Dart ⊕ ZMod 4,
      Sum.elim id (fun a => ((f c, a) : E.Dart)) (Sum.map hf.dartEquiv (· + r c) x) =
        hf.dartEquiv (Sum.elim id (fun a => ((c, a) : D.Dart)) x) := by
    rintro (d | a) <;> rfl
  unfold flypeEdge
  rw [h0, hf.flypeInsert_dartEquiv, hf.flypeThrough_dartEquiv, hf.flypeThrough_dartEquiv, h1]

end IsIsoVia

/-- The rotation of the names of the darts of the flyped code that belongs to the rotation `r` of
the names of the darts of the code: the crossings of the second tangle `S` are seen from the other
side, so the names of their darts turn the other way. -/
def flypeRot {D : PD} (S : Finset D.Crossing) (r : D.Crossing → ZMod 4) (x : D.Crossing) : ZMod 4 :=
  if x ∈ S then -r x else r x

/-- A relabelling carries the darts of the tangle turned over to the darts of the tangle turned
over, their names turning by `Diagram.PD.flypeRot`. -/
theorem IsIsoVia.flypeReflect_dartEquiv {D E : PD} {f : D.Crossing ≃ E.Crossing}
    {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) (S : Finset D.Crossing) (d : D.Dart) :
    E.flypeReflect (S.image f) (hf.dartEquiv d) =
      (f (D.flypeReflect S d).1, (D.flypeReflect S d).2 + flypeRot S r (D.flypeReflect S d).1) := by
  have hS : (hf.dartEquiv d).1 ∈ S.image f ↔ d.1 ∈ S := by
    change f d.1 ∈ S.image f ↔ _
    simp
  unfold flypeReflect flypeRot
  by_cases hd : d.1 ∈ S
  · rw [if_pos hd, if_pos (hS.2 hd), if_pos hd]
    exact Prod.ext rfl (neg_add _ _)
  · rw [if_neg hd, if_neg (mt hS.1 hd), if_neg hd]
    rfl

/-- The result of a flype is carried along a relabelling.  If `D₁` has the arcs `F` with the tangle
`S` turned over, and `E` is a relabelling of `D`, then the code that has the corresponding arcs
with the corresponding tangle turned over is a relabelling of `D₁`. -/
theorem IsFlypeResult.of_isIsoVia {D D₁ E : PD} {e : D.Crossing ≃ D₁.Crossing}
    {S : Finset D.Crossing} {F : D.Dart → D.Dart} {n : ℕ} (h : D.IsFlypeResult D₁ e S F n)
    {f : D.Crossing ≃ E.Crossing} {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r)
    {F' : E.Dart → E.Dart} (hF : ∀ d, F' (hf.dartEquiv d) = hf.dartEquiv (F d)) :
    ∃ (E₁ : PD) (e' : E.Crossing ≃ E₁.Crossing),
      E.IsFlypeResult E₁ e' (S.image f) F' n ∧ E₁.Iso D₁ := by
  obtain ⟨hover, hedge, hloops⟩ := h
  obtain ⟨E₁, g, hg⟩ := D₁.exists_isIsoVia fun y => flypeRot S r (e.symm y)
  have hg₁ : ∀ y i, E₁.edge (g y, i + flypeRot S r (e.symm y)) =
      (g (D₁.edge (y, i)).1, (D₁.edge (y, i)).2 + flypeRot S r (e.symm (D₁.edge (y, i)).1)) :=
    hg.2.1
  have hg₂ : ∀ y i, E₁.isOver (g y, i + flypeRot S r (e.symm y)) = D₁.isOver (y, i) := hg.2.2
  refine ⟨E₁, f.symm.trans (e.trans g), ⟨fun x' => ?_, fun d' => ?_, hg.1.symm.trans hloops⟩,
    (iso_iff _ _).2 ⟨_, _, hg.symm⟩⟩
  · obtain ⟨x, rfl⟩ := f.surjective x'
    have h1 : E₁.oddOver ((f.symm.trans (e.trans g)) (f x)) =
        D₁.isOver (e x, 1 - flypeRot S r x) := by
      rw [← hg₂ (e x) (1 - flypeRot S r x), Equiv.symm_apply_apply, sub_add_cancel]
      simp [oddOver]
    have h2 : E.oddOver (f x) = D.isOver (x, 1 - r x) := by
      rw [← hf.2.2 x (1 - r x), sub_add_cancel]
      rfl
    have h3 : decide (f x ∈ S.image f) = decide (x ∈ S) := by simp
    have key : ∀ t : ZMod 4,
        decide (1 - -t = 1 ∨ 1 - -t = 3) = decide (1 - t = 1 ∨ 1 - t = 3) := by decide
    have h4 : decide (1 - flypeRot S r x = 1 ∨ 1 - flypeRot S r x = 3) =
        decide (1 - r x = 1 ∨ 1 - r x = 3) := by
      unfold flypeRot
      by_cases hx : x ∈ S
      · rw [if_pos hx]
        exact key (r x)
      · rw [if_neg hx]
    rw [h1, h2, h3, D₁.isOver_eq, D.isOver_eq, hover x, h4]
    cases decide (1 - r x = 1 ∨ 1 - r x = 3) <;> cases D.oddOver x <;> cases decide (x ∈ S) <;> rfl
  · obtain ⟨d, rfl⟩ := hf.dartEquiv.surjective d'
    have key := hg₁ (e (D.flypeReflect S d).1) (D.flypeReflect S d).2
    rw [hedge d, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at key
    rw [hF, hf.flypeReflect_dartEquiv, hf.flypeReflect_dartEquiv]
    simpa using key

/-- **A flype is carried along a relabelling.**  If `D₁` is the result of a flype of `D` and `E` is
a relabelling of `D`, then the flype of `E` along the corresponding curve, with the corresponding
second tangle, has a result that is a relabelling of `D₁`. -/
theorem IsFlypeVia.of_isIsoVia {D D₁ E : PD} {e : D.Crossing ≃ D₁.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeVia D₁ e c j y₁ y₂ S)
    {f : D.Crossing ≃ E.Crossing} {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) :
    ∃ (E₁ : PD) (e' : E.Crossing ≃ E₁.Crossing),
      E.IsFlypeVia E₁ e' (f c) (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) (S.image f) ∧
        E₁.Iso D₁ := by
  obtain ⟨hcirc, htangle, hr⟩ := h
  obtain ⟨E₁, e', hr', hiso⟩ := hr.of_isIsoVia hf (hf.flypeEdge_dartEquiv c j y₁ y₂ _)
  refine ⟨E₁, e', ⟨hf.isFlypingCircle hcirc, hf.isFlypeTangle htangle, ?_⟩, hiso⟩
  rw [hf.flypeSide_dartEquiv, ← hf.loops_eq]
  exact hr'

/-- A relabelling keeps the number of components without crossings that arise when a crossing is
taken out of its piece. -/
theorem IsIsoVia.closedStrands_singleton_eq {D E : PD} {f : D.Crossing ≃ E.Crossing}
    {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) (c : D.Crossing) :
    E.closedStrands [f c] = D.closedStrands [c] := by
  have h : (∀ i, (E.edge (f c, i)).1 = f c) ↔ ∀ i, (D.edge (c, i)).1 = c := by
    refine ⟨fun h i => f.injective ?_, fun h i => ?_⟩
    · rw [← h (i + r c), hf.2.1]
    · have := hf.2.1 c (i - r c)
      rw [sub_add_cancel] at this
      rw [this, h]
  rw [E.closedStrands_singleton_eq_ite, D.closedStrands_singleton_eq_ite]
  simp only [h]

/-- A flype along a curve that crosses another piece is carried along a relabelling. -/
theorem IsFlypeAcross.of_isIsoVia {D D₁ E : PD} {e : D.Crossing ≃ D₁.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeAcross D₁ e c j y₁ y₂ S)
    {f : D.Crossing ≃ E.Crossing} {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) :
    ∃ (E₁ : PD) (e' : E.Crossing ≃ E₁.Crossing),
      E.IsFlypeAcross E₁ e' (f c) (j + r c) (hf.dartEquiv y₁) (hf.dartEquiv y₂) (S.image f) ∧
        E₁.Iso D₁ := by
  obtain ⟨⟨hne, hball, f₁, f₂, f₃⟩, htangle, hr⟩ := h
  obtain ⟨E₁, e', hr', hiso⟩ := hr.of_isIsoVia hf (hf.flypeEdge_dartEquiv c j y₁ y₂ _)
  refine ⟨E₁, e', ⟨⟨fun h => hne (hf.dartEquiv.injective h), ?_, ?_, ?_, ?_⟩,
    hf.isFlypeTangle htangle, ?_⟩, hiso⟩
  · change f y₁.1 ∉ _
    rw [← hf.numCrossings_eq, hf.ball_eq, Finset.mem_image]
    rintro ⟨x, hx, hxy⟩
    exact hball (f.injective hxy ▸ hx)
  · rw [← hf.dartEquiv_add, ← hf.dartEquiv_add]
    exact (hf.sameCycle_face_dartEquiv _ _).2 f₁
  · rw [hf.edge_dartEquiv]
    exact (hf.sameCycle_face_dartEquiv _ _).2 f₂
  · rw [hf.edge_dartEquiv]
    exact (hf.sameCycle_face_dartEquiv _ _).2 f₃
  · rw [hf.flypeSide_dartEquiv, ← hf.loops_eq, hf.closedStrands_singleton_eq]
    exact hr'

/-- A relabelling carries the passage straight across a crossing to the passage straight across a
crossing. -/
theorem IsIsoVia.goStraight_dartEquiv {D E : PD} {f : D.Crossing ≃ E.Crossing}
    {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) (c : D.Crossing) (d : D.Dart) :
    E.goStraight (f c) (hf.dartEquiv d) = hf.dartEquiv (D.goStraight c d) := by
  unfold goStraight
  by_cases hd : d.1 = c
  · have hd' : (hf.dartEquiv d).1 = f c := congrArg f hd
    rw [if_pos hd, if_pos hd', hf.opp_dartEquiv, hf.edge_dartEquiv]
  · have hd' : ¬ (hf.dartEquiv d).1 = f c := fun h => hd (f.injective h)
    rw [if_neg hd, if_neg hd']

/-- A relabelling carries the arcs of the diagram whose crossing `c` has gone over to a component
without crossings to the arcs of such a diagram. -/
theorem IsIsoVia.flypeEdgeLoop_dartEquiv {D E : PD} {f : D.Crossing ≃ E.Crossing}
    {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) (c : D.Crossing) (j : ZMod 4) (d : D.Dart) :
    E.flypeEdgeLoop (f c) (j + r c) (hf.dartEquiv d) = hf.dartEquiv (D.flypeEdgeLoop c j d) := by
  by_cases hd : d.1 = c
  · have hd' : (hf.dartEquiv d).1 = f c := congrArg f hd
    rw [flypeEdgeLoop, flypeEdgeLoop, if_pos hd, if_pos hd']
    refine Prod.ext rfl ?_
    change 2 * (j + r c) + 3 - (d.2 + r d.1) = 2 * j + 3 - d.2 + r c
    rw [hd]
    ring
  · have hd' : ¬ (hf.dartEquiv d).1 = f c := fun h => hd (f.injective h)
    rw [D.flypeEdgeLoop_of_ne j hd, E.flypeEdgeLoop_of_ne _ hd', hf.edge_dartEquiv,
      hf.goStraight_dartEquiv, hf.goStraight_dartEquiv]

/-- A flype along a curve that crosses a component without crossings is carried along a
relabelling. -/
theorem IsFlypeAcrossLoop.of_isIsoVia {D D₁ E : PD} {e : D.Crossing ≃ D₁.Crossing}
    {c : D.Crossing} {j : ZMod 4} {S : Finset D.Crossing} (h : D.IsFlypeAcrossLoop D₁ e c j S)
    {f : D.Crossing ≃ E.Crossing} {r : D.Crossing → ZMod 4} (hf : D.IsIsoVia E f r) :
    ∃ (E₁ : PD) (e' : E.Crossing ≃ E₁.Crossing),
      E.IsFlypeAcrossLoop E₁ e' (f c) (j + r c) (S.image f) ∧ E₁.Iso D₁ := by
  obtain ⟨⟨hl, hface⟩, ⟨hcS, hside⟩, hr⟩ := h
  obtain ⟨E₁, e', hr', hiso⟩ := hr.of_isIsoVia hf (hf.flypeEdgeLoop_dartEquiv c j)
  refine ⟨E₁, e', ⟨⟨hf.loops_eq ▸ hl, ?_⟩, ⟨by simpa using hcS, fun d' => ?_⟩, ?_⟩, hiso⟩
  · rw [← hf.dartEquiv_add, ← hf.dartEquiv_add]
    exact (hf.sameCycle_face_dartEquiv _ _).2 hface
  · obtain ⟨d, rfl⟩ := hf.dartEquiv.surjective d'
    rw [hf.edge_dartEquiv, hf.flypeSide_dartEquiv, hf.flypeSide_dartEquiv]
    exact hside d
  · rw [← hf.loops_eq, hf.closedStrands_singleton_eq]
    exact hr'

/-- The result of a flype along a curve through three faces of one piece is a flype. -/
theorem IsFlypeVia.isFlype {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing} {j : ZMod 4}
    {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeVia D' e c j y₁ y₂ S) : D.IsFlype D' :=
  ⟨D.planar.out, D'.planar.out, D', e, c, j, S, Or.inl ⟨y₁, y₂, Or.inl h⟩, Iso.refl _⟩

/-- The result of a flype along a curve that crosses another piece is a flype. -/
theorem IsFlypeAcross.isFlype {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeAcross D' e c j y₁ y₂ S) :
    D.IsFlype D' :=
  ⟨D.planar.out, D'.planar.out, D', e, c, j, S, Or.inl ⟨y₁, y₂, Or.inr h⟩, Iso.refl _⟩

/-- The result of a flype along a curve that crosses a component without crossings is a flype. -/
theorem IsFlypeAcrossLoop.isFlype {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {S : Finset D.Crossing} (h : D.IsFlypeAcrossLoop D' e c j S) : D.IsFlype D' :=
  ⟨D.planar.out, D'.planar.out, D', e, c, j, S, Or.inr h, Iso.refl _⟩

/-- The result of a flype is read up to relabelling: every relabelling of a flype of `D` is a
flype of `D`. -/
theorem IsFlype.iso {D D' D'' : PD} (h : D.IsFlype D') (hi : D'.Iso D'') : D.IsFlype D'' := by
  obtain ⟨hp, -, D₁, e, c, j, S, h, hi₁⟩ := h
  exact ⟨hp, D''.planar.out, D₁, e, c, j, S, h, hi₁.trans hi⟩

/-- **A flype of a relabelled diagram**: every flype of `D` is a flype of each relabelling of
`D`. -/
theorem IsFlype.of_iso {D D' E : PD} (h : D.IsFlype D') (hE : D.Iso E) : E.IsFlype D' := by
  obtain ⟨-, hp, D₁, e, c, j, S, h, hiso⟩ := h
  obtain ⟨f, r, hf⟩ := (iso_iff _ _).1 hE
  refine ⟨E.planar.out, hp, ?_⟩
  rcases h with ⟨y₁, y₂, h | h⟩ | h
  · obtain ⟨E₁, e', h', h₁⟩ := h.of_isIsoVia hf
    exact ⟨E₁, e', _, _, _, Or.inl ⟨_, _, Or.inl h'⟩, h₁.trans hiso⟩
  · obtain ⟨E₁, e', h', h₁⟩ := h.of_isIsoVia hf
    exact ⟨E₁, e', _, _, _, Or.inl ⟨_, _, Or.inr h'⟩, h₁.trans hiso⟩
  · obtain ⟨E₁, e', h', h₁⟩ := h.of_isIsoVia hf
    exact ⟨E₁, e', _, _, _, Or.inr h', h₁.trans hiso⟩

end PD

end Diagram
