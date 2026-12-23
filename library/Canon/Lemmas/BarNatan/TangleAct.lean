/-
Placing tangle diagrams into the holes of an arc diagram: relabellings, the radial diagram and
the classes of the pieces.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.BarNatan.WireAct
import Canon.Lemmas.BarNatan.PlanarSubst

/-!
# Tangle diagrams in the holes of an arc diagram

The tangle diagram obtained by placing tangle diagrams into the holes of an arc diagram depends,
up to relabelling, only on the pieces up to relabelling, and its class as a tangle depends only on
the classes of the pieces.  The radial diagram acts as the identity.

## Main results

* `BarNatan.apply_through`, `BarNatan.card_closedCurve_congr`: a bijection that commutes with the
  arcs and with the seam crossings carries curves to curves.
* `BarNatan.ArcDiagram.act_iso_congr`, `BarNatan.ArcDiagram.wireActOriented_iso_congr`: relabelled
  pieces give a relabelled composite.
* `BarNatan.ArcDiagram.act_radial_iso`, `BarNatan.ArcDiagram.wireActOriented_radial_iso`: the radial
  diagram acts as the identity, up to relabelling.
* `BarNatan.ArcDiagram.wireActOriented_iso_congr`: the oriented tangle drawn by a composite
  diagram depends only on the oriented tangles drawn by the pieces.
-/

namespace BarNatan

section Generic

variable {Z Z' : Type*} {a b : Z → Z} {a' b' : Z' → Z'}

/-- An injective map that commutes with the arcs and with the seam crossings commutes with one
step along a curve. -/
theorem apply_throughStep [DecidableEq Z] [DecidableEq Z'] (φ : Z → Z')
    (hφ : Function.Injective φ) (ha : ∀ z, φ (a z) = a' (φ z)) (hb : ∀ z, φ (b z) = b' (φ z))
    (y : Z) : φ (throughStep a b y) = throughStep a' b' (φ y) := by
  unfold throughStep
  by_cases h : b y = y
  · rw [if_pos h, if_pos (by rw [← hb, h])]
  · rw [if_neg h, if_neg (fun h' => h (hφ (by rw [hb, h']))), ha, hb]

/-- A bijection that commutes with the arcs and with the seam crossings carries the far end of
the curve at a point to the far end of the curve at its image. -/
theorem apply_through [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (φ : Z ≃ Z')
    (ha : ∀ z, φ (a z) = a' (φ z)) (hb : ∀ z, φ (b z) = b' (φ z)) (z : Z) :
    φ (through a b z) = through a' b' (φ z) := by
  unfold through
  rw [← Fintype.card_congr φ, ← ha]
  exact Function.Semiconj.iterate_right (apply_throughStep φ φ.injective ha hb) _ _

/-- The far end of a curve is any free end reached by steps from the end of its first arc. -/
theorem through_eq_of_iterate [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a)
    (hb : Function.Involutive b) {z y : Z} (hz : b z = z) (m : ℕ)
    (h : (throughStep a b)^[m] (a z) = y) (hy : b y = y) : through a b z = y := by
  rw [← h]
  exact iterate_throughStep_unique (b_through ha hb hz) (by rw [h]; exact hy)

/-- Two points lie on one cycle of a permutation exactly when their images under a bijection lie
on one cycle of the permutation carried along the bijection. -/
theorem sameCycle_permCongr_iff {α β : Type*} (φ : α ≃ β) (f : Equiv.Perm α) (x y : α) :
    (φ.permCongr f).SameCycle (φ x) (φ y) ↔ f.SameCycle x y := by
  have key : ∀ i : ℤ, ((φ.permCongr f) ^ i) (φ x) = φ ((f ^ i) x) := by
    intro i
    have h : (φ.permCongr f) ^ i = φ.permCongr (f ^ i) := (map_zpow φ.permCongrHom f i).symm
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, φ.injective (by rw [← key, hi])⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [key, hi]⟩

/-- A bijection that commutes with the arcs and with the seam crossings carries curves to
curves: two points lie on one curve exactly when their images do. -/
theorem curveSetoid_apply_iff (φ : Z ≃ Z') (ha : Function.Involutive a)
    (hb : Function.Involutive b) (ha' : Function.Involutive a') (hb' : Function.Involutive b')
    (hφa : ∀ z, φ (a z) = a' (φ z)) (hφb : ∀ z, φ (b z) = b' (φ z)) (x y : Z) :
    (curveSetoid ha' hb').r (φ x) (φ y) ↔ (curveSetoid ha hb).r x y := by
  have h : throughPerm ha' hb' = φ.permCongr (throughPerm ha hb) := by
    ext w
    rw [Equiv.permCongr_apply, throughPerm_apply, throughPerm_apply, hφa, hφb,
      Equiv.apply_symm_apply]
  change (throughPerm ha' hb').SameCycle (φ x) (φ y) ∨
      (throughPerm ha' hb').SameCycle (b' (φ x)) (φ y) ↔
    (throughPerm ha hb).SameCycle x y ∨ (throughPerm ha hb).SameCycle (b x) y
  rw [h, ← hφb, sameCycle_permCongr_iff, sameCycle_permCongr_iff]

/-- A bijection that commutes with the arcs and with the seam crossings maps the closed curves
injectively to closed curves. -/
theorem card_closedCurve_le [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (φ : Z ≃ Z') (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : Function.Involutive a') (hb' : Function.Involutive b')
    (hφa : ∀ z, φ (a z) = a' (φ z)) (hφb : ∀ z, φ (b z) = b' (φ z)) :
    Fintype.card (ClosedCurve ha hb) ≤ Fintype.card (ClosedCurve ha' hb') := by
  have hiff := curveSetoid_apply_iff φ ha hb ha' hb' hφa hφb
  let g : Quotient (curveSetoid ha hb) → Quotient (curveSetoid ha' hb') :=
    Quotient.map φ fun x y h => (hiff x y).2 h
  have hg : ∀ c : ClosedCurve ha hb,
      ∀ x', Quotient.mk (curveSetoid ha' hb') x' = g c.1 → b' x' ≠ x' := by
    rintro ⟨c, hc⟩ x' hx'
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := φ.surjective x'
    have h1 : (curveSetoid ha hb).r y x₀ := (hiff y x₀).1 (Quotient.exact hx')
    have h2 := hc y (Quotient.sound h1)
    rw [← hφb]
    exact fun h => h2 (φ.injective h)
  refine Fintype.card_le_of_injective (fun c => ⟨g c.1, hg c⟩) ?_
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
  have h' : g c₁ = g c₂ := congrArg Subtype.val h
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
  exact Subtype.ext (Quotient.sound ((hiff x₁ x₂).1 (Quotient.exact h')))

/-- A bijection that commutes with the arcs and with the seam crossings preserves the number of
closed curves. -/
theorem card_closedCurve_congr [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (φ : Z ≃ Z') (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : Function.Involutive a') (hb' : Function.Involutive b')
    (hφa : ∀ z, φ (a z) = a' (φ z)) (hφb : ∀ z, φ (b z) = b' (φ z)) :
    Fintype.card (ClosedCurve ha hb) = Fintype.card (ClosedCurve ha' hb') := by
  refine le_antisymm (card_closedCurve_le φ ha hb ha' hb' hφa hφb)
    (card_closedCurve_le φ.symm ha' hb' ha hb ?_ ?_)
  · intro z
    rw [Equiv.symm_apply_eq, hφa, Equiv.apply_symm_apply]
  · intro z
    rw [Equiv.symm_apply_eq, hφb, Equiv.apply_symm_apply]

end Generic

namespace TangleDiagram

/-- The relabelling of the marked points of a tangle diagram, as a bijection. -/
def relabelEquiv {k n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) :
    ArcEnd (Fin n) (fun _ => 4) k ≃ ArcEnd (Fin n') (fun _ => 4) k where
  toFun := relabel e r
  invFun := Sum.map id fun y => ⟨e.symm y.1, y.2 - r (e.symm y.1)⟩
  left_inv := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · simp [relabel]
  right_inv := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · simp [relabel]

end TangleDiagram

/-- An oriented tangle diagram is a relabelling of itself. -/
theorem OrientedTangleDiagram.CodeIso.refl {s : List Bool} (T : OrientedTangleDiagram s) :
    T.CodeIso T :=
  ⟨rfl, Equiv.refl _, fun _ => 0,
    fun x => by rw [TangleDiagram.relabel_refl_zero, TangleDiagram.relabel_refl_zero],
    fun c => by
      rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
      rfl,
    fun x => by rw [TangleDiagram.relabel_refl_zero]⟩

namespace ArcDiagram

section SubstRelabel

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {n n' : ι → ℕ}

/-- The relabelling of the marked points of an arc diagram and of the tangle diagrams placed into
its holes: the points of the arc diagram are not moved and the points of each tangle diagram are
relabelled. -/
def substRelabel (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4) :
    SubstEnd ι ks k (fun i => Fin (n i)) (fun _ _ => 4) ≃
      SubstEnd ι ks k (fun i => Fin (n' i)) (fun _ _ => 4) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongrRight fun i => TangleDiagram.relabelEquiv (e i) (r i))

/-- The relabelling of the marked points that remain after placing tangle diagrams into the
holes of an arc diagram. -/
def sigmaRelabel (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4) :
    ArcEnd (Σ i, Fin (n i)) (fun _ => 4) k → ArcEnd (Σ i, Fin (n' i)) (fun _ => 4) k :=
  Sum.map id fun y => ⟨⟨y.1.1, e y.1.1 y.1.2⟩, y.2 + r y.1.1 y.1.2⟩

/-- Relabelling the pieces commutes with following the arcs of the arc diagram and of the
pieces. -/
theorem substRelabel_substArc (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (D : ArcDiagram ι ks k) {E : ∀ i, ArcDiagram (Fin (n i)) (fun _ => 4) (ks i)}
    {E' : ∀ i, ArcDiagram (Fin (n' i)) (fun _ => 4) (ks i)}
    (h : ∀ i x, (E' i).pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((E i).pair x))
    (z : SubstEnd ι ks k (fun i => Fin (n i)) (fun _ _ => 4)) :
    substRelabel e r (substArc D E z) = substArc D E' (substRelabel e r z) := by
  rcases z with x | ⟨i, x⟩
  · rfl
  · exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : SubstEnd ι ks k (fun i => Fin (n' i))
      (fun _ _ => 4))) (h i x).symm

/-- Relabelling the pieces commutes with crossing the seams. -/
theorem substRelabel_substSeam (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (z : SubstEnd ι ks k (fun i => Fin (n i)) (fun _ _ => 4)) :
    substRelabel e r (substSeam z) = substSeam (substRelabel e r z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> rfl

/-- Relabelling the pieces relabels the marked points that remain. -/
theorem substRelabel_substIncl (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (x : ArcEnd (Σ i, Fin (n i)) (fun _ => 4) k) :
    substRelabel e r (substIncl (ks := ks) x) = substIncl (sigmaRelabel e r x) := by
  rcases x with q | ⟨⟨i, j⟩, p⟩ <;> rfl

variable [Fintype ι] [DecidableEq ι]

/-- Placing relabelled tangle diagrams into the holes of an arc diagram relabels the arcs of the
composite. -/
theorem subst_pair_sigmaRelabel (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (D : ArcDiagram ι ks k) {E : ∀ i, ArcDiagram (Fin (n i)) (fun _ => 4) (ks i)}
    {E' : ∀ i, ArcDiagram (Fin (n' i)) (fun _ => 4) (ks i)}
    (h : ∀ i x, (E' i).pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((E i).pair x))
    (x : ArcEnd (Σ i, Fin (n i)) (fun _ => 4) k) :
    (D.subst E').pair (sigmaRelabel e r x) = sigmaRelabel e r ((D.subst E).pair x) := by
  have key : substIncl (ks := ks) (κ := fun i => Fin (n' i)) (ls := fun _ _ => 4)
      ((D.subst E').pair (sigmaRelabel e r x)) =
      substIncl (ks := ks) (κ := fun i => Fin (n' i)) (ls := fun _ _ => 4)
        (sigmaRelabel e r ((D.subst E).pair x)) := by
    rw [substIncl_subst_pair, ← substRelabel_substIncl, ← substRelabel_substIncl,
      substIncl_subst_pair]
    exact (apply_through (substRelabel e r) (substRelabel_substArc e r D h)
      (substRelabel_substSeam e r) _).symm
  have h2 := congrArg (substProj (sigmaRelabel e r x)) key
  rwa [substProj_substIncl, substProj_substIncl] at h2

/-- Placing relabelled tangle diagrams into the holes of an arc diagram creates the same number
of closed curves. -/
theorem card_substLoop_congr (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (D : ArcDiagram ι ks k) {E : ∀ i, ArcDiagram (Fin (n i)) (fun _ => 4) (ks i)}
    {E' : ∀ i, ArcDiagram (Fin (n' i)) (fun _ => 4) (ks i)}
    (h : ∀ i x, (E' i).pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((E i).pair x)) :
    Fintype.card (SubstLoop D E) = Fintype.card (SubstLoop D E') :=
  card_closedCurve_congr (substRelabel e r) _ _ _ _ (substRelabel_substArc e r D h)
    (substRelabel_substSeam e r)

end SubstRelabel

section Act

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

section Relabel

variable {n n' : Fin d → ℕ}

/-- The renumbering of the crossings of a composite tangle diagram induced by renumberings of the
crossings of its pieces. -/
def actEquiv (e : ∀ i, Fin (n i) ≃ Fin (n' i)) : Fin (∑ i, n i) ≃ Fin (∑ i, n' i) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv)

/-- The rotations of the darts at the crossings of a composite tangle diagram given by rotations
of the darts at the crossings of its pieces. -/
def actRot (r : ∀ i, Fin (n i) → Fin 4) (c : Fin (∑ i, n i)) : Fin 4 :=
  r (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2

/-- The piece and the crossing of that piece which a renumbered crossing of the composite comes
from. -/
theorem symm_actEquiv (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (c : Fin (∑ i, n i)) :
    finSigmaFinEquiv.symm (actEquiv e c) =
      ⟨(finSigmaFinEquiv.symm c).1, e _ (finSigmaFinEquiv.symm c).2⟩ :=
  Equiv.symm_apply_apply _ _

/-- The relabelling of the composite, read on the marked points of the pieces. -/
theorem reindexEndSymm_relabel (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (x : ArcEnd (Fin (∑ i, n i)) (fun _ => 4) k) :
    reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv
        (TangleDiagram.relabel (actEquiv e) (actRot r) x) =
      sigmaRelabel e r (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · change (Sum.inr ⟨finSigmaFinEquiv.symm (actEquiv e c), p + actRot r c⟩ :
      ArcEnd (Σ i, Fin (n' i)) (fun _ => 4) k) = _
    rw [symm_actEquiv]
    rfl

/-- The relabelling of the marked points of the pieces, read on the composite. -/
theorem reindexEnd_sigmaRelabel (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (z : ArcEnd (Σ i, Fin (n i)) (fun _ => 4) k) :
    reindexEnd finSigmaFinEquiv (sigmaRelabel e r z) =
      TangleDiagram.relabel (actEquiv e) (actRot r) (reindexEnd finSigmaFinEquiv z) := by
  have h := reindexEndSymm_relabel e r (reindexEnd finSigmaFinEquiv z)
  rw [reindexEndSymm_reindexEnd] at h
  rw [← h, reindexEnd_reindexEndSymm]

end Relabel

/-- Relabellings of the pieces that carry arcs to arcs give a relabelling of the composite that
carries arcs to arcs. -/
theorem act_pair_relabel (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    {T T' : ∀ i, TangleDiagram (ks i)}
    (e : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings)
    (r : ∀ i, Fin (T i).numCrossings → Fin 4)
    (h : ∀ i x, (T' i).arcs.pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((T i).arcs.pair x))
    (x : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k) :
    (D.wireAct hD T').arcs.pair (TangleDiagram.relabel (actEquiv e) (actRot r) x) =
      TangleDiagram.relabel (actEquiv e) (actRot r) ((D.wireAct hD T).arcs.pair x) := by
  change reindexEnd finSigmaFinEquiv ((D.subst fun i => (T' i).arcs).pair
      (reindexEndSymm finSigmaFinEquiv (TangleDiagram.relabel (actEquiv e) (actRot r) x))) =
    TangleDiagram.relabel (actEquiv e) (actRot r) (reindexEnd finSigmaFinEquiv
      ((D.subst fun i => (T i).arcs).pair (reindexEndSymm finSigmaFinEquiv x)))
  rw [reindexEndSymm_relabel, subst_pair_sigmaRelabel e r D h, reindexEnd_sigmaRelabel]

/-- Relabellings of the pieces that carry over strands to over strands give a relabelling of the
composite that carries over strands to over strands. -/
theorem act_oddOver_actEquiv (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    {T T' : ∀ i, TangleDiagram (ks i)}
    (e : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings)
    (r : ∀ i, Fin (T i).numCrossings → Fin 4)
    (h : ∀ i c, (T' i).oddOver (e i c) = ((T i).oddOver c != decide (r i c = 1 ∨ r i c = 3)))
    (c : Fin (∑ i, (T i).numCrossings)) :
    (D.wireAct hD T').oddOver (actEquiv e c) =
      ((D.wireAct hD T).oddOver c != decide (actRot r c = 1 ∨ actRot r c = 3)) := by
  change (T' (finSigmaFinEquiv.symm (actEquiv e c)).1).oddOver
    (finSigmaFinEquiv.symm (actEquiv e c)).2 = _
  rw [symm_actEquiv]
  exact h _ _

/-- Relabelled pieces with the same numbers of closed curves give composites with the same
number of closed curves. -/
theorem act_loops_congr (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    {T T' : ∀ i, TangleDiagram (ks i)}
    (e : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings)
    (r : ∀ i, Fin (T i).numCrossings → Fin 4)
    (hl : ∀ i, (T i).arcs.loops = (T' i).arcs.loops)
    (h : ∀ i x, (T' i).arcs.pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((T i).arcs.pair x)) :
    (D.wireAct hD T).arcs.loops = (D.wireAct hD T').arcs.loops := by
  change D.loops + ∑ i, (T i).arcs.loops + Fintype.card (SubstLoop D fun i => (T i).arcs) =
    D.loops + ∑ i, (T' i).arcs.loops + Fintype.card (SubstLoop D fun i => (T' i).arcs)
  rw [card_substLoop_congr e r D h, Finset.sum_congr rfl fun i _ => hl i]

/-- Placing relabelled tangle diagrams into the holes of a planar arc diagram gives a relabelling
of the composite tangle diagram. -/
theorem act_iso_congr (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    {T T' : ∀ i, TangleDiagram (ks i)} (h : ∀ i, (T i).CodeIso (T' i)) :
    (D.wireAct hD T).CodeIso (D.wireAct hD T') := by
  choose hl e r hpair hodd using h
  exact ⟨act_loops_congr D hD e r hl hpair, actEquiv e, actRot r,
    act_pair_relabel D hD e r hpair, act_oddOver_actEquiv D hD e r hodd⟩

/-- Relabellings of oriented pieces that carry directions to directions give a relabelling of
the composite that carries directions to directions. -/
theorem actStart_relabel {ss : Fin d → List Bool} {s : List Bool}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    (e : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings)
    (r : ∀ i, Fin (T i).numCrossings → Fin 4)
    (h : ∀ i x, (T' i).start (TangleDiagram.relabel (e i) (r i) x) = (T i).start x)
    (x : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length) :
    actStart (s := s) T' (substIncl (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv
        (TangleDiagram.relabel (actEquiv e) (actRot r) x))) =
      actStart T (substIncl (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x)) := by
  rw [reindexEndSymm_relabel, ← substRelabel_substIncl]
  generalize substIncl (ks := fun i => (ss i).length) (ls := fun _ _ => 4)
    (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x) = z
  rcases z with y | ⟨i, y⟩
  · rfl
  · exact h i y

/-- Placing relabelled oriented tangle diagrams into the holes of an oriented arc diagram gives a
relabelling of the composite oriented tangle diagram. -/
theorem wireActOriented_iso_congr {ss : Fin d → List Bool} {s : List Bool}
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hD' : D.IsOrientedBy ss s) {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    (h : ∀ i, (T i).CodeIso (T' i)) :
    (D.wireActOriented hD hD' T).CodeIso (D.wireActOriented hD hD' T') := by
  choose hl e r hpair hodd hstart using h
  exact ⟨act_loops_congr D hD (T := fun i => (T i).toTangleDiagram)
      (T' := fun i => (T' i).toTangleDiagram) e r hl hpair, actEquiv e, actRot r,
    act_pair_relabel D hD (T := fun i => (T i).toTangleDiagram)
      (T' := fun i => (T' i).toTangleDiagram) e r hpair,
    act_oddOver_actEquiv D hD (T := fun i => (T i).toTangleDiagram)
      (T' := fun i => (T' i).toTangleDiagram) e r hodd, actStart_relabel e r hstart⟩

end Act

section Radial

variable {k : ℕ} {κ : Type*} {ls : κ → ℕ}

/-- The marked points that remain after placing a diagram into the hole of the radial diagram,
as marked points of the diagram placed there. -/
def radialProj : ArcEnd (Σ _ : Fin 1, κ) (fun x => ls x.2) k → ArcEnd κ ls k :=
  Sum.map id fun y => ⟨y.1.2, y.2⟩

/-- The marked points of a diagram, as marked points of the diagram obtained by placing it into
the hole of the radial diagram. -/
def radialIncl : ArcEnd κ ls k → ArcEnd (Σ _ : Fin 1, κ) (fun x => ls x.2) k :=
  Sum.map id fun y => ⟨⟨0, y.1⟩, y.2⟩

/-- A marked point of a diagram is recovered from the marked point of the diagram placed into
the hole of the radial diagram. -/
theorem radialProj_radialIncl (w : ArcEnd κ ls k) : radialProj (radialIncl w) = w := by
  rcases w with q | ⟨j, p⟩ <;> rfl

/-- Placing a diagram into the hole of the radial diagram creates no closed curve. -/
theorem radial_isEmpty_substLoop (E : ArcDiagram κ ls k) :
    IsEmpty (SubstLoop (radial k) fun _ : Fin 1 => E) := by
  have ha := substArc_involutive (radial k) fun _ : Fin 1 => E
  have hb := substSeam_involutive (ι := Fin 1) (ks := fun _ => k) (k := k) (κ := fun _ => κ)
    (ls := fun _ => ls)
  refine ⟨fun c => ?_⟩
  obtain ⟨c, hc⟩ : ClosedCurve ha hb := c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact hc _ rfl rfl
  · refine hc (Sum.inl (Sum.inl p)) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm (Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, hb]; rfl⟩)
  · refine hc (Sum.inl (Sum.inl p)) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm (Or.inl ⟨1, by rw [zpow_one, throughPerm_apply]; rfl⟩)
  · exact hc _ rfl rfl

variable [DecidableEq κ]

/-- In the radial diagram with a diagram placed into its hole, the curve that continues an arc
of the inner diagram reaches the end of this arc on the outer circle or at an inner hole. -/
theorem radial_iterate_throughStep (E : ArcDiagram κ ls k) (i : Fin 1) (w : ArcEnd κ ls k) :
    ∃ m, (throughStep (substArc (radial k) fun _ => E) substSeam)^[m] (Sum.inr ⟨i, w⟩) =
      substIncl (radialIncl w) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases w with q | y
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

variable [Fintype κ]

/-- The arcs of the diagram obtained by placing a diagram into the hole of the radial diagram are
the arcs of that diagram. -/
theorem radialProj_subst_pair (E : ArcDiagram κ ls k)
    (z : ArcEnd (Σ _ : Fin 1, κ) (fun x => ls x.2) k) :
    radialProj (((radial k).subst fun _ => E).pair z) = E.pair (radialProj z) := by
  have ha := substArc_involutive (radial k) fun _ : Fin 1 => E
  have hb := substSeam_involutive (ι := Fin 1) (ks := fun _ => k) (k := k) (κ := fun _ => κ)
    (ls := fun _ => ls)
  have key : through (substArc (radial k) fun _ => E) substSeam (substIncl z) =
      substIncl (radialIncl (E.pair (radialProj z))) := by
    rcases z with q | ⟨⟨i, j⟩, p⟩
    · obtain ⟨m, hm⟩ := radial_iterate_throughStep E 0 (E.pair (Sum.inl q))
      exact through_eq_of_iterate ha hb rfl (m + 1) hm (substSeam_substIncl _)
    · obtain ⟨m, hm⟩ := radial_iterate_throughStep E i (E.pair (Sum.inr ⟨j, p⟩))
      exact through_eq_of_iterate ha hb rfl m hm (substSeam_substIncl _)
  rw [← substIncl_subst_pair] at key
  have h2 := congrArg (substProj z) key
  rw [substProj_substIncl, substProj_substIncl] at h2
  rw [h2, radialProj_radialIncl]

end Radial

section RadialAct

variable {k : ℕ}

/-- The numbering of the crossings of a tangle diagram placed into the hole of the radial
diagram. -/
def radialEquiv (n : ℕ) : Fin (∑ _ : Fin 1, n) ≃ Fin n :=
  finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaEquivProd (Fin 1) (Fin n)).trans (Equiv.uniqueProd (Fin n) (Fin 1)))

/-- The relabelling of a tangle diagram placed into the hole of the radial diagram, read on the
marked points of the diagram placed there. -/
theorem relabel_radialEquiv (n : ℕ) (x : ArcEnd (Fin (∑ _ : Fin 1, n)) (fun _ => 4) k) :
    TangleDiagram.relabel (radialEquiv n) (fun _ => 0) x =
      radialProj (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · change (Sum.inr ⟨radialEquiv n c, p + 0⟩ : ArcEnd (Fin n) (fun _ => 4) k) = _
    rw [add_zero]
    rfl

/-- The arcs of a tangle diagram placed into the hole of the radial diagram are its own arcs. -/
theorem act_radial_pair (h : (radial k).IsDrawable) (T : TangleDiagram k)
    (x : ArcEnd (Fin (∑ _ : Fin 1, T.numCrossings)) (fun _ => 4) k) :
    T.arcs.pair (TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0) x) =
      TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0)
        (((radial k).wireAct h fun _ => T).arcs.pair x) := by
  change _ = TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0)
    (reindexEnd finSigmaFinEquiv (((radial k).subst fun _ => T.arcs).pair
      (reindexEndSymm finSigmaFinEquiv x)))
  rw [relabel_radialEquiv, relabel_radialEquiv, reindexEndSymm_reindexEnd, radialProj_subst_pair]

/-- A tangle diagram placed into the hole of the radial diagram keeps its number of closed
curves. -/
theorem act_radial_loops (h : (radial k).IsDrawable) (T : TangleDiagram k) :
    ((radial k).wireAct h fun _ => T).arcs.loops = T.arcs.loops := by
  change (radial k).loops + ∑ _i : Fin 1, T.arcs.loops +
    Fintype.card (SubstLoop (radial k) fun _ : Fin 1 => T.arcs) = T.arcs.loops
  have := radial_isEmpty_substLoop T.arcs
  rw [Fintype.card_eq_zero, Fin.sum_univ_one, add_zero]
  exact zero_add _

/-- A tangle diagram placed into the hole of the radial diagram keeps its over strands. -/
theorem act_radial_oddOver (h : (radial k).IsDrawable) (T : TangleDiagram k)
    (c : Fin (∑ _ : Fin 1, T.numCrossings)) :
    T.oddOver (radialEquiv T.numCrossings c) =
      (((radial k).wireAct h fun _ => T).oddOver c !=
        decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3)) := by
  rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
  rfl

/-- Placing a tangle diagram into the hole of the radial diagram gives the same tangle diagram,
up to relabelling. -/
theorem act_radial_iso (h : (radial k).IsDrawable) (T : TangleDiagram k) :
    ((radial k).wireAct h fun _ => T).CodeIso T :=
  ⟨act_radial_loops h T, radialEquiv T.numCrossings, fun _ => 0, act_radial_pair h T,
    act_radial_oddOver h T⟩

/-- An oriented tangle diagram placed into the hole of the radial diagram keeps its
directions. -/
theorem actStart_radial {s : List Bool} (T : OrientedTangleDiagram s)
    (x : ArcEnd (Fin (∑ _ : Fin 1, T.numCrossings)) (fun _ => 4) s.length) :
    T.start (TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0) x) =
      actStart (s := s) (fun _ : Fin 1 => T)
        (substIncl (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x)) := by
  rw [relabel_radialEquiv]
  generalize reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x = z
  rcases z with q | ⟨⟨i, j⟩, p⟩
  · exact T.start_outer q
  · rfl

/-- Placing an oriented tangle diagram into the hole of the radial diagram gives the same
oriented tangle diagram, up to relabelling. -/
theorem wireActOriented_radial_iso {s : List Bool} (h : (radial s.length).IsDrawable)
    (h' : (radial s.length).IsOrientedBy (fun _ => s) s) (T : OrientedTangleDiagram s) :
    ((radial s.length).wireActOriented h h' fun _ => T).CodeIso T :=
  ⟨act_radial_loops h T.toTangleDiagram, radialEquiv T.numCrossings, fun _ => 0,
    act_radial_pair h T.toTangleDiagram, act_radial_oddOver h T.toTangleDiagram,
    actStart_radial T⟩

end RadialAct

section Oriented

/-- Renaming the holes of an oriented arc diagram gives an oriented arc diagram. -/
theorem IsOrientedBy.reindex {ι ι' : Type*} {ss : ι → List Bool} {s : List Bool}
    {D : ArcDiagram ι (fun i => (ss i).length) s.length} (hD : D.IsOrientedBy ss s)
    (e : ι ≃ ι') : IsOrientedBy (fun j => ss (e.symm j)) s (D.reindex e) := by
  have h : ∀ x, isStart (fun j => ss (e.symm j)) s x =
      isStart ss s (reindexEndSymm (ks := fun i => (ss i).length) e x) := by
    rintro (q | ⟨j, p⟩) <;> rfl
  intro x
  change isStart (fun j => ss (e.symm j)) s (reindexEnd e (D.pair (reindexEndSymm e x))) = _
  rw [h, reindexEndSymm_reindexEnd, hD, h]

/-- Placing oriented arc diagrams into the holes of an oriented arc diagram gives an oriented
arc diagram, whose holes carry the strings of the holes of the pieces. -/
theorem IsOrientedBy.subst {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ss : ι → List Bool} {s : List Bool}
    {ts : ∀ i, κ i → List Bool} {D : ArcDiagram ι (fun i => (ss i).length) s.length}
    (hD : D.IsOrientedBy ss s)
    {E : ∀ i, ArcDiagram (κ i) (fun j => (ts i j).length) (ss i).length}
    (hE : ∀ i, (E i).IsOrientedBy (ts i) (ss i)) :
    IsOrientedBy (fun x : Σ i, κ i => ts x.1 x.2) s (D.subst E) := by
  let F : SubstEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) → Bool :=
    Sum.elim (isStart ss s) fun y => isStart (ts y.1) (ss y.1) y.2
  have hF : ∀ z, F (substIncl z) = isStart (fun x : Σ i, κ i => ts x.1 x.2) s z := by
    rintro (q | ⟨⟨i, j⟩, p⟩) <;> rfl
  have hFa : ∀ z, F (substArc D E z) = !F z := by
    rintro (x | ⟨i, x⟩)
    · exact hD x
    · exact hE i x
  have hFb : ∀ z, substSeam z ≠ z → F (substSeam z) = !F z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) hz
    · exact absurd rfl hz
    · exact (Bool.not_not _).symm
    · rfl
    · exact absurd rfl hz
  intro x
  rw [← hF, substIncl_subst_pair, through_flip hFa hFb, hF]

end Oriented

end ArcDiagram

end BarNatan
