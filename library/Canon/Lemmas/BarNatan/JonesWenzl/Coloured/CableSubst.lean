/-
Cables of diagrams placed into holes of cables.
-/
import Canon.Khovanov.ColouredTangle.CableArcs
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands
import Canon.Lemmas.BarNatan.PlanarMapComp

/-!
# Cables and substitution

When the cables of diagrams are placed into the cable of a diagram, each curve of the diagrams
becomes `m` parallel curves.  With directions of the curves the places in a band are counted from
one side, and then a place is kept along a whole curve.

## Main results

* `BarNatan.ArcDiagram.substRel_cablePoint`: the curves of the cables.
* `BarNatan.ArcDiagram.cablePoint_substIncl`: their free ends.
-/

namespace BarNatan

namespace ArcDiagram

variable {ι : Type} {ks ks' : ι → ℕ} {k m : ℕ} {κ : ι → Type} {ls ls' : ∀ i, κ i → ℕ}
  (hks : ∀ i, ks' i = ks i * m) (hls : ∀ i j, ls' i j = ls i j * m)

/-- The marked points of the cable of a diagram in the hole `i`. -/
def innerCableEnd (i : ι) :
    ArcEnd (κ i) (ls i) (ks i) × Fin m ≃ ArcEnd (κ i) (ls' i) (ks' i) :=
  (cableEnd m (hls i)).trans (Equiv.sumCongr (finCongr (hks i).symm) (Equiv.refl _))

/-- The point at the place `p` of the band through a point of the diagrams, places being counted
at the points with `σ`. -/
def cablePoint (σ : SubstEnd ι ks k κ ls → Bool) (z : SubstEnd ι ks k κ ls) (p : Fin m) :
    SubstEnd ι ks' (k * m) κ ls' :=
  match z with
  | Sum.inl x => Sum.inl (cableEnd m hks (x, if σ (Sum.inl x) then p else p.rev))
  | Sum.inr ⟨i, x⟩ =>
    Sum.inr ⟨i, innerCableEnd hks hls i (x, if σ (Sum.inr ⟨i, x⟩) then p else p.rev)⟩

/-- A point of a diagram in a hole, as a point of the cable. -/
theorem cablePoint_substIncl (σ : SubstEnd ι ks k κ ls → Bool)
    (u : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) (p : Fin m) :
    cablePoint hks hls σ (substIncl u) p =
      substIncl (cableEnd m (ks' := fun x : Σ i, κ i => ls' x.1 x.2) (fun x => hls x.1 x.2)
        (u, if σ (substIncl u) then p else p.rev)) := by
  rcases u with q | ⟨⟨i, j⟩, r⟩ <;> rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
  {D' : ArcDiagram ι ks' (k * m)} {E' : ∀ i, ArcDiagram (κ i) (ls' i) (ks' i)}

omit [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- **The curves of cables in cables**: the places are kept along a curve. -/
theorem substRel_cablePoint
    (hD : ∀ x p, D'.pair (cableEnd m hks (x, p)) = cableEnd m hks (D.pair x, p.rev))
    (hE : ∀ i x p, (E' i).pair (innerCableEnd hks hls i (x, p)) =
      innerCableEnd hks hls i ((E i).pair x, p.rev))
    {σ : SubstEnd ι ks k κ ls → Bool} (hσ : ∀ z, σ (substArc D E z) = !σ z)
    (hσs : ∀ i q, σ (Sum.inr ⟨i, Sum.inl q⟩) = !σ (Sum.inl (Sum.inr ⟨i, q⟩)))
    {z w : SubstEnd ι ks k κ ls} (h : SubstRel D E z w) (p : Fin m) :
    SubstRel D' E' (cablePoint hks hls σ z p) (cablePoint hks hls σ w p) := by
  have hrev : ∀ b : Bool, (if (!b) = true then p else p.rev) =
      (if b = true then p else p.rev).rev := by
    rintro (_ | _) <;> simp
  have hseam : ∀ i q, SubstRel D' E' (cablePoint hks hls σ (Sum.inl (Sum.inr ⟨i, q⟩)) p)
      (cablePoint hks hls σ (Sum.inr ⟨i, Sum.inl q⟩) p) := fun i q => by
    have e : cablePoint hks hls σ (Sum.inr ⟨i, Sum.inl q⟩) p =
        substSeam (cablePoint hks hls σ (Sum.inl (Sum.inr ⟨i, q⟩)) p) := by
      show (Sum.inr ⟨i, innerCableEnd hks hls i (Sum.inl q, _)⟩ : SubstEnd ι ks' (k * m) κ ls') = _
      rw [hσs, hrev]
      refine congrArg (fun r => (Sum.inr ⟨i, Sum.inl r⟩ : SubstEnd ι ks' (k * m) κ ls'))
        (Fin.ext ?_)
      exact congrArg (fun r => ((finProdFinEquiv (q, r) : Fin (ks i * m)) : ℕ)) (Fin.rev_rev _)
    rw [e]
    exact curveSetoid_apply_seam (substArc_involutive D' E') substSeam_involutive _
  refine Quotient.exact (curveSetoid_eq_of_forall (substArc_involutive D E) substSeam_involutive
    (fun z => Quotient.mk (curveSetoid (substArc_involutive D' E') substSeam_involutive)
      (cablePoint hks hls σ z p)) (fun z => Quotient.sound ?_) (fun z => Quotient.sound ?_) h)
  · refine (curveSetoid _ _).symm' ?_
    have e : cablePoint hks hls σ (substArc D E z) p =
        substArc D' E' (cablePoint hks hls σ z p) := by
      have h' := hσ z
      rcases z with x | ⟨i, x⟩
      · show (Sum.inl (cableEnd m hks (D.pair x, _)) : SubstEnd ι ks' (k * m) κ ls') = _
        rw [show σ (Sum.inl (D.pair x)) = !σ (Sum.inl x) from h', hrev]
        exact congrArg Sum.inl (hD x _).symm
      · show (Sum.inr ⟨i, innerCableEnd hks hls i ((E i).pair x,
            if σ (Sum.inr ⟨i, (E i).pair x⟩) = true then p else p.rev)⟩ :
          SubstEnd ι ks' (k * m) κ ls') = _
        rw [show σ (Sum.inr ⟨i, (E i).pair x⟩) = !σ (Sum.inr ⟨i, x⟩) from h', hrev]
        exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : SubstEnd ι ks' (k * m) κ ls')) (hE i x _).symm
    rw [e]
    exact curveSetoid_apply_arc (substArc_involutive D' E') substSeam_involutive _
  · rcases z with (q | ⟨i, q⟩) | ⟨i, (q | y)⟩
    · exact (curveSetoid _ _).refl' _
    · exact (hseam i q).symm
    · exact hseam i q
    · exact (curveSetoid _ _).refl' _

end ArcDiagram

end BarNatan
