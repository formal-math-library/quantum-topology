/-
Smoothing a crossing of a planar code: the flows of the smoothed code have face potentials.
-/
import Canon.Lemmas.Diagram.DetachCycles

/-!
# Flows on a planar code with one crossing smoothed

A code is planar exactly when each of its integer flows has a rational face potential
(`Diagram.PD.isPlanar_iff_flows_coboundaries`).  This file proves that statement for the code that
is left when one crossing of a planar code has been smoothed, in a form in which the smoothed
code occurs only through its number of crossings `N` and its pairing `e` of the darts
`Fin N × ZMod 4`: no structure has to be built on these data before the theorem can be used.

## Main results

* `Diagram.PD.IsPlanar.flows_coboundaries_of_smoothed`: let `c` be a crossing of a planar code `D`
  and `s` a state.  If the crossings `Fin N` are identified by an injection `f` with the crossings
  of `D` other than `c` so that the pairing `e` is the pairing of `D` with the two arcs of the
  smoothing of `s` at `c` cut out, then every integer flow for `e` has a rational face potential.

For the code `D.resolve c b` the data are `N = D.numCrossings - 1`, `e = (D.resolve c b).edge`
and `f = Diagram.PD.skip c`; a definition of the smoothed code that has to know its planarity
beforehand can use the theorem for the same `N`, `e` and `f`.

The proof lets a flow of the smoothed code run through the smoothed crossing along the two arcs
of the smoothing, which gives a flow on `D`, and restricts a face potential of that flow.
-/

namespace Diagram

namespace PD

/-- **The flows of a planar code with a crossing smoothed have face potentials.**  Let `c` be a
crossing of a planar code `D` and `s` a state.  Let `e` be a map of `Fin N × ZMod 4` to itself and
`f` an injection of `Fin N` onto the crossings of `D` other than `c` such that `e` corresponds to
the arcs of `D` after the two arcs of the smoothing of `s` at `c` have been cut out.  Then every
integer function `z` on `Fin N × ZMod 4` that changes sign along `e` and whose four values at each
index add up to zero is of the form `z d = g d - g (e d)` for a rational function `g` that is
constant along the map `d ↦ ((e d).1, (e d).2 + 1)`. -/
theorem IsPlanar.flows_coboundaries_of_smoothed {D : PD} (hD : D.IsPlanar) (c : D.Crossing)
    (s : D.State) {N : ℕ} (e : Fin N × ZMod 4 → Fin N × ZMod 4) (f : Fin N → D.Crossing)
    (hf : Function.Injective f) (hc : ∀ x, f x ≠ c) (hsurj : ∀ d, d ≠ c → ∃ x, f x = d)
    (hedge : ∀ x : Fin N × ZMod 4, (f (e x).1, (e x).2) =
      detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2))
        (f x.1, x.2))
    (z' : Fin N × ZMod 4 → ℤ) (hz' : ∀ d, z' (e d) = -z' d)
    (hc' : ∀ x, ∑ i : ZMod 4, z' (x, i) = 0) :
    ∃ g : Fin N × ZMod 4 → ℚ, (∀ d, g ((e d).1, (e d).2 + 1) = g d) ∧
      ∀ d, (z' d : ℚ) = g d - g (e d) := by
  classical
  -- the flow, as a function on the darts of `D` away from `c`
  have hex : ∃ zE : D.Dart → ℤ, (∀ x : Fin N × ZMod 4, zE (f x.1, x.2) = z' x) ∧
      ∀ d : D.Dart, d.1 = c → zE d = 0 := by
    refine ⟨fun d => if h : ∃ x, f x = d.1 then z' (h.choose, d.2) else 0, fun x => ?_,
      fun d hd => dif_neg fun ⟨x, hx⟩ => hc x (hx.trans hd)⟩
    have h : ∃ y, f y = ((f x.1, x.2) : D.Dart).1 := ⟨x.1, rfl⟩
    change (if h : ∃ y, f y = ((f x.1, x.2) : D.Dart).1 then z' (h.choose, x.2) else 0) = z' x
    rw [dif_pos h]
    exact congrArg z' (Prod.ext (hf h.choose_spec) rfl)
  obtain ⟨zE, hzE, hzEc⟩ := hex
  have hzE_edge : ∀ d, zE (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2)
      (D.smooth s (c, 2)) d) = -zE d := by
    intro d
    by_cases hd : d.1 = c
    · have hd' : ((c, d.2) : D.Dart) = d := Prod.ext hd.symm rfl
      have h := D.detach_smooth_fst_eq s c d.2
      rw [hd'] at h
      rw [hzEc _ h, hzEc _ hd, neg_zero]
    · obtain ⟨x, hx⟩ := hsurj d.1 hd
      have hd' : d = (f x, d.2) := Prod.ext hx.symm rfl
      rw [hd', ← hedge (x, d.2), hzE, hzE (x, d.2), hz']
  -- its extension to a flow of `D`
  obtain ⟨z, hz, hzaway, hzS⟩ := D.exists_flow_of_detach_smooth s c zE hzE_edge
  have hkirchhoff : ∀ c', ∑ i : ZMod 4, z (c', i) = 0 := by
    intro c'
    by_cases hcc : c' = c
    · rw [hcc]
      have h0 := hzS (c, 0) rfl
      have h2 := hzS (c, 2) rfl
      have hsum : ∑ i : ZMod 4, z (c, i) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) :=
        Fin.sum_univ_four fun i : ZMod 4 => z (c, i)
      rw [hsum]
      rcases D.smooth_zero_two s c with ⟨e0, e2⟩ | ⟨e0, e2⟩
      · rw [e0] at h0
        rw [e2] at h2
        linarith
      · rw [e0] at h0
        rw [e2] at h2
        linarith
    · obtain ⟨x, rfl⟩ := hsurj c' hcc
      have e' : ∀ i : ZMod 4, z (f x, i) = z' (x, i) := fun i => by
        rw [hzaway (f x, i) hcc]
        exact hzE (x, i)
      rw [Finset.sum_congr rfl fun i _ => e' i]
      exact hc' x
  -- a face potential on `D` restricts to one for the smoothed pairing
  obtain ⟨g, hface, hpot⟩ := hD.exists_flow_potential z hz hkirchhoff
  have hrot : ∀ y, g (D.rot y) = g (D.edge y) := fun y => by
    have h := hface (D.edge y)
    rwa [D.edge_edge] at h
  have hres := D.potential_detach_smooth_eq hface hpot s c hzS
  refine ⟨fun x => g (f x.1, x.2), fun x => ?_, fun x => ?_⟩
  · have hx : ((f x.1, x.2) : D.Dart).1 ≠ c := hc x.1
    have h2 := hres _ (D.detach_smooth_fst_ne s c _ hx)
    rw [detach_involutive (detach_involutive D.edge_edge _ _) _ _ (f x.1, x.2)] at h2
    change g (D.rot (f (e x).1, (e x).2)) = g (f x.1, x.2)
    rw [hedge x, hrot, h2]
  · have hx : ((f x.1, x.2) : D.Dart).1 ≠ c := hc x.1
    change (z' x : ℚ) = g (f x.1, x.2) - g (f (e x).1, (e x).2)
    rw [hedge x, hres _ hx, ← hpot, hzaway _ hx, hzE]

end PD

end Diagram
