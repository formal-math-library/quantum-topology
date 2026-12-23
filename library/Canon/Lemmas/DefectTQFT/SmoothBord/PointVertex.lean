/-
Vertices of a complex in point strata.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.OrientedStratified.LocalSign
import Canon.Lemmas.OrientedStratified.MarkedCircle

/-!
# Vertices in point strata

A complex that looks like the cone over a decorated sphere has at the apex the label and the sign of
the cone.  It is modelled on defect data there as soon as its link, with all orientations reversed,
is the sphere that the data prescribe.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.label_apex`,
  `DefectTQFT.StratifiedComplex.IsOpenPart.orient_apex`
* `DefectTQFT.StratifiedComplex.isModelledAt_of_equivalent_reverse`
-/

open Set OrientedStratified

universe u

namespace DefectTQFT.StratifiedComplex

section Apex

variable {n : ℕ} {L : Fin (n + 2) → Type u} {P : StratifiedComplex L 0} {v : ℕ} {a : L 0} {ε : ℤˣ}
  {S : Decorated fullSpace (fun i : Fin (n + 1) => L i.succ) (UnitSphere n)}
  {f : Euc (n + 1) → P.Space}

/-- The apex of a cone has the label of the cone. -/
theorem IsOpenPart.label_apex (hf : P.IsOpenPart (S.cone a ε).toStratification (S.cone a ε).label f)
    (hv : (f 0).1 = Pi.single v 1) : P.label {v} = some ⟨0, a⟩ := by
  have h := hf.labelAt_eq 0
  rw [labelAt, support_eq_singleton hv] at h
  exact h.trans (congrArg some (dif_pos rfl))

/-- The apex of a cone has the sign of the cone. -/
theorem IsOpenPart.orient_apex
    (hf : P.IsOpenPart (S.cone a ε).toStratification (S.cone a ε).label f)
    (hv : (f 0).1 = Pi.single v 1) : P.orient {v} = ε := by
  have h0 : (0 : Euc (n + 1)) ∈ (S.cone a ε).stratum 0 := ⟨rfl, fun i hi => absurd hi i.not_lt_zero⟩
  have hs : Subsingleton ((S.cone a ε).stratum 0) := ⟨fun x y =>
    Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩
  obtain ⟨c, hc, hc0⟩ := ((S.cone a ε).strataAtlas 0).exists_mem_source ⟨0, h0⟩
  obtain ⟨g, hg, -⟩ := hf.isOriented_stratum hc (s := {v}) rfl ⟨_, hf.label_apex hv, rfl⟩ ⟨0, h0⟩
    hc0 (support_eq_singleton hv) (by simp [fullSpace])
  rw [← MarkedCircle.sign_of_mem_signAtlas ε hc hc0]
  exact (mul_eq_one_iff_eq_inv.1 hg.eq_one).trans (Int.units_inv_eq_self _)

end Apex

/-- A vertex in a point stratum is modelled on the defect data if its link, with all orientations
reversed, is the sphere that they prescribe for its label and sign. -/
theorem isModelledAt_of_equivalent_reverse {n : ℕ} {D : DefectData.{u} (n + 1)}
    {P : StratifiedComplex D.Label 0} {v : ℕ} {a : D.Label 0} (hv : P.label {v} = some ⟨0, a⟩)
    {S : StratifiedComplex D.Label 1} (hS : Class.mk S = D.adjacency 0 a (P.orient {v}))
    (e : Equivalent (P.link v) S.reverse) : IsModelledAt D.adjacency P v := by
  have hj := (joinSphere_self (⟨0, a⟩ : Σ i, D.Label i) 1 S).trans
    (congrArg (StratifiedComplex.map · (2 * · + 1)) (if_pos rfl))
  obtain ⟨e₂, -⟩ := exists_iso_map S.reverse (f := (2 * · + 1)) fun p _ q _ h => by
    simp only at h; omega
  exact ⟨⟨0, a⟩, 1, hv, Nat.zero_le _, .inr ⟨0, a, P.orient {v}, S, rfl, hS, fun _ => one_mul _,
    fun h => absurd h (lt_irrefl _), fun _ => rfl, equivalence_equivalent.trans e ⟨hj.symm ▸ e₂⟩⟩⟩

end DefectTQFT.StratifiedComplex
