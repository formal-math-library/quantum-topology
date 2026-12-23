import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Faces.Regions
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.CycleFace
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Maps
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.NoMonogon
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Dichotomy

/-!
# Good levels and two fillings

If the components off the sphere in the source are simply connected, the faces on the dual sphere
do not represent all periodic types, so on the sphere in the source a face is bounded by a
Scharlemann cycle. But there is none when the first homology of the target has no torsion, so then
there are no good levels.

## Main results

* `Canon.SpherePair.Gluing.GoodLevels.Drawing.exists_scharlemannCycle`
* `Canon.SpherePair.Gluing.GoodLevels.not_hasSimplyConnectedSides`
-/

noncomputable section

open Set Function Metric
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair.Gluing.GoodLevels.Drawing

/-- All vertices of a Scharlemann cycle have one sign (`LabelledGraph.sign_eq_of_cycle`, whose
file imports the surgeries of Property R). -/
private theorem sign_eq_of_cycle {W G : Type*} {n : ℕ} {Γ : LabelledGraph W n}
    {reg : GraphDart W n → G} (hn : 1 < n)
    (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d))) {p : ℕ} [NeZero p]
    {v : ZMod p → W} {i : ZMod n} (hedge : ∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i)) (k : ZMod p) :
    Γ.sign (v k) = Γ.sign (v 0) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hlabel : ∀ c k, reg c = reg (v k, i) → c.2 = i := fun c k h => by
    obtain ⟨j, rfl⟩ := (hface c).1 (h.trans ((hface _).2 ⟨k, rfl⟩))
    rfl
  have hstep : ∀ k, Γ.sign (v (k + 1)) = Γ.sign (v k) := fun k => by
    cases hk : Γ.sign (v k)
    · have h := hreg (v k, i + 1)
      rw [hedge, show Γ.after (v k, i + 1) = (v k, i) by simp [LabelledGraph.after, hk]] at h
      have := hlabel _ k h.symm
      cases hk' : Γ.sign (v (k + 1)) <;> simp_all [LabelledGraph.before]
    · have h := hreg (v (k + 1), i)
      rw [← hedge, Γ.edge_edge, show Γ.before (v k, i + 1) = (v k, i) by
        simp [LabelledGraph.before, hk], hedge] at h
      have := hlabel _ k h
      cases hk' : Γ.sign (v (k + 1)) <;> simp_all [LabelledGraph.after]
  have : ∀ l : ℕ, Γ.sign (v l) = Γ.sign (v 0) := fun l => by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.cast_succ, hstep, ih]
  simpa using this k.val

variable {S : Gluing} {L : S.GoodLevels} (D : L.Drawing)

/-- **The graph on the level of the knot has a Scharlemann cycle** of two or more vertices of one
sign, which is all the boundary of a face. -/
theorem exists_scharlemannCycle (hsc : L.level.HasSimplyConnectedSides) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → ZMod L.level.points.card)
      (i : ZMod (S.framing.natAbs * L.dualLevel.points.card)), 1 < p ∧ Injective v ∧
      (∀ k, D.knotMap.sign (v k) = D.knotMap.sign (v 0)) ∧
      (∀ k, D.knotMap.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, D.knotDraw.cornerRegion D.knotMap c = D.knotDraw.cornerRegion D.knotMap (v 0, i) ↔
        ∃ k, c = (v k, i) := by
  classical
  have : Fintype (range D.dualDraw.sector) := Fintype.ofFinite _
  obtain ⟨R, hR, hcompl⟩ := D.dualDraw.exists_regions (Γ := D.dualMap) D.before_rotation_dualDraw
    D.base_dualDraw fun _ => rfl
  obtain ⟨τ, hτ, hfail⟩ := D.exists_periodic_type_not_uniform_region hsc R hR hcompl fun x _ => by
    obtain ⟨d, hd⟩ := x.2
    have hx : R.region (D.dualMap.after d) = x := by
      rw [hR]; exact Subtype.ext ((D.dualDraw.cornerRegion_after d).trans hd)
    obtain ⟨c', hne, he⟩ := D.exists_ne_cornerRegion_eq_dual (D.dualMap.after d)
    exact ⟨_, c', hne.symm, hx, by rw [hR] at hx ⊢; exact he.trans hx⟩
  have hreg : ∀ d, D.knotDraw.cornerRegion D.knotMap (D.knotMap.after d) =
      D.knotDraw.cornerRegion D.knotMap (D.knotMap.before (D.knotMap.edge d)) := fun d =>
    Subtype.ext <| by
      rw [D.knotDraw.cornerRegion_after, D.knotDraw.cornerRegion_before D.before_rotation_knotDraw]
      exact D.knotDraw.sector_side d
  obtain ⟨p, hp, v, i, hv, hedge, hface⟩ :=
    D.paired.exists_scharlemann_cycle_of_not_uniform (card_dual_le (L := L)) R hτ hfail
      (D.knotDraw.cyclesSeparate D.before_rotation_knotDraw D.base_knotDraw fun _ => rfl) hreg
      (D.knotDraw.reflTransGen_cross D.before_rotation_knotDraw D.base_knotDraw)
  refine ⟨p, hp, v, i, lt_of_le_of_ne (Nat.pos_of_neZero p) fun h => ?_, hv,
    sign_eq_of_cycle (one_lt_knot_positions (L := L)) hreg hedge hface, hedge, hface⟩
  subst h
  obtain ⟨c', hne, he⟩ := D.exists_ne_cornerRegion_eq_knot (v 0, i)
  obtain ⟨k, rfl⟩ := (hface c').1 he
  exact hne (by rw [Subsingleton.elim k 0])

end Canon.SpherePair.Gluing.GoodLevels.Drawing

namespace Canon.SpherePair.Gluing

/-- **No good levels.** A gluing into a connected manifold whose first homology has no torsion has
no good levels whose sphere in the source has simply connected sides. -/
theorem GoodLevels.not_hasSimplyConnectedSides {S : Gluing} [ConnectedSpace S.target.carrier]
    (htf : ∀ x (a : Abelianization (FundamentalGroup S.target.carrier x)), IsOfFinOrder a → a = 1)
    (L : S.GoodLevels) : ¬ L.level.HasSimplyConnectedSides := by
  intro hsc
  obtain ⟨D⟩ := L.nonempty_drawing
  obtain ⟨p, _, v, i, hp, hv, hsign, hedge, hface⟩ := D.exists_scharlemannCycle hsc
  obtain ⟨C⟩ := D.nonempty_scharlemannCycle hp hv hsign hedge hface
  exact (isEmpty_scharlemannCycle htf L.level L.dualLevel).false C

end Canon.SpherePair.Gluing

end
