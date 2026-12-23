import Canon.Bridge.Proofs.ShadowStateSum.Rows.EdgeSlots
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.CycleSignature

/-!
# Weights of regions on the row of a shadow

A weight of the regions with flux zero gives the triangles coordinates. A leg of a bundle keeps
its region along its sector, so in these coordinates nothing flows through a bundle of three,
nor through the four strands between the two halves of a true vertex.

## Main results

* `Canon.ShadowRow.region_chainTriangle`: the triangles of a sector are in one region.
* `Canon.ShadowRow.sum_flux_legStrand`: no flux through a bundle of a germ.
* `Canon.ShadowRow.sum_flux_core`: no flux through the four strands inside a true vertex.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines ShadowSignature

namespace Canon.ShadowRow

open SlicedTangle

/-- A leg that has passed its sector has one. -/
theorem sectors_of_passed (turned : Bool) (sectors : Fin 3 → Bool) {π : Fin 3 → Fin 3}
    (hπ : Function.Bijective π) :
    ∀ j : Fin ((stepList turned sectors π).length + 1), ∀ i : Fin 3,
      (stateFrom (stepList turned sectors π) π j).passed i = true → sectors i = true := by
  revert turned sectors π; decide +kernel

theorem flux_flipStrand {α : Type*} (z : α → ℝ) (a : α) (d : Bool) :
    flux z [(a, !d)] = -flux z [(a, d)] := by
  cases d <;> simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)
  [Nonempty (Triangle T)]

variable {Q : Type*} {region : Finset E → Q}
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  (hK : IsSpineComplex T)

include hbeside hK

omit [Nonempty (Triangle T)] in
/-- The triangles of a sector are in the region of its first. -/
theorem region_chainPoint {v x y : E} (hx : T.IsSingularEdge v x)
    (hy : ε.toFun ![v, x, y] = 1) {n : ℕ} (hn : n ≤ sectorLength ε v y) :
    region {v, chainPoint ε v x y n, chainPoint ε v x y (n + 1)} = region {v, x, y} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (by omega), Finset.pair_comm (chainPoint ε v x y n)]
    have h₀ := isOrderedFace_of_eq_one ε (chainPoint_spec ε hK hx hy (k := n) (by omega)).1
    obtain ⟨e, hr⟩ := chainPoint_spec ε hK hx hy hn
    obtain ⟨hvp, hvq, hpq, hf⟩ := isOrderedFace_triple.1 h₀
    exact hbeside v _ _ _ (hr (by omega)) (isOrderedFace_of_eq_one ε e)
      (isOrderedFace_triple.2 ⟨hvq, hvp, hpq.symm,
        by rwa [Finset.pair_comm _ (chainPoint ε v x y n)]⟩)

/-- The triangles of a sector are in one region. -/
theorem region_chainTriangle {v x y : E} (hx : T.IsSingularEdge v x)
    (hy : ε.toFun ![v, x, y] = 1) {n : ℕ} (hn : n ≤ sectorLength ε v y) :
    region (chainTriangle (T := T) ε v x y n).1 = region {v, x, y} := by
  rw [chainTriangle,
    val_toTriangle (isOrderedFace_of_eq_one ε (chainPoint_spec ε hK hx hy hn).1),
    region_chainPoint ε hbeside hK hx hy hn]

omit hbeside hK in
/-- The coordinates that weights of the regions give the triangles. -/
def regionWeight (region : Finset E → Q) (z : Q → ℝ) (Δ : Triangle T) : ℝ :=
  z (region Δ.1)

variable (z : Q → ℝ)

/-- The flux of a leg, its sector passed or not. -/
theorem flux_legStrand (g : Germ T) (s : GermState) (k : Fin 3)
    (hs : s.passed (s.order k) = true → HasSector ε F g.1.1 g.1.2 (s.order k)) :
    flux (regionWeight region z) [legStrand ε F g s k] =
      (ε.toFun ![g.1.1, g.1.2, F.side g.1.1 g.1.2 (s.order k)] : ℝ) *
        z (region {g.1.1, g.1.2, F.side g.1.1 g.1.2 (s.order k)}) := by
  classical
  set y := F.side g.1.1 g.1.2 (s.order k)
  have hy : T.IsOrderedFace ![g.1.1, g.1.2, y] := F.isOrderedFace_side g.2 _
  have hr : region (chainTriangle (T := T) ε g.1.1 g.1.2 y
      (if s.passed (s.order k) then sectorLength ε g.1.1 y else 0)).1 =
        region {g.1.1, g.1.2, y} := by
    split_ifs with h
    · exact region_chainTriangle ε hbeside hK g.2 (hs h).1 le_rfl
    · exact congrArg region (val_toTriangle hy)
  simp only [y] at hr
  simp only [legStrand, flux_cons, flux_nil, add_zero, regionWeight, hr, decide_eq_true_eq]
  rcases ε.toFun_eq_one_or _ hy with h | h <;> simp [y, h]

omit [Nonempty (Triangle T)] hbeside hK in
/-- The flux through a singular edge, by the legs of a germ. -/
theorem finsum_flux_eq_sum_side (g : Germ T) (z : Q → ℝ) :
    ∑ᶠ y, (ε.toFun ![y, g.1.1, g.1.2] : ℝ) * z (region {y, g.1.1, g.1.2}) =
      ∑ i, (ε.toFun ![g.1.1, g.1.2, F.side g.1.1 g.1.2 i] : ℝ) *
        z (region {g.1.1, g.1.2, F.side g.1.1 g.1.2 i}) := by
  obtain ⟨hinj, hside⟩ := F.side_spec _ _ g.2
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (F.side g.1.1 g.1.2))
    (fun y hy => ?_), Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [toFun_cyclic ε (F.side g.1.1 g.1.2 i) g.1.1 g.1.2, Finset.insert_comm (F.side _ _ i),
      Finset.pair_comm (F.side _ _ i)]
  · by_contra hne
    refine hy ?_
    simp only
    rw [← toFun_cyclic ε, ε.toFun_eq_zero _ fun h => hne ?_]
    · simp
    · obtain ⟨i, hi⟩ := (hside y).1 h
      simp [← hi]

omit hbeside hK [Nonempty (Triangle T)] in
/-- The legs at a bundle of a germ are three different ones, and only legs with sectors have
passed theirs. -/
theorem stateAt_spec (g : Germ T) {j : ℕ} (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) :
    Function.Bijective (stateAt ε F g.1.1 g.1.2 j).order ∧
      ∀ i, (stateAt ε F g.1.1 g.1.2 j).passed i = true → HasSector ε F g.1.1 g.1.2 i := by
  classical
  refine ⟨bijective_stateFrom_order _ _ (bijective_edgeOrder F g) ⟨j, Nat.lt_succ_of_le hj⟩,
    fun i hi => ?_⟩
  simpa using sectors_of_passed _ _ (bijective_edgeOrder F g) ⟨j, Nat.lt_succ_of_le hj⟩ i hi

variable {hT : T.faces.Finite} {z : Q → ℝ} (hz : z ∈ fluxFree hT ε region)
include hz

/-- **No flux through a bundle of a germ.** -/
theorem sum_flux_legStrand (g : Germ T) {s : GermState} (ho : Function.Bijective s.order)
    (hs : ∀ i, s.passed i = true → HasSector ε F g.1.1 g.1.2 i) :
    ∑ k, flux (regionWeight region z) [legStrand ε F g s k] = 0 := by
  rw [Finset.sum_congr rfl fun k _ => flux_legStrand ε F hbeside hK z g s k (hs _),
    Fintype.sum_bijective s.order ho _
      (fun i => (ε.toFun ![g.1.1, g.1.2, F.side g.1.1 g.1.2 i] : ℝ) *
      z (region {g.1.1, g.1.2, F.side g.1.1 g.1.2 i})) fun _ => rfl]
  exact (finsum_flux_eq_sum_side ε F g z).symm.trans (hz _ _)

/-- **No flux through the four strands between the letters `H` of a true vertex.** -/
theorem sum_flux_core (v : TrueVertex T) (second : Bool) :
    flux (regionWeight region z)
      [coreLeg ε F (v.germ F (cond second 3 0)) 0, coreLeg ε F (v.germ F (cond second 3 0)) 1,
        coreLeg ε F (v.germ F (cond second 2 1)) 1, coreLeg ε F (v.germ F (cond second 2 1)) 2] =
      0 := by
  classical
  have hsum : ∀ p, ∑ k, flux (regionWeight region z) [fullLeg ε F (v.germ F p) k] = 0 :=
    fun p => (Finset.sum_congr rfl fun k _ => rfl).trans
      (sum_flux_legStrand ε F hbeside hK hz (v.germ F p)
      (s := ⟨id, fun i => decide (HasSector ε F (v.germ F p).1.1 (v.germ F p).1.2 i)⟩)
      Function.bijective_id fun i hi => by simpa using hi)
  have hflag := fun p => (trueGerm_flags F v p).1
  have hcore : ∀ p k, coreLeg ε F (v.germ F p) k =
      fullLeg ε F (v.germ F p) ((if 2 ≤ p then ![1, 2, 0] else id) k) := fun p k => by
    rw [coreLeg_eq]
    refine congrArg (fullLeg ε F _) ?_
    by_cases hp : 2 ≤ p
    · rw [if_pos hp]
      exact congrFun (if_pos ((hflag p).2 hp)) k
    · rw [if_neg hp]
      exact congrFun (if_neg fun h => hp ((hflag p).1 h)) k
  have hflip : ∀ {p q : Fin 4} {i j : Fin 3}, planarTarget p i = q → planarTarget q j = p →
      flux (regionWeight region z) [fullLeg ε F (v.germ F q) j] =
        -flux (regionWeight region z) [fullLeg ε F (v.germ F p) i] := fun hp hq => by
    rw [fullLeg_true ε F hK v hp hq]
    exact flux_flipStrand _ _ _
  cases second
  · have hA := hsum 0
    have hB := hsum 1
    have hAB := hflip (p := 0) (q := 1) (i := 2) (j := 0) rfl rfl
    simp [Fin.sum_univ_three, hcore] at hA hB hAB ⊢
    linarith
  · have hA := hsum 3
    have hB := hsum 2
    have hAB := hflip (p := 3) (q := 2) (i := 0) (j := 1) rfl rfl
    simp [Fin.sum_univ_three, hcore] at hA hB hAB ⊢
    linarith

end Canon.ShadowRow

end
