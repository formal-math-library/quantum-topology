import Canon.FockGoncharov.DecorationInvolution
import Canon.Lemmas.Checks.FockGoncharov.DecoratedSystem
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The monodromy around a hole and the involutions of the holes

The monodromy of a twisted decorated `SL₂`-local system around a hole fixes the decoration of the
hole and is unipotent, so it is given by one number. This number is the horocycle length
`FockGoncharov.horocycleLength` in the coordinates of any ribbon graph. The involution of a hole
multiplies the decoration at the hole by this number and changes nothing else; its effect on the
coordinates is `FockGoncharov.twist`, and its effect on the functions of the moduli space is
`FockGoncharov.decorationInvolution`.

## Main results

* `Checks.LocalSystems.DecoratedSystem.monodromy_smul`: the monodromy around a hole.
* `Checks.LocalSystems.DecoratedSystem.coordinate_rescale_horocycleLength`: the coordinates after
  the involutions of some holes.
* `Checks.LocalSystems.exists_coordinate_chart_eq_decorationInvolution`: the functions
  `decorationInvolution Γ σ f`, for the coordinates `f` of all the charts.
-/

namespace Checks.LocalSystems

open FockGoncharov FockGoncharov.TrivalentRibbonGraph
open scoped MatrixGroups

variable {E K : Type*} [Field K] {Γ : TrivalentRibbonGraph E}

/-- The oriented edges with a given hole on the left are those of one round of the face path. -/
theorem sum_face [Fintype E] [DecidableEq E] (f : E × Bool → K) (d : E × Bool) :
    ∑ i ∈ Finset.range (Function.minimalPeriod Γ.left d), f (Γ.left^[i] d) =
      ∑ x, if Γ.hole x = Γ.hole d then f x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun i => Γ.left^[i] d) (fun i _ => ?_) ?_ ?_ fun _ _ => rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hole_left_eq]; exact ih (by simp_all; omega)
  · simpa [Set.InjOn] using Function.iterate_injOn_Iio_minimalPeriod (f := Γ.left) (x := d)
  · intro x hx
    obtain ⟨i, hi⟩ := (Quotient.exact (Finset.mem_filter.1 hx).2 :
      Γ.left.SameCycle x d).symm.exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod Γ.left d, ?_, ?_⟩
    · have := Function.minimalPeriod_pos_of_mem_periodicPts
        (Γ.left.injective.mem_periodicPts d)
      simpa using Nat.mod_lt i this
    · simp only [Function.iterate_mod_minimalPeriod_eq]
      rw [← hi, Equiv.Perm.coe_pow]

namespace DecoratedSystem

variable (L : DecoratedSystem Γ K)

/-- The transport along the first `n` edges of the face path that begins with `d`. -/
def faceTransport (n : ℕ) (d : E × Bool) : SL(2, K) :=
  ((List.range n).map fun i => L.glue (Γ.left^[i] d)).prod

/-- The transport along a face path begins with its first edge. -/
theorem faceTransport_succ (n : ℕ) (d : E × Bool) :
    L.faceTransport (n + 1) d = L.glue d * L.faceTransport n (Γ.left d) := by
  simp [faceTransport, List.range_succ_eq_map, Function.comp_def]

/-- The transport along a face path carries the decoration of the hole to itself. -/
theorem faceTransport_smul_vec_rot (n : ℕ) (d : E × Bool) :
    L.faceTransport n d • L.vec (Γ.rot (Γ.left^[n] d)) = L.vec (Γ.rot d) := by
  induction n generalizing d with
  | zero => simp [faceTransport]
  | succ n ih =>
    rw [faceTransport_succ, mul_smul, Function.iterate_succ_apply, ih, ← L.glue_smul_vec d]
    simp [left]

/-- The transport across the edge of `d` carries the decoration on the right of the next edge of the
face path to a combination of the two decorations at the edge of `d`. -/
theorem glue_smul_vec_left (d : E × Bool) :
    L.coordinate d.1 • L.glue d • L.vec (Γ.left d) =
      L.coordinate (Γ.left d).1 • L.vec d - L.coordinate (Γ.right d).1 • L.vec (Γ.rot d) := by
  have h1 : Γ.rot (Γ.rot (otherEnd d)) = Γ.left d := by
    rw [← Γ.rot.injective.eq_iff, Γ.rot_rot_rot]
    simp [left]
  have h2 := L.vec_relation (otherEnd d)
  rw [h1, show (otherEnd d).1 = d.1 from rfl, show Γ.rot (otherEnd d) = Γ.right d from rfl] at h2
  rw [← smul_comm (L.glue d), h2, smul_neg, smul_add, smul_comm (L.glue d), L.glue_smul_vec,
    smul_comm (L.glue d), show Γ.right d = Γ.rot (otherEnd d) from rfl, L.glue_smul_vec_rot]
  module

/-- The transport along a face path shears the decorations on its right by the sum of the terms of
the horocycle length at the corners that it passes. -/
theorem faceTransport_smul_vec (h0 : ∀ e, L.coordinate e ≠ 0) (n : ℕ) (d : E × Bool) :
    L.faceTransport n d • (L.coordinate (Γ.left^[n] d).1)⁻¹ • L.vec (Γ.left^[n] d) =
      (L.coordinate d.1)⁻¹ • L.vec d - (∑ i ∈ Finset.range n,
        L.coordinate (Γ.right (Γ.left^[i] d)).1 / (L.coordinate (Γ.left^[i] d).1 *
          L.coordinate (Γ.left (Γ.left^[i] d)).1)) • L.vec (Γ.rot d) := by
  induction n generalizing d with
  | zero => simp [faceTransport]
  | succ n ih =>
    have h1 : L.glue d • L.vec (Γ.rot (Γ.left d)) = L.vec (Γ.rot d) := by
      simpa [faceTransport] using L.faceTransport_smul_vec_rot 1 d
    have h2 : (L.coordinate (Γ.left d).1)⁻¹ • L.glue d • L.vec (Γ.left d) =
        (L.coordinate d.1)⁻¹ • L.vec d - (L.coordinate (Γ.right d).1 / (L.coordinate d.1 *
          L.coordinate (Γ.left d).1)) • L.vec (Γ.rot d) := by
      refine smul_right_injective _ (mul_ne_zero (h0 (Γ.left d).1) (h0 d.1)) ?_
      have h3 := L.glue_smul_vec_left d
      have h4 := h0 d.1
      have h5 := h0 (Γ.left d).1
      simp only [smul_sub, smul_smul]
      rw [show L.coordinate (Γ.left d).1 * L.coordinate d.1 * (L.coordinate (Γ.left d).1)⁻¹ =
        L.coordinate d.1 by field_simp, h3]
      congr 2 <;> field_simp
    rw [faceTransport_succ, mul_smul, Function.iterate_succ_apply, ih, smul_sub,
      smul_comm (L.glue d), smul_comm (L.glue d), h1, h2, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    module

/-- **The monodromy around a hole.** The monodromy `M` around the hole on the left of `d` is the
transvection `M v = v + α ⟨u, v⟩ u`, where `u` is the decoration of the hole, `⟨u, v⟩` is the area
and `α` is the horocycle length. So `⟨M v, v⟩ = α` for every `v` with `⟨u, v⟩ = 1`. -/
theorem monodromy_smul [Fintype E] [DecidableEq E] (h0 : ∀ e, L.coordinate e ≠ 0) (d : E × Bool)
    (v : Fin 2 → K) :
    L.faceTransport (Function.minimalPeriod Γ.left d) d • v = v +
      (horocycleLength Γ L.coordinate (Γ.hole d) * area (L.vec (Γ.rot d)) v) •
        L.vec (Γ.rot d) := by
  have h1 := L.faceTransport_smul_vec_rot (Function.minimalPeriod Γ.left d) d
  have h2 := L.faceTransport_smul_vec h0 (Function.minimalPeriod Γ.left d) d
  rw [Function.iterate_minimalPeriod] at h1 h2
  rw [sum_face fun x => L.coordinate (Γ.right x).1 / (L.coordinate x.1 *
    L.coordinate (Γ.left x).1), ← horocycleLength] at h2
  have h3 := h0 d.1
  have h4 : L.coordinate d.1 • v = area v (L.vec (Γ.rot d)) • L.vec d +
      area (L.vec d) v • L.vec (Γ.rot d) := by
    rw [← L.area_vec d]
    funext i
    fin_cases i <;> simp [area] <;> ring
  generalize horocycleLength Γ L.coordinate (Γ.hole d) = α at *
  generalize L.faceTransport (Function.minimalPeriod Γ.left d) d = M at *
  have h5 : M • L.vec d = L.vec d - (L.coordinate d.1 * α) • L.vec (Γ.rot d) := by
    refine smul_right_injective _ (inv_ne_zero h3) ?_
    change _ • M • _ = _ • (_ - _)
    rw [← smul_comm M, h2, smul_sub, smul_smul, inv_mul_cancel_left₀ h3]
  refine smul_right_injective _ h3 ?_
  change _ • M • _ = _ • (_ + _)
  rw [← smul_comm M, smul_add, h4, smul_add, smul_comm M, smul_comm M, h1, h5,
    show area (L.vec (Γ.rot d)) v = -area v (L.vec (Γ.rot d)) by simp only [area]; ring]
  module

/-- The same local system with the decoration at every hole multiplied by a number. -/
def rescale (c : Γ.Hole → K) : DecoratedSystem Γ K where
  glue := L.glue
  vec d := c (Γ.hole (otherEnd d)) • L.vec d
  glue_mul_glue := L.glue_mul_glue
  glue_smul_vec d := by
    have h : Γ.left (otherEnd (Γ.rot d)) = d := by simp [left, otherEnd_otherEnd_eq]
    rw [smul_comm, L.glue_smul_vec, otherEnd_otherEnd_eq, ← hole_left_eq Γ (otherEnd _), h]

/-- The coordinate of an edge is multiplied by the numbers of the holes on its two sides. -/
theorem coordinate_rescale (c : Γ.Hole → K) (e : E) :
    (L.rescale c).coordinate e =
      L.coordinate e * c (Γ.hole (e, false)) * c (Γ.hole (e, true)) := by
  have h := (L.rescale c).glue_smul_vec (e, false)
  change area (c (Γ.hole (e, true)) • L.vec _) ((L.rescale c).vec (Γ.rot (e, false))) = _
  rw [← h]
  change area _ (L.glue (e, false) • c (Γ.hole (e, false)) • L.vec (otherEnd (e, false))) = _
  rw [smul_comm, L.glue_smul_vec]
  simp only [area, coordinate, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The involutions in coordinates.** Let the decoration at every hole of `σ` be multiplied by the
horocycle length of the hole. Then the new coordinates are given by `twist`. -/
theorem coordinate_rescale_horocycleLength [Fintype E] [DecidableEq E] (σ : Finset Γ.Hole) :
    (L.rescale fun p => if p ∈ σ then horocycleLength Γ L.coordinate p else 1).coordinate =
      twist Γ σ L.coordinate :=
  funext fun e => L.coordinate_rescale _ e

end DecoratedSystem

variable (Γ) in
/-- **The involutions on the functions of the moduli space.** There is a twisted decorated local
system over the field of rational functions whose coordinates are the variables, such that the
following holds. When the decoration at every hole of `σ` is multiplied by the horocycle length of
the hole, the coordinates in all the charts become the images of the functions of `aAtlas` under
`decorationInvolution Γ σ`. -/
theorem exists_coordinate_chart_eq_decorationInvolution [Fintype E] [DecidableEq E] :
    ∃ L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ)), L.coordinate = coord ∧
      ∀ (σ : Finset Γ.Hole) (w : List E),
        ((L.rescale fun p => if p ∈ σ then horocycleLength Γ coord p else 1).chart w).coordinate =
          fun e => decorationInvolution Γ σ (aAtlas Γ w e) := by
  obtain ⟨L, hL⟩ := exists_coordinate_chart_eq_aAtlas Γ
  have h0 : L.coordinate = coord := hL []
  refine ⟨L, h0, fun σ w => ?_⟩
  have h1 := L.coordinate_rescale_horocycleLength σ
  rw [h0] at h1
  have h2 (w : List E) (e : E) :
      aChart Γ (twist Γ σ coord) w e = decorationInvolution Γ σ (aAtlas Γ w e) := by
    refine Eq.trans ?_ (map_aChart Γ (rescaleSubst Γ σ) coord w e).symm
    rw [funext (rescaleSubst_coord Γ σ)]
  have h3 (w : List E) (e : E) : aAtlas Γ w e ≠ 0 :=
    (isPositiveIn_aChart Γ (fun e => IsPositiveIn.coord e) w e).ne_zero_of_coord
  rw [DecoratedSystem.coordinate_chart _ fun w e => ?_, h1]
  · exact funext (h2 w)
  · rw [h1, h2]
    exact (map_ne_zero_iff _ (decorationInvolution Γ σ).injective).2 (h3 w e)

end Checks.LocalSystems
