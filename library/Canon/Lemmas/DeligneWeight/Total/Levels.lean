/-
The total complex of a semi-cosimplicial complex with weight filtrations.
-/
import Canon.Lemmas.DeligneWeight.Algebra.TwistedProduct
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels

/-!
# Total complexes of semi-cosimplicial complexes with weight filtrations

The complexes of the levels of a hypercovering form a semi-cosimplicial complex.  In its total
complex the elements of weight at most `m` have weight at most `m + p` on the level `p`.  So the
maps from one level to the next lower the weight, and the total complex is a twisted product of the
levels.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredLevels r`: the semi-cosimplicial complexes with weight
  filtrations and with `r` levels.
* `FurtherNotions.DeligneWeight.FilteredLevels.total K`: the total complex.
* `FurtherNotions.DeligneWeight.FilteredLevels.twistedProduct K`: it is a twisted product of the levels.
* `FurtherNotions.DeligneWeight.FilteredLevels.Hom.total f`: the map of the total complexes.
-/

namespace FurtherNotions.DeligneWeight

universe u v

open FilteredComplex

/-- A **semi-cosimplicial complex with weight filtrations**, with `r` levels. -/
structure FilteredLevels (r : ℕ) where
  /-- The complexes of the levels. -/
  obj : Fin r → FilteredComplex.{u}
  /-- The face maps. -/
  face : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) →
    FilteredComplex.Hom (obj ⟨p, Nat.lt_of_succ_lt hp⟩) (obj ⟨p + 1, hp⟩)
  face_face : ∀ (p : ℕ) (hp : p + 1 + 1 < r) (i j : Fin (p + 2)), i ≤ j → ∀ x,
    face (p + 1) hp j.succ (face p (Nat.lt_of_succ_lt hp) i x) =
      face (p + 1) hp i.castSucc (face p (Nat.lt_of_succ_lt hp) j x)

namespace FilteredLevels

variable {r : ℕ} (K : FilteredLevels.{u} r)

/-- The alternating sum of the face maps to each level. -/
def faceSum : (∀ p, K.obj p) →+ ∀ p, K.obj p where
  toFun x
    | ⟨0, _⟩ => 0
    | ⟨p + 1, hp⟩ => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • K.face p hp i (x ⟨p, _⟩)
  map_zero' := by
    funext ⟨p, hp⟩
    cases p <;> simp
  map_add' x y := by
    funext ⟨p, hp⟩
    cases p <;> simp [Finset.sum_add_distrib]

theorem faceSum_zero (x : ∀ p, K.obj p) (hp : 0 < r) : K.faceSum x ⟨0, hp⟩ = 0 := rfl

theorem faceSum_succ (x : ∀ p, K.obj p) (p : ℕ) (hp : p + 1 < r) : K.faceSum x ⟨p + 1, hp⟩ =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • K.face p hp i (x ⟨p, Nat.lt_of_succ_lt hp⟩) := rfl

theorem faceSum_faceSum (x : ∀ p, K.obj p) : K.faceSum (K.faceSum x) = 0 := by
  funext ⟨p, hp⟩
  match p with
  | 0 => rfl
  | 1 => simp [faceSum_succ, faceSum_zero]
  | p + 2 =>
    simp only [faceSum_succ, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
    refine WeightFiltration.sum_sum_eq_zero (fun j i => ((-1 : ℤ) ^ (j : ℕ) * (-1) ^ (i : ℕ)) •
      K.face (p + 1) hp j (K.face p (Nat.lt_of_succ_lt hp) i (x ⟨p, _⟩))) fun i j h => ?_
    rw [K.face_face p hp i j h, ← add_smul]
    simp [pow_succ, mul_comm]

/-- The **differential of the total complex**. -/
def totalD : (∀ p, K.obj p) →+ ∀ p, K.obj p where
  toFun x p := (-1 : ℤ) ^ (p : ℕ) • (K.obj p).d (x p) + K.faceSum x p
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp [add_add_add_comm]

theorem totalD_apply (x : ∀ p, K.obj p) (p : Fin r) :
    K.totalD x p = (-1 : ℤ) ^ (p : ℕ) • (K.obj p).d (x p) + K.faceSum x p := rfl

theorem totalD_totalD (x : ∀ p, K.obj p) : K.totalD (K.totalD x) = 0 := by
  funext p
  have h : K.faceSum (K.totalD x) p =
      -((-1 : ℤ) ^ (p : ℕ) • (K.obj p).d (K.faceSum x p)) + K.faceSum (K.faceSum x) p := by
    obtain ⟨_ | p, hp⟩ := p
    · simp [faceSum_zero]
    · simp only [faceSum_succ, totalD_apply, map_add, smul_add, Finset.sum_add_distrib, map_sum,
        map_zsmul, Finset.smul_sum, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
        neg_neg, Hom.map_d]
      congr 1
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [totalD_apply, h, faceSum_faceSum, totalD_apply]
  simp [(K.obj p).d_d]

variable {K} {n m : ℤ}

theorem faceSum_mem {x : ∀ p, K.obj p} (hx : ∀ p : Fin r, x p ∈ (K.obj p).weight (n - p) (m + p))
    (p : Fin r) : K.faceSum x p ∈ (K.obj p).weight (n + 1 - p) (m - 1 + p) := by
  obtain ⟨_ | p, hp⟩ := p
  · exact zero_mem _
  · rw [faceSum_succ]
    refine sum_mem fun i _ => zsmul_mem ?_ _
    have h := (K.face p hp i).map_mem (hx ⟨p, Nat.lt_of_succ_lt hp⟩)
    rwa [show n - (p : ℤ) = n + 1 - (p + 1 : ℕ) by push_cast; ring,
      show m + (p : ℤ) = m - 1 + (p + 1 : ℕ) by push_cast; ring] at h

variable (K) in
/-- The **total complex** of a semi-cosimplicial complex.  An element of weight at most `m` has
weight at most `m + p` on the level `p`. -/
abbrev total : FilteredComplex.{u} where
  carrier := ∀ p, K.obj p
  d := K.totalD
  weight n m := ⨅ p : Fin r, ((K.obj p).weight (n - p) (m + p)).comap (Pi.evalAddMonoidHom _ p)
  d_d := K.totalD_totalD
  monotone_weight n m m' h :=
    iInf_mono fun p => AddSubgroup.comap_mono (weight_le (by omega))
  d_mem {n m x} hx := AddSubgroup.mem_iInf.2 fun p => by
    have hx := AddSubgroup.mem_iInf.1 hx
    refine AddSubgroup.add_mem ((K.obj p).weight (n + 1 - p) (m + p)) (zsmul_mem ?_ _)
      (weight_le (by omega) (faceSum_mem hx p))
    rw [show n + 1 - (p : ℤ) = n - p + 1 by ring]
    exact (K.obj p).d_mem (hx p)

theorem mem_total_weight {x : ∀ p, K.obj p} :
    x ∈ K.total.weight n m ↔ ∀ p : Fin r, x p ∈ (K.obj p).weight (n - p) (m + p) :=
  AddSubgroup.mem_iInf

variable (K) in
/-- The total complex is a **twisted product** of the levels. -/
def twistedProduct : TwistedProduct K.total K.obj fun p => ((p : ℕ) : ℤ) where
  proj p := Pi.evalAddMonoidHom _ p
  exists_proj_eq x := ⟨x, fun _ => rfl⟩
  mem_weight_iff := mem_total_weight
  sign p := (-1) ^ (p : ℕ)
  proj_d {n m x} hx p := by
    have h := faceSum_mem (mem_total_weight.1 hx) p
    have h' : K.totalD x p - ((-1 : ℤˣ) ^ (p : ℕ)) • (K.obj p).d (x p) = K.faceSum x p := by
      rw [totalD_apply, Units.smul_def]
      simp
    exact h' ▸ h

/-- A **map of semi-cosimplicial complexes** with weight filtrations. -/
structure Hom (K : FilteredLevels.{u} r) (L : FilteredLevels.{v} r) where
  /-- The maps of the levels. -/
  app : ∀ p, FilteredComplex.Hom (K.obj p) (L.obj p)
  app_face : ∀ (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2)) (x),
    app ⟨p + 1, hp⟩ (K.face p hp i x) = L.face p hp i (app _ x)

/-- The **map of the total complexes** that a map of semi-cosimplicial complexes gives. -/
def Hom.total {K : FilteredLevels.{u} r} {L : FilteredLevels.{v} r} (f : Hom K L) :
    FilteredComplex.Hom K.total L.total where
  toFun :=
    { toFun x p := f.app p (x p)
      map_zero' := funext fun p => map_zero (f.app p)
      map_add' x y := funext fun p => map_add (f.app p) (x p) (y p) }
  map_d' x := funext fun p => by
    change f.app p (K.totalD x p) = L.totalD (fun p => f.app p (x p)) p
    rw [totalD_apply, totalD_apply, map_add, map_zsmul, (f.app p).map_d]
    congr 1
    obtain ⟨_ | p, hp⟩ := p
    · exact map_zero _
    · simp only [faceSum_succ, map_sum, map_zsmul, f.app_face]
  map_mem' hx := mem_total_weight.2 fun p => (f.app p).map_mem (mem_total_weight.1 hx p)

end FilteredLevels

end FurtherNotions.DeligneWeight
