import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Collar.Proofs.BulkCoord
import Canon.CobordismSingularities.Reduction.Proofs.ShiftPath
import Canon.Lemmas.CobordismSingularities.Coordinates
import Canon.Lemmas.CobordismSingularities.Shape

/-!
# The shift paths and the coordinates of singular strata

In length `k + 1` the enumeration `bulkCoord k` lists the radial coordinate of the greatest
codimension and then the body coordinates `q` with `2 ^ k ∣ q + 1`; in length `k` the enumeration
`bulkBody k` lists these body coordinates alone.  They avoid the coordinates of the links and the
radial coordinates of the codimensions up to `k`, and lie in the coordinates of every stratum of
codimension at most `k`, so their paths keep the supports and commute with the products with
cones.  The end of the path along `bulkCoord k` is the shift by one of a map back to length `k`.

## Main definitions

* `CobordismSingularities.Reduction.topRetract k`: the map of graphs from length `k + 1` back to
  length `k`.

## Main results

* `CobordismSingularities.Reduction.coneGraph_enumTriple_top`, `coneGraph_enumTriple_body`,
  `coneGraph_shift`, `coneGraph_topRetract`
-/

open CategoryTheory Bundle HigherBord
open CobordismSingularities
open CobordismSingularities.Collar (bulkBody bulkCoord)

noncomputable section

namespace CobordismSingularities.Reduction

variable {k i j p : ℕ} {t c : ℝ} {v : ℕ → ℝ}

/-! ### General enumerations -/

/-- A vector that vanishes on the enumerated coordinates passes through the shift. -/
theorem enumShift_add_of_vanish {e : ℕ → ℕ} (he : Function.Injective e) {u : ℕ → ℝ}
    (hu : ∀ i, u (e i) = 0) (c : ℝ) (v : ℕ → ℝ) :
    enumShift e c (u + v) = u + enumShift e c v := by
  funext p
  by_cases hp : ∃ i, e i = p
  · obtain ⟨i, rfl⟩ := hp
    cases i <;> simp [enumShift_apply_zero he, enumShift_apply_succ he, hu]
  · rw [not_exists] at hp
    simp [enumShift_apply_of_notMem hp]

/-- A vector that vanishes on the enumerated coordinates passes through the path. -/
theorem enumPath_add_of_vanish {e : ℕ → ℕ} (he : Function.Injective e) {u : ℕ → ℝ}
    (hu : ∀ i, u (e i) = 0) (t c : ℝ) (v : ℕ → ℝ) :
    enumPath e t c (u + v) = u + enumPath e t c v := by
  funext p
  simp only [enumPath, enumShift_add_of_vanish he hu, Pi.add_apply]
  ring

/-- A set of coordinates containing the enumerated ones is a support that the path keeps. -/
theorem enumPath_apply_eq_zero {e : ℕ → ℕ} {S : Set ℕ} (hS : ∀ i, e i ∈ S) (t c : ℝ)
    (hp : p ∉ S) (hv : v p = 0) : enumPath e t c v p = 0 := by
  rw [enumPath_apply_of_notMem (fun i (hi : e i = p) => hp (hi ▸ hS i)), hv]

/-- The shift commutes with a change of a coordinate outside the enumeration. -/
theorem enumShift_update {e : ℕ → ℕ} (he : Function.Injective e) (hp : ∀ i, e i ≠ p) (c a : ℝ)
    (v : ℕ → ℝ) :
    enumShift e c (Function.update v p a) = Function.update (enumShift e c v) p a := by
  funext q
  by_cases hq : ∃ i, e i = q
  · obtain ⟨i, rfl⟩ := hq
    cases i <;> simp [enumShift_apply_zero he, enumShift_apply_succ he, hp]
  · rw [not_exists] at hq
    rcases eq_or_ne q p with rfl | h <;> simp [enumShift_apply_of_notMem hq, *]

/-- The path commutes with a change of a coordinate outside the enumeration, so with the
reflection in it. -/
theorem enumPath_update {e : ℕ → ℕ} (he : Function.Injective e) (hp : ∀ i, e i ≠ p) (t c a : ℝ)
    (v : ℕ → ℝ) :
    enumPath e t c (Function.update v p a) = Function.update (enumPath e t c v) p a := by
  funext q
  rcases eq_or_ne q p with rfl | h
  · simp [enumPath_apply_of_notMem hp]
  · simp only [enumPath, enumShift_update he hp, Function.update_of_ne h]

/-! ### The two enumerations -/

/-- The first enumerated coordinate is the new radial one. -/
theorem bulkCoord_zero (k : ℕ) : bulkCoord k 0 = radialCoord (k + 1) k := by
  simp [bulkCoord, radialCoord]

/-- The enumeration of body coordinates is increasing. -/
theorem strictMono_bulkBody (k : ℕ) : StrictMono (bulkBody k) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h : 2 ^ k * (i + 1) < 2 ^ k * (i + 1 + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos k)
  have h' : 1 ≤ 2 ^ k * (i + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos i)
  simp only [bulkBody]
  omega

/-- The enumeration of length `k + 1` is increasing. -/
theorem strictMono_bulkCoord (k : ℕ) : StrictMono (bulkCoord k) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  cases i with
  | zero => exact Nat.succ_pos _
  | succ i => exact Nat.succ_lt_succ (strictMono_bulkBody k (Nat.lt_succ_self i))

/-- The enumerated body coordinates are coordinates of every stratum of codimension at most
`k`. -/
theorem bulkBody_mem_stratumCoords (hj : j ≤ k) (i : ℕ) : bulkBody k i ∈ stratumCoords k j := by
  refine Or.inr ⟨Nat.le_add_right k _, ?_⟩
  have h' : 1 ≤ 2 ^ k * (i + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos i)
  rw [show bulkBody k i - k + 1 = 2 ^ k * (i + 1) by simp only [bulkBody]; omega]
  exact (pow_dvd_pow 2 hj).mul_right _

/-- The enumerated coordinates of length `k + 1` are coordinates of every stratum of codimension
at most `k`. -/
theorem bulkCoord_mem_stratumCoords (hj : j ≤ k) (i : ℕ) :
    bulkCoord k i ∈ stratumCoords (k + 1) j := by
  cases i with
  | zero => exact Or.inl (by simp [bulkCoord]; omega)
  | succ i =>
    rcases bulkBody_mem_stratumCoords hj i with h | ⟨h, h'⟩
    · simp only [bulkBody] at h
      omega
    · refine Or.inr ⟨Nat.succ_le_succ h, ?_⟩
      rwa [bulkCoord, Nat.add_sub_add_right]

/-! ### The coordinates of links -/

/-- A link of codimension at most `k` misses the enumerated body coordinates. -/
theorem linkCoord_ne_bulkBody (hi : i < k) (p q : ℕ) : linkCoord k i p ≠ bulkBody k q := by
  unfold linkCoord
  split_ifs with h
  · simp only [bulkBody]
    omega
  · intro he
    have he' : linkBody i (p - i) = 2 ^ k * (q + 1) - 1 := Nat.add_left_cancel he
    refine not_dvd_linkBody i (p - i) ?_
    rw [he', Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos q))]
    exact (pow_dvd_pow 2 hi).mul_right _

/-- In length `k + 1` a link of codimension at most `k` misses the enumerated coordinates. -/
theorem linkCoord_ne_bulkCoord (hi : i < k) (p q : ℕ) :
    linkCoord (k + 1) i p ≠ bulkCoord k q := by
  rw [linkCoord_succ hi.le]
  cases q with
  | zero => exact Nat.succ_ne_zero _
  | succ q => exact fun h => linkCoord_ne_bulkBody hi p q (Nat.succ_injective h)

/-- A link vanishes at the enumerated body coordinates. -/
theorem linkEmb_bulkBody (hi : i < k) (u : ℕ → ℝ) (q : ℕ) : linkEmb k i u (bulkBody k q) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => linkCoord_ne_bulkBody hi p q hp

/-- In length `k + 1` a link vanishes at the enumerated coordinates. -/
theorem linkEmb_bulkCoord (hi : i < k) (u : ℕ → ℝ) (q : ℕ) :
    linkEmb (k + 1) i u (bulkCoord k q) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => linkCoord_ne_bulkCoord hi p q hp

/-- A radial coordinate is no enumerated body coordinate. -/
theorem radialCoord_ne_bulkBody (hi : i < k) (q : ℕ) : bulkBody k q ≠ radialCoord k i := by
  simp only [radialCoord, bulkBody]
  omega

/-- In length `k + 1` the radial coordinates of the codimensions up to `k` are no enumerated
coordinates. -/
theorem radialCoord_ne_bulkCoord (hi : i < k) (q : ℕ) : bulkCoord k q ≠ radialCoord (k + 1) i := by
  rw [radialCoord_succ hi]
  cases q with
  | zero => exact (Nat.succ_ne_zero _).symm
  | succ q => exact fun h => radialCoord_ne_bulkBody hi q (Nat.succ_injective h)

/-- A unit of a radial coordinate in length `k + 1` is the shift of that in length `k`. -/
theorem single_radialCoord_succ (hi : i < k) (a : ℝ) :
    (Pi.single (radialCoord (k + 1) i) a : ℕ → ℝ) =
      shiftInf 0 (Pi.single (radialCoord k i) a) := by
  rw [radialCoord_succ hi]
  funext q
  cases q with
  | zero => simp [shiftInf]
  | succ q => simp [shiftInf, Pi.single_apply]

/-! ### Back to length `k` -/

/-- The end of the path of length `k + 1`, with its first coordinate forgotten. -/
def topTail (k : ℕ) (c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun p => enumShift (bulkCoord k) c v (p + 1)

/-- The shift at the end of the path puts the constant in front. -/
theorem enumShift_bulkCoord (c : ℝ) (v : ℕ → ℝ) :
    enumShift (bulkCoord k) c v = shiftInf c (topTail k c v) := by
  funext p
  cases p with
  | zero => exact enumShift_apply_zero (strictMono_bulkCoord k).injective v
  | succ p => rfl

/-- (d) From the shift by `c` it is the shift along the body coordinates. -/
theorem topTail_shiftInf (c c' : ℝ) (v : ℕ → ℝ) :
    topTail k c' (shiftInf c v) = enumShift (bulkBody k) c v := by
  have he := (strictMono_bulkCoord k).injective
  have he' := (strictMono_bulkBody k).injective
  funext p
  by_cases h : ∃ q, bulkBody k q = p
  · obtain ⟨q, rfl⟩ := h
    show enumShift (bulkCoord k) c' (shiftInf c v) (bulkCoord k (q + 1)) = _
    rw [enumShift_apply_succ he]
    cases q with
    | zero => exact (enumShift_apply_zero he' v).symm
    | succ q => exact (enumShift_apply_succ he' v q).symm
  · rw [not_exists] at h
    rw [topTail, enumShift_apply_of_notMem ?_, enumShift_apply_of_notMem h]
    · rfl
    · intro q hq
      cases q with
      | zero => exact (Nat.succ_ne_zero p) hq.symm
      | succ q => exact h q (Nat.succ_injective hq)

/-- (c) It takes the coordinates of a stratum to those in length `k`. -/
theorem topTail_apply_eq_zero (hj : j ≤ k) (c : ℝ)
    (hv : ∀ q ∉ stratumCoords (k + 1) j, v q = 0) (hp : p ∉ stratumCoords k j) :
    topTail k c v p = 0 := by
  have hp' : p + 1 ∉ stratumCoords (k + 1) j := fun h => hp ((succ_mem_stratumCoords_iff hj).1 h)
  rw [topTail, enumShift_apply_of_notMem fun q (hq : bulkCoord k q = p + 1) =>
    hp' (hq ▸ bulkCoord_mem_stratumCoords hj q)]
  exact hv _ hp'

/-! ### Graphs -/

section Graphs

variable {n l : ℕ}

/-- Moving along an enumeration that avoids the link and the radial coordinate of a codimension
commutes with the product with the cones there. -/
theorem coneGraph_enumTriple (X : SingularityShape n k) {e : ℕ → ℕ} (he : Function.Injective e)
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) (hr : ∀ q, e q ≠ radialCoord k i)
    (hl : ∀ u q, linkEmb k i u (e q) = 0) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j (enumTriple e w c '' G) = enumTriple e w c '' X.coneGraph i j G := by
  have key : ∀ (a : ℝ) (u v : ℕ → ℝ) (t c : ℝ),
      enumPath e t c (Pi.single (radialCoord k i) a + linkEmb k i u + v) =
        Pi.single (radialCoord k i) a + linkEmb k i u + enumPath e t c v := fun a u v t c =>
    enumPath_add_of_vanish he (fun q => by simp [hr q, hl]) t c v
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    let x : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l :=
      (((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + y.1.1.1, y.1.1.2),
        (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + y.1.2.1, y.1.2.2)), zE.2)
    refine ⟨x, ⟨y, hy, zE, hE, a, b, ha, rfl, rfl, h3, rfl⟩, Prod.ext (Prod.ext ?_ ?_) h4.symm⟩
    · refine Eq.trans ?_ h1.symm
      exact Prod.ext (key _ _ _ _ _) rfl
    · refine Eq.trans ?_ h2.symm
      exact Prod.ext (key _ _ _ _ _) rfl
  · rintro ⟨x, ⟨y, hy, zE, hE, a, b, ha, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨_, ⟨y, hy, rfl⟩, zE, hE, a, b, ha, Prod.ext ?_ ?_, Prod.ext ?_ ?_, h3, h4⟩
    · show enumPath e (ExtSimplex.stepTime w x.1.1.2.2) c x.1.1.1 = _
      rw [h1]
      exact key _ _ _ _ _
    · show x.1.1.2 = y.1.1.2
      rw [h1]
    · show enumPath e (ExtSimplex.stepTime w x.1.1.2.2) 0 x.1.2.1 = _
      rw [h1, h2]
      exact key _ _ _ _ _
    · show x.1.2.2 = y.1.2.2
      rw [h2]

/-- (b) The path of length `k + 1` keeps the supports of the strata of codimension at most
`k`. -/
theorem enumTriple_bulkCoord_support {X : Type} {F : Type} {E : X → Type} {d : ℕ} (hj : j ≤ k)
    (w : Fin (l + 1) → ℝ) (c : ℝ) (z : GraphInf F E d l)
    (h : ∀ p ∉ stratumCoords (k + 1) j, z.1.1.1 p = 0 ∧ z.1.2.1 p = 0) :
    ∀ p ∉ stratumCoords (k + 1) j, (enumTriple (bulkCoord k) w c z).1.1.1 p = 0 ∧
      (enumTriple (bulkCoord k) w c z).1.2.1 p = 0 := fun p hp =>
  ⟨enumPath_apply_eq_zero (bulkCoord_mem_stratumCoords hj) _ _ hp (h p hp).1,
    enumPath_apply_eq_zero (bulkCoord_mem_stratumCoords hj) _ _ hp (h p hp).2⟩

/-- (b) The path of length `k` keeps the supports of all strata. -/
theorem enumTriple_bulkBody_support {X : Type} {F : Type} {E : X → Type} {d : ℕ} (hj : j ≤ k)
    (w : Fin (l + 1) → ℝ) (c : ℝ) (z : GraphInf F E d l)
    (h : ∀ p ∉ stratumCoords k j, z.1.1.1 p = 0 ∧ z.1.2.1 p = 0) :
    ∀ p ∉ stratumCoords k j, (enumTriple (bulkBody k) w c z).1.1.1 p = 0 ∧
      (enumTriple (bulkBody k) w c z).1.2.1 p = 0 := fun p hp =>
  ⟨enumPath_apply_eq_zero (bulkBody_mem_stratumCoords hj) _ _ hp (h p hp).1,
    enumPath_apply_eq_zero (bulkBody_mem_stratumCoords hj) _ _ hp (h p hp).2⟩

/-- The path of length `k + 1` commutes with the products with the cones of codimension at most
`k`. -/
theorem coneGraph_enumTriple_top (X : SingularityShape n (k + 1)) (i : Fin (k + 1))
    (hi : (i : ℕ) < k) (j : Fin ((i : ℕ) + 1)) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j (enumTriple (bulkCoord k) w c '' G) =
      enumTriple (bulkCoord k) w c '' X.coneGraph i j G :=
  coneGraph_enumTriple X (strictMono_bulkCoord k).injective i j (radialCoord_ne_bulkCoord hi)
    (linkEmb_bulkCoord hi) w c G

/-- The path of length `k` commutes with all products with cones. -/
theorem coneGraph_enumTriple_body (X : SingularityShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (w : Fin (l + 1) → ℝ) (c : ℝ) (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j (enumTriple (bulkBody k) w c '' G) =
      enumTriple (bulkBody k) w c '' X.coneGraph i j G :=
  coneGraph_enumTriple X (strictMono_bulkBody k).injective i j
    (radialCoord_ne_bulkBody i.isLt) (linkEmb_bulkBody i.isLt) w c G

/-- The shift that puts `a` in front commutes with the products with cones of length `k`. -/
theorem coneGraph_shift (X : SingularityShape n (k + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (c : ℝ) (G : Set ((X.truncate k (Nat.le_succ k)).Graph i.succ l)) :
    X.coneGraph (i.castLE (Nat.le_succ k)) j (GraphInf.shift c '' G) =
      GraphInf.shift c '' (X.truncate k (Nat.le_succ k)).coneGraph i j G := by
  have key : ∀ (a : ℝ) (u v : ℕ → ℝ) (c : ℝ),
      shiftInf c (Pi.single (radialCoord k i) a + linkEmb k i u + v) =
        Pi.single (radialCoord (k + 1) i) a + linkEmb (k + 1) i u + shiftInf c v := by
    intro a u v c
    rw [single_radialCoord_succ i.isLt, linkEmb_succ i.isLt.le]
    funext q
    cases q <;> simp [shiftInf]
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    let x : (X.truncate k (Nat.le_succ k)).Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l :=
      (((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + y.1.1.1, y.1.1.2),
        (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + y.1.2.1, y.1.2.2)), zE.2)
    refine ⟨x, ⟨y, hy, zE, hE, a, b, ha, rfl, rfl, h3, rfl⟩, Prod.ext (Prod.ext ?_ ?_) h4.symm⟩
    · refine Eq.trans ?_ h1.symm
      exact Prod.ext (key _ _ _ _) rfl
    · refine Eq.trans ?_ h2.symm
      exact Prod.ext (key _ _ _ _) rfl
  · rintro ⟨x, ⟨y, hy, zE, hE, a, b, ha, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨_, ⟨y, hy, rfl⟩, zE, hE, a, b, ha, Prod.ext ?_ ?_, Prod.ext ?_ ?_, h3, h4⟩
    · show shiftInf c x.1.1.1 = _
      rw [h1]
      exact key _ _ _ _
    · show x.1.1.2 = y.1.1.2
      rw [h1]
    · show shiftInf 0 x.1.2.1 = _
      rw [h2]
      exact key _ _ _ _
    · show x.1.2.2 = y.1.2.2
      rw [h2]

/-- The map of graphs from length `k + 1` back to length `k`: the end of the path with its first
coordinate forgotten. -/
def topRetract (k : ℕ) {X : Type} {F : Type} {E : X → Type} {d : ℕ} (z : GraphInf F E d l) :
    GraphInf F E d l :=
  (((topTail k 1 z.1.1.1, z.1.1.2), (topTail k 0 z.1.2.1, z.1.2.2)), z.2)

/-- The end of the path is the shift by one of the retraction. -/
theorem enumTriple_bulkCoord_one {X : Type} {F : Type} {E : X → Type} {d : ℕ}
    (z : GraphInf F E d l) :
    enumTriple (bulkCoord k) (fun _ => 1) 1 z = GraphInf.shift 1 (topRetract k z) := by
  rw [enumTriple_one, GraphInf.shift, topRetract]
  simp only [enumShift_bulkCoord]

/-- After the shift by one the retraction is the shift along the body coordinates. -/
theorem topRetract_shift {X : Type} {F : Type} {E : X → Type} {d : ℕ} (z : GraphInf F E d l) :
    topRetract k (GraphInf.shift 1 z) = enumTriple (bulkBody k) (fun _ => 1) 1 z := by
  rw [enumTriple_one, GraphInf.shift, topRetract]
  simp only [topTail_shiftInf]

/-- Shifting the retraction by one gives the end of the path. -/
theorem image_shift_topRetract {X : Type} {F : Type} {E : X → Type} {d : ℕ}
    (A : Set (GraphInf F E d l)) :
    GraphInf.shift 1 '' (topRetract k '' A) = enumTriple (bulkCoord k) (fun _ => 1) 1 '' A :=
  (Set.image_image _ _ _).trans (Set.image_congr fun z _ => (enumTriple_bulkCoord_one z).symm)

/-- (c) The retraction commutes with the products with cones. -/
theorem coneGraph_topRetract (X : SingularityShape n (k + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph (i.castLE (Nat.le_succ k)).succ l)) :
    (X.truncate k (Nat.le_succ k)).coneGraph i j (topRetract k '' G) =
      topRetract k '' X.coneGraph (i.castLE (Nat.le_succ k)) j G := by
  refine (GraphInf.shift_injective (1 : ℝ)).image_injective ?_
  exact (coneGraph_shift X i j 1 _).symm.trans
    ((congrArg (X.coneGraph (i.castLE (Nat.le_succ k)) j) (image_shift_topRetract G)).trans
      ((coneGraph_enumTriple_top X _ i.isLt j _ 1 G).trans (image_shift_topRetract _).symm))

end Graphs

end CobordismSingularities.Reduction
