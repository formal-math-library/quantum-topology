import Canon.CobordismSingularities.Bord
import Canon.Lemmas.CobordismSingularities.Coordinates
import Mathlib.Topology.CompactOpen

/-!
# The space glued from strata with removed cone neighbourhoods

A configuration gives for every codimension `j ≤ k` a set of points of `ℝ^∞ × ℝ^n` with
parameters, the coordinates and the radial coordinates being placed as in
`Canon.CobordismSingularities.Bord`, such that a point at radial coordinate `0` of codimension
`i + 1` lies over the point of the stratum `i + 1` that keeps only the coordinates of that
stratum, and such that near there the radial coordinate is free.  Collapsing every such boundary
piece onto its stratum gives one space; it is Hausdorff, and compact over compact sets of times.

`ConeSpace.Space h c` is the space in which only the codimensions `≤ c` are present, and only
the boundary pieces of these are collapsed.

## Main definitions

* `CobordismSingularities.ConeSpace.IsConfiguration P B`: the properties used.
* `CobordismSingularities.ConeSpace.Space h c`: the glued space, with the quotient topology.
* `CobordismSingularities.ConeSpace.glue h c`: the quotient map from the disjoint strata.
* `CobordismSingularities.ConeSpace.collapse h i`: collapsing the codimension `i + 1`.
* `CobordismSingularities.ConeSpace.stratum h i`: the stratum `i + 1` in the glued space.
* `CobordismSingularities.ConeSpace.wallPoint h i`: the point under a point of the wall.

## Main results

* `CobordismSingularities.ConeSpace.isClosedEmbedding_stratum`: a closed subspace.
* `CobordismSingularities.ConeSpace.isOpenEmbedding_collapse_compl`: its complement is the
  space of the lower strata off their walls.
* `CobordismSingularities.ConeSpace.t2Space`: the glued space is Hausdorff.
* `CobordismSingularities.ConeSpace.isCompact_preimage_time`: it is compact over compact sets.
-/

open HigherBord Topology

namespace CobordismSingularities.ConeSpace

variable {n k l : ℕ}

/-- The radial coordinate of codimension `i + 1` of a point. -/
def radial (i : Fin k) (x : TotalInf n l) : ℝ := x.1 (radialCoord k i)

/-- The point under `x` in the stratum of codimension `i + 1`: the coordinates of that stratum
are kept, the others are `0`. -/
noncomputable def stratumPoint (i : Fin k) (x : TotalInf n l) : TotalInf n l :=
  ((stratumCoords k ((i : ℕ) + 1)).indicator x.1, x.2)

/-- The point with the radial coordinate of codimension `i + 1` put to `a`. -/
noncomputable def setRadial (i : Fin k) (a : ℝ) (x : TotalInf n l) : TotalInf n l :=
  (Function.update x.1 (radialCoord k i) a, x.2)

/-- The coordinates of a deeper stratum are coordinates of the shallower one, up to the radial
coordinates between them. -/
theorem stratumCoords_anti {j j' : ℕ} (h : j ≤ j') :
    stratumCoords k j' ⊆ stratumCoords k j := by
  rintro p (hp | ⟨hp, hd⟩)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hp, (pow_dvd_pow 2 h).trans hd⟩

/-- Which radial coordinates are coordinates of a stratum. -/
theorem radialCoord_mem_stratumCoords_iff (i : Fin k) (j : ℕ) :
    radialCoord k i ∈ stratumCoords k j ↔ j ≤ i := by
  have := i.is_lt
  simp only [stratumCoords, radialCoord, Set.mem_ofPred_eq]
  omega

/-- The deeper radial coordinates of the point under a point are its own. -/
theorem radial_stratumPoint {i i' : Fin k} (h : i < i') (x : TotalInf n l) :
    radial i' (stratumPoint i x) = radial i' x :=
  Set.indicator_of_mem ((radialCoord_mem_stratumCoords_iff i' _).2 (Nat.succ_le_iff.2 h)) _

/-- The point of a deeper stratum under the point under `x` is the one under `x`. -/
theorem stratumPoint_stratumPoint {i i' : Fin k} (h : i' ≤ i) (x : TotalInf n l) :
    stratumPoint i (stratumPoint i' x) = stratumPoint i x := by
  refine Prod.ext ?_ rfl
  simp only [stratumPoint, Set.indicator_indicator]
  rw [Set.inter_eq_left.2 (stratumCoords_anti (Nat.succ_le_succ h))]

/-- Putting a radial coordinate commutes with going down to a shallower stratum. -/
theorem setRadial_stratumPoint {i i' : Fin k} (h : i' < i) (a : ℝ) (x : TotalInf n l) :
    setRadial i a (stratumPoint i' x) = stratumPoint i' (setRadial i a x) := by
  refine Prod.ext (funext fun p => ?_) rfl
  have hm : radialCoord k i ∈ stratumCoords k ((i' : ℕ) + 1) :=
    (radialCoord_mem_stratumCoords_iff i _).2 (Nat.succ_le_iff.2 h)
  simp only [setRadial, stratumPoint]
  by_cases hp : p = radialCoord k i
  · subst hp
    rw [Function.update_self, Set.indicator_of_mem hm, Function.update_self]
  · rw [Function.update_of_ne hp]
    by_cases hps : p ∈ stratumCoords k ((i' : ℕ) + 1)
    · rw [Set.indicator_of_mem hps, Set.indicator_of_mem hps, Function.update_of_ne hp]
    · rw [Set.indicator_of_notMem hps, Set.indicator_of_notMem hps]

/-- The coordinate put is the radial coordinate. -/
theorem radial_setRadial_self (i : Fin k) (a : ℝ) (x : TotalInf n l) :
    radial i (setRadial i a x) = a :=
  Function.update_self _ _ _

/-- The other radial coordinates are kept. -/
theorem radial_setRadial {i i' : Fin k} (h : i' ≠ i) (a : ℝ) (x : TotalInf n l) :
    radial i' (setRadial i a x) = radial i' x := by
  refine Function.update_of_ne (fun he => h (Fin.ext ?_)) _ _
  have := i.is_lt
  have := i'.is_lt
  simp only [radialCoord] at he
  omega

/-- Putting the coordinate twice is putting it once. -/
theorem setRadial_setRadial (i : Fin k) (a b : ℝ) (x : TotalInf n l) :
    setRadial i b (setRadial i a x) = setRadial i b x :=
  Prod.ext (Function.update_idem _ _ _) rfl

/-- Putting the coordinate that is there changes nothing. -/
theorem setRadial_radial (i : Fin k) (x : TotalInf n l) : setRadial i (radial i x) x = x :=
  Prod.ext (Function.update_eq_self _ _) rfl

/-- Radial coordinates are continuous. -/
theorem continuous_radial (i : Fin k) : Continuous (radial i : TotalInf n l → ℝ) :=
  (continuous_apply _).comp continuous_fst

/-- Going to the point under a point is continuous. -/
theorem continuous_stratumPoint (i : Fin k) :
    Continuous (stratumPoint i : TotalInf n l → TotalInf n l) := by
  refine (continuous_pi fun p => ?_).prodMk continuous_snd
  by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
  · simp only [Set.indicator_of_mem hp]
    exact (continuous_apply p).comp continuous_fst
  · simp only [Set.indicator_of_notMem hp]
    exact continuous_const

/-- Putting a radial coordinate is continuous in both arguments. -/
theorem continuous_setRadial (i : Fin k) :
    Continuous fun q : ℝ × TotalInf n l => setRadial i q.1 q.2 :=
  (Continuous.update (f := fun q : ℝ × TotalInf n l => q.2.1) (g := fun q => q.1)
    (continuous_fst.comp continuous_snd) (radialCoord k i) continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)

/-- The strata `P j` over the set of times and parameters `B` have their coordinates in the
places of their codimension and radial coordinates that are not negative; a point at radial
coordinate `0` of codimension `i + 1` lies over one of that stratum; below a positive continuous
height the radial coordinate is free; and they are compact over compact parts of `B`. -/
structure IsConfiguration (P : Fin (k + 1) → Set (TotalInf n l))
    (B : Set ((Fin n → ℝ) × ExtSimplex l)) : Prop where
  /-- The points lie over the box. -/
  subset_box : ∀ j, ∀ x ∈ P j, x.2 ∈ B
  /-- The coordinates are those of the codimension. -/
  support : ∀ j : Fin (k + 1), ∀ x ∈ P j, ∀ p ∉ stratumCoords k (j : ℕ), x.1 p = 0
  /-- The radial coordinates of the deeper codimensions are not negative. -/
  nonneg : ∀ j : Fin (k + 1), ∀ x ∈ P j, ∀ i : Fin k, (j : ℕ) ≤ i → 0 ≤ radial i x
  /-- A point of a wall lies over the deeper stratum. -/
  corner : ∀ j : Fin (k + 1), ∀ x ∈ P j, ∀ i : Fin k, (j : ℕ) ≤ i → radial i x = 0 →
    stratumPoint i x ∈ P i.succ
  /-- Near a wall the radial coordinate is free. -/
  collar : ∀ i : Fin k, ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε B ∧
    (∀ q ∈ B, 0 < ε q) ∧ ∀ j : Fin (k + 1), (j : ℕ) ≤ i → ∀ x ∈ P j, radial i x < ε x.2 →
      ∀ a, 0 ≤ a → a < ε x.2 → setRadial i a x ∈ P j
  /-- The strata are compact over compact parts of the box. -/
  compact : ∀ j, ∀ T ⊆ B, IsCompact T → IsCompact (P j ∩ Prod.snd ⁻¹' T)

variable {P : Fin (k + 1) → Set (TotalInf n l)} {B : Set ((Fin n → ℝ) × ExtSimplex l)}

/-- The disjoint union of the strata of codimension at most `c`. -/
abbrev Pieces (P : Fin (k + 1) → Set (TotalInf n l)) (c : ℕ) : Type :=
  Σ j : {j : Fin (k + 1) // (j : ℕ) ≤ c}, P j.1

/-- A point of the stratum `j` that is on no wall of a codimension `≤ c`. -/
def IsOffWalls (c : ℕ) (j : Fin (k + 1)) (x : TotalInf n l) : Prop :=
  ∀ i : Fin k, (j : ℕ) ≤ i → (i : ℕ) < c → radial i x ≠ 0

/-- The glued space of the strata of codimension at most `c`: every class has exactly one point
off the walls. -/
@[ext]
structure Space (h : IsConfiguration P B) (c : ℕ) where
  /-- The codimension of the stratum of the class. -/
  idx : Fin (k + 1)
  /-- The codimension is at most `c`. -/
  idx_le : (idx : ℕ) ≤ c
  /-- The point of the class off the walls. -/
  point : TotalInf n l
  /-- It is a point of its stratum. -/
  mem : point ∈ P idx
  /-- It is on no wall. -/
  offWalls : IsOffWalls c idx point

variable (h : IsConfiguration P B) {c : ℕ}

/-- The point of a class off the walls, in the disjoint union. -/
def repr (a : Space h c) : Pieces P c := ⟨⟨a.idx, a.idx_le⟩, a.point, a.mem⟩

/-- One step of the gluing: a point at radial coordinate `0` of codimension `i + 1 ≤ c` and the
point under it. -/
noncomputable def step (a : Pieces P c) (i : Fin k) (hij : (a.1.1 : ℕ) ≤ i) (hic : (i : ℕ) < c)
    (h0 : radial i a.2.1 = 0) : Pieces P c :=
  ⟨⟨i.succ, by simpa using hic⟩, stratumPoint i a.2.1, h.corner _ _ a.2.2 i hij h0⟩

open Classical in
/-- The walls of codimension at most `c` through a point. -/
noncomputable def wallsAt (a : Pieces P c) : Finset (Fin k) :=
  Finset.univ.filter fun i => (a.1.1 : ℕ) ≤ i ∧ (i : ℕ) < c ∧ radial i a.2.1 = 0

/-- Membership of the walls through a point. -/
theorem mem_wallsAt {a : Pieces P c} {i : Fin k} :
    i ∈ wallsAt a ↔ (a.1.1 : ℕ) ≤ i ∧ (i : ℕ) < c ∧ radial i a.2.1 = 0 := by
  simp [wallsAt]

/-- The quotient map: a point goes to the point under it in the deepest stratum whose wall it is
on. -/
noncomputable def glue (a : Pieces P c) : Space h c :=
  if hS : (wallsAt a).Nonempty then
    ⟨((wallsAt a).max' hS).succ, by
        simpa using (mem_wallsAt.1 ((wallsAt a).max'_mem hS)).2.1,
      stratumPoint ((wallsAt a).max' hS) a.2.1,
      h.corner _ _ a.2.2 _ (mem_wallsAt.1 ((wallsAt a).max'_mem hS)).1
        (mem_wallsAt.1 ((wallsAt a).max'_mem hS)).2.2,
      fun i' hi' hic => by
        have hlt : (wallsAt a).max' hS < i' := by
          simp only [Fin.val_succ] at hi'
          exact Nat.lt_of_succ_le hi'
        rw [radial_stratumPoint hlt]
        intro h0
        refine absurd (Finset.le_max' _ i' (mem_wallsAt.2 ⟨?_, hic, h0⟩)) hlt.not_ge
        exact (mem_wallsAt.1 ((wallsAt a).max'_mem hS)).1.trans hlt.le⟩
  else
    ⟨a.1.1, a.1.2, a.2.1, a.2.2, fun i hi hic h0 => hS ⟨i, mem_wallsAt.2 ⟨hi, hic, h0⟩⟩⟩

/-- A point off the walls is its own class. -/
theorem glue_repr (a : Space h c) : glue h (repr h a) = a := by
  rw [glue, dif_neg]
  · rfl
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2, h3⟩ := mem_wallsAt.1 hi
    exact a.offWalls i h1 h2 h3

/-- Two points of the glued space with the same stratum and the same point are equal. -/
theorem space_ext {a b : Space h c} (h1 : a.idx = b.idx) (h2 : a.point = b.point) : a = b :=
  Space.ext h1 h2

/-- The gluing is onto. -/
theorem glue_surjective : Function.Surjective (glue h (c := c)) :=
  fun a => ⟨repr h a, glue_repr h a⟩

/-- A function that is invariant under every step is its value at the class. -/
theorem eq_comp_glue {Z : Sort*} (f : Pieces P c → Z)
    (hf : ∀ a i hij hic h0, f a = f (step h a i hij hic h0)) (a : Pieces P c) :
    f a = f (repr h (glue h a)) := by
  unfold glue
  split_ifs with hS
  · obtain ⟨h1, h2, h3⟩ := mem_wallsAt.1 ((wallsAt a).max'_mem hS)
    exact (hf a _ h1 h2 h3).trans rfl
  · rfl

/-- A step does not change the class. -/
theorem glue_step (a : Pieces P c) (i : Fin k) (hij : (a.1.1 : ℕ) ≤ i) (hic : (i : ℕ) < c)
    (h0 : radial i a.2.1 = 0) : glue h (step h a i hij hic h0) = glue h a := by
  have hi : i ∈ wallsAt a := mem_wallsAt.2 ⟨hij, hic, h0⟩
  have hS : (wallsAt a).Nonempty := ⟨i, hi⟩
  have hmem : ∀ i', i' ∈ wallsAt (step h a i hij hic h0) ↔ i' ∈ wallsAt a ∧ i < i' := by
    intro i'
    rw [mem_wallsAt, mem_wallsAt]
    show ((i.succ : Fin (k + 1)) : ℕ) ≤ i' ∧ (i' : ℕ) < c ∧ radial i' (stratumPoint i a.2.1) = 0
      ↔ _
    simp only [Fin.val_succ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hlt : i < i' := Nat.lt_of_succ_le h1
      exact ⟨⟨hij.trans (Nat.le_of_lt hlt), h2, radial_stratumPoint hlt a.2.1 ▸ h3⟩, hlt⟩
    · rintro ⟨⟨-, h2, h3⟩, hlt⟩
      exact ⟨Nat.succ_le_of_lt hlt, h2, (radial_stratumPoint hlt a.2.1).trans h3⟩
  rcases (Finset.le_max' _ i hi).lt_or_eq with hlt | heq
  · have hM : (wallsAt a).max' hS ∈ wallsAt (step h a i hij hic h0) :=
      (hmem _).2 ⟨(wallsAt a).max'_mem hS, hlt⟩
    have hmax : (wallsAt (step h a i hij hic h0)).max' ⟨_, hM⟩ = (wallsAt a).max' hS :=
      le_antisymm (Finset.le_max' _ _ ((hmem _).1 (Finset.max'_mem _ _)).1)
        (Finset.le_max' _ _ hM)
    rw [glue, glue, dif_pos ⟨_, hM⟩, dif_pos hS]
    refine space_ext h ?_ ?_
    · exact congrArg Fin.succ hmax
    · show stratumPoint _ (stratumPoint i a.2.1) = stratumPoint _ a.2.1
      rw [hmax, stratumPoint_stratumPoint hlt.le]
  · have hne : ¬ (wallsAt (step h a i hij hic h0)).Nonempty := by
      rintro ⟨i', hi'⟩
      obtain ⟨h1, h2⟩ := (hmem i').1 hi'
      exact absurd (heq ▸ Finset.le_max' _ i' h1) h2.not_ge
    rw [glue, glue, dif_neg hne, dif_pos hS]
    refine space_ext h ?_ ?_
    · exact congrArg Fin.succ heq
    · show stratumPoint i a.2.1 = stratumPoint _ a.2.1
      rw [← heq]

/-- The quotient topology. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (Space h c) :=
  TopologicalSpace.coinduced (glue h) inferInstance

/-- The gluing is a quotient map. -/
theorem isQuotientMap_glue : IsQuotientMap (glue h (c := c)) :=
  ⟨⟨rfl⟩, glue_surjective h⟩

/-- A map out of the glued space is continuous when it is so on every stratum. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {g : Space h c → Z} :
    Continuous g ↔ ∀ j, Continuous fun x : P j.1 => g (glue h ⟨j, x⟩) := by
  rw [(isQuotientMap_glue h).continuous_iff, continuous_sigma_iff]
  rfl

/-- The time and the parameter of a point. -/
def time (a : Space h c) : (Fin n → ℝ) × ExtSimplex l := a.point.2

/-- The gluing keeps times. -/
theorem time_glue (a : Pieces P c) : time h (glue h a) = a.2.1.2 :=
  (eq_comp_glue h (fun b : Pieces P c => b.2.1.2) (fun _ _ _ _ _ => rfl) a).symm

/-- The time is continuous. -/
theorem continuous_time : Continuous (time h (c := c)) := by
  refine (continuous_iff h).2 fun j => ?_
  simp only [time_glue]
  exact continuous_snd.comp continuous_subtype_val

/-- The times lie in the box. -/
theorem time_mem (a : Space h c) : time h a ∈ B := h.subset_box _ _ a.mem

/-- The glued space is compact over a compact part of the box. -/
theorem isCompact_preimage_time {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : T ⊆ B)
    (hTc : IsCompact T) : IsCompact (time h (c := c) ⁻¹' T) := by
  have e : time h (c := c) ⁻¹' T =
      glue h '' ⋃ j : {j : Fin (k + 1) // (j : ℕ) ≤ c},
        Sigma.mk j '' {x : P j.1 | x.1.2 ∈ T} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · exact fun ha => ⟨repr h a, ⟨⟨a.idx, a.idx_le⟩, ⟨a.point, a.mem⟩, ha, rfl⟩, glue_repr h a⟩
    · rintro ⟨b, ⟨j, x, hx, rfl⟩, rfl⟩
      rw [time_glue]
      exact hx
  rw [e]
  refine (isCompact_iUnion fun j => ?_).image (isQuotientMap_glue h).continuous
  refine IsCompact.image ?_ continuous_sigmaMk
  rw [Subtype.isCompact_iff]
  convert h.compact j.1 T hT hTc using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
    Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨fun ⟨hp, ht⟩ => ⟨hp, ht⟩, fun ⟨hp, ht⟩ => ⟨hp, ht⟩⟩

open Classical in
/-- The factor by which the coordinate `p` shrinks towards the wall of codimension `i + 1`. -/
noncomputable def factor (c : ℕ) (i : Fin k) (x : TotalInf n l) (p : ℕ) : ℝ :=
  if (i : ℕ) < c ∧ p ∉ stratumCoords k ((i : ℕ) + 1) then min (radial i x) 1 else 1

/-- The coordinates times their factors: a map that is constant on the classes and tells them
apart. -/
noncomputable def scaled (k c : ℕ) (x : TotalInf n l) : TotalInf n l :=
  (fun p => x.1 p * ∏ i : Fin k, factor c i x p, x.2)

/-- The scaling is continuous. -/
theorem continuous_scaled (k c : ℕ) :
    Continuous (scaled k c : TotalInf n l → TotalInf n l) := by
  refine (continuous_pi fun p => ?_).prodMk continuous_snd
  refine ((continuous_apply p).comp continuous_fst).mul (continuous_finsetProd _ fun i _ => ?_)
  unfold factor
  split
  · exact (continuous_radial i).min continuous_const
  · exact continuous_const

/-- The scaling does not change along a step. -/
theorem scaled_stratumPoint (c : ℕ) {i : Fin k} (hic : (i : ℕ) < c) {x : TotalInf n l}
    (h0 : radial i x = 0) : scaled k c (stratumPoint i x) = scaled k c x := by
  refine Prod.ext (funext fun p => ?_) rfl
  simp only [scaled]
  by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
  · rw [show (stratumPoint i x).1 p = x.1 p from Set.indicator_of_mem hp _]
    refine congrArg _ (Finset.prod_congr rfl fun i' _ => ?_)
    unfold factor
    split
    · next hi' =>
      rcases lt_or_ge i i' with hlt | hge
      · rw [radial_stratumPoint hlt]
      · exact absurd (stratumCoords_anti (Nat.succ_le_succ hge) hp) hi'.2
    · rfl
  · rw [show (stratumPoint i x).1 p = 0 from Set.indicator_of_notMem hp _, zero_mul]
    refine (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)).symm
    simp [factor, hic, hp, h0]

include h in
/-- At a point off the walls of the stratum `j` the factors of the coordinates of that stratum
are positive. -/
theorem factor_pos {j : Fin (k + 1)} {x : TotalInf n l} (hx : x ∈ P j) (ho : IsOffWalls c j x)
    (i : Fin k) {p : ℕ} (hp : p ∈ stratumCoords k (j : ℕ)) : 0 < factor c i x p := by
  unfold factor
  split
  · next hi =>
    have hij : (j : ℕ) ≤ i := by
      by_contra hlt
      exact hi.2 (stratumCoords_anti (by omega) hp)
    exact lt_min (lt_of_le_of_ne (h.nonneg j x hx i hij) (Ne.symm (ho i hij hi.1))) one_pos
  · exact one_pos

include h in
/-- A point off the walls is determined by its scaling, given its stratum. -/
theorem scaled_eq_scaled {j : Fin (k + 1)} {x y : TotalInf n l} (hx : x ∈ P j)
    (hy : y ∈ P j) (hoy : IsOffWalls c j y)
    (e : scaled k c x = scaled k c y) : x = y := by
  have hcoord : ∀ p, (∀ i : Fin k, (i : ℕ) < c → p ∉ stratumCoords k ((i : ℕ) + 1) →
      radial i x = radial i y) → x.1 p = y.1 p := by
    intro p hrad
    by_cases hp : p ∈ stratumCoords k (j : ℕ)
    · have he := congrFun (congrArg Prod.fst e) p
      simp only [scaled] at he
      have hf : ∀ i : Fin k, factor c i x p = factor c i y p := fun i => by
        unfold factor
        split
        · next hi => rw [hrad i hi.1 hi.2]
        · rfl
      rw [Finset.prod_congr rfl fun i _ => hf i] at he
      exact mul_right_cancel₀ (Finset.prod_pos fun i _ => factor_pos h hy hoy i hp).ne' he
    · rw [h.support j x hx p hp, h.support j y hy p hp]
  suffices key : ∀ m, ∀ i : Fin k, k ≤ (i : ℕ) + m → radial i x = radial i y from
    Prod.ext (funext fun p => hcoord p fun i _ _ => key k i (by omega))
      (congrArg (fun q : TotalInf n l => q.2) e :)
  intro m
  induction m with
  | zero => intro i hi; exact absurd i.is_lt (by omega)
  | succ m ih =>
    intro i hi
    by_cases hij : (j : ℕ) ≤ i
    · by_cases hic : (i : ℕ) < c
      · have he : radial i x * ∏ i' : Fin k, factor c i' x (radialCoord k i) =
            radial i y * ∏ i' : Fin k, factor c i' y (radialCoord k i) :=
          congrFun (congrArg Prod.fst e) (radialCoord k i)
        have hni : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) := fun hm => by
          have := (radialCoord_mem_stratumCoords_iff i _).1 hm
          omega
        have hxi : factor c i x (radialCoord k i) = min (radial i x) 1 := if_pos ⟨hic, hni⟩
        have hyi : factor c i y (radialCoord k i) = min (radial i y) 1 := if_pos ⟨hic, hni⟩
        have hrest : ∏ i' ∈ Finset.univ.erase i, factor c i' x (radialCoord k i) =
            ∏ i' ∈ Finset.univ.erase i, factor c i' y (radialCoord k i) := by
          refine Finset.prod_congr rfl fun i' hi' => ?_
          unfold factor
          split
          · next hh =>
            have hne := (Finset.mem_erase.1 hi').1
            have hlt : (i : ℕ) < i' := by
              by_contra hle
              refine hh.2 ((radialCoord_mem_stratumCoords_iff i _).2 ?_)
              have : (i' : ℕ) ≠ i := fun h' => hne (Fin.ext h')
              omega
            rw [ih i' (by omega)]
          · rfl
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hxi, hyi, hrest, ← mul_assoc,
          ← mul_assoc] at he
        have he' := mul_right_cancel₀ (Finset.prod_pos fun i' _ => factor_pos h hy hoy i'
          ((radialCoord_mem_stratumCoords_iff i _).2 hij)).ne' he
        have hx0 := h.nonneg j x hx i hij
        have hy0 := h.nonneg j y hy i hij
        have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → a * min a 1 < b * min b 1 := by
          intro a b ha hab
          calc a * min a 1 ≤ a * min b 1 :=
                mul_le_mul_of_nonneg_left (min_le_min_right 1 hab.le) ha
            _ < b * min b 1 := mul_lt_mul_of_pos_right hab (lt_min (ha.trans_lt hab) one_pos)
        rcases lt_trichotomy (radial i x) (radial i y) with hlt | heq | hlt
        · exact absurd he' (hmono _ _ hx0 hlt).ne
        · exact heq
        · exact absurd he' (hmono _ _ hy0 hlt).ne'
      · exact hcoord _ fun i' hi'c hi' => by
          exfalso
          refine hi' ((radialCoord_mem_stratumCoords_iff i _).2 ?_)
          omega
    · have hn : radialCoord k i ∉ stratumCoords k (j : ℕ) := fun hm =>
        hij ((radialCoord_mem_stratumCoords_iff i _).1 hm)
      exact (h.support j x hx _ hn).trans (h.support j y hy _ hn).symm

/-- Two points off the walls with the same scaling are in the same stratum. -/
theorem scaled_injective {a b : Space h c} (e : scaled k c a.point = scaled k c b.point) :
    a = b := by
  suffices key : ∀ a b : Space h c, scaled k c a.point = scaled k c b.point →
      ¬ (a.idx : ℕ) < b.idx by
    have hj : a.idx = b.idx :=
      Fin.ext (le_antisymm (not_lt.1 (key b a e.symm)) (not_lt.1 (key a b e)))
    exact space_ext h hj (scaled_eq_scaled h a.mem (hj ▸ b.mem) (hj ▸ b.offWalls) e)
  intro a b e hlt
  obtain ⟨i, hi⟩ : ∃ i : Fin k, (i : ℕ) + 1 = b.idx :=
    ⟨⟨(b.idx : ℕ) - 1, by omega⟩, by simp only; omega⟩
  have he : radial i a.point * ∏ i' : Fin k, factor c i' a.point (radialCoord k i) =
      radial i b.point * ∏ i' : Fin k, factor c i' b.point (radialCoord k i) :=
    congrFun (congrArg Prod.fst e) (radialCoord k i)
  have hb : radial i b.point = 0 := h.support _ _ b.mem _ fun hm => by
    have := (radialCoord_mem_stratumCoords_iff i _).1 hm
    omega
  have hic : (i : ℕ) < c := by have := b.idx_le; omega
  have hpos : 0 < radial i a.point := lt_of_le_of_ne (h.nonneg _ _ a.mem i (by omega))
    (Ne.symm (a.offWalls i (by omega) hic))
  rw [hb, zero_mul] at he
  exact (mul_pos hpos (Finset.prod_pos fun i' _ => factor_pos h a.mem a.offWalls i'
    ((radialCoord_mem_stratumCoords_iff i _).2 (by omega)))).ne' he

/-- The glued space is Hausdorff. -/
theorem t2Space : T2Space (Space h c) := by
  refine T2Space.of_injective_continuous (f := fun a : Space h c => scaled k c a.point)
    (fun a b e => scaled_injective h e) ((continuous_iff h).2 fun j => ?_)
  have e : ∀ a : Pieces P c, scaled k c a.2.1 = scaled k c (glue h a).point :=
    eq_comp_glue h (fun a : Pieces P c => scaled k c a.2.1)
      fun a i _ hic h0 => (scaled_stratumPoint c hic h0).symm
  exact ((continuous_scaled k c).comp continuous_subtype_val).congr fun x => e ⟨j, x⟩

/-! ### Collapsing one codimension -/

/-- The radial coordinate of codimension `i + 1`, when only shallower walls are collapsed. -/
def radialOn (i : Fin k) (a : Space h c) : ℝ := radial i a.point

/-- The gluing of the shallower walls keeps this radial coordinate. -/
theorem radialOn_glue {i : Fin k} (hc : c ≤ i) (a : Pieces P c) :
    radialOn h i (glue h a) = radial i a.2.1 :=
  (eq_comp_glue h (fun b : Pieces P c => radial i b.2.1)
    (fun _ _ _ hi' _ => (radial_stratumPoint (Fin.lt_def.2 (lt_of_lt_of_le hi' hc)) _).symm)
    a).symm

/-- The radial coordinate is continuous. -/
theorem continuous_radialOn {i : Fin k} (hc : c ≤ i) :
    Continuous (radialOn h i (c := c)) := by
  refine (continuous_iff h).2 fun j => ?_
  simp only [radialOn_glue h hc]
  exact (continuous_radial i).comp continuous_subtype_val

/-- The radial coordinate is not negative. -/
theorem radialOn_nonneg {i : Fin k} (hc : c ≤ i) (a : Space h c) : 0 ≤ radialOn h i a :=
  h.nonneg _ _ a.mem i (a.idx_le.trans hc)

/-- The strata of codimension at most `i` among those of codimension at most `i + 1`. -/
def widen (i : Fin k) (a : Pieces P (i : ℕ)) : Pieces P ((i : ℕ) + 1) :=
  ⟨⟨a.1.1, a.1.2.trans (Nat.le_succ _)⟩, a.2⟩

/-- Collapsing the walls of codimension `i + 1`. -/
noncomputable def collapse (i : Fin k) (a : Space h (i : ℕ)) : Space h ((i : ℕ) + 1) :=
  glue h (widen i (repr h a))

/-- Collapsing after gluing is gluing. -/
theorem collapse_glue (i : Fin k) (a : Pieces P (i : ℕ)) :
    collapse h i (glue h a) = glue h (widen i a) :=
  (eq_comp_glue h (fun b : Pieces P (i : ℕ) => glue h (widen i b))
    (fun b i' h1 h2 h3 => (glue_step h (widen i b) i' h1 (h2.trans (Nat.lt_succ_self _)) h3).symm)
    a).symm

/-- The collapse is continuous. -/
theorem continuous_collapse (i : Fin k) : Continuous (collapse h i) := by
  refine (continuous_iff h).2 fun j => ?_
  simp only [collapse_glue]
  exact (isQuotientMap_glue h).continuous.comp
    (continuous_sigmaMk (i := (⟨j.1, j.2.trans (Nat.le_succ _)⟩ :
        {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ) + 1}))
      (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ) + 1} => P j.1))

/-- Off the walls of codimension `i + 1` the collapse changes nothing. -/
theorem collapse_of_ne_zero (i : Fin k) {a : Space h (i : ℕ)} (ha : radialOn h i a ≠ 0) :
    collapse h i a = ⟨a.idx, a.idx_le.trans (Nat.le_succ _), a.point, a.mem, fun i' h1 h2 =>
      if h' : (i' : ℕ) < i then a.offWalls i' h1 h'
      else (show i' = i from Fin.ext (by omega)) ▸ ha⟩ :=
  glue_repr h ⟨a.idx, a.idx_le.trans (Nat.le_succ _), a.point, a.mem, fun i' h1 h2 =>
    if h' : (i' : ℕ) < i then a.offWalls i' h1 h'
    else (show i' = i from Fin.ext (by omega)) ▸ ha⟩

/-- The stratum of codimension `i + 1` in the glued space. -/
def stratum (i : Fin k) (x : P i.succ) : Space h ((i : ℕ) + 1) :=
  ⟨i.succ, by simp, x.1, x.2, fun i' h1 h2 => absurd h2 (by simpa using h1)⟩

/-- The stratum is given by the gluing. -/
theorem glue_stratum (i : Fin k) (x : P i.succ) :
    glue h (⟨⟨i.succ, by simp⟩, x⟩ : Pieces P ((i : ℕ) + 1)) = stratum h i x :=
  glue_repr h (stratum h i x)

/-- The points of the wall. -/
abbrev Wall (i : Fin k) : Type := {a : Space h (i : ℕ) // radialOn h i a = 0}

/-- The point of the stratum under a point of the wall. -/
noncomputable def wallPoint (i : Fin k) (a : Wall h i) : P i.succ :=
  ⟨stratumPoint i a.1.point, h.corner _ _ a.1.mem i a.1.idx_le a.2⟩

/-- On the wall the collapse is the projection to the stratum. -/
theorem collapse_wall (i : Fin k) (a : Wall h i) :
    collapse h i a.1 = stratum h i (wallPoint h i a) :=
  (glue_step h (widen i (repr h a.1)) i a.1.idx_le (Nat.lt_succ_self _) a.2).symm.trans
    (glue_stratum h i (wallPoint h i a))

/-- Whether a point of a stratum goes to the stratum `i + 1`, and where. -/
theorem glue_eq_stratum_iff (i : Fin k) (a : Pieces P (i : ℕ)) (y : P i.succ) :
    glue h (widen i a) = stratum h i y ↔
      radial i a.2.1 = 0 ∧ stratumPoint i a.2.1 = y.1 := by
  constructor
  · intro e
    rw [← collapse_glue] at e
    by_cases h0 : radialOn h i (glue h a) = 0
    · rw [radialOn_glue h le_rfl] at h0
      refine ⟨h0, ?_⟩
      rw [collapse_glue, ← glue_step h (widen i a) i a.1.2 (Nat.lt_succ_self _) h0] at e
      exact congrArg (fun b : Space h ((i : ℕ) + 1) => b.point)
        ((glue_stratum h i ⟨_, h.corner _ _ a.2.2 i a.1.2 h0⟩).symm.trans e)
    · rw [collapse_of_ne_zero h i h0] at e
      have hj : ((glue h a).idx : ℕ) = ((i.succ : Fin (k + 1)) : ℕ) :=
        congrArg (fun b : Space h ((i : ℕ) + 1) => (b.idx : ℕ)) e
      have := (glue h a).idx_le
      simp only [Fin.val_succ] at hj
      omega
  · rintro ⟨h0, hy⟩
    rw [← glue_step h (widen i a) i a.1.2 (Nat.lt_succ_self _) h0]
    exact (glue_stratum h i ⟨_, h.corner _ _ a.2.2 i a.1.2 h0⟩).trans
      (congrArg (stratum h i) (Subtype.ext hy))

/-- The stratum is a closed subspace of the glued space. -/
theorem isClosedEmbedding_stratum (i : Fin k) : IsClosedEmbedding (stratum h i) := by
  have hinj : Function.Injective (stratum h i) := fun x y e =>
    Subtype.ext (congrArg (fun b : Space h ((i : ℕ) + 1) => b.point) e)
  refine .of_continuous_injective_isClosedMap ?_ hinj fun C hC => ?_
  · exact ((isQuotientMap_glue h).continuous.comp
      (continuous_sigmaMk (i := (⟨i.succ, by simp⟩ : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ) + 1}))
        (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ) + 1} => P j.1))).congr
      (glue_stratum h i)
  rw [← (isQuotientMap_glue h).isClosed_preimage, isClosed_sigma_iff]
  rintro ⟨j, hj⟩
  by_cases hji : (j : ℕ) ≤ i
  · have e : Sigma.mk (β := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ) + 1} => P j.1) ⟨j, hj⟩
        ⁻¹' (glue h ⁻¹' (stratum h i '' C)) =
        {x : P j | radial i x.1 = 0 ∧ stratumPoint i x.1 ∈ Subtype.val '' C} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, e⟩
        obtain ⟨h0, h1⟩ := (glue_eq_stratum_iff h i ⟨⟨j, hji⟩, x⟩ y).1 e.symm
        exact ⟨h0, y, hy, h1.symm⟩
      · rintro ⟨h0, y, hy, h1⟩
        exact ⟨y, hy, ((glue_eq_stratum_iff h i ⟨⟨j, hji⟩, x⟩ y).2 ⟨h0, h1.symm⟩).symm⟩
    rw [e]
    obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
    have e2 : {x : P j | radial i x.1 = 0 ∧
          stratumPoint i x.1 ∈ Subtype.val '' (Subtype.val ⁻¹' D : Set (P i.succ))} =
        {x : P j | radial i x.1 = 0} ∩ {x : P j | stratumPoint i x.1 ∈ D} := by
      ext x
      rw [Subtype.image_preimage_coe]
      exact and_congr_right fun h0 => and_iff_right (h.corner j x.1 x.2 i hji h0)
    rw [e2]
    exact (isClosed_eq ((continuous_radial i).comp continuous_subtype_val) continuous_const).inter
      (hD.preimage ((continuous_stratumPoint i).comp continuous_subtype_val))
  · have hj' : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    subst hj'
    convert hC using 1
    ext x
    simp only [Set.mem_preimage, glue_stratum, hinj.mem_set_image]

/-- Off the walls of codimension `i + 1` the collapse is an open embedding. -/
theorem isOpenEmbedding_collapse_compl (i : Fin k) :
    IsOpenEmbedding fun a : {a : Space h (i : ℕ) // radialOn h i a ≠ 0} => collapse h i a.1 := by
  have hopen : IsOpen {a : Space h (i : ℕ) | radialOn h i a ≠ 0} :=
    isOpen_ne_fun (continuous_radialOn h le_rfl) continuous_const
  refine .of_continuous_injective_isOpenMap
    ((continuous_collapse h i).comp continuous_subtype_val) ?_ fun W hW => ?_
  · intro a b e
    have e' : collapse h i a.1 = collapse h i b.1 := e
    rw [collapse_of_ne_zero h i a.2, collapse_of_ne_zero h i b.2] at e'
    exact Subtype.ext (space_ext h
      (congrArg (fun c : Space h ((i : ℕ) + 1) => c.idx) e' :)
      (congrArg (fun c : Space h ((i : ℕ) + 1) => c.point) e' :))
  obtain ⟨D, hD, rfl⟩ := isOpen_induced_iff.1 hW
  rw [← (isQuotientMap_glue h).isOpen_preimage, isOpen_sigma_iff]
  rintro ⟨j, hj⟩
  by_cases hji : (j : ℕ) ≤ i
  · have hD' := ((isQuotientMap_glue h).isOpen_preimage.2 (hD.inter hopen))
    rw [isOpen_sigma_iff] at hD'
    convert hD' ⟨j, hji⟩ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_left, exists_prop,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, haD, ha, e⟩
      have e' : collapse h i a = collapse h i (glue h ⟨⟨j, hji⟩, x⟩) :=
        e.trans (collapse_glue h i ⟨⟨j, hji⟩, x⟩).symm
      by_cases h0 : radialOn h i (glue h (⟨⟨j, hji⟩, x⟩ : Pieces P (i : ℕ))) = 0
      · rw [collapse_of_ne_zero h i ha, collapse_wall h i ⟨_, h0⟩] at e'
        have := congrArg (fun c : Space h ((i : ℕ) + 1) => (c.idx : ℕ)) e'
        have := a.idx_le
        simp only [stratum, Fin.val_succ] at *
        omega
      · rw [collapse_of_ne_zero h i ha, collapse_of_ne_zero h i h0] at e'
        have hag : a = glue h (⟨⟨j, hji⟩, x⟩ : Pieces P (i : ℕ)) := space_ext h
          (congrArg (fun c : Space h ((i : ℕ) + 1) => c.idx) e' :)
          (congrArg (fun c : Space h ((i : ℕ) + 1) => c.point) e' :)
        exact hag ▸ ⟨haD, ha⟩
    · rintro ⟨haD, ha⟩
      exact ⟨_, haD, ha, collapse_glue h i _⟩
  · have hj' : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    subst hj'
    convert isOpen_empty using 1
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨a, -, e⟩ := hx
    simp only [glue_stratum, collapse_of_ne_zero h i a.2] at e
    have := congrArg (fun c : Space h ((i : ℕ) + 1) => (c.idx : ℕ)) e
    have := a.1.idx_le
    simp only [stratum, Fin.val_succ] at *
    omega

/-- The image of the collapse off the walls is the complement of the stratum. -/
theorem range_collapse_compl (i : Fin k) :
    Set.range (fun a : {a : Space h (i : ℕ) // radialOn h i a ≠ 0} => collapse h i a.1) =
      (Set.range (stratum h i))ᶜ := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩ ⟨y, hy⟩
    have := congrArg (fun c : Space h ((i : ℕ) + 1) => (c.idx : ℕ))
      (hy.trans (collapse_of_ne_zero h i a.2))
    have := a.1.idx_le
    simp only [stratum, Fin.val_succ] at *
    omega
  · intro hb
    have hji : (b.idx : ℕ) ≤ i := by
      by_contra hlt
      have hj : b.idx = i.succ := Fin.ext (by
        have := b.idx_le
        simp only [Fin.val_succ]
        omega)
      exact hb ⟨⟨b.point, hj ▸ b.mem⟩, space_ext h hj.symm rfl⟩
    let a : Space h (i : ℕ) := ⟨b.idx, hji, b.point, b.mem,
      fun i' h1 h2 => b.offWalls i' h1 (h2.trans (Nat.lt_succ_self _))⟩
    have ha : radialOn h i a ≠ 0 := b.offWalls i hji (Nat.lt_succ_self _)
    exact ⟨⟨a, ha⟩, (collapse_of_ne_zero h i (a := a) ha).trans (space_ext h rfl rfl)⟩

end CobordismSingularities.ConeSpace
