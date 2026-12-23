import Canon.CobordismSingularities.Collar.Proofs.StandardEnd
import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.SliceBox
import Canon.Lemmas.CobordismSingularities.Stratum

/-!
# The datum of a point in any codimension

The datum of length `c + 1` with one label in each of the codimensions `c` and `c + 1` and none
below, in which the link at the label of codimension `c + 1` is the point, framed as the standard
end: the link stratum of codimension `c` is the origin at the times `1/2` before `c`, a cylinder
in the later directions, with the value of the frame vector that fills these directions.

## Main definitions

* `CobordismSingularities.Collar.reframe b`: the coordinates of a vector as one of `ℝ^b`.
* `CobordismSingularities.Collar.pointEnd n c j`: the strata of the link.
* `CobordismSingularities.Collar.pointDatum n c h`: the datum.

## Main results

* `CobordismSingularities.Collar.mem_pointEnd_iff`: the triples of the link stratum.
* `CobordismSingularities.Collar.exists_mem_pointEnd`: every frame vector occurs.
-/

open Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Collar

variable {a b : ℕ}

/-- The first `b` coordinates of a vector of `ℝ^a`, with zeros for those beyond `a`. -/
def reframe (b : ℕ) : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin b) where
  toFun u := WithLp.toLp 2 fun q => if h : (q : ℕ) < a then u ⟨q, h⟩ else 0
  map_add' u v := by
    ext q
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' t u := by
    ext q
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- A coordinate below both dimensions is kept. -/
theorem reframe_apply (u : EuclideanSpace ℝ (Fin a)) {q : ℕ} (hb : q < b) (ha : q < a) :
    reframe b u ⟨q, hb⟩ = u ⟨q, ha⟩ := dif_pos ha

/-- Nothing is lost in a greater dimension. -/
theorem reframe_reframe (h : a ≤ b) (u : EuclideanSpace ℝ (Fin a)) :
    reframe a (reframe b u) = u := by
  ext ⟨q, hq⟩
  rw [reframe_apply _ _ (hq.trans_le h), reframe_apply _ _ hq]

/-- Equal dimensions give the same space of vectors. -/
def reframeEquiv (h : a = b) : EuclideanSpace ℝ (Fin a) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin b) :=
  LinearEquiv.ofLinearMap (reframe b) (reframe a)
    (LinearMap.ext fun u => reframe_reframe h.ge u)
    (LinearMap.ext fun u => reframe_reframe h.le u)

variable (n c : ℕ)

/-- The stratum `j` of the link of the point of codimension `c + 1`: the standard end with one
label for `j = c`, nothing below. -/
def pointEnd (j : ℕ) : Set (StratumGraph n j (PLift (c ≤ j)) 0) :=
  {z | c ≤ j ∧ ∃ w ∈ standardEnd (boxFamily (linkIntervals n c)) c (n - (c + 1)),
    z.1 = w.1 ∧ z.2.snd = reframe (n - j) w.2.snd}

variable {n c}

/-- There is nothing below codimension `c`. -/
theorem pointEnd_eq_empty {j : ℕ} (hj : j < c) : pointEnd n c j = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => absurd h.1 (not_le.2 hj)

/-- The triples of the stratum of codimension `c`: over the slice of the box the origin, no
position in the vector, times that vanish before `c`, and the frame vector that fills them as
value. -/
theorem mem_pointEnd_iff {z : StratumGraph n c (PLift (c ≤ c)) 0} :
    z ∈ pointEnd n c c ↔ z.1.1.1 = 0 ∧ (∀ d : Fin n, (d : ℕ) < c → z.1.1.2.1 d = 1 / 2) ∧
      z.1.1.2 ∈ boxFamily (linkIntervals n c) ∧ z.1.2.1 = 0 ∧
        ∃ u : EuclideanSpace ℝ (Fin (n - (c + 1) + 1)),
          z.1.2.2 = slots c u ∧ z.2.snd = reframe (n - c) u := by
  constructor
  · rintro ⟨-, w, ⟨h1, h2, h3, h4, h5⟩, hw, hv⟩
    rw [hw]
    exact ⟨h1, h2, h3, h4, w.2.snd, h5, hv⟩
  · rintro ⟨h1, h2, h3, h4, u, h5, h6⟩
    exact ⟨le_rfl, (z.1, ⟨PUnit.unit, u⟩), ⟨h1, h2, h3, h4, h5⟩, rfl, h6⟩

/-- The times `1/2` before `c` and `7/8` from `c` on lie in the box of a link. -/
theorem linkTime_mem_box (s : ExtSimplex 0) :
    ((fun d : Fin n => if (d : ℕ) < c then 1 / 2 else 7 / 8), s) ∈
      boxFamily (linkIntervals n c) := fun d => by
  rcases lt_trichotomy (d : ℕ) c with h | h | h
  · have hK : (morphismIndex n c d).len = 1 := by simp [morphismIndex, h]
    simp only [linkIntervals, if_pos h, endIntervals, Fin.val_last, Fin.val_zero, hK]
    norm_num
  · simp only [linkIntervals, h, lt_irrefl, if_false, if_true, upperInterval]
    norm_num
  · simp only [linkIntervals, h.not_gt, if_false, h.ne', IntSimplex.unitFamily]
    norm_num

/-- The link has every frame vector among the times of its vectors. -/
theorem exists_mem_pointEnd (u : EuclideanSpace ℝ (Fin (n - (c + 1) + 1))) :
    ∃ z ∈ pointEnd n c c, z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧ z.1.2.2 = slots c u ∧
      z.2.snd = reframe (n - c) u := by
  let z : StratumGraph n c (PLift (c ≤ c)) 0 :=
    (((0, (fun d => if (d : ℕ) < c then 1 / 2 else 7 / 8), ExtSimplex.vertex 0), (0, slots c u)),
      ⟨WithTopology.toTopology ⊥ ⟨le_rfl⟩, reframe (n - c) u⟩)
  exact ⟨z, mem_pointEnd_iff.2
    ⟨rfl, fun d hd => if_pos hd, linkTime_mem_box _, rfl, u, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The intervals of a link leave the times `1/2` free. -/
theorem sliceFree_linkIntervals : SliceFree c (linkIntervals n c) := fun d hd j s => by
  simp only [linkIntervals, if_pos hd, endIntervals]
  split <;> norm_num

/-- The link stratum of codimension `c` is a framed slice of the box. -/
theorem isStratum_pointEnd (hc : c + 1 ≤ n) :
    IsStratum (m := 1) 0 (linkIntervals n c) fun _ => pointEnd n c c := by
  have hc' : c ≤ n := (Nat.le_succ c).trans hc
  have hdm : c + (n - (c + 1) + 1) = n := by omega
  have hN : n - (c + 1) + 1 = n - c := by omega
  refine ⟨0, fun _ => sliceBox (linkIntervals n c) hc' sliceFree_linkIntervals,
    fun β β' h => absurd (Subsingleton.elim β β') h, fun _ => ⟨rfl, fun _ _ p => p.elim0, ?_⟩⟩
  let F : cornerBundle (sliceSet c (linkIntervals n c)) 0 →
      TotalSpace (EuclideanSpace ℝ (Fin (n - c)))
        (Bundle.Trivial (WithDiscreteTopology (PLift (c ≤ c))) (EuclideanSpace ℝ (Fin (n - c)))) :=
    fun q => ⟨WithTopology.toTopology ⊥ ⟨le_rfl⟩, reframe (n - c) (unslots hdm q.1.2.2)⟩
  refine ⟨F, ?_, fun x hx _ => ?_, ?_⟩
  · refine (Bundle.Trivial.isInducing_toProd _ _).continuous_iff.2 (continuous_const.prodMk ?_)
    refine (reframe (n - c)).continuous_of_finiteDimensional.comp ?_
    refine (PiLp.continuous_toLp 2 fun _ : Fin (n - (c + 1) + 1) => ℝ).comp
      (continuous_pi fun i => Fin.lastCases ?_ (fun q => ?_) i)
    · simp only [Fin.snoc_last]
      exact (continuous_apply _).comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply _).comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))
  · have hmem := fun u => mem_verticalSpace_slice (linkIntervals n c) hc' hx u
    let e : verticalSpace (sliceSet c (linkIntervals n c)) x ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n - (c + 1) + 1)) :=
      { toFun := fun u => unslots hdm u.1.2
        map_add' := fun u v => by
          ext i
          refine Fin.lastCases ?_ (fun q => ?_) i <;> simp [unslots]
        map_smul' := fun t u => by
          ext i
          refine Fin.lastCases ?_ (fun q => ?_) i <;> simp [unslots]
        invFun := fun v => ⟨(0, slots c v), (hmem _).2 fun d hd => slots_apply_lt v hd⟩
        left_inv := fun u => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
          (slots_unslots hdm _ ((hmem u.1).1 u.2)))
        right_inv := fun v => unslots_slots hdm v }
    refine ⟨WithTopology.toTopology ⊥ ⟨le_rfl⟩, e.trans (reframeEquiv hN), ?_⟩
    rintro ⟨⟨x', v⟩, hq⟩ (rfl : x' = x)
    rfl
  · ext z
    rw [mem_pointEnd_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, u, h5, h6⟩
      let x : Total 0 n 0 := (0, z.1.1.2)
      have hx : x ∈ sliceSet c (linkIntervals n c) := ⟨h3, h2⟩
      refine ⟨⟨(x, (0, z.1.2.2)), ⟨hx, (mem_verticalSpace_slice _ hc' hx _).2 fun d hd => ?_⟩,
        fun p => p.elim0⟩, ?_⟩
      · rw [h5]
        exact slots_apply_lt u hd
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · rw [h1]
        exact funext fun p => by simp [Total.toInf, extendZero]
      · rw [h4]
        exact funext fun p => by simp [extendZero]
      · refine TotalSpace.ext ?_ (heq_of_eq ?_)
        · exact congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := PLift (c ≤ c)) _ _)
        · show reframe (n - c) (unslots hdm z.1.2.2) = _
          rw [h5, unslots_slots, h6]
    · rintro ⟨q, rfl⟩
      have hx : q.1.1 ∈ sliceSet c (linkIntervals n c) := q.2.1.1
      exact ⟨funext fun p => by simp [Total.toInf, extendZero], hx.2, hx.1,
        funext fun p => by simp [extendZero], unslots hdm q.1.2.2,
        (slots_unslots hdm _ ((mem_verticalSpace_slice _ hc' hx _).1 q.2.1.2)).symm, rfl⟩

variable (n c) in
/-- The labels and links of the point of codimension `c + 1`. -/
def pointShape : SingularityShape n (c + 1) :=
  ⟨fun j => PLift (c ≤ (j : ℕ)), fun _ _ j => pointEnd n c j⟩

/-- The link of the point is a link. -/
theorem isLink_pointShape (hc : c + 1 ≤ n) (i : Fin (c + 1))
    (x : (pointShape n c).Label i.succ) : (pointShape n c).IsLink i x := by
  obtain ⟨i, hi⟩ := i
  have hle : c ≤ i + 1 := x.down
  have hempty : ∀ j : Fin (i + 1), (j : ℕ) < c → pointEnd n c j = ∅ := fun _ h =>
    pointEnd_eq_empty h
  refine ⟨⟨fun j => ?_, fun j β z hz p _ => ?_, fun i' j β => ?_⟩, fun j z hz => ?_⟩
  · have hji : (j : ℕ) < i + 1 := j.isLt
    show IsStratum (i - (j : ℕ)) (linkIntervals n i) fun _ : Fin 1 => pointEnd n c j
    rcases Nat.lt_or_ge (j : ℕ) c with h | h
    · simp only [hempty j h]
      exact isStratum_empty _
    · obtain rfl : i = c := by omega
      obtain rfl : j = Fin.last i := Fin.ext (le_antisymm (Nat.le_of_lt_succ hji) h)
      show IsStratum (i - i) (linkIntervals n i) fun _ : Fin 1 => pointEnd n i i
      rw [Nat.sub_self]
      exact isStratum_pointEnd hc
  · obtain ⟨-, w, ⟨h1, -, -, h4, -⟩, hw, -⟩ := hz
    rw [hw, h1, h4]
    exact ⟨rfl, rfl⟩
  · have hj : (j : ℕ) < c := by
      have hi' : (i' : ℕ) < i := i'.isLt
      have := j.isLt
      omega
    refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ => iff_of_false ?_ ?_⟩
    · show z ∉ pointEnd n c j
      rw [pointEnd_eq_empty hj]
      exact Set.notMem_empty z
    · rintro ⟨zS, -, zE, hE, -⟩
      have hE' : zE ∈ pointEnd n c j := hE
      rw [pointEnd_eq_empty hj] at hE'
      exact hE'
  · obtain ⟨hcj, w, ⟨h1, h2, h3, h4, h5⟩, hw, hv⟩ := hz
    obtain rfl : i = c := by
      have : (j : ℕ) < i + 1 := j.isLt
      have : c ≤ (j : ℕ) := hcj
      omega
    refine ⟨fun d hd => ?_, fun t ht hbox => ?_⟩
    · rw [hw]
      exact ⟨h2 d hd, by rw [h5]; exact slots_apply_lt _ hd⟩
    · refine ⟨hcj, (((w.1.1.1, (t, z.1.1.2.2)), w.1.2), w.2),
        ⟨h1, fun d hd => ?_, hbox, h4, h5⟩, ?_, hv⟩
      · show t d = 1 / 2
        rw [ht d hd, hw]
        exact h2 d hd
      · refine Prod.ext (Prod.ext ?_ rfl) (congrArg Prod.snd hw :)
        exact (congrArg (fun y => y.1.1) hw :)

variable (n c) in
/-- The datum of length `c + 1` of a point with one label in the codimensions `c` and `c + 1`,
none below, whose link is the point with the standard frame. -/
def pointDatum (hc : c + 1 ≤ n) : SingularityDatum n (c + 1) where
  length_le := hc
  Label := (pointShape n c).Label
  link := (pointShape n c).link
  isLink := isLink_pointShape hc

end CobordismSingularities.Collar
