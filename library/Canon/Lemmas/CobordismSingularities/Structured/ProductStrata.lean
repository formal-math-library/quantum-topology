import Canon.CobordismSingularities.Structured.ProductGraphs
import Canon.Lemmas.CobordismSingularities.ParametrisedSum
import Canon.Lemmas.CobordismSingularities.Structured.ProductPlacing
import Canon.Lemmas.CobordismSingularities.Structured.ProductTop

/-!
# The strata of products with moved fibres

A family of bordisms with a structure in a trivial bundle and a stratum of the moved fibres of a
smoothing give, in any coordinates that place a product, a stratum: its double is the family of
the sums of the two doubles, and a vector of it has the value that the moved fibre gives at the
components of the framing of the vector of the bordism.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.isBundleStratum_productStratum`:
  the strata of a product.
* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.apply_eq_zero_of_productStratum`:
  their coordinates.
-/

open CategoryTheory Bundle HigherBord Function Set
open scoped Topology

namespace CobordismSingularities

variable {n k K l m r : ℕ} {slot lift : ℕ → ℕ}

/-- A family that is symmetric in the first coordinates contains a point with the point whose
first coordinates are the absolute values. -/
theorem IsWallSymmetric.mem_abs_iff {M : Set (Total r n l)} {c : ℕ} (h : IsWallSymmetric M c)
    (x : Total r n l) :
    (((fun p : Fin r => if (p : ℕ) < c then |x.1 p| else x.1 p), x.2) : Total r n l) ∈ M ↔
      x ∈ M := by
  classical
  have key : ∀ s : Finset (Fin r), (∀ p ∈ s, (p : ℕ) < c) →
      ((((fun p => if p ∈ s then |x.1 p| else x.1 p), x.2) : Total r n l) ∈ M ↔ x ∈ M) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      intro hs
      rw [← ih fun p hp => hs p (Finset.mem_insert_of_mem hp)]
      let y : Total r n l := ((fun p => if p ∈ s then |x.1 p| else x.1 p), x.2)
      have hflip : (Function.update y.1 a (-(y.1 a)), y.2) ∈ M ↔ y ∈ M := by
        refine ⟨fun hy => ?_, fun hy => h y hy a (hs a (Finset.mem_insert_self _ _))⟩
        simpa using h _ hy a (hs a (Finset.mem_insert_self _ _))
      rcases abs_choice (x.1 a) with ha' | ha'
      · refine Iff.of_eq (congrArg (fun f => ((f, x.2) : Total r n l) ∈ M) (funext fun p => ?_))
        by_cases hp : p = a
        · subst hp
          simp [ha, ha']
        · simp [hp]
      · refine Iff.trans (Iff.of_eq (congrArg (fun f => ((f, x.2) : Total r n l) ∈ M)
          (funext fun p => ?_))) hflip
        by_cases hp : p = a
        · subst hp
          simp [y, ha, ha']
        · simp [y, hp]
  simpa using key (Finset.univ.filter fun p : Fin r => (p : ℕ) < c) (by simp)

/-- An extension of a finitely supported sequence vanishes beyond the places of its support. -/
theorem extend_extendZero_eq_zero {g : ℕ → ℕ} {N : ℕ} (hg : Injective g)
    (hN : ∀ q < r, g q < N) (v : Fin r → ℝ) {x : ℕ} (hx : N ≤ x) :
    extend g (extendZero r v) 0 x = 0 := by
  by_cases h : ∃ q, g q = x
  · obtain ⟨q, rfl⟩ := h
    rw [hg.extend_apply, extendZero, dif_neg fun hq => absurd (hN q hq) (not_lt.2 hx)]
  · exact extend_apply' _ _ _ h

/-- Times are completed from their values in the last directions. -/
theorem eq_lastTimes (h : k + (n - (k + 1) + 1) = n) {c : ℝ} {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, (i : ℕ) < k → t i = c) :
    t = lastTimes n k c fun p => t (lastDirection h p) := by
  funext i
  by_cases hi : (i : ℕ) < k
  · rw [lastTimes_of_lt _ _ hi, ht i hi]
  · simp only [lastTimes, if_neg hi, lastDirection]
    congr 1
    exact Fin.ext (show (i : ℕ) = k + ((i : ℕ) - k) by omega)

/-- The box direction of the radial component and the frame components is additive. -/
theorem linkDirection_splitLast_add (v w : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    linkDirection n k (splitLast (v + w)).1 (splitLast (v + w)).2 =
      linkDirection n k (splitLast v).1 (splitLast v).2 +
        linkDirection n k (splitLast w).1 (splitLast w).2 := by
  funext i
  simp only [linkDirection, splitLast, Pi.add_apply]
  split_ifs <;> simp

/-- The box direction scales with the vector. -/
theorem linkDirection_splitLast_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    linkDirection n k (splitLast (c • v)).1 (splitLast (c • v)).2 =
      c • linkDirection n k (splitLast v).1 (splitLast v).2 := by
  funext i
  simp only [linkDirection, splitLast, Pi.smul_apply]
  split_ifs <;> simp

/-- The radial component and the frame components are read off from a box direction. -/
theorem linkDirection_inj (h : k + 1 ≤ n) {b b' : ℝ}
    {v v' : EuclideanSpace ℝ (Fin (n - (k + 1)))}
    (e : linkDirection n k b v = linkDirection n k b' v') : b = b' ∧ v = v' := by
  refine ⟨by simpa [linkDirection] using congrFun e ⟨k, h⟩, PiLp.ext fun p => ?_⟩
  have h' := congrFun e ⟨k + 1 + p, by omega⟩
  simp only [linkDirection, dif_pos (show k < k + 1 + (p : ℕ) by omega)] at h'
  simpa [Nat.add_sub_cancel_left] using h'

/-- A vector is determined by its last component and the others. -/
theorem eq_zero_of_linkDirection_splitLast (h : k + 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))}
    (e : linkDirection n k (splitLast v).1 (splitLast v).2 = 0) : v = 0 := by
  have h0 : linkDirection n k 0 (0 : EuclideanSpace ℝ (Fin (n - (k + 1)))) = 0 := by
    funext i
    simp [linkDirection]
  obtain ⟨h1, h2⟩ := linkDirection_inj h (e.trans h0.symm)
  refine PiLp.ext fun p => ?_
  induction p using Fin.lastCases with
  | last => exact h1
  | cast p => exact congrArg (fun w : EuclideanSpace ℝ (Fin (n - (k + 1))) => w p) h2

/-- Some times at `1/2` in the looped directions lie in the box of a link. -/
theorem exists_time_linkIntervalsOver (n k l : ℕ) :
    ∃ t : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2) ∧ ∀ s : ExtSimplex l,
      ((t, s) : (Fin n → ℝ) × ExtSimplex l) ∈
        boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l) := by
  refine ⟨fun d => if (d : ℕ) = k then 7 / 8 else 1 / 2, fun d hd => if_neg (by omega),
    fun s d => ?_⟩
  simp only [StructuredSingularityDatum.linkIntervalsOver, linkIntervals]
  by_cases h : (d : ℕ) < k
  · rw [if_pos h, if_neg (Nat.ne_of_lt h)]
    simp [IntSimplex.spatial, endIntervals, morphismIndex_of_lt h]
    norm_num
  · by_cases h' : (d : ℕ) = k
    · rw [if_neg h, if_pos h', if_pos h']
      simp [IntSimplex.spatial, upperInterval]
      norm_num
    · rw [if_neg h, if_neg h', if_neg h']
      simp [IntSimplex.spatial, IntSimplex.unitFamily]
      norm_num

namespace StructuredSingularityDatum

variable {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} {L : Type}

/-- The coordinates of a product outside those of a stratum vanish. -/
theorem IsSmoothing.apply_eq_zero_of_productStratum (hS : X.IsSmoothing β S)
    (hP : IsProductPlacing k K slot lift) {j : Fin (k + 1)}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)}
    {z : X.below.toStructuredShape.Graph j l}
    (hz : z ∈ X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G j)
    {p : ℕ} (hp : p ∉ stratumCoords K j) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨zN, -, e, pv, hpv, h1, hv⟩ := hz
  obtain ⟨t, ht, htbox⟩ := exists_time_linkIntervalsOver n k l
  have hcyl : ((((pv.1, t, zN.1.1.2.2),
      (pv.2, linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2)), z.2) :
      X.below.toStructuredShape.Graph j l) ∈ X.smoothedCylinder β S j :=
    ⟨htbox _, ht, e, hpv, _, _, rfl, hv⟩
  have h0 := fun b hb => hS.isTuple_cylinder.2.1 j 0 _ hcyl b hb
  rw [h1]
  exact ⟨hP.apply_eq_zero _ (Nat.lt_succ_iff.1 j.isLt) (fun b hb => (h0 b hb).1) hp,
    hP.apply_eq_zero _ (Nat.lt_succ_iff.1 j.isLt) (fun b hb => (h0 b hb).2) hp⟩

/-- The double of a stratum of the moved fibres: a family in some `ℝ^r` at the times `1/2` of
the first `k` directions that does not depend on the others and has all vectors in them, is zero
at the body slots, and gives the stratum by a continuous map of its vertical vectors in the
orthant, linear at every point. -/
theorem IsSmoothing.exists_double (hS : X.IsSmoothing β S) (j : Fin (k + 1)) :
    ∃ (r : ℕ) (τ : PBordSimplex r (n - (j : ℕ)) n (fun d => (morphismIndex n k d).len) l)
      (F : cornerBundle τ.M (k - (j : ℕ)) → (X.below.bundle j).Total),
      τ.I = linkIntervalsOver n k l ∧ IsWallSymmetric τ.M (k - (j : ℕ)) ∧
      (∀ x ∈ τ.M, ∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧
      (∀ x ∈ τ.M, ∀ t : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k → t i = x.2.1 i) →
        ((t, x.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily τ.I →
          ((x.1, t, x.2.2) : Total r n l) ∈ τ.M) ∧
      (∀ x ∈ τ.M, ∀ c, extendZero r x.1 (bodySlot k c) = 0) ∧
      (∀ x ∈ τ.M, (∀ p : Fin r, (p : ℕ) < k - j → 0 ≤ x.1 p) → ∀ t : Fin n → ℝ,
        (∀ i : Fin n, (i : ℕ) < k → t i = 0) →
          ((0, t) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ.M x) ∧
      Continuous F ∧
      (∀ x ∈ τ.M, (∀ p : Fin r, (p : ℕ) < k - j → 0 ≤ x.1 p) →
        ∃ (a : (X.below.bundle j).Base)
          (e : verticalSpace τ.M x ≃ₗ[ℝ] (X.below.bundle j).Fiber a),
          ∀ q : cornerBundle τ.M (k - (j : ℕ)), ∀ hq : q.1.1 = x,
            F q = ⟨a, e ⟨q.1.2, hq ▸ q.2.1.2⟩⟩) ∧
      X.smoothedCylinder β S j =
        Set.range fun q => ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) := by
  classical
  obtain ⟨r₂, τ', -, hτ'⟩ := hS.isTuple_cylinder.1 j
  obtain ⟨hτI, hτsym, Fτ, hFτc, hFτl, hFτG⟩ := hτ' 0
  refine ⟨r₂, τ' 0, Fτ, hτI, hτsym, ?_⟩
  generalize τ' 0 = τ at hτI hτsym Fτ hFτc hFτl hFτG ⊢
  change X.smoothedCylinder β S j = _ at hFτG
  let Γτ : cornerBundle τ.M (k - (j : ℕ)) → X.below.toStructuredShape.Graph j l :=
    fun q => ((q.1.1.toInf, (extendZero r₂ q.1.2.1, q.1.2.2)), Fτ q)
  have hΓτ : ∀ q, Γτ q ∈ X.smoothedCylinder β S j := fun q => hFτG ▸ ⟨q, rfl⟩
  have hofcyl : ∀ z ∈ X.smoothedCylinder β S j, ∃ q, Γτ q = z := fun z hz => by
    rw [hFτG] at hz
    exact hz
  -- the points of the double of the fibres
  have habs : ∀ x ∈ τ.M, ∃ y : Fin r₂ → ℝ, ((y, x.2) : Total r₂ n l) ∈ τ.M ∧
      (∀ p : Fin r₂, (p : ℕ) < k - j → 0 ≤ y p) ∧
      (∀ p : Fin r₂, k - j ≤ (p : ℕ) → y p = x.1 p) ∧
      ∀ t, (((y, t) : Total r₂ n l) ∈ τ.M ↔ ((x.1, t) : Total r₂ n l) ∈ τ.M) := by
    intro x hx
    refine ⟨_, (hτsym.mem_abs_iff x).2 hx, fun p hp => ?_, fun p hp => ?_,
      fun t => hτsym.mem_abs_iff (x.1, t)⟩
    · simp only [hp, if_true]
      exact abs_nonneg _
    · simp only [if_neg (not_lt.2 hp)]
  have hcylpt : ∀ x ∈ τ.M, (∀ p : Fin r₂, (p : ℕ) < k - j → 0 ≤ x.1 p) →
      ∃ y, ((((extendZero r₂ x.1, x.2), (extendZero r₂ (0 : Fin r₂ → ℝ), 0)), y) :
        X.below.toStructuredShape.Graph j l) ∈ X.smoothedCylinder β S j := fun x hx hpos =>
    ⟨_, hΓτ ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hpos⟩⟩
  have hhalf : ∀ x ∈ τ.M, ∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2 := fun x hx i hi => by
    obtain ⟨y, hy, hy0, -⟩ := habs x hx
    obtain ⟨z, hz⟩ := hcylpt _ hy hy0
    exact hz.2.1 i hi
  have htr : ∀ x ∈ τ.M, ∀ t : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k → t i = x.2.1 i) →
      ((t, x.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily τ.I →
        ((x.1, t, x.2.2) : Total r₂ n l) ∈ τ.M := by
    intro x hx t ht htI
    obtain ⟨y, hy, hy0, -, hiff⟩ := habs x hx
    obtain ⟨z, hz⟩ := hcylpt _ hy hy0
    obtain ⟨q, hq⟩ := hofcyl _ (smoothedCylinder_time hz (t := t) (hτI ▸ htI)
      fun i hi => (ht i hi).trans (hhalf x hx i hi))
    have hq1 : q.1.1 = ((y, t, x.2.2) : Total r₂ n l) :=
      Total.toInf_injective (congrArg (fun w => w.1.1) hq :)
    exact (hiff _).1 (hq1 ▸ q.2.1.1)
  have hzero : ∀ x ∈ τ.M, ∀ c', extendZero r₂ x.1 (bodySlot k c') = 0 := by
    intro x hx c'
    obtain ⟨y, hy, hy0, hy1, -⟩ := habs x hx
    obtain ⟨z, hz⟩ := hcylpt _ hy hy0
    have h0 : extendZero r₂ y (bodySlot k c') = 0 := (hS.cylinder_apply_bodySlot hz c').1
    by_cases hr : bodySlot k c' < r₂
    · simp only [extendZero, dif_pos hr] at h0 ⊢
      rw [← hy1 ⟨_, hr⟩ (by simp [bodySlot]; omega)]
      exact h0
    · simp [extendZero, hr]
  have hvert : ∀ x ∈ τ.M, (∀ p : Fin r₂, (p : ℕ) < k - j → 0 ≤ x.1 p) → ∀ t : Fin n → ℝ,
      (∀ i : Fin n, (i : ℕ) < k → t i = 0) →
      ((0, t) : (Fin r₂ → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ.M x := by
    intro x hx hpos t ht
    obtain ⟨z, hz⟩ := hcylpt x hx hpos
    obtain ⟨y, -, hy⟩ := hS.exists_mem_time_vector hz ht
    obtain ⟨q, hq⟩ := hofcyl _ hy
    have hq1 : q.1.1 = x := Total.toInf_injective (congrArg (fun w => w.1.1) hq :)
    have hq2 : q.1.2 = ((0, t) : (Fin r₂ → ℝ) × (Fin n → ℝ)) :=
      Prod.ext (extendZero_injective r₂ (congrArg (fun w => w.1.2.1) hq :))
        (congrArg (fun w => w.1.2.2) hq :)
    exact hq2 ▸ hq1 ▸ q.2.1.2
  exact ⟨hhalf, htr, hzero, hvert, hFτc, hFτl, hFτG⟩

variable [TopologicalSpace L] {c₀ c : ℕ} {K₁ : Fin (n - (k + 1) + 1) → ℕ} {K₂ : Fin n → ℕ}
  {J : ∀ p, IntSimplex (K₁ p) l} {I : ∀ i : Fin n, IntSimplex (K₂ i) l}
  {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
    (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)}

/-- **The strata of a product.**  The sums of a family of bordisms with `c₀` walls and a stratum
of the moved fibres form a stratum with the walls at the places of both, over intervals that are
those of the bordisms in the last directions and leave the time `1/2` free in the others. -/
theorem IsSmoothing.isBundleStratum_productStratum (hS : X.IsSmoothing β S)
    (hP : IsProductPlacing k K slot lift) (hG : IsBundleStratum (j := 0) c₀ J G) (j : Fin (k + 1))
    (hc : ∀ p, p < c ↔ (∃ q < c₀, slot q = p) ∨ ∃ q < k - (j : ℕ), lift q = p)
    (hbox : ∀ q ∈ boxFamily I,
      ((fun p => q.1 (lastDirection X.length_eq p), q.2) :
        (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l) ∈ boxFamily J)
    (hcut : ∀ p (i : Fin (K₂ (lastDirection X.length_eq p) + 1)) (s : ExtSimplex l) (t : ℝ),
      (I (lastDirection X.length_eq p)).a i s ≤ t → t ≤ (I (lastDirection X.length_eq p)).b i s →
        ∃ i', (J p).a i' s ≤ t ∧ t ≤ (J p).b i' s)
    (hfree : ∀ i : Fin n, (i : ℕ) < k → ∀ q s, 1 / 2 < (I i).a q s ∨ (I i).b q s < 1 / 2)
    (hmem : ∀ b, ∀ z ∈ G b, ((lastTimes n k (1 / 2) z.1.1.2.1, z.1.1.2.2) :
      (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily I) :
    IsBundleStratum c I fun b =>
      X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) (G b) j := by
  classical
  have hkn := X.length_le
  obtain ⟨r₁, σ, hdisj, hσ⟩ := hG
  obtain ⟨r₂, τ, Fτ, hτI, hτsym, hhalf, htr, hzero, hvert, hFτc, hFτl, hFτG⟩ :=
    hS.exists_double j
  let Γτ : cornerBundle τ.M (k - (j : ℕ)) → X.below.toStructuredShape.Graph j l :=
    fun q => ((q.1.1.toInf, (extendZero r₂ q.1.2.1, q.1.2.2)), Fτ q)
  have hofcyl : ∀ z ∈ X.smoothedCylinder β S j, ∃ q, Γτ q = z := fun z hz => by
    rw [hFτG] at hz
    exact hz
  have hΓτ : ∀ q, Γτ q ∈ X.smoothedCylinder β S j := fun q => hFτG ▸ ⟨q, rfl⟩
  obtain ⟨t₀, ht₀, ht₀box⟩ := exists_time_linkIntervalsOver n k l
  -- the coordinates
  let good : ℕ → ℕ := fun q =>
    if q < r₂ ∧ ∀ c', bodySlot k c' ≠ q then q else k + 2 ^ (k + 1) * (r₂ + q)
  have hgood_body : ∀ q c', bodySlot k c' ≠ good q := by
    intro q c'
    simp only [good]
    split_ifs with h
    · exact h.2 c'
    · intro e
      have h' := bodySlot_sub_add_one k c'
      rw [e, Nat.add_sub_cancel_left] at h'
      have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
      have h3 : 2 ∣ 2 ^ (k + 1) * (r₂ + q) + 1 := h' ▸ h2.trans (dvd_mul_right _ _)
      exact absurd ((Nat.dvd_add_right (h2.trans (dvd_mul_right _ _))).1 h3) (by norm_num)
  have hfar : ∀ q, r₂ ≤ k + 2 ^ (k + 1) * (r₂ + q) := fun q => by
    have : r₂ + q ≤ 2 ^ (k + 1) * (r₂ + q) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hgood : Injective good := by
    intro q q' e
    have hq := hfar q
    have hq' := hfar q'
    simp only [good] at e
    split_ifs at e with h h' h'
    · exact e
    · omega
    · omega
    · have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k + 1))
        (Nat.add_left_cancel e)
      omega
  let Λ : ℕ → ℕ := lift ∘ good
  have hΛinj : Injective Λ := hP.lift_injective.comp hgood
  have hd : Disjoint (range slot) (range Λ) := Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨q, hq⟩ =>
    hP.lift_ne_slot (hgood_body q) a (hq.trans ha.symm)
  have hΛ : ∀ u : Fin r₂ → ℝ, (∀ c', extendZero r₂ u (bodySlot k c') = 0) →
      extend Λ (extendZero r₂ u) 0 = extend lift (extendZero r₂ u) 0 := by
    intro u hu
    funext x
    by_cases hx : ∃ y, lift y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [hP.lift_injective.extend_apply]
      by_cases hy : ∃ q, good q = y
      · obtain ⟨q, rfl⟩ := hy
        rw [show lift (good q) = Λ q from rfl, hΛinj.extend_apply]
        by_cases h : q < r₂ ∧ ∀ c', bodySlot k c' ≠ q
        · simp only [good, if_pos h]
        · have h1 : extendZero r₂ u q = 0 := by
            by_cases hq : q < r₂
            · obtain ⟨c', rfl⟩ : ∃ c', bodySlot k c' = q := by simpa [hq] using h
              exact hu c'
            · simp [extendZero, hq]
          rw [h1]
          simp only [good, if_neg h]
          simp [extendZero, not_lt.2 (hfar q)]
      · rw [extend_apply' _ _ _ (fun ⟨q, hq⟩ => hy ⟨q, hP.lift_injective hq⟩ :
          ¬ ∃ q, Λ q = lift y)]
        by_cases hy' : y < r₂
        · obtain ⟨c', rfl⟩ : ∃ c', bodySlot k c' = y := by
            by_contra hne
            exact hy ⟨y, if_pos ⟨hy', fun c' e => hne ⟨c', e⟩⟩⟩
          exact (hu c').symm
        · simp [extendZero, hy']
    · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨_, hq⟩]
  set N := (Finset.range r₁).sup slot + (Finset.range r₂).sup Λ + 1 with hNdef
  have hN : ∀ q < r₁, slot q < N := fun q hq => by
    have := Finset.le_sup (f := slot) (Finset.mem_range.2 hq)
    omega
  have hN' : ∀ q < r₂, Λ q < N := fun q hq => by
    have := Finset.le_sup (f := Λ) (Finset.mem_range.2 hq)
    omega
  have hsum : ∀ (u : Fin r₁ → ℝ) (v : Fin r₂ → ℝ), ∃ x : Fin (N + 1) → ℝ,
      extendZero (N + 1) x = extend slot (extendZero r₁ u) 0 + extend Λ (extendZero r₂ v) 0 :=
    fun u v => ⟨_, extendZero_restrict fun x hx => by
      rw [Pi.add_apply, extend_extendZero_eq_zero hP.slot_injective hN u (by omega),
        extend_extendZero_eq_zero hΛinj hN' v (by omega), add_zero]⟩
  -- the families of the sums
  have hρ := fun b => exists_pBordSimplex_fibreSum (k := k) (m := n - (j : ℕ))
    (show k + (n - (k + 1) + 1) = n by omega) (by omega) (σ b) τ I hP.slot_injective hΛinj hd hN
    hN' hhalf (fun i hi s => by simpa [hτI, ht₀ i hi] using ht₀box s i) htr
    (fun q hq => (hσ b).1.symm ▸ hbox q hq)
    (fun p i s t h1 h2 => (hσ b).1.symm ▸ hcut p i s t h1 h2) hfree
  choose ρ hρI hρM hρV using hρ
  let pι : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin r₁ → ℝ) :=
    { toFun := fun x q => extendZero (N + 1) x (slot q)
      map_add' := fun x y => funext fun q => by simp only [extendZero, Pi.add_apply]; split <;> simp
      map_smul' := fun a x => funext fun q => by
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]; split <;> simp }
  let pΛ : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin r₂ → ℝ) :=
    { toFun := fun x q => extendZero (N + 1) x (Λ q)
      map_add' := fun x y => funext fun q => by simp only [extendZero, Pi.add_apply]; split <;> simp
      map_smul' := fun a x => funext fun q => by
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]; split <;> simp }
  have hproj : ∀ {x : Fin (N + 1) → ℝ} {u v}, extendZero (N + 1) x =
      extend slot (extendZero r₁ u) 0 + extend Λ (extendZero r₂ v) 0 → pι x = u ∧ pΛ x = v := by
    intro x u v hx
    refine ⟨funext fun q => ?_, funext fun q => ?_⟩
    · show extendZero (N + 1) x (slot q) = u q
      rw [hx, Pi.add_apply, hP.slot_injective.extend_apply, extend_apply' _ _ _
        fun ⟨q', hq'⟩ => Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', hq'⟩]
      simp [extendZero]
    · show extendZero (N + 1) x (Λ q) = v q
      rw [hx, Pi.add_apply, hΛinj.extend_apply, extend_apply' _ _ _
        fun ⟨q', hq'⟩ => Set.disjoint_left.1 hd ⟨q', hq'⟩ ⟨q, rfl⟩]
      simp [extendZero]
  let aOf : Total (N + 1) n l → Total r₁ (n - (k + 1) + 1) l :=
    fun x => (pι x.1, fun p => x.2.1 (lastDirection X.length_eq p), x.2.2)
  let bOf : Total (N + 1) n l → Total r₂ n l := fun x => (pΛ x.1, t₀, x.2.2)
  have hdec : ∀ b, ∀ x ∈ (ρ b).M, aOf x ∈ (σ b).M ∧ bOf x ∈ τ.M ∧
      (∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧
      extendZero (N + 1) x.1 =
        extend slot (extendZero r₁ (pι x.1)) 0 + extend Λ (extendZero r₂ (pΛ x.1)) 0 := by
    intro b x hx
    rw [hρM] at hx
    obtain ⟨-, hf, a, ha, hax, v, hv, hvx, he⟩ := hx
    obtain ⟨h1, h2⟩ := hproj he
    refine ⟨?_, ?_, hf, by rw [h1, h2]; exact he⟩
    · have e : aOf x = a := Prod.ext h1 hax.symm
      exact e ▸ ha
    · have h := htr v hv t₀ (fun i hi => (ht₀ i hi).trans (hhalf v hv i hi).symm)
        (hτI.symm ▸ ht₀box _)
      have e : bOf x = (v.1, t₀, v.2.2) := Prod.ext h2 (Prod.ext rfl hvx.symm)
      exact e ▸ h
  have horth : ∀ x : Total (N + 1) n l, (∀ p : Fin (N + 1), (p : ℕ) < c → 0 ≤ x.1 p) →
      (∀ q : Fin r₁, (q : ℕ) < c₀ → 0 ≤ (aOf x).1 q) ∧
        ∀ q : Fin r₂, (q : ℕ) < k - j → 0 ≤ (bOf x).1 q := by
    intro x hx
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · show 0 ≤ extendZero (N + 1) x.1 (slot q)
      have h := hN q q.2
      simp only [extendZero, dif_pos (show slot q < N + 1 by omega)]
      exact hx _ ((hc _).2 (Or.inl ⟨q, hq, rfl⟩))
    · show 0 ≤ extendZero (N + 1) x.1 (Λ q)
      have h := hN' q q.2
      simp only [extendZero, dif_pos (show Λ q < N + 1 by omega)]
      refine hx _ ((hc _).2 (Or.inr ⟨q, hq, ?_⟩))
      simp only [Λ, comp_apply, good, if_pos (show (q : ℕ) < r₂ ∧ ∀ c', bodySlot k c' ≠ q from
        ⟨q.2, fun c' e => by simp only [bodySlot] at e; omega⟩)]
  refine ⟨N + 1, ρ, fun b b' hne => ?_, fun b => ⟨hρI b, ?_, ?_⟩⟩
  · exact Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (hdisj hne) (hdec b x hx).1 (hdec b' x hx').1
  · intro x hx p hp
    rw [hρM] at hx ⊢
    obtain ⟨hI', hf, a, ha, hax, v, hv, hvx, he⟩ := hx
    have hno : x.1 p = 0 →
        (update x.1 p (-(x.1 p)), x.2) = x := fun h0 => by
      rw [h0, neg_zero, ← h0, update_eq_self]
    rcases (hc p).1 hp with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
    · by_cases hr : q < r₁
      · refine ⟨hI', hf, (update a.1 ⟨q, hr⟩ (-(a.1 ⟨q, hr⟩)), a.2),
          (hσ b).2.1 a ha _ hq, hax, v, hv, hvx, ?_⟩
        exact extendZero_update_neg_sum hP.slot_injective hd he ⟨q, hr⟩ p hqp
      · have h0 : x.1 p = 0 := by
          have h := congrFun he (slot q)
          rw [Pi.add_apply, hP.slot_injective.extend_apply, extend_apply' _ _ _
            fun ⟨q', hq'⟩ => Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', hq'⟩] at h
          rw [hqp] at h
          simpa [extendZero, hr, Nat.lt_succ_iff.1 p.isLt] using h
        rw [hno h0]
        exact ⟨hI', hf, a, ha, hax, v, hv, hvx, he⟩
    · have hq' : ∀ c', bodySlot k c' ≠ q := fun c' e => by simp only [bodySlot] at e; omega
      by_cases hr : q < r₂
      · have hΛq : Λ q = p := by
          simp only [Λ, Function.comp_apply, good, if_pos (And.intro hr hq'), hqp]
        refine ⟨hI', hf, a, ha, hax, (update v.1 ⟨q, hr⟩ (-(v.1 ⟨q, hr⟩)), v.2),
          hτsym v hv _ hq, hvx, ?_⟩
        exact (extendZero_update_neg_sum hΛinj hd.symm (he.trans (add_comm _ _)) ⟨q, hr⟩ p
          hΛq).trans (add_comm _ _)
      · have h0 : x.1 p = 0 := by
          have h := congrFun he (lift q)
          rw [Pi.add_apply, extend_apply' _ _ _
            fun ⟨a', ha'⟩ => hP.lift_ne_slot hq' a' ha'.symm, hΛ _ (hzero v hv),
            hP.lift_injective.extend_apply] at h
          rw [hqp] at h
          simpa [extendZero, hr, Nat.lt_succ_iff.1 p.isLt] using h
        rw [hno h0]
        exact ⟨hI', hf, a, ha, hax, v, hv, hvx, he⟩
  -- the structure
  obtain ⟨Fσ, hFσc, hFσl, hFσG⟩ := (hσ b).2.2
  have hvdec : ∀ x ∈ (ρ b).M, ∀ v ∈ verticalSpace (ρ b).M x,
      ((pι v.1, fun p => v.2 (lastDirection X.length_eq p)) :
          (Fin r₁ → ℝ) × (Fin (n - (k + 1) + 1) → ℝ)) ∈ verticalSpace (σ b).M (aOf x) ∧
        ((pΛ v.1, 0) : (Fin r₂ → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ.M (bOf x) ∧
        (∀ i : Fin n, (i : ℕ) < k → v.2 i = 0) ∧
        extendZero (N + 1) v.1 =
          extend slot (extendZero r₁ (pι v.1)) 0 + extend Λ (extendZero r₂ (pΛ v.1)) 0 := by
    intro x hx v hv
    obtain ⟨ha, hb, -, he⟩ := hdec b x hx
    obtain ⟨w, hw, u, hu, hve, hf, hl⟩ := (hρV b x hx _ ha rfl _ hb rfl he v).1 hv
    obtain ⟨h1, h2⟩ := hproj hve
    refine ⟨?_, h2.symm ▸ hu, hf, by rw [h1, h2]; exact hve⟩
    have e : ((pι v.1, fun p => v.2 (lastDirection X.length_eq p)) :
        (Fin r₁ → ℝ) × (Fin (n - (k + 1) + 1) → ℝ)) = w := Prod.ext h1 (funext hl)
    exact e ▸ hw
  let dir : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => linkDirection n k (splitLast v).1 (splitLast v).2
      map_add' := linkDirection_splitLast_add
      map_smul' := linkDirection_splitLast_smul }
  have hdir : ∀ v (i : Fin n), (i : ℕ) < k → dir v i = 0 := fun v i hi => by
    show linkDirection n k _ _ i = 0
    rw [linkDirection, dif_neg (by omega), if_neg (by omega)]
  let φσ : cornerBundle (ρ b).M c → cornerBundle (σ b).M c₀ := fun q =>
    ⟨(aOf q.1.1, (pι q.1.2.1, fun p => q.1.2.2 (lastDirection X.length_eq p))),
      ⟨(hdec b _ q.2.1.1).1, (hvdec _ q.2.1.1 _ q.2.1.2).1⟩, (horth _ q.2.2).1⟩
  let val : cornerBundle (ρ b).M c → EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) :=
    fun q => (Fσ (φσ q)).snd
  have hφmem : ∀ q : cornerBundle (ρ b).M c,
      ((bOf q.1.1, (pΛ q.1.2.1, dir (val q))) : Total r₂ n l × ((Fin r₂ → ℝ) × (Fin n → ℝ))) ∈
        cornerBundle τ.M (k - (j : ℕ)) := fun q => by
    have hb := (hdec b _ q.2.1.1).2.1
    have hpos := (horth _ q.2.2).2
    have h := Submodule.add_mem _ (hvdec _ q.2.1.1 _ q.2.1.2).2.1
      (hvert _ hb hpos (dir (val q)) (hdir _))
    exact ⟨⟨hb, by simpa using h⟩, hpos⟩
  let φτ : cornerBundle (ρ b).M c → cornerBundle τ.M (k - (j : ℕ)) := fun q => ⟨_, hφmem q⟩
  have hc1 : Continuous pι := LinearMap.continuous_of_finiteDimensional pι
  have hc2 : Continuous pΛ := LinearMap.continuous_of_finiteDimensional pΛ
  have hcl : Continuous fun t : Fin n → ℝ => fun p => t (lastDirection X.length_eq p) :=
    continuous_pi fun p => continuous_apply _
  have hqv : Continuous fun q : cornerBundle (ρ b).M c => q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hqx : Continuous fun q : cornerBundle (ρ b).M c => q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hφσ : Continuous φσ := Continuous.subtype_mk
    (((hc1.comp hqx.fst).prodMk ((hcl.comp hqx.snd.fst).prodMk hqx.snd.snd)).prodMk
      ((hc1.comp hqv.fst).prodMk (hcl.comp hqv.snd))) _
  have hval : Continuous val :=
    ((Bundle.Trivial.homeomorphProd L _).continuous.snd).comp (hFσc.comp hφσ)
  have hφτ : Continuous φτ := Continuous.subtype_mk
    (((hc2.comp hqx.fst).prodMk (continuous_const.prodMk hqx.snd.snd)).prodMk
      ((hc2.comp hqv.fst).prodMk
        ((LinearMap.continuous_of_finiteDimensional dir).comp hval))) _
  refine ⟨Fτ ∘ φτ, hFτc.comp hφτ, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨ha, hb, -, he⟩ := hdec b x hx
    obtain ⟨aσ, eσ, heσ⟩ := hFσl _ ha (horth x hpos).1
    obtain ⟨aτ, eτ, heτ⟩ := hFτl _ hb (horth x hpos).2
    let w : verticalSpace (ρ b).M x →ₗ[ℝ] verticalSpace (σ b).M (aOf x) :=
      { toFun := fun v => ⟨_, (hvdec x hx v.1 v.2).1⟩
        map_add' := fun v v' => Subtype.ext (Prod.ext (map_add pι _ _) rfl)
        map_smul' := fun a v => Subtype.ext (Prod.ext (map_smul pι a _) rfl) }
    let Ψ : verticalSpace (ρ b).M x →ₗ[ℝ] verticalSpace τ.M (bOf x) :=
      { toFun := fun v => ⟨(pΛ v.1.1, dir (eσ (w v))), by
          have h := Submodule.add_mem _ (hvdec x hx v.1 v.2).2.1
            (hvert _ hb (horth x hpos).2 (dir (eσ (w v))) (hdir _))
          simpa using h⟩
        map_add' := fun v v' => Subtype.ext (Prod.ext (map_add pΛ _ _) (by simp))
        map_smul' := fun a v => Subtype.ext (Prod.ext (map_smul pΛ a _) (by simp)) }
    have hΨ : Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : pΛ v.1.1 = 0 := congrArg (fun u => u.1.1) hv
      have h2 : dir (eσ (w v)) = 0 := congrArg (fun u => u.1.2) hv
      have h3 : w v = 0 := eσ.map_eq_zero_iff.1 (eq_zero_of_linkDirection_splitLast hkn h2)
      have h4 : pι v.1.1 = 0 := congrArg (fun u => u.1.1) h3
      obtain ⟨-, -, hf, hv'⟩ := hvdec x hx v.1 v.2
      have hz : ∀ r', extendZero r' (0 : Fin r' → ℝ) = 0 := fun r' => by
        funext i
        simp [extendZero]
      refine Subtype.ext (Prod.ext (extendZero_injective _ ?_) (funext fun i => ?_))
      · rw [hv', h1, h4, hz, hz]
        funext i
        simp [extend_def, extendZero]
      · by_cases hi : (i : ℕ) < k
        · exact hf i hi
        · have h5 := congrFun (congrArg (fun u => u.1.2) h3)
            ⟨(i : ℕ) - k, by omega⟩
          have e : lastDirection X.length_eq ⟨(i : ℕ) - k, by omega⟩ = i :=
            Fin.ext (show k + ((i : ℕ) - k) = i by omega)
          simpa [w, e] using h5
    have hfin : Module.finrank ℝ (verticalSpace (ρ b).M x) =
        Module.finrank ℝ (verticalSpace τ.M (bOf x)) := by
      rw [(ρ b).finrank_verticalSpace hx, τ.finrank_verticalSpace hb]
    refine ⟨aτ, (LinearMap.linearEquivOfInjective Ψ hΨ hfin).trans eτ, fun q hq => ?_⟩
    subst hq
    show Fτ (φτ q) = _
    rw [heτ (φτ q) rfl]
    refine congrArg (TotalSpace.mk aτ) (congrArg eτ (Subtype.ext (Prod.ext rfl ?_)))
    show dir (Fσ (φσ q)).snd = dir (eσ (w ⟨q.1.2, q.2.1.2⟩))
    rw [heσ (φσ q) rfl]
    rfl
  · ext z
    constructor
    · rintro ⟨zN, hzN, e, p, hS', h1, hv⟩
      rw [hFσG] at hzN
      obtain ⟨qσ, rfl⟩ := hzN
      obtain ⟨qτ, hqτ⟩ := hofcyl
        (((((p.1, t₀, qσ.1.1.2.2) : TotalInf n l),
          (p.2, linkDirection n k (splitLast (Fσ qσ).snd).1 (splitLast (Fσ qσ).snd).2)), z.2))
        ⟨ht₀box _, ht₀, e, hS', _, _, rfl, hv⟩
      have hb1 : extendZero r₂ qτ.1.1.1 = p.1 := congrArg (fun w => w.1.1.1) hqτ
      have hb2 : qτ.1.1.2 = (t₀, qσ.1.1.2.2) := congrArg (fun w => w.1.1.2) hqτ
      have hu1 : extendZero r₂ qτ.1.2.1 = p.2 := congrArg (fun w => w.1.2.1) hqτ
      have hu2 : qτ.1.2.2 = dir (Fσ qσ).snd := congrArg (fun w => w.1.2.2) hqτ
      have hu0 : ((qτ.1.2.1, 0) : (Fin r₂ → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ.M qτ.1.1 := by
        have h := Submodule.sub_mem _ qτ.2.1.2
          (hvert _ qτ.2.1.1 qτ.2.2 (dir (Fσ qσ).snd) (hdir _))
        have e : qτ.1.2 - ((0, dir (Fσ qσ).snd) : (Fin r₂ → ℝ) × (Fin n → ℝ)) = (qτ.1.2.1, 0) :=
          Prod.ext (by simp) (by simp [hu2])
        rwa [e] at h
      have hpz : ∀ c', p.1 (bodySlot k c') = 0 ∧ p.2 (bodySlot k c') = 0 :=
        fun c' => (hS.1 j).apply_bodySlot hS' c'
      obtain ⟨xv, hxv⟩ := hsum qσ.1.1.1 qτ.1.1.1
      obtain ⟨vv, hvv⟩ := hsum qσ.1.2.1 qτ.1.2.1
      set x : Total (N + 1) n l := (xv, lastTimes n k (1 / 2) qσ.1.1.2.1, qσ.1.1.2.2) with hxdef
      have hlate : qσ.1.1.2 = ((fun p => x.2.1 (lastDirection X.length_eq p)), x.2.2) :=
        Prod.ext (funext fun p => (lastTimes_lastDirection X.length_eq _ _ p).symm) rfl
      have hbs : qτ.1.1.2.2 = x.2.2 := (congrArg Prod.snd hb2 :)
      have hx : x ∈ (ρ b).M := by
        rw [hρM]
        exact ⟨hmem b ((qσ.1.1.toInf, (extendZero r₁ qσ.1.2.1, qσ.1.2.2)), Fσ qσ)
            (hFσG ▸ ⟨qσ, rfl⟩), fun i hi => lastTimes_of_lt _ _ hi, qσ.1.1, qσ.2.1.1, hlate,
          qτ.1.1, qτ.2.1.1, hbs, hxv⟩
      have hvv' : ((vv, lastTimes n k 0 qσ.1.2.2) : (Fin (N + 1) → ℝ) × (Fin n → ℝ)) ∈
          verticalSpace (ρ b).M x :=
        (hρV b x hx _ qσ.2.1.1 hlate _ qτ.2.1.1 hbs hxv _).2
          ⟨qσ.1.2, qσ.2.1.2, qτ.1.2.1, hu0, hvv, fun i hi => lastTimes_of_lt _ _ hi,
            fun p => lastTimes_lastDirection X.length_eq _ _ p⟩
      have hpos : ∀ p : Fin (N + 1), (p : ℕ) < c → 0 ≤ x.1 p := by
        intro p hp
        have h := congrFun hxv (p : ℕ)
        simp only [extendZero, dif_pos p.2] at h
        rw [show x.1 p = xv p from rfl, h]
        rcases (hc _).1 hp with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
        · rw [← hqp, Pi.add_apply, hP.slot_injective.extend_apply, extend_apply' _ _ _
            fun ⟨q', hq'⟩ => Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', hq'⟩, Pi.zero_apply, add_zero]
          simp only [extendZero]
          split
          · exact qσ.2.2 ⟨q, by assumption⟩ hq
          · exact le_rfl
        · have hq' : ∀ c', bodySlot k c' ≠ q := fun c' e => by
            simp only [bodySlot] at e; omega
          change 0 ≤ (extend slot (extendZero r₁ qσ.1.1.1) 0 +
            extend Λ (extendZero r₂ qτ.1.1.1) 0) p
          rw [← hqp, hΛ _ (hzero _ qτ.2.1.1), hP.apply_lift _ _ hq', extendZero]
          split
          · exact qτ.2.2 ⟨q, by assumption⟩ hq
          · exact le_rfl
      refine ⟨⟨(x, (vv, lastTimes n k 0 qσ.1.2.2)), ⟨hx, hvv'⟩, hpos⟩, ?_⟩
      obtain ⟨hpx1, hpx2⟩ := hproj hxv
      obtain ⟨hpv1, hpv2⟩ := hproj hvv
      have hσq : φσ ⟨(x, (vv, lastTimes n k 0 qσ.1.2.2)), ⟨hx, hvv'⟩, hpos⟩ = qσ :=
        Subtype.ext (Prod.ext (Prod.ext hpx1 hlate.symm)
          (Prod.ext hpv1 (funext fun p => lastTimes_lastDirection X.length_eq _ _ p)))
      have hτq : φτ ⟨(x, (vv, lastTimes n k 0 qσ.1.2.2)), ⟨hx, hvv'⟩, hpos⟩ = qτ :=
        Subtype.ext (Prod.ext (Prod.ext hpx2 hb2.symm)
          (Prod.ext hpv2 (by
            show dir (Fσ (φσ _)).snd = _
            rw [hσq, hu2])))
      refine Prod.ext ?_ ((congrArg Fτ hτq).trans (congrArg Prod.snd hqτ :))
      rw [h1]
      refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
      · show extendZero (N + 1) xv = _
        rw [hxv, hΛ _ (hzero _ qτ.2.1.1), hb1]
        rfl
      · show extendZero (N + 1) vv = _
        rw [hvv, hΛ _ (fun c' => (congrFun hu1 _).trans (hpz c').2), hu1]
        rfl
    · rintro ⟨q, rfl⟩
      obtain ⟨-, -, e, hS', b', v', hbv, hlink⟩ := hΓτ (φτ q)
      obtain ⟨rfl, rfl⟩ := linkDirection_inj hkn
        (show linkDirection n k b' v' = linkDirection n k (splitLast (val q)).1
          (splitLast (val q)).2 from hbv.symm)
      obtain ⟨-, hb, hf, he⟩ := hdec b _ q.2.1.1
      obtain ⟨-, -, hvf, hve⟩ := hvdec _ q.2.1.1 _ q.2.1.2
      have hz := hS.cylinder_apply_bodySlot (hΓτ (φτ q))
      refine ⟨(((φσ q).1.1.toInf, (extendZero r₁ (φσ q).1.2.1, (φσ q).1.2.2)), Fσ (φσ q)),
        hFσG ▸ ⟨φσ q, rfl⟩, e, (extendZero r₂ (pΛ q.1.1.1), extendZero r₂ (pΛ q.1.2.1)),
        hS', ?_, hlink⟩
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)
      · show extendZero (N + 1) q.1.1.1 = _
        rw [he, hΛ _ fun c' => (hz c').1]
        rfl
      · exact eq_lastTimes X.length_eq hf
      · show extendZero (N + 1) q.1.2.1 = _
        rw [hve, hΛ _ fun c' => (hz c').2]
        rfl
      · exact eq_lastTimes X.length_eq hvf

end StructuredSingularityDatum

end CobordismSingularities
