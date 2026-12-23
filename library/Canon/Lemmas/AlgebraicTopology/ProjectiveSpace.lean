import Canon.Lemmas.AlgebraicTopology.CoveringLabel

/-!
# Real projective spaces and the powers of the generator of their cohomology modulo 2

The real projective space of dimension `n` is taken as the quotient
`AlgebraicTopology.RealProjectiveSpace n` of the boundary of the cross-polytope in `ℝⁿ⁺¹`, the
unit sphere of the `ℓ¹`-norm, by the antipodal map; the quotient map is the quotient map of a
free and properly discontinuous action of the signs `±1`
(`AlgebraicTopology.RealProjectiveSpace.isQuotientCoveringMap_mk`).  The function
`AlgebraicTopology.RealProjectiveSpace.signLabel` on the sphere, `1` on the points whose first
nonzero coordinate is negative and `0` on the others, takes different values at antipodal
points, so it defines the label cochains `IsQuotientCoveringMap.labelCochain` of the projective
space: the cochain of degree `k` is `1` on the singular simplices whose lifts change the side
along every edge `j → j + 1`, and it represents the `k`-th power of the generator of the first
cohomology modulo 2.

The boundary of the cross-polytope is the union of the simplices on the vertices `± e₀, …,
± eₙ`, one sign for every coordinate; the simplices with the last sign `+` map to singular
simplices of the projective space whose faces cancel in pairs, a fundamental cycle modulo 2
(`AlgebraicTopology.RealProjectiveSpace.sum_δ_projSimplex`), and the label cochain of degree
`n` is `1` on exactly one of them.  The same holds in the projective subspaces, so the label
cochain of every degree from `1` to `n` is not a coboundary
(`AlgebraicTopology.RealProjectiveSpace.labelCochain_notMem_relativeCoboundaries`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

/-- The unit sphere of the `ℓ¹`-norm of `ℝⁿ⁺¹`, the boundary of the cross-polytope (of the
octahedron for `n = 2`), as a set of vectors stable under the multiplication by the signs
`±1`. -/
def crossPolytopeSphere (n : ℕ) : SubMulAction ℤˣ (Fin (n + 1) → ℝ) where
  carrier := {v | ∑ i, |v i| = 1}
  smul_mem' g v hv := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hv
    · simpa [Units.smul_def] using hv

/-- The real projective space of dimension `n`: the quotient of the boundary of the
cross-polytope in `ℝⁿ⁺¹`, a sphere of dimension `n`, by the antipodal map `v ↦ -v`. -/
abbrev RealProjectiveSpace (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient ℤˣ (crossPolytopeSphere n)

namespace RealProjectiveSpace

variable {n : ℕ}

/-- A vector lies on the boundary of the cross-polytope exactly when the absolute values of its
coordinates add up to `1`. -/
theorem mem_crossPolytopeSphere_iff {v : Fin (n + 1) → ℝ} :
    v ∈ crossPolytopeSphere n ↔ ∑ i, |v i| = 1 :=
  Iff.rfl

/-- A point of the boundary of the cross-polytope has a nonzero coordinate. -/
theorem exists_coord_ne_zero (v : crossPolytopeSphere n) :
    ∃ i, (v : Fin (n + 1) → ℝ) i ≠ 0 := by
  by_contra hne
  push Not at hne
  have h := mem_crossPolytopeSphere_iff.1 v.2
  simp [hne] at h

/-- The antipode of a point of the boundary of the cross-polytope. -/
theorem coe_neg_one_smul (v : crossPolytopeSphere n) :
    (((-1 : ℤˣ) • v : crossPolytopeSphere n) : Fin (n + 1) → ℝ) = -(v : Fin (n + 1) → ℝ) := by
  simp [Units.smul_def]

/-- The boundary of the cross-polytope is not empty: it contains the first vector of the
standard basis. -/
instance : Nonempty (crossPolytopeSphere n) :=
  ⟨⟨Pi.single 0 1, by
    rw [mem_crossPolytopeSphere_iff, Finset.sum_eq_single 0 (fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, abs_zero]) fun h => absurd (Finset.mem_univ _) h,
      Pi.single_eq_same, abs_one]⟩⟩

/-- The projective space is not empty. -/
instance : Nonempty (RealProjectiveSpace n) :=
  Nonempty.map (Quotient.mk _) inferInstance

variable (n) in
/-- The quotient map from the boundary of the cross-polytope to the projective space is the
quotient map of a free and properly discontinuous action of the group of signs; in particular
it is a covering map. -/
theorem isQuotientCoveringMap_mk :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ (crossPolytopeSphere n))) ℤˣ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint v := by
    obtain ⟨i, hi⟩ := exists_coord_ne_zero v
    refine ⟨{w | 0 < (w : Fin (n + 1) → ℝ) i * (v : Fin (n + 1) → ℝ) i}, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ (mul_self_pos.2 hi)
      exact isOpen_lt continuous_const
        (((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
    · rintro g ⟨w, ⟨w', hw', rfl⟩, hw⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · rfl
      · exfalso
        have h1 : 0 < (w' : Fin (n + 1) → ℝ) i * (v : Fin (n + 1) → ℝ) i := hw'
        have h2 : 0 < (((-1 : ℤˣ) • w' : crossPolytopeSphere n) : Fin (n + 1) → ℝ) i *
            (v : Fin (n + 1) → ℝ) i := hw
        rw [coe_neg_one_smul, Pi.neg_apply] at h2
        linarith

/-- A vector is lexicographically negative when its first nonzero coordinate is negative. -/
def LexNeg (v : Fin (n + 1) → ℝ) : Prop :=
  ∃ i, (∀ j < i, v j = 0) ∧ v i < 0

/-- A vector whose first nonzero coordinate is the `i`-th is lexicographically negative exactly
when that coordinate is negative. -/
theorem lexNeg_iff_of_ne_zero {v : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (h0 : ∀ j < i, v j = 0) (h1 : v i ≠ 0) : LexNeg v ↔ v i < 0 := by
  constructor
  · rintro ⟨k, hk, hneg⟩
    rcases lt_trichotomy k i with h | rfl | h
    · exact absurd (h0 k h) hneg.ne
    · exact hneg
    · exact absurd (hk i h) h1
  · exact fun h => ⟨i, h0, h⟩

/-- Of a nonzero vector and its negative exactly one is lexicographically negative. -/
theorem lexNeg_neg_iff {v : Fin (n + 1) → ℝ} (hv : ∃ i, v i ≠ 0) : LexNeg (-v) ↔ ¬ LexNeg v := by
  obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := Fin (n + 1))).has_min {i | v i ≠ 0} hv
  have h0 : ∀ j < i, v j = 0 := fun j hj => by_contra fun hne => hmin j hne hj
  rw [lexNeg_iff_of_ne_zero (v := -v) (i := i) (fun j hj => by simp [h0 j hj])
    (by simpa using hi), lexNeg_iff_of_ne_zero h0 hi, Pi.neg_apply, neg_lt_zero, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hi)⟩

/-- The vector with one nonzero coordinate `c` is lexicographically negative exactly when `c`
is negative. -/
theorem lexNeg_single (i : Fin (n + 1)) {c : ℝ} (hc : c ≠ 0) :
    LexNeg (Pi.single i c) ↔ c < 0 := by
  rw [lexNeg_iff_of_ne_zero (i := i) (fun j hj => by rw [Pi.single_eq_of_ne hj.ne])
    (by rwa [Pi.single_eq_same]), Pi.single_eq_same]

open Classical in
variable (n) in
/-- The label of a point of the boundary of the cross-polytope: `1` when its first nonzero
coordinate is negative, and `0` when it is positive. -/
noncomputable def signLabel (v : crossPolytopeSphere n) : ZMod 2 :=
  if LexNeg (v : Fin (n + 1) → ℝ) then 1 else 0

/-- Antipodal points have different labels. -/
theorem signLabel_neg_one_smul (v : crossPolytopeSphere n) :
    signLabel n ((-1 : ℤˣ) • v) = signLabel n v + 1 := by
  unfold signLabel
  rw [coe_neg_one_smul, lexNeg_neg_iff (exists_coord_ne_zero v)]
  by_cases h : LexNeg (v : Fin (n + 1) → ℝ)
  · rw [if_neg (not_not.2 h), if_pos h]
    decide
  · rw [if_pos h, if_neg h, zero_add]

/-- The differences of the labels are invariant under the signs. -/
theorem signLabel_smul_sub (g : ℤˣ) (v w : crossPolytopeSphere n) :
    signLabel n (g • v) - signLabel n (g • w) = signLabel n v - signLabel n w := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [signLabel_neg_one_smul, signLabel_neg_one_smul, add_sub_add_right_eq_sub]

/-! ### Simplices of the sphere and of the projective space -/

/-- The affine map from the standard `k`-simplex to the boundary of the cross-polytope in
`ℝⁿ⁺¹` whose `i`-th vertex is the `a i`-th vector of the standard basis with the sign `ε i`. -/
noncomputable def signSimplex {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1)) (ε : Fin (k + 1) → ℤˣ) :
    C(stdSimplex ℝ (Fin (k + 1)), crossPolytopeSphere n) where
  toFun s := ⟨Function.extend a (fun i => ((ε i : ℤ) : ℝ) * s i) 0, by
    rw [mem_crossPolytopeSphere_iff]
    have h1 : ∀ i, |Function.extend a (fun i => ((ε i : ℤ) : ℝ) * s i) 0 (a i)| = s i := by
      intro i
      rw [a.injective.extend_apply, abs_mul, abs_of_nonneg (stdSimplex.zero_le s i)]
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map a)) fun i' _ hi' => ?_,
      Finset.sum_map]
    · simp_rw [h1]
      exact stdSimplex.sum_eq_one s
    · rw [Function.extend_apply', Pi.zero_apply, abs_zero]
      rintro ⟨i, rfl⟩
      exact hi' (Finset.mem_map_of_mem a (Finset.mem_univ i))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i' => ?_) _
    by_cases h : ∃ i, a i = i'
    · obtain ⟨i, rfl⟩ := h
      simp_rw [a.injective.extend_apply]
      exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
    · simp_rw [Function.extend_apply' _ _ _ h]
      exact continuous_const

/-- The coordinate `a i` of a point of a sign simplex. -/
theorem signSimplex_apply_emb {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1)) (ε : Fin (k + 1) → ℤˣ)
    (s : stdSimplex ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    (signSimplex a ε s : Fin (n + 1) → ℝ) (a i) = ((ε i : ℤ) : ℝ) * s i := by
  change Function.extend a (fun i => ((ε i : ℤ) : ℝ) * s i) 0 (a i) = _
  exact a.injective.extend_apply _ _ _

/-- The coordinates of a point of a sign simplex outside the range of `a` vanish. -/
theorem signSimplex_apply_of_forall_ne {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1))
    (ε : Fin (k + 1) → ℤˣ) (s : stdSimplex ℝ (Fin (k + 1))) (i' : Fin (n + 1))
    (h : ¬ ∃ i, a i = i') : (signSimplex a ε s : Fin (n + 1) → ℝ) i' = 0 := by
  change Function.extend a (fun i => ((ε i : ℤ) : ℝ) * s i) 0 i' = _
  exact Function.extend_apply' _ _ _ h

/-- The vertices of a sign simplex are the vectors of the standard basis with the signs. -/
theorem signSimplex_vertex {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1)) (ε : Fin (k + 1) → ℤˣ)
    (i : Fin (k + 1)) :
    (signSimplex a ε (stdSimplex.vertex i) : Fin (n + 1) → ℝ) =
      Pi.single (a i) ((ε i : ℤ) : ℝ) := by
  funext i'
  by_cases h : ∃ i₁, a i₁ = i'
  · obtain ⟨i₁, rfl⟩ := h
    rw [signSimplex_apply_emb]
    by_cases hi : i₁ = i
    · subst hi
      simp
    · rw [Pi.single_eq_of_ne (a.injective.ne hi)]
      simp [Pi.single_eq_of_ne hi]
  · rw [signSimplex_apply_of_forall_ne a ε _ i' h, Pi.single_eq_of_ne]
    rintro rfl
    exact h ⟨i, rfl⟩

/-- The label of a vertex of a sign simplex is `1` for the sign `-1` and `0` for the sign `1`. -/
theorem signLabel_signSimplex_vertex {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1))
    (ε : Fin (k + 1) → ℤˣ) (i : Fin (k + 1)) :
    signLabel n (signSimplex a ε (stdSimplex.vertex i)) = if ε i = -1 then 1 else 0 := by
  unfold signLabel
  rw [signSimplex_vertex]
  rcases Int.units_eq_one_or (ε i) with h | h
  · rw [h, lexNeg_single _ (by norm_num)]
    simp
  · rw [h, lexNeg_single _ (by norm_num)]
    simp

/-- The singular simplex of the projective space under a sign simplex of the sphere. -/
noncomputable def projSimplex {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1)) (ε : Fin (k + 1) → ℤˣ) :
    (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace n))) _⦋k⦌ :=
  SingularSimplex.ofMap
    ((⟨Quotient.mk _, continuous_quotient_mk'⟩ :
      C(crossPolytopeSphere n, RealProjectiveSpace n)).comp (signSimplex a ε))

/-- The value of the label cochain of degree `k` on the simplex with the signs `ε`: it is `1`
exactly when the signs alternate. -/
theorem labelCochain_projSimplex {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1))
    (ε : Fin (k + 1) → ℤˣ) :
    (isQuotientCoveringMap_mk n).labelCochain (signLabel n) k (projSimplex a ε) =
      ∏ j : Fin k, ((if ε j.succ = -1 then (1 : ZMod 2) else 0) -
        (if ε j.castSucc = -1 then 1 else 0)) := by
  rw [(isQuotientCoveringMap_mk n).labelCochain_eq (signLabel n) signLabel_smul_sub _
    (signSimplex a ε) fun s => by rw [projSimplex, SingularSimplex.toMap_ofMap]; rfl]
  simp only [signLabel_signSimplex_vertex]

/-- Opposite signs give the same simplex of the projective space. -/
theorem projSimplex_neg {k : ℕ} (a : Fin (k + 1) ↪ Fin (n + 1)) (ε : Fin (k + 1) → ℤˣ) :
    projSimplex a (-ε) = projSimplex a ε := by
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => ?_)
  refine Quotient.sound ⟨-1, Subtype.ext ?_⟩
  change (((-1 : ℤˣ) • signSimplex a ε s : crossPolytopeSphere n) : Fin (n + 1) → ℝ) =
    (signSimplex a (-ε) s : Fin (n + 1) → ℝ)
  rw [coe_neg_one_smul]
  funext i'
  by_cases h : ∃ i, a i = i'
  · obtain ⟨i, rfl⟩ := h
    rw [Pi.neg_apply, signSimplex_apply_emb, signSimplex_apply_emb]
    simp
  · rw [Pi.neg_apply, signSimplex_apply_of_forall_ne a ε s i' h,
      signSimplex_apply_of_forall_ne a (-ε) s i' h, neg_zero]

/-- The `j`-th face of the simplex with the signs `ε` does not depend on the sign `ε j`. -/
theorem δ_projSimplex_congr {k : ℕ} (a : Fin (k + 2) ↪ Fin (n + 1)) {ε ε' : Fin (k + 2) → ℤˣ}
    (j : Fin (k + 2)) (h : ∀ i, i ≠ j → ε i = ε' i) :
    (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace n))).δ j (projSimplex a ε) =
      (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace n))).δ j (projSimplex a ε') := by
  rw [projSimplex, projSimplex, SingularSimplex.δ_ofMap, SingularSimplex.δ_ofMap]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => ?_)
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change (signSimplex a ε (stdSimplex.map j.succAbove s) : Fin (n + 1) → ℝ) =
    (signSimplex a ε' (stdSimplex.map j.succAbove s) : Fin (n + 1) → ℝ)
  have hj : (stdSimplex.map j.succAbove s) j = 0 := by
    classical
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    exact absurd (Finset.mem_filter.1 hx).2 (Fin.succAbove_ne j x)
  funext i'
  by_cases hex : ∃ i, a i = i'
  · obtain ⟨i, rfl⟩ := hex
    rw [signSimplex_apply_emb, signSimplex_apply_emb]
    by_cases hij : i = j
    · subst hij
      rw [hj, mul_zero, mul_zero]
    · rw [h i hij]
  · rw [signSimplex_apply_of_forall_ne a ε _ i' hex, signSimplex_apply_of_forall_ne a ε' _ i' hex]

/-! ### The fundamental cycle modulo 2 -/

/-- Over the sequences of `k + 1` signs that end with `1`, the products of the differences of
consecutive labels add up to `1`: only the alternating sequence contributes. -/
theorem sum_prod_sign_sub (k : ℕ) :
    ∑ ε ∈ Finset.univ.filter (fun ε : Fin (k + 1) → ℤˣ => ε (Fin.last k) = 1),
      ∏ j : Fin k, ((if ε j.succ = -1 then (1 : ZMod 2) else 0) -
        (if ε j.castSucc = -1 then 1 else 0)) = 1 := by
  have hunit : ∀ u v : ℤˣ, u ≠ v → u = -v := by decide
  have hfac : ∀ u : ℤˣ,
      ((if -u = -1 then (1 : ZMod 2) else 0) - (if u = -1 then 1 else 0)) = 1 := by
    decide
  have halt : ∀ j : Fin k,
      ((-1 : ℤˣ) ^ (k + (j.succ : ℕ))) = -((-1 : ℤˣ) ^ (k + (j.castSucc : ℕ))) := by
    intro j
    rw [Fin.val_succ, Fin.val_castSucc, ← add_assoc, pow_succ, mul_neg_one]
  rw [Finset.sum_eq_single_of_mem (fun i : Fin (k + 1) => (-1 : ℤˣ) ^ (k + (i : ℕ)))]
  · refine Finset.prod_eq_one fun j _ => ?_
    beta_reduce
    rw [halt j]
    exact hfac _
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    beta_reduce
    rw [Fin.val_last]
    exact Even.neg_one_pow (Even.add_self k)
  · intro ε hε hne
    by_contra hprod
    apply hne
    have hstep : ∀ j : Fin k, ε j.castSucc = -ε j.succ := by
      intro j
      refine hunit _ _ fun heq => hprod (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      rw [heq, sub_self]
    funext i
    induction i using Fin.reverseInduction with
    | last =>
      rw [(Finset.mem_filter.1 hε).2, Fin.val_last]
      exact (Even.neg_one_pow (Even.add_self k)).symm
    | cast j ih => rw [hstep j, ih, halt j, neg_neg]

/-- The `j`-th faces of the simplices of the projective space whose signs end with `1` cancel in
pairs: every cochain modulo 2 adds up to `0` over them. -/
theorem sum_δ_projSimplex {k : ℕ} (a : Fin (k + 2) ↪ Fin (n + 1))
    (w : singularCochain (RealProjectiveSpace n) (ZMod 2) k) (j : Fin (k + 2)) :
    ∑ ε ∈ Finset.univ.filter (fun ε : Fin (k + 2) → ℤˣ => ε (Fin.last (k + 1)) = 1),
      w ((TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace n))).δ j (projSimplex a ε)) = 0 := by
  by_cases hj : j = Fin.last (k + 1)
  · refine Finset.sum_involution
      (fun ε _ => fun i => if i = Fin.last (k + 1) then ε i else -ε i) ?_ ?_ ?_ ?_
    · intro ε _
      have h : (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace n))).δ j
          (projSimplex a fun i => if i = Fin.last (k + 1) then ε i else -ε i) =
          (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace n))).δ j (projSimplex a ε) := by
        rw [← projSimplex_neg]
        refine δ_projSimplex_congr a j fun i hi => ?_
        rw [Pi.neg_apply, if_neg (hj ▸ hi), neg_neg]
      rw [h]
      exact CharTwo.add_self_eq_zero _
    · intro ε _ _ heq
      have h0 := congrFun heq 0
      rw [if_neg (by simp [Fin.ext_iff])] at h0
      exact neg_units_ne_self _ h0
    · intro ε hε
      rw [Finset.mem_filter] at hε ⊢
      exact ⟨Finset.mem_univ _, by beta_reduce; rw [if_pos rfl]; exact hε.2⟩
    · intro ε _
      funext i
      by_cases hi : i = Fin.last (k + 1)
      · simp [hi]
      · simp [hi]
  · refine Finset.sum_involution (fun ε _ => Function.update ε j (-ε j)) ?_ ?_ ?_ ?_
    · intro ε _
      rw [δ_projSimplex_congr a (ε := Function.update ε j (-ε j)) (ε' := ε) j
        fun i hi => Function.update_of_ne hi _ _]
      exact CharTwo.add_self_eq_zero _
    · intro ε _ _ heq
      have h0 := congrFun heq j
      rw [Function.update_self] at h0
      exact neg_units_ne_self _ h0
    · intro ε hε
      rw [Finset.mem_filter] at hε ⊢
      exact ⟨Finset.mem_univ _, by rw [Function.update_of_ne (Ne.symm hj)]; exact hε.2⟩
    · intro ε _
      simp

/-- On the projective space of dimension `n`, the label cochain of a positive degree `k + 1` at
most `n` is not a coboundary: over the simplices of a projective subspace of dimension `k + 1`
whose signs end with `1`, the values of a coboundary add up to `0` and those of the label
cochain to `1`. -/
theorem singularCoboundary_ne_labelCochain {k : ℕ} (hk : k + 1 ≤ n)
    (η : singularCochain (RealProjectiveSpace n) (ZMod 2) k) :
    singularCoboundary (ZMod 2) (RealProjectiveSpace n) (ZMod 2) k η ≠
      (isQuotientCoveringMap_mk n).labelCochain (signLabel n) (k + 1) := by
  intro heq
  have hsum := sum_prod_sign_sub (k + 1)
  simp only [← labelCochain_projSimplex (n := n) (Fin.castLEEmb (Nat.succ_le_succ hk)), ← heq,
    singularCoboundary_zmod_two] at hsum
  rw [Finset.sum_comm, Finset.sum_eq_zero fun j _ => sum_δ_projSimplex _ η j] at hsum
  exact zero_ne_one hsum

/-- On the projective space of dimension `n`, the label cochain of a positive degree `k + 1` at
most `n` is not a relative coboundary, for any subset. -/
theorem labelCochain_notMem_relativeCoboundaries {k : ℕ} (hk : k + 1 ≤ n)
    (S : Set (RealProjectiveSpace n)) :
    (isQuotientCoveringMap_mk n).labelCochain (signLabel n) (k + 1) ∉
      relativeCoboundaries (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S (k + 1) := by
  intro h
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h
  exact singularCoboundary_ne_labelCochain hk η hη

end RealProjectiveSpace

end AlgebraicTopology
