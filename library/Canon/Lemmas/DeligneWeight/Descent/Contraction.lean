/-
Descent for the cochains of a compactified hypercovering.
-/
import Canon.Lemmas.DeligneWeight.Descent.OpenLevels
import Canon.Lemmas.DeligneWeight.PullBack

/-!
# Descent for the cochains of a hypercovering

The cochains of a hypercovering depend on points of the compactifications.  They contract to the
families of singular cochains of the levels `U_p`, their values at one point of each level.  So the
cohomology of the variety is that of the complex of these cochains.

## Main results

* `FurtherNotions.CompactifiedHypercovering.exists_sub_pullback_eq`: each cocycle is cohomologous to the
  pull-back of a cocycle of the variety.
* `FurtherNotions.CompactifiedHypercovering.mem_coboundaries_of_pullback_eq`: a cocycle of the variety
  whose pull-back is a coboundary is one.
-/

open AlgebraicTopology Module Topology

noncomputable section

namespace FurtherNotions.CompactifiedHypercovering

open DeligneWeight WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- There are points of the levels such that each is all the faces of the next. -/
theorem exists_basePoints [Nonempty M] : ∃ x : ∀ p, (H.levels.obj p).points,
    ∀ p hp j, H.levels.face p hp j (x ⟨p + 1, hp⟩) = x ⟨p, Nat.lt_of_succ_lt hp⟩ := by
  let S (p : ℕ) := {y : H.openAugmentation.level p //
    Filling.IsMatching (fun p i => H.openAugmentation.face p i) p fun _ => y}
  have h (p : ℕ) (hp : p < r + 1) (y : S p) : ∃ z : S (p + 1),
      ∀ i, H.openAugmentation.face p i z.1 = y.1 := by
    obtain ⟨z, hz⟩ := H.exists_face_openAugmentation_eq p hp _ y.2
    exact ⟨⟨z, fun i j _ => (hz i).trans (hz j).symm⟩, hz⟩
  choose g hg using h
  let x (p : ℕ) : p < r + 1 → S (p + 1) := p.rec (fun h => g 0 h ⟨Classical.arbitrary M, trivial⟩)
    fun p x h => g (p + 1) h (x (Nat.lt_of_succ_lt h))
  refine ⟨fun p => (H.openAugmentation.proj p p.2 (x p p.2).1).1.1, fun p hp j => ?_⟩
  exact congrArg (fun z => (H.openAugmentation.proj p _ z).1.1)
    (hg (p + 1) hp (x p (Nat.lt_of_succ_lt hp)) j)

/-- The singular cochains of the levels `U_p`, as a double complex. -/
abbrev openCochains : DoubleComplex ℚ := (H.openSpace.cochains ℚ ℚ).doubleComplex

section

variable {H} (x : ∀ p, (H.levels.obj p).points)

/-- The values of a cochain at one point of each level, with signs. -/
def valueAt : H.Cochain →ₗ[ℚ] H.openCochains.Total where
  toFun v p q h := (-1 : ℚ) ^ (p * q) • v ⟨p, h.down⟩ 0 q fun _ => x ⟨p, h.down⟩
  map_add' v w := by
    funext p q h
    exact smul_add _ (v ⟨p, h.down⟩ 0 q fun _ => x ⟨p, h.down⟩) _
  map_smul' c v := by
    funext p q h
    exact smul_comm _ c (v ⟨p, h.down⟩ 0 q fun _ => x ⟨p, h.down⟩)

theorem valueAt_surjective : Function.Surjective (valueAt x) := fun u =>
  ⟨fun p _ q _ => (-1 : ℚ) ^ (p * q : ℕ) • u p q ⟨p.2⟩, by
    funext p q h
    exact (smul_smul _ _ (u p q h)).trans (by rw [← mul_pow]; simp)⟩

theorem valueAt_pullback {i : ℕ} (a : singularCochain M ℚ i) :
    valueAt x (H.pullback i a) = H.openAugmentation.pullback ℚ i a := by
  funext p q h
  change (-1 : ℚ) ^ (p * q) • H.pullback i a ⟨p, h.down⟩ 0 q _ = _
  rcases p with _ | p
  · refine Eq.trans ?_ (H.openAugmentation.augment_apply_zero (k := ℚ) (Pi.single i a) q h).symm
    rw [zero_mul, pow_zero, one_smul]
    by_cases hq : q = i
    · subst hq
      rw [Pi.single_eq_same]
      exact H.pullback_same a _
    · rw [Pi.single_eq_of_ne hq, map_zero, H.pullback_ne a (by simp [hq])]
  · rw [H.pullback_ne a (by simp [Fin.ext_iff]), smul_zero]
    rfl

/-- A cochain with one more point, which is fixed. -/
def fixPoint (v : H.Cochain) : H.Cochain :=
  fun p b q y => (-1 : ℚ) ^ q • v p (b + 1) q (Fin.cons (x p) y)

variable {x}

theorem simplexCoboundary_fixPoint (v : H.Cochain) (p b q y) :
    H.simplexCoboundary (fixPoint x v) p b q y =
      -(-1 : ℚ) ^ q • H.simplexCoboundary v p (b + 1) q (Fin.cons (x p) y) := by
  cases q with
  | zero => exact (smul_zero _).symm
  | succ q =>
    refine (map_smul (singularCoboundary ℚ _ ℚ q) _ _).trans (congrArg (· • _) ?_)
    ring

theorem cechCoboundary_fixPoint {v : H.Cochain} (h : valueAt x v = 0) (p b q y) :
    (-1 : ℚ) ^ q • H.cechCoboundary (fixPoint x v) p b q y =
      v p b q y - H.cechCoboundary v p (b + 1) q (Fin.cons (x p) y) := by
  have h1 : (-1 : ℚ) ^ q * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  rw [cechCoboundary, Fin.sum_univ_succ]
  have h2 : v p b q (Fin.cons (x p) y ∘ Fin.succAbove 0) = v p b q y := rfl
  rw [h2, Fin.val_zero, pow_zero, one_smul, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  cases b with
  | zero =>
    have h3 : (-1 : ℚ) ^ (p * q : ℕ) • v p 0 q (fun _ => x p) = 0 :=
      congrFun (congrFun (congrFun h p) q) ⟨p.2⟩
    have h4 (j : Fin 1) : Fin.cons (x p) y ∘ j.succ.succAbove = fun _ => x p := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      rfl
    refine (smul_zero _).trans (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [h4, (smul_eq_zero.1 h3).resolve_left (by simp), smul_zero, neg_zero]
  | succ b =>
    rw [cechCoboundary, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.cons_comp_succ_succAbove, fixPoint, smul_comm, smul_smul _ _ (v p (b + 1) q _), h1,
      one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_neg]
    rfl

variable (hx : ∀ p hp j, H.levels.face p hp j (x ⟨p + 1, hp⟩) = x ⟨p, Nat.lt_of_succ_lt hp⟩)

include hx

/-- The values at the points are a map of complexes. -/
theorem totalD_valueAt (v : H.Cochain) :
    H.openCochains.totalD (valueAt x v) = valueAt x (H.coboundary v) := by
  funext p q h
  have h1 : H.openCochains.vertical (valueAt x v) p q h =
      (-1 : ℚ) ^ (p * q) • H.simplexCoboundary v ⟨p, h.down⟩ 0 q fun _ => x ⟨p, h.down⟩ := by
    cases q with
    | zero => exact (smul_zero _).symm
    | succ q =>
      refine (congrArg ((-1 : ℚ) ^ p • ·) (map_smul (singularCoboundary ℚ _ ℚ q) _ _)).trans ?_
      exact (smul_smul _ _ _).trans (congrArg (· • _) (by ring))
  have h2 : H.openCochains.horizontal (valueAt x v) p q h = (-1 : ℚ) ^ (p * q) • (-1 : ℚ) ^ q •
      H.faceCoboundary v ⟨p, h.down⟩ 0 q fun _ => x ⟨p, h.down⟩ := by
    cases p with
    | zero => exact ((congrArg _ (smul_zero _)).trans (smul_zero _)).symm
    | succ p =>
      refine ((H.openSpace.cochains ℚ ℚ).faceSum_apply p h.down q _).trans ?_
      rw [smul_smul, CompactifiedHypercovering.faceCoboundary, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (congrArg _ (map_smul (singularCochainMap ℚ ℚ q _) _ _)).trans ?_
      rw [smul_comm, Function.comp_def, hx p h.down j]
      exact congrArg (· • _) (by rw [add_one_mul, pow_add, mul_assoc, ← mul_pow]; simp)
  refine (congrArg₂ (· + ·) h1 h2).trans ((smul_add _ _ _).symm.trans (congrArg _ ?_))
  have h3 := HypercoveringHom.coboundary_apply v ⟨p, h.down⟩ 0 q fun _ => x ⟨p, h.down⟩
  refine (congrArg (· + _) ?_).trans h3.symm
  exact ((congrArg _ (smul_zero _)).trans (add_zero _)).symm

theorem faceCoboundary_fixPoint (v : H.Cochain) (p b q y) :
    H.faceCoboundary (fixPoint x v) p b q y =
      (-1 : ℚ) ^ q • H.faceCoboundary v p (b + 1) q (Fin.cons (x p) y) := by
  obtain ⟨_ | p, hp⟩ := p
  · exact (smul_zero _).symm
  · rw [faceCoboundary, faceCoboundary, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : H.levels.face p hp j ∘ Fin.cons (x ⟨p + 1, hp⟩) y =
        Fin.cons (x ⟨p, Nat.lt_of_succ_lt hp⟩) (H.levels.face p hp j ∘ y) := by
      rw [Fin.comp_cons, hx]
    rw [h1, fixPoint, map_smul, smul_comm]

/-- A cocycle with the values zero is a coboundary. -/
theorem coboundary_fixPoint {v : H.Cochain} (hv : H.coboundary v = 0) (h : valueAt x v = 0) :
    H.coboundary (fixPoint x v) = v := by
  funext p b q y
  have h0 := congrFun (congrFun (congrFun (congrFun hv p) (b + 1)) q) (Fin.cons (x p) y)
  have h1 : (-1 : ℚ) ^ q * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  rw [HypercoveringHom.coboundary_apply] at h0 ⊢
  rw [simplexCoboundary_fixPoint, cechCoboundary_fixPoint h, faceCoboundary_fixPoint hx]
  have h2 := congrArg (fun a => v p b q y - (-1 : ℚ) ^ q • a) h0
  simp only [Pi.zero_apply, smul_zero, sub_zero, smul_add, smul_smul] at h2
  refine Eq.trans ?_ h2
  rw [h1, ← add_assoc q b 1, pow_succ _ (q + b)]
  module

end

/-- The pull-back to the double complex of the levels is bijective on cohomology. -/
theorem cohomologyMap_openAugmentation_bijective {i : ℕ} (hi : i < r) :
    Function.Bijective (H.openAugmentation.cohomologyMap ℚ ℚ i) :=
  H.openAugmentation.cohomologyMap_bijective_of ℚ
    (H.isExactBelow_openAugmentation ℚ ℚ i (hi.trans (Nat.lt_succ_self r)))
    (H.isExactBelow_openAugmentation ℚ ℚ (i + 1) (Nat.succ_lt_succ hi))

theorem exists_totalD_eq_sub_pullback {i : ℕ} (hi : i < r) {z : H.openCochains.Total}
    (hz : z ∈ H.openCochains.cocycles i) : ∃ a ∈ singularCocyclesB ℚ M ℚ i,
      ∃ y, H.openCochains.totalD y = z - H.openAugmentation.pullback ℚ i a := by
  obtain ⟨c, hc⟩ := (H.cohomologyMap_openAugmentation_bijective hi).2
    (Submodule.Quotient.mk ⟨z, hz⟩)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨y, -, hy⟩ := (Submodule.Quotient.eq _).1 hc.symm
  exact ⟨a, a.2, y, hy⟩

theorem mem_coboundaries_of_totalD_eq {i : ℕ} (hi : i < r) {a : singularCochain M ℚ i}
    (ha : a ∈ singularCocyclesB ℚ M ℚ i) {y : H.openCochains.Total}
    (hy : H.openCochains.totalD y = H.openAugmentation.pullback ℚ i a) :
    a ∈ singularCoboundariesB ℚ M ℚ i := by
  have h : H.openAugmentation.cohomologyMap ℚ ℚ i (Submodule.Quotient.mk ⟨a, ha⟩) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (DoubleComplex.mem_coboundaries_of_eq
      (H.openAugmentation.pullback_mem_homogeneous ℚ a) ⟨y, hy⟩)
  have h1 := (H.cohomologyMap_openAugmentation_bijective hi).1 (h.trans (map_zero _).symm)
  exact (Submodule.Quotient.mk_eq_zero ((singularCoboundariesB ℚ M ℚ i).submoduleOf _)).1 h1

/-- **Each cocycle of degree `i < r` is cohomologous to the pull-back of one of the variety.** -/
theorem exists_sub_pullback_eq {i : ℕ} (hi : i < r) {v : H.Cochain} (hv : H.coboundary v = 0)
    (hvi : ∀ (p : Fin (r + 1)) b q y, p + b + q ≠ i → v p b q y = 0) :
    ∃ a : singularCochain M ℚ i, singularCoboundary ℚ M ℚ i a = 0 ∧
      ∃ u, v - H.pullback i a = H.coboundary u := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, map_zero _, 0, ?_⟩
    funext p b q y σ
    exact isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0)).1.2
  obtain ⟨x, hx⟩ := H.exists_basePoints
  have h1 : valueAt x v ∈ H.openCochains.cocycles i :=
    ⟨fun p q hpq => funext fun h => (congrArg _ (hvi ⟨p, h.down⟩ 0 q _ hpq)).trans (smul_zero _),
      (totalD_valueAt hx v).trans ((congrArg _ hv).trans (map_zero _))⟩
  obtain ⟨a, ha, y, hy⟩ := H.exists_totalD_eq_sub_pullback hi h1
  rw [mem_singularCocycles_iff] at ha
  obtain ⟨w, rfl⟩ := valueAt_surjective x y
  have h2 : H.coboundary (H.pullback i a) = 0 :=
    (H.coboundary_pullback a).trans ((congrArg _ ha).trans (map_zero _))
  have h3 : H.coboundary (v - H.pullback i a) = 0 :=
    (map_sub _ _ _).trans ((congrArg₂ (· - ·) hv h2).trans (sub_zero 0))
  have h4 : H.coboundary (v - H.pullback i a - H.coboundary w) = 0 :=
    (map_sub _ _ _).trans ((congrArg₂ (· - ·) h3 (H.coboundary_coboundary w)).trans (sub_zero 0))
  have h5 : valueAt x (v - H.pullback i a - H.coboundary w) = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.2 ((map_sub _ _ _).trans
      ((congrArg (valueAt x v - ·) (valueAt_pullback x a)).trans
        (hy.symm.trans (totalD_valueAt hx w)))))
  exact ⟨a, ha, _ + w, (sub_eq_iff_eq_add.1 (coboundary_fixPoint hx h4 h5).symm).trans
    (map_add _ _ _).symm⟩

/-- **A cocycle of the variety of degree `i < r` is a coboundary if its pull-back is one.** -/
theorem mem_coboundaries_of_pullback_eq {i : ℕ} (hi : i < r) {a : singularCochain M ℚ i}
    (ha : singularCoboundary ℚ M ℚ i a = 0) {u : H.Cochain} (h : H.pullback i a = H.coboundary u) :
    a ∈ singularCoboundariesB ℚ M ℚ i := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : a = 0 := funext fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    exact h0 ▸ zero_mem _
  obtain ⟨x, hx⟩ := H.exists_basePoints
  exact H.mem_coboundaries_of_totalD_eq hi (mem_singularCocycles_iff.2 ha)
    ((totalD_valueAt hx u).trans ((congrArg (valueAt x) h.symm).trans (valueAt_pullback x a)))

end FurtherNotions.CompactifiedHypercovering
