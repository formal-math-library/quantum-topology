/-
The complex of Deligne's weight filtration as a total complex.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.DerivedFunctor
import Canon.FurtherNotions.DeligneWeight.Filtration

/-!
# The complex of Deligne's weight filtration as a total complex

The cochains of a smooth hypercovering `S` are families over all levels, in all degrees at once.
Their parts of one degree are elements of the total complex of the first levels, up to the signs
`(-1) ^ (p * s)` that compare the two conventions for a total complex.

## Main definitions

* `FurtherNotions.DeligneWeight.derivedLevels S r`: the complexes `RΓ(X_p, R j_p_* ℚ)` of the first `r`
  levels, with their weights.
* `FurtherNotions.DeligneWeight.toTotal S r n`: the part of degree `n` of a cochain.

## Main results

* `FurtherNotions.DeligneWeight.total_d_toTotal`: it commutes with the coboundaries.
* `FurtherNotions.DeligneWeight.pullback_mem_sup_range_coboundary_iff`: the cochains of `X` that give
  classes of `W_m` in the two complexes are the same.
-/

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite TopCat.Presheaf TopologicalSpace

noncomputable section

namespace FurtherNotions.DeligneWeight

attribute [local instance] Module.Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (S : SmoothHypercovering X)

/-- The sign of the cochains of degree `n` on the level `p` and of degree `s` there, zero if the
degrees do not fit. -/
def levelSign (n : ℤ) (p s : ℕ) : ℚ :=
  if (p : ℤ) + s = n then (-1) ^ (p * s) else 0

/-- The sign after a step within a level. -/
theorem levelSign_succ_right (n : ℤ) (p s : ℕ) :
    levelSign (n + 1) p (s + 1) = (-1) ^ p * levelSign n p s := by
  have h : (p : ℤ) + (s + 1 : ℕ) = n + 1 ↔ (p : ℤ) + s = n := by omega
  rw [levelSign, levelSign, mul_ite, mul_zero, mul_add_one, pow_add, mul_comm (_ ^ p)]
  exact if_congr h rfl rfl

/-- The sign after a step to the next level. -/
theorem levelSign_succ_left (n : ℤ) (p s : ℕ) :
    levelSign (n + 1) (p + 1) s * (-1) ^ s = levelSign n p s := by
  have h : ((p + 1 : ℕ) : ℤ) + s = n + 1 ↔ (p : ℤ) + s = n := by omega
  simp only [levelSign, h, ite_mul, zero_mul, add_mul, one_mul, pow_add, mul_assoc, ← mul_pow,
    neg_mul_neg, one_pow, mul_one]

/-- The part of degree `n` of a cochain, with the signs of a total complex. -/
def signedPart (n : ℤ) (v : S.Cochain) (p : ℕ) : DerivedSections (S.directImage p) := fun b q =>
  levelSign n p (b + q) • v p b q

/-- The parts of one degree and the coboundary of a level. -/
theorem coboundary_signedPart (n : ℤ) (v : S.Cochain) (p b q : ℕ) :
    (-1 : ℚ) ^ p • DerivedSections.coboundary (S.directImageCoboundary p) (signedPart S n v p) b q =
      levelSign (n + 1) p (b + q) •
        DerivedSections.coboundary (S.directImageCoboundary p) (v p) b q := by
  rw [coboundary_apply, coboundary_apply, smul_add, smul_add]
  congr 1
  · rcases q with _ | q
    · exact (smul_zero _).trans (smul_zero _).symm
    · rw [← add_assoc, levelSign_succ_right, mul_smul]
      exact congrArg _ (map_smul _ _ _)
  · rcases b with _ | b
    · simp only [outerSum, smul_zero]
    · have h : levelSign (n + 1) p (b + 1 + q) = (-1) ^ p * levelSign n p (b + q) := by
        rw [add_right_comm, levelSign_succ_right]
      have h' : outerSum (signedPart S n v p) (b + 1) q =
          levelSign n p (b + q) • outerSum (v p) (b + 1) q :=
        map_smul ((godementCoboundary (S.directImage p q) (b + 1)).app (op ⊤)).hom _ _
      rw [h, h', mul_smul, smul_comm (levelSign n p (b + q)) ((-1 : ℚ) ^ q)]

/-- The coboundary to the next level at one place. -/
theorem faceCoboundary_apply {p : ℕ} (v : DerivedSections (S.directImage p)) (b q : ℕ) :
    S.faceCoboundary p v b q = (-1 : ℚ) ^ (b + q) • ∑ j : Fin (p + 2), (-1 : ℚ) ^ (j : ℕ) •
      pullSection (S.directImageFace p j) (b + 1) q (v b q) :=
  congrArg₂ (fun (a : ℚ) (t : (godement (S.directImage (p + 1) q) (b + 1)).obj (op ⊤)) => a • t)
    (congrArg ((-1 : ℚ) ^ ·) (add_comm q b)) (LinearMap.sum_apply _ _ v)

/-- Integral and rational signs act in the same way. -/
theorem neg_one_pow_zsmul {N : Type*} [AddCommGroup N] [Module ℚ N] (p : ℕ) (x : N) :
    (-1 : ℤ) ^ p • x = (-1 : ℚ) ^ p • x := by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  push_cast
  rfl

/-- A factor of an alternating sum. -/
theorem sum_signs_smul {N : Type*} [AddCommGroup N] [Module ℚ N] {p : ℕ} (a : ℚ) (f : Fin p → N) :
    ∑ j : Fin p, (-1 : ℤ) ^ (j : ℕ) • a • f j = a • ∑ j : Fin p, (-1 : ℚ) ^ (j : ℕ) • f j := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm, neg_one_pow_zsmul]

/-- The parts of one degree and the coboundary to the next level. -/
theorem sum_pullSection_signedPart (n : ℤ) (v : S.Cochain) (p b q : ℕ) :
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
      pullSection (S.directImageFace p j) (b + 1) q (signedPart S n v p b q) =
        levelSign (n + 1) (p + 1) (b + q) • S.faceCoboundary p (v p) b q := by
  rw [faceCoboundary_apply, smul_smul, levelSign_succ_left]
  have h j : pullSection (S.directImageFace p j) (b + 1) q (signedPart S n v p b q) =
      levelSign n p (b + q) • pullSection (S.directImageFace p j) (b + 1) q (v p b q) :=
    map_smul _ _ _
  simp_rw [h]
  exact sum_signs_smul _ _

/-- The inclusions of the first levels in their compactifications. -/
def inclusions (r : ℕ) : MapLevels r where
  obj p := Arrow.mk (S.inclusion p)
  face p _ i := Arrow.homMk (S.openFace p i) (TopCat.ofHom (S.face p i)) rfl
  face_face p _ i j h := by
    refine CommaMorphism.ext (TopCat.ext fun x => Subtype.ext ?_) (TopCat.ext (S.face_face p i j h))
    exact Prod.ext (S.face_face p i j h x.1.1) rfl

/-- The complexes `RΓ(X_p, R j_p_* ℚ)` of the first levels, with their weights. -/
abbrev derivedLevels (r : ℕ) : FilteredLevels r :=
  (derivedFunctor.levels (inclusions S r)).global

/-- The part of degree `n` of a cochain of `S`, as an element of the total complex. -/
def toTotal (r : ℕ) (n : ℤ) : S.Cochain →+ (derivedLevels S r).total where
  toFun v p := signedPart S n v p
  map_zero' := funext fun _ => funext fun _ => funext fun _ => smul_zero _
  map_add' _ _ := funext fun _ => funext fun _ => funext fun _ => smul_add _ _ _

/-- The parts of one degree commute with the coboundaries. -/
theorem total_d_toTotal (r : ℕ) (n : ℤ) (v : S.Cochain) :
    (derivedLevels S r).total.d (toTotal S r n v) = toTotal S r (n + 1) (S.coboundary v) := by
  funext ⟨p, hp⟩
  funext b q
  have h : ((-1 : ℤ) ^ p •
      DerivedSections.coboundary (S.directImageCoboundary p) (signedPart S n v p)) b q =
        levelSign (n + 1) p (b + q) •
          DerivedSections.coboundary (S.directImageCoboundary p) (v p) b q := by
    rw [← coboundary_signedPart]
    exact neg_one_pow_zsmul p _
  cases p with
  | zero =>
    refine (add_zero _).trans (h.trans (congrArg _ (add_zero _).symm))
  | succ p =>
    refine (congrArg₂ (· + ·) h ?_).trans (smul_add _ _ _).symm
    let f (j : Fin (p + 2)) : DerivedSections (S.directImage (p + 1)) :=
      (-1 : ℤ) ^ (j : ℕ) • (derivedLevels S r).face p hp j (signedPart S n v p)
    have hf : (∑ j, f j) b q = ∑ j, f j b q := by
      rw [Finset.sum_apply, Finset.sum_apply]
    exact hf.trans (sum_pullSection_signedPart S n v p b q)

variable {S} {r : ℕ} {n m : ℤ} {v : S.Cochain}

/-- The subcomplex `W_m` at the places of a cochain. -/
theorem mem_weightSubcomplex_iff : v ∈ S.weightSubcomplex m ↔ ∀ p b q : ℕ,
    (m + p < q → v p b q = 0) ∧ (m + p = q →
      DerivedSections.coefficientCoboundary (S.directImageCoboundary p) b q (v p b q) = 0) := by
  simp only [SmoothHypercovering.weightSubcomplex, Submodule.mem_pi, Set.mem_univ, true_implies]
  exact forall_congr' fun p =>
    DerivedSections.mem_range_map_truncationInclusion_of_iff (S.directImageCoboundary_comp p)

/-- The square of a sign is one. -/
theorem levelSign_smul_levelSign {N : Type*} [AddCommGroup N] [Module ℚ N] {p s : ℕ}
    (h : (p : ℤ) + s = n) (x : N) : levelSign n p s • levelSign n p s • x = x := by
  rw [smul_smul, levelSign, if_pos h, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- The part of degree `n` at the places where the cochain is zero. -/
theorem signedPart_eq_zero {p b q : ℕ} (h : (p : ℤ) + b + q = n → v p b q = 0) :
    signedPart S n v p b q = 0 := by
  by_cases hn : (p : ℤ) + b + q = n
  · rw [signedPart, h hn, smul_zero]
  · rw [signedPart, levelSign, if_neg (by omega), zero_smul]

/-- The cochains with a part of weight `m`. -/
theorem toTotal_mem_iff : toTotal S r n v ∈ (derivedLevels S r).total.weight n m ↔
    ∀ p < r, ∀ b q : ℕ, (p : ℤ) + b + q = n → (m + p < q → v p b q = 0) ∧ (m + p = q →
      DerivedSections.coefficientCoboundary (S.directImageCoboundary p) b q (v p b q) = 0) := by
  have hd p := derivedImageCoboundary_comp (Arrow.mk (S.inclusion p))
  refine FilteredLevels.mem_total_weight.trans ⟨fun h p hp b q hn => ?_, fun h p => ?_⟩
  · have h := ((mem_derivedSections_univ_iff (hd p)).1 (h ⟨p, hp⟩)).2 b q
    rw [← levelSign_smul_levelSign (n := n) (p := p) (s := b + q) (by omega) (v p b q)]
    refine ⟨fun hq => (congrArg _ (h.1 hq)).trans (smul_zero _), fun hq => ?_⟩
    exact (map_smul _ _ _).trans ((congrArg _ (h.2 hq)).trans (smul_zero _))
  · refine (mem_derivedSections_univ_iff (hd p)).2 ⟨fun b q hn => signedPart_eq_zero (by omega),
      fun b q => ⟨fun hq => signedPart_eq_zero fun hn => (h p p.2 b q hn).1 hq, fun hq => ?_⟩⟩
    by_cases hn : ((p : ℕ) : ℤ) + b + q = n
    · exact (map_smul _ _ _).trans ((congrArg _ ((h p p.2 b q hn).2 hq)).trans (smul_zero _))
    · exact (congrArg _ (signedPart_eq_zero fun h => (hn h).elim)).trans (map_zero _)

/-- The part of degree `n` is zero exactly when the cochain is zero at the places of this degree. -/
theorem toTotal_eq_zero_iff : toTotal S r n v = 0 ↔
    ∀ p < r, ∀ b q : ℕ, (p : ℤ) + b + q = n → v p b q = 0 := by
  refine ⟨fun h p hp b q hn => ?_, fun h => funext fun p => funext fun b => funext fun q =>
    signedPart_eq_zero (h p p.2 b q)⟩
  have h : levelSign n p (b + q) • v p b q = 0 := congrFun (congrFun (congrFun h ⟨p, hp⟩) b) q
  rw [← levelSign_smul_levelSign (n := n) (p := p) (s := b + q) (by omega) (v p b q), h, smul_zero]

/-- A cochain of degree `i` differs from one of `W_m` by a coboundary exactly when this is so in the
total complex of the first `i + 2` levels. -/
theorem mem_sup_range_coboundary_iff {i : ℕ} {x : S.Cochain}
    (hx : ∀ p b q : ℕ, p + b + q ≠ i → x p b q = 0) :
    x ∈ S.weightSubcomplex m ⊔ LinearMap.range S.coboundary ↔
      ∃ m', toTotal S (i + 2) i x ∈ (derivedLevels S (i + 2)).total.coboundaries i m' m := by
  have hd (r : ℕ) (n : ℤ) (y : S.Cochain) : toTotal S r n (S.coboundary y) =
      (derivedLevels S r).total.d (toTotal S r (n - 1) y) := by
    rw [total_d_toTotal, sub_add_cancel]
  constructor
  · intro h
    obtain ⟨w, hw, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    have hy : toTotal S (i + 2) (i - 1) y ∈ (derivedLevels S (i + 2)).total.weight (i - 1) i :=
      toTotal_mem_iff.2 fun p _ b q hn => ⟨fun h => by omega, fun h => by omega⟩
    refine ⟨i, FilteredComplex.mem_coboundaries.2 ⟨_, hy, ?_⟩⟩
    rw [map_add, hd, add_sub_cancel_right]
    exact toTotal_mem_iff.2 fun p _ b q _ => mem_weightSubcomplex_iff.1 hw p b q
  · rintro ⟨m', h⟩
    obtain ⟨y, hy, h⟩ := FilteredComplex.mem_coboundaries.1 h
    let y' (p : ℕ) (hp : p < i + 2) : DerivedSections (S.directImage p) := y ⟨p, hp⟩
    have hy' (p b q : ℕ) (hp : p < i + 2) (hn : (p : ℤ) + b + q ≠ i - 1) : y' p hp b q = 0 :=
      ((mem_derivedSections_univ_iff (derivedImageCoboundary_comp (Arrow.mk (S.inclusion p)))).1
        (FilteredLevels.mem_total_weight.1 hy ⟨p, hp⟩)).1 b q (by dsimp only; omega)
    let z : S.Cochain := fun p b q =>
      if hp : p < i + 2 then levelSign (i - 1) p (b + q) • y' p hp b q else 0
    have hzp (p b q : ℕ) (hp : p < i + 2) : z p b q = levelSign (i - 1) p (b + q) • y' p hp b q :=
      dif_pos hp
    have hz' (p b q : ℕ) (hn : (p : ℤ) + b + q ≠ i - 1) : z p b q = 0 := by
      by_cases hp : p < i + 2
      · rw [hzp p b q hp, hy' p b q hp hn, smul_zero]
      · exact dif_neg hp
    have hz : toTotal S (i + 2) (i - 1) z = y := by
      funext ⟨p, hp⟩ b q
      change levelSign (i - 1) p (b + q) • z p b q = y' p hp b q
      by_cases hn : (p : ℤ) + b + q = i - 1
      · rw [hzp p b q hp, levelSign_smul_levelSign (by omega)]
      · rw [hz' p b q hn, hy' p b q hp hn, smul_zero]
    refine Submodule.mem_sup.2 ⟨x - S.coboundary z, mem_weightSubcomplex_iff.2 fun p b q => ?_, _,
      ⟨z, rfl⟩, sub_add_cancel _ _⟩
    by_cases hn : p + b + q = i
    · refine toTotal_mem_iff (r := i + 2) (n := i).1 ?_ p (by omega) b q (by omega)
      rwa [map_sub, hd, hz]
    · have hw : (x - S.coboundary z) p b q = 0 := by
        refine toTotal_eq_zero_iff.1 ?_ p p.lt_succ_self b q rfl
        rw [map_sub, hd, toTotal_eq_zero_iff.2 fun p' _ b' q' h' => hx p' b' q' (by omega),
          toTotal_eq_zero_iff.2 fun p' _ b' q' h' => hz' p' b' q' (by omega), map_zero, sub_zero]
      rw [hw, map_zero]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

variable (S)

/-- The cochains of `X` are zero on the other levels and in other degrees. -/
theorem pullback_eq_zero {i p b q : ℕ} (h : p + b + q ≠ i ∨ p ≠ 0)
    (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :
    S.pullback i s p b q = 0 := by
  rcases p with _ | p
  · rcases b with _ | b
    · exact Pi.single_eq_of_ne (by omega) _
    · rfl
  · rfl

/-- The cochains of `X` in the total complex. -/
theorem toTotal_pullback (r i : ℕ)
    (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :
    toTotal S r i (S.pullback i s) = fun p : Fin r => S.pullback i s p := by
  funext p b q
  change levelSign i p (b + q) • S.pullback i s p b q = S.pullback i s p b q
  by_cases h : (p : ℕ) + b + q ≠ i ∨ (p : ℕ) ≠ 0
  · rw [pullback_eq_zero S h, smul_zero]
  · rw [levelSign, if_pos (by omega), show (p : ℕ) = 0 by omega, zero_mul, pow_zero, one_smul]

/-- **The weights of the cochains of `X`** are those of the total complex of the first levels. -/
theorem pullback_mem_sup_range_coboundary_iff {i : ℕ} {m : ℤ}
    {s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)} :
    S.pullback i s ∈ S.weightSubcomplex m ⊔ LinearMap.range S.coboundary ↔
      ∃ m', (fun p : Fin (i + 2) => S.pullback i s p) ∈
        (derivedLevels S (i + 2)).total.coboundaries i m' m := by
  rw [mem_sup_range_coboundary_iff fun p b q h => pullback_eq_zero S (Or.inl h) s,
    toTotal_pullback]
  rfl

end FurtherNotions.DeligneWeight

end
