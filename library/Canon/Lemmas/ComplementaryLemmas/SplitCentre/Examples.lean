/-
The split components of GL_N, SL_N, their tori, Levi factors and Borel subgroups.
-/
import Canon.Lemmas.ComplementaryLemmas.SplitCentre.Positive

/-!
# Split components of groups of matrices

* `splitComponent_eq_scalar`, `splitComponent_of_det`: the positive scalars
  for `GL_N`, and for every group with which only scalar matrices commute.
* `splitComponent_specialLinear`: trivial for `SL_N`.
* `mem_splitComponent_torus`: all `diag(t, 1/t)` with `t > 0` for the diagonal matrices of `SL_2`.
* `splitComponent_borel`: trivial for the upper triangular matrices of `SL_2`.
* `mem_splitComponent_levi`: one positive number for each block for the block diagonal matrices.
-/

open AlgebraicGroup Matrix

namespace ComplementaryLemmas.SplitCentre

variable {N : ℕ} {G : LinearAlgebraicGroup N}

/-- A linear group over `ℚ` with one positive real scalar matrix other than one contains all
invertible scalar matrices. -/
theorem scalar_mem_points {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {g : G.points ℝ}
    (hg : (g : GL (Fin N) ℝ).val = scalar (Fin N) a) (A : Type) [CommRing A] [Algebra ℚ A]
    (b : Aˣ) : GeneralLinearGroup.scalar (Fin N) b ∈ G.points A := by
  intro f hf
  let p : Polynomial ℚ :=
    MvPolynomial.aeval (fun x : Fin N × Fin N => scalar (Fin N) Polynomial.X x.1 x.2) f
  have hp {B : Type} [CommRing B] [Algebra ℚ B] (c : B) : Polynomial.aeval c p =
      MvPolynomial.aeval (fun x : Fin N × Fin N => scalar (Fin N) c x.1 x.2) f := by
    refine (MvPolynomial.comp_aeval_apply _ _ _).trans ?_
    congr! 3 with x
    simp only [scalar_apply, diagonal_apply, apply_ite (Polynomial.aeval c), Polynomial.aeval_X,
      map_zero]
  have h0 : p = 0 := by
    refine Polynomial.map_injective _ (algebraMap ℚ ℝ).injective ?_
    rw [Polynomial.map_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => a ^ n) (pow_right_injective₀ ha h1) fun n => ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hp]
    have e : (g ^ n : G.points ℝ).1.val = scalar (Fin N) (a ^ n) := by
      rw [map_pow, ← hg]
      rfl
    rw [← e]
    exact (g ^ n).2 f hf
  have := hp (b : A)
  rw [h0, map_zero] at this
  exact this.symm

/-- **The split component is the group of positive scalars.** This holds for every linear group over
`ℚ` such that only scalar matrices commute with its rational points. -/
theorem splitComponent_eq_scalar (hG : ∀ M : Matrix (Fin N) (Fin N) ℚ,
      (∀ g : G.points ℚ, Commute M (g : GL (Fin N) ℚ).val) → M ∈ Set.range (scalar (Fin N))) :
    G.splitComponent =
      ((Units.posSubgroup ℝ).map (GeneralLinearGroup.scalar (Fin N))).subgroupOf (G.points ℝ) := by
  refine le_antisymm (fun g hg => ?_) fun g hg => ?_
  · rw [Subgroup.mem_subgroupOf]
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact Subsingleton.elim 1 (g : GL (Fin N) ℝ) ▸ one_mem _
    obtain ⟨ι, _, E, r, hE, hr, hc, h⟩ := exists_eigenvalues hg
    choose q hq using fun i => hG (E i) fun g => by simpa using hc ℚ g i
    have hq0 (i : ι) : 0 ≤ q i := by
      have := (hE.idem i).eq
      rw [← hq, ← map_mul] at this
      exact scalar_inj.1 this ▸ mul_self_nonneg _
    have hs : (g : GL (Fin N) ℝ).val = scalar (Fin N) (∑ i, r i * q i) := by
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => Matrix.ext fun x y => ?_
      rw [← hq]
      by_cases h : x = y <;> simp [h]
    have h1 : ∑ i, r i * q i ≠ 0 := by
      rintro e
      rw [e, map_zero] at hs
      exact (g : GL (Fin N) ℝ).ne_zero hs
    exact ⟨Units.mk0 _ h1, (Finset.sum_nonneg fun i _ => mul_nonneg (hr i).le
      (Rat.cast_nonneg.2 (hq0 i))).lt_of_ne' h1, Units.ext hs.symm⟩
  · obtain ⟨a, ha, e⟩ := Subgroup.mem_subgroupOf.1 hg
    by_cases h1 : (a : ℝ) = 1
    · rw [show a = 1 from Units.ext h1, map_one] at e
      exact (show 1 = g from Subtype.ext e) ▸ one_mem _
    refine mem_splitComponent (ι := Unit) (w := fun _ => 1) (P := fun _ => 1)
      (OrthogonalIdempotents.unique.2 IsIdempotentElem.one) (fun A _ _ g i => ?_)
      (fun A _ _ b => ?_) (t := a) ha ?_
    · simp
    · exact ⟨⟨_, scalar_mem_points ha h1 (congrArg Units.val e).symm A b⟩,
        by simp [smul_one_eq_diagonal]⟩
    · rw [← e]
      simp [smul_one_eq_diagonal]

/-- For a linear group that contains the rational matrices of determinant one, such as `GL_N`, the
split component is the group of positive scalars. -/
theorem splitComponent_of_det (hG : ∀ g : GL (Fin N) ℚ, g.val.det = 1 → g ∈ G.points ℚ) :
    G.splitComponent =
      ((Units.posSubgroup ℝ).map (GeneralLinearGroup.scalar (Fin N))).subgroupOf (G.points ℝ) := by
  refine splitComponent_eq_scalar fun M hM =>
    mem_range_scalar_of_commute_transvectionStruct fun t => ?_
  exact (hM ⟨GeneralLinearGroup.mkOfDetNeZero t.toMatrix (by simp),
    hG _ (by simp [GeneralLinearGroup.mkOfDetNeZero])⟩).symm

/-- The split component of `SL_N` is trivial. -/
theorem splitComponent_specialLinear
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin N) A),
      g ∈ G.points A ↔ g.val.det = 1) : G.splitComponent = ⊥ := by
  rw [splitComponent_of_det fun g => (hG ℚ g).2, eq_bot_iff]
  intro g hg
  obtain ⟨a, ha, e⟩ := Subgroup.mem_subgroupOf.1 hg
  have h := (hG ℝ g).1 g.2
  rw [← e] at h
  rcases N.eq_zero_or_pos with rfl | hN
  · exact Subsingleton.elim _ _
  have ha1 : (a : ℝ) = 1 := (pow_eq_one_iff_of_nonneg (le_of_lt ha) hN.ne').1 (by simpa using h)
  rw [show a = 1 from Units.ext ha1, map_one] at e
  exact Subtype.ext e.symm

/-- If only diagonal matrices commute with the rational points of `G`, then the split component
consists of diagonal matrices with positive entries. -/
theorem isDiag_and_pos (hG : ∀ M : Matrix (Fin N) (Fin N) ℚ,
      (∀ g : G.points ℚ, Commute M (g : GL (Fin N) ℚ).val) → M.IsDiag) {g : G.points ℝ}
    (hg : g ∈ G.splitComponent) : g.1.val.IsDiag ∧ ∀ x, 0 < g.1.val x x := by
  obtain ⟨ι, _, E, r, hE, hr, hc, h⟩ := exists_eigenvalues hg
  have hd (i : ι) : (E i).IsDiag := hG (E i) fun g => by simpa using hc ℚ g i
  have h0 (i : ι) (x : Fin N) : 0 ≤ E i x x := by
    have := congrFun₂ (hE.idem i).eq x x
    rw [mul_apply, Finset.sum_eq_single x (fun y _ hy => by rw [hd i hy, mul_zero]) (by simp)]
      at this
    exact this ▸ mul_self_nonneg _
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · change g.1.val x y = 0
    rw [h, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [hd i hxy]
  · have h1 := congrFun₂ hE.complete x x
    rw [Matrix.sum_apply, one_apply_eq] at h1
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    rw [h, Matrix.sum_apply]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · exact mul_nonneg (hr j).le (Rat.cast_nonneg.2 (h0 j x))
    · exact mul_pos (hr i) (Rat.cast_pos.2 ((h0 i x).lt_of_ne' hi))

/-- A matrix that commutes with `diag(2, 1/2)` is diagonal. -/
theorem isDiag_of_commute {M : Matrix (Fin 2) (Fin 2) ℚ} (h : Commute M (diagonal ![2, 2⁻¹])) :
    M.IsDiag := by
  have h01 := congrFun₂ h.eq 0 1
  have h10 := congrFun₂ h.eq 1 0
  simp only [mul_diagonal, diagonal_mul, cons_val_zero, cons_val_one] at h01 h10
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> linarith

/-- **The split component of the torus of `SL_2`.** It consists of the matrices `diag(t, 1/t)` with
`t > 0`, although no positive scalar but one lies in this group. -/
theorem mem_splitComponent_torus {G : LinearAlgebraicGroup 2}
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 2) A),
      g ∈ G.points A ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 * g.val 1 1 = 1)
    {g : G.points ℝ} : g ∈ G.splitComponent ↔ 0 < g.1.val 0 0 := by
  refine ⟨fun hg => (isDiag_and_pos (fun M hM => isDiag_of_commute ?_) hg).2 0, fun h => ?_⟩
  · exact hM ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal ![2, 2⁻¹]) (by simp), (hG ℚ _).2
      (by simp [GeneralLinearGroup.mkOfDetNeZero])⟩
  · obtain ⟨h01, h10, h1⟩ := (hG ℝ g).1 g.2
    refine mem_splitComponent (ι := Fin 2) (w := ![1, -1])
      (P := ![diagonal ![1, 0], diagonal ![0, 1]]) ?_ (fun A _ _ g i => ?_) (fun A _ _ a => ?_)
      (t := Units.mk0 _ h.ne') h ?_
    · exact OrthogonalIdempotents.iff_mul_eq.2 (by
        simp [Fin.forall_fin_two, diagonal_mul_diagonal, funext_iff])
    · obtain ⟨g01, g10, -⟩ := (hG A g).1 g.2
      ext x y
      fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [diagonal_mul, mul_diagonal, g01, g10]
    · refine ⟨⟨GeneralLinearGroup.mk' (diagonal ![(a : A), (a⁻¹ : Aˣ)])
        (by simpa using invertibleOne), (hG A _).2 ?_⟩, ?_⟩
      · simp
      · ext x y
        fin_cases x <;> fin_cases y <;> simp
    · ext x y
      fin_cases x <;> fin_cases y <;> simp [h01, h10]
      exact eq_inv_of_mul_eq_one_right h1

/-- The split component of the upper triangular matrices of `SL_2` is trivial: that of their Levi
factor, the diagonal matrices, is not, by `mem_splitComponent_torus`. -/
theorem splitComponent_borel {G : LinearAlgebraicGroup 2}
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 2) A),
      g ∈ G.points A ↔ g.val 1 0 = 0 ∧ g.val 0 0 * g.val 1 1 = 1) : G.splitComponent = ⊥ := by
  rw [splitComponent_eq_scalar fun M hM => ?_, eq_bot_iff]
  · intro g hg
    obtain ⟨a, ha, e⟩ := Subgroup.mem_subgroupOf.1 hg
    have h := ((hG ℝ g).1 g.2).2
    rw [← e] at h
    have ha1 : (a : ℝ) = 1 := (mul_self_eq_one_iff.1 (by simpa using h)).resolve_right
      fun h => by linarith [(Units.mem_posSubgroup a).1 ha]
    rw [show a = 1 from Units.ext ha1, map_one] at e
    exact Subtype.ext e.symm
  · have hd := isDiag_of_commute (hM ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal ![2, 2⁻¹])
      (by simp), (hG ℚ _).2 (by simp [GeneralLinearGroup.mkOfDetNeZero])⟩)
    have hu := congrFun₂ (hM ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp),
      (hG ℚ _).2 (by simp [GeneralLinearGroup.mkOfDetNeZero])⟩).eq 0 1
    have h01 : M 0 1 = 0 := hd (by decide)
    have h10 : M 1 0 = 0 := hd (by decide)
    simp [GeneralLinearGroup.mkOfDetNeZero, mul_apply, h01] at hu
    refine ⟨M 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;> simp [h01, h10, hu]

/-- **The split component of a Levi factor of `GL_N`.** For the matrices that are block diagonal for
a partition `b` of the indices it consists of the positive diagonal matrices that are constant on
the blocks. -/
theorem mem_splitComponent_levi {ι : Type*} [Finite ι] (b : Fin N → ι)
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin N) A),
      g ∈ G.points A ↔ ∀ x y, b x ≠ b y → g.val x y = 0) {g : G.points ℝ} :
    g ∈ G.splitComponent ↔ ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ g.1.val = diagonal fun x => t (b x) := by
  classical
  constructor
  · intro hg
    have hM (M : Matrix (Fin N) (Fin N) ℚ)
        (hM : ∀ g : G.points ℚ, Commute M (g : GL (Fin N) ℚ).val) : M.IsDiag := fun x y hxy => by
      have := congrFun₂ (hM ⟨GeneralLinearGroup.mkOfDetNeZero
        (diagonal fun z => if z = x then 2 else 1) ?_, (hG ℚ _).2 ?_⟩).eq x y
      · simp [GeneralLinearGroup.mkOfDetNeZero, hxy.symm] at this
        linarith
      · rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun z _ => by split_ifs <;> norm_num
      · exact fun u v huv => diagonal_apply_ne _ fun h => huv (h ▸ rfl)
    obtain ⟨hd, hp⟩ := isDiag_and_pos hM hg
    have h (x y : Fin N) (hxy : b x = b y) : g.1.val x x = g.1.val y y := by
      rcases eq_or_ne x y with rfl | hne
      · rfl
      have := congrArg (fun g : G.points ℝ => g.1.val x y)
        (Subgroup.mem_center_iff.1 (splitComponent_le_center hg)
          ⟨GeneralLinearGroup.mkOfDetNeZero (transvection x y 1) (by simp [hne]), (hG ℝ _).2 ?_⟩)
      · simp only [GeneralLinearGroup.mkOfDetNeZero, transvection, Subgroup.coe_mul, Units.val_mul,
          GeneralLinearGroup.val_mk', add_mul, mul_add, one_mul, mul_one, Matrix.add_apply,
          single_mul_apply_same, mul_single_apply_same] at this
        linarith
      · intro u v huv
        have : ¬ (x = u ∧ y = v) := by
          rintro ⟨rfl, rfl⟩
          exact huv hxy
        simp [GeneralLinearGroup.mkOfDetNeZero, transvection, this, ne_of_apply_ne b huv]
    refine ⟨fun i => if h : ∃ x, b x = i then g.1.val h.choose h.choose else 1, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hp _, one_pos]
    · ext x y
      rcases eq_or_ne x y with rfl | hne
      · have : ∃ y, b y = b x := ⟨x, rfl⟩
        simp only [diagonal_apply_eq, this, dif_pos]
        exact h _ _ this.choose_spec.symm
      · rw [diagonal_apply_ne _ hne]
        exact hd hne
  · rintro ⟨t, ht, h⟩
    have := Fintype.ofFinite ι
    let D : (ι → ℝˣ) →* G.points ℝ := MonoidHom.mk' (fun s => ⟨⟨diagonal fun x => (s (b x) : ℝ),
      diagonal fun x => ((s (b x))⁻¹ : ℝˣ), by simp, by simp⟩,
        (hG ℝ _).2 fun x y hxy => diagonal_apply_ne _ (ne_of_apply_ne b hxy)⟩)
      fun s s' => Subtype.ext (Units.ext (by simp))
    have hD : D (fun i => Units.mk0 (t i) (ht i).ne') = g := Subtype.ext (Units.ext h.symm)
    rw [← hD, ← Finset.univ_prod_mulSingle fun i => Units.mk0 (t i) (ht i).ne']
    refine Subgroup.prod_mem (G.splitComponent.comap D) fun i _ => ?_
    refine mem_splitComponent (ι := Fin 2) (w := ![1, 0]) (P := ![diagonal fun x =>
      if b x = i then 1 else 0, diagonal fun x => if b x = i then 0 else 1]) ?_
      (fun A _ _ g j => ?_) (fun A _ _ a => ⟨⟨⟨diagonal fun x => if b x = i then (a : A) else 1,
        diagonal fun x => if b x = i then ((a⁻¹ : Aˣ) : A) else 1, ?_, ?_⟩,
          (hG A _).2 fun x y hxy => diagonal_apply_ne _ (ne_of_apply_ne b hxy)⟩, ?_⟩)
      (t := Units.mk0 (t i) (ht i).ne') (ht i) ?_
    · refine OrthogonalIdempotents.iff_mul_eq.2 (Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
        simp [diagonal_mul_diagonal, funext_iff]
    · ext x y
      rcases eq_or_ne (b x) (b y) with hxy | hxy
      · fin_cases j <;> by_cases h1 : b y = i <;> simp [diagonal_mul, mul_diagonal, hxy, h1]
      · fin_cases j <;> simp [diagonal_mul, mul_diagonal, (hG A g).1 g.2 x y hxy]
    · rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => by split_ifs <;> simp)
    · rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => by split_ifs <;> simp)
    · ext x y
      rcases eq_or_ne x y with rfl | hxy
      · by_cases h1 : b x = i <;> simp [h1]
      · simp [hxy]
    · ext x y
      rcases eq_or_ne x y with rfl | hxy
      · by_cases h1 : b x = i <;> simp [h1, D]
      · simp [hxy, D]

end ComplementaryLemmas.SplitCentre
