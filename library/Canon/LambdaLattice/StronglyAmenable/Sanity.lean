import Canon.LambdaLattice.StronglyAmenable
import Canon.LambdaLattice.PrincipalGraph.Sanity
import Canon.PrincipalGraph.Norm.Sanity
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.Subfactor.TensorJonesTower
import Canon.Lemmas.Subfactor.BasicConstruction
import Canon.Lemmas.LambdaLattice.Extremal
import Canon.Lemmas.LambdaLattice.TorusExtremal
import Canon.Lemmas.LambdaLattice.TorusGraph
import Canon.Lemmas.LambdaLattice.TorusLine

/-!
# Tests for strongly amenable λ-lattices

* The core `⋃ j, A i j` is the union of its algebras, and the core of index `0` is everything.
* Extremality of the trace is the algebraic form of factoriality: if the trace is extremal on a
  star-subalgebra, that subalgebra has no central projection other than `0` and `1`. So the trace
  is never extremal on the commutant of a projection other than `0` and `1`.
* The trace is extremal on the scalars.
* The tensor λ-lattice of modulus `n`, the standard invariant of the inclusion
  `N ⊆ N ⊗ M_n(ℂ)`, is strongly amenable: it is amenable and its cores are full matrix algebras
  in the limit, on which the trace is the only trace.
* The trivial λ-lattice and the λ-lattice of index two, the standard invariants of a factor in
  itself and of a subfactor of index `2`, are strongly amenable: in the second one every trace on
  a core is a multiple of the trace, because a product of generators other than `1` anticommutes
  with a generator.
* The Temperley-Lieb lattice of modulus `2`, of index `4` and of infinite depth, with the
  half-line `A_∞` as principal graph, is strongly amenable: the unitaries `1 - 2 e k` of its
  cores act as transpositions of the sites and move every element to positions that are
  independent of it for the trace.
* The torus λ-lattice, the torus-invariant part of the tensor λ-lattice of modulus `2`, of index
  `4` and of infinite depth, with the line `A_∞^{(1)}` infinite in both directions as principal
  graph, is strongly amenable.
* Strong amenability implies amenability. The Temperley-Lieb lattice of modulus `3`, of index `9`,
  is not amenable, so it is not strongly amenable.
* In a strongly amenable λ-lattice every positive trace on the union that is dominated by the
  trace of the lattice is a multiple of it.
* Isomorphic λ-lattices have isomorphic principal graphs, and they are amenable together and
  strongly amenable together.
-/

namespace LambdaLattice

namespace StronglyAmenableSanity

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-! ### The core -/

/-- The core of index `i` is the union of the algebras `A i j`. -/
theorem mem_core_iff (L : LambdaLattice 𝔄) (i : ℕ) (x : 𝔄) :
    x ∈ L.core i ↔ ∃ j, x ∈ L.alg i j := by
  have hd : Directed (· ≤ ·) fun j => L.alg i j := by
    intro j k
    exact ⟨max j k, L.alg_mono i j i _ le_rfl (le_max_left j k),
      L.alg_mono i k i _ le_rfl (le_max_right j k)⟩
  unfold core
  rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion]
  rfl

/-- The core of index `0` is the whole ambient algebra. -/
theorem core_zero (L : LambdaLattice 𝔄) : L.core 0 = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [mem_core_iff]
  exact L.exists_mem_alg x

/-- The cores decrease. -/
theorem core_anti (L : LambdaLattice 𝔄) {i k : ℕ} (hik : i ≤ k) : L.core k ≤ L.core i := by
  intro x hx
  rw [mem_core_iff] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  exact ⟨j, L.alg_mono k j i j hik le_rfl hj⟩

/-! ### Extremality of the trace -/

/-- The trace is extremal on the scalars. -/
theorem isExtremalOn_bot (L : LambdaLattice 𝔄) : L.IsExtremalOn ⊥ := by
  intro φ _ _
  refine ⟨φ 1, fun x => ?_⟩
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 x.2
  have hx : x = c • (1 : (⊥ : StarSubalgebra ℂ 𝔄)) := by
    apply Subtype.ext
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [hx, map_smul, smul_eq_mul]
  have h1 : L.tr ((c • (1 : (⊥ : StarSubalgebra ℂ 𝔄)) : (⊥ : StarSubalgebra ℂ 𝔄)) : 𝔄) = c := by
    show L.tr (c • (1 : 𝔄)) = c
    rw [map_smul, L.tr_one, smul_eq_mul, mul_one]
  rw [h1, mul_comm]

/-- If the trace is extremal on `S`, a positive trace on `S` dominated by the trace is its value
at `1` times the trace. -/
theorem apply_eq_of_isExtremalOn {L : LambdaLattice 𝔄} {S : StarSubalgebra ℂ 𝔄}
    (h : L.IsExtremalOn S) (φ : S →ₗ[ℂ] ℂ) (hφ : ∀ x y : S, φ (x * y) = φ (y * x))
    (hd : ∀ x : S, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x : 𝔄)).re, φ (star x * x) = r)
    (x : S) : φ x = φ 1 * L.tr x := by
  obtain ⟨c, hc⟩ := h φ hφ hd
  have h1 : φ 1 = c := by
    rw [hc 1]
    show c * L.tr (1 : 𝔄) = c
    rw [L.tr_one, mul_one]
  rw [h1, hc x]

/-- Extremality of the trace on `S` is the algebraic form of factoriality: a projection of `S`
that commutes with `S` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_isExtremalOn {L : LambdaLattice 𝔄} {S : StarSubalgebra ℂ 𝔄}
    (h : L.IsExtremalOn S) {p : 𝔄} (hpS : p ∈ S) (hp : IsStarProjection p)
    (hc : ∀ x ∈ S, p * x = x * p) : p = 0 ∨ p = 1 := by
  by_contra hne
  rw [not_or] at hne
  let φ : S →ₗ[ℂ] ℂ :=
    { toFun := fun x => L.tr (p * (x : 𝔄))
      map_add' := fun x y => by
        show L.tr (p * ((x : 𝔄) + (y : 𝔄))) = _
        rw [mul_add, map_add]
      map_smul' := fun c x => by
        show L.tr (p * (c • (x : 𝔄))) = c • L.tr (p * (x : 𝔄))
        rw [mul_smul_comm, map_smul] }
  have hφ : ∀ x y : S, φ (x * y) = φ (y * x) := by
    intro x y
    show L.tr (p * ((x : 𝔄) * (y : 𝔄))) = L.tr (p * ((y : 𝔄) * (x : 𝔄)))
    rw [← mul_assoc, hc x x.2, mul_assoc, L.tr_mul_comm, mul_assoc]
  have hd : ∀ x : S, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x : 𝔄)).re, φ (star x * x) = r := by
    intro x
    obtain ⟨r, hr, hr', hr''⟩ := Subfactor.BasicConstruction.exists_tr_mul_star_mul_self
      L.tr_mul_comm L.tr_star_mul_self_pos hp (x : 𝔄)
    exact ⟨r, ⟨hr, hr'⟩, hr''⟩
  obtain ⟨c, hc'⟩ := h φ hφ hd
  exact Subfactor.BasicConstruction.not_exists_forall_tr_mul_eq L.tr_star_mul_self_pos hp
    hne.1 hne.2 hpS ⟨c, fun x hx => hc' ⟨x, hx⟩⟩

/-- The trace of a λ-lattice is not extremal on the commutant of a projection other than `0`
and `1`: that commutant has the projection in its centre. -/
theorem not_isExtremalOn_centralizer (L : LambdaLattice 𝔄) {p : 𝔄} (hp : IsStarProjection p)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) : ¬ L.IsExtremalOn (StarSubalgebra.centralizer ℂ {p}) := by
  intro h
  have hpS : p ∈ StarSubalgebra.centralizer ℂ ({p} : Set 𝔄) := by
    rw [StarSubalgebra.mem_centralizer_iff]
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    rw [hb, hp.isSelfAdjoint.star_eq]
    exact ⟨rfl, rfl⟩
  rcases eq_zero_or_eq_one_of_isExtremalOn h hpS hp (fun x hx =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx p rfl).1) with h0 | h1
  · exact hp0 h0
  · exact hp1 h1

/-! ### The tensor λ-lattice -/

/-- In the tensor λ-lattice the trace is extremal on every core: the core of index `i` is the
union of the full matrix algebras on the sites `i, …, j - 1`, and a full matrix algebra has only
one normalised trace. -/
theorem tensorLattice_isExtremalOn_core (n : ℕ) [NeZero n] (i : ℕ) :
    (tensorLattice n).IsExtremalOn ((tensorLattice n).core i) := by
  intro φ hφ _
  refine ⟨φ 1, fun x => ?_⟩
  obtain ⟨j, hj⟩ := (mem_core_iff (tensorLattice n) i x).1 x.2
  have hle : TensorTower.loc n (Finset.Ico i j) ≤ (tensorLattice n).core i :=
    le_iSup (fun j => (tensorLattice n).alg i j) j
  exact TensorTower.apply_eq_mul_tr_of_tracial hle φ hφ x hj

/-- The tensor λ-lattice of modulus `n` is strongly amenable. -/
theorem isStronglyAmenable_tensorLattice (n : ℕ) [NeZero n] :
    (tensorLattice n).IsStronglyAmenable :=
  ⟨tensorLattice_isAmenable n, tensorLattice_isExtremalOn_core n 0,
    tensorLattice_isExtremalOn_core n 1⟩

/-- In the tensor λ-lattice of modulus `2` the trace is not extremal on the commutant of a
diagonal matrix unit of the first site. -/
theorem tensorLattice_not_isExtremalOn :
    ¬ (tensorLattice 2).IsExtremalOn
      (StarSubalgebra.centralizer ℂ {TensorTower.siteUnit (n := 2) 0 0 0}) := by
  have hp : IsStarProjection (TensorTower.siteUnit (n := 2) 0 0 0) :=
    ⟨TensorTower.siteUnit_mul_siteUnit_same 0 0 0 0, TensorTower.star_siteUnit 0 0 0⟩
  refine not_isExtremalOn_centralizer (tensorLattice 2) hp
    (TensorTower.siteUnit_ne_zero 0 0 0) (fun h => ?_)
  have h1 : TensorTower.siteUnit (n := 2) 0 0 0 * TensorTower.siteUnit 0 1 1 = 0 :=
    TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide) 0 1
  rw [h, one_mul] at h1
  exact TensorTower.siteUnit_ne_zero 0 1 1 h1

/-! ### The trivial λ-lattice -/

/-- The trivial λ-lattice, the standard invariant of a factor in itself, is strongly amenable. -/
theorem isStronglyAmenable_trivial : LambdaLattice.trivial.IsStronglyAmenable := by
  have hcore : ∀ i, LambdaLattice.trivial.core i = ⊥ := fun i =>
    le_antisymm (fun x _ => StarSubalgebra.mem_bot.2 ⟨x, rfl⟩) bot_le
  refine ⟨trivial_isAmenable, ?_, ?_⟩
  · rw [hcore]
    exact isExtremalOn_bot _
  · rw [hcore]
    exact isExtremalOn_bot _

/-! ### The λ-lattice of index two -/

/-- In the λ-lattice of index two every trace on a core is a multiple of the trace of the lattice:
a product of generators other than `1` anticommutes with a generator of the core. -/
theorem indexTwo_apply_eq_of_tracial (i : ℕ) (φ : indexTwo.core i →ₗ[ℂ] ℂ)
    (hφ : ∀ x y : indexTwo.core i, φ (x * y) = φ (y * x)) (x : indexTwo.core i) :
    φ x = φ 1 * indexTwo.tr x := by
  obtain ⟨j, hj⟩ := (mem_core_iff indexTwo i x).1 x.2
  have hle : ∀ k, IndexTwoAlg.block i k ≤ indexTwo.core i := fun k =>
    le_iSup (fun k => indexTwo.alg i k) k
  -- terms with a non-zero index are killed
  have hzero : ∀ (S : ℕ →₀ ZMod 2) (a : ℂ) (hS : IndexTwoAlg.InBlock i j S), S ≠ 0 →
      φ ⟨IndexTwoAlg.of S a, hle j (IndexTwoAlg.of_mem_block hS a)⟩ = 0 := by
    intro S a hS hS0
    have hne : S.support.Nonempty := Finsupp.support_nonempty_iff.2 hS0
    have hm : S (S.support.max' hne) ≠ 0 :=
      Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne)
    have hm1 : S (S.support.max' hne) = 1 :=
      (IndexTwoAlg.eq_zero_or_eq_one _).resolve_left hm
    have hm2 : S (S.support.max' hne + 1 + 1) = 0 := by
      by_contra h
      have := Finset.le_max' _ _ (Finsupp.mem_support_iff.2 h)
      omega
    have hg : IndexTwoAlg.gen (S.support.max' hne + 1) ∈ indexTwo.core i :=
      hle (S.support.max' hne + 3)
        (IndexTwoAlg.gen_mem_block.2 ⟨(hS _ hm).1.trans (Nat.le_succ _), by omega⟩)
    have hanti : IndexTwoAlg.gen (S.support.max' hne + 1) * IndexTwoAlg.of S a =
        -(IndexTwoAlg.of S a * IndexTwoAlg.gen (S.support.max' hne + 1)) := by
      refine IndexTwoAlg.of_mul_of_anticomm ?_ 1 a
      rw [IndexTwoAlg.form_single_succ_left, IndexTwoAlg.form_single_right, hm1, hm2]
      exact one_ne_zero
    have h1 := hφ ⟨_, hg⟩ (⟨_, hg⟩ * ⟨_, hle j (IndexTwoAlg.of_mem_block hS a)⟩)
    have h2 : (⟨_, hg⟩ : indexTwo.core i) *
        (⟨_, hg⟩ * ⟨_, hle j (IndexTwoAlg.of_mem_block hS a)⟩) =
          ⟨IndexTwoAlg.of S a, hle j (IndexTwoAlg.of_mem_block hS a)⟩ := by
      apply Subtype.ext
      show IndexTwoAlg.gen _ * (IndexTwoAlg.gen _ * IndexTwoAlg.of S a) = IndexTwoAlg.of S a
      rw [← mul_assoc, IndexTwoAlg.gen_mul_self, one_mul]
    have h3 : (⟨_, hg⟩ : indexTwo.core i) * ⟨_, hle j (IndexTwoAlg.of_mem_block hS a)⟩ *
        ⟨_, hg⟩ = -⟨IndexTwoAlg.of S a, hle j (IndexTwoAlg.of_mem_block hS a)⟩ := by
      apply Subtype.ext
      show IndexTwoAlg.gen _ * IndexTwoAlg.of S a * IndexTwoAlg.gen _ = -IndexTwoAlg.of S a
      rw [hanti, neg_mul, mul_assoc, IndexTwoAlg.gen_mul_self, mul_one]
    rw [h2, h3, map_neg] at h1
    have h4 : (2 : ℂ) * φ ⟨IndexTwoAlg.of S a, hle j (IndexTwoAlg.of_mem_block hS a)⟩ = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  -- the general element
  have key : ∀ y ∈ IndexTwoAlg.block i j, ∃ hy : y ∈ indexTwo.core i,
      φ ⟨y, hy⟩ = φ 1 * IndexTwoAlg.tr y := by
    intro y hy
    refine IndexTwoAlg.block_induction (p := fun y => ∃ hy : y ∈ indexTwo.core i,
      φ ⟨y, hy⟩ = φ 1 * IndexTwoAlg.tr y) ?_ ?_ ?_ hy
    · refine ⟨zero_mem _, ?_⟩
      rw [map_zero, mul_zero]
      exact map_zero φ
    · rintro y z ⟨hy, ey⟩ ⟨hz, ez⟩
      refine ⟨add_mem hy hz, ?_⟩
      have h1 : (⟨y + z, add_mem hy hz⟩ : indexTwo.core i) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [h1, map_add, ey, ez, map_add, mul_add]
    · intro S a hS
      refine ⟨hle j (IndexTwoAlg.of_mem_block hS a), ?_⟩
      by_cases hS0 : S = 0
      · subst hS0
        have h1 : (⟨IndexTwoAlg.of 0 a, hle j (IndexTwoAlg.of_mem_block hS a)⟩ :
            indexTwo.core i) = a • (1 : indexTwo.core i) := by
          apply Subtype.ext
          show IndexTwoAlg.of 0 a = a • (1 : IndexTwoAlg)
          rw [IndexTwoAlg.one_def, IndexTwoAlg.smul_of, mul_one]
        rw [h1, map_smul, IndexTwoAlg.tr_apply, IndexTwoAlg.of_apply, if_pos rfl, smul_eq_mul,
          mul_comm]
      · rw [hzero S a hS hS0, IndexTwoAlg.tr_apply, IndexTwoAlg.of_apply, if_neg hS0, mul_zero]
  obtain ⟨_, h⟩ := key x.1 hj
  exact h

/-- In the λ-lattice of index two the trace is extremal on every core. -/
theorem indexTwo_isExtremalOn_core (i : ℕ) : indexTwo.IsExtremalOn (indexTwo.core i) :=
  fun φ hφ _ => ⟨φ 1, indexTwo_apply_eq_of_tracial i φ hφ⟩

/-- The λ-lattice of index two, the standard invariant of a subfactor of index `2`, is strongly
amenable: its principal graph has the three vertices of a path, of squared norm `2`, and its
cores have only one normalised trace. -/
theorem isStronglyAmenable_indexTwo : indexTwo.IsStronglyAmenable :=
  ⟨indexTwo_isAmenable, indexTwo_isExtremalOn_core 0, indexTwo_isExtremalOn_core 1⟩

/-! ### Strong amenability -/

/-- A strongly amenable λ-lattice is amenable. -/
theorem isAmenable {L : LambdaLattice 𝔄} (h : L.IsStronglyAmenable) : L.IsAmenable :=
  h.1

/-- The Temperley-Lieb lattice of modulus `3`, of index `9`, is not strongly amenable: the squared
norm of its principal graph, the half-line, is `4`. -/
theorem not_isStronglyAmenable_temperleyLieb_three : ¬ (temperleyLieb 3).IsStronglyAmenable :=
  fun h => temperleyLieb_three_not_isAmenable (isAmenable h)

/-- In a strongly amenable λ-lattice the trace is an extreme point of the traces of the union:
every linear functional `φ` on the ambient algebra with `φ (x * y) = φ (y * x)` and
`0 ≤ φ (star x * x) ≤ tr (star x * x)` is a multiple of the trace. -/
theorem eq_mul_tr_of_isStronglyAmenable {L : LambdaLattice 𝔄} (h : L.IsStronglyAmenable)
    (φ : 𝔄 →ₗ[ℂ] ℂ) (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hpos : ∀ x, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x)).re, φ (star x * x) = r) (x : 𝔄) :
    φ x = φ 1 * L.tr x := by
  have hx : x ∈ L.core 0 := by
    rw [core_zero]
    exact StarSubalgebra.mem_top
  obtain ⟨c, hc⟩ := h.2.1 (φ.comp (L.core 0).subtype.toLinearMap)
    (fun x y => hφ x y) (fun x => hpos x)
  have h1 := hc 1
  have hx' := hc ⟨x, hx⟩
  have h2 : φ 1 = c := by
    have : φ 1 = c * L.tr 1 := h1
    rwa [L.tr_one, mul_one] at this
  rw [h2]
  exact hx'

/-- In a strongly amenable λ-lattice the algebra `⋃ j, A 1 j` has no central projection other
than `0` and `1`. -/
theorem eq_zero_or_eq_one_of_mem_core_one {L : LambdaLattice 𝔄} (h : L.IsStronglyAmenable)
    {p : 𝔄} (hpS : p ∈ L.core 1) (hp : IsStarProjection p)
    (hc : ∀ x ∈ L.core 1, p * x = x * p) : p = 0 ∨ p = 1 :=
  eq_zero_or_eq_one_of_isExtremalOn h.2.2 hpS hp hc

/-! ### The Temperley-Lieb lattice of modulus `2` -/

/-- In the Temperley-Lieb lattice of modulus `2` the trace is extremal on every core. The
unitaries `1 - 2 e k` act as transpositions of the sites, so an element `y` of the core has
conjugates, by unitaries of the core, that sit on pairwise disjoint intervals of sites; these are
independent for the trace, hence pairwise orthogonal when `y` has trace zero. -/
theorem temperleyLieb_two_isExtremalOn_core (i : ℕ) :
    (temperleyLieb 2).IsExtremalOn ((temperleyLieb 2).core i) := by
  refine isExtremalOn_of_forall_exists_orthogonal _ _ fun y hy hy0 => ?_
  obtain ⟨j, hj⟩ := (mem_core_iff (temperleyLieb 2) i y).1 hy
  have hj' : y.1 ∈ TensorTower.tl 2 i j := hj
  have hy0' : TensorTower.tr y.1 = 0 := hy0
  choose V hVmem hV1 hV2 hVy using fun s => TensorTower.exists_unitary_iterate_shift i j s
  have hmemI : ∀ s, (TensorTower.shift 2)^[s] y.1 ∈ TensorTower.interval 2 (i + s) (j + s) :=
    fun s => TensorTower.tl_le_interval _ _ (TensorTower.iterate_shift_mem_tl i j s hj')
  have htr : ∀ x : TensorTower.tlTop 2, (temperleyLieb 2).tr x = TensorTower.tr x.1 :=
    fun _ => rfl
  refine ⟨fun n => ⟨V (n * (j + 1)), TensorTower.tl_le_tlTop _ _ (hVmem _)⟩,
    fun n => (mem_core_iff (temperleyLieb 2) i _).2 ⟨_, hVmem (n * (j + 1))⟩,
    fun n => Subtype.ext (hV1 _), fun n m hnm => ?_⟩
  rw [htr]
  simp only [MulMemClass.coe_mul, StarMemClass.coe_star]
  rw [hVy _ y.1 hj', hVy _ y.1 hj']
  rcases Nat.lt_or_gt_of_ne hnm with h | h
  · have h1 : (n + 1) * (j + 1) ≤ m * (j + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1
    rw [TensorTower.tr_mul_of_mem_interval (by omega) (star_mem (hmemI _)) (hmemI _),
      TensorTower.tr_iterate_shift, hy0', mul_zero]
  · have h1 : (m + 1) * (j + 1) ≤ n * (j + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1
    rw [TensorTower.tr_mul_comm,
      TensorTower.tr_mul_of_mem_interval (by omega) (hmemI _) (star_mem (hmemI _)),
      TensorTower.tr_iterate_shift, hy0', zero_mul]

/-- **The Temperley-Lieb lattice of modulus `2`, of index `4`, is strongly amenable.** Its
principal graph is the half-line `A_∞`, of norm `2`, so it is amenable and of infinite depth,
and its trace is extremal on the cores. -/
theorem isStronglyAmenable_temperleyLieb_two : (temperleyLieb 2).IsStronglyAmenable :=
  ⟨temperleyLieb_two_isAmenable, temperleyLieb_two_isExtremalOn_core 0,
    temperleyLieb_two_isExtremalOn_core 1⟩

/-- Strong amenability does not need finite depth: the Temperley-Lieb lattice of modulus `2` is
strongly amenable and its principal graph is infinite. -/
theorem exists_isStronglyAmenable_not_hasFiniteDepth :
    (temperleyLieb 2).IsStronglyAmenable ∧ ¬ (temperleyLieb 2).HasFiniteDepth :=
  ⟨isStronglyAmenable_temperleyLieb_two, temperleyLieb_not_hasFiniteDepth 2 le_rfl⟩

/-! ### The torus λ-lattice -/

/-- **The torus λ-lattice, of index `4`, is strongly amenable.** Its principal graph has norm
`2`, so it is amenable, and its trace is extremal on the cores. -/
theorem isStronglyAmenable_torusLattice : torusLattice.IsStronglyAmenable :=
  ⟨torusLattice_isAmenable, torusLattice_isExtremalOn_core 0, torusLattice_isExtremalOn_core 1⟩

/-- The torus λ-lattice is strongly amenable, of modulus `2`, that is, of index `4`, and of
infinite depth, and its principal graph is the line infinite in both directions, the graph
`A_∞^{(1)}`: the vertices are the integers, the base vertex is `0`, and two integers are joined
by one edge when they differ by `1`. -/
theorem isStronglyAmenable_torusLattice_and_principalGraph :
    torusLattice.IsStronglyAmenable ∧ torusLattice.modulus = 2 ∧ ¬ torusLattice.HasFiniteDepth ∧
      torusLattice.principalGraph.Isomorphic
        ({ adj := fun v w => if v + 1 = w ∨ w + 1 = v then 1 else 0
           adj_comm := fun _ _ => if_congr or_comm rfl rfl
           base := 0 } : PointedGraph ℤ) :=
  ⟨isStronglyAmenable_torusLattice, torusLattice_modulus, torusLattice_not_hasFiniteDepth,
    torusLattice_principalGraph_isomorphic⟩

/-! ### Isomorphic λ-lattices -/

section Iso

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- An isomorphism of λ-lattices carries minimal projections of `A 0 k` to minimal projections. -/
theorem isMinimalProjection_map (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) {k : ℕ} {p : 𝔄}
    (hp : IsMinimalProjection (L.alg 0 k) p) : IsMinimalProjection (L'.alg 0 k) (φ p) := by
  obtain ⟨hpB, hpp, hp0, hmin⟩ := hp
  refine ⟨(h₁ 0 k p).1 hpB, ⟨?_, ?_⟩, fun h => hp0 ?_, fun y hy => ?_⟩
  · show φ p * φ p = φ p
    rw [← map_mul, hpp.isIdempotentElem.eq]
  · show star (φ p) = φ p
    rw [← map_star, hpp.isSelfAdjoint.star_eq]
  · have := congrArg φ.symm h
    rwa [φ.symm_apply_apply, map_zero] at this
  · obtain ⟨c, hc⟩ := hmin (φ.symm y) ((h₁ 0 k _).2 (by rw [φ.apply_symm_apply]; exact hy))
    refine ⟨c, ?_⟩
    have := congrArg φ hc
    rw [map_mul, map_mul, φ.apply_symm_apply, map_smul] at this
    exact this

/-- An isomorphism of λ-lattices carries the ideal generated by `e (k - 1)` into the ideal
generated by `e (k - 1)`. -/
theorem map_mem_basicIdeal (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (h₂ : ∀ j, φ (L.e j) = L'.e j) {k : ℕ}
    {a : 𝔄} (ha : a ∈ L.basicIdeal k) : φ a ∈ L'.basicIdeal k := by
  unfold basicIdeal at ha ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine Submodule.subset_span ⟨φ x, (h₁ 0 k x).1 hx, φ y, (h₁ 0 k y).1 hy, ?_⟩
    rw [map_mul, map_mul, h₂]
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- An isomorphism of λ-lattices keeps the equivalence of projections. -/
theorem projectionEquiv_map (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) {k : ℕ} {p q : 𝔄}
    (h : ProjectionEquiv (L.alg 0 k) p q) : ProjectionEquiv (L'.alg 0 k) (φ p) (φ q) := by
  obtain ⟨v, hv, h1, h2⟩ := h
  exact ⟨φ v, (h₁ 0 k v).1 hv, by rw [← map_star, ← map_mul, h1],
    by rw [← map_star, ← map_mul, h2]⟩

/-- An isomorphism of λ-lattices keeps the dimension of `p * A 0 k * q`. -/
theorem finrank_corner_map (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (k : ℕ) (p q : 𝔄) :
    Module.finrank ℂ (L'.corner k (φ p) (φ q)) = Module.finrank ℂ (L.corner k p q) := by
  have h : L'.corner k (φ p) (φ q) =
      (L.corner k p q).map (φ.toAlgEquiv.toLinearEquiv : 𝔄 →ₗ[ℂ] 𝔅) := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨p * (φ.symm b * q), ⟨φ.symm b, (h₁ 0 k _).2 (by rw [φ.apply_symm_apply]; exact hb),
        rfl⟩, ?_⟩
      show φ (p * (φ.symm b * q)) = φ p * (b * φ q)
      rw [map_mul, map_mul, φ.apply_symm_apply]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨φ a, (h₁ 0 k a).1 ha, ?_⟩
      show φ p * (φ a * φ q) = φ (p * (a * q))
      rw [map_mul, map_mul]
  rw [h]
  exact LinearEquiv.finrank_map_eq _ _

/-- **Isomorphic λ-lattices have isomorphic principal graphs.** -/
theorem principalGraph_isomorphic_of_isomorphic (h : L.Isomorphic L') :
    L.principalGraph.Isomorphic L'.principalGraph := by
  obtain ⟨φ, h₁, h₂, -⟩ := h
  have h₁' : ∀ i j y, y ∈ L'.alg i j ↔ φ.symm y ∈ L.alg i j := fun i j y => by
    rw [h₁ i j, φ.apply_symm_apply]
  have h₂' : ∀ j, φ.symm (L'.e j) = L.e j := fun j => by rw [← h₂ j, φ.symm_apply_apply]
  let f : ∀ k, {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k} →
      {p : 𝔅 // IsMinimalProjection (L'.alg 0 k) p ∧ p ∉ L'.basicIdeal k} := fun k p =>
    ⟨φ p.1, isMinimalProjection_map φ h₁ p.2.1, fun hmem => p.2.2 (by
      have := map_mem_basicIdeal φ.symm h₁' h₂' hmem
      rwa [φ.symm_apply_apply] at this)⟩
  let g : ∀ k, {p : 𝔅 // IsMinimalProjection (L'.alg 0 k) p ∧ p ∉ L'.basicIdeal k} →
      {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k} := fun k p =>
    ⟨φ.symm p.1, isMinimalProjection_map φ.symm h₁' p.2.1, fun hmem => p.2.2 (by
      have := map_mem_basicIdeal φ h₁ h₂ hmem
      rwa [φ.apply_symm_apply] at this)⟩
  let F : L.PrincipalVertex → L'.PrincipalVertex := fun v =>
    ⟨v.1, Quot.map (f v.1) (fun _ _ hab => projectionEquiv_map φ h₁ hab) v.2⟩
  let G : L'.PrincipalVertex → L.PrincipalVertex := fun v =>
    ⟨v.1, Quot.map (g v.1) (fun _ _ hab => projectionEquiv_map φ.symm h₁' hab) v.2⟩
  have hGF : ∀ v, G (F v) = v := by
    rintro ⟨k, q⟩
    induction q using Quot.ind with
    | _ a =>
      refine congrArg (Sigma.mk k) (congrArg (Quot.mk _) (Subtype.ext ?_))
      exact φ.symm_apply_apply a.1
  have hFG : ∀ v, F (G v) = v := by
    rintro ⟨k, q⟩
    induction q using Quot.ind with
    | _ a =>
      refine congrArg (Sigma.mk k) (congrArg (Quot.mk _) (Subtype.ext ?_))
      exact φ.apply_symm_apply a.1
  -- the chosen representative of the image is equivalent to the image of the representative
  have hout : ∀ v : L.PrincipalVertex,
      ProjectionEquiv (L'.alg 0 v.1) (φ v.2.out.1) (F v).2.out.1 := by
    rintro ⟨k, q⟩
    have hq : (F ⟨k, q⟩).2 = Quot.mk _ (f k q.out) := by
      show Quot.map (f k) (fun _ _ hab => projectionEquiv_map φ h₁ hab) q = _
      conv_lhs => rw [← Quot.out_eq q]
      rfl
    rw [hq]
    exact L'.projectionEquiv_out k (f k q.out)
  have hidem : ∀ v : L.PrincipalVertex, IsIdempotentElem (φ v.2.out.1) := fun v => by
    show φ v.2.out.1 * φ v.2.out.1 = φ v.2.out.1
    rw [← map_mul, v.2.out.2.1.2.1.isIdempotentElem.eq]
  have hidem' : ∀ v : L'.PrincipalVertex, IsIdempotentElem v.2.out.1 := fun v =>
    v.2.out.2.1.2.1.isIdempotentElem
  refine ⟨⟨F, G, hGF, hFG⟩, ?_, fun v w => ?_⟩
  · exact congrArg (Sigma.mk 0) (congrArg (Quot.mk _) (Subtype.ext (map_one φ)))
  · show (if w.1 = v.1 + 1 then Module.finrank ℂ (L'.corner w.1 (F v).2.out.1 (F w).2.out.1)
      else if v.1 = w.1 + 1 then Module.finrank ℂ (L'.corner v.1 (F w).2.out.1 (F v).2.out.1)
      else 0) =
      if w.1 = v.1 + 1 then Module.finrank ℂ (L.corner w.1 v.2.out.1 w.2.out.1)
      else if v.1 = w.1 + 1 then Module.finrank ℂ (L.corner v.1 w.2.out.1 v.2.out.1) else 0
    by_cases h1 : w.1 = v.1 + 1
    · rw [if_pos h1, if_pos h1, ← finrank_corner_map φ h₁]
      have hv := hout v
      have hle : L'.alg 0 v.1 ≤ L'.alg 0 w.1 := L'.alg_mono 0 v.1 0 w.1 le_rfl (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hv
      exact (finrank_corner_eq_of_projectionEquiv L' w.1 (hidem v) (hidem w) (hidem' (F v))
        (hidem' (F w)) ⟨u, hle hu, hu1, hu2⟩ (hout w)).symm
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : v.1 = w.1 + 1
      · rw [if_pos h2, if_pos h2, ← finrank_corner_map φ h₁]
        have hw := hout w
        have hle : L'.alg 0 w.1 ≤ L'.alg 0 v.1 := L'.alg_mono 0 w.1 0 v.1 le_rfl (by omega)
        obtain ⟨u, hu, hu1, hu2⟩ := hw
        exact (finrank_corner_eq_of_projectionEquiv L' v.1 (hidem w) (hidem v) (hidem' (F w))
          (hidem' (F v)) ⟨u, hle hu, hu1, hu2⟩ (hout v)).symm
      · rw [if_neg h2, if_neg h2]

/-- Isomorphic λ-lattices are amenable together. -/
theorem isAmenable_iff_of_isomorphic (h : L.Isomorphic L') : L.IsAmenable ↔ L'.IsAmenable := by
  unfold IsAmenable
  rw [(principalGraph_isomorphic_of_isomorphic h).graphNorm_eq, h.modulus_eq]

/-- An isomorphism of λ-lattices carries the core of index `i` onto the core of index `i`. -/
theorem mem_core_iff_map_mem_core (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (i : ℕ) (x : 𝔄) :
    x ∈ L.core i ↔ φ x ∈ L'.core i := by
  rw [mem_core_iff, mem_core_iff]
  exact exists_congr fun j => h₁ i j x

/-- If two λ-lattices are isomorphic and the trace of the second is extremal on its core of index
`i`, then so is the trace of the first. -/
theorem isExtremalOn_core_of_isomorphic (h : L.Isomorphic L') (i : ℕ)
    (hL' : L'.IsExtremalOn (L'.core i)) : L.IsExtremalOn (L.core i) := by
  obtain ⟨φ, h₁, -, h₃⟩ := h
  intro ψ hψ hd
  have hmem : ∀ y : L'.core i, φ.symm (y : 𝔅) ∈ L.core i := fun y =>
    (mem_core_iff_map_mem_core φ h₁ i _).2 (by rw [φ.apply_symm_apply]; exact y.2)
  let ψ' : L'.core i →ₗ[ℂ] ℂ :=
    { toFun := fun y => ψ ⟨φ.symm (y : 𝔅), hmem y⟩
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg ψ (Subtype.ext (map_add φ.symm (x : 𝔅) (y : 𝔅)))
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg ψ (Subtype.ext (map_smul φ.symm c (x : 𝔅))) }
  have hψ' : ∀ x y : L'.core i, ψ' (x * y) = ψ' (y * x) := by
    intro x y
    have := hψ ⟨φ.symm (x : 𝔅), hmem x⟩ ⟨φ.symm (y : 𝔅), hmem y⟩
    have e1 : (⟨φ.symm ((x * y : L'.core i) : 𝔅), hmem (x * y)⟩ : L.core i) =
        ⟨φ.symm (x : 𝔅), hmem x⟩ * ⟨φ.symm (y : 𝔅), hmem y⟩ :=
      Subtype.ext (map_mul φ.symm (x : 𝔅) (y : 𝔅))
    have e2 : (⟨φ.symm ((y * x : L'.core i) : 𝔅), hmem (y * x)⟩ : L.core i) =
        ⟨φ.symm (y : 𝔅), hmem y⟩ * ⟨φ.symm (x : 𝔅), hmem x⟩ :=
      Subtype.ext (map_mul φ.symm (y : 𝔅) (x : 𝔅))
    show ψ ⟨φ.symm ((x * y : L'.core i) : 𝔅), hmem (x * y)⟩ =
      ψ ⟨φ.symm ((y * x : L'.core i) : 𝔅), hmem (y * x)⟩
    rw [e1, e2]
    exact this
  have hd' : ∀ x : L'.core i, ∃ r ∈ Set.Icc (0 : ℝ) (L'.tr (star x * x : 𝔅)).re,
      ψ' (star x * x) = r := by
    intro x
    obtain ⟨r, hr, hrx⟩ := hd ⟨φ.symm (x : 𝔅), hmem x⟩
    have e1 : (⟨φ.symm ((star x * x : L'.core i) : 𝔅), hmem (star x * x)⟩ : L.core i) =
        star (⟨φ.symm (x : 𝔅), hmem x⟩ : L.core i) * ⟨φ.symm (x : 𝔅), hmem x⟩ :=
      Subtype.ext (by
        show φ.symm (star (x : 𝔅) * (x : 𝔅)) = star (φ.symm (x : 𝔅)) * φ.symm (x : 𝔅)
        rw [map_mul, map_star])
    have e2 : L.tr (star (φ.symm (x : 𝔅)) * φ.symm (x : 𝔅)) = L'.tr (star (x : 𝔅) * (x : 𝔅)) := by
      rw [← h₃, map_mul, map_star, φ.apply_symm_apply]
    refine ⟨r, ?_, ?_⟩
    · have hr' : r ∈ Set.Icc (0 : ℝ) (L.tr (star (φ.symm (x : 𝔅)) * φ.symm (x : 𝔅))).re := hr
      rw [e2] at hr'
      exact hr'
    · show ψ ⟨φ.symm ((star x * x : L'.core i) : 𝔅), hmem (star x * x)⟩ = r
      rw [e1]
      exact hrx
  obtain ⟨c, hc⟩ := hL' ψ' hψ' hd'
  refine ⟨c, fun x => ?_⟩
  have h1 := hc ⟨φ x, (mem_core_iff_map_mem_core φ h₁ i _).1 x.2⟩
  have h2 : ψ' ⟨φ x, (mem_core_iff_map_mem_core φ h₁ i _).1 x.2⟩ = ψ x :=
    congrArg ψ (Subtype.ext (φ.symm_apply_apply (x : 𝔄)))
  rw [h2] at h1
  rw [h1]
  show c * L'.tr (φ (x : 𝔄)) = c * L.tr (x : 𝔄)
  rw [h₃]

/-- **Isomorphic λ-lattices are strongly amenable together.** -/
theorem isStronglyAmenable_iff_of_isomorphic (h : L.Isomorphic L') :
    L.IsStronglyAmenable ↔ L'.IsStronglyAmenable :=
  ⟨fun ⟨ha, h0, h1⟩ => ⟨(isAmenable_iff_of_isomorphic h).1 ha,
      isExtremalOn_core_of_isomorphic h.symm 0 h0, isExtremalOn_core_of_isomorphic h.symm 1 h1⟩,
    fun ⟨ha, h0, h1⟩ => ⟨(isAmenable_iff_of_isomorphic h).2 ha,
      isExtremalOn_core_of_isomorphic h 0 h0, isExtremalOn_core_of_isomorphic h 1 h1⟩⟩

end Iso

end StronglyAmenableSanity

end LambdaLattice
