/-
The invariants of two copies of sl_N and the vectors of dual highest weights.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.PairRepresentation

/-!
# Invariants of two copies of `sl_N`

For a finite-dimensional representation of `sl_N × sl_N` the vectors killed by the diagonal have
the dimension of the sum, over the dominant weights `μ`, of the spaces of vectors of highest
weight `(μ, μ*)`: both counts are additive, and on a simple representation both are one if the
weight of the second copy is dual to that of the first, the representation being the
endomorphisms of the first, and zero otherwise.  This is the algebra of the factorisation of
conformal blocks at a node.

## Main definitions

* `LieAlgebra.SpecialLinear.diagInvariants`: the vectors killed by the diagonal.
* `LieAlgebra.SpecialLinear.dualPairSpace`: the highest vectors of a weight and its dual.

## Main results

* `LieAlgebra.SpecialLinear.exists_diagInvariants_equiv_pi`.
* `LieAlgebra.SpecialLinear.pow_succ_slot_eq_zero`: the relations of an integrable module on them.
-/

noncomputable section

open Function Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The restriction of a representation to a stable subspace. -/
def LieHom.restrictEnd {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V]
    [Module R V] (A : L →ₗ⁅R⁆ Module.End R V) {S : Submodule R V}
    (hS : ∀ x, ∀ w ∈ S, A x w ∈ S) : L →ₗ⁅R⁆ Module.End R S where
  toFun x := (A x).restrict (hS x)
  map_add' x y := LinearMap.ext fun w => Subtype.ext (by simp)
  map_smul' c x := LinearMap.ext fun w => Subtype.ext (by simp)
  map_lie' {x y} := LinearMap.ext fun w => Subtype.ext (by
    simp [LieRing.of_associative_ring_bracket])

/-- The representation on the endomorphisms by two copies of a Lie algebra. -/
def LieHom.onEnd {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V]
    [Module R V] (ρ : L →ₗ⁅R⁆ Module.End R V) : L × L →ₗ⁅R⁆ Module.End R (Module.End R V) where
  toLinearMap := (LinearMap.mul R (Module.End R V) ∘ₗ ρ.toLinearMap).coprod
    (-((LinearMap.mul R (Module.End R V)).flip ∘ₗ ρ.toLinearMap))
  map_lie' {x y} := LinearMap.ext fun T => by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.Prod.bracket_apply,
      LieRing.of_associative_ring_bracket, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.flip_apply, LinearMap.mul_apply', LieHom.coe_toLinearMap,
      LieHom.map_lie]
    noncomm_ring

/-- The action on the endomorphisms. -/
theorem LieHom.onEnd_apply {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] (ρ : L →ₗ⁅R⁆ Module.End R V) (x : L × L) (T : Module.End R V) :
    ρ.onEnd x T = ρ x.1 * T - T * ρ x.2 := (sub_eq_add_neg _ _).symm

namespace LieAlgebra.SpecialLinear

open AffineLaurent

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (A : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- The vectors killed by the diagonal. -/
def diagInvariants : Submodule ℂ W :=
  ⨅ x, LinearMap.ker (A (x, x))

/-- The vectors of highest weight `a` for the first copy and of the dual weight for the second. -/
def dualPairSpace (a : Fin (n + 1) → ℕ) : Submodule ℂ W :=
  raised A ⊓ ⨅ i : Fin (n + 1),
    (A (singleSubSingle i.castSucc i.succ (1 : ℂ), 0)).eigenspace (a i : ℂ) ⊓
      (A (0, singleSubSingle i.castSucc i.succ (1 : ℂ))).eigenspace (a i.rev : ℂ)

/-- The reversal of the indices. -/
def revConj : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ sl (Fin (n + 2)) ℂ where
  toFun X := ⟨X.1.submatrix Fin.rev Fin.rev, by
    show (X.1.submatrix Fin.rev Fin.rev).trace = 0
    exact (Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl).trans X.2⟩
  map_add' X Y := rfl
  map_smul' c X := rfl
  map_lie' {X Y} := Subtype.ext (by
    show (⁅X.1, Y.1⁆).submatrix Fin.rev Fin.rev =
      ⁅X.1.submatrix Fin.rev Fin.rev, Y.1.submatrix Fin.rev Fin.rev⁆
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
      Matrix.submatrix_mul X.1 Y.1 Fin.rev Fin.rev Fin.rev Fin.rev_bijective,
      Matrix.submatrix_mul Y.1 X.1 Fin.rev Fin.rev Fin.rev Fin.rev_bijective])

/-- The reversal, spelled out. -/
@[simp]
theorem revConj_apply (X : sl (Fin (n + 2)) ℂ) :
    (revConj X).1 = X.1.submatrix Fin.rev Fin.rev := rfl

/-- The reversal is an involution. -/
theorem revConj_revConj (X : sl (Fin (n + 2)) ℂ) : revConj (revConj X) = X := by
  ext i j
  simp

/-- The reversal of a root matrix. -/
theorem revConj_single {a b : Fin (n + 2)} (h : a ≠ b) :
    revConj (single a b h (1 : ℂ)) = single a.rev b.rev (Fin.rev_injective.ne h) (1 : ℂ) := by
  ext i j
  simp [Matrix.single_apply, Fin.rev_eq_iff]

/-- The reversal of a coroot. -/
theorem revConj_coroot (i : Fin (n + 1)) :
    revConj (singleSubSingle i.castSucc i.succ (1 : ℂ)) =
      -singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ) := by
  ext k l
  have h1 : ∀ k, i.castSucc = Fin.rev k ↔ i.rev.succ = k := fun k => by
    rw [← Fin.rev_castSucc, Fin.rev_eq_iff]
  have h2 : ∀ k, i.succ = Fin.rev k ↔ i.rev.castSucc = k := fun k => by
    rw [← Fin.rev_succ, Fin.rev_eq_iff]
  simp [Matrix.single_apply, h1, h2]

/-- A weight with given values on the coroots: it is dominant and gives the diagonal eigenvalues
of every vector with these coroot eigenvalues. -/
theorem exists_weight_of_coroot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (a : Fin (n + 1) → ℕ) {v : V}
    (hv : ∀ i : Fin (n + 1), R (singleSubSingle i.castSucc i.succ (1 : ℂ)) v = (a i : ℂ) • v) :
    ∃ l : Fin (n + 2) → ℂ, (∀ i : Fin (n + 1), l i.castSucc - l i.succ = a i) ∧
      (∀ i j : Fin (n + 2), (j : ℕ) = i + 1 → ∃ m : ℕ, l i - l j = m) ∧
      ∀ X ∈ diagonalPart (n + 2), R X v = (∑ k, l k * X.1 k k) • v := by
  let l : Fin (n + 2) → ℂ := fun i => ∑ j : Fin (n + 1), if (i : ℕ) ≤ j then (a j : ℂ) else 0
  have hl : ∀ i : Fin (n + 1), l i.castSucc - l i.succ = a i := fun i => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
    · simp
    · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases Nat.lt_or_gt_of_ne this with h | h
      · rw [if_neg (by omega), if_neg (by omega), sub_zero]
      · rw [if_pos (by omega), if_pos (by omega), sub_self]
  refine ⟨l, hl, fun i j hij => ⟨a ⟨i, by omega⟩, ?_⟩, ?_⟩
  · have h := hl ⟨i, by omega⟩
    rwa [show (⟨i, by omega⟩ : Fin (n + 1)).castSucc = i from rfl,
      show (⟨i, by omega⟩ : Fin (n + 1)).succ = j from Fin.ext hij.symm] at h
  · have hle : diagonalPart (n + 2) ≤ LinearMap.eqLocus ((LinearMap.applyₗ v).comp R.toLinearMap)
        ((diagonalForm l).smulRight v) :=
      diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
        show R _ v = diagonalForm l _ • v
        rw [hv, diagonalForm_singleSubSingle, hl]))
    exact fun X hX => hle hX

variable {A}

/-- The vectors killed by the diagonal, spelled out. -/
theorem mem_diagInvariants {w : W} : w ∈ diagInvariants A ↔ ∀ x, A (x, x) w = 0 := by
  simp [diagInvariants]

/-- The highest vectors of dual weights, spelled out. -/
theorem mem_dualPairSpace {a : Fin (n + 1) → ℕ} {w : W} :
    w ∈ dualPairSpace A a ↔ w ∈ raised A ∧
      IsPairWeight A (fun i => (a i : ℂ)) (fun i => (a i.rev : ℂ)) w := by
  simp [dualPairSpace, IsPairWeight]

/-- Non-zero vectors have at most one weight. -/
theorem IsPairWeight.unique {a b a' b' : Fin (n + 1) → ℕ} {w : W} (hw0 : w ≠ 0)
    (h : IsPairWeight A (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) w)
    (h' : IsPairWeight A (fun i => (a' i : ℂ)) (fun i => (b' i : ℂ)) w) : a = a' ∧ b = b' :=
  ⟨funext fun i => Nat.cast_injective (smul_left_injective ℂ hw0 ((h i).1.symm.trans (h' i).1)),
    funext fun i => Nat.cast_injective (smul_left_injective ℂ hw0 ((h i).2.symm.trans (h' i).2))⟩

variable [FiniteDimensional ℂ W]

/-- **The relations of an integrable module**: at a highest weight vector of weight `a` the power
`a i + 1` of a simple lowering matrix of the first copy vanishes. -/
theorem pow_succ_slot_eq_zero {a : Fin (n + 1) → ℕ} {w : W} (hw : w ∈ dualPairSpace A a)
    (i : Fin (n + 1)) :
    (A (single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ), 0) ^ (a i + 1)) w = 0 := by
  classical
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [map_zero]
  obtain ⟨hr, hwt⟩ := mem_dualPairSpace.1 hw
  let e : sl (Fin (n + 2)) ℂ := single i.castSucc i.succ Fin.castSucc_lt_succ.ne (1 : ℂ)
  let f : sl (Fin (n + 2)) ℂ := single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ)
  have hef : ⁅e, f⁆ = singleSubSingle i.castSucc i.succ (1 : ℂ) := by
    ext1
    simp [e, f, LieRing.of_associative_ring_bracket]
  have hh : ⁅⁅e, f⁆, f⁆ = -((2 : ℂ) • f) := by
    rw [hef, lie_single_of_mem_diagonalPart (singleSubSingle_mem_diagonalPart _ _)]
    simp [f, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
    norm_num
  set s := A.comp (LieHom.inl ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ))
  have he : s e w = 0 :=
    (mem_raised.1 hr i.castSucc i.succ Fin.castSucc_lt_succ.ne Fin.castSucc_lt_succ).1
  have hv : s ⁅e, f⁆ w = (a i : ℂ) • w := by rw [hef]; exact (hwt i).1
  have hnil : ∃ j, (s f ^ j) w = 0 :=
    (exists_pow_slot_eq_zero (A := A) _ _ Fin.castSucc_lt_succ.ne').1.imp fun m hm => by
      show (A (f, 0) ^ m) w = 0
      rw [hm, LinearMap.zero_apply]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hnil) fun h => hw0 <| by
    simpa [h] using Nat.find_spec hnil
  have h := lower_apply_pow_succ s hh he hv j
  rw [show (s f ^ (j + 1)) w = 0 by simpa [hj] using Nat.find_spec hnil, map_zero, eq_comm,
    smul_eq_zero, mul_eq_zero, sub_eq_zero] at h
  have hja : (a i : ℂ) = j :=
    (h.resolve_right (Nat.find_min hnil (by omega))).resolve_left (Nat.cast_add_one_ne_zero j)
  rw [Nat.cast_injective hja]
  have := Nat.find_spec hnil
  rwa [hj] at this

section Simple

variable (hsimple : ∀ U : Submodule ℂ W, (∀ z, ∀ w ∈ U, A z w ∈ U) → U = ⊥ ∨ U = ⊤)

variable (A) in
/-- The degree element of the first copy. -/
def firstDegree : Module.End ℂ W := A (weightCoroot (n + 2), 0)

omit [FiniteDimensional ℂ W] in
/-- The shifts of the degree element of the first copy. -/
theorem firstDegree_apply_single {a b : Fin (n + 2)} (h : a ≠ b) (μ : ℂ) {w : W}
    (hw : w ∈ (firstDegree A).eigenspace μ) :
    A (single a b h (1 : ℂ), 0) w ∈ (firstDegree A).eigenspace (μ + (((b : ℤ) - a : ℤ) : ℂ)) ∧
      A (0, single a b h (1 : ℂ)) w ∈ (firstDegree A).eigenspace μ := by
  have hX : ∀ i j : Fin (n + 2), (j : ℤ) - i ≠ (b : ℤ) - a → (single a b h (1 : ℂ)).1 i j = 0 :=
    fun i j hij => by
      rw [val_single, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  rw [Module.End.mem_eigenspace_iff] at hw
  simp only [Module.End.mem_eigenspace_iff]
  constructor
  · have hr := rep_lie_apply A (weightCoroot (n + 2), 0) (single a b h (1 : ℂ), 0) w
    rw [show ⁅((weightCoroot (n + 2), 0) : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ),
      (single a b h (1 : ℂ), 0)⁆ = (((b : ℤ) - a : ℤ) : ℂ) •
        ((single a b h (1 : ℂ), 0) : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) by
        simp [LieAlgebra.Prod.bracket_apply, weightCoroot_lie hX], map_smul, LinearMap.smul_apply,
      eq_sub_iff_add_eq] at hr
    rw [firstDegree] at hw ⊢
    rw [← hr, hw, map_smul, ← add_smul, add_comm]
  · rw [firstDegree] at hw ⊢
    rw [pair_apply_comm, hw, map_smul]

omit [FiniteDimensional ℂ W] in
/-- Diagonal matrices keep the degree of the first copy. -/
theorem firstDegree_apply_diagonal {x y : sl (Fin (n + 2)) ℂ} (hx : x ∈ diagonalPart (n + 2))
    (hy : y ∈ diagonalPart (n + 2)) (μ : ℂ) {w : W} (hw : w ∈ (firstDegree A).eigenspace μ) :
    A (x, y) w ∈ (firstDegree A).eigenspace μ := by
  have hc : Commute (firstDegree A) (A (x, y)) :=
    commute_diagonal weightCoroot_mem_diagonalPart (zero_mem _) hx hy
  rw [Module.End.mem_eigenspace_iff] at hw ⊢
  rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hw, map_smul]

include hsimple in
omit [FiniteDimensional ℂ W] in
/-- In a simple representation the degree of the first copy is diagonalisable as soon as it has
an eigenvector. -/
theorem iSup_eigenspace_firstDegree {μ : ℂ} {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hμ : w₀ ∈ (firstDegree A).eigenspace μ) : ⨆ ν, (firstDegree A).eigenspace ν = ⊤ := by
  set E := ⨆ ν, (firstDegree A).eigenspace ν
  refine (hsimple E fun z w hw => ?_).resolve_left fun h => hw₀
    ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_iSup_of_mem μ hμ))
  suffices h : E ≤ E.comap (A z) from h hw
  refine iSup_le fun ν u hu => ?_
  suffices h : E.comap ((LinearMap.applyₗ u).comp A.toLinearMap) = ⊤ from
    h.ge (Submodule.mem_top (x := z))
  exact eq_top_of_slots_mem
    (fun a b h => ⟨Submodule.mem_iSup_of_mem _ (firstDegree_apply_single h ν hu).1,
      Submodule.mem_iSup_of_mem _ (firstDegree_apply_single h ν hu).2⟩)
    fun i => ⟨Submodule.mem_iSup_of_mem ν
        (firstDegree_apply_diagonal (singleSubSingle_mem_diagonalPart _ _) (zero_mem _) ν hu),
      Submodule.mem_iSup_of_mem ν
        (firstDegree_apply_diagonal (zero_mem _) (singleSubSingle_mem_diagonalPart _ _) ν hu)⟩

omit [FiniteDimensional ℂ W] in
/-- The component of largest degree of an invariant vector is killed by the upper root matrices of
the first copy, the lower ones of the second, and the diagonal coroots. -/
theorem exists_top_component (htop : ⨆ ν, (firstDegree A).eigenspace ν = ⊤) {ω : W}
    (hω : ω ∈ diagInvariants A) (hω0 : ω ≠ 0) :
    ∃ (t : ℂ) (u : W), u ≠ 0 ∧ u ∈ (firstDegree A).eigenspace t ∧
      ω - u ∈ ⨆ (ν : ℂ) (_ : ν ≠ t), (firstDegree A).eigenspace ν ∧
      (∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
        A (single a b h (1 : ℂ), 0) u = 0 ∧
          A (0, single b a h.symm (1 : ℂ)) u = 0) ∧
      ∀ i : Fin (n + 1), A (singleSubSingle i.castSucc i.succ (1 : ℂ),
        singleSubSingle i.castSucc i.succ (1 : ℂ)) u = 0 := by
  classical
  obtain ⟨f, hf, hfs⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ ω).1 (htop ▸ Submodule.mem_top)
  have hne : f.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hω0 (by simpa using hfs.symm)
  obtain ⟨t, ht, hmax⟩ := f.support.exists_max_image Complex.re hne
  set D := firstDegree A
  -- the rest, of smaller real part
  let L : Submodule ℂ W := ⨆ (ν : ℂ) (_ : ν ≠ t ∧ ν.re ≤ t.re), D.eigenspace ν
  set y := ∑ ν ∈ f.support.erase t, f ν
  have hy : y ∈ L := sum_mem fun ν hν => Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem
    ⟨(Finset.mem_erase.1 hν).1, hmax ν (Finset.mem_erase.1 hν).2⟩ (hf ν))
  have hsplit : ω = f t + y := by
    rw [Finset.add_sum_erase _ _ ht]
    exact hfs.symm
  have hzero : ∀ (s : ℂ) {p q : W}, p ∈ D.eigenspace s →
      q ∈ ⨆ (ν : ℂ) (_ : ν ≠ s), D.eigenspace ν → p + q = 0 → p = 0 := fun s p q hp hq h =>
    Submodule.disjoint_def.1 (D.eigenspaces_iSupIndep s) p hp
      (eq_neg_of_add_eq_zero_left h ▸ neg_mem hq)
  have hmap : ∀ {Z : Module.End ℂ W} {s δ : ℂ},
      (∀ ν, ∀ w ∈ D.eigenspace ν, Z w ∈ D.eigenspace (ν + δ)) →
      (∀ ν : ℂ, ν ≠ t → ν.re ≤ t.re → ν + δ ≠ s) →
      Z y ∈ ⨆ (ν : ℂ) (_ : ν ≠ s), D.eigenspace ν := fun {Z s δ} hZ hs =>
    (iSup₂_le fun ν hν w hw => Submodule.mem_iSup_of_mem (ν + δ)
      (Submodule.mem_iSup_of_mem (hs ν hν.1 hν.2) (hZ ν w hw)) :
      L ≤ (⨆ (ν : ℂ) (_ : ν ≠ s), D.eigenspace ν).comap Z) hy
  have hto : ∀ {s r : ℂ} {w : W}, w ∈ D.eigenspace r → r ≠ s →
      w ∈ ⨆ (ν : ℂ) (_ : ν ≠ s), D.eigenspace ν := fun hw hr =>
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hr hw)
  have hinv : ∀ x, A (x, 0) (f t) + A (0, x) (f t) + (A (x, 0) y + A (0, x) y) = 0 := fun x => by
    have h := mem_diagInvariants.1 hω x
    rw [show ((x, x) : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) = (x, 0) + (0, x) by simp, map_add,
      LinearMap.add_apply, hsplit, map_add, map_add] at h
    linear_combination (norm := abel) h
  refine ⟨t, f t, Finsupp.mem_support_iff.1 ht, hf t, ?_, fun a b h hab => ⟨?_, ?_⟩, fun i => ?_⟩
  · rw [hsplit, add_sub_cancel_left]
    exact (iSup₂_le fun ν hν => le_iSup₂ (f := fun (ν : ℂ) (_ : ν ≠ t) => D.eigenspace ν) ν hν.1 :
      L ≤ ⨆ (ν : ℂ) (_ : ν ≠ t), D.eigenspace ν) hy
  · -- the first copy raises the largest degree
    set δ : ℂ := (((b : ℤ) - a : ℤ) : ℂ)
    have hδ : 0 < δ.re := by
      have := Fin.lt_def.1 hab
      rw [Complex.intCast_re]
      exact_mod_cast sub_pos.2 (show (a : ℤ) < b by omega)
    refine hzero (t + δ) (q := A (0, single a b h 1) (f t) +
        (A (single a b h 1, 0) y + A (0, single a b h 1) y))
      (firstDegree_apply_single h t (hf t)).1 (add_mem ?_ (add_mem ?_ ?_))
      (by rw [← add_assoc]; exact hinv _)
    · exact hto (firstDegree_apply_single h t (hf t)).2 fun h0 => by
        rw [left_eq_add] at h0
        simp [h0] at hδ
    · exact hmap (fun ν w hw => (firstDegree_apply_single h ν hw).1) fun ν hν _ h0 =>
        hν (add_right_cancel h0)
    · exact hmap (δ := 0) (fun ν w hw => by
        rw [add_zero]; exact (firstDegree_apply_single h ν hw).2) fun ν _ hν h0 => by
        rw [add_zero] at h0
        rw [h0, Complex.add_re] at hν
        linarith
  · -- and nothing is lowered to it
    set δ : ℂ := (((a : ℤ) - b : ℤ) : ℂ)
    have hδ : δ.re < 0 := by
      have := Fin.lt_def.1 hab
      rw [Complex.intCast_re]
      exact_mod_cast sub_neg.2 (show (a : ℤ) < b by omega)
    refine hzero t (q := A (single b a h.symm 1, 0) (f t) +
        (A (single b a h.symm 1, 0) y + A (0, single b a h.symm 1) y))
      (firstDegree_apply_single h.symm t (hf t)).2 (add_mem ?_ (add_mem ?_ ?_))
      (by rw [← add_assoc, add_comm (A (0, single b a h.symm 1) (f t))]; exact hinv _)
    · exact hto (firstDegree_apply_single h.symm t (hf t)).1 fun h0 => by
        rw [add_eq_left] at h0
        simp [δ, h0] at hδ
    · exact hmap (fun ν w hw => (firstDegree_apply_single h.symm ν hw).1) fun ν _ hν h0 => by
        have h1 := congrArg Complex.re h0
        rw [Complex.add_re] at h1
        linarith
    · exact hmap (δ := 0) (fun ν w hw => by
        rw [add_zero]; exact (firstDegree_apply_single h.symm ν hw).2) fun ν hν _ h0 => by
        rw [add_zero] at h0
        exact hν h0
  · have hc := singleSubSingle_mem_diagonalPart i.castSucc i.succ
    refine hzero t (firstDegree_apply_diagonal hc hc t (hf t))
      (hmap (δ := 0) (fun ν w hw => by rw [add_zero]; exact firstDegree_apply_diagonal hc hc ν hw)
        fun ν hν _ h0 => hν (by rwa [add_zero] at h0)) ?_
    rw [← map_add, ← hsplit]
    exact mem_diagInvariants.1 hω _

include hsimple

/-- In a simple representation with a non-zero invariant the invariants form a line and the
raised vectors have dual weights. -/
theorem invariants_of_simple {v : W} (hv : v ≠ 0) (hr : v ∈ raised A) {c d : Fin (n + 1) → ℕ}
    (hw : IsPairWeight A (fun i => (c i : ℂ)) (fun i => (d i : ℂ)) v)
    (hne : diagInvariants A ≠ ⊥) :
    d = (fun i => c i.rev) ∧ Module.finrank ℂ (diagInvariants A) = 1 := by
  classical
  let A' := A.comp (LieHom.prodMap (LieHom.id : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ _) revConj)
  have hA' : ∀ x y, A' (x, y) = A (x, revConj y) := fun x y => rfl
  have hsimple' : ∀ U : Submodule ℂ W, (∀ z, ∀ w ∈ U, A' z w ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun U hU => hsimple U fun z w hw => by
      have h := hU (z.1, revConj z.2) w hw
      rwa [hA', revConj_revConj] at h
  obtain ⟨⟨r, hr1⟩, -⟩ := hw.exists_eigenvalue (weightCoroot_mem_diagonalPart (N := n + 2))
  have htop := iSup_eigenspace_firstDegree hsimple hv (Module.End.mem_eigenspace_iff.2 hr1)
  have hWne : (⊤ : Submodule ℂ W) ≠ ⊥ := fun h =>
    hv ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_top))
  obtain ⟨u, -, hu0, hur, c', e, hu⟩ := exists_raised_weight (A := A') hWne
    (fun a b h _ w _ => ⟨trivial, trivial⟩) fun x _ y _ w _ => trivial
  have hline := raised_eq_span hsimple' hu0 hur hu
  obtain ⟨⟨δ₁, hδ₁⟩, -⟩ := hu.exists_eigenvalue (weightCoroot_mem_diagonalPart (N := n + 2))
  rw [hA', map_zero] at hδ₁
  -- the largest component of an invariant vector is a multiple of `u`
  have hcomp : ∀ ω ∈ diagInvariants A, ω ≠ 0 → ∃ x : ℂ, x ≠ 0 ∧
      ω - x • u ∈ ⨆ (ν : ℂ) (_ : ν ≠ δ₁), (firstDegree A).eigenspace ν ∧
      ∀ i : Fin (n + 1), A (singleSubSingle i.castSucc i.succ (1 : ℂ),
        singleSubSingle i.castSucc i.succ (1 : ℂ)) u = 0 := by
    intro ω hω hω0
    obtain ⟨t, z, hz0, hzt, hrest, hkill, hdiag⟩ := exists_top_component htop hω hω0
    have hzr : z ∈ raised A' := mem_raised.2 fun a b h hab => by
      rw [hA', hA', map_zero, revConj_single h]
      exact ⟨(hkill a b h hab).1,
        (hkill b.rev a.rev (Fin.rev_injective.ne h.symm) (Fin.rev_lt_rev.2 hab)).2⟩
    rw [hline] at hzr
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hzr
    have hx := left_ne_zero_of_smul hz0
    obtain rfl : t = δ₁ := by
      rw [Module.End.mem_eigenspace_iff, firstDegree, map_smul, hδ₁, smul_comm] at hzt
      exact smul_left_injective ℂ hz0 hzt.symm
    exact ⟨x, hx, hrest, fun i =>
      (smul_eq_zero.1 ((map_smul _ x u).symm.trans (hdiag i))).resolve_left hx⟩
  obtain ⟨ω₀, hω₀, hω₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x₀, -, -, hdiag⟩ := hcomp ω₀ hω₀ hω₀0
  have hu1 : ∀ i : Fin (n + 1),
      A (singleSubSingle i.castSucc i.succ (1 : ℂ), 0) u = (c' i : ℂ) • u := fun i => by
    have h := (hu i).1
    rwa [hA', map_zero] at h
  refine ⟨?_, ?_⟩
  · -- the lowest vector of the second copy below `u` is raised
    let U : Submodule ℂ W :=
      (⨅ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2},
        LinearMap.ker (A (single p.1.1 p.1.2 p.2.ne (1 : ℂ), 0))) ⊓
      ⨅ i : Fin (n + 1),
        (A (singleSubSingle i.castSucc i.succ (1 : ℂ), 0)).eigenspace (c' i : ℂ)
    have hU : ∀ y, ∀ w ∈ U, A (0, y) w ∈ U := fun y w hw => by
      simp only [U, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        Module.End.mem_eigenspace_iff] at hw ⊢
      exact ⟨fun p => by rw [pair_apply_comm, hw.1 p, map_zero],
        fun i => by rw [pair_apply_comm, hw.2 i, map_smul]⟩
    let R := ((A.comp (LieHom.inr ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ))).comp
      revConj).restrictEnd (S := U) fun y w hw => hU _ w hw
    have hR : ∀ y (w : U), (R y w : W) = A (0, revConj y) w := fun y w => rfl
    have huU : u ∈ U := by
      simp only [U, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        Module.End.mem_eigenspace_iff]
      exact ⟨fun p => by
        have h := (mem_raised.1 hur _ _ p.2.ne p.2).1
        rwa [hA', map_zero] at h, hu1⟩
    have hRu : ∀ i : Fin (n + 1), R (singleSubSingle i.castSucc i.succ (1 : ℂ)) ⟨u, huU⟩ =
        ((fun j => c' j.rev) i : ℂ) • (⟨u, huU⟩ : U) := fun i => Subtype.ext (by
      rw [hR, revConj_coroot, Submodule.coe_smul]
      have h := hdiag i.rev
      rw [show ((singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ),
          singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ)) :
          sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) =
          (singleSubSingle i.rev.castSucc i.rev.succ 1, 0) +
          (0, singleSubSingle i.rev.castSucc i.rev.succ 1) by simp, map_add, LinearMap.add_apply,
        hu1] at h
      rw [show ((0, -singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ)) :
          sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) =
          -(0, singleSubSingle i.rev.castSucc i.rev.succ 1) by simp, map_neg,
        LinearMap.neg_apply, eq_neg_of_add_eq_zero_right h, neg_neg])
    obtain ⟨l, hl, hdom, hwt⟩ := exists_weight_of_coroot R (fun j => c' j.rev) hRu
    obtain ⟨w, hw0, hlow, hwtw⟩ := exists_lowestWeight R (fun a b h z => by
      obtain ⟨m, hm⟩ := (exists_pow_slot_eq_zero (A := A) a.rev b.rev (Fin.rev_injective.ne h)).2
      have key : ∀ k, (((R (single a b h (1 : ℂ))) ^ k) z : W) =
          (A (0, single a.rev b.rev (Fin.rev_injective.ne h) (1 : ℂ)) ^ k) (z : W) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hR, ih,
            revConj_single h]
      exact ⟨m, Subtype.ext (by rw [key, hm, LinearMap.zero_apply, Submodule.coe_zero])⟩) l hdom (v := ⟨u, huU⟩) (fun h => hu0 (congrArg Subtype.val h))
      (fun a b h hab => Subtype.ext ((hR _ _).trans (by
        have h' := (mem_raised.1 hur a b h hab).2
        rwa [hA'] at h'))) hwt
    have hwU := w.2
    simp only [U, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      Module.End.mem_eigenspace_iff] at hwU
    have hwr : (w : W) ∈ raised A := mem_raised.2 fun a b h hab => ⟨hwU.1 ⟨(a, b), hab⟩, by
      have := congrArg Subtype.val
        (hlow a.rev b.rev (Fin.rev_injective.ne h) (Fin.rev_lt_rev.2 hab))
      rw [hR, revConj_single, Submodule.coe_zero] at this
      simpa only [Fin.rev_rev] using this⟩
    have hwp : IsPairWeight A (fun i => (c' i : ℂ)) (fun i => ((fun j => c' j.rev) i : ℂ)) w :=
      fun i => ⟨hwU.2 i, by
        have h := congrArg Subtype.val
          (hwtw (-singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ))
            (neg_mem (singleSubSingle_mem_diagonalPart _ _)))
        rw [hR, Submodule.coe_smul, map_neg, revConj_coroot, Fin.rev_rev, neg_neg] at h
        rw [h]
        congr 1
        rw [show (∑ k, l k.rev * (-singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ)).1 k k) =
          diagonalForm (fun k => l k.rev) (-singleSubSingle i.rev.castSucc i.rev.succ (1 : ℂ))
            from rfl, map_neg,
          diagonalForm_singleSubSingle, neg_sub, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, hl]⟩
    rw [raised_eq_span hsimple hv hr hw] at hwr
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 hwr
    have hw0' : (w : W) ≠ 0 := fun h => hw0 (Subtype.ext h)
    obtain ⟨h1, h2⟩ := IsPairWeight.unique hw0'
      (fun i => ⟨by rw [← hx, map_smul, (hw i).1, smul_comm],
        by rw [← hx, map_smul, (hw i).2, smul_comm]⟩)
      hwp
    rw [h2, h1]
  · refine le_antisymm ?_ (Submodule.one_le_finrank_iff.2 hne)
    set L := ⨆ (ν : ℂ) (_ : ν ≠ δ₁), (firstDegree A).eigenspace ν
    let f : diagInvariants A →ₗ[ℂ] W ⧸ L := L.mkQ ∘ₗ (diagInvariants A).subtype
    have hrange : LinearMap.range f ≤ Submodule.span ℂ {L.mkQ u} := by
      rintro _ ⟨ω, rfl⟩
      rcases eq_or_ne (ω : W) 0 with h | h
      · simp [f, h]
      · obtain ⟨x, -, hxL, -⟩ := hcomp ω ω.2 h
        refine Submodule.mem_span_singleton.2 ⟨x, ?_⟩
        rw [← map_smul]
        exact ((Submodule.Quotient.eq L).2 hxL).symm
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro ω hω
      by_contra h
      have h' : (ω : W) ≠ 0 := fun h0 => h (Subtype.ext h0)
      obtain ⟨x, hx, hxL, -⟩ := hcomp ω ω.2 h'
      have hωL : (ω : W) ∈ L := (Submodule.Quotient.mk_eq_zero L).1 hω
      have huL : u ∈ L := (Submodule.smul_mem_iff L hx).1 (by simpa using sub_mem hωL hxL)
      exact hu0 (Submodule.disjoint_def.1 ((firstDegree A).eigenspaces_iSupIndep δ₁) u
        (Module.End.mem_eigenspace_iff.2 hδ₁) huL)
    have h := (LinearMap.finrank_range_of_inj hinj).ge.trans (Submodule.finrank_mono hrange)
    exact h.trans ((Submodule.finrank_le_one_iff_isPrincipal _).2 ⟨⟨_, rfl⟩⟩)

/-- A simple representation with raised vectors of dual weights has a non-zero invariant: it is
the endomorphisms of a simple representation of one copy. -/
theorem invariants_ne_bot_of_simple {v : W} (hv : v ≠ 0) (hr : v ∈ raised A)
    {c : Fin (n + 1) → ℕ}
    (hw_ : IsPairWeight A (fun i => (c i : ℂ)) (fun i => (c i.rev : ℂ)) v) :
    diagInvariants A ≠ ⊥ := by
  classical
  -- the representation of the first copy generated by `v`
  let V : Submodule ℂ W := sInf {U | v ∈ U ∧ ∀ x, ∀ w ∈ U, A (x, 0) w ∈ U}
  have hvV : v ∈ V := Submodule.mem_sInf.2 fun U hU => hU.1
  have hV : ∀ x, ∀ w ∈ V, A (x, 0) w ∈ V := fun x w hw =>
    Submodule.mem_sInf.2 fun U hU => hU.2 x w (Submodule.mem_sInf.1 hw U hU)
  let R := (A.comp (LieHom.inl ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ))).restrictEnd (S := V) hV
  have hR : ∀ x (w : V), (R x w : W) = A (x, 0) w := fun x w => rfl
  have hV2 : ∀ w ∈ V, (∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      A (0, single a b h (1 : ℂ)) w = 0) ∧
      ∀ i : Fin (n + 1),
        A (0, singleSubSingle i.castSucc i.succ (1 : ℂ)) w = (c i.rev : ℂ) • w := by
    let U : Submodule ℂ W := (⨅ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2},
        LinearMap.ker (A (0, single p.1.1 p.1.2 p.2.ne (1 : ℂ)))) ⊓
      ⨅ i : Fin (n + 1),
        (A (0, singleSubSingle i.castSucc i.succ (1 : ℂ))).eigenspace (c i.rev : ℂ)
    have hmem : ∀ w, w ∈ U ↔ (∀ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2},
        A (0, single p.1.1 p.1.2 p.2.ne (1 : ℂ)) w = 0) ∧ ∀ i : Fin (n + 1),
        A (0, singleSubSingle i.castSucc i.succ (1 : ℂ)) w = (c i.rev : ℂ) • w := fun w => by
      simp [U]
    have hle : V ≤ U := sInf_le ⟨(hmem v).2 ⟨fun p => (mem_raised.1 hr _ _ p.2.ne p.2).2,
      fun i => (hw_ i).2⟩, fun x w hw => by
      obtain ⟨h1, h2⟩ := (hmem w).1 hw
      exact (hmem _).2 ⟨fun p => by rw [← pair_apply_comm, h1 p, map_zero],
        fun i => by rw [← pair_apply_comm, h2 i, map_smul]⟩⟩
    exact fun w hw => ⟨fun a b h hab => ((hmem w).1 (hle hw)).1 ⟨(a, b), hab⟩,
      ((hmem w).1 (hle hw)).2⟩
  -- it is simple
  have hraisedV : ∀ w ∈ V, (∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      A (single a b h (1 : ℂ), 0) w = 0) → w ∈ Submodule.span ℂ {v} := fun w hw h =>
    raised_eq_span hsimple hv hr hw_ ▸ mem_raised.2 fun a b hab hlt =>
      ⟨h a b hab hlt, (hV2 w hw).1 a b hab hlt⟩
  let v₀ : V := ⟨v, hvV⟩
  have hv₀ : v₀ ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hsimpleV : ∀ U : Submodule ℂ V, (∀ X, ∀ w ∈ U, R X w ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    refine or_iff_not_imp_left.2 fun hU0 => ?_
    set U' := U.map V.subtype
    have hst : ∀ x, ∀ w ∈ U', A (x, 0) w ∈ U' := by
      rintro x _ ⟨w, hw, rfl⟩
      exact ⟨R x w, hU x w hw, rfl⟩
    have h2 : ∀ y ∈ diagonalPart (n + 2), ∀ w ∈ U', A (0, y) w ∈ U' := fun y hy w hw => by
      let B : Submodule ℂ (sl (Fin (n + 2)) ℂ) :=
        U'.comap ((LinearMap.applyₗ w).comp (A.toLinearMap.comp (LinearMap.inr ℂ _ _)))
      have hle : diagonalPart (n + 2) ≤ B :=
        diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
          obtain ⟨w', hw', rfl⟩ := hw
          show A (0, singleSubSingle i.castSucc i.succ (1 : ℂ)) (w' : W) ∈ U'
          rw [(hV2 _ w'.2).2 i]
          exact U'.smul_mem _ ⟨w', hw', rfl⟩))
      exact hle hy
    obtain ⟨z, hz, hz0, hzr, -⟩ := exists_raised_weight (A := A) (S := U')
      (fun h => hU0 (Submodule.map_injective_of_injective V.injective_subtype
        (h.trans (Submodule.map_bot _).symm)))
      (fun a b h hab w hw => ⟨hst _ w hw, by
        obtain ⟨w', -, rfl⟩ := hw
        show A (0, _) (w' : W) ∈ U'
        rw [(hV2 _ w'.2).1 a b h hab]
        exact zero_mem _⟩)
      fun x hx y hy w hw => by
        rw [show ((x, y) : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) = (x, 0) + (0, y) by simp,
          map_add]
        exact add_mem (hst x w hw) (h2 y hy w hw)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1
      (hraisedV z (Submodule.map_subtype_le _ _ hz) fun a b h hab =>
        (mem_raised.1 hzr a b h hab).1)
    have hle : V ≤ U' := sInf_le
      ⟨(Submodule.smul_mem_iff U' (left_ne_zero_of_smul hz0)).1 hz, hst⟩
    refine top_unique fun w _ => ?_
    obtain ⟨w', hw', h⟩ := hle w.2
    rwa [← Subtype.ext h]
  have hnilV : ∀ (a b : Fin (n + 2)) (h : a ≠ b) (w : V),
      ∃ k, (R (single a b h (1 : ℂ)) ^ k) w = 0 := fun a b h w => by
    obtain ⟨m, hm⟩ := (exists_pow_slot_eq_zero (A := A) a b h).1
    have key : ∀ k, (((R (single a b h (1 : ℂ))) ^ k) w : W) =
        (A (single a b h (1 : ℂ), 0) ^ k) (w : W) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hR, ih]
    exact ⟨m, Subtype.ext (by rw [key, hm, LinearMap.zero_apply, Submodule.coe_zero])⟩
  obtain ⟨l, hl, hdom, hwt⟩ := exists_weight_of_coroot R c (v := v₀) fun i =>
    Subtype.ext (hw_ i).1
  have hupV : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b → R (single a b h (1 : ℂ)) v₀ = 0 :=
    fun a b h hab => Subtype.ext (mem_raised.1 hr a b h hab).1
  obtain ⟨φ, hφ, hφup, hφwt⟩ := exists_dual_highestWeight R hnilV hsimpleV l hdom hv₀ hupV hwt
  -- the endomorphisms
  let B := R.onEnd
  let z₀ : Module.End ℂ V := φ.smulRight v₀
  have hz₀ : z₀ ≠ 0 := fun h => hφ (LinearMap.ext fun w =>
    (smul_eq_zero.1 (LinearMap.congr_fun h w)).resolve_right hv₀)
  have hzr : z₀ ∈ raised B := mem_raised.2 fun a b h hab => by
    simp only [B, LieHom.onEnd_apply, map_zero, zero_mul, mul_zero, sub_zero, zero_sub,
      neg_eq_zero]
    constructor <;> refine LinearMap.ext fun w => ?_
    · simp [z₀, hupV a b h hab]
    · have h0 := LinearMap.congr_fun (hφup a b h hab) w
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      simp [z₀, h0]
  have hzw : IsPairWeight B (fun i => (c i : ℂ)) (fun i => (c i.rev : ℂ)) z₀ := fun i => by
    have h1 : R (singleSubSingle i.castSucc i.succ (1 : ℂ)) v₀ = (c i : ℂ) • v₀ :=
      Subtype.ext (hw_ i).1
    have h2 := hφwt _ (singleSubSingle_mem_diagonalPart i.castSucc i.succ)
    rw [show (∑ a, l (Fin.rev a) * (singleSubSingle i.castSucc i.succ (1 : ℂ)).1 a a) =
      diagonalForm (fun a => l a.rev) (singleSubSingle i.castSucc i.succ (1 : ℂ)) from rfl,
      diagonalForm_singleSubSingle, Fin.rev_succ, Fin.rev_castSucc, ← neg_sub, hl, neg_smul] at h2
    simp only [B, LieHom.onEnd_apply, map_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    constructor <;> refine LinearMap.ext fun w => ?_
    · simp only [z₀, Module.End.mul_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        map_smul, h1]
      exact smul_comm _ _ _
    · have h0 := LinearMap.congr_fun h2 w
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        smul_eq_mul] at h0
      simp [z₀, h0, smul_smul]
  have hsimpleB : ∀ U : Submodule ℂ (Module.End ℂ V), (∀ x, ∀ T ∈ U, B x T ∈ U) →
      U = ⊥ ∨ U = ⊤ := by
    intro U hU
    refine or_iff_not_imp_left.2 fun hU0 => ?_
    obtain ⟨T, hT, hT0, hTr, -⟩ := exists_raised_weight (A := B) hU0
      (fun a b h _ w hw => ⟨hU _ w hw, hU _ w hw⟩) fun x _ y _ w hw => hU _ w hw
    have hl' : ∀ X, ∀ T ∈ U, R X * T ∈ U := fun X T hT => by
      simpa [B, LieHom.onEnd_apply] using hU (X, 0) T hT
    have hr' : ∀ X, ∀ T ∈ U, T * R X ∈ U := fun X T hT => by
      simpa [B, LieHom.onEnd_apply] using neg_mem (hU (0, X) T hT)
    have himage : ∀ w, T w ∈ Submodule.span ℂ {v₀} := fun w => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 <| hraisedV (T w : W) (T w).2
        fun a b h hab => by
          have h0 := (mem_raised.1 hTr a b h hab).1
          simp only [B, LieHom.onEnd_apply, map_zero, mul_zero, sub_zero] at h0
          exact congrArg Subtype.val (LinearMap.congr_fun h0 w)
      exact Submodule.mem_span_singleton.2 ⟨r, Subtype.ext hr⟩
    choose χf hχf using fun w => Submodule.mem_span_singleton.1 (himage w)
    let χ : Module.Dual ℂ V :=
      { toFun := χf
        map_add' := fun p q => smul_left_injective ℂ hv₀ (by
          show χf (p + q) • v₀ = (χf p + χf q) • v₀
          rw [add_smul, hχf, hχf, hχf, map_add])
        map_smul' := fun r p => smul_left_injective ℂ hv₀ (by
          show χf (r • p) • v₀ = (r * χf p) • v₀
          rw [mul_smul, hχf, hχf, map_smul]) }
    have hTχ : T = χ.smulRight v₀ := LinearMap.ext fun w => (hχf w).symm
    have hχ : χ ≠ 0 := fun h => hT0 (by rw [hTχ, h, LinearMap.zero_smulRight])
    have hall : ∀ w, χ.smulRight w ∈ U := by
      let M : Submodule ℂ V := U.comap (LinearMap.smulRightₗ χ)
      have hM : M = ⊤ := (hsimpleV M fun X w hw => by
        show χ.smulRight (R X w) ∈ U
        rw [show χ.smulRight (R X w) = R X * χ.smulRight w from
          LinearMap.ext fun u => by simp]
        exact hl' X _ hw).resolve_left fun h => hv₀ <| (Submodule.mem_bot ℂ).1 <| h ▸
          (show v₀ ∈ M by show χ.smulRight v₀ ∈ U; rw [← hTχ]; exact hT)
      exact fun w => hM.ge (Submodule.mem_top (x := w))
    let P : Submodule ℂ (Module.Dual ℂ V) :=
      ⨅ w : V, U.comap ((LinearMap.smulRightₗ).flip w)
    have hP : ∀ ψ, ψ ∈ P ↔ ∀ w, ψ.smulRight w ∈ U := fun ψ => by simp [P]
    have hPtop : P = ⊤ := by
      have hco : P.dualCoannihilator = ⊥ := (hsimpleV _ fun X w hw => by
        rw [Submodule.mem_dualCoannihilator] at hw ⊢
        intro ψ hψ
        exact hw (ψ ∘ₗ R X) ((hP _).2 fun u => by
          rw [show (ψ ∘ₗ R X).smulRight u = ψ.smulRight u * R X from
            LinearMap.ext fun p => by simp]
          exact hr' X _ ((hP ψ).1 hψ u))).resolve_right fun h => hχ (LinearMap.ext fun w =>
            (Submodule.mem_dualCoannihilator _).1 (h.ge (Submodule.mem_top (x := w))) χ
              ((hP χ).2 hall))
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P), hco,
        Submodule.dualAnnihilator_bot]
    refine top_unique fun S _ => ?_
    let b := Module.finBasis ℂ V
    rw [show S = ∑ i, (b.coord i).smulRight (S (b i)) from b.ext fun j => by
      simp [LinearMap.sum_apply, Finsupp.single_apply]]
    exact sum_mem fun i _ => (hP _).1 (hPtop.ge Submodule.mem_top) _
  -- both are the simple representation of that weight
  obtain ⟨δ, hδ⟩ := hw_.exists_pairDegree
  obtain ⟨δ', hδ'⟩ := hzw.exists_pairDegree
  have heig : ∀ x ∈ diagonalPart (n + 2), ∀ y ∈ diagonalPart (n + 2),
      ∃ r : ℂ, A (x, y) v = r • v ∧ B (x, y) z₀ = r • z₀ := by
    let C : Submodule ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) :=
      { carrier := {u | ∃ r : ℂ, A u v = r • v ∧ B u z₀ = r • z₀}
        zero_mem' := ⟨0, by simp, by simp⟩
        add_mem' := fun {p q} ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩ =>
          ⟨r + r', by simp [h1, h1', add_smul], by simp [h2, h2', add_smul]⟩
        smul_mem' := fun k p ⟨r, h1, h2⟩ =>
          ⟨k * r, by simp [h1, smul_smul], by simp [h2, smul_smul]⟩ }
    intro x hx y hy
    have h1 : diagonalPart (n + 2) ≤ C.comap (LinearMap.inl ℂ _ _) ⊓ C.comap (LinearMap.inr ℂ _ _) :=
      diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
        ⟨⟨_, (hw_ i).1, (hzw i).1⟩, ⟨_, (hw_ i).2, (hzw i).2⟩⟩))
    obtain ⟨r, h⟩ := add_mem (Submodule.mem_comap.1 (h1 hx).1) (Submodule.mem_comap.1 (h1 hy).2)
    exact ⟨r, by simpa using h⟩
  obtain ⟨r, hr1, hr2⟩ := heig _ (weightCoroot_mem_diagonalPart (N := n + 2)) _
    weightCoroot_mem_diagonalPart
  obtain rfl : δ = r := smul_left_injective ℂ hv (hδ.symm.trans hr1)
  let S : Set (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) :=
    {z | ∃ (a b : Fin (n + 2)) (h : a ≠ b), b < a ∧
      (z = (single a b h (1 : ℂ), 0) ∨ z = ((0 : sl (Fin (n + 2)) ℂ), single a b h (1 : ℂ)))}
  have hsep : ∀ x, ∃ a ∈ Submodule.span ℂ S, ∃ r : ℂ,
      A (x - a) v = r • v ∧ B (x - a) z₀ = r • z₀ := by
    let C : Submodule ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) :=
      { carrier := {x | ∃ a ∈ Submodule.span ℂ S, ∃ r : ℂ,
          A (x - a) v = r • v ∧ B (x - a) z₀ = r • z₀}
        zero_mem' := ⟨0, zero_mem _, 0, by simp, by simp⟩
        add_mem' := fun {p q} ⟨a, ha, r, h1, h2⟩ ⟨a', ha', r', h1', h2'⟩ =>
          ⟨a + a', add_mem ha ha', r + r',
            by rw [add_sub_add_comm, map_add, LinearMap.add_apply, h1, h1', add_smul],
            by rw [add_sub_add_comm, map_add, LinearMap.add_apply, h2, h2', add_smul]⟩
        smul_mem' := fun k p ⟨a, ha, r, h1, h2⟩ =>
          ⟨k • a, Submodule.smul_mem _ k ha, k * r,
            by rw [← smul_sub, map_smul, LinearMap.smul_apply, h1, smul_smul],
            by rw [← smul_sub, map_smul, LinearMap.smul_apply, h2, smul_smul]⟩ }
    suffices h : C = ⊤ from fun x => h.ge (Submodule.mem_top (x := x))
    refine eq_top_of_slots_mem (fun a b h => ?_) fun i =>
      ⟨⟨0, zero_mem _, _, by rw [sub_zero]; exact (hw_ i).1, by rw [sub_zero]; exact (hzw i).1⟩,
        ⟨0, zero_mem _, _, by rw [sub_zero]; exact (hw_ i).2, by rw [sub_zero]; exact (hzw i).2⟩⟩
    rcases lt_or_gt_of_ne h with hab | hba
    · obtain ⟨h1, h2⟩ := mem_raised.1 hr a b h hab
      obtain ⟨h1', h2'⟩ := mem_raised.1 hzr a b h hab
      exact ⟨⟨0, zero_mem _, 0, by simpa using h1, by simpa using h1'⟩,
        ⟨0, zero_mem _, 0, by simpa using h2, by simpa using h2'⟩⟩
    · exact ⟨⟨_, Submodule.subset_span ⟨a, b, h, hba, Or.inl rfl⟩, 0, by simp, by simp⟩,
        ⟨_, Submodule.subset_span ⟨a, b, h, hba, Or.inr rfl⟩, 0, by simp, by simp⟩⟩
  obtain ⟨e, he, -⟩ := exists_linearEquiv_of_separated A B hv hz₀ hsimple hsimpleB (S := S) hsep
    (D := pairDegree A) (D' := pairDegree B) hr1 hr2 fun z ⟨a, b, h, hba, hz⟩ => by
      obtain ⟨p, hp⟩ : ∃ p : ℕ, ((b : ℤ) - a) = -((p : ℤ) + 1) :=
        ⟨((a : ℕ) - b) - 1, by have := Fin.lt_def.1 hba; omega⟩
      refine ⟨p, fun w => ?_, fun w => ?_⟩ <;>
        · rw [pairDegree_apply_single h hz, hp]
          push_cast
          module
  intro hbot
  have hid : e.symm 1 ∈ diagInvariants A := mem_diagInvariants.2 fun x => e.injective (by
    rw [he, LinearEquiv.apply_symm_apply, map_zero]
    simp [B, LieHom.onEnd_apply])
  rw [hbot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hid
  exact hv₀ (LinearMap.congr_fun hid v₀)

/-- The counts agree on a simple representation. -/
theorem finrank_diagInvariants_of_simple (s : Finset (Fin (n + 1) → ℕ))
    (hs : ∀ a, dualPairSpace A a ≠ ⊥ → a ∈ s) :
    Module.finrank ℂ (diagInvariants A) = ∑ a ∈ s, Module.finrank ℂ (dualPairSpace A a) := by
  classical
  rcases eq_or_ne (⊤ : Submodule ℂ W) ⊥ with hW | hW
  · have hbot : ∀ U : Submodule ℂ W, U = ⊥ := fun U => bot_unique (le_top.trans hW.le)
    rw [hbot (diagInvariants A), finrank_bot]
    exact (Finset.sum_eq_zero fun a _ => by rw [hbot (dualPairSpace A a), finrank_bot]).symm
  obtain ⟨v, -, hv, hr, c, d, hw⟩ := exists_raised_weight (A := A) hW
    (fun a b h _ w _ => ⟨trivial, trivial⟩) fun x _ y _ w _ => trivial
  have hline := raised_eq_span hsimple hv hr hw
  have hbot : ∀ a, ¬(c = a ∧ d = fun i => a i.rev) → dualPairSpace A a = ⊥ := fun a ha =>
    (Submodule.eq_bot_iff _).2 fun w hwa => by
      obtain ⟨hwr, hwp⟩ := mem_dualPairSpace.1 hwa
      rw [hline] at hwr
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hwr
      by_contra h0
      exact ha (IsPairWeight.unique h0 (fun i =>
        ⟨by rw [map_smul, (hw i).1, smul_comm], by rw [map_smul, (hw i).2, smul_comm]⟩) hwp)
  by_cases hd : d = fun i => c i.rev
  · have hc : dualPairSpace A c = raised A := le_antisymm inf_le_left fun w hwr =>
      mem_dualPairSpace.2 ⟨hwr, by
        rw [hline] at hwr
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hwr
        intro i
        exact ⟨by rw [map_smul, (hw i).1, smul_comm],
          by rw [map_smul, (hw i).2, hd, smul_comm]⟩⟩
    rw [Finset.sum_eq_single c (fun a _ hac => by
      rw [hbot a fun h => hac h.1.symm, finrank_bot])
      (fun hcs => absurd (hs c (by rw [hc, hline]; simpa using hv)) hcs), hc, hline,
      finrank_span_singleton hv]
    subst hd
    exact (invariants_of_simple hsimple hv hr hw (invariants_ne_bot_of_simple hsimple hv hr hw)).2
  · rw [Finset.sum_eq_zero fun a _ => by
      rw [hbot a fun h => hd (by rw [h.2, h.1]), finrank_bot]]
    have : diagInvariants A = ⊥ := by_contra fun h => hd (invariants_of_simple hsimple hv hr hw h).1
    rw [this, finrank_bot]

end Simple

section Count

omit [FiniteDimensional ℂ W] in
/-- The invariants of a restriction. -/
theorem map_diagInvariants_restrict {S : Submodule ℂ W} (hS : ∀ z, ∀ w ∈ S, A z w ∈ S) :
    (diagInvariants (A.restrictEnd hS)).map S.subtype = diagInvariants A ⊓ S := by
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, mem_diagInvariants]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun x => congrArg Subtype.val (hu x), u.2⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨w, hw⟩, fun x => Subtype.ext (h x), rfl⟩

omit [FiniteDimensional ℂ W] in
/-- The highest vectors of dual weights of a restriction. -/
theorem map_dualPairSpace_restrict {S : Submodule ℂ W} (hS : ∀ z, ∀ w ∈ S, A z w ∈ S)
    (a : Fin (n + 1) → ℕ) :
    (dualPairSpace (A.restrictEnd hS) a).map S.subtype = dualPairSpace A a ⊓ S := by
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, mem_dualPairSpace, mem_raised]
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
    exact ⟨⟨fun a b h hab =>
        ⟨congrArg Subtype.val (hu a b h hab).1, congrArg Subtype.val (hu a b h hab).2⟩,
      fun i => ⟨congrArg Subtype.val (hu' i).1, congrArg Subtype.val (hu' i).2⟩⟩, u.2⟩
  · rintro ⟨⟨h, h'⟩, hw⟩
    exact ⟨⟨w, hw⟩, ⟨fun a b hne hab =>
        ⟨Subtype.ext (h a b hne hab).1, Subtype.ext (h a b hne hab).2⟩,
      fun i => ⟨Subtype.ext (h' i).1, Subtype.ext (h' i).2⟩⟩, rfl⟩

/-- Both counts are additive over stable summands. -/
theorem finrank_inf_sup_of_disjoint {S₁ S₂ : Submodule ℂ W} (hd : Disjoint S₁ S₂)
    (K : Submodule ℂ W) (hK : ∀ y ∈ S₁, ∀ z ∈ S₂, y + z ∈ K → y ∈ K) :
    Module.finrank ℂ ↥(K ⊓ (S₁ ⊔ S₂)) =
      Module.finrank ℂ ↥(K ⊓ S₁) + Module.finrank ℂ ↥(K ⊓ S₂) := by
  have h : K ⊓ (S₁ ⊔ S₂) = K ⊓ S₁ ⊔ K ⊓ S₂ := by
    refine le_antisymm (fun w hw => ?_) (sup_le (inf_le_inf_left K le_sup_left)
      (inf_le_inf_left K le_sup_right))
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw.2
    have hy' := hK y hy z hz hw.1
    exact Submodule.add_mem_sup ⟨hy', hy⟩ ⟨(Submodule.add_mem_iff_right K hy').1 hw.1, hz⟩
  have h0 : K ⊓ S₁ ⊓ (K ⊓ S₂) = ⊥ :=
    bot_unique ((inf_le_inf inf_le_right inf_le_right).trans hd.eq_bot.le)
  have := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ S₁) (K ⊓ S₂)
  rw [h0, finrank_bot, add_zero] at this
  rw [h, this]

variable (A)

/-- **The invariants of two copies of `sl_N` are the highest vectors of dual weights**: finitely
many weights occur, and the vectors killed by the diagonal are linearly equivalent to the product
of the spaces of vectors of highest weight `(a, a*)`. -/
theorem exists_diagInvariants_equiv_pi :
    ∃ s : Finset (Fin (n + 1) → ℕ), (∀ a, a ∈ s ↔ dualPairSpace A a ≠ ⊥) ∧
      Nonempty (diagInvariants A ≃ₗ[ℂ] ∀ a : s, dualPairSpace A a) := by
  classical
  have hfin : {a : Fin (n + 1) → ℕ | dualPairSpace A a ≠ ⊥}.Finite := by
    have h : ∀ i : Fin (n + 1), {m : ℕ | Module.End.HasEigenvalue
        (A (singleSubSingle i.castSucc i.succ (1 : ℂ), 0)) (m : ℂ)}.Finite := fun i =>
      (Module.End.finite_hasEigenvalue _).preimage Nat.cast_injective.injOn
    refine (Set.Finite.pi h).subset fun a ha i _ => ?_
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ((mem_dualPairSpace.1 hw).2 i).1, hw0⟩
  set s := hfin.toFinset
  refine ⟨s, fun a => hfin.mem_toFinset, ?_⟩
  have key : ∀ (m : ℕ) (S : Submodule ℂ W), Module.finrank ℂ S ≤ m →
      (∀ z, ∀ w ∈ S, A z w ∈ S) → Module.finrank ℂ ↥(diagInvariants A ⊓ S) =
        ∑ a ∈ s, Module.finrank ℂ ↥(dualPairSpace A a ⊓ S) := by
    intro m
    induction m with
    | zero =>
      intro S hS _
      rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hS), inf_bot_eq, finrank_bot]
      exact (Finset.sum_eq_zero fun a _ => by rw [inf_bot_eq, finrank_bot]).symm
    | succ m ih =>
      intro S hS hst
      by_cases hsplit : ∀ U ≤ S, (∀ z, ∀ w ∈ U, A z w ∈ U) → U = ⊥ ∨ U = S
      · have hsimple : ∀ U : Submodule ℂ S, (∀ z, ∀ w ∈ U, A.restrictEnd hst z w ∈ U) →
            U = ⊥ ∨ U = ⊤ := fun U hU => by
          refine (hsplit (U.map S.subtype) (Submodule.map_subtype_le _ _) ?_).imp
            (fun h => Submodule.map_injective_of_injective S.injective_subtype
              (h.trans (Submodule.map_bot _).symm))
            fun h => Submodule.map_injective_of_injective S.injective_subtype
              (h.trans (Submodule.map_subtype_top _).symm)
          rintro z _ ⟨w, hw, rfl⟩
          exact ⟨_, hU z w hw, rfl⟩
        have h := finrank_diagInvariants_of_simple (A := A.restrictEnd hst) hsimple s fun a ha => by
          refine hfin.mem_toFinset.2 fun h0 => ha (Submodule.map_injective_of_injective
            S.injective_subtype ?_)
          rw [map_dualPairSpace_restrict hst, h0, bot_inf_eq, Submodule.map_bot]
        have e : ∀ K : Submodule ℂ S, Module.finrank ℂ K = Module.finrank ℂ (K.map S.subtype) :=
          fun K => (Submodule.equivMapOfInjective _ S.injective_subtype K).finrank_eq
        rw [e, map_diagInvariants_restrict hst] at h
        rw [h]
        exact Finset.sum_congr rfl fun a _ => by rw [e, map_dualPairSpace_restrict hst]
      · push Not at hsplit
        obtain ⟨U, hUS, hUst, hU0, hUne⟩ := hsplit
        obtain ⟨C, hC, hUC⟩ := exists_stable_isCompl_pair A hUst
        have hsup : U ⊔ C ⊓ S = S := by
          rw [← sup_inf_assoc_of_le C hUS, hUC.sup_eq_top, top_inf_eq]
        have hdisj : Disjoint U (C ⊓ S) := hUC.disjoint.mono_right inf_le_left
        have hst' : ∀ z, ∀ w ∈ C ⊓ S, A z w ∈ C ⊓ S := fun z w hw =>
          ⟨hC z w hw.1, hst z w hw.2⟩
        have hlt : Module.finrank ℂ U < Module.finrank ℂ S :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUS hUne)
        have hlt' : Module.finrank ℂ ↥(C ⊓ S) < Module.finrank ℂ S :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right fun h => hU0 <|
            bot_unique (hdisj.le_bot.trans' (le_inf le_rfl (hUS.trans h.ge))))
        have hboth : ∀ {y z : W}, y ∈ U → z ∈ C ⊓ S → ∀ {F : Module.End ℂ W},
            (∀ w ∈ U, F w ∈ U) → (∀ w ∈ C ⊓ S, F w ∈ C ⊓ S) → F (y + z) = 0 → F y = 0 :=
          fun {y z} hy hz {F} hF hF' h => Submodule.disjoint_def.1 hdisj _ (hF y hy) <| by
            rw [map_add] at h
            rw [eq_neg_of_add_eq_zero_left h]
            exact neg_mem (hF' z hz)
        have hinv := finrank_inf_sup_of_disjoint hdisj (diagInvariants A) fun y hy z hz h =>
          mem_diagInvariants.2 fun x =>
            hboth hy hz (hUst _) (hst' _) (mem_diagInvariants.1 h x)
        have hdual : ∀ a, Module.finrank ℂ ↥(dualPairSpace A a ⊓ (U ⊔ C ⊓ S)) =
            Module.finrank ℂ ↥(dualPairSpace A a ⊓ U) +
              Module.finrank ℂ ↥(dualPairSpace A a ⊓ (C ⊓ S)) := fun a =>
          finrank_inf_sup_of_disjoint hdisj _ fun y hy z hz h => by
            obtain ⟨h1, h2⟩ := mem_dualPairSpace.1 h
            refine mem_dualPairSpace.2 ⟨mem_raised.2 fun b b' hne hlt =>
              ⟨hboth hy hz (hUst _) (hst' _) (mem_raised.1 h1 b b' hne hlt).1,
                hboth hy hz (hUst _) (hst' _) (mem_raised.1 h1 b b' hne hlt).2⟩, fun i => ?_⟩
            constructor <;> rw [← sub_eq_zero]
            · exact hboth hy hz (F := A (_, 0) - (a i : ℂ) • 1)
                (fun w hw => sub_mem (hUst _ w hw) (U.smul_mem _ hw))
                (fun w hw => sub_mem (hst' _ w hw) ((C ⊓ S).smul_mem _ hw))
                (by simp [(h2 i).1])
            · exact hboth hy hz (F := A (0, _) - (a i.rev : ℂ) • 1)
                (fun w hw => sub_mem (hUst _ w hw) (U.smul_mem _ hw))
                (fun w hw => sub_mem (hst' _ w hw) ((C ⊓ S).smul_mem _ hw))
                (by simp [(h2 i).2])
        rw [← hsup, hinv, Finset.sum_congr rfl fun a _ => hdual a, Finset.sum_add_distrib,
          ih U (by omega) hUst, ih _ (by omega) hst']
  have h := key _ ⊤ le_rfl fun z w _ => trivial
  rw [inf_top_eq] at h
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [Module.finrank_pi_fintype, h, Finset.sum_coe_sort s fun a => Module.finrank ℂ (dualPairSpace A a)]
  exact Finset.sum_congr rfl fun a _ => by rw [inf_top_eq]

end Count

end LieAlgebra.SpecialLinear
