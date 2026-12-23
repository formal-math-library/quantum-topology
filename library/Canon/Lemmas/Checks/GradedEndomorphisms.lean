/-
The endomorphisms of a graded module as a graded Lie superalgebra.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The endomorphisms of a chain complex as a graded Lie superalgebra

An associative algebra graded by the integers is a graded Lie superalgebra with the bracket
`f g - (-1)^(m n) g f` on elements of degrees `m` and `n`.  The endomorphisms of a module with
finitely many non-zero parts are such an algebra, those of degree `n` raising degrees by `n`, and
for a chain complex the bracket with the differential is a differential again.

## Main results

* `Checks.GradedEndomorphisms.exists_gradedLieSuperalgebra`: graded algebras.
* `Checks.GradedEndomorphisms.exists_gradedLieSuperalgebra_end`: endomorphisms.
-/

open DirectSum

namespace Checks.GradedEndomorphisms

open FurtherTheory.AnnularCurrent

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)

/-- The elements of parity `i` of an algebra graded by the integers. -/
def parityPart (i : ZMod 2) : Submodule R A :=
  ⨆ n : {n : ℤ // (n : ZMod 2) = i}, 𝒜 n

variable {𝒜}

/-- An element of degree `n` has the parity of `n`. -/
theorem mem_parityPart {n : ℤ} {x : A} (hx : x ∈ 𝒜 n) : x ∈ parityPart 𝒜 n :=
  Submodule.mem_iSup_of_mem (p := fun n : {m : ℤ // (m : ZMod 2) = n} => 𝒜 n) ⟨n, rfl⟩ hx

variable (𝒜) [GradedAlgebra 𝒜]

/-- The odd part of an element of a graded algebra. -/
noncomputable def oddPart : A →ₗ[R] A :=
  (DirectSum.toModule R ℤ A fun n => (n : ZMod 2).val • (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

variable {𝒜}

/-- The odd part of an element of parity `0` is zero, and that of an element of parity `1` is the
element. -/
theorem oddPart_of_mem {i : ZMod 2} {x : A} (hx : x ∈ parityPart 𝒜 i) :
    oddPart 𝒜 x = i.val • x := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    obtain ⟨n, rfl⟩ := n
    simp only [oddPart, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hx]
    exact (DirectSum.toModule_lof R n _).trans rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]

/-- A graded algebra is the direct sum of its even and its odd part. -/
theorem isCompl_parityPart : IsCompl (parityPart 𝒜 0) (parityPart 𝒜 1) := by
  refine IsCompl.of_eq ((Submodule.eq_bot_iff _).2 fun x hx => ?_) (eq_top_iff.2 ?_)
  · have h0 := oddPart_of_mem hx.1
    have h1 := oddPart_of_mem hx.2
    rw [h0] at h1
    simpa [ZMod.val_one] using h1.symm
  · rw [← (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top]
    refine iSup_le fun n x hx => ?_
    have h := mem_parityPart hx
    rcases ZMod.two_eq_zero_or_one (n : ZMod 2) with hn | hn <;> rw [hn] at h
    · exact Submodule.mem_sup_left h
    · exact Submodule.mem_sup_right h

/-- Parities add up in products. -/
theorem mul_mem_parityPart {i j : ZMod 2} {x y : A} (hx : x ∈ parityPart 𝒜 i)
    (hy : y ∈ parityPart 𝒜 j) : x * y ∈ parityPart 𝒜 (i + j) := by
  induction hx using Submodule.iSup_induction' with
  | mem m x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem n y hy =>
      obtain ⟨m, rfl⟩ := m
      obtain ⟨n, rfl⟩ := n
      have h := mem_parityPart (SetLike.mul_mem_graded hx hy)
      rwa [Int.cast_add] at h
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz

variable (𝒜) in
/-- The supercommutator of a graded algebra. -/
noncomputable def superCommutator : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mul R A - (LinearMap.mul R A).flip +
    (2 : R) • ((LinearMap.mul R A).flip.compl₁₂ (oddPart 𝒜) (oddPart 𝒜))

/-- On elements of parities `i` and `j` the supercommutator is `x y - (-1) ^ (i j) y x`. -/
theorem superCommutator_of_mem (i j : ZMod 2) (x y : A) (hx : x ∈ parityPart 𝒜 i)
    (hy : y ∈ parityPart 𝒜 j) :
    superCommutator 𝒜 x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x) := by
  simp only [superCommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.compl₁₂_apply, oddPart_of_mem hx,
    oddPart_of_mem hy]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    simp [ZMod.val_one, two_smul]

/-- The supercommutator in terms of the degrees. -/
theorem superCommutator_of_mem_degree {m n : ℤ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 n) :
    superCommutator 𝒜 x y = x * y - (m * n).negOnePow • (y * x) := by
  have h0 : ∀ k : ℤ, Even k → (k : ZMod 2) = 0 := fun k hk =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).2 hk.two_dvd
  have h1 : ∀ k : ℤ, Odd k → (k : ZMod 2) = 1 := fun k hk => by
    obtain ⟨a, rfl⟩ := hk
    rw [Int.cast_add, h0 _ (even_two_mul a), zero_add, Int.cast_one]
  rw [superCommutator_of_mem _ _ _ _ (mem_parityPart hx) (mem_parityPart hy)]
  rcases Int.even_or_odd m with hm | hm
  · simp [h0 m hm, Int.negOnePow_even _ (hm.mul_right n)]
  rcases Int.even_or_odd n with hn | hn
  · simp [h0 n hn, Int.negOnePow_even _ (hn.mul_left m)]
  · simp [h1 m hm, h1 n hn, Int.negOnePow_odd _ (hm.mul hn), ZMod.val_one]

variable (𝒜) in
/-- The Lie superalgebra of a graded algebra, with the supercommutator as bracket. -/
noncomputable def lieSuperalgebra : LieSuperalgebraB R A :=
  have hm : ∀ (i j : ZMod 2) (x y : A), x ∈ parityPart 𝒜 i → y ∈ parityPart 𝒜 j →
    x * y ∈ parityPart 𝒜 (i + j) := fun _ _ _ _ hx hy => mul_mem_parityPart hx hy
  have hb := superCommutator_of_mem (𝒜 := 𝒜)
  { part := parityPart 𝒜
    isCompl := isCompl_parityPart
    bracket := superCommutator 𝒜
    bracket_mem := fun _ _ _ _ hx hy => superBracket_mem hm hb hx hy
    bracket_skew := fun _ _ _ _ hx hy => superBracket_skew hb hx hy
    jacobi := fun _ _ _ _ _ _ hx hy hz => superBracket_jacobi hm hb hx hy hz }

/-- An algebra graded by the integers is a graded Lie superalgebra with the same degrees and the
bracket `x y - (-1)^(m n) y x` for `x` of degree `m` and `y` of degree `n`. -/
theorem exists_gradedLieSuperalgebra : ∃ G : GradedLieSuperalgebra R A, G.degree = 𝒜 ∧
    ∀ m n x y, x ∈ 𝒜 m → y ∈ 𝒜 n → G.bracket x y = x * y - (m * n).negOnePow • (y * x) := by
  refine ⟨{ lieSuperalgebra 𝒜 with
    degree := 𝒜
    isInternal := DirectSum.Decomposition.isInternal 𝒜
    degree_le_part := fun _ _ => mem_parityPart
    bracket_mem_degree := fun m n x y hx hy => ?_ }, rfl,
      fun m n x y hx hy => superCommutator_of_mem_degree hx hy⟩
  have h := SetLike.mul_mem_graded hy hx
  rw [add_comm] at h
  have h1 := superCommutator_of_mem_degree hx hy
  rw [Units.smul_def] at h1
  exact h1 ▸ sub_mem (SetLike.mul_mem_graded hx hy) (zsmul_mem h _)

end Algebra

section End

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (𝒱 : ℤ → Submodule R V)

/-- The endomorphisms of degree `n`: those that raise degrees by `n`. -/
def endDegree (n : ℤ) : Submodule R (Module.End R V) where
  carrier := {f | ∀ i, ∀ v ∈ 𝒱 i, f v ∈ 𝒱 (i + n)}
  zero_mem' _ _ _ := zero_mem _
  add_mem' hf hg i v hv := add_mem (hf i v hv) (hg i v hv)
  smul_mem' r _ hf i v hv := Submodule.smul_mem _ r (hf i v hv)

variable {𝒱}

/-- The endomorphisms of a graded module with finitely many non-zero parts are the direct sum of
those of degree `n`. -/
theorem isInternal_endDegree (h : DirectSum.IsInternal 𝒱) (hf : {i | 𝒱 i ≠ ⊥}.Finite) :
    DirectSum.IsInternal (endDegree 𝒱) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun f hn hm => LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_)
    rw [← h.submodule_iSup_eq_top]
    refine iSup_le fun i v hv => ?_
    have hi := h.submodule_iSupIndep.comp (add_right_injective i)
    refine Submodule.disjoint_def.1 (hi n) _ (hn i v hv) ?_
    have hle : ⨆ m, ⨆ (_ : m ≠ n), endDegree 𝒱 m ≤
        (⨆ m, ⨆ (_ : m ≠ n), 𝒱 (i + m)).comap (LinearMap.applyₗ v) :=
      iSup₂_le fun m hmn g hg => Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hmn
        (hg i v hv))
    exact hle hm
  · classical
    let _ := h.chooseDecomposition
    let π : ℤ → Module.End R V := fun i => (𝒱 i).subtype ∘ₗ DirectSum.component R ℤ _ i ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap
    have hπ : ∑ i ∈ hf.toFinset, π i = 1 := by
      ext v
      rw [LinearMap.sum_apply, Module.End.one_apply]
      refine (Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_).symm.trans
        (DirectSum.sum_support_decompose 𝒱 v)
      · refine hf.mem_toFinset.2 fun h0 => DFinsupp.mem_support_iff.1 hi (Subtype.ext ?_)
        exact (Submodule.eq_bot_iff _).1 h0 _ (DirectSum.decompose 𝒱 v i).2
      · have h0 : DirectSum.decompose 𝒱 v i = 0 := DFinsupp.notMem_support_iff.1 hi
        exact congrArg Subtype.val h0
    refine eq_top_iff.2 fun f _ => ?_
    have hs : f = ∑ j ∈ hf.toFinset, ∑ i ∈ hf.toFinset, π j * f * π i := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hπ, one_mul, mul_one]
    rw [hs]
    refine sum_mem fun j _ => sum_mem fun i _ => Submodule.mem_iSup_of_mem (j - i) fun k v hv => ?_
    by_cases hk : k = i
    · subst hk
      rw [add_sub_cancel]
      exact (DirectSum.decompose 𝒱 (f (π k v)) j).2
    · have h0 : π i v = 0 := DirectSum.decompose_of_mem_ne 𝒱 hv hk
      rw [Module.End.mul_apply, h0, map_zero]
      exact zero_mem _

/-- The endomorphisms of a graded module with finitely many non-zero parts are a graded Lie
superalgebra: those of degree `n` raise degrees by `n`, and the bracket of `f` of degree `m` and
`g` of degree `n` is `f g - (-1)^(m n) g f`.  If the module is a chain complex, the bracket with its
differential is a differential of degree one. -/
theorem exists_gradedLieSuperalgebra_end (h : DirectSum.IsInternal 𝒱)
    (hf : {i | 𝒱 i ≠ ⊥}.Finite) : ∃ G : GradedLieSuperalgebra R (Module.End R V),
      G.degree = endDegree 𝒱 ∧
      (∀ m n f g, f ∈ endDegree 𝒱 m → g ∈ endDegree 𝒱 n →
        G.bracket f g = f * g - (m * n).negOnePow • (g * f)) ∧
      ∀ d ∈ endDegree 𝒱 1, d * d = 0 → ∀ f, G.bracket d (G.bracket d f) = 0 := by
  have hi := isInternal_endDegree h hf
  let _ : GradedAlgebra (endDegree 𝒱) :=
    { hi.chooseDecomposition with
      one_mem := fun i v hv => by simpa using hv
      mul_mem := fun m n f g hf hg i v hv => by
        have h := hf _ _ (hg i v hv)
        rwa [add_assoc, add_comm n m] at h }
  obtain ⟨G, hG, hb⟩ := exists_gradedLieSuperalgebra (R := R) (𝒜 := endDegree 𝒱)
  refine ⟨G, hG, hb, fun d hd hdd f => ?_⟩
  have hle : ⨆ n, endDegree 𝒱 n ≤ LinearMap.ker (G.bracket d ∘ₗ G.bracket d) :=
    iSup_le fun n f hf => by
      have h1 : G.bracket d f ∈ endDegree 𝒱 (1 + n) :=
        hG ▸ G.bracket_mem_degree 1 n d f (hG ▸ hd) (hG ▸ hf)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hb 1 (1 + n) d _ hd h1, hb 1 n d f hd hf]
      rcases Int.units_eq_one_or n.negOnePow with hn | hn <;>
        simp [Int.negOnePow_add, hn, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc d d, hdd,
          mul_assoc]
  exact hle (hi.submodule_iSup_eq_top ▸ Submodule.mem_top)

end End

end Checks.GradedEndomorphisms
