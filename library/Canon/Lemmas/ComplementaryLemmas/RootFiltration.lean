/-
The filtration of the Lie algebra of a split reductive group by the heights of the roots.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Opposite

/-!
# The Borel subalgebra and the negatives of the simple roots

Let `𝔤` be the Lie algebra of a group with a root decomposition over a field of characteristic zero,
`b` a base of the roots, and `𝔟` the Lie algebra of the Borel subgroup of `b`.  The sum of `𝔟` and
the root lines of the negatives of the simple roots is `lower`.  It consists of the vectors whose
brackets with the positive root vectors lie in `𝔟`.  Without the line of the negative of one simple
root it is `lowerWithout`, and this is stable under `𝔟`.

## Main definitions

* `ComplementaryLemmas.RootFiltration.coord`: the coefficient of a root vector.
* `ComplementaryLemmas.RootFiltration.lower`: the sum of the root lines of height at least `-1`.

## Main results

* `ComplementaryLemmas.RootFiltration.lie_mem_lowerWithout`: `lowerWithout` is stable under `𝔟`.
* `ComplementaryLemmas.RootFiltration.mem_lower_of_lie`: the description of `lower` by brackets.
-/

noncomputable section

open RootPairing Set HopfAlgebra

universe u

namespace ComplementaryLemmas.RootFiltration

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {R : RootDatum ι X Y} (F : RootDecomposition φ R) [CharZero k] [Finite ι] [Module.Free ℤ X]

/-- The Lie algebra of the group as the sum of that of the torus and the root lines. -/
def splitEquiv [Fintype ι] : ((X →+ k) × (ι → k)) ≃ₗ[k] PointDerivation k H :=
  LinearEquiv.ofBijective
    ((torusLieHom φ).coprod (Fintype.linearCombination k F.rootVec)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun ξ ↦ ?_⟩
    · rw [LinearMap.coprod_apply, Fintype.linearCombination_apply, torusLieHom_apply] at hx
      obtain ⟨h₁, h₂⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero hx
      exact Prod.ext (torusLieHom_injective φ F.surjective (h₁.trans (map_zero _).symm)) h₂
    · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
      exact ⟨(l, c), rfl⟩

/-- The coefficient of a root vector. -/
def coord (i : ι) : PointDerivation k H →ₗ[k] k :=
  letI := Fintype.ofFinite ι
  LinearMap.proj i ∘ₗ LinearMap.snd k _ _ ∘ₗ (splitEquiv F).symm.toLinearMap

theorem coord_torusLie_add_sum [Fintype ι] (l : X →+ k) (c : ι → k) (i : ι) :
    coord F i (torusLie φ l + ∑ j, c j • F.rootVec j) = c i := by
  have h : splitEquiv F (l, c) = torusLie φ l + ∑ j, c j • F.rootVec j := rfl
  rw [← h]
  unfold coord
  rw [Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem coord_torusLie (l : X →+ k) (i : ι) : coord F i (torusLie φ l) = 0 := by
  have := Fintype.ofFinite ι
  simpa using coord_torusLie_add_sum F l 0 i

theorem coord_rootVec_self (i : ι) : coord F i (F.rootVec i) = 1 := by
  classical
  have := Fintype.ofFinite ι
  simpa [coord_torusLie] using coord_torusLie_add_sum F 0 (Pi.single i 1) i

theorem coord_rootVec_of_ne {i j : ι} (h : j ≠ i) : coord F i (F.rootVec j) = 0 := by
  classical
  have := Fintype.ofFinite ι
  simpa [coord_torusLie, h] using coord_torusLie_add_sum F 0 (Pi.single j 1) i

/-- The torus and the root lines of a set of roots: the other coefficients vanish. -/
theorem mem_torusRootSpan_iff {S : Set ι} {ξ : PointDerivation k H} :
    ξ ∈ F.torusRootSpan S ↔ ∀ i ∉ S, coord F i ξ = 0 := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro h i hi
    have hle : F.torusRootSpan S ≤ LinearMap.ker (coord F i) := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨l, rfl⟩
        exact coord_torusLie F l i
      · rintro _ ⟨j, hj, rfl⟩
        exact coord_rootVec_of_ne F (ne_of_mem_of_not_mem hj hi)
    exact hle h
  · intro h
    obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
    refine add_mem (F.torusLie_mem S l) (Submodule.mem_sup_right (sum_mem fun i _ ↦ ?_))
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan hi)
    · rw [← coord_torusLie_add_sum F l c i, h i hi, zero_smul]
      exact zero_mem _

theorem lie_rootVec_mem {U : Set ι} {i j : ι} (h : ∀ p, R.root p = R.root i + R.root j → p ∈ U) :
    ⁅F.rootVec i, F.rootVec j⁆ ∈ F.torusRootSpan U := by
  by_cases h0 : ⁅F.rootVec i, F.rootVec j⁆ = 0
  · exact h0 ▸ zero_mem _
  rcases F.eigen_cases h0 (lie_torusLie_lie (fun l ↦ F.lie_torus l i) fun l ↦ F.lie_torus l j) with
    ⟨-, ⟨l, hl⟩⟩ | ⟨p, hp, hmem⟩
  · exact hl ▸ F.torusLie_mem U l
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    exact hc ▸ Submodule.mem_sup_right (Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan (h p hp)))

/-- The bracket of a sum of root lines with the torus and of a sum of root lines. -/
theorem lie_mem_of_mem_rootSpan {S T U : Set ι} (hT : T ⊆ U)
    (h : ∀ i ∈ S, ∀ j ∈ T, ∀ p, R.root p = R.root i + R.root j → p ∈ U)
    {x y : PointDerivation k H} (hx : x ∈ F.torusRootSpan S) (hy : y ∈ F.rootSpan T) :
    ⁅x, y⁆ ∈ F.torusRootSpan U := by
  obtain ⟨_, ⟨l, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [torusLieHom_apply, add_lie]
  refine add_mem (Submodule.mem_sup_right (Submodule.span_mono (image_mono hT)
    (F.lie_torus_mem_rootSpan l hy))) ?_
  clear hx
  induction hz using Submodule.span_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_lie]; exact Submodule.smul_mem _ _ hu
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    induction hy using Submodule.span_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
    | smul c u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ _ hu
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact lie_rootVec_mem F (h i hi j hj)

variable (b : R.Base)

/-- The roots of height at least `-1`. -/
def lowerRoots : Set ι := {i | -1 ≤ b.height i}

/-- The Lie algebra of the Borel subgroup with the lines of the negatives of the simple roots. -/
abbrev lower : Submodule k (PointDerivation k H) := F.torusRootSpan (lowerRoots b)

/-- `lower` without the line of the negative of one root. -/
abbrev lowerWithout (i : ι) : Submodule k (PointDerivation k H) :=
  F.torusRootSpan (lowerRoots b \ {R.reflectionPerm i i})

omit [Finite ι] [Module.Free ℤ X] in
theorem reflectionPerm_mem_lowerRoots {i : ι} (hi : i ∈ b.support) :
    R.reflectionPerm i i ∈ lowerRoots b := by
  have h : b.height (R.reflectionPerm i i) = -1 :=
    (b.height_reflectionPerm_self i).trans (congrArg _ (b.height_one_of_mem_support hi))
  exact h.ge

theorem mem_lowerWithout_iff {i : ι} {ξ : PointDerivation k H} :
    ξ ∈ lowerWithout F b i ↔ ξ ∈ lower F b ∧ coord F (R.reflectionPerm i i) ξ = 0 := by
  rw [mem_torusRootSpan_iff, mem_torusRootSpan_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j fun h' ↦ hj h'.1, h _ fun h' ↦ h'.2 rfl⟩, fun h j hj ↦ ?_⟩
  by_cases hj' : j ∈ lowerRoots b
  · obtain rfl : j = R.reflectionPerm i i := by_contra fun h' ↦ hj ⟨hj', h'⟩
    exact h.2
  · exact h.1 j hj'

/-- The Lie algebra of the Borel subgroup in `lower`. -/
theorem mem_borelSubalgebra_iff {ξ : PointDerivation k H} : ξ ∈ F.borelSubalgebra b ↔
    ξ ∈ lower F b ∧ ∀ i ∈ b.support, coord F (R.reflectionPerm i i) ξ = 0 := by
  refine (mem_torusRootSpan_iff F (S := {j | b.IsPos j})).trans ?_
  rw [mem_torusRootSpan_iff]
  have hneg (j : ι) : b.height (R.reflectionPerm j j) = -b.height j := b.height_reflectionPerm_self j
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j fun h' ↦ hj ?_, fun i hi ↦ h _ fun h' ↦ ?_⟩, fun h j hj ↦ ?_⟩
  · have h' : 0 < b.height j := h'
    exact show -1 ≤ b.height j by omega
  · have h' : 0 < b.height (R.reflectionPerm i i) := h'
    rw [hneg, b.height_one_of_mem_support hi] at h'
    omega
  · have hj : ¬ 0 < b.height j := hj
    by_cases hj' : -1 ≤ b.height j
    · have h0 := b.height_ne_zero j
      have h1 := h.2 (R.reflectionPerm j j) (b.mem_support_iff_height.2 (by rw [hneg]; omega))
      rwa [show R.reflectionPerm (R.reflectionPerm j j) (R.reflectionPerm j j) = j from
        R.root.injective (by rw [root_reflectionPerm, reflection_apply_self, root_reflectionPerm,
          reflection_apply_self, neg_neg])] at h1
    · exact h.1 j hj'

/-- The brackets of the Lie algebra of the Borel subgroup with `lowerWithout`. -/
theorem lie_mem_lowerWithout {i : ι} (hi : i ∈ b.support) {x y : PointDerivation k H}
    (hy : y ∈ F.borelSubalgebra b) (hx : x ∈ lowerWithout F b i) : ⁅y, x⁆ ∈ lowerWithout F b i := by
  have hneg : b.height (R.reflectionPerm i i) = -1 :=
    (b.height_reflectionPerm_self i).trans (congrArg _ (b.height_one_of_mem_support hi))
  have hy' : y ∈ F.torusRootSpan {j | b.IsPos j} := hy
  obtain ⟨_, ⟨l, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hy'
  rw [add_lie]
  refine add_mem ?_ ?_
  · obtain ⟨_, ⟨m, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    rw [lie_add, torusLieHom_apply, torusLieHom_apply, lie_torusLie_torusLie, zero_add]
    exact Submodule.mem_sup_right (F.lie_torus_mem_rootSpan l hv)
  · rw [← lie_skew]
    refine neg_mem (lie_mem_of_mem_rootSpan F (fun j hj ↦ ?_) (fun p hp j hj q hq ↦ ?_) hx hu)
    · have hj : 0 < b.height j := hj
      refine ⟨show -1 ≤ b.height j by omega, fun h ↦ ?_⟩
      rw [mem_singleton_iff.1 h] at hj
      omega
    · have hj : 0 < b.height j := hj
      have hp : -1 ≤ b.height p := hp.1
      have hq' := b.height_add hq
      refine ⟨show -1 ≤ b.height q by omega, fun h ↦ ?_⟩
      rw [mem_singleton_iff.1 h] at hq'
      omega

/-- The brackets of `lower` with the positive root lines. -/
theorem lie_mem_borelSubalgebra {x y : PointDerivation k H} (hx : x ∈ lower F b)
    (hy : y ∈ F.heightSpan b 1) : ⁅x, y⁆ ∈ F.borelSubalgebra b := by
  refine lie_mem_of_mem_rootSpan F (U := {j | b.IsPos j}) (fun j hj ↦ ?_) (fun p hp j hj q hq ↦ ?_)
    hx hy
  · have hj : ((1 : ℕ) : ℤ) ≤ b.height j := hj
    exact show 0 < b.height j by omega
  · have hj : ((1 : ℕ) : ℤ) ≤ b.height j := hj
    have hp : -1 ≤ b.height p := hp
    have hq' := b.height_add hq
    have h0 := b.height_ne_zero q
    exact show 0 < b.height q by omega

/-- `lower` consists of the vectors whose brackets with the positive root vectors lie in the Lie
algebra of the Borel subgroup. -/
theorem mem_lower_of_lie [Algebra.FiniteType k H] {x : PointDerivation k H}
    (h : ∀ i ∈ b.support, ⁅x, F.rootVec i⁆ ∈ F.borelSubalgebra b) : x ∈ lower F b := by
  classical
  have := Fintype.ofFinite ι
  refine (mem_torusRootSpan_iff F).2 fun m hm ↦ ?_
  have hm : b.height m < -1 := not_le.1 hm
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum x
  rw [coord_torusLie_add_sum]
  -- a simple root whose sum with the root `m` is a root
  have hneg : b.height (R.reflectionPerm m m) = -b.height m := b.height_reflectionPerm_self m
  obtain ⟨j, hj, hpos⟩ := Base.IsPos.exists_mem_support_pos_pairingIn (b := b)
    (i := R.reflectionPerm m m) (show 0 < b.height _ by omega)
  have hj1 := b.height_one_of_mem_support hj
  obtain ⟨p, hp⟩ := R.root_sub_root_mem_of_pairingIn_pos hpos fun h ↦ by
    rw [h] at hj1
    omega
  rw [root_reflectionPerm, reflection_apply_self, sub_neg_eq_add, add_comm] at hp
  have hp1 := b.height_add hp
  have key := mem_of_sum_mem (φ := φ) (s := Finset.univ (α := Option ι))
    (w := fun o ↦ o.elim (R.root j) fun i ↦ R.root i + R.root j)
    (v := fun o ↦ o.elim (l (R.root j) • F.rootVec j) fun i ↦ c i • ⁅F.rootVec i, F.rootVec j⁆)
    (fun a _ a' _ haa' ↦ by
      cases a <;> cases a' <;> simp only [Option.elim_none, Option.elim_some] at haa'
      · rfl
      · exact absurd (left_eq_add.1 (haa'.trans (add_comm _ _))) (R.ne_zero _)
      · exact absurd (right_eq_add.1 haa'.symm) (R.ne_zero _)
      · rw [R.root.injective (add_right_cancel haa')])
    (fun o _ m ↦ by
      cases o
      · simp only [Option.elim_none]
        rw [lie_smul, F.lie_torus, smul_comm]
      · simp only [Option.elim_some]
        rw [lie_smul, lie_torusLie_lie (fun l ↦ F.lie_torus l _) fun l ↦ F.lie_torus l j,
          smul_comm])
    (W := (F.borelSubalgebra b).toSubmodule) (fun l ξ hξ ↦
      (F.borelSubalgebra b).lie_mem (F.torusLie_mem_borelSubalgebra b l) hξ) (by
      have h1 := h j hj
      rw [add_lie, F.lie_torus, sum_lie] at h1
      simpa [Fintype.sum_option] using h1) (some m) (Finset.mem_univ _)
  simp only [Option.elim_some] at key
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec (i := p)
    (ξ := ⁅F.rootVec m, F.rootVec j⁆) fun l ↦ by
      rw [lie_torusLie_lie (fun l ↦ F.lie_torus l m) (fun l ↦ F.lie_torus l j), hp])
  have ha0 : a ≠ 0 := fun h0 ↦ F.lie_rootVec_ne_zero hp.symm (by rw [← ha, h0, zero_smul])
  rw [← ha, smul_smul] at key
  by_contra hc
  have hb := (F.rootVec_mem_borelSubalgebra_iff b).1
    (((F.borelSubalgebra b).toSubmodule.smul_mem_iff (mul_ne_zero hc ha0)).1 key)
  have hb : 0 < b.height p := hb
  omega

end ComplementaryLemmas.RootFiltration
