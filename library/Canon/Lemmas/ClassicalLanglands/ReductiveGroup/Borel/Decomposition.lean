/-
Root decompositions and their standard Borel subalgebras.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.PositiveSystem
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Frame
import Mathlib.Algebra.Lie.Solvable

/-!
# Root decompositions of the Lie algebra of a group

A root decomposition for a torus `φ : H → k[X]` and a root datum `R` on `X` gives one vector for
each root, spanning `Lie G` together with the Lie algebra of the torus, with the bracket of
opposite vectors equal to the coroot.  The torus-stable subspaces are then spanned by root lines,
and for a base the torus and the positive root lines span a solvable subalgebra that is its own
normaliser.

## Main results

* `HopfAlgebra.RootDecomposition`: the data.
* `HopfAlgebra.RootDecomposition.borelSubalgebra`: the solvable subalgebra of a base.
* `HopfAlgebra.RootDecomposition.mem_borelSubalgebra_of_forall_lie_mem`: it is its own normaliser.
-/

noncomputable section

open RootPairing Set

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y]

/-- A vector for each root that spans `Lie G` with the Lie algebra of the torus, the bracket of
opposite vectors being the coroot. -/
structure RootDecomposition (φ : H →ₐc[k] AddMonoidAlgebra k X) (R : RootDatum ι X Y) where
  /-- The root vectors. -/
  rootVec : ι → PointDerivation k H
  surjective : Function.Surjective φ
  rootVec_ne_zero : ∀ i, rootVec i ≠ 0
  lie_torus : ∀ l i, ⁅torusLie φ l, rootVec i⁆ = l (R.root i) • rootVec i
  lie_neg : ∀ i, ⁅rootVec i, rootVec (R.reflectionPerm i i)⁆ = torusLie φ (corootMap k R i)
  span_eq_top : LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (range rootVec) = ⊤

section Split

/-- A sum of eigenvectors with distinct characters lies in a torus-stable subspace only if each
of them does. -/
theorem mem_of_sum_mem [CharZero k] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
    {κ : Type*} {s : Finset κ} {w : κ → X} (hw : Set.InjOn w s) {v : κ → PointDerivation k H}
    (hv : ∀ x ∈ s, ∀ l : X →+ k, ⁅torusLie φ l, v x⁆ = l (w x) • v x)
    {W : Submodule k (PointDerivation k H)}
    (hW : ∀ l : X →+ k, ∀ ξ ∈ W, ⁅torusLie φ l, ξ⁆ ∈ W) (hsum : ∑ x ∈ s, v x ∈ W) :
    ∀ x ∈ s, v x ∈ W := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert a s has ih =>
    have hrest : ∀ x ∈ s, v x ∈ W := fun x hx ↦ by
      have hne : w x ≠ w a := fun h ↦ has ((hw (Finset.mem_insert_of_mem hx)
        (Finset.mem_insert_self a s) h) ▸ hx)
      obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
      have hcomb : ∑ y ∈ s, (l (w y) - l (w a)) • v y ∈ W := by
        have h := W.sub_mem (hW l _ hsum) (W.smul_mem (l (w a)) hsum)
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert has,
          hv a (Finset.mem_insert_self a s), sub_self, zero_add] at h
        convert h using 1
        exact Finset.sum_congr rfl fun y hy ↦ by
          rw [hv y (Finset.mem_insert_of_mem hy), sub_smul]
      have h := ih (hw.mono (Finset.subset_insert a s))
        (v := fun y ↦ (l (w y) - l (w a)) • v y) (fun y hy m ↦ by
          rw [lie_smul, hv y (Finset.mem_insert_of_mem hy), smul_comm]) hcomb x hx
      exact (Submodule.smul_mem_iff W (sub_ne_zero.2 hl)).1 h
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Finset.sum_insert has] at hsum
      exact (W.add_mem_iff_left (sum_mem hrest)).1 hsum
    · exact hrest x hx

end Split

namespace RootDecomposition

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y} (F : RootDecomposition φ R)

/-- The root vectors of a set of roots. -/
def rootSpan (S : Set ι) : Submodule k (PointDerivation k H) :=
  Submodule.span k (F.rootVec '' S)

/-- The torus and the root lines of a set of roots. -/
def torusRootSpan (S : Set ι) : Submodule k (PointDerivation k H) :=
  LinearMap.range (torusLieHom φ) ⊔ F.rootSpan S

/-- A root vector lies in the span of a set that contains its root. -/
theorem rootVec_mem_rootSpan {S : Set ι} {i : ι} (hi : i ∈ S) : F.rootVec i ∈ F.rootSpan S :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The Lie algebra of the torus lies in every `torusRootSpan`. -/
theorem torusLie_mem (S : Set ι) (l : X →+ k) : torusLie φ l ∈ F.torusRootSpan S :=
  Submodule.mem_sup_left ⟨l, rfl⟩

/-- The coroot vector of a root acts on the vector of the opposite root by `-2`. -/
theorem lie_corootMap_neg (i : ι) :
    ⁅torusLie φ (corootMap k R i), F.rootVec (R.reflectionPerm i i)⁆ =
      (-2 : k) • F.rootVec (R.reflectionPerm i i) := by
  rw [F.lie_torus, root_reflectionPerm, reflection_apply_self, map_neg, corootMap_apply,
    root_coroot'_eq_pairing, pairing_same]
  simp

/-- The coroot vector of a root acts on its vector by `2`. -/
theorem lie_corootMap_self (i : ι) :
    ⁅torusLie φ (corootMap k R i), F.rootVec i⁆ = (2 : k) • F.rootVec i := by
  rw [F.lie_torus, corootMap_apply, root_coroot'_eq_pairing, pairing_same]
  simp

/-- The brackets with the torus keep a span of root vectors. -/
theorem lie_torus_mem_rootSpan (l : X →+ k) {S : Set ι} {ξ : PointDerivation k H}
    (hξ : ξ ∈ F.rootSpan S) : ⁅torusLie φ l, ξ⁆ ∈ F.rootSpan S := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [F.lie_torus]
    exact Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan hi)
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul c x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx

variable [CharZero k] [Finite ι]

omit [CharZero k] [Finite ι] in
/-- Every vector is a vector of the torus plus a combination of root vectors. -/
theorem exists_eq_add_sum [Fintype ι] (ξ : PointDerivation k H) :
    ∃ (l : X →+ k) (c : ι → k), ξ = torusLie φ l + ∑ i, c i • F.rootVec i := by
  have hξ : ξ ∈ LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (range F.rootVec) :=
    F.span_eq_top ▸ Submodule.mem_top
  obtain ⟨_, ⟨l, rfl⟩, _, hu, rfl⟩ := Submodule.mem_sup.1 hξ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hu
  exact ⟨l, c, rfl⟩

variable [Module.Free ℤ X]

omit [Finite ι] in
/-- A torus-stable subspace contains the components of each of its vectors. -/
theorem component_mem [Fintype ι] {W : Submodule k (PointDerivation k H)}
    (hW : ∀ l : X →+ k, ∀ ξ ∈ W, ⁅torusLie φ l, ξ⁆ ∈ W) {l : X →+ k} {c : ι → k}
    (h : torusLie φ l + ∑ i, c i • F.rootVec i ∈ W) :
    torusLie φ l ∈ W ∧ ∀ i, c i • F.rootVec i ∈ W := by
  classical
  have key := mem_of_sum_mem (φ := φ) (s := Finset.univ (α := Option ι))
    (w := fun o ↦ o.elim 0 R.root) (v := fun o ↦ o.elim (torusLie φ l) fun i ↦ c i • F.rootVec i)
    (fun a _ b _ hab ↦ by
      cases a <;> cases b <;> simp only [Option.elim_none, Option.elim_some] at hab
      · rfl
      · exact absurd hab.symm (R.ne_zero _)
      · exact absurd hab (R.ne_zero _)
      · rw [R.root.injective hab])
    (fun o _ m ↦ by
      cases o
      · simp [lie_torusLie_torusLie]
      · simp only [Option.elim_some]
        rw [lie_smul, F.lie_torus, smul_comm])
    hW (by simpa [Fintype.sum_option] using h)
  exact ⟨key none (Finset.mem_univ _), fun i ↦ key (some i) (Finset.mem_univ _)⟩

/-- A non-zero vector that is an eigenvector of the torus is a vector of the torus, of weight
zero, or a multiple of one root vector, of the weight of that root. -/
theorem eigen_cases {x : X} {ξ : PointDerivation k H} (hξ0 : ξ ≠ 0)
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l x • ξ) :
    (x = 0 ∧ ξ ∈ LinearMap.range (torusLieHom φ)) ∨
      ∃ i, R.root i = x ∧ ξ ∈ Submodule.span k {F.rootVec i} := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨m, c, hmc⟩ := F.exists_eq_add_sum ξ
  obtain ⟨hm, hc⟩ := F.component_mem (W := Submodule.span k {ξ}) (l := m) (c := c)
    (fun l η hη ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hη
      rw [lie_smul, hξ]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)))
    (hmc ▸ Submodule.mem_span_singleton_self ξ)
  have hweight : ∀ {η : PointDerivation k H} {y : X}, η ∈ Submodule.span k {ξ} → η ≠ 0 →
      (∀ l : X →+ k, ⁅torusLie φ l, η⁆ = l y • η) → y = x := by
    intro η y hη h0 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hη
    by_contra hne
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
    have := hy l
    rw [lie_smul, hξ, smul_comm, ← sub_eq_zero, ← sub_smul] at this
    exact h0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hl)))
  by_cases h : torusLie φ m = 0
  · right
    obtain ⟨i, hi⟩ : ∃ i, c i • F.rootVec i ≠ 0 := by
      by_contra! hall
      exact hξ0 (by rw [hmc, h, Finset.sum_eq_zero fun i _ ↦ hall i, zero_add])
    refine ⟨i, hweight (hc i) hi fun l ↦ by rw [lie_smul, F.lie_torus, smul_comm], ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hc i)
    have ha0 : a ≠ 0 := fun h0 ↦ hi (by rw [← ha, h0, zero_smul])
    exact Submodule.mem_span_singleton.2 ⟨a⁻¹ * c i, by rw [← smul_smul, ← ha, inv_smul_smul₀ ha0]⟩
  · left
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    have ha0 : a ≠ 0 := fun h0 ↦ h (by rw [← ha, h0, zero_smul])
    exact ⟨(hweight (y := 0) hm h fun l ↦ by rw [lie_torusLie_torusLie, map_zero, zero_smul]).symm,
      ⟨a⁻¹ • m, by rw [map_smul, torusLieHom_apply, ← ha, inv_smul_smul₀ ha0]⟩⟩

include F in
/-- The vectors of weight zero are those of the torus. -/
theorem mem_range_of_forall_lie_eq_zero {ξ : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = 0) : ξ ∈ LinearMap.range (torusLieHom φ) := by
  by_cases h0 : ξ = 0
  · exact h0 ▸ zero_mem _
  rcases F.eigen_cases h0 (x := 0) (fun l ↦ by simp [hξ l]) with ⟨-, h⟩ | ⟨i, hi, -⟩
  · exact h
  · exact absurd hi (R.ne_zero i)

/-- The vectors of the weight of a root are multiples of its root vector. -/
theorem mem_span_rootVec {i : ι} {ξ : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l (R.root i) • ξ) :
    ξ ∈ Submodule.span k {F.rootVec i} := by
  by_cases h0 : ξ = 0
  · exact h0 ▸ zero_mem _
  rcases F.eigen_cases h0 hξ with ⟨h, -⟩ | ⟨j, hj, h⟩
  · exact absurd h (R.ne_zero i)
  · rwa [R.root.injective hj] at h

/-- A torus-stable subspace that contains the torus is the torus with some root lines. -/
theorem eq_torusRootSpan {W : Submodule k (PointDerivation k H)}
    (hW : ∀ l : X →+ k, ∀ ξ ∈ W, ⁅torusLie φ l, ξ⁆ ∈ W)
    (ht : ∀ l : X →+ k, torusLie φ l ∈ W) :
    W = F.torusRootSpan {i | F.rootVec i ∈ W} := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun ξ hξ ↦ ?_) (sup_le ?_ (Submodule.span_le.2 ?_))
  · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
    refine add_mem (F.torusLie_mem _ l) (Submodule.mem_sup_right (sum_mem fun i _ ↦ ?_))
    by_cases hc : c i = 0
    · simp [hc]
    · exact Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan
        ((Submodule.smul_mem_iff W hc).1 ((F.component_mem hW hξ).2 i)))
  · rintro _ ⟨l, rfl⟩
    exact ht l
  · rintro _ ⟨i, hi, rfl⟩
    exact hi

omit [Finite ι] in
/-- The root vectors are independent modulo the Lie algebra of the torus. -/
theorem eq_zero_of_torusLie_add_sum_eq_zero [Fintype ι] {l : X →+ k} {c : ι → k}
    (h : torusLie φ l + ∑ i, c i • F.rootVec i = 0) : torusLie φ l = 0 ∧ c = 0 := by
  obtain ⟨hl, hc⟩ := F.component_mem (W := ⊥)
    (fun _ η hη ↦ by simp [(Submodule.mem_bot k).1 hη]) ((Submodule.mem_bot k).2 h)
  exact ⟨(Submodule.mem_bot k).1 hl, funext fun i ↦
    (smul_eq_zero.1 ((Submodule.mem_bot k).1 (hc i))).resolve_right (F.rootVec_ne_zero i)⟩

/-- A root vector lies in the span of the torus and a set of root lines only if its root is in
the set. -/
theorem rootVec_mem_torusRootSpan_iff {S : Set ι} {i : ι} :
    F.rootVec i ∈ F.torusRootSpan S ↔ i ∈ S := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.mem_sup_right (F.rootVec_mem_rootSpan h)⟩
  by_contra hi
  obtain ⟨_, ⟨l, rfl⟩, _, hu, hsum⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 hu
  have h0 := (F.eq_zero_of_torusLie_add_sum_eq_zero (l := l) (c := fun j ↦ (c - Finsupp.single i (1 : k)) j) ?_).2
  · have := congrFun h0 i
    rw [Finsupp.sub_apply, (Finsupp.mem_supported' k c).1 hc i hi, Finsupp.single_eq_same] at this
    simp at this
  · have hlin : ∀ f : ι →₀ k, ∑ j, f j • F.rootVec j = Finsupp.linearCombination k F.rootVec f :=
      fun f ↦ by rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    rw [hlin, map_sub, Finsupp.linearCombination_single, one_smul, ← add_sub_assoc, sub_eq_zero]
    exact hsum

section Borel

variable (b : R.Base)

/-- The span of the root vectors of height at least `m`. -/
def heightSpan (m : ℕ) : Submodule k (PointDerivation k H) :=
  F.rootSpan {i | (m : ℤ) ≤ b.height i}

/-- The bracket of two root vectors of height at least `m` and `n` has height at least `m + n`. -/
theorem lie_mem_heightSpan {m n : ℕ} (hn : 0 < m + n) {x y : PointDerivation k H}
    (hx : x ∈ F.heightSpan b m) (hy : y ∈ F.heightSpan b n) :
    ⁅x, y⁆ ∈ F.heightSpan b (m + n) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_lie]; exact Submodule.smul_mem _ _ hu
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
    | smul c u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ _ hu
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      simp only [Set.mem_ofPred_eq] at hi hj
      by_cases h0 : ⁅F.rootVec i, F.rootVec j⁆ = 0
      · exact h0 ▸ zero_mem _
      rcases F.eigen_cases h0 (x := R.root i + R.root j) (fun l ↦ by
        rw [leibniz_lie, F.lie_torus, F.lie_torus, smul_lie, lie_smul, map_add, add_smul]) with
        ⟨h, -⟩ | ⟨p, hp, hmem⟩
      · have hij : j = R.reflectionPerm i i := R.root.injective (by
          rw [root_reflectionPerm, reflection_apply_self, eq_neg_iff_add_eq_zero, add_comm, h])
        have hneg : b.height (R.reflectionPerm i i) = -b.height i :=
          b.height_reflectionPerm_self i
        rw [hij, hneg] at hj
        omega
      · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
        rw [← ha]
        refine Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan ?_)
        rw [Set.mem_ofPred_eq, b.height_add hp]
        push_cast
        omega

/-- The Lie algebra of the torus and the lines of the positive roots of a base. -/
def borelSubalgebra : LieSubalgebra k (PointDerivation k H) :=
  { F.torusRootSpan {i | b.IsPos i} with
    lie_mem' := fun {x y} hx hy ↦ by
      change x ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i} at hx
      change y ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i} at hy
      obtain ⟨_, ⟨l, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨_, ⟨m, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
      change ⁅_, _⁆ ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i}
      rw [torusLieHom_apply, torusLieHom_apply, add_lie, lie_add, lie_add, lie_torusLie_torusLie,
        ← lie_skew u (torusLie φ m)]
      refine Submodule.mem_sup_right (add_mem (add_mem (zero_mem _)
        (F.lie_torus_mem_rootSpan l hv)) (add_mem (neg_mem (F.lie_torus_mem_rootSpan m hu)) ?_))
      have hset : {i | b.IsPos i} = {i | ((1 : ℕ) : ℤ) ≤ b.height i} := by
        ext i; simp only [Set.mem_ofPred_eq, Base.isPos_iff]; omega
      rw [hset] at hu hv ⊢
      refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
        (F.lie_mem_heightSpan b (by omega) hu hv)
      simp only [Set.mem_ofPred_eq] at hi ⊢
      omega }

/-- The space of `borelSubalgebra`. -/
theorem borelSubalgebra_toSubmodule :
    (F.borelSubalgebra b).toSubmodule = F.torusRootSpan {i | b.IsPos i} :=
  rfl

/-- The positive root vectors are those in `borelSubalgebra`. -/
theorem rootVec_mem_borelSubalgebra_iff {i : ι} :
    F.rootVec i ∈ F.borelSubalgebra b ↔ b.IsPos i :=
  F.rootVec_mem_torusRootSpan_iff

/-- The Lie algebra of the torus lies in `borelSubalgebra`. -/
theorem torusLie_mem_borelSubalgebra (l : X →+ k) : torusLie φ l ∈ F.borelSubalgebra b :=
  F.torusLie_mem _ l

/-- The bracket of two vectors of the Borel subalgebra is a combination of positive root
vectors. -/
theorem lie_mem_heightSpan_one {x y : PointDerivation k H} (hx : x ∈ F.borelSubalgebra b)
    (hy : y ∈ F.borelSubalgebra b) : ⁅x, y⁆ ∈ F.heightSpan b 1 := by
  change x ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i} at hx
  change y ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i} at hy
  obtain ⟨_, ⟨l, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨_, ⟨m, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
  have hset : {i | b.IsPos i} = {i | ((1 : ℕ) : ℤ) ≤ b.height i} := by
    ext i; simp only [Set.mem_ofPred_eq, Base.isPos_iff]; omega
  rw [hset] at hu hv
  rw [torusLieHom_apply, torusLieHom_apply, add_lie, lie_add, lie_add, lie_torusLie_torusLie,
    zero_add, ← lie_skew u (torusLie φ m)]
  refine add_mem (F.lie_torus_mem_rootSpan l hv)
    (add_mem (neg_mem (F.lie_torus_mem_rootSpan m hu)) ?_)
  refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
    (F.lie_mem_heightSpan b (by omega) hu hv)
  simp only [Set.mem_ofPred_eq] at hi ⊢
  omega

/-- The Borel subalgebra of a base is solvable. -/
theorem isSolvable_borelSubalgebra : LieAlgebra.IsSolvable (F.borelSubalgebra b) := by
  have hstep : ∀ m : ℕ, ∀ x ∈ LieAlgebra.derivedSeries k (F.borelSubalgebra b) (m + 1),
      (x : PointDerivation k H) ∈ F.heightSpan b (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      change x ∈ LieAlgebra.derivedSeriesOfIdeal k _ (0 + 1) ⊤ at hx
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => simpa using add_mem hu hv
      | smul c u _ hu => simpa using Submodule.smul_mem _ c hu
      | mem z hz =>
        obtain ⟨u, -, v, -, rfl⟩ := hz
        simpa using F.lie_mem_heightSpan_one b u.2 v.2
    | succ m ih =>
      intro x hx
      change x ∈ LieAlgebra.derivedSeriesOfIdeal k _ (m + 1 + 1) ⊤ at hx
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => simpa using add_mem hu hv
      | smul c u _ hu => simpa using Submodule.smul_mem _ c hu
      | mem z hz =>
        obtain ⟨u, hu, v, hv, rfl⟩ := hz
        refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
          (F.lie_mem_heightSpan b (by omega) (ih u hu) (ih v hv))
        simp only [Set.mem_ofPred_eq] at hi ⊢
        omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, b.height i < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range b.height).bddAbove
    exact ⟨(M + 1).toNat, fun i ↦ by have := hM ⟨i, rfl⟩; omega⟩
  refine LieAlgebra.IsSolvable.mk (R := k) (k := N + 1) ((LieSubmodule.eq_bot_iff _).2 fun x hx ↦ ?_)
  have h := hstep N x hx
  rw [show F.heightSpan b (N + 1) = ⊥ from Submodule.span_eq_bot.2 (by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi
    have := hN i
    omega), Submodule.mem_bot] at h
  exact Subtype.ext h

/-- The Borel subalgebra of a base is its own normaliser. -/
theorem mem_borelSubalgebra_of_forall_lie_mem {ξ : PointDerivation k H}
    (hξ : ∀ η ∈ F.borelSubalgebra b, ⁅ξ, η⁆ ∈ F.borelSubalgebra b) :
    ξ ∈ F.borelSubalgebra b := by
  have := Fintype.ofFinite ι
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
  refine add_mem (F.torusLie_mem_borelSubalgebra b l) (sum_mem fun i _ ↦ ?_)
  by_cases hc : c i = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  refine SMulMemClass.smul_mem _ ((F.rootVec_mem_borelSubalgebra_iff b).2 ?_)
  have hmem := hξ _ (F.torusLie_mem_borelSubalgebra b (corootMap k R i))
  rw [add_lie, lie_torusLie_torusLie, zero_add, sum_lie] at hmem
  have h := (F.component_mem (W := (F.borelSubalgebra b).toSubmodule)
    (fun m η hη ↦ (F.borelSubalgebra b).lie_mem (F.torusLie_mem_borelSubalgebra b m) hη)
    (l := 0) (c := fun j ↦ -(c j * corootMap k R i (R.root j))) (by
      have he : ∑ j, (-(c j * corootMap k R i (R.root j))) • F.rootVec j =
          ∑ j, ⁅c j • F.rootVec j, torusLie φ (corootMap k R i)⁆ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_lie, ← lie_skew, F.lie_torus, neg_smul, smul_neg, smul_smul]
      rw [← torusLieHom_apply, map_zero, zero_add, he]
      exact hmem)).2 i
  refine (F.rootVec_mem_borelSubalgebra_iff b).1 ((Submodule.smul_mem_iff _ ?_).1 h)
  rw [corootMap_apply, root_coroot'_eq_pairing, pairing_same]
  simpa using hc

end Borel

end RootDecomposition

end HopfAlgebra
