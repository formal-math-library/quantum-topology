/-
Complexes on the cube `{0, 1, ∞}^l`: the algebra of the link surgeries spectral sequence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Fintype.Pi

/-!
# Cubes of complexes

Generators `x` have positions `pos x` in an ordered set, and a differential has nonzero entries
only from a position to larger ones.  For an order-convex set `C` of positions `part pos d C` is
the complex of the generators at positions in `C`, a subquotient.

* `isAcyclic_of_fibres`: if the fibres of a monotone map on a convex set are acyclic, so is the
  set.
* `connecting_bijective`: an acyclic set split into an upper and a lower part identifies the
  homologies of the parts.
* `nonempty_cube_homology_equiv`: on `{0, 1, ∞}^l`, if every line of three vertices that the
  induction of Ozsváth and Szabó meets is acyclic, the cube `{0, 1}^l` has the homology of the
  vertex `(∞, …, ∞)`.
-/

namespace FloerAnalysis.CubeComplex

open HeegaardFloer Finsupp

variable {X P : Type*} (pos : X → P)

/-- The part of an element at the positions in `C`. -/
noncomputable def restrict (C : Set P) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] ({x // pos x ∈ C} →₀ ZMod 2) :=
  lsubtypeDomain {x | pos x ∈ C}

/-- The inclusion of the generators at the positions in `C`. -/
noncomputable def extend (C : Set P) :
    ({x // pos x ∈ C} →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) Subtype.val

/-- The component of `d` from the positions in `A` to those in `B`. -/
noncomputable def component (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (A B : Set P) :
    ({x // pos x ∈ A} →₀ ZMod 2) →ₗ[ZMod 2] ({x // pos x ∈ B} →₀ ZMod 2) :=
  restrict pos B ∘ₗ d ∘ₗ extend pos A

/-- The complex of the generators at the positions in `C`. -/
noncomputable abbrev part (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (C : Set P) :
    ({x // pos x ∈ C} →₀ ZMod 2) →ₗ[ZMod 2] ({x // pos x ∈ C} →₀ ZMod 2) :=
  component pos d C C

/-- Every cycle of the complex at the positions in `C` is a boundary. -/
def IsAcyclic (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (C : Set P) : Prop :=
  LinearMap.ker (part pos d C) ≤ LinearMap.range (part pos d C)

variable {pos}

/-- The value of the restriction. -/
theorem restrict_apply_apply {C : Set P} (v : X →₀ ZMod 2) (x : {x // pos x ∈ C}) :
    restrict pos C v x = v x :=
  rfl

/-- Restricting an included element gives it back. -/
theorem restrict_extend {C : Set P} (u : {x // pos x ∈ C} →₀ ZMod 2) :
    restrict pos C (extend pos C u) = u :=
  Finsupp.ext fun x => Finsupp.mapDomain_apply Subtype.val_injective u x

/-- An included element vanishes off `C`. -/
theorem extend_apply_of_notMem {C : Set P} (u : {x // pos x ∈ C} →₀ ZMod 2) {x : X}
    (hx : pos x ∉ C) : extend pos C u x = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Subtype.val) u x
    (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy)

/-- An element that vanishes off `C` is included from its restriction. -/
theorem extend_restrict {C : Set P} {v : X →₀ ZMod 2} (hv : ∀ x, pos x ∉ C → v x = 0) :
    extend pos C (restrict pos C v) = v := by
  refine Finsupp.ext fun x => ?_
  by_cases hx : pos x ∈ C
  · exact Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
      (restrict pos C v) ⟨x, hx⟩
  · rw [extend_apply_of_notMem _ hx, hv x hx]

variable [PartialOrder P] {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
include hmono

/-- A value of `d v` sees only the positions below it. -/
theorem apply_eq_zero {v : X →₀ ZMod 2} {y : X} (hv : ∀ x, pos x ≤ pos y → v x = 0) :
    d v y = 0 := by
  classical
  rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [show Finsupp.single x (v x) = v x • Finsupp.single x (1 : ZMod 2) by simp, map_smul,
    Finsupp.smul_apply]
  by_contra h
  exact Finsupp.mem_support_iff.1 hx (hv x (hmono x y fun h0 => h (by rw [h0, smul_zero])))

/-- Two elements that agree below `y` have the same value of `d` at `y`. -/
theorem apply_congr {v v' : X →₀ ZMod 2} {y : X} (hv : ∀ x, pos x ≤ pos y → v x = v' x) :
    d v y = d v' y := by
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub]
  exact apply_eq_zero hmono fun x hx => by rw [Finsupp.sub_apply, hv x hx, sub_self]

/-- For a convex `C` the complex at the positions in `C` has square zero. -/
theorem part_part (hd : d ∘ₗ d = 0) {C : Set P} [C.OrdConnected]
    (u : {x // pos x ∈ C} →₀ ZMod 2) : part pos d C (part pos d C u) = 0 := by
  refine Finsupp.ext fun z => ?_
  change d (extend pos C (restrict pos C (d (extend pos C u)))) z.1 = 0
  rw [apply_congr hmono (v' := d (extend pos C u)) fun y hy => ?_]
  · exact DFunLike.congr_fun (LinearMap.congr_fun hd (extend pos C u)) z.1
  · by_cases hyC : pos y ∈ C
    · exact Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
        (restrict pos C (d (extend pos C u))) ⟨y, hyC⟩
    · rw [extend_apply_of_notMem _ hyC]
      refine (apply_eq_zero hmono fun x hx => extend_apply_of_notMem u fun hxC => ?_).symm
      exact hyC (Set.OrdConnected.out inferInstance hxC z.2 ⟨hx, hy⟩)

/-- **Acyclicity from the fibres.**  If every fibre of a monotone map `w` on a convex set `C` is
acyclic, so is `C`. -/
theorem isAcyclic_of_fibres (hd : d ∘ₗ d = 0) {Q : Type*} [PartialOrder Q] [Fintype Q]
    {w : P → Q} (hw : Monotone w) {C : Set P} [C.OrdConnected]
    (hfib : ∀ q, IsAcyclic pos d (C ∩ w ⁻¹' {q})) : IsAcyclic pos d C := by
  classical
  suffices key : ∀ (s : Finset Q), (∀ q ∈ s, ∀ r, q ≤ r → r ∈ s) →
      ∀ v, part pos d C v = 0 → (∀ x : {x // pos x ∈ C}, w (pos x.1) ∉ s → v x = 0) →
        v ∈ LinearMap.range (part pos d C) from
    fun v hv => key Finset.univ (fun _ _ _ _ => Finset.mem_univ _) v hv
      fun x hx => absurd (Finset.mem_univ _) hx
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hup v hv hsupp
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [show v = 0 from Finsupp.ext fun x => hsupp x (Finset.notMem_empty _)]
      exact zero_mem _
    obtain ⟨q, hq, hmin⟩ := s.exists_minimal hne
    set Φ := C ∩ w ⁻¹' {q} with hΦ
    have hlow : ∀ x, w (pos x) ≤ q → w (pos x) ≠ q → extend pos C v x = 0 := by
      intro x hx hxq
      by_cases hxC : pos x ∈ C
      · refine (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective v
          ⟨x, hxC⟩).trans (hsupp _ fun hmem => hxq ?_)
        exact le_antisymm hx (hmin hmem hx)
      · exact extend_apply_of_notMem v hxC
    have hcyc : part pos d Φ (restrict pos Φ (extend pos C v)) = 0 := by
      refine Finsupp.ext fun z => ?_
      change d (extend pos Φ (restrict pos Φ (extend pos C v))) z.1 = 0
      rw [apply_congr hmono (v' := extend pos C v) fun x hx => ?_]
      · exact DFunLike.congr_fun hv (⟨z.1, z.2.1⟩ : {x // pos x ∈ C})
      · by_cases hxΦ : pos x ∈ Φ
        · exact Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
            (restrict pos Φ (extend pos C v)) ⟨x, hxΦ⟩
        · rw [extend_apply_of_notMem _ hxΦ]
          by_cases hxq : w (pos x) = q
          · exact (extend_apply_of_notMem v fun hxC => hxΦ ⟨hxC, hxq⟩).symm
          · exact (hlow x ((hw hx).trans_eq z.2.2) hxq).symm
    obtain ⟨u, hu⟩ := hfib q hcyc
    set u' := restrict pos C (extend pos Φ u) with hu'
    have hu'' : extend pos C u' = extend pos Φ u :=
      extend_restrict fun x hx => extend_apply_of_notMem u fun hxΦ => hx hxΦ.1
    have hrest : v - part pos d C u' ∈ LinearMap.range (part pos d C) := by
      refine ih (s.erase q) (Finset.erase_ssubset hq) (fun r hr t hrt => ?_) _
        (by rw [map_sub, hv, part_part hmono hd, sub_zero]) fun x hx => ?_
      · rw [Finset.mem_erase] at hr ⊢
        refine ⟨fun htq => hr.1 ?_, hup r hr.2 t hrt⟩
        exact le_antisymm (htq ▸ hrt) (hmin hr.2 (htq ▸ hrt))
      · rw [Finsupp.sub_apply, sub_eq_zero]
        change v x = d (extend pos C u') x.1
        rw [hu'']
        by_cases hxq : w (pos x.1) = q
        · exact ((DFunLike.congr_fun hu (⟨x.1, x.2, hxq⟩ : {y // pos y ∈ Φ})).trans
            (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective v x)).symm
        · rw [hsupp x fun hm => hx (Finset.mem_erase.2 ⟨hxq, hm⟩)]
          refine (apply_eq_zero hmono fun y hy => extend_apply_of_notMem u fun hyΦ => ?_).symm
          exact hx (Finset.mem_erase.2 ⟨hxq, hup q hq _ ((Eq.ge hyΦ.2).trans (hw hy))⟩)
    simpa using add_mem hrest (LinearMap.mem_range_self (part pos d C) u')

/-- Splitting a value of `d` over a convex set divided into two parts. -/
theorem apply_split {A B : Set P} (hdis : Disjoint A B) {v : X →₀ ZMod 2} {z : X}
    (hv : ∀ x, pos x ≤ pos z → pos x ∉ A → pos x ∉ B → v x = 0) :
    d v z = d (extend pos A (restrict pos A v)) z + d (extend pos B (restrict pos B v)) z := by
  rw [← Finsupp.add_apply, ← map_add]
  refine apply_congr hmono fun x hx => ?_
  rw [Finsupp.add_apply]
  by_cases hA : pos x ∈ A
  · rw [extend_apply_of_notMem _ (Set.disjoint_left.1 hdis hA), add_zero]
    exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
      (restrict pos A v) ⟨x, hA⟩).symm
  · rw [extend_apply_of_notMem _ hA, zero_add]
    by_cases hB : pos x ∈ B
    · exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
        (restrict pos B v) ⟨x, hB⟩).symm
    · rw [extend_apply_of_notMem _ hB, hv x hx hA hB]

/-- For a convex set divided into a lower part `A` and an upper part `B`, the component of `d`
from `A` to `B` is a chain map. -/
theorem connecting_comm (hd : d ∘ₗ d = 0) {A B : Set P} (hdis : Disjoint A B)
    (hconv : (A ∪ B).OrdConnected) :
    component pos d A B ∘ₗ part pos d A = part pos d B ∘ₗ component pos d A B := by
  refine LinearMap.ext fun a => Finsupp.ext fun z => ?_
  have h0 : d (d (extend pos A a)) z.1 = 0 :=
    DFunLike.congr_fun (LinearMap.congr_fun hd (extend pos A a)) z.1
  rw [apply_split hmono hdis fun x hx hxA hxB => apply_eq_zero hmono fun y hy =>
    extend_apply_of_notMem a fun hyA => (hconv.out (Or.inl hyA) (Or.inr z.2) ⟨hy, hx⟩).elim
      hxA hxB] at h0
  change d (extend pos A (restrict pos A (d (extend pos A a)))) z.1 =
    d (extend pos B (restrict pos B (d (extend pos A a)))) z.1
  exact sub_eq_zero.1 (by rw [ZModModule.sub_eq_add]; exact h0)

/-- **The connecting isomorphism.**  A convex acyclic set divided into `A` and `B`, no position of
`B` lying below one of `A`, identifies the homologies of `A` and `B`. -/
theorem connecting_bijective (hd : d ∘ₗ d = 0) {A B : Set P} (hdis : Disjoint A B)
    (hconv : (A ∪ B).OrdConnected) (hup : ∀ a ∈ A, ∀ b ∈ B, ¬ b ≤ a)
    (hac : IsAcyclic pos d (A ∪ B)) :
    Function.Bijective (homologyMap (component pos d A B)
      (connecting_comm hmono hd hdis hconv)) := by
  have hBA : ∀ b (z : {x // pos x ∈ A}), d (extend pos B b) z.1 = 0 := fun b z =>
    apply_eq_zero hmono fun x hx => extend_apply_of_notMem b fun hxB => hup _ z.2 _ hxB hx
  have key : ∀ a b, part pos d (A ∪ B)
      (restrict pos (A ∪ B) (extend pos A a + extend pos B b)) =
        restrict pos (A ∪ B) (extend pos A (part pos d A a) +
          extend pos B (component pos d A B a + part pos d B b)) := by
    intro a b
    have hE : extend pos (A ∪ B) (restrict pos (A ∪ B) (extend pos A a + extend pos B b)) =
        extend pos A a + extend pos B b := extend_restrict fun x hx => by
      rw [Finsupp.add_apply, extend_apply_of_notMem a fun h => hx (Or.inl h),
        extend_apply_of_notMem b fun h => hx (Or.inr h), add_zero]
    refine Finsupp.ext fun z => ?_
    change d (extend pos (A ∪ B) (restrict pos (A ∪ B) (extend pos A a + extend pos B b))) z.1 =
      (extend pos A (part pos d A a) +
        extend pos B (component pos d A B a + part pos d B b) : X →₀ ZMod 2) z.1
    rw [hE, map_add, Finsupp.add_apply, Finsupp.add_apply]
    rcases z.2 with hz | hz
    · rw [extend_apply_of_notMem _ (Set.disjoint_left.1 hdis hz), add_zero, hBA b ⟨z.1, hz⟩,
        add_zero]
      exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
        (part pos d A a) ⟨z.1, hz⟩).symm
    · rw [extend_apply_of_notMem _ (Set.disjoint_right.1 hdis hz), zero_add]
      exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
        (component pos d A B a + part pos d B b) ⟨z.1, hz⟩).symm
  have split : ∀ a b, restrict pos A (extend pos A a + extend pos B b) = a ∧
      restrict pos B (extend pos A a + extend pos B b) = b := by
    refine fun a b => ⟨?_, ?_⟩ <;> rw [map_add, restrict_extend]
    · rw [add_eq_left]
      exact Finsupp.ext fun z => extend_apply_of_notMem b (Set.disjoint_left.1 hdis z.2)
    · rw [add_eq_right]
      exact Finsupp.ext fun z => extend_apply_of_notMem a (Set.disjoint_right.1 hdis z.2)
  have solve : ∀ a b, part pos d A a = 0 → component pos d A B a + part pos d B b = 0 →
      ∃ a' b', part pos d A a' = a ∧ component pos d A B a' + part pos d B b' = b := by
    intro a b ha hb
    obtain ⟨u, hu⟩ := hac (x := restrict pos (A ∪ B) (extend pos A a + extend pos B b))
      (by rw [LinearMap.mem_ker, key, ha, hb]; simp)
    set U := extend pos (A ∪ B) u
    have hU : U = extend pos A (restrict pos A U) + extend pos B (restrict pos B U) := by
      refine Finsupp.ext fun x => ?_
      rw [Finsupp.add_apply]
      by_cases hA : pos x ∈ A
      · rw [extend_apply_of_notMem _ (Set.disjoint_left.1 hdis hA), add_zero]
        exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
          (restrict pos A U) ⟨x, hA⟩).symm
      · rw [extend_apply_of_notMem _ hA, zero_add]
        by_cases hB : pos x ∈ B
        · exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
            (restrict pos B U) ⟨x, hB⟩).symm
        · rw [extend_apply_of_notMem _ hB]
          exact extend_apply_of_notMem u fun h => h.elim hA hB
    have hk := key (restrict pos A U) (restrict pos B U)
    rw [← hU, restrict_extend, hu] at hk
    have hext : ∀ a b, extend pos (A ∪ B)
        (restrict pos (A ∪ B) (extend pos A a + extend pos B b)) =
          extend pos A a + extend pos B b := fun a b => extend_restrict fun x hx => by
      rw [Finsupp.add_apply, extend_apply_of_notMem a fun h => hx (Or.inl h),
        extend_apply_of_notMem b fun h => hx (Or.inr h), add_zero]
    have hk' := congrArg (extend pos (A ∪ B)) hk
    rw [hext, hext] at hk'
    exact ⟨_, _, ((congrArg (restrict pos A) hk').trans (split _ _).1).symm.trans (split a b).1,
      ((congrArg (restrict pos B) hk').trans (split _ _).2).symm.trans (split a b).2⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨⟨a, ha⟩, rfl⟩ := homologyMk_surjective _ x
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at hx
    obtain ⟨b, hb⟩ := hx
    obtain ⟨a', -, ha', -⟩ := solve a b ha (by rw [hb]; exact ZModModule.add_self _)
    exact homologyMk_eq_zero_iff.2 ⟨a', ha'⟩
  · obtain ⟨⟨b, hb⟩, rfl⟩ := homologyMk_surjective _ y
    rw [LinearMap.mem_ker] at hb
    obtain ⟨a', b', ha', hb'⟩ := solve 0 b (map_zero _) (by rw [map_zero, zero_add, hb])
    refine ⟨homologyMk _ ⟨a', ha'⟩, ?_⟩
    rw [homologyMap_homologyMk, homologyMk_eq_iff]
    refine ⟨b', ?_⟩
    change part pos d B b' = component pos d A B a' - b
    rw [← hb', sub_add_cancel_left, ZModModule.neg_eq_self]

omit hmono

section Cube

variable {l : ℕ}

/-- The vertices of `{0, 1, ∞}^l`, with `2` for `∞`, whose first `k` coordinates are `0` or `1`
and whose other coordinates are `∞`. -/
def stage (l k : ℕ) : Set (Fin l → Fin 3) :=
  {I | ∀ i : Fin l, ((i : ℕ) < k → I i ≠ 2) ∧ (k ≤ (i : ℕ) → I i = 2)}

/-- The vertices of the stages `k` and `k + 1` together: the `k`-th coordinate is free. -/
def freeStage (l k : ℕ) : Set (Fin l → Fin 3) :=
  {I | ∀ i : Fin l, ((i : ℕ) < k → I i ≠ 2) ∧ (k < (i : ℕ) → I i = 2)}

/-- The stages are convex. -/
theorem ordConnected_freeStage (k : ℕ) : (freeStage l k).OrdConnected := by
  refine ⟨fun a ha b hb c hc i => ⟨fun hi hci => ?_, fun hi => ?_⟩⟩
  · have h1 := hc.2 i
    have h2 := (hb i).1 hi
    rw [hci] at h1
    exact h2 (le_antisymm (Fin.le_last _) h1)
  · have h1 := hc.1 i
    rw [(ha i).2 hi] at h1
    exact le_antisymm (Fin.le_last _) h1

/-- The stage `k + 1` and the stage `k` make up the free stage `k`. -/
theorem stage_succ_union (k : Fin l) : stage l (k + 1) ∪ stage l k = freeStage l k := by
  ext I
  constructor
  · rintro (h | h) <;> intro i <;> obtain ⟨h1, h2⟩ := h i
    · exact ⟨fun hi => h1 (by omega), fun hi => h2 (by omega)⟩
    · exact ⟨h1, fun hi => h2 hi.le⟩
  · intro h
    by_cases hk : I k = 2
    · refine Or.inr fun i => ⟨(h i).1, fun hi => ?_⟩
      rcases hi.lt_or_eq with hi | hi
      · exact (h i).2 hi
      · rwa [← Fin.ext hi]
    · refine Or.inl fun i => ⟨fun hi => ?_, fun hi => (h i).2 (by omega)⟩
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | hi
      · exact (h i).1 hi
      · rwa [Fin.ext hi]

/-- Consecutive stages are disjoint. -/
theorem disjoint_stage (k : Fin l) : Disjoint (stage l (k + 1)) (stage l k) :=
  Set.disjoint_left.2 fun _ h h' => (h k).1 (Nat.lt_succ_self _) ((h' k).2 le_rfl)

variable {pos : X → Fin l → Fin 3}

/-- **The induction over the cube.**  Let a differential on generators with positions in
`{0, 1, ∞}^l` not lower positions.  Suppose that for every `k` and every vertex `J` with the
coordinates before `k` in `{0, 1}` and those after `k` equal to `∞`, the complex on the three
vertices that agree with `J` off `k` is acyclic.  Then the cube `{0, 1}^l` has the homology of the
vertex `(∞, …, ∞)`. -/
theorem nonempty_cube_homology_equiv {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
    (hd : d ∘ₗ d = 0) (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
    (hline : ∀ (k : Fin l) (J : Fin l → Fin 3), (∀ i, i < k → J i ≠ 2) →
      (∀ i, k < i → J i = 2) → IsAcyclic pos d {I | ∀ i, i ≠ k → I i = J i}) :
    Nonempty (differentialHomology (part pos d {I | ∀ i, I i ≠ 2}) ≃ₗ[ZMod 2]
      differentialHomology (part pos d {fun _ => 2})) := by
  suffices h : ∀ k ≤ l, Nonempty (differentialHomology (part pos d (stage l k)) ≃ₗ[ZMod 2]
      differentialHomology (part pos d (stage l 0))) by
    have h1 : stage l l = {I | ∀ i, I i ≠ 2} := by
      ext I
      exact ⟨fun hI i => (hI i).1 i.2, fun hI i => ⟨fun _ => hI i, fun hi => absurd i.2 hi.not_gt⟩⟩
    have h0 : stage l 0 = {fun _ => 2} := by
      ext I
      refine ⟨fun hI => funext fun i => (hI i).2 i.1.zero_le, ?_⟩
      rintro rfl i
      exact ⟨fun hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
    rw [← h1, ← h0]
    exact h l le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨LinearEquiv.refl _ _⟩
  | succ k ih =>
    let k' : Fin l := ⟨k, hk⟩
    obtain ⟨e⟩ := ih (by omega)
    have hconv : (stage l (k + 1) ∪ stage l k).OrdConnected := by
      rw [stage_succ_union k']
      exact ordConnected_freeStage k
    have hup : ∀ a ∈ stage l (k + 1), ∀ b ∈ stage l k, ¬ b ≤ a := by
      intro a ha b hb hle
      have h1 := hle k'
      rw [(hb k').2 le_rfl] at h1
      exact (ha k').1 (Nat.lt_succ_self _) (le_antisymm (Fin.le_last _) h1)
    have := hconv
    have hac : IsAcyclic pos d (stage l (k + 1) ∪ stage l k) := by
      refine isAcyclic_of_fibres hmono hd (w := fun I => Function.update I k' 0) ?_ fun q => ?_
      · intro I I' hII i
        rcases eq_or_ne i k' with rfl | hi
        · simp
        · simpa [Function.update_of_ne hi] using hII i
      · rcases Set.eq_empty_or_nonempty ((stage l (k + 1) ∪ stage l k) ∩
            (fun I => Function.update I k' 0) ⁻¹' {q}) with he | ⟨J, hJ, hJq⟩
        · intro v _
          rw [show v = 0 from Finsupp.ext fun x =>
            absurd x.2 (Set.eq_empty_iff_forall_notMem.1 he _)]
          exact zero_mem _
        · rw [stage_succ_union k'] at hJ ⊢
          convert hline k' J (fun i hi => (hJ i).1 hi) (fun i hi => (hJ i).2 hi) using 1
          ext I
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq] at hJq ⊢
          constructor
          · rintro ⟨-, hI⟩ i hi
            simpa [Function.update_of_ne hi] using congrFun (hI.trans hJq.symm) i
          · intro hI
            refine ⟨fun i => ?_, hJq ▸ funext fun i => ?_⟩
            · refine ⟨fun hi => ?_, fun hi => ?_⟩
              · rw [hI i (Fin.ne_of_lt hi)]; exact (hJ i).1 hi
              · rw [hI i (Fin.ne_of_gt hi)]; exact (hJ i).2 hi
            · rcases eq_or_ne i k' with rfl | hi
              · simp
              · simp [Function.update_of_ne hi, hI i hi]
    exact ⟨(LinearEquiv.ofBijective _
      (connecting_bijective hmono hd (disjoint_stage k') hconv hup hac)).trans e⟩

end Cube

end FloerAnalysis.CubeComplex
