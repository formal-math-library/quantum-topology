/-
Parity subgroups of the stabiliser of a core.
-/
import Canon.Lemmas.CubeComplex.Filling.Labelling
import Canon.Lemmas.CubeComplex.Filling.Prepare
import Canon.Lemmas.CubeComplex.Filling.Regions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Parity subgroups

A subgroup sorts the hyperplanes into orbits. Two vertices are evenly apart when every orbit has
an even number of members separating them, and the parity subgroup consists of the elements that
move every vertex evenly.

In a prepared system let a subgroup tell the vertices of a core apart by their regions, and let
each of its orbits in the stabiliser of the core that separates two vertices of the core oddly
have a member near one of them. Then an element of the parity subgroup takes one vertex near the
other. The reason is that outside the few classes
met near the two vertices the chain of regions of a class then has zero boundary modulo two, so
its ends are translates; the few classes left are flipped away, and an element moving a vertex a
little crosses at most one orbit of each class near it, hence that one evenly as well.

## Main results

* `CubeComplex.HalfspaceSystem.parityKernel`: the parity subgroup.
* `CubeComplex.Filling.Setting.IsPrepared.exists_mem_parityKernel`: the key lemma.
-/

open MulAction

open scoped Classical

universe u

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} (X : HalfspaceSystem V P)

/-- The parity of the number of hyperplanes of a set separating two vertices. -/
noncomputable def parityBetween (s : Set P) (u v : V) : ZMod 2 :=
  {q | q ∈ s ∧ X.side q u ≠ X.side q v}.ncard

variable {X}

theorem finite_setOf_mem_side_ne (s : Set P) (u v : V) :
    {q | q ∈ s ∧ X.side q u ≠ X.side q v}.Finite :=
  (X.finite_separating u v).subset fun _ h => h.2

theorem parityBetween_comm (s : Set P) (u v : V) :
    X.parityBetween s u v = X.parityBetween s v u := by
  simp only [parityBetween, ne_comm]

@[simp]
theorem parityBetween_self (s : Set P) (u : V) : X.parityBetween s u u = 0 := by
  simp [parityBetween]

/-- Parities add up. -/
theorem parityBetween_add (s : Set P) (u v w : V) :
    X.parityBetween s u v + X.parityBetween s v w = X.parityBetween s u w := by
  let A := {q | q ∈ s ∧ X.side q u ≠ X.side q v}
  let B := {q | q ∈ s ∧ X.side q v ≠ X.side q w}
  have hA : A.Finite := finite_setOf_mem_side_ne s u v
  have hB : B.Finite := finite_setOf_mem_side_ne s v w
  have hset : {q | q ∈ s ∧ X.side q u ≠ X.side q w} = (A \ B) ∪ (B \ A) := by
    ext q
    simp only [A, B, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases hq : q ∈ s <;>
      cases X.side q u <;> cases X.side q v <;> cases X.side q w <;> simp [hq]
  simp only [parityBetween, hset, Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]
  change (A.ncard : ZMod 2) + (B.ncard : ZMod 2) = _
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA,
    ← Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB, Set.inter_comm B A]
  push_cast
  linear_combination CharTwo.add_self_eq_zero ((A ∩ B).ncard : ZMod 2)

/-- An odd set has a member separating the two vertices. -/
theorem exists_mem_of_parityBetween_ne_zero {s : Set P} {u v : V}
    (h : X.parityBetween s u v ≠ 0) : ∃ q ∈ s, X.side q u ≠ X.side q v := by
  by_contra hno
  push Not at hno
  refine h ?_
  have : {q | q ∈ s ∧ X.side q u ≠ X.side q v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun q hq => hq.2 (hno q hq.1)
  simp [parityBetween, this]

variable [Group G] [MulAction G P]

/-- A subgroup permutes each of its orbits. -/
theorem smul_mem_orbit_iff_of_mem {Q : Subgroup G} {e : G} (he : e ∈ Q) {p q : P} :
    e • q ∈ orbit Q p ↔ q ∈ orbit Q p := by
  rw [← orbit_eq_iff, show e • q = (⟨e, he⟩ : Q) • q from rfl, orbit_smul, orbit_eq_iff]

/-- A sum over the separating members of an invariant set of an invariant function vanishes when
every orbit in the set is crossed evenly. -/
theorem sum_separating_eq_zero {Q : Subgroup G} {s : Set P}
    (hs : ∀ g ∈ Q, ∀ p ∈ s, g • p ∈ s) {c : P → ZMod 2} (hc : ∀ g ∈ Q, ∀ p ∈ s, c (g • p) = c p)
    {u v : V} (h : ∀ p ∈ s, X.parityBetween (orbit Q p) u v = 0) :
    ∑ q ∈ (finite_setOf_mem_side_ne (X := X) s u v).toFinset, c q = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun q hq => Finset.mem_image_of_mem (fun q : P => orbit Q q) hq) c]
  refine Finset.sum_eq_zero fun o ho => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ho
  have hps := ((Set.Finite.mem_toFinset _).1 hp).1
  rw [Finset.sum_congr rfl fun q hq => ?_, Finset.sum_const (b := c p), nsmul_eq_mul]
  · have hset : ((finite_setOf_mem_side_ne (X := X) s u v).toFinset.filter
        fun q => orbit Q q = orbit Q p : Set P) =
        {q | q ∈ orbit Q p ∧ X.side q u ≠ X.side q v} := by
      ext q
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, orbit_eq_iff]
      refine ⟨fun hq => ⟨hq.2, hq.1.2⟩, fun hq => ⟨⟨?_, hq.2⟩, hq.1⟩⟩
      obtain ⟨g, rfl⟩ := hq.1
      exact hs g g.2 p hps
    rw [← Set.ncard_coe_finset, hset]
    change X.parityBetween (orbit Q p) u v * c p = 0
    rw [h p hps, zero_mul]
  · obtain ⟨g, rfl⟩ := orbit_eq_iff.1 (Finset.mem_filter.1 hq).2
    exact hc g g.2 p hps

/-- An invariant set crossed evenly in every orbit is crossed evenly. -/
theorem parityBetween_eq_zero_of_orbits {Q : Subgroup G} {s : Set P}
    (hs : ∀ g ∈ Q, ∀ p ∈ s, g • p ∈ s) {u v : V}
    (h : ∀ p ∈ s, X.parityBetween (orbit Q p) u v = 0) : X.parityBetween s u v = 0 := by
  have := sum_separating_eq_zero hs (c := fun _ => 1) (fun _ _ _ _ => rfl) h
  rwa [Finset.sum_const, nsmul_one, ← Set.ncard_eq_toFinset_card _ (finite_setOf_mem_side_ne _ _ _)]
    at this

variable [MulAction G V]

variable (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
include hstep

/-- Parities are carried by the action. -/
theorem parityBetween_smul (g : G) {s t : Set P} (hst : ∀ q, g • q ∈ t ↔ q ∈ s) (u v : V) :
    X.parityBetween t (g • u) (g • v) = X.parityBetween s u v := by
  have : {q | q ∈ t ∧ X.side q (g • u) ≠ X.side q (g • v)} =
      (g • ·) '' {q | q ∈ s ∧ X.side q u ≠ X.side q v} := by
    ext q
    refine ⟨fun hq => ⟨g⁻¹ • q, ⟨(hst _).1 (by simpa using hq.1), fun e => hq.2 ?_⟩,
      smul_inv_smul g q⟩, ?_⟩
    · simpa using (side_smul_eq_iff hstep g (g⁻¹ • q) u v).2 e
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hst p).2 hp.1, fun e => hp.2 ((side_smul_eq_iff hstep g p u v).1 e)⟩
  rw [parityBetween, this, Set.ncard_image_of_injective _ (MulAction.injective g), parityBetween]

omit hstep

variable (X) in
/-- The elements of a subgroup moving every vertex across an even number of hyperplanes of each
of its orbits. -/
def parityKernel (Q : Subgroup G) : Subgroup G where
  carrier := {e | e ∈ Q ∧ ∀ (p : P) (v : V), X.parityBetween (orbit Q p) v (e • v) = 0}
  one_mem' := ⟨one_mem Q, fun p v => by simp⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun p v => by
    rw [← parityBetween_add _ v (b • v), hb.2, mul_smul, ha.2, add_zero]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun p v => by
    have := ha.2 p (a⁻¹ • v)
    rwa [smul_inv_smul, parityBetween_comm] at this⟩

theorem parityKernel_le (Q : Subgroup G) : X.parityKernel Q ≤ Q := fun _ h => h.1

include hstep

/-- The parity of a translation does not depend on the vertex. -/
theorem parityBetween_orbit_smul_eq {Q : Subgroup G} {e : G} (he : e ∈ Q) (p : P) (u v : V) :
    X.parityBetween (orbit Q p) u (e • u) = X.parityBetween (orbit Q p) v (e • v) := by
  have h : X.parityBetween (orbit Q p) (e • v) (e • u) = X.parityBetween (orbit Q p) v u :=
    parityBetween_smul hstep e (fun q => smul_mem_orbit_iff_of_mem he) v u
  rw [← parityBetween_add _ u v (e • u), ← parityBetween_add _ v (e • v) (e • u), h,
    parityBetween_comm _ v u, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

/-- It is enough to move one vertex evenly. -/
theorem mem_parityKernel {Q : Subgroup G} {e : G} (he : e ∈ Q) (u : V)
    (h : ∀ p : P, X.parityBetween (orbit Q p) u (e • u) = 0) : e ∈ X.parityKernel Q :=
  ⟨he, fun p v => (parityBetween_orbit_smul_eq hstep he p v u).trans (h p)⟩

/-- Parity subgroups are carried by conjugation. -/
theorem conj_mem_parityKernel {Q Q' : Subgroup G} (g : G)
    (hQ : ∀ h, g * h * g⁻¹ ∈ Q' ↔ h ∈ Q) {e : G} (he : e ∈ X.parityKernel Q) :
    g * e * g⁻¹ ∈ X.parityKernel Q' := by
  refine ⟨(hQ e).2 he.1, fun p v => ?_⟩
  have hst : ∀ q, g • q ∈ orbit Q' p ↔ q ∈ orbit Q (g⁻¹ • p) := fun q => by
    constructor
    · rintro ⟨⟨h, hh⟩, hq⟩
      have hq' : h • p = g • q := hq
      refine ⟨⟨g⁻¹ * h * g, (hQ _).1 (by simpa [mul_assoc] using hh)⟩, ?_⟩
      change (g⁻¹ * h * g) • g⁻¹ • p = q
      rw [mul_smul, smul_inv_smul, mul_smul, hq', inv_smul_smul]
    · rintro ⟨⟨h, hh⟩, rfl⟩
      refine ⟨⟨g * h * g⁻¹, (hQ h).2 hh⟩, ?_⟩
      change (g * h * g⁻¹) • p = g • h • g⁻¹ • p
      rw [mul_smul, mul_smul]
  have := parityBetween_smul hstep g hst (g⁻¹ • v) (e • g⁻¹ • v)
  rw [smul_inv_smul, he.2, ← mul_smul, ← mul_smul] at this
  exact this

/-- The parity subgroup has finite index when the hyperplanes separating a vertex from its
translates lie in finitely many orbits. -/
theorem relIndex_parityKernel_ne_zero {Q : Subgroup G} (u : V) {C : Set P} (hC : C.Finite)
    (hcover : ∀ e ∈ Q, ∀ q, X.side q u ≠ X.side q (e • u) → ∃ c ∈ C, q ∈ orbit Q c) :
    (X.parityKernel Q).relIndex Q ≠ 0 := by
  have := hC.to_subtype
  let φ : Q →* Multiplicative (C → ZMod 2) := MonoidHom.mk'
    (fun e => Multiplicative.ofAdd fun c => X.parityBetween (orbit Q (c : P)) u ((e : G) • u))
    fun a b => by
      refine congrArg Multiplicative.ofAdd (funext fun c => ?_)
      simp only [Pi.add_apply, toAdd_ofAdd]
      rw [Subgroup.coe_mul, mul_smul, ← parityBetween_add _ u ((a : G) • u),
        parityBetween_smul hstep (a : G) (fun q => smul_mem_orbit_iff_of_mem a.2) u ((b : G) • u)]
  have hker : φ.ker ≤ (X.parityKernel Q).subgroupOf Q := fun e he => by
    refine mem_parityKernel hstep e.2 u fun p => ?_
    by_contra hne
    obtain ⟨q, hq, hside⟩ := exists_mem_of_parityBetween_ne_zero hne
    obtain ⟨c, hc, hqc⟩ := hcover e e.2 q hside
    rw [← orbit_eq_iff.2 hq, orbit_eq_iff.2 hqc] at hne
    exact hne (congrFun (Multiplicative.ofAdd.injective he) ⟨c, hc⟩)
  have : φ.ker.FiniteIndex := ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  exact fun h => Subgroup.FiniteIndex.index_ne_zero (H := φ.ker)
    (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le hker))

omit hstep

end CubeComplex.HalfspaceSystem

namespace CubeComplex.Filling.Setting.IsPrepared

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R : ℕ} (hS : S.IsPrepared G δ B R)
include hS

theorem orbit_subset_classSet {Q : Subgroup G} {p : P} {n : ℕ} (hp : p ∈ S.classSet n) :
    orbit Q p ⊆ S.classSet n := by
  rintro _ ⟨g, rfl⟩
  exact hS.smul_mem_classSet (g : G) hp

/-- When every orbit in a class is crossed evenly between two vertices, their regions off the
class are translates of each other. -/
theorem exists_regionOf_eq_of_parity {U Q : Subgroup G} (hQU : Q ≤ U) {n : ℕ} {u v : V}
    (h : ∀ p ∈ S.classSet n, S.X.parityBetween (orbit Q p) u v = 0) :
    ∃ g ∈ U, S.X.regionOf (S.classSet n) (g • u) = S.X.regionOf (S.classSet n) v := by
  set O := S.classSet n
  have hstep : ∀ (g : G) {v p w}, S.X.Step v p w → S.X.Step (g • v) (g • p) (g • w) :=
    fun g {_ _ _} h => hS.smul_step g h
  have hOG : ∀ g : G, ∀ p ∈ O, g • p ∈ O := fun g p hp => hS.smul_mem_classSet g hp
  have hO : ∀ p ∈ O, ∀ q ∈ O, ¬S.X.Crosses p q := fun p hp q hq => hS.not_crosses hp hq
  let f : V → ZMod 2 := fun x => if ∃ g ∈ U, S.X.regionOf O (g • u) = S.X.regionOf O x then 1 else 0
  have hf : ∀ {x y}, S.X.regionOf O x = S.X.regionOf O y → f x = f y := fun e => by
    simp only [f, e]
  have hfU : ∀ k ∈ U, ∀ x, f (k • x) = f x := fun k hk x => by
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨g, hg, e⟩
      refine ⟨k⁻¹ * g, mul_mem (inv_mem hk) hg, ?_⟩
      rw [← regionOf_smul_eq_iff hstep hOG k, ← mul_smul, mul_inv_cancel_left, e]
    · rintro ⟨g, hg, e⟩
      exact ⟨k * g, mul_mem hk hg, by rw [mul_smul, regionOf_smul_eq_iff hstep hOG k, e]⟩
  let c : P → ZMod 2 := fun p =>
    if h : ∃ a b, S.X.Step a p b then f h.choose + f h.choose_spec.choose else 0
  have hc : ∀ {a b p}, p ∈ O → S.X.Step a p b → c p = f a + f b := by
    intro a b p hp hs
    have hex : ∃ a b, S.X.Step a p b := ⟨a, b, hs⟩
    simp only [c, dif_pos hex]
    have hs' := hex.choose_spec.choose_spec
    generalize hex.choose = a', hex.choose_spec.choose = b' at hs'
    by_cases hside : S.X.side p a' = S.X.side p a
    · obtain ⟨h₁, h₂⟩ := regionOf_eq_of_steps hO hp hs' hs hside
      rw [hf h₁, hf h₂]
    · obtain ⟨h₁, h₂⟩ := regionOf_eq_of_steps hO hp hs' hs.symm <| by
        rw [Bool.eq_not_of_ne hside, Bool.eq_not_of_ne (Ne.symm hs.side_ne)]
      rw [hf h₁, hf h₂, add_comm]
  have hcQ : ∀ g ∈ Q, ∀ p ∈ O, c (g • p) = c p := by
    intro g hg p hp
    by_cases hex : ∃ a b, S.X.Step a p b
    · obtain ⟨a, b, hs⟩ := hex
      rw [hc hp hs, hc (hOG g p hp) (hstep g hs), hfU g (hQU hg), hfU g (hQU hg)]
    · have : ¬∃ a b, S.X.Step a (g • p) b := fun ⟨a, b, hs⟩ =>
        hex ⟨g⁻¹ • a, g⁻¹ • b, by simpa using hstep g⁻¹ hs⟩
      simp only [c, dif_neg hex, dif_neg this]
  have hsum : ∀ {x y : V} {l : List P}, S.X.IsPath x l y →
      f x + f y = ((l.filter (· ∈ O)).map c).sum := by
    intro x y l hl
    induction hl with
    | nil => simp [CharTwo.add_self_eq_zero]
    | @cons a b w p l hs _ ih =>
      by_cases hp : p ∈ O
      · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.sum_cons, ← ih,
          hc hp hs, add_assoc, ← add_assoc (f b), CharTwo.add_self_eq_zero, zero_add]
      · rw [List.filter_cons_of_neg (by simpa using hp), ← ih, hf (regionOf_eq_of_step hp hs)]
  obtain ⟨l, hl, hnd⟩ := S.X.exists_geodesic u v
  have hzero : f u + f v = 0 := by
    rw [hsum hl, ← List.sum_toFinset _ (hnd.filter _)]
    refine Eq.trans (Finset.sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl)
      (sum_separating_eq_zero (fun g _ p hp => hOG g p hp) hcQ h)
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨fun hq => ⟨hq.2, hl.side_ne_of_mem hnd hq.1⟩,
      fun hq => ⟨by_contra fun hql => hq.2 (hl.side_eq_of_notMem hql), hq.1⟩⟩
  have hu : f u = 1 := if_pos ⟨1, one_mem U, by rw [one_smul]⟩
  by_contra hno
  rw [hu, show f v = 0 from if_neg hno, add_zero] at hzero
  exact one_ne_zero hzero

/-- Two hyperplanes of one class near one vertex are equal. -/
theorem eq_of_near {r : ℕ} (hr : 2 * r ≤ R) {u a a' c c' : V} {p q : P}
    (h : S.cls p = S.cls q) (hp : S.X.Step a p a') (ha : S.X.graph.dist u a ≤ r)
    (hq : S.X.Step c q c') (hc : S.X.graph.dist u c ≤ r) : p = q := by
  by_contra hne
  have := hS.nonempty
  have hfar := hS.far p q hne h a a' c c' hp hq
  have htri := (connected_graph (X := S.X)).dist_triangle (u := a) (v := u) (w := c)
  rw [SimpleGraph.dist_comm] at ha
  omega

/-- **The key lemma on parities.** Let `U` tell vertices of cores apart by regions, and let every
orbit of `U ⊓ stabilizer G i` that separates two vertices of the core oddly have a member within
`r` of one of them. Then an element of the parity subgroup takes one within `2 b` of the other. -/
theorem exists_mem_parityKernel {U : Subgroup G} {i : ι} {r b : ℕ}
    (hR : 2 * (r + 4 * b) ≤ R)
    (hball : ∀ x : V, {p | ∃ z z', S.X.Step z p z' ∧ S.X.graph.dist x z ≤ r}.ncard ≤ b)
    (hsep : ∀ u ∈ S.core i, ∀ v ∈ S.core i, ∀ T : Finset ℕ, T.card ≤ 2 * b →
      (∀ n ∉ T, ∃ h ∈ U,
        S.X.regionOf (S.classSet n) (h • u) = S.X.regionOf (S.classSet n) v) →
      ∃ h ∈ U ⊓ stabilizer G i, S.X.graph.dist (h • u) v ≤ 2 * b)
    {u v : V} (hu : u ∈ S.core i) (hv : v ∈ S.core i)
    (hodd : ∀ p : P, S.X.parityBetween (orbit ↥(U ⊓ stabilizer G i) p) u v ≠ 0 →
      ∃ q ∈ orbit ↥(U ⊓ stabilizer G i) p, ∃ z z', S.X.Step z q z' ∧
        (S.X.graph.dist u z ≤ r ∨ S.X.graph.dist v z ≤ r)) :
    ∃ e ∈ S.X.parityKernel (U ⊓ stabilizer G i), S.X.graph.dist (e • u) v ≤ 2 * b := by
  have := hS.nonempty
  have hstep : ∀ (g : G) {v p w}, S.X.Step v p w → S.X.Step (g • v) (g • p) (g • w) :=
    fun g {_ _ _} h => hS.smul_step g h
  set Q := U ⊓ stabilizer G i with hQ
  have hball' : ∀ x : V, {p | ∃ z z', S.X.Step z p z' ∧ S.X.graph.dist x z ≤ r}.Finite :=
    fun x => ((finite_setOf_dist_le hS.finite_next x r).biUnion fun z _ =>
      hS.finite_next z).subset fun p ⟨z, z', hs, hd⟩ => Set.mem_biUnion hd ⟨z', hs⟩
  -- outside the few classes near the two vertices the regions are translates
  let T : Finset ℕ := ((hball' u).toFinset ∪ (hball' v).toFinset).image S.cls
  have hT : T.card ≤ 2 * b := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    rw [← Set.ncard_eq_toFinset_card _ (hball' u), ← Set.ncard_eq_toFinset_card _ (hball' v)]
    have := hball u
    have := hball v
    omega
  obtain ⟨e, he, hev⟩ := hsep u hu v hv T hT fun n hn =>
    hS.exists_regionOf_eq_of_parity inf_le_left fun p hp => by
      by_contra hne
      obtain ⟨q, hq, z, z', hs, hd⟩ := hodd p hne
      refine hn (Finset.mem_image.2 ⟨q, ?_, hS.orbit_subset_classSet hp hq⟩)
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hd.imp (fun hd => ⟨z, z', hs, hd⟩) fun hd => ⟨z, z', hs, hd⟩
  refine ⟨e, mem_parityKernel hstep he u fun p => by_contra fun hne => ?_, hev⟩
  -- an odd orbit has a member near `u`
  have back : ∀ {p q : P} {z z' : V}, q ∈ orbit Q p → S.X.Step z q z' →
      S.X.graph.dist (e • u) z ≤ r + 4 * b → ∃ q ∈ orbit Q p, ∃ z z', S.X.Step z q z' ∧
        S.X.graph.dist u z ≤ r + 4 * b := fun {p q z z'} hq hs hd =>
    ⟨e⁻¹ • q, (smul_mem_orbit_iff_of_mem (inv_mem he)).2 hq, _, _, hstep e⁻¹ hs, by
      rwa [← HalfspaceSystem.dist_smul hstep e, smul_inv_smul]⟩
  have near : ∀ p, S.X.parityBetween (orbit Q p) u (e • u) ≠ 0 → ∃ q ∈ orbit Q p, ∃ z z',
      S.X.Step z q z' ∧ S.X.graph.dist u z ≤ r + 4 * b := by
    intro p hne
    have htri : ∀ z, S.X.graph.dist (e • u) z ≤ 2 * b + S.X.graph.dist v z := fun z => by
      have := (connected_graph (X := S.X)).dist_triangle (u := e • u) (v := v) (w := z)
      omega
    rw [← parityBetween_add _ u v (e • u)] at hne
    by_cases h1 : S.X.parityBetween (orbit Q p) u v = 0
    · rw [h1, zero_add] at hne
      obtain ⟨q, hq, hside⟩ := exists_mem_of_parityBetween_ne_zero hne
      obtain ⟨l, hl, hnd⟩ := S.X.exists_geodesic v (e • u)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl.mem_of_side_ne hside)
      have hlen := hl.dist_eq hnd
      obtain ⟨a, ha, hl'⟩ := hl.split
      cases hl' with
      | @cons _ c _ _ _ hs hl'' =>
        have h1 := ha.dist_le
        have h2 := htri a
        rw [SimpleGraph.dist_comm] at hlen
        simp only [List.length_append, List.length_cons] at hlen
        exact ⟨e⁻¹ • q, (smul_mem_orbit_iff_of_mem (inv_mem he)).2 hq, _, _,
          hstep e⁻¹ hs, by rw [← HalfspaceSystem.dist_smul hstep e, smul_inv_smul]; omega⟩
    · obtain ⟨q, hq, z, z', hs, hd | hd⟩ := hodd p h1
      · exact ⟨q, hq, z, z', hs, hd.trans (by omega)⟩
      · exact back hq hs ((htri z).trans (by omega))
  obtain ⟨q, hq, z, z', hs, hd⟩ := near p hne
  -- all other orbits of its class are even, and so is the class
  have hzero : S.X.parityBetween (S.classSet (S.cls p) \ orbit Q p) u (e • u) = 0 := by
    refine parityBetween_eq_zero_of_orbits (Q := Q) (fun g hg x (hx : x ∈ _ \ _) => ?_)
      fun p' hp' => by_contra fun hne' => ?_
    · exact ⟨hS.smul_mem_classSet g hx.1, fun h => hx.2 ((smul_mem_orbit_iff_of_mem hg).1 h)⟩
    obtain ⟨q', hq', w, w', hs', hd'⟩ := near p' hne'
    have hcls : S.cls q = S.cls q' := (hS.orbit_subset_classSet rfl hq).trans
      (hS.orbit_subset_classSet hp'.1 hq').symm
    obtain rfl := hS.eq_of_near hR hcls hs hd hs' hd'
    exact hp'.2 (orbit_eq_iff.1 ((orbit_eq_iff.2 hq').symm.trans (orbit_eq_iff.2 hq)))
  have htotal : S.X.parityBetween (S.classSet (S.cls p)) u (e • u) = 0 :=
    (ZMod.natCast_eq_zero_iff_even.2 (hS.even e u (S.cls p)))
  have hsub := hS.orbit_subset_classSet (Q := Q) (p := p) (n := S.cls p) rfl
  refine hne ?_
  have hunion : {q | q ∈ S.classSet (S.cls p) ∧ S.X.side q u ≠ S.X.side q (e • u)} =
      {q | q ∈ S.classSet (S.cls p) \ orbit Q p ∧ S.X.side q u ≠ S.X.side q (e • u)} ∪
      {q | q ∈ orbit Q p ∧ S.X.side q u ≠ S.X.side q (e • u)} := by
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun h => (em (q ∈ orbit Q p)).symm.imp (fun h' => ⟨⟨h.1, h'⟩, h.2⟩)
      fun h' => ⟨h', h.2⟩, fun h => h.elim (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨hsub h.1, h.2⟩⟩
  unfold parityBetween at htotal hzero ⊢
  rw [hunion, Set.ncard_union_eq (Set.disjoint_left.2 fun x hx hx' => hx.1.2 hx'.1)
    (finite_setOf_mem_side_ne _ _ _) (finite_setOf_mem_side_ne _ _ _), Nat.cast_add, hzero,
    zero_add] at htotal
  exact htotal

end CubeComplex.Filling.Setting.IsPrepared
