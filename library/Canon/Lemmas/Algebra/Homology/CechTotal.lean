/-
Acyclicity of the completed total complex of an augmented Čech complex with exact rows.
-/
import Canon.Lemmas.Algebra.Homology.CechContraction
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Order.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Completed Čech total complexes

The elements of the complexes are series `x : Π a, P a`; in region `ω` and degree `q` the
coefficient at `a` lies in `T ω q a`.  The differential is linear on the elements, and its
coefficient at `a` depends on finitely many coefficients, those in `dep a`.  For each index the
degrees that occur are bounded above.

If for each index the augmented Čech complex is exact, the completed total complex of the augmented
Čech complex is acyclic: a primitive is built upwards in the Čech length, and it is finite for
each index by the bound on the degrees.

## Main results

* `Cech.exists_total_primitive`: a total cocycle with augmentation zero has a primitive with
  augmentation zero.
* `Cech.exists_cone_primitive`: the cone of the augmentation is acyclic.
-/

noncomputable section

namespace Cech

variable {ι α Ω : Type*} [Preorder Ω] {P : α → Type*} [∀ a, AddCommGroup (P a)]

/-- The hypotheses on the complexes of series: monotone pieces, degrees bounded above for each
index, and a differential of degree one, linear and square zero on the elements, each coefficient
of which depends on finitely many. -/
structure IsLocallyFiniteComplex (T : Ω → ℤ → ∀ a, AddSubgroup (P a)) (dep : α → Finset α)
    (d : (∀ a, P a) → ∀ a, P a) : Prop where
  /-- The pieces grow with the region. -/
  mono : ∀ {ω ω'}, ω ≤ ω' → ∀ q a, T ω q a ≤ T ω' q a
  /-- The degrees are bounded above, index by index. -/
  bound : ∀ a, ∃ N : ℤ, ∀ ω q, N < q → T ω q a = ⊥
  /-- The differential has degree one. -/
  d_mem : ∀ ω q x, (∀ a, x a ∈ T ω q a) → ∀ a, d x a ∈ T ω (q + 1) a
  /-- The differential is additive. -/
  d_add : ∀ ω q x y, (∀ a, x a ∈ T ω q a) → (∀ a, y a ∈ T ω q a) → d (x + y) = d x + d y
  /-- Each coefficient depends on finitely many. -/
  d_congr : ∀ ω q x y, (∀ a, x a ∈ T ω q a) → (∀ a, y a ∈ T ω q a) →
    ∀ a, (∀ b ∈ dep a, x b = y b) → d x a = d y a
  /-- The differential squares to zero. -/
  d_d : ∀ ω q x, (∀ a, x a ∈ T ω q a) → d (d x) = 0

variable {T : Ω → ℤ → ∀ a, AddSubgroup (P a)} {dep : α → Finset α}
  {d : (∀ a, P a) → ∀ a, P a}

namespace IsLocallyFiniteComplex

variable (hT : IsLocallyFiniteComplex T dep d)
include hT

/-- The differential of zero is zero. -/
theorem d_zero (ω : Ω) : d 0 = 0 := by
  simpa using hT.d_add ω 0 0 0 (fun a => zero_mem _) fun a => zero_mem _

/-- The differential commutes with integer multiples. -/
theorem d_zsmul (ω : Ω) (q : ℤ) (x : ∀ a, P a) (hx : ∀ a, x a ∈ T ω q a) (c : ℤ) :
    d (c • x) = c • d x := by
  induction c using Int.induction_on with
  | zero => rw [zero_zsmul, zero_zsmul, hT.d_zero ω]
  | succ i ih =>
    rw [add_zsmul, one_zsmul, hT.d_add ω q ((i : ℤ) • x) x (fun a => zsmul_mem (hx a) _) hx, ih,
      add_zsmul, one_zsmul]
  | pred i ih =>
    have h := hT.d_add ω q ((-(i : ℤ) - 1) • x) x (fun a => zsmul_mem (hx a) _) hx
    rw [eq_sub_iff_add_eq.2 h.symm,
      show (-(i : ℤ) - 1) • x + x = (-(i : ℤ)) • x by rw [sub_zsmul, one_zsmul]; abel, ih,
      sub_zsmul, one_zsmul]
    abel

/-- The differential commutes with finite sums. -/
theorem d_sum (ω : Ω) (q : ℤ) {κ : Type*} (s : Finset κ) (x : κ → ∀ a, P a)
    (hx : ∀ i ∈ s, ∀ a, x i a ∈ T ω q a) : d (∑ i ∈ s, x i) = ∑ i ∈ s, d (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.d_zero ω
  | @insert i s hi ih =>
    have h' : ∀ j ∈ s, ∀ a, x j a ∈ T ω q a := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hT.d_add ω q _ _
      (hx i (Finset.mem_insert_self i s))
      (fun a => by rw [Finset.sum_apply]; exact sum_mem fun j hj => h' j hj a), ih h']

end IsLocallyFiniteComplex

/-- A family of chains, one for each index, of length `p`. -/
abbrev Family (ι : Type*) {α : Type*} (P : α → Type*) [∀ a, AddCommGroup (P a)] (p : ℕ) : Type _ :=
  ∀ a, Chain ι (P a) p

/-- The series at a tuple of a family of chains. -/
def series {p : ℕ} (b : Family ι P p) (J : Fin (p + 1) → ι) : ∀ a, P a := fun a => b a J

open scoped Classical in
/-- The differential applied to each series of a family. -/
def mapFamily (dep : α → Finset α) (d : (∀ a, P a) → ∀ a, P a) {p : ℕ} (b : Family ι P p) :
    Family ι P p :=
  fun a => Finsupp.indicator ((dep a).biUnion fun a' => (b a').support) fun J _ => d (series b J) a

variable (T) (reg : ∀ p : ℕ, (Fin (p + 1) → ι) → Ω)

/-- The series of the family lie in the pieces of degree `q` of the regions. -/
def IsFamilyOfDegree {p : ℕ} (q : ℤ) (b : Family ι P p) : Prop :=
  ∀ a J, b a J ∈ T (reg p J) q a

variable {T reg}

/-- The differential of a family, at one tuple. -/
theorem mapFamily_apply (hT : IsLocallyFiniteComplex T dep d) {p : ℕ} {q : ℤ} {b : Family ι P p}
    (hb : IsFamilyOfDegree T reg q b) (a : α) (J : Fin (p + 1) → ι) :
    mapFamily dep d b a J = d (series b J) a := by
  classical
  rw [mapFamily, Finsupp.indicator_apply]
  split_ifs with h
  · rfl
  · rw [hT.d_congr (reg p J) q (series b J) 0 (fun a' => hb a' J) (fun a' => zero_mem _) a
      fun a' ha' => Finsupp.notMem_support_iff.1 fun hs =>
        h (Finset.mem_biUnion.2 ⟨a', ha', hs⟩), hT.d_zero (reg p J)]
    rfl

/-- The differential of a family has degree one. -/
theorem IsFamilyOfDegree.mapFamily (hT : IsLocallyFiniteComplex T dep d) {p : ℕ} {q : ℤ}
    {b : Family ι P p} (hb : IsFamilyOfDegree T reg q b) :
    IsFamilyOfDegree T reg (q + 1) (mapFamily dep d b) := fun a J => by
  rw [mapFamily_apply hT hb]
  exact hT.d_mem _ q _ (fun a' => hb a' J) a

/-- The boundary at one tuple, as a finite sum over tuples and omitted places. -/
theorem boundary_apply {V : Type*} [AddCommGroup V] {p : ℕ} (f : Chain ι V (p + 1))
    (s : Finset (Fin (p + 2) → ι)) (hs : f.support ⊆ s) (i : Fin (p + 1) → ι)
    [DecidableEq ι] :
    boundary ℤ p f i = ∑ J ∈ s, ∑ r : Fin (p + 2),
      if J ∘ Fin.succAbove r = i then ((-1 : ℤ) ^ (r : ℕ)) • f J else 0 := by
  classical
  conv_lhs => rw [← f.sum_single]
  rw [Finsupp.sum, Finset.sum_subset hs fun J _ hJ => by
    rw [Finsupp.notMem_support_iff.1 hJ, Finsupp.single_zero]]
  simp [map_sum, boundary_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The differential commutes with the boundary. -/
theorem boundary_mapFamily (hT : IsLocallyFiniteComplex T dep d)
    (hreg : ∀ p (J : Fin (p + 2) → ι) r, reg (p + 1) J ≤ reg p (J ∘ Fin.succAbove r))
    {p : ℕ} {q : ℤ} {b : Family ι P (p + 1)} (hb : IsFamilyOfDegree T reg q b) (a : α)
    (i : Fin (p + 1) → ι) :
    boundary ℤ p (mapFamily dep d b a) i = d (fun a' => boundary ℤ p (b a') i) a ∧
      ∀ a', boundary ℤ p (b a') i ∈ T (reg p i) q a' := by
  classical
  have hmem : ∀ a', boundary ℤ p (b a') i ∈ T (reg p i) q a' := fun a' => by
    rw [boundary_apply (b a') _ subset_rfl]
    refine sum_mem fun J _ => sum_mem fun r _ => ?_
    split_ifs with h
    · exact zsmul_mem (hT.mono (h ▸ hreg p J r) q a' (hb a' J)) _
    · exact zero_mem _
  refine ⟨?_, hmem⟩
  let s := (dep a).biUnion fun a' => (b a').support
  let x : (Fin (p + 2) → ι) → Fin (p + 2) → ∀ a', P a' := fun J r =>
    if J ∘ Fin.succAbove r = i then ((-1 : ℤ) ^ (r : ℕ)) • series b J else 0
  have hx : ∀ J r a', x J r a' ∈ T (reg p i) q a' := fun J r a' => by
    simp only [x]
    split_ifs with h
    · exact zsmul_mem (hT.mono (h ▸ hreg p J r) q a' (hb a' J)) _
    · exact zero_mem _
  have hxs : ∀ J, ∀ a', (∑ r, x J r) a' ∈ T (reg p i) q a' := fun J a' => by
    rw [Finset.sum_apply]
    exact sum_mem fun r _ => hx J r a'
  rw [hT.d_congr (reg p i) q (fun a' => boundary ℤ p (b a') i) (∑ J ∈ s, ∑ r, x J r) hmem
    (fun a' => by rw [Finset.sum_apply]; exact sum_mem fun J _ => hxs J a') a fun a' ha' => by
      rw [boundary_apply (b a') s fun J hJ => Finset.mem_biUnion.2 ⟨a', ha', hJ⟩]
      simp only [Finset.sum_apply, x]
      refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> rfl,
    hT.d_sum _ q s _ fun J _ => hxs J, Finset.sum_apply,
    boundary_apply (mapFamily dep d b a) s (Finsupp.support_indicator_subset _ _)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hT.d_sum _ q _ _ fun r _ => hx J r, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [x]
  split_ifs with h
  · rw [hT.d_zsmul (reg (p + 1) J) q (series b J) (fun a' => hb a' J), mapFamily_apply hT hb]
    rfl
  · rw [hT.d_zero (reg p i)]
    rfl

variable (hT : IsLocallyFiniteComplex T dep d)
  (hreg : ∀ p (J : Fin (p + 2) → ι) r, reg (p + 1) J ≤ reg p (J ∘ Fin.succAbove r))
  {top : Ω} (htop : ∀ J, reg 0 J ≤ top)

/-- The augmentation commutes with the differential. -/
theorem augmentation_mapFamily (hT : IsLocallyFiniteComplex T dep d) (htop : ∀ J, reg 0 J ≤ top)
    {q : ℤ} {b : Family ι P 0} (hb : IsFamilyOfDegree T reg q b) (a : α) :
    augmentation ℤ (mapFamily dep d b a) = d (fun a' => augmentation ℤ (b a')) a ∧
      ∀ a', augmentation ℤ (b a') ∈ T top q a' := by
  classical
  have haug : ∀ {V : Type _} [AddCommGroup V] (f : Chain ι V 0) (s : Finset (Fin 1 → ι)),
      f.support ⊆ s → augmentation ℤ f = ∑ J ∈ s, f J := fun f s hs => by
    simp only [augmentation, Finsupp.lsum_apply, LinearMap.id_coe, id_eq, Finsupp.sum]
    exact Finset.sum_subset hs fun J _ hJ => Finsupp.notMem_support_iff.1 hJ
  have hmem : ∀ a', augmentation ℤ (b a') ∈ T top q a' := fun a' => by
    rw [haug _ _ subset_rfl]
    exact sum_mem fun J _ => hT.mono (htop J) q a' (hb a' J)
  refine ⟨?_, hmem⟩
  let s := (dep a).biUnion fun a' => (b a').support
  have hJ : ∀ J a', series b J a' ∈ T top q a' := fun J a' => hT.mono (htop J) q a' (hb a' J)
  rw [hT.d_congr top q (fun a' => augmentation ℤ (b a')) (∑ J ∈ s, series b J) hmem
    (fun a' => by rw [Finset.sum_apply]; exact sum_mem fun J _ => hJ J a') a fun a' ha' => by
      rw [haug _ s fun J hJ => Finset.mem_biUnion.2 ⟨a', ha', hJ⟩, Finset.sum_apply]
      rfl,
    hT.d_sum top q s _ fun J _ => hJ J, Finset.sum_apply,
    haug (mapFamily dep d b a) s (Finsupp.support_indicator_subset _ _)]
  exact Finset.sum_congr rfl fun J _ => mapFamily_apply hT hb a J

variable
  (hexact : ∀ (p : ℕ) q a (f : Chain ι (P a) (p + 1)), (∀ J, f J ∈ T (reg (p + 1) J) q a) →
    boundary ℤ p f = 0 →
      ∃ g : Chain ι (P a) (p + 2), (∀ J, g J ∈ T (reg (p + 2) J) q a) ∧
        boundary ℤ (p + 1) g = f)
  (hexact₀ : ∀ q a (f : Chain ι (P a) 0), (∀ J, f J ∈ T (reg 0 J) q a) → augmentation ℤ f = 0 →
      ∃ g : Chain ι (P a) 1, (∀ J, g J ∈ T (reg 1 J) q a) ∧ boundary ℤ 0 g = f)
include hT hreg hexact hexact₀ htop

/-- **A total cocycle with augmentation zero has a primitive with augmentation zero.** -/
theorem exists_total_primitive (m σ : ℤ) (hσ : σ * σ = 1) (c : ∀ p, Family ι P p)
    (hc : ∀ p : ℕ, IsFamilyOfDegree T reg (m + p) (c p))
    (hcocycle : ∀ p a, mapFamily dep d (c p) a + σ • boundary ℤ p (c (p + 1) a) = 0)
    (haug : ∀ a, augmentation ℤ (c 0 a) = 0) :
    ∃ b : ∀ p, Family ι P p, (∀ p : ℕ, IsFamilyOfDegree T reg (m - 1 + p) (b p)) ∧
      (∀ p a, mapFamily dep d (b p) a + -σ • boundary ℤ p (b (p + 1) a) = c p a) ∧
      ∀ a, b 0 a = 0 := by
  classical
  let step : ∀ p, Family ι P p → Family ι P (p + 1) := fun p bp a => Classical.epsilon fun g =>
    (∀ J, g J ∈ T (reg (p + 1) J) (m + p) a) ∧
      boundary ℤ p g = -σ • (c p a - mapFamily dep d bp a)
  let b : ∀ p, Family ι P p := Nat.rec (fun _ => 0) step
  have key : ∀ p : ℕ, IsFamilyOfDegree T reg (m - 1 + p) (b p) ∧
      ∀ a, (∀ J, b (p + 1) a J ∈ T (reg (p + 1) J) (m + p) a) ∧
        boundary ℤ p (b (p + 1) a) = -σ • (c p a - mapFamily dep d (b p) a) := by
    intro p
    induction p with
    | zero =>
      have h0 : IsFamilyOfDegree T reg (m - 1 + (0 : ℕ)) (b 0) := fun a J => zero_mem _
      refine ⟨h0, fun a => Classical.epsilon_spec (hexact₀ (m + (0 : ℕ)) a _ (fun J => ?_) ?_)⟩
      · rw [Finsupp.smul_apply, Finsupp.sub_apply]
        exact zsmul_mem (sub_mem (hc 0 a J) (by simpa [b] using h0.mapFamily hT a J)) _
      · show augmentation ℤ (-σ • (c 0 a - mapFamily dep d (b 0) a)) = 0
        rw [map_zsmul, map_sub, haug, (augmentation_mapFamily hT htop h0 a).1,
          show (fun a' => augmentation ℤ (b 0 a')) = 0 from funext fun a' => map_zero _,
          hT.d_zero top]
        simp
    | succ p ih =>
      obtain ⟨hbp, hb⟩ := ih
      have h1 : IsFamilyOfDegree T reg (m - 1 + (p + 1 : ℕ)) (b (p + 1)) := fun a J => by
        rw [show m - 1 + ((p + 1 : ℕ) : ℤ) = m + p by push_cast; ring]
        exact (hb a).1 J
      have h1' := h1.mapFamily hT
      rw [show m - 1 + ((p + 1 : ℕ) : ℤ) + 1 = m + (p + 1 : ℕ) by ring] at h1'
      refine ⟨h1, fun a => Classical.epsilon_spec (hexact p (m + (p + 1 : ℕ)) a _ (fun J => ?_) ?_)⟩
      · rw [Finsupp.smul_apply, Finsupp.sub_apply]
        exact zsmul_mem (sub_mem (hc (p + 1) a J) (h1' a J)) _
      · refine Finsupp.ext fun i => ?_
        have hm' := hbp.mapFamily hT
        rw [show m - 1 + (p : ℤ) + 1 = m + p by ring] at hm'
        have e : d (fun a' => boundary ℤ p (b (p + 1) a') i) a =
            -σ • d (series (c p) i) a := by
          rw [show (fun a' => boundary ℤ p (b (p + 1) a') i) =
              -σ • (series (c p) i + (-1 : ℤ) • series (mapFamily dep d (b p)) i) from
            funext fun a' => by rw [(hb a').2]; simp [series, sub_eq_add_neg],
            hT.d_zsmul (reg p i) (m + p) (series (c p) i + (-1 : ℤ) • series (mapFamily dep d (b p)) i)
              (fun a' => add_mem (hc p a' i)
              (zsmul_mem (hm' a' i) _)),
            hT.d_add (reg p i) (m + p) (series (c p) i) ((-1 : ℤ) • series (mapFamily dep d (b p)) i)
              (fun a' => hc p a' i)
              (fun a' => zsmul_mem (hm' a' i) _),
            hT.d_zsmul (reg p i) (m + p) (series (mapFamily dep d (b p)) i) (fun a' => hm' a' i),
            show series (mapFamily dep d (b p)) i = d (series (b p) i) from
              funext fun a' => mapFamily_apply hT hbp a' i,
            hT.d_d (reg p i) (m - 1 + p) (series (b p) i) fun a' => hbp a' i]
          simp
        have hc' : σ • boundary ℤ p (c (p + 1) a) i = -d (series (c p) i) a := by
          rw [eq_neg_iff_add_eq_zero, add_comm, ← mapFamily_apply hT (hc p)]
          exact DFunLike.congr_fun (hcocycle p a) i
        rw [map_zsmul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply,
          (boundary_mapFamily hT hreg h1 a i).1, e, smul_sub, neg_smul, hc', neg_neg, smul_smul,
          show -σ * -σ = 1 by linear_combination hσ, one_smul, sub_self]
        rfl
  refine ⟨b, fun p => (key p).1, fun p a => ?_, fun a => rfl⟩
  rw [((key p).2 a).2, smul_smul, show -σ * -σ = 1 by linear_combination hσ, one_smul]
  abel

/-- **The cone of the augmentation is acyclic**, with surjective augmentations: if a cocycle `c`
has augmentation `d x`, there are a primitive `b` of `c` and agreement of its augmentation with
`x`. -/
theorem exists_cone_primitive
    (hsurj : ∀ q a, ∀ y ∈ T top q a,
      ∃ g : Chain ι (P a) 0, (∀ J, g J ∈ T (reg 0 J) q a) ∧ augmentation ℤ g = y)
    (m σ : ℤ) (hσ : σ * σ = 1) (c : ∀ p, Family ι P p)
    (hc : ∀ p : ℕ, IsFamilyOfDegree T reg (m + p) (c p))
    (hcocycle : ∀ p a, mapFamily dep d (c p) a + σ • boundary ℤ p (c (p + 1) a) = 0)
    (x : ∀ a, P a) (hx : ∀ a, x a ∈ T top (m - 1) a)
    (haug : ∀ a, augmentation ℤ (c 0 a) = d x a) :
    ∃ b : ∀ p, Family ι P p, (∀ p : ℕ, IsFamilyOfDegree T reg (m - 1 + p) (b p)) ∧
      (∀ p a, mapFamily dep d (b p) a + -σ • boundary ℤ p (b (p + 1) a) = c p a) ∧
      ∀ a, augmentation ℤ (b 0 a) = x a := by
  classical
  choose g hg hgx using fun a => hsurj (m - 1) a (x a) (hx a)
  have hg' : IsFamilyOfDegree T reg (m - 1) (g : Family ι P 0) := hg
  let c' : ∀ p, Family ι P p := fun p => match p with
    | 0 => fun a => c 0 a - mapFamily dep d g a
    | p + 1 => c (p + 1)
  have hc0 : IsFamilyOfDegree T reg (m + (0 : ℕ)) (c' 0) := fun a J => by
    show (c 0 a - mapFamily dep d g a) J ∈ _
    rw [Finsupp.sub_apply]
    exact sub_mem (hc 0 a J) (by simpa using hg'.mapFamily hT a J)
  have hz : ∀ a, augmentation ℤ (c' 0 a) = 0 := fun a => by
    show augmentation ℤ (c 0 a - mapFamily dep d g a) = 0
    rw [map_sub, haug, (augmentation_mapFamily hT htop hg' a).1, funext hgx, sub_self]
  have hc'mem : ∀ p : ℕ, IsFamilyOfDegree T reg (m + p) (c' p) := fun p => by
    cases p with
    | zero => exact hc0
    | succ p => exact hc (p + 1)
  have hc'cocycle : ∀ p a, mapFamily dep d (c' p) a + σ • boundary ℤ p (c' (p + 1) a) = 0 := by
    intro p a
    cases p with
    | succ p => exact hcocycle (p + 1) a
    | zero =>
      have e : mapFamily dep d (c' 0) a = mapFamily dep d (c 0) a := by
        refine Finsupp.ext fun i => ?_
        have hs : series (c' 0) i = series (c 0) i + (-1 : ℤ) • d (series g i) :=
          funext fun a' => by
            show (c 0 a' - mapFamily dep d g a') i = _
            simp [series, mapFamily_apply hT hg', sub_eq_add_neg]
        have hd : ∀ a', d (series g i) a' ∈ T (reg 0 i) m a' := fun a' => by
          simpa using hT.d_mem (reg 0 i) (m - 1) (series g i) (fun a'' => hg' a'' i) a'
        rw [mapFamily_apply hT hc0, mapFamily_apply hT (hc 0), hs,
          hT.d_add (reg 0 i) m (series (c 0) i) ((-1 : ℤ) • d (series g i))
            (fun a' => by simpa [series] using hc 0 a' i) (fun a' => zsmul_mem (hd a') _),
          hT.d_zsmul (reg 0 i) m (d (series g i)) hd, hT.d_d (reg 0 i) (m - 1) (series g i) fun a' => hg' a' i]
        simp
      rw [e]
      exact hcocycle 0 a
  obtain ⟨b, hb, hbc, hb0⟩ :=
    exists_total_primitive hT hreg htop hexact hexact₀ m σ hσ c' hc'mem hc'cocycle hz
  let b' : ∀ p, Family ι P p := fun p => match p with
    | 0 => g
    | p + 1 => b (p + 1)
  refine ⟨b', fun p => ?_, fun p a => ?_, hgx⟩
  · cases p with
    | zero => simpa using hg'
    | succ p => exact hb (p + 1)
  · cases p with
    | succ p => exact hbc (p + 1) a
    | zero =>
      have h := hbc 0 a
      have h0 : mapFamily dep d (b 0) a = 0 := by
        refine Finsupp.ext fun i => ?_
        rw [mapFamily_apply hT (hb 0), show series (b 0) i = 0 from funext fun a' => by
          simp [series, hb0], hT.d_zero (reg 0 i)]
        rfl
      rw [h0, zero_add] at h
      show mapFamily dep d g a + -σ • boundary ℤ 0 (b 1 a) = c 0 a
      rw [h]
      show mapFamily dep d g a + (c 0 a - mapFamily dep d g a) = c 0 a
      abel

omit hreg hexact hexact₀ htop in
/-- A family of degree above the bound of an index vanishes there: the families built here are
finite in the Čech length for each index. -/
theorem exists_forall_eq_zero (m : ℤ) (b : ∀ p, Family ι P p)
    (hb : ∀ p : ℕ, IsFamilyOfDegree T reg (m + p) (b p)) (a : α) :
    ∃ N : ℕ, ∀ p, N ≤ p → b p a = 0 := by
  obtain ⟨N, hN⟩ := hT.bound a
  refine ⟨(N - m).toNat + 1, fun p hp => Finsupp.ext fun J => ?_⟩
  have h := hb p a J
  rw [hN _ _ (by omega), AddSubgroup.mem_bot] at h
  simpa using h

end Cech
