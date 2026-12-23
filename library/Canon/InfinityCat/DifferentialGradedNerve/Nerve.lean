import Canon.CategoryTheory.Enriched.DifferentialGraded
import Canon.InfinityCat.DifferentialGradedNerve.Chain
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The differential graded nerve as a simplicial set

The nerve of a differential graded category is the simplicial set whose `n`-simplices are the
families of objects `X 0, …, X n` together with a morphism `f I` of degree `m` for every chain
`i < c 0 < ⋯ < c (m-1) < j` in `{0, …, n}`, subject to one equation for each chain.

To make restriction along monotone maps a mere composition, a simplex carries its morphisms on
all weakly increasing chains: on the chain `i ≤ i` it is the identity and on every other chain
with a repetition it is zero.  These values are forced, so this is no further data.

## Main definitions

* `InfinityCat.DGNerve.Simplex`: a simplex of the differential graded nerve.
* `InfinityCat.dgNerve`: the differential graded nerve.
-/

universe w v u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

namespace DGNerve

variable {n m : ℕ} {i j : Fin (n + 1)} {c : Fin m → Fin (n + 1)}

/-- A strictly increasing tuple is weakly increasing. -/
theorem IsStrictChain.isChain (h : IsStrictChain i j c) : IsChain i j c :=
  ⟨h.lt.le, h.strictMono.monotone, fun t => (h.left_lt t).le, fun t => (h.lt_right t).le⟩

/-- A monotone map carries a weakly increasing tuple to one. -/
theorem IsChain.map (h : IsChain i j c) {l : ℕ} (α : Fin (n + 1) →o Fin (l + 1)) :
    IsChain (α i) (α j) (α ∘ c) :=
  ⟨α.monotone h.le, α.monotone.comp h.mono, fun t => α.monotone (h.left_le t),
    fun t => α.monotone (h.le_right t)⟩

/-- A weakly increasing tuple with strictly increasing image is strictly increasing. -/
theorem IsChain.isStrictChain_of_map (h : IsChain i j c) {l : ℕ}
    (α : Fin (n + 1) →o Fin (l + 1)) (hα : IsStrictChain (α i) (α j) (α ∘ c)) :
    IsStrictChain i j c :=
  ⟨α.monotone.reflect_lt hα.lt, fun _ _ hst => α.monotone.reflect_lt (hα.strictMono hst),
    fun t => α.monotone.reflect_lt (hα.left_lt t),
    fun t => α.monotone.reflect_lt (hα.lt_right t)⟩

section Pieces

variable {c : Fin (m + 1) → Fin (n + 1)}

/-- The entries before the `t`-th one. -/
def lowerPart (c : Fin (m + 1) → Fin (n + 1)) (t : Fin (m + 1)) :
    Fin (t : ℕ) → Fin (n + 1) :=
  fun s => c ⟨s, s.isLt.trans t.isLt⟩

/-- The entries after the `t`-th one. -/
def upperPart (c : Fin (m + 1) → Fin (n + 1)) (t : Fin (m + 1)) :
    Fin (m - t : ℕ) → Fin (n + 1) :=
  fun s => c ⟨(t : ℕ) + 1 + s, by omega⟩

/-- Deleting an interior entry keeps a tuple weakly increasing. -/
theorem IsChain.delete (h : IsChain i j c) (t : Fin (m + 1)) :
    IsChain i j (c ∘ t.succAbove) :=
  ⟨h.le, h.mono.comp (Fin.strictMono_succAbove t).monotone, fun s => h.left_le _,
    fun s => h.le_right _⟩

/-- The part of a weakly increasing tuple up to its `t`-th entry is weakly increasing. -/
theorem IsChain.lower (h : IsChain i j c) (t : Fin (m + 1)) :
    IsChain i (c t) (lowerPart c t) :=
  ⟨h.left_le t, fun _ _ hab => h.mono hab, fun _ => h.left_le _,
    fun s => h.mono (Nat.le_of_lt s.isLt)⟩

/-- The part of a weakly increasing tuple from its `t`-th entry on is weakly increasing. -/
theorem IsChain.upper (h : IsChain i j c) (t : Fin (m + 1)) :
    IsChain (c t) j (upperPart c t) :=
  ⟨h.le_right t, fun _ _ hab => h.mono (Fin.mk_le_mk.2 (Nat.add_le_add_left hab _)),
    fun s => h.mono (Fin.mk_le_mk.2 (by omega)), fun _ => h.le_right _⟩

end Pieces

open EnrichedDGCategory in
/-- An `n`-simplex of the differential graded nerve of `C`: objects `obj 0, …, obj n` and, for
every chain `i, c 0, …, c (m-1), j`, an element `f` of degree `m` of the complex of morphisms from
`obj i` to `obj j`, such that

* `f` is the identity on a chain `i, i` and zero on any longer chain that has a repetition;
* on a strict chain `i < j` it is a cycle;
* on a strict chain with interior `c 0, …, c m` its differential is the sum over `t` of
  `(-1)^(m + 1 - t)` times the difference of its value on the chain without `c t` and the
  composite of its values on the part from `c t` on and on the part up to `c t`.

The number `m + 1 - t` counts the entries of the chain above `c t`. -/
structure Simplex (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C] (n : ℕ) :
    Type max u v where
  /-- The vertices. -/
  obj : Fin (n + 1) → C
  /-- The morphism of degree `m` attached to a chain with `m` interior entries. -/
  f : ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1)), IsChain i j c →
    (hom (k := k) (obj i) (obj j)).X (m : ℤ)
  f_self : ∀ (i : Fin (n + 1)) (c : Fin 0 → Fin (n + 1)) (h : IsChain i i c),
    f 0 i i c h = id (k := k) (obj i)
  f_eq_zero : ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin (m + 1) → Fin (n + 1)) (h : IsChain i j c),
    ¬ IsStrictChain i j c → f (m + 1) i j c h = 0
  d_f_zero : ∀ (i j : Fin (n + 1)) (c : Fin 0 → Fin (n + 1)) (h : IsChain i j c),
    IsStrictChain i j c → ((hom (k := k) (obj i) (obj j)).d ((0 : ℕ) : ℤ) (-1)).hom
      (f 0 i j c h) = 0
  d_f_succ : ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin (m + 1) → Fin (n + 1)) (h : IsChain i j c),
    IsStrictChain i j c →
      ((hom (k := k) (obj i) (obj j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (f (m + 1) i j c h) =
        ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
          (f m i j (c ∘ t.succAbove) (h.delete t) -
            comp (k := k) ((m - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (m : ℤ) (by omega)
              (f (m - t) (c t) j (upperPart c t) (h.upper t))
              (f t i (c t) (lowerPart c t) (h.lower t)))

namespace Simplex

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The value on a chain `i, j` with `i ≤ j` is a cycle. -/
theorem d_f_zero' (x : Simplex k C n) (i j : Fin (n + 1)) (c : Fin 0 → Fin (n + 1))
    (h : IsChain i j c) :
    ((hom (k := k) (x.obj i) (x.obj j)).d ((0 : ℕ) : ℤ) (-1)).hom (x.f 0 i j c h) = 0 := by
  rcases h.le.eq_or_lt with rfl | hlt
  · rw [x.f_self]
    exact LinearMap.mem_ker.1
      (Subtype.property (𝟙 (ZeroCycles.mk (x.obj i) : ZeroCycles k C)))
  · exact x.d_f_zero i j c h ⟨hlt, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

/-- The equation for the differential holds on every chain, with or without repetitions. -/
theorem d_f_succ' (x : Simplex k C n) (m : ℕ) (i j : Fin (n + 1))
    (c : Fin (m + 1) → Fin (n + 1)) (h : IsChain i j c) :
    ((hom (k := k) (x.obj i) (x.obj j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (x.f (m + 1) i j c h) =
      ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
        (x.f m i j (c ∘ t.succAbove) (h.delete t) -
          comp (k := k) ((m - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (m : ℤ) (by omega)
            (x.f (m - t) (c t) j (upperPart c t) (h.upper t))
            (x.f t i (c t) (lowerPart c t) (h.lower t))) := by
  by_cases hs : IsStrictChain i j c
  · exact x.d_f_succ m i j c h hs
  rw [x.f_eq_zero m i j c h hs, map_zero]
  have zero' : ∀ (l : ℕ) (a b : Fin (n + 1)) (e : Fin l → Fin (n + 1)) (he : IsChain a b e),
      1 ≤ l → ¬ IsStrictChain a b e → x.f l a b e he = 0 := by
    rintro (_ | l) a b e he hl hn
    · omega
    · exact x.f_eq_zero l a b e he hn
  have self' : ∀ (l : ℕ) (a : Fin (n + 1)) (e : Fin l → Fin (n + 1)) (he : IsChain a a e)
      (hl : l = 0) (b : C) (q : ℤ) (g : (hom (k := k) b (x.obj a)).X q) (h' : (l : ℤ) + q = q),
      comp (k := k) (l : ℤ) q q h' (x.f l a a e he) g = g := by
    rintro l a e he rfl b q g h'
    rw [x.f_self]
    exact EnrichedDGCategory.id_comp q g
  have self'' : ∀ (l : ℕ) (a : Fin (n + 1)) (e : Fin l → Fin (n + 1)) (he : IsChain a a e)
      (hl : l = 0) (b : C) (q : ℤ) (g : (hom (k := k) (x.obj a) b).X q) (h' : q + (l : ℤ) = q),
      comp (k := k) q (l : ℤ) q h' g (x.f l a a e he) = g := by
    rintro l a e he rfl b q g h'
    rw [x.f_self]
    exact EnrichedDGCategory.comp_id q g
  refine Eq.symm ?_
  by_cases hA : i = c 0
  · refine Finset.sum_eq_zero fun t _ => ?_
    induction t using Fin.cases with
    | zero =>
      subst hA
      suffices x.f m (c 0) j (c ∘ (0 : Fin (m + 1)).succAbove) (h.delete 0) -
          comp (k := k) ((m - (0 : ℕ) : ℕ) : ℤ) ((0 : ℕ) : ℤ) (m : ℤ) (by omega)
            (x.f (m - (0 : ℕ)) (c 0) j (upperPart c 0) (h.upper 0))
            (x.f 0 (c 0) (c 0) (lowerPart c 0) (h.lower 0)) = 0 from
        (congrArg _ this).trans (smul_zero _)
      refine sub_eq_zero.2 (Eq.trans ?_ (self'' 0 (c 0) _ (h.lower 0) rfl _ (m : ℤ)
        (x.f (m - (0 : ℕ)) (c 0) j (upperPart c 0) (h.upper 0)) (by omega)).symm)
      congr 1
      funext s
      simp only [Function.comp_apply, upperPart, Fin.zero_succAbove]
      congr 1
      exact Fin.ext (by simp [Nat.add_comm])
    | succ t =>
      have hm : 1 ≤ m := by have := t.isLt; omega
      have h0 : (⟨0, hm⟩ : Fin m) ≤ ⟨0, hm⟩ := le_rfl
      have e1 : t.succ.succAbove (⟨0, hm⟩ : Fin m) = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.2 (Nat.succ_pos _))]
        rfl
      rw [zero' m i j _ _ hm fun hc => (hc.left_lt ⟨0, hm⟩).ne (by simp [e1, hA]),
        zero' (t.succ : ℕ) i (c t.succ) _ _ (by simp) fun hc =>
          (hc.left_lt ⟨0, by simp⟩).ne (by simpa [lowerPart] using hA)]
      simp
  by_cases hB : c (Fin.last m) = j
  · refine Finset.sum_eq_zero fun t _ => ?_
    induction t using Fin.lastCases with
    | last =>
      subst hB
      suffices x.f m i (c (Fin.last m)) (c ∘ (Fin.last m).succAbove) (h.delete _) -
          comp (k := k) ((m - m : ℕ) : ℤ) (m : ℤ) (m : ℤ) (by omega)
            (x.f (m - m) (c (Fin.last m)) (c (Fin.last m)) (upperPart c (Fin.last m))
              (h.upper (Fin.last m)))
            (x.f m i (c (Fin.last m)) (lowerPart c (Fin.last m)) (h.lower (Fin.last m))) = 0 from
        (congrArg _ this).trans (smul_zero _)
      rw [self' (m - m) _ _ _ (Nat.sub_self m)]
      refine sub_eq_zero.2 ?_
      congr 1
      funext s
      simp only [Function.comp_apply, lowerPart, Fin.succAbove_last]
      rfl
    | cast t =>
      have hm : 1 ≤ m := by have := t.isLt; omega
      have e1 : t.castSucc.succAbove (⟨m - 1, by omega⟩ : Fin m) = Fin.last m := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; have := t.isLt; simp; omega)]
        exact Fin.ext (by simp; omega)
      have hl : 1 ≤ m - (t.castSucc : ℕ) := by have := t.isLt; simp; omega
      rw [zero' m i j _ _ hm fun hc => (hc.lt_right ⟨m - 1, by omega⟩).ne (by simp [e1, hB]),
        zero' (m - (t.castSucc : ℕ)) (c t.castSucc) j _ _ hl fun hc =>
          (hc.lt_right ⟨m - (t.castSucc : ℕ) - 1, by omega⟩).ne (by
            refine (congrArg c (Fin.ext ?_)).trans hB
            simp
            omega)]
      simp
  have hi : ∀ t, i < c t := fun t =>
    ((h.left_le 0).lt_of_ne hA).trans_le (h.mono (Fin.zero_le t))
  have hj : ∀ t, c t < j := fun t =>
    (h.mono (Fin.le_last t)).trans_lt ((h.le_right _).lt_of_ne hB)
  have hlt : i < j := (hi 0).trans (hj 0)
  obtain ⟨a, b, hab, heq⟩ : ∃ a b, a < b ∧ c b ≤ c a := by
    by_contra hne
    exact hs ⟨hlt, fun a b hab => lt_of_not_ge fun hle => hne ⟨a, b, hab, hle⟩, hi, hj⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin m, c p.castSucc = c p.succ := by
    have ham : (a : ℕ) < m := by have := b.isLt; have : (a : ℕ) < b := hab; omega
    refine ⟨⟨a, ham⟩, le_antisymm (h.mono (Fin.mk_le_mk.2 (Nat.le_succ _))) ?_⟩
    exact le_trans (h.mono (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hab))) heq
  have hpm : 1 ≤ m := by have := p.isLt; omega
  have hlow : ∀ (t : Fin (m + 1)) (a b : ℕ) (hat : a < t) (hbt : b < t), a < b →
      c ⟨a, by omega⟩ = c ⟨b, by omega⟩ →
      x.f t i (c t) (lowerPart c t) (h.lower t) = 0 := fun t a b hat hbt hab hc =>
    zero' _ _ _ _ _ (by omega) fun hs' =>
      (hs'.strictMono (show (⟨a, hat⟩ : Fin (t : ℕ)) < ⟨b, hbt⟩ from hab)).ne hc
  have hhigh : ∀ (t : Fin (m + 1)) (a b : ℕ) (hat : a < m - t) (hbt : b < m - t), a < b →
      c ⟨t + 1 + a, by omega⟩ = c ⟨t + 1 + b, by omega⟩ →
      x.f (m - t) (c t) j (upperPart c t) (h.upper t) = 0 := fun t a b hat hbt hab hc =>
    zero' _ _ _ _ _ (by omega) fun hs' =>
      (hs'.strictMono (show (⟨a, hat⟩ : Fin (m - (t : ℕ))) < ⟨b, hbt⟩ from hab)).ne hc
  rw [← Finset.sum_subset (Finset.subset_univ {p.castSucc, p.succ}) fun t _ ht => ?_,
    Finset.sum_pair (Fin.castSucc_lt_succ (i := p)).ne]
  · have hz1 : x.f (m - (p.castSucc : ℕ)) (c p.castSucc) j (upperPart c p.castSucc)
        (h.upper p.castSucc) = 0 :=
      zero' _ _ _ _ _ (by have := p.isLt; simp only [Fin.val_castSucc]; omega) fun hs' =>
        (hs'.left_lt ⟨0, by have := p.isLt; simp only [Fin.val_castSucc]; omega⟩).ne (by
          refine hp.trans (congrArg c (Fin.ext ?_))
          simp)
    have hz2 : x.f (p.succ : ℕ) i (c p.succ) (lowerPart c p.succ) (h.lower p.succ) = 0 :=
      zero' _ _ _ _ _ (by simp) fun hs' =>
        (hs'.lt_right ⟨p, by simp⟩).ne hp
    have hdel : c ∘ p.castSucc.succAbove = c ∘ p.succ.succAbove := by
      funext s
      simp only [Function.comp_apply]
      rcases lt_trichotomy s p with hsp | hsp | hsp
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hsp),
          Fin.succAbove_of_castSucc_lt _ _ ((Fin.castSucc_lt_castSucc_iff.2 hsp).trans
            (Fin.castSucc_lt_succ (i := p)))]
      · subst hsp
        rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, hp]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hsp.le),
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 hsp)]
    have hsign : (((m + 1 - (p.castSucc : ℕ)) : ℕ) : ℤ).negOnePow =
        -((((m + 1 - (p.succ : ℕ)) : ℕ) : ℤ).negOnePow) := by
      rw [← Int.negOnePow_succ]
      congr 1
      have := p.isLt
      simp
      omega
    simp only [hz1, hz2, map_zero, LinearMap.zero_apply, sub_zero]
    rw [hsign, Units.neg_smul, neg_add_eq_zero]
    congr 2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have h1 : (t : ℕ) ≠ (p : ℕ) := fun e => ht.1 (Fin.ext (by simpa using e))
    have h2 : (t : ℕ) ≠ (p : ℕ) + 1 := fun e => ht.2 (Fin.ext (by simpa using e))
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := p.castSucc) (y := t) (Ne.symm ht.1)
    obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq (x := p.succ) (y := t) (Ne.symm ht.2)
    have hrr : r < r' := (Fin.strictMono_succAbove t).lt_iff_lt.1
      (by rw [hr, hr']; exact Fin.castSucc_lt_succ)
    rw [zero' m i j _ (h.delete t) hpm fun hs' => (hs'.strictMono hrr).ne (by
      simp only [Function.comp_apply, hr, hr', hp])]
    rcases Nat.lt_or_gt_of_ne h1 with hlt' | hgt
    · rw [hhigh t (p - t - 1) (p - t) (by have := p.isLt; omega) (by have := p.isLt; omega)
        (by omega) (by
          refine ((congrArg c (Fin.ext ?_)).trans hp).trans (congrArg c (Fin.ext ?_))
          · simp; omega
          · simp; omega)]
      simp
    · rw [hlow t p (p + 1) hgt (by omega) (by omega) hp]
      simp

/-- Two simplices are equal when their vertices and their morphisms are. -/
theorem ext_of_f {x y : Simplex k C n} (hobj : x.obj = y.obj) (hf : HEq x.f y.f) : x = y := by
  cases x
  cases y
  cases hobj
  cases hf
  rfl

/-- The restriction of a simplex along a monotone map of its vertices: objects and morphisms are
read off on the images. -/
def map {l : ℕ} (x : Simplex k C n) (α : Fin (l + 1) →o Fin (n + 1)) : Simplex k C l where
  obj i := x.obj (α i)
  f m i j c h := x.f m (α i) (α j) (α ∘ c) (h.map α)
  f_self i c h := x.f_self (α i) (α ∘ c) (h.map α)
  f_eq_zero m i j c h hn :=
    x.f_eq_zero m (α i) (α j) (α ∘ c) (h.map α) fun hs => hn (h.isStrictChain_of_map α hs)
  d_f_zero i j c h _ := x.d_f_zero' (α i) (α j) (α ∘ c) (h.map α)
  d_f_succ m i j c h _ := x.d_f_succ' m (α i) (α j) (α ∘ c) (h.map α)

end Simplex

end DGNerve

open DGNerve

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The differential graded nerve of a differential graded category `C`: the simplicial set whose
`n`-simplices are those of `InfinityCat.DGNerve.Simplex`, a monotone map of vertices acting by
restriction.

See more: lurie-ha p.81
Convention: a simplex also records the values forced on chains with a repetition, the identity on a chain i, i and zero otherwise, so that restriction is composition. C may be linear over any commutative ring k, as in the source. -/
def dgNerve : SSet.{max u v} where
  obj Δ := Simplex k C Δ.unop.len
  map θ := ↾fun x => x.map θ.unop.toOrderHom

end InfinityCat
