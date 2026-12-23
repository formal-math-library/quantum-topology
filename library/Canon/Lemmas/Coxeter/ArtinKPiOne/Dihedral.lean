import Canon.GroupTheory.Coxeter.Exchange
import Canon.Lemmas.Coxeter.ArtinKPiOne.Subsystem
import Canon.Lemmas.Coxeter.Deligne.WeakOrder

/-!
# Minimal coset representatives along dihedral cosets

For a set `T` of indices let `D` be the elements without right descent in `T`, the shortest
representatives of the cosets `w W_T`. The intersection of `D` with a coset of the subgroup of
two generators `s`, `t` is described here.

* `CoxeterMatrix.length_alternatingWord_eq`: alternating words up to the entry are reduced.
* `CoxeterMatrix.exists_eq_mul_simple`: a generator either keeps `D` or acts as one of `T`.
* `CoxeterMatrix.exists_simple_mul_eq`: where a generator of a dihedral coset leaves `D`.
* `CoxeterMatrix.exists_alternatingWord_mul_eq`: every element of `D` is reached by an
  alternating word from an element without left descents in `s` and `t`.
-/

namespace CoxeterMatrix

open CoxeterSystem (alternatingWord)

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

/-- The elements without right descent in `T`: the shortest representatives of the cosets. -/
def minimalReps : Set M.Group :=
  {d | ∀ a ∈ T, ¬M.toCoxeterSystem.IsRightDescent d a}

/-- The identity is a shortest representative. -/
theorem one_mem_minimalReps : 1 ∈ M.minimalReps T :=
  fun a _ => M.toCoxeterSystem.not_isRightDescent_one a

variable {T}

/-- The end of a length-additive product which is a shortest representative is one. -/
theorem mem_minimalReps_of_mul {u y : M.Group} (h : u * y ∈ M.minimalReps T)
    (hl : M.toCoxeterSystem.length (u * y) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length y) : y ∈ M.minimalReps T := by
  intro a ha hy
  refine h a ha ?_
  have h1 := M.toCoxeterSystem.length_mul_le u (y * M.toCoxeterSystem.simple a)
  have h2 := M.toCoxeterSystem.isRightDescent_iff.1 hy
  rw [← mul_assoc] at h1
  change M.toCoxeterSystem.length (u * y * M.toCoxeterSystem.simple a) < _
  omega

/-- A shortest representative grows by any generator of `T`. -/
theorem length_mul_simple_of_mem {d : M.Group} (hd : d ∈ M.minimalReps T) {a : B} (ha : a ∈ T) :
    M.toCoxeterSystem.length (d * M.toCoxeterSystem.simple a) = M.toCoxeterSystem.length d + 1 :=
  M.toCoxeterSystem.not_isRightDescent_iff.1 (hd a ha)

/-- A shortest representative times a generator of `T` is not one. -/
theorem mul_simple_not_mem {d : M.Group} (hd : d ∈ M.minimalReps T) {a : B} (ha : a ∈ T) :
    d * M.toCoxeterSystem.simple a ∉ M.minimalReps T := fun h => by
  refine h a ha ?_
  change M.toCoxeterSystem.length _ < _
  rw [M.toCoxeterSystem.simple_mul_simple_cancel_right, M.length_mul_simple_of_mem hd ha]
  omega

/-- If `x d` is no shortest representative while `d` is one, then `x d = d a` with `a` in `T`. -/
theorem exists_eq_mul_simple {d : M.Group} (hd : d ∈ M.minimalReps T) {x : B}
    (hx : M.toCoxeterSystem.simple x * d ∉ M.minimalReps T) :
    ∃ a ∈ T, M.toCoxeterSystem.simple x * d = d * M.toCoxeterSystem.simple a := by
  simp only [minimalReps, Set.mem_ofPred_eq, not_forall, not_not, exists_prop] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨a, ha, ?_⟩
  have h1 := M.toCoxeterSystem.isRightDescent_iff.1 hxa
  have h2 := M.length_mul_simple_of_mem hd ha
  have h3 := M.toCoxeterSystem.length_simple_mul d x
  have h4 := M.toCoxeterSystem.length_simple_mul (d * M.toCoxeterSystem.simple a) x
  rw [← mul_assoc] at h4
  exact M.toCoxeterSystem.simple_mul_eq_mul_simple_of_length (by omega) h2 (by omega)

/-- A word in `J` is an element of the parabolic subgroup of `J`. -/
theorem wordProd_mem_parabolicSubgroup {J : Set B} {ω : List B} (hω : ∀ a ∈ ω, a ∈ J) :
    M.toCoxeterSystem.wordProd ω ∈ M.toCoxeterSystem.parabolicSubgroup J := by
  refine list_prod_mem fun g hg => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
  exact Subgroup.subset_closure ⟨a, hω a ha, rfl⟩

/-- The letters of an alternating word are its two generators. -/
theorem mem_pair_of_mem_alternatingWord {s t a : B} {n : ℕ}
    (h : a ∈ alternatingWord s t n) : a ∈ ({s, t} : Set B) := by
  induction n generalizing s t with
  | zero => simp [alternatingWord] at h
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | h
    · rw [Set.pair_comm]; exact ih h
    · exact Or.inr h

variable [Fintype B] [DecidableEq B]

/-- **Alternating words up to the entry are reduced.** -/
theorem length_alternatingWord_eq {s t : B} (hst : s ≠ t) {n : ℕ}
    (hn : M s t = 0 ∨ n ≤ M s t) :
    M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd (alternatingWord s t n)) = n := by
  induction n generalizing s t with
  | zero => simp [alternatingWord]
  | succ n ih =>
    have hn' : M t s = 0 ∨ n ≤ M t s := by rw [M.symmetric t s]; omega
    have ihn := ih hst.symm hn'
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton]
    set v := M.toCoxeterSystem.wordProd (alternatingWord t s n) with hv
    rcases M.toCoxeterSystem.length_mul_simple v t with h | h
    · omega
    obtain _ | k := n
    · omega
    have hs : M.toCoxeterSystem.IsRightDescent v s := by
      have h1 := (M.toCoxeterSystem.length_wordProd_le (alternatingWord s t k)).trans_eq
        (CoxeterSystem.length_alternatingWord ..)
      change M.toCoxeterSystem.length (v * M.toCoxeterSystem.simple s) < _
      rw [ihn, hv, CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
        CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
        M.toCoxeterSystem.simple_mul_simple_cancel_right]
      omega
    have ht : M.toCoxeterSystem.IsRightDescent v t := by
      change M.toCoxeterSystem.length (v * M.toCoxeterSystem.simple t) < _
      omega
    obtain ⟨h0, h1, h2⟩ := M.exists_braid_prefix hst
      (M.toCoxeterSystem.isLeftDescent_inv_iff.2 hs) (M.toCoxeterSystem.isLeftDescent_inv_iff.2 ht)
    unfold IsPrefix at h2
    rw [M.toCoxeterSystem.length_inv] at h2
    omega

/-- Distinct generators are distinct elements. -/
theorem simple_ne_of_ne {s t : B} (hst : s ≠ t) :
    M.toCoxeterSystem.simple s ≠ M.toCoxeterSystem.simple t := fun h => by
  have hn : M s t = 0 ∨ 2 ≤ M s t := by
    have := M.off_diagonal s t hst
    omega
  have h2 := M.length_alternatingWord_eq hst hn
  rw [show alternatingWord s t 2 = [s, t] from rfl, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_singleton, h, M.toCoxeterSystem.simple_mul_simple_self,
    M.toCoxeterSystem.length_one] at h2
  omega

/-- The lengths add in `d w` for a shortest representative `d` and `w` in the subgroup of `T`. -/
theorem length_mul_restrictHom {d : M.Group} (hd : d ∈ M.minimalReps T)
    (w : (M.restrict T).Group) :
    M.toCoxeterSystem.length (d * M.toCoxeterSystem.restrictHom T w) =
      M.toCoxeterSystem.length d + (M.restrict T).toCoxeterSystem.length w := by
  obtain ⟨ω, hω, rfl⟩ := (M.restrict T).toCoxeterSystem.exists_isReduced w
  have hmap : M.toCoxeterSystem.restrictHom T ((M.restrict T).toCoxeterSystem.wordProd ω) =
      M.toCoxeterSystem.wordProd (ω.map Subtype.val) := by
    simp [CoxeterSystem.wordProd, map_list_prod, Function.comp_def, toCoxeterSystem_simple,
      restrictHom_simple]
  have hred : M.toCoxeterSystem.IsReduced (ω.map Subtype.val) := by
    change M.toCoxeterSystem.length _ = _
    rw [← hmap, M.length_restrictHom, List.length_map]
    exact hω
  rw [hmap, M.length_mul_wordProd hd _ (fun a ha => ?_) hred, List.length_map, hω.eq]
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact b.2

/-- The lengths add in `v d` when `d` has no left descent in `J` and `v` is in its subgroup. -/
theorem length_mul_of_mem_parabolicSubgroup {J : Set B} {d v : M.Group}
    (hd : ∀ s ∈ J, ¬M.toCoxeterSystem.IsLeftDescent d s)
    (hv : v ∈ M.toCoxeterSystem.parabolicSubgroup J) :
    M.toCoxeterSystem.length (v * d) =
      M.toCoxeterSystem.length v + M.toCoxeterSystem.length d := by
  rw [← range_restrictHom] at hv
  obtain ⟨w, rfl⟩ := hv
  have h := M.length_mul_restrictHom (T := J) (d := d⁻¹)
    (fun s hs h => hd s hs (M.toCoxeterSystem.isRightDescent_inv_iff.1 h)) w⁻¹
  rw [map_inv, ← mul_inv_rev, M.toCoxeterSystem.length_inv, M.toCoxeterSystem.length_inv,
    (M.restrict J).toCoxeterSystem.length_inv] at h
  rw [h, M.length_restrictHom, add_comm]

/-- An element of length one of a parabolic subgroup is one of its generators. -/
theorem exists_eq_simple_of_length_eq_one {J : Set B} {v : M.Group}
    (hv : v ∈ M.toCoxeterSystem.parabolicSubgroup J) (h : M.toCoxeterSystem.length v = 1) :
    ∃ u ∈ J, v = M.toCoxeterSystem.simple u := by
  rw [← range_restrictHom] at hv
  obtain ⟨w, rfl⟩ := hv
  rw [M.length_restrictHom] at h
  obtain ⟨u, rfl⟩ := (M.restrict J).toCoxeterSystem.length_eq_one_iff.1 h
  refine ⟨u, u.2, ?_⟩
  rw [toCoxeterSystem_simple, restrictHom_simple, toCoxeterSystem_simple]

/-- If, on the coset of `d₀`, the generator `x` acts at `v d₀` as a generator `a` of `T`, then a
generator `u` does so at `d₀`, and `x v = v u`. -/
theorem exists_simple_mul_eq {J : Set B} {d₀ : M.Group}
    (hJ : ∀ s ∈ J, ¬M.toCoxeterSystem.IsLeftDescent d₀ s) (hd₀ : d₀ ∈ M.minimalReps T)
    {v : M.Group} (hv : v ∈ M.toCoxeterSystem.parabolicSubgroup J) {x a : B} (hx : x ∈ J)
    (ha : a ∈ T) (h : M.toCoxeterSystem.simple x * (v * d₀) =
      v * d₀ * M.toCoxeterSystem.simple a) :
    ∃ u ∈ J, M.toCoxeterSystem.simple u * d₀ = d₀ * M.toCoxeterSystem.simple a ∧
      M.toCoxeterSystem.simple x * v = v * M.toCoxeterSystem.simple u := by
  have hmem : v⁻¹ * M.toCoxeterSystem.simple x * v ∈ M.toCoxeterSystem.parabolicSubgroup J :=
    mul_mem (mul_mem (inv_mem hv) (Subgroup.subset_closure ⟨x, hx, rfl⟩)) hv
  have heq : v⁻¹ * M.toCoxeterSystem.simple x * v * d₀ =
      d₀ * M.toCoxeterSystem.simple a := by
    rw [mul_assoc, mul_assoc, h]
    group
  have hlen : M.toCoxeterSystem.length (v⁻¹ * M.toCoxeterSystem.simple x * v) = 1 := by
    have h1 := M.length_mul_of_mem_parabolicSubgroup hJ hmem
    rw [heq, M.length_mul_simple_of_mem hd₀ ha] at h1
    omega
  obtain ⟨u, hu, hvu⟩ := M.exists_eq_simple_of_length_eq_one hmem hlen
  refine ⟨u, hu, by rw [← hvu, heq], ?_⟩
  rw [← hvu]
  group

/-- A coset stays among the shortest representatives when its generators do at `d₀`. -/
theorem wordProd_mul_mem_minimalReps {J : Set B} {d₀ : M.Group}
    (hJ : ∀ s ∈ J, ¬M.toCoxeterSystem.IsLeftDescent d₀ s) (hd₀ : d₀ ∈ M.minimalReps T)
    (hall : ∀ u ∈ J, M.toCoxeterSystem.simple u * d₀ ∈ M.minimalReps T) {ω : List B}
    (hω : ∀ a ∈ ω, a ∈ J) : M.toCoxeterSystem.wordProd ω * d₀ ∈ M.minimalReps T := by
  induction ω with
  | nil => simpa using hd₀
  | cons x ω ih =>
    have hω' : ∀ a ∈ ω, a ∈ J := fun a ha => hω a (List.mem_cons_of_mem _ ha)
    rw [CoxeterSystem.wordProd_cons, mul_assoc]
    by_contra hc
    obtain ⟨a, ha, he⟩ := M.exists_eq_mul_simple (ih hω') hc
    obtain ⟨u, hu, hud, -⟩ := M.exists_simple_mul_eq hJ hd₀
      (M.wordProd_mem_parabolicSubgroup hω') (hω x (List.mem_cons_self ..)) ha he
    exact M.mul_simple_not_mem hd₀ ha (hud ▸ hall u hu)

/-- When `r` keeps `d₀` among the shortest representatives and `q` does not, the alternating
words shorter than the entry that end with `r` keep it there. -/
theorem alternatingWord_mul_mem_minimalReps {q r : B} (hqr : q ≠ r) {d₀ : M.Group}
    (hJ : ∀ s ∈ ({q, r} : Set B), ¬M.toCoxeterSystem.IsLeftDescent d₀ s)
    (hd₀ : d₀ ∈ M.minimalReps T) (hr : M.toCoxeterSystem.simple r * d₀ ∈ M.minimalReps T)
    {n : ℕ} (hn : n < M q r) :
    M.toCoxeterSystem.wordProd (alternatingWord q r n) * d₀ ∈ M.minimalReps T := by
  induction n with
  | zero => simpa [alternatingWord] using hd₀
  | succ n ih =>
    have hmem := M.wordProd_mem_parabolicSubgroup
      (fun a (ha : a ∈ alternatingWord q r n) => mem_pair_of_mem_alternatingWord ha)
    have hlen1 := M.length_alternatingWord_eq hqr (Or.inr hn.le)
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons] at hlen1 ⊢
    set x := if Even n then r else q with hx
    set v := M.toCoxeterSystem.wordProd (alternatingWord q r n) with hv
    have hxJ : x ∈ ({q, r} : Set B) := by rw [hx]; split_ifs <;> simp
    rw [mul_assoc]
    by_contra hc
    obtain ⟨a, ha, he⟩ := M.exists_eq_mul_simple (ih (by omega)) hc
    obtain ⟨u, hu, hud, hxv⟩ := M.exists_simple_mul_eq hJ hd₀ hmem hxJ ha he
    have hlen0 := M.length_alternatingWord_eq hqr (n := n) (by omega)
    rw [← hv] at hlen0
    rcases hu with rfl | rfl
    swap
    · exact M.mul_simple_not_mem hd₀ ha (hud ▸ hr)
    have hdq : M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.simple x * v) u := by
      change M.toCoxeterSystem.length _ < _
      rw [hlen1, hxv, M.toCoxeterSystem.simple_mul_simple_cancel_right, hlen0]
      omega
    obtain _ | j := n
    · rw [hx, if_pos Even.zero, hv] at hxv
      simp only [alternatingWord, CoxeterSystem.wordProd_nil, mul_one, one_mul] at hxv
      exact M.simple_ne_of_ne hqr hxv.symm
    have hdr : M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.simple x * v) r := by
      change M.toCoxeterSystem.length _ < _
      have h1 := (M.toCoxeterSystem.length_wordProd_le (alternatingWord r u j)).trans_eq
        (CoxeterSystem.length_alternatingWord ..)
      have h2 := M.toCoxeterSystem.length_mul_le (M.toCoxeterSystem.simple x)
        (M.toCoxeterSystem.wordProd (alternatingWord r u j))
      rw [M.toCoxeterSystem.length_simple] at h2
      rw [hlen1, hv, CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
        CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ← mul_assoc,
        M.toCoxeterSystem.simple_mul_simple_cancel_right]
      omega
    obtain ⟨h0, h1, h2⟩ := M.exists_braid_prefix hqr
      (M.toCoxeterSystem.isLeftDescent_inv_iff.2 hdq)
      (M.toCoxeterSystem.isLeftDescent_inv_iff.2 hdr)
    unfold IsPrefix at h2
    rw [M.toCoxeterSystem.length_inv] at h2
    omega

/-- Every shortest representative is an alternating word in `s` and `t` times a shortest
representative without left descents in `s` and `t`, with lengths adding. -/
theorem exists_alternatingWord_mul_eq {s t : B} (hst : s ≠ t) (h0 : M s t ≠ 0) {d : M.Group}
    (hd : d ∈ M.minimalReps T) :
    ∃ (d₀ : M.Group) (q r : B) (k : ℕ), (q = s ∧ r = t ∨ q = t ∧ r = s) ∧ k ≤ M s t ∧
      d₀ ∈ M.minimalReps T ∧
      (∀ u ∈ ({q, r} : Set B), ¬M.toCoxeterSystem.IsLeftDescent d₀ u) ∧
      (k ≠ 0 → M.toCoxeterSystem.simple r * d₀ ∈ M.minimalReps T) ∧
      d = M.toCoxeterSystem.wordProd (alternatingWord q r k) * d₀ ∧
      M.toCoxeterSystem.length d = k + M.toCoxeterSystem.length d₀ := by
  induction hn : M.toCoxeterSystem.length d using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hs : ∀ u ∈ ({s, t} : Set B), ¬M.toCoxeterSystem.IsLeftDescent d u
    · exact ⟨d, s, t, 0, Or.inl ⟨rfl, rfl⟩, Nat.zero_le _, hd, hs, fun h => (h rfl).elim,
        by simp [alternatingWord], by omega⟩
    simp only [not_forall, not_not, exists_prop] at hs
    obtain ⟨x, hx, hdx⟩ := hs
    have hl := M.toCoxeterSystem.isLeftDescent_iff.1 hdx
    set d' := M.toCoxeterSystem.simple x * d with hd'
    have hxd : d = M.toCoxeterSystem.simple x * d' := by
      rw [hd', M.toCoxeterSystem.simple_mul_simple_cancel_left]
    have hd'T : d' ∈ M.minimalReps T :=
      M.mem_minimalReps_of_mul (u := M.toCoxeterSystem.simple x) (hxd ▸ hd)
        (by rw [← hxd, M.toCoxeterSystem.length_simple]; omega)
    obtain ⟨d₀, q, r, k, hqr, hk, hd₀, hJ, hr, hde, hlen⟩ := ih _ (by omega) hd'T rfl
    have hpair : M q r = M s t ∧ q ≠ r ∧ ({q, r} : Set B) = {s, t} := by
      rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hst, rfl⟩
      · exact ⟨M.symmetric _ _, hst.symm, Set.pair_comm _ _⟩
    obtain _ | k := k
    · simp only [alternatingWord, CoxeterSystem.wordProd_nil, one_mul] at hde
      obtain ⟨q', hq'⟩ : ∃ q', q' = s ∧ x = t ∨ q' = t ∧ x = s := by
        rcases hx with rfl | rfl
        · exact ⟨t, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨s, Or.inl ⟨rfl, rfl⟩⟩
      refine ⟨d₀, q', x, 1, hq', Nat.one_le_iff_ne_zero.2 h0, hd₀, fun u hu => hJ u ?_,
        fun _ => by rw [← hde, ← hxd]; exact hd,
        by rw [hxd, hde]; simp [alternatingWord], by omega⟩
      rw [hpair.2.2]
      rcases hu with rfl | rfl
      · rcases hq' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      · exact hx
    · have hx' : x = if Even (k + 1) then r else q := by
        have hcases : x = q ∨ x = r := by rwa [← hpair.2.2] at hx
        by_contra hne
        have hxh : x = if Even k then r else q := by
          by_cases he : Even k <;> simp [he, Nat.even_add_one] at hne ⊢ <;> tauto
        have h1 := M.toCoxeterSystem.length_mul_le
          (M.toCoxeterSystem.wordProd (alternatingWord q r k)) d₀
        have h2 := (M.toCoxeterSystem.length_wordProd_le (alternatingWord q r k)).trans_eq
          (CoxeterSystem.length_alternatingWord ..)
        rw [hde, CoxeterSystem.alternatingWord_succ', ← hxh, CoxeterSystem.wordProd_cons,
          mul_assoc, M.toCoxeterSystem.simple_mul_simple_cancel_left] at hxd
        rw [← hxd] at h1
        omega
      have hword : d = M.toCoxeterSystem.wordProd (alternatingWord q r (k + 1 + 1)) * d₀ := by
        rw [hxd, hde, CoxeterSystem.alternatingWord_succ' q r (k + 1),
          CoxeterSystem.wordProd_cons, ← hx', mul_assoc]
      refine ⟨d₀, q, r, k + 1 + 1, hqr, ?_, hd₀, hJ, fun _ => hr k.succ_ne_zero, hword, by omega⟩
      by_contra hgt
      have h1 : ¬M.toCoxeterSystem.IsReduced (alternatingWord q r (k + 1 + 1)) :=
        M.toCoxeterSystem.not_isReduced_alternatingWord q r (hpair.1 ▸ h0) (by omega)
      have h2 := M.toCoxeterSystem.length_mul_le
        (M.toCoxeterSystem.wordProd (alternatingWord q r (k + 1 + 1))) d₀
      have h3 := M.toCoxeterSystem.length_wordProd_le (alternatingWord q r (k + 1 + 1))
      rw [CoxeterSystem.length_alternatingWord] at h3
      rw [CoxeterSystem.IsReduced, CoxeterSystem.length_alternatingWord] at h1
      rw [← hword] at h2
      omega

end CoxeterMatrix
