import Canon.Lemmas.DerivedGeometry.DGHom.Lifting

/-!
# Tensor products of quasi-isomorphisms with a semifree module

Over a commutative dg algebra the tensor product of a quasi-isomorphism with a semifree module is
a quasi-isomorphism: cycles and primitives are corrected one rank of the generators at a time.

## Main results

* `DerivedGeometry.DGModule.tensorCycle F p`: the map `p ⊗ 1` of a cycle `p` of degree zero.
* `DerivedGeometry.DGModule.IsQuasiIsoMap.tensor`: it is a quasi-isomorphism if `p` is one.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {N N' : DGModule R.obj}
  (F : SemifreeModule R.obj)

/-- The map `p ⊗ 1` of a cycle. -/
noncomputable def tensorCycle {n : ℤ} (p : homCycles N N' n) :
    homCycles (N.tensorSemifree F) (N'.tensorSemifree F) n :=
  ⟨tensorMap F p.1, tensorMap_mem_gradedHom F p.2.1, by
    change homD _ _ n (tensorMap F p.1) = 0
    rw [homD_tensorMap F p.2.1, show homD N N' n p.1 = 0 from p.2.2]
    exact AddMonoidHom.ext fun x => Finsupp.ext fun i => rfl⟩

variable {F}

/-- The component of a differential at a generator of the highest rank. -/
theorem tensorDiff_apply_of_rank {n : ℤ} {z : F.basis →₀ N.carrier} (hz : z ∈ N.tensorDegree F n)
    {i : F.basis} (hi : ∀ j, z j ≠ 0 → F.rank j ≤ F.rank i) :
    N.tensorDiff F z i = N.d (z i) := by
  classical
  have h (j : F.basis) : N.tensorDiff F (Finsupp.single j (z j)) i =
      Finsupp.single j (N.d (z j)) i := by
    rw [tensorDiff_single j (hz j), Finsupp.add_apply, Finsupp.smul_apply, rightMulVec_apply]
    by_cases hj : z j = 0
    · simp [hj]
    · have h0 : F.differential j i = 0 := by_contra fun h0 =>
        (F.rank_lt j i h0).not_ge (hi j hj)
      simp [h0]
  conv_lhs => rw [← z.sum_single]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl fun j _ => h j]
  conv_rhs => rw [← z.sum_single]
  rw [Finsupp.sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | hij
  · simp
  · simp [Finsupp.single_eq_of_ne hij.symm]

/-- A combination with prescribed components at the generators of one rank. -/
theorem exists_tensor_of_rank (n : ℤ) (r : ℕ) (S : Finset F.basis) {v : F.basis → N.carrier}
    (hv : ∀ i, v i ∈ N.deg (n - F.degree i)) :
    ∃ x ∈ N.tensorDegree F n, (∀ i, x i ≠ 0 → F.rank i = r) ∧ (∀ i ∉ S, x i = 0) ∧
      ∀ i ∈ S, F.rank i = r → x i = v i := by
  classical
  have key (i : F.basis) : (∑ j ∈ S with F.rank j = r, Finsupp.single j (v j)) i =
      if i ∈ S ∧ F.rank i = r then v i else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter]
  refine ⟨∑ j ∈ S with F.rank j = r, Finsupp.single j (v j), fun i => ?_, fun i hi => ?_,
    fun i hi => (key i).trans (if_neg fun h => hi h.1),
    fun i hi hr => (key i).trans (if_pos ⟨hi, hr⟩)⟩
  · rw [key]
    split_ifs
    exacts [hv i, zero_mem _]
  · by_contra h
    exact hi ((key i).trans (if_neg fun h' => h h'.2))

/-- **The tensor product of a quasi-isomorphism with a semifree module.** -/
theorem IsQuasiIsoMap.tensor {p : homCycles N N' 0} (hp : IsQuasiIsoMap p) :
    IsQuasiIsoMap (tensorCycle F p) := by
  classical
  intro n
  let D : (F.basis →₀ N.carrier) →+ (F.basis →₀ N.carrier) := N.tensorDiff F
  let D' : (F.basis →₀ N'.carrier) →+ (F.basis →₀ N'.carrier) := N'.tensorDiff F
  let P : (F.basis →₀ N.carrier) →+ (F.basis →₀ N'.carrier) := Finsupp.mapRange.addMonoidHom p.1
  have hP (x : F.basis →₀ N.carrier) (i : F.basis) : P x i = p.1 (x i) := rfl
  have hPD (x : F.basis →₀ N.carrier) : P (D x) = D' (P x) := homCycles_zero_d (tensorCycle F p) x
  have hPm {m : ℤ} {x : F.basis →₀ N.carrier} (hx : x ∈ N.tensorDegree F m) :
      P x ∈ N'.tensorDegree F m := homCycles_zero_mem (tensorCycle F p) hx
  have hDm {m : ℤ} {x : F.basis →₀ N.carrier} (hx : x ∈ N.tensorDegree F m) :
      D x ∈ N.tensorDegree F (m - 1) := (N.tensorSemifree F).d_mem hx
  have hDm' {m : ℤ} {x : F.basis →₀ N'.carrier} (hx : x ∈ N'.tensorDegree F m) :
      D' x ∈ N'.tensorDegree F (m - 1) := (N'.tensorSemifree F).d_mem hx
  have hDD (x : F.basis →₀ N.carrier) : D (D x) = 0 := (N.tensorSemifree F).d_d x
  have hDD' (x : F.basis →₀ N'.carrier) : D' (D' x) = 0 := (N'.tensorSemifree F).d_d x
  suffices H : ∀ r : ℕ, ∀ z ∈ N.tensorDegree F n, D z = 0 → (∀ i, z i ≠ 0 → F.rank i < r) →
      ∀ w ∈ N'.tensorDegree F (n + 1), D' w = P z → (∀ i, w i ≠ 0 → F.rank i < r) →
      ∃ v ∈ N.tensorDegree F (n + 1), ∃ h ∈ N'.tensorDegree F (n + 1 + 1),
        D v = z ∧ D' h = P v - w by
    intro z hz w hw hwz
    let z' : F.basis →₀ N.carrier := z
    let w' : F.basis →₀ N'.carrier := w
    refine H ((z'.support ∪ w'.support).sup F.rank + 1) z' hz.1 hz.2 (fun i hi => ?_) w' hw hwz
      fun i hi => ?_
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := F.rank)
        (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hi)))
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := F.rank)
        (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hi)))
  intro r
  induction r with
  | zero =>
    intro z hz hdz hr w hw hwz hr'
    have hz0 : z = 0 := Finsupp.ext fun i => by_contra fun h => absurd (hr i h) (Nat.not_lt_zero _)
    have hw0 : w = 0 := Finsupp.ext fun i => by_contra fun h => absurd (hr' i h) (Nat.not_lt_zero _)
    exact ⟨0, zero_mem _, 0, zero_mem _, by rw [map_zero, hz0], by rw [map_zero, map_zero, hw0,
      sub_zero]⟩
  | succ r ih =>
    intro z hz hdz hr w hw hwz hr'
    -- correct the components of rank `r`
    have hex (i : F.basis) :
        ∃ v ∈ N.deg (n + 1 - F.degree i), ∃ h ∈ N'.deg (n + 1 + 1 - F.degree i),
          F.rank i = r → N.d v = z i ∧ N'.d h = p.1 v - w i := by
      by_cases hi : F.rank i = r
      · have hz' : z i ∈ N.cycles (n - F.degree i) := ⟨hz i, by
          have := tensorDiff_apply_of_rank hz (i := i) fun j hj => hi ▸ Nat.lt_succ_iff.1 (hr j hj)
          exact this.symm.trans (DFunLike.congr_fun hdz i)⟩
        have hw' : N'.d (w i) = p.1 (z i) := by
          have := tensorDiff_apply_of_rank hw (i := i) fun j hj => hi ▸ Nat.lt_succ_iff.1 (hr' j hj)
          exact this.symm.trans (DFunLike.congr_fun hwz i)
        have e : n + 1 - F.degree i = n - F.degree i + 1 := by ring
        have e' : n + 1 + 1 - F.degree i = n - F.degree i + 1 + 1 := by ring
        obtain ⟨v, hv, h, hh, hd, hd'⟩ := hp _ _ hz' (w i) (e ▸ hw i) hw'
        exact ⟨v, e ▸ hv, h, e' ▸ hh, fun _ => ⟨hd, hd'⟩⟩
      · exact ⟨0, zero_mem _, 0, zero_mem _, fun h => absurd h hi⟩
    choose v hv h hh hd using hex
    let S := z.support ∪ w.support
    obtain ⟨V, hV, hVr, hV0, hVv⟩ := exists_tensor_of_rank (n + 1) r S hv
    obtain ⟨H, hH, hHr, hH0, hHh⟩ := exists_tensor_of_rank (n + 1 + 1) r S hh
    have hDV {i : F.basis} (hi : r ≤ F.rank i) : D V i = N.d (V i) :=
      tensorDiff_apply_of_rank hV fun j hj => (hVr j hj).trans_le hi
    have hDH {i : F.basis} (hi : r ≤ F.rank i) : D' H i = N'.d (H i) :=
      tensorDiff_apply_of_rank hH fun j hj => (hHr j hj).trans_le hi
    have hz0 {i : F.basis} (hi : i ∉ S) : z i = 0 := by_contra fun h =>
      hi (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h))
    have hw0 {i : F.basis} (hi : i ∉ S) : w i = 0 := by_contra fun h =>
      hi (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h))
    have top {i : F.basis} (hi : r ≤ F.rank i) :
        N.d (V i) = z i ∧ N'.d (H i) = p.1 (V i) - w i := by
      by_cases hS : i ∈ S
      · rcases hi.eq_or_lt with hi | hi
        · rw [hVv i hS hi.symm, hHh i hS hi.symm]
          exact hd i hi.symm
        · have hVi : V i = 0 := by_contra fun h => hi.ne (hVr i h).symm
          have hHi : H i = 0 := by_contra fun h => hi.ne (hHr i h).symm
          have hzi : z i = 0 := by_contra fun h => (Nat.lt_succ_iff.1 (hr i h)).not_gt hi
          have hwi : w i = 0 := by_contra fun h => (Nat.lt_succ_iff.1 (hr' i h)).not_gt hi
          rw [hVi, hHi, hzi, hwi, map_zero, map_zero, map_zero, sub_zero]
          exact ⟨rfl, rfl⟩
      · rw [hV0 i hS, hH0 i hS, hz0 hS, hw0 hS, map_zero, map_zero, map_zero, sub_zero]
        exact ⟨rfl, rfl⟩
    obtain ⟨v', hv', h', hh', hdv, hdh⟩ := ih (z - D V)
      (sub_mem hz (by simpa using hDm hV)) (by rw [map_sub, hdz, hDD, sub_zero])
      (fun i hi => lt_of_not_ge fun hri => hi (by
        rw [Finsupp.sub_apply, hDV hri, (top hri).1, sub_self]))
      (w - P V + D' H) (add_mem (sub_mem hw (hPm hV)) (by simpa using hDm' hH))
      (by rw [map_add, map_sub, hDD', add_zero, hwz, map_sub, hPD])
      (fun i hi => lt_of_not_ge fun hri => hi (by
        rw [Finsupp.add_apply, Finsupp.sub_apply, hDH hri, (top hri).2, hP]
        abel))
    refine ⟨v' + V, add_mem hv' hV, h' + H, add_mem hh' hH, ?_, ?_⟩
    · rw [map_add, hdv, sub_add_cancel]
    · rw [map_add, hdh, map_add]
      abel

end DerivedGeometry.DGModule
