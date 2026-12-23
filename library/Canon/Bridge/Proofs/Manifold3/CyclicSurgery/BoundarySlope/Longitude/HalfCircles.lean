/-
The circles of a half of the surface with some of them capped.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Surface.PuncturedBasis.Words
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The circles of a half, some capped

A half is a surface bounded by the circles of one parity.  A circle of it which is not capped
stays of infinite order when some others are capped, if the half has a handle or one more circle
is left.

## Main results

* `Surface.zpow_peripheralWord_last_notMem`: the statement in the free basis.
* `CyclicSurgery.Split.DoubledHalves.zpow_notMem_circleKernel`,
  `CyclicSurgery.Split.DoubledHalves.zpow_notMem_filledCircles`: the statement in a half.
-/

open Set Function Topology Surface FundamentalGroup

noncomputable section

namespace Surface

/-- With some of the other circles killed the last circle has infinite order, if there is a handle
or one of the others is left. -/
theorem zpow_peripheralWord_last_notMem {g m : ℕ} {A : Set (Fin m)}
    (h : g ≠ 0 ∨ ∃ j, j ∉ A) {n : ℤ} (hn : n ≠ 0) :
    peripheralWord g m (Fin.last m) ^ n ∉
      Subgroup.normalClosure ((fun j => FreeGroup.of (Sum.inr j)) '' A) := by
  classical
  intro hmem
  rcases h with hg | ⟨j, hj⟩
  · let ψ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* FreeGroup (Fin g ⊕ Fin g) :=
      FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)
    have hA : Subgroup.normalClosure ((fun i => FreeGroup.of (Sum.inr i)) '' A) ≤ ψ.ker :=
      Subgroup.normalClosure_le_normal (by rintro _ ⟨i, -, rfl⟩; simp [ψ])
    have hR : ψ (FreeGroup.map Sum.inl (surfaceRelator g)) = surfaceRelator g :=
      DFunLike.congr_fun (show ψ.comp (FreeGroup.map Sum.inl) = MonoidHom.id _ from
        FreeGroup.ext_hom _ _ fun x => by simp [ψ]) _
    have hprod : ψ (List.ofFn fun i => FreeGroup.of (Sum.inr i)).prod = 1 := by
      rw [map_list_prod, List.map_ofFn]
      exact List.prod_eq_one (by simp [List.mem_ofFn, ψ])
    have h1 := MonoidHom.mem_ker.1 (hA hmem)
    rw [map_zpow, peripheralWord_last, map_inv, map_mul, hR, hprod, mul_one, inv_zpow,
      inv_eq_one, IsMulTorsionFree.zpow_eq_one_iff_left hn] at h1
    exact surfaceRelator_ne_one hg h1
  · let χ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative ℤ :=
      FreeGroup.lift (Sum.elim (fun _ => 1) fun i => if i = j then .ofAdd 1 else 1)
    have hA : Subgroup.normalClosure ((fun i => FreeGroup.of (Sum.inr i)) '' A) ≤ χ.ker :=
      Subgroup.normalClosure_le_normal (by
        rintro _ ⟨i, hi, rfl⟩
        simp [χ, show i ≠ j from fun e => hj (e ▸ hi)])
    have hR : χ (FreeGroup.map Sum.inl (surfaceRelator g)) = 1 :=
      DFunLike.congr_fun (show χ.comp (FreeGroup.map Sum.inl) = 1 from
        FreeGroup.ext_hom _ _ fun x => by simp [χ]) _
    have hprod : χ (List.ofFn fun i => FreeGroup.of (Sum.inr i)).prod = .ofAdd 1 := by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      simp [χ]
    have h1 := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 (hA hmem))
    rw [map_zpow, peripheralWord_last, map_inv, map_mul, hR, hprod] at h1
    simp at h1
    exact hn h1

end Surface

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] {S : Split M} (H : S.DoubledHalves)

/-- **A circle left in a half has infinite order.**  It is of the parity of the half and is
congruent to none of the capped circles, and the half has a handle or another such circle. -/
theorem zpow_notMem_circleKernel {b : Bool} {y : H.half b} {k : ℕ} {f : C(Circle, H.half b)}
    (hf : ∀ u, (f u : M) = S.circle k u) {c : FundamentalGroup (H.half b) y}
    (hc : RepresentsLoop c f) {L : Set ℕ} (hk : ∀ l ∈ L, ¬ k ≡ l [MOD 2 * S.num])
    (hroom : H.genus ≠ 0 ∨ ∃ k', decide (Odd k') = b ∧ ¬ k' ≡ k [MOD 2 * S.num] ∧
      ∀ l ∈ L, ¬ k' ≡ l [MOD 2 * S.num])
    {n : ℤ} (hn : n ≠ 0) : c ^ n ∉ S.circleKernel y L := by
  classical
  have hkb : decide (Odd k) = b := H.decide_odd_eq (u := 1) (hf 1 ▸ (f 1).2)
  obtain ⟨m, hm⟩ : ∃ m, S.num = m + 1 := ⟨S.num - 1, by have := S.num_pos; omega⟩
  -- the circles of the half, numbered by the strands, with `k` last
  let p : ℕ := if b then 1 else 2
  have hex : ∀ l, decide (Odd l) = b → ∃ i : Fin (m + 1), l ≡ 2 * i + p [MOD 2 * S.num] :=
    fun l hl => by
    obtain ⟨l', ⟨i, hi, hl'⟩, hll⟩ := exists_filledCircles_modEq S.num_pos l
    refine ⟨⟨i, hm ▸ Finset.mem_range.1 hi⟩, ?_⟩
    have hpar : l % 2 = l' % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 S.num) hll
    suffices l' = 2 * i + p from this ▸ hll
    simp only [Nat.odd_iff] at hl
    cases b <;> simp [p] at hl ⊢ <;> omega
  have hpar : ∀ i : ℕ, decide (Odd (2 * i + p)) = b := fun i => by
    cases b <;> simp [p, parity_simps]
  have hp : p = 1 ∨ p = 2 := by cases b <;> simp [p]
  obtain ⟨i₀, hi₀⟩ := hex k hkb
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap (Fin.last m) i₀
  let num : Fin (m + 1) → ℕ := fun i => 2 * (e i : ℕ) + p
  have hmemb : ∀ i u, S.circle (num i) u ∈ H.half b := fun i u => by
    have h := H.circle_mem (num i) u
    rwa [show decide (Odd (num i)) = b from hpar _] at h
  let γ : Fin (m + 1) → C(Circle, H.half b) := fun i =>
    ⟨fun u => ⟨S.circle (num i) u, hmemb i u⟩, (S.circle _).continuous.subtype_mk _⟩
  have hnum : ∀ i j, num i ≡ num j [MOD 2 * S.num] → i = j := fun i j h => by
    have hi : (e i : ℕ) < S.num := hm.symm ▸ (e i).2
    have hj : (e j : ℕ) < S.num := hm.symm ▸ (e j).2
    exact e.injective (Fin.ext ((filledCircles_modEq hi hj hp hp).1 h).1)
  have hγi : ∀ i, Injective (γ i) := fun i u v h =>
    congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h))
  have hγb : ∀ i u, ¬ IsPlanarAt (γ i u) := fun i u =>
    (H.not_isPlanarAt_iff b _).2 ⟨num i, u, rfl⟩
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ => hij (hnum i j
      (S.modEq_of_circle_eq (congrArg Subtype.val (hu.trans hv.symm))))
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles (hm ▸ H.isOfType b) γ hγi hγb hγd y
  have hγ : ∀ (l : ℕ) (i : Fin (m + 1)) (g : C(Circle, H.half b)),
      (∀ u, (g u : M) = S.circle l u) → l ≡ num i [MOD 2 * S.num] → g = γ i :=
    fun l i g hg hli => ContinuousMap.ext fun u => Subtype.ext
      ((hg u).trans (DFunLike.congr_fun (S.circle_eq_of_modEq hli) u))
  let A : Set (Fin m) := {j | ∃ l ∈ L, l ≡ num j.castSucc [MOD 2 * S.num]}
  have hlast : num (Fin.last m) = 2 * (i₀ : ℕ) + p := by simp [num, e]
  set N := Subgroup.normalClosure
    ((fun j => (FreeGroup.of (Sum.inr j) : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m))) '' A)
  have hker : S.circleKernel y L ≤ ((QuotientGroup.mk' N).comp Φ.toMonoidHom).ker :=
    S.circleKernel_le_of_representsLoop _ fun l hl g hg => by
      obtain ⟨i, hi⟩ := hex l (H.decide_odd_eq (u := 1) (hg 1 ▸ (g 1).2))
      obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
      obtain rfl := hγ l j g hg hi
      induction j using Fin.lastCases with
      | last =>
        exact absurd ((hlast ▸ hi₀ : k ≡ num (Fin.last m) [MOD 2 * S.num]).trans hi.symm) (hk l hl)
      | cast j =>
        obtain ⟨δ, z, hz, hΦz⟩ := hΦ j.castSucc
        refine ⟨z, hz, (QuotientGroup.eq_one_iff _).2 ?_⟩
        show Φ z ∈ N
        rw [hΦz, peripheralWord_castSucc]
        exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure
          (mem_image_of_mem _ (show j ∈ A from ⟨l, hl, hi⟩))) _
  intro hmem
  obtain ⟨δ, z, hz, hΦz⟩ := hΦ (Fin.last m)
  obtain ⟨a, ha⟩ := isConj_iff.1
    (hz.isConj (hγ k (Fin.last m) f hf (hlast ▸ hi₀) ▸ hc))
  have hzn : (QuotientGroup.mk' N) (peripheralWord H.genus m (Fin.last m) ^ ((δ : ℤ) * n)) = 1 := by
    rw [zpow_mul, ← hΦz, ← map_zpow]
    have h1 : (QuotientGroup.mk' N).comp Φ.toMonoidHom (a * z ^ n * a⁻¹) = 1 := by
      rw [← conj_zpow, ha]
      exact hker hmem
    rw [map_mul, map_mul, map_inv, conj_eq_one_iff, map_zpow] at h1
    rw [map_zpow, map_zpow]
    exact h1
  refine zpow_peripheralWord_last_notMem ?_ (mul_ne_zero δ.ne_zero hn)
    ((QuotientGroup.eq_one_iff _).1 hzn)
  refine hroom.imp_right fun ⟨k', hk'b, hk'k, hk'L⟩ => ?_
  obtain ⟨i, hi⟩ := hex k' hk'b
  obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
  induction j using Fin.lastCases with
  | last => exact absurd (hi.trans (hlast ▸ hi₀).symm) hk'k
  | cast j => exact ⟨j, fun ⟨l, hl, hlj⟩ => hk'L l hl (hi.trans hlj.symm)⟩

/-- **An end of a strand left open has infinite order in its half.**  The half has a handle or
another strand is left. -/
theorem zpow_notMem_filledCircles {b : Bool} {y : H.half b} {L : Finset ℕ}
    (hL : L ⊆ Finset.range S.num) {i : ℕ} (hi : i < S.num) (hiL : i ∉ L) {k : ℕ}
    (hk : k = 2 * i + 1 ∨ k = 2 * i + 2) {f : C(Circle, H.half b)}
    (hf : ∀ u, (f u : M) = S.circle k u) {c : FundamentalGroup (H.half b) y}
    (hc : RepresentsLoop c f) (hroom : H.genus ≠ 0 ∨ ∃ i' < S.num, i' ∉ L ∧ i' ≠ i)
    {n : ℤ} (hn : n ≠ 0) : c ^ n ∉ S.circleKernel y (filledCircles L) := by
  have hkb : decide (Odd k) = b := H.decide_odd_eq (u := 1) (hf 1 ▸ (f 1).2)
  have key : ∀ i' < S.num, i' ∉ L → ∀ p, p = 1 ∨ p = 2 →
      ∀ l ∈ filledCircles L, ¬ 2 * i' + p ≡ l [MOD 2 * S.num] := by
    rintro i' hi' hi'L p hp l ⟨j, hj, hl⟩ hmod
    obtain ⟨q, hq, rfl⟩ : ∃ q, (q = 1 ∨ q = 2) ∧ l = 2 * j + q := by
      rcases hl with rfl | rfl
      exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]
    exact hi'L (((filledCircles_modEq hi' (Finset.mem_range.1 (hL hj)) hp hq).1 hmod).1 ▸ hj)
  obtain ⟨p, hp, rfl⟩ : ∃ p, (p = 1 ∨ p = 2) ∧ k = 2 * i + p := by
    rcases hk with rfl | rfl
    exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]
  refine H.zpow_notMem_circleKernel hf hc (key i hi hiL p hp) ?_ hn
  refine hroom.imp_right fun ⟨i', hi', hi'L, hne⟩ => ⟨2 * i' + p, ?_, fun h =>
    hne ((filledCircles_modEq hi' hi hp hp).1 h).1, key i' hi' hi'L p hp⟩
  rw [← hkb]
  simp [Nat.odd_iff, Nat.add_mod]

end CyclicSurgery.Split.DoubledHalves

end
