/-
A capped half has infinite group.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCircles

/-!
# A capped half has infinite group

A half with a handle has infinite group with any of its circles capped, as the character of one
handle generator kills all circles.  A planar half has infinite group while two strands are left,
as the circle of one of them has infinite order.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_handleCharacter`: characters of the handles.
* `CyclicSurgery.Split.DoubledHalves.infinite_quotient_circleKernel`
-/

open Set Function Topology Surface FundamentalGroup

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] {S : Split M} (H : S.DoubledHalves)

/-- Any values in an abelian group on the handles of a half extend to a character that kills all
circles. -/
theorem exists_handleCharacter {b : Bool} (y : H.half b) {A : Type} [CommGroup A]
    (v : Fin H.genus ⊕ Fin H.genus → A) :
    ∃ χ : FundamentalGroup (H.half b) y →* A,
      (∀ x, v x ∈ χ.range) ∧ ∀ L, S.circleKernel y L ≤ χ.ker := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, S.num = m + 1 := ⟨S.num - 1, by have := S.num_pos; omega⟩
  let p : ℕ := if b then 1 else 2
  have hp : p = 1 ∨ p = 2 := by cases b <;> simp [p]
  have hpar : ∀ i : ℕ, decide (Odd (2 * i + p)) = b := fun i => by
    cases b <;> simp [p, parity_simps]
  have hmemb : ∀ (i : Fin (m + 1)) u, S.circle (2 * i + p) u ∈ H.half b := fun i u => by
    have h := H.circle_mem (2 * i + p) u
    rwa [hpar] at h
  let γ : Fin (m + 1) → C(Circle, H.half b) := fun i =>
    ⟨fun u => ⟨_, hmemb i u⟩, (S.circle _).continuous.subtype_mk (hmemb i)⟩
  have hγi : ∀ i, Injective (γ i) := fun i u v h =>
    congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h))
  have hγb : ∀ i u, ¬ IsPlanarAt (γ i u) := fun i u =>
    (H.not_isPlanarAt_iff b _).2 ⟨_, u, rfl⟩
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ => hij (Fin.ext
      ((filledCircles_modEq (hm.symm ▸ i.2 : (i : ℕ) < S.num) (hm.symm ▸ j.2 : (j : ℕ) < S.num)
        hp hp).1 (S.modEq_of_circle_eq (congrArg Subtype.val (hu.trans hv.symm)))).1)
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles (hm ▸ H.isOfType b) γ hγi hγb hγd y
  let ψ : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →* A :=
    FreeGroup.lift (Sum.elim v fun _ => 1)
  have hψ : ∀ j, ψ (peripheralWord H.genus m j) = 1 := fun j => by
    induction j using Fin.lastCases with
    | cast j => simp [peripheralWord_castSucc, ψ]
    | last =>
      rw [peripheralWord_last, map_inv, map_mul, map_list_prod, List.map_ofFn]
      have h1 : ψ (FreeGroup.map Sum.inl (surfaceRelator H.genus)) = 1 := by
        simp [ψ, surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]
      rw [h1, one_mul, inv_eq_one]
      exact List.prod_eq_one (by simp [List.mem_ofFn, ψ])
  refine ⟨ψ.comp Φ.toMonoidHom, ?_, fun L => S.circleKernel_le_of_representsLoop _
    fun l _ g hg' => ?_⟩
  · exact fun x => ⟨Φ.symm (FreeGroup.of (.inl x)), by simp [ψ]⟩
  · obtain ⟨k, ⟨i, hi, hk⟩, hlk⟩ := exists_filledCircles_modEq S.num_pos l
    obtain ⟨q, hq, rfl⟩ : ∃ q, (q = 1 ∨ q = 2) ∧ k = 2 * i + q := by
      rcases hk with rfl | rfl
      exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]
    have hlb : decide (Odd l) = b := H.decide_odd_eq (u := 1) (hg' 1 ▸ (g 1).2)
    have hqp : q = p := by
      have h2 : l % 2 = (2 * i + q) % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 S.num) hlk
      simp only [Nat.odd_iff] at hlb
      cases b <;> simp [p] at hlb ⊢ <;> omega
    subst hqp
    have hi' : i < m + 1 := hm ▸ Finset.mem_range.1 hi
    obtain rfl : g = γ ⟨i, hi'⟩ := ContinuousMap.ext fun u => Subtype.ext
      ((hg' u).trans (DFunLike.congr_fun (S.circle_eq_of_modEq hlk) u))
    obtain ⟨δ, z, hz, hΦz⟩ := hΦ ⟨i, hi'⟩
    refine ⟨z, hz, ?_⟩
    show ψ (Φ z) = 1
    rw [hΦz, map_zpow, hψ, one_zpow]

/-- With a handle a character of a half of infinite image kills all circles. -/
theorem exists_surjective_character (hg : H.genus ≠ 0) {b : Bool} (y : H.half b) :
    ∃ χ : FundamentalGroup (H.half b) y →* Multiplicative ℤ,
      Surjective χ ∧ ∀ L, S.circleKernel y L ≤ χ.ker := by
  obtain ⟨χ, hχ, hker⟩ := H.exists_handleCharacter y fun _ => Multiplicative.ofAdd (1 : ℤ)
  refine ⟨χ, fun z => ?_, hker⟩
  obtain ⟨x, hx⟩ := hχ (.inl ⟨0, Nat.pos_of_ne_zero hg⟩)
  exact ⟨x ^ z.toAdd, by rw [map_zpow, hx, ← ofAdd_zsmul]; simp⟩

/-- **A capped half has infinite group**, with a handle or while two strands are left. -/
theorem infinite_quotient_circleKernel {c : Bool} (y : H.half c) {J : Finset ℕ}
    (hJ : J ⊆ Finset.range S.num) (hroom : H.genus ≠ 0 ∨ H.HasRoom J) :
    Infinite (FundamentalGroup (H.half c) y ⧸ S.circleKernel y (filledCircles J)) := by
  by_cases hg : H.genus = 0
  · obtain ⟨j, hj, hjJ, hj'⟩ := hroom.resolve_left (not_not.2 hg)
    have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected c)
    let p : ℕ := if c then 1 else 2
    have hmem : ∀ u, S.circle (2 * j + p) u ∈ H.half c := fun u => by
      have h := H.circle_mem (2 * j + p) u
      rwa [show decide (Odd (2 * j + p)) = c by cases c <;> simp [p, parity_simps]] at h
    let f : C(Circle, H.half c) :=
      ⟨fun u => ⟨_, hmem u⟩, (S.circle _).continuous.subtype_mk hmem⟩
    obtain ⟨g, hgf⟩ := exists_representsLoop y f
    refine Infinite.of_injective
      (fun z : ℤ => QuotientGroup.mk' (S.circleKernel y (filledCircles J)) g ^ z)
      (injective_zpow_iff_not_isOfFinOrder.2 fun hfin => ?_)
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine H.zpow_notMem_filledCircles hJ hj hjJ (k := 2 * j + p) ?_ (fun _ => rfl) hgf hj'
      (Int.natCast_ne_zero.2 hn.ne') ?_
    · cases c <;> simp [p]
    · rw [zpow_natCast]
      rw [← map_pow] at hpow
      exact (QuotientGroup.eq_one_iff _).1 hpow
  · obtain ⟨χ, hχ, hker⟩ := H.exists_surjective_character hg y
    exact Infinite.of_surjective (QuotientGroup.lift _ χ (hker _))
      fun z => (hχ z).imp' QuotientGroup.mk fun d hd => hd

end CyclicSurgery.Split.DoubledHalves

end
