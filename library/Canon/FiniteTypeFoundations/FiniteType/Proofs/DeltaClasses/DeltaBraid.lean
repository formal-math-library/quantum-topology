/-
Pure braids in a quotient where the squares of neighbouring generators commute.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking

/-!
# Pure braids modulo delta moves

A delta move inserts the commutator of the full twists of the two neighbouring pairs among three
strands.  When a homomorphism on the braid group kills all of these commutators, the images of
the pure braids commute, and the image of a pure braid depends only on the signed numbers of
crossings of its pairs of strands.

## Main results

* `Canon.BraidGroup.commute_map_pure_of_delta`: the images of pure braids commute.
* `Canon.BraidGroup.map_eq_one_of_crossingCount_eq_zero`: a pure braid without signed crossings
  has trivial image.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- The images of the squares of neighbouring generators commute. -/
def RespectsDelta (φ : BraidGroup n →* G) : Prop :=
  ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → Commute (φ (σ i ^ 2)) (φ (σ j ^ 2))

theorem RespectsDelta.comp_inclusion {φ : BraidGroup (n + 1) →* G} (h : RespectsDelta φ) :
    RespectsDelta (φ.comp (inclusion n.le_succ)) := fun i j hij => by
  simp only [MonoidHom.comp_apply, map_pow, inclusion_σ]
  simpa only [map_pow] using h ⟨i, by omega⟩ ⟨j, by omega⟩ hij

private theorem toLast_mem_upper (n : ℕ) {d j : ℕ} (hd : d ≤ j) :
    toLast n j ∈ upperSubgroup (n + 1) d := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
  rw [natGen_of_lt (show n - 1 - (l : ℕ) < n + 1 - 1 by omega)]
  exact Subgroup.subset_closure ⟨_, show d ≤ n - 1 - (l : ℕ) by omega, rfl⟩

private theorem commute_lastLoop {φ : BraidGroup (n + 1) →* G} (h : RespectsDelta φ) (k : Fin n)
    {i : Fin (n + 1 - 1)} (hi : (i : ℕ) = 0) :
    Commute (φ (lastLoop n k)) (φ (σ i ^ 2)) := by
  have hup : ∀ c ∈ upperSubgroup (n + 1) 2, Commute (φ c) (φ (σ i ^ 2)) := fun c hc =>
    ((commute_of_mem_upper hc (i := i) (by omega)).pow_right 2).map φ
  have conj : ∀ c ∈ upperSubgroup (n + 1) 2, ∀ x, Commute (φ x) (φ (σ i ^ 2)) →
      Commute (φ (c * x * c⁻¹)) (φ (σ i ^ 2)) := fun c hc x hx => by
    rw [map_mul, map_mul, map_inv]
    exact ((hup c hc).mul_left hx).mul_left (hup c hc).inv_left
  obtain ⟨k, hk⟩ := k
  have h0 : natGen (n + 1) 0 = σ i := by
    rw [natGen_of_lt (show 0 < n + 1 - 1 by omega)]
    exact congrArg σ (Fin.ext hi.symm)
  unfold lastLoop
  match k, hk with
  | 0, hk =>
    rcases lt_or_ge 1 n with hn | hn
    · rw [toLast_succ n (show 0 + 1 < n by omega), h0]
      let t : BraidGroup (n + 1) := natGen (n + 1) (0 + 1)
      have hb : σ i * t * σ i = t * σ i * t := by
        rw [← h0]
        exact natGen_braid (by omega)
      have hs : Commute (σ i ^ 2) (t * σ i ^ 2 * t) := by
        refine Commute.pow_left ?_ 2
        show σ i * (t * σ i ^ 2 * t) = t * σ i ^ 2 * t * σ i
        calc σ i * (t * σ i ^ 2 * t) = σ i * t * σ i * σ i * t := by simp [pow_two, mul_assoc]
          _ = t * σ i * (t * σ i * t) := by rw [hb]; simp [mul_assoc]
          _ = _ := by rw [← hb]; simp [pow_two, mul_assoc]
      have ht : Commute (φ (σ i ^ 2)) (φ (t ^ 2)) := by
        have e : t = σ ⟨1, by omega⟩ := natGen_of_lt (by omega)
        rw [e]
        exact h i ⟨1, by omega⟩ (by simp [hi])
      have hc : Commute (φ (t * σ i ^ 2 * t⁻¹)) (φ (σ i ^ 2)) := by
        rw [show t * σ i ^ 2 * t⁻¹ = t * σ i ^ 2 * t * (t ^ 2)⁻¹ by group, map_mul, map_inv]
        exact ((hs.map φ).symm).mul_left ht.symm.inv_left
      convert conj _ (toLast_mem_upper n (show 2 ≤ 0 + 1 + 1 by omega)) _ hc using 2
      simp only [t]
      group
    · rw [toLast_of_le n (show n ≤ 0 + 1 by omega), h0]
      simp
  | 1, hk =>
    refine conj _ (toLast_mem_upper n le_rfl) _ ?_
    rw [natGen_of_lt (show 1 < n + 1 - 1 by omega)]
    exact (h i ⟨1, by omega⟩ (by simp [hi])).symm
  | k + 2, hk =>
    refine hup _ ?_
    have hm : natGen (n + 1) (k + 2) ∈ upperSubgroup (n + 1) 2 := by
      rw [natGen_of_lt (show k + 2 < n + 1 - 1 by omega)]
      exact Subgroup.subset_closure ⟨_, show 2 ≤ k + 2 by omega, rfl⟩
    exact mul_mem (mul_mem (toLast_mem_upper n (show 2 ≤ k + 2 + 1 by omega)) (pow_mem hm 2))
      (inv_mem (toLast_mem_upper n (show 2 ≤ k + 2 + 1 by omega)))

private theorem commute_sq_first : ∀ {n : ℕ} (φ : BraidGroup n →* G), RespectsDelta φ →
    ∀ p ∈ pureBraidGroup n, ∀ i : Fin (n - 1), (i : ℕ) = 0 → Commute (φ p) (φ (σ i ^ 2))
  | 0, _, _, _, _, i, _ => i.elim0
  | n + 1, φ, h, p, hp, i, hi => by
    obtain ⟨x, b, e⟩ := exists_combed ⟨p, hp⟩
    obtain rfl : p = pureLoop n x * pureInclusion n b := congrArg Subtype.val e
    rw [map_mul]
    refine Commute.mul_left ?_ ?_
    · rw [coe_pureLoop]
      clear hp e b
      induction x using FreeGroup.induction_on with
      | C1 => simp
      | of k =>
        rw [FreeGroup.lift_apply_of]
        exact commute_lastLoop h k hi
      | inv_of k ih =>
        rw [map_inv, map_inv]
        exact ih.inv_left
      | mul a b iha ihb =>
        rw [map_mul, map_mul]
        exact iha.mul_left ihb
    · rw [coe_pureInclusion]
      rcases lt_or_ge 1 n with hn | hn
      · have := commute_sq_first (φ.comp (inclusion n.le_succ)) h.comp_inclusion _ b.2
          ⟨0, by omega⟩ rfl
        have hi0 : i = (⟨0, show 0 < n + 1 - 1 by omega⟩ : Fin (n + 1 - 1)) := Fin.ext hi
        rw [hi0]
        simp only [MonoidHom.comp_apply, map_pow, inclusion_σ] at this
        rw [map_pow]
        exact this
      · have : (b : BraidGroup n) = 1 := by
          induction (b : BraidGroup n) using induction_on with
          | one => rfl
          | σ_mul j _ _ => exact absurd j.2 (by omega)
          | inv_σ_mul j _ _ => exact absurd j.2 (by omega)
        simp [this]

/-- The images of pure braids commute when those of neighbouring squares do. -/
theorem commute_map_pure_of_delta {φ : BraidGroup n →* G} (h : RespectsDelta φ)
    (p q : pureBraidGroup n) : Commute (φ p) (φ q) := by
  induction (closure_bands n ▸ Subgroup.mem_top q : q ∈ Subgroup.closure _)
    using Subgroup.closure_induction with
  | one => simp
  | mul a b _ _ ha hb =>
    rw [Subgroup.coe_mul, map_mul]
    exact ha.mul_right hb
  | inv a _ ha =>
    rw [Subgroup.coe_inv, map_inv]
    exact ha.inv_right
  | mem g hg =>
    obtain ⟨a, b, hab⟩ := hg
    obtain ⟨h0, u, rfl, -, -⟩ := hab.exists_first
    have hp : u⁻¹ * (p : BraidGroup n) * u ∈ pureBraidGroup n := by
      simp [pureBraidGroup, MonoidHom.mem_ker, show toPerm (p : BraidGroup n) = 1 from p.2]
    have := (commute_sq_first φ h _ hp ⟨0, h0⟩ rfl).map (MulAut.conj (φ u)).toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    show Commute (φ p) (φ (u * σ ⟨0, h0⟩ ^ 2 * u⁻¹))
    convert this using 1
    · simp only [map_mul, map_inv]
      group
    · simp only [map_mul, map_inv]

/-- Band elements of one pair have one image. -/
theorem map_band_eq_of_delta {φ : BraidGroup n →* G} (h : RespectsDelta φ) {a b : Fin n}
    {g g' : pureBraidGroup n} (hg : IsBand a b g) (hg' : IsBand a b g') :
    φ g = φ g' := by
  obtain ⟨p, rfl⟩ := hg.exists_conj hg'
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
    (commute_map_pure_of_delta h p g).eq, mul_inv_cancel_right]

/-- A pure braid without signed crossings has trivial image. -/
theorem map_eq_one_of_crossingCount_eq_zero {φ : BraidGroup n →* G} (h : RespectsDelta φ)
    (q : pureBraidGroup n)
    (hq : ∀ z : Sym2 (Fin n), ¬z.IsDiag → crossingCount (q : BraidGroup n) id z = 0) :
    φ q = 1 := by
  have hc := inv_mul_mem_commutator (p := 1) (q := q) fun z hz => by
    rw [hq z hz]
    exact congrArg Multiplicative.toAdd (map_one (pureCrossingCount id z))
  rw [inv_one, one_mul] at hc
  have : ⁅pureBraidGroup n, pureBraidGroup n⁆ ≤ φ.ker :=
    Subgroup.commutator_le.mpr fun a ha b hb => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact commute_map_pure_of_delta h ⟨a, ha⟩ ⟨b, hb⟩
  exact this hc

end Canon.BraidGroup

end
