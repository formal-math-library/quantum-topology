import Canon.Lemmas.Checks.LambdaLattice.TwoRows.Vertical
import Canon.Lemmas.LambdaLattice.OfCommutingSquares

/-!
# Two rows of commuting squares extend to one λ-lattice

Chen's Proposition 1.2.5, after Popa: two rows of commuting squares are the first two rows of a
λ-lattice of commuting squares, whose algebra `A i j` is the commutant of `e 1, …, e (i - 1)` in
`A 1 j`. No trace is needed. The λ-lattice is the only one with these two rows.

## Main definitions and results

* `Checks.TwoRows.extension S`: the λ-lattice.
* `Checks.TwoRows.ofLattice_bijective`: every pair of rows comes from exactly one λ-lattice.
* `Checks.TwoRows.mem_alg_iff`: the algebras of a λ-lattice from those of its second row.
-/

open Module

namespace Checks

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

namespace TwoRows

variable (S : TwoRows 𝔄)

/-- The vertical expectation of `e (i + 1)` is `d⁻²`. -/
theorem vert_e {i j : ℕ} (hij : i + 2 ≤ j) :
    S.vert i j (S.e (i + 1)) = ((S.modulus : ℂ)⁻¹ ^ 2) • 1 := by
  rcases i with _ | i
  · exact S.el_e hij
  · refine S.vert_eq (S.e_mem_row le_rfl hij) ((S.row _ j).smul_mem (one_mem _) _) ?_
    rw [S.e_mul_e_succ_mul_e _ (by omega), smul_mul_assoc, one_mul]

/-- The horizontal expectation carries each row into itself, also where the algebras are the
scalars. -/
theorem er_mem_row' {i j : ℕ} {x : 𝔄} (hx : x ∈ S.row i (j + 1)) : S.er 0 j x ∈ S.row i j := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [S.row_eq_bot (by omega), StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [S.er_of_mem ((S.alg 0 j).algebraMap_mem c)]
    exact (S.row i j).algebraMap_mem c
  · exact S.er_mem_row h hx

/-- **The extension of two rows to a λ-lattice of commuting squares.** From the second row on, the
algebra `A i j` is the commutant of `e 1, …, e (i - 1)` in `A 1 j`. -/
noncomputable def extension : CommutingSquareLattice 𝔄 where
  alg := S.row
  condR i j :=
    { toFun := fun x => ⟨S.er 0 j x, S.er_mem_row' x.2⟩
      map_add' := fun x y => Subtype.ext (S.er_add (S.row_le _ _ x.2) (S.row_le _ _ y.2))
      map_smul' := fun c x => Subtype.ext (S.er_smul c (S.row_le _ _ x.2)) }
  condL i j :=
    { toFun := fun x => ⟨S.vert i j x, S.vert_mem x.2⟩
      map_add' := fun x y => Subtype.ext (S.vert_add x.2 y.2)
      map_smul' := fun c x => Subtype.ext (S.vert_smul c x.2) }
  e := S.e
  modulus := S.modulus
  alg_eq_bot _ _ h := S.row_eq_bot h
  alg_mono _ _ _ _ h h' := S.row_mono h h'
  nontrivial := S.nontrivial
  alg_finite i j := inferInstanceAs (FiniteDimensional ℂ (S.row i j).toSubalgebra.toSubmodule)
  exists_mem_alg := S.exists_mem_alg
  condR_of_mem i j x hx := S.er_of_mem (S.row_le _ _ hx)
  condR_mul_mul i j a b x y h := by
    change S.er 0 j y = _
    rw [h]
    exact S.er_mul_mul (S.row_le _ _ a.2) (S.row_le _ _ b.2) (S.row_le _ _ x.2)
  condR_nonneg i j x := by
    have hx := S.row_le _ _ x.2
    have hxx : star (x : 𝔄) * x ∈ S.row i (j + 1) := mul_mem (star_mem x.2) x.2
    obtain ⟨y, hy⟩ := S.condR_nonneg 0 j ⟨x, hx⟩
    have h : S.er 0 j (star (x : 𝔄) * x) = star (y : 𝔄) * y := by
      rw [S.er_eq (mul_mem (star_mem hx) hx)]
      exact congrArg Subtype.val hy
    obtain ⟨c, hc, hc'⟩ := S.exists_star_mul_self_row (S.er_mem_row' hxx) y.2 h
    exact ⟨⟨c, hc⟩, Subtype.ext hc'⟩
  condR_faithful i j x h := by
    have h1 : S.er 0 j (star (x : 𝔄) * x) = 0 := congrArg Subtype.val h
    have hx := S.row_le _ _ x.2
    rw [S.er_eq (mul_mem (star_mem hx) hx)] at h1
    exact Subtype.ext (show (x : 𝔄) = 0 from
      congrArg Subtype.val (S.condR_faithful 0 j ⟨x, hx⟩ (Subtype.ext h1)))
  condL_of_mem i j x hx := S.vert_of_mem hx
  condL_mul_mul i j a b x y h := by
    change S.vert i j y = _
    rw [h]
    exact S.vert_mul_mul a.2 b.2 x.2
  condL_nonneg i j x := by
    obtain ⟨y, hy, h⟩ := S.exists_vert_star_mul_self x.2
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  condL_faithful i j x h :=
    Subtype.ext (S.eq_zero_of_vert_star_mul_self x.2 (congrArg Subtype.val h))
  condL_condR i j hij x := Subtype.ext (S.vert_er hij x.2)
  e_zero := S.e_zero
  e_mem j hj := S.e_mem_row (by omega) le_rfl
  e_isStarProjection := S.e_isStarProjection
  e_mul_comm := S.e_mul_comm
  modulus_pos := S.modulus_pos
  e_mul_e_succ_mul_e := S.e_mul_e_succ_mul_e
  e_succ_mul_e_mul_e_succ := S.e_succ_mul_e_mul_e_succ
  e_mul_mul_e i j hij x := S.e_mul_mul_e_eq (i := 0) (Nat.zero_le j) (S.row_le _ _ x.2)
  e_mul_mul_e' i j hi hij x := by
    obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact (S.vert_spec x.2).2
  finrank_alg_succ i j hij := S.dim_eq hij
  finrank_alg_mul_e i j hij := by
    have h : right (S.row i (j + 1)) (S.e j) = right (S.row i j) (S.e j) := by
      refine le_antisymm ?_ (Submodule.map_mono (S.row_mono le_rfl (Nat.le_succ j)))
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨y, hy, h⟩ := S.exists_mul_e_row hij hb
      exact ⟨y, hy, h.symm⟩
    exact (congrArg (fun V : Submodule ℂ 𝔄 => finrank ℂ V) h).trans (finrank_right_eq fun y hy h =>
      S.eq_zero_of_mul_e (by omega) (S.row_le _ _ hy) h)
  condR_e i j hij x hx := by
    change S.er 0 j x = _
    rw [hx, S.er_e (i := 0) (by simp; omega)]
  condL_e i j hij x hx := by
    change S.vert i j x = _
    rw [hx, S.vert_e hij]

/-- Two systems of two rows with the same algebras, Jones projections, modulus and expectations are
equal. -/
theorem ext_of_er_el {S T : TwoRows 𝔄} (halg : S.alg = T.alg) (he : S.e = T.e)
    (hm : S.modulus = T.modulus) (hR : ∀ i j x, x ∈ S.alg i (j + 1) → S.er i j x = T.er i j x)
    (hL : ∀ j x, x ∈ S.alg 0 j → S.el j x = T.el j x) : S = T := by
  obtain ⟨alg, condR, condL, e, modulus⟩ := S
  obtain ⟨alg', condR', condL', e', modulus'⟩ := T
  simp only at halg he hm
  subst halg he hm
  have hR' : condR = condR' := by
    funext i j
    ext x
    have h1 := hR i j x x.2
    rw [er_eq _ x.2, er_eq _ x.2] at h1
    exact h1
  have hL' : condL = condL' := by
    funext j
    ext x
    have h1 := hL j x x.2
    rw [el_eq _ x.2, el_eq _ x.2] at h1
    exact h1
  subst hR' hL'
  rfl

/-- The first two rows of the extension are the given ones. -/
theorem ofLattice_extension : ofLattice S.extension = S := by
  have halg : (ofLattice S.extension).alg = S.alg := by
    funext i j
    fin_cases i
    exacts [rfl, S.row_one j]
  refine ext_of_er_el halg rfl rfl (fun i j x hx => ?_) fun j x hx => ?_
  · rw [er_eq _ hx]
    change S.er 0 j x = _
    fin_cases i
    · rfl
    · exact (S.er_one_eq (S.row_one (j + 1) ▸ hx)).symm
  · rw [el_eq _ hx]
    rfl

/-- A λ-lattice is determined by its first two rows. -/
theorem ofLattice_injective : Function.Injective (ofLattice (𝔄 := 𝔄)) := by
  intro L L' h
  have he : L.e = L'.e := congrArg TwoRows.e h
  have hm : L.modulus = L'.modulus := congrArg TwoRows.modulus h
  have h0 : L.alg 0 = L'.alg 0 := congrArg (fun S : TwoRows 𝔄 => S.alg 0) h
  have h1 : L.alg 1 = L'.alg 1 := congrArg (fun S : TwoRows 𝔄 => S.alg 1) h
  have key (L : CommutingSquareLattice 𝔄) {i j : ℕ} (hi : 1 ≤ i) {x : 𝔄} :
      x ∈ L.alg (i + 1) j ↔ x ∈ L.alg i j ∧ L.e i * x = x * L.e i := by
    refine ⟨fun hx => ⟨L.alg_succ_le i j hx, L.e_mul_comm_of_mem' hi le_rfl hx⟩, fun ⟨hx, hc⟩ => ?_⟩
    rcases Nat.lt_or_ge i j with hij | hji
    · have h := L.e_mul_mul_e_eq' hi hij hx
      rw [hc, mul_assoc, (L.e_isStarProjection i hi).isIdempotentElem] at h
      have h2 := L.eq_zero_of_mul_e_eq_zero' hi (sub_mem hx (L.alg_succ_le i j (L.el_mem i j x)))
        (by rw [sub_mul, h, sub_self])
      rw [sub_eq_zero.1 h2]
      exact L.el_mem i j x
    · rw [L.alg_eq_bot (i + 1) j (by omega), ← L.alg_eq_bot i j hji]
      exact hx
  have halg : L.alg = L'.alg := by
    have h2 : ∀ i, L.alg (i + 1) = L'.alg (i + 1) := fun i => by
      induction i with
      | zero => exact h1
      | succ i ih =>
        funext j
        ext x
        rw [key L (by omega), key L' (by omega), ih, he]
    funext i
    rcases i with _ | i
    exacts [h0, h2 i]
  have hbot (L : CommutingSquareLattice 𝔄) {i j k l : ℕ} (h : j ≤ i) (h' : l ≤ k) {x : 𝔄}
      (hx : x ∈ L.alg i j) : x ∈ L.alg k l := by
    rwa [L.alg_eq_bot k l h', ← L.alg_eq_bot i j h]
  refine CommutingSquareLattice.ext_of_er_el halg he hm (fun i j x hx => ?_) fun i j x hx => ?_
  · have hx' : x ∈ L'.alg i (j + 1) := halg ▸ hx
    rcases Nat.lt_or_ge j i with hji | hij
    · rw [L.er_of_mem (hbot L hji hji.le hx), L'.er_of_mem (hbot L' hji hji.le hx')]
    · rw [← L.er_eq_er (Nat.zero_le i) hij hx, ← L'.er_eq_er (Nat.zero_le i) hij hx']
      exact congrArg (fun S : TwoRows 𝔄 => S.er 0 j x) h
  · have hx' : x ∈ L'.alg i j := halg ▸ hx
    rcases Nat.lt_or_ge i j with hij | hji
    · rcases i with _ | i
      · exact congrArg (fun S : TwoRows 𝔄 => S.el j x) h
      · have h1 := L.e_mul_mul_e_eq' (by omega) hij hx
        have h2 := L'.e_mul_mul_e_eq' (by omega) hij hx'
        rw [← he, h1] at h2
        have h3 : L'.el (i + 1) j x ∈ L.alg (i + 1 + 1) j := halg ▸ L'.el_mem (i + 1) j x
        exact sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := i + 1) (by omega)
          (L.alg_succ_le _ j (sub_mem (L.el_mem _ j x) h3)) (by rw [sub_mul, h2, sub_self]))
    · rw [L.el_of_mem (hbot L hji (by omega) hx), L'.el_of_mem (hbot L' hji (by omega) hx')]

/-- **Two rows of commuting squares extend to exactly one λ-lattice.** -/
theorem ofLattice_bijective : Function.Bijective (ofLattice (𝔄 := 𝔄)) :=
  ⟨ofLattice_injective, fun S => ⟨S.extension, S.ofLattice_extension⟩⟩

/-- In a λ-lattice of commuting squares the algebra `A i j` consists of the elements of `A 1 j` that
commute with `e 1, …, e (i - 1)`. -/
theorem mem_alg_iff (L : CommutingSquareLattice 𝔄) {i j : ℕ} (hi : 1 ≤ i) {x : 𝔄} :
    x ∈ L.alg i j ↔ x ∈ L.alg 1 j ∧ ∀ k, 1 ≤ k → k < i → L.e k * x = x * L.e k := by
  obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have h : L.alg = (ofLattice L).row := congrArg CommutingSquareLattice.alg
    (ofLattice_injective (ofLattice L).ofLattice_extension).symm
  rw [h]
  exact ((ofLattice L).mem_row_succ).trans
    ⟨fun h => ⟨by rw [row_one]; exact h.1, fun k h1 h2 => h.2 k h1 (by omega)⟩,
      fun h => ⟨(ofLattice L).row_one j ▸ h.1, fun k h1 h2 => h.2 k h1 (by omega)⟩⟩

end TwoRows

end Checks
