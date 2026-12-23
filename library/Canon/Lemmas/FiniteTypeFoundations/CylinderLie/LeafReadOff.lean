/-
The linking of the legs of leaves, carried to the ends.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafMoves

/-!
# The linking of the legs, carried to the ends

`ℓ` bands, paired so that each is joined to one of a set of ends, are followed by the legs of
leaves. By moves of twists, which slide the legs over the pairs, every braid becomes a braid of
the bands alone followed by twists of the legs with each other and with the ends.

## Main results

* `FiniteTypeFoundations.PureBraid.exists_moves_ends`.
-/

open Braid Braid.PureBraidGroup

noncomputable section

namespace FiniteTypeFoundations.PureBraid

/-- A product of twists of two lists is the product of the two products. -/
theorem twists_append {N : ℕ} (l l' : List (Fin N × Fin N × Bool)) :
    twists (l ++ l') = twists l * twists l' := by
  simp [twists]

/-- A subgroup between the commutators and the kernel of a homomorphism, as seen in this kernel,
is normal. -/
theorem normal_of_le_ker {N : ℕ} {G : Type*} [Group G] {r : ↥(PureBraidGroup N) →* G}
    {S : Subgroup ↥(PureBraidGroup N)} (hlow : pureLCS N 1 ⊓ r.ker ≤ S) (hhigh : S ≤ r.ker) :
    S.Normal := by
  refine ⟨fun s hs w => ?_⟩
  have h : w * s * w⁻¹ * s⁻¹ ∈ pureLCS N 1 ⊓ r.ker := by
    refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top w) (Subgroup.mem_top s),
      MonoidHom.mem_ker.2 ?_⟩
    simp [MonoidHom.mem_ker.1 (hhigh hs)]
  simpa using mul_mem (hlow h) hs

/-- **Carrying the linking of the legs to the ends.** A braid of bands and legs is carried by
moves to a braid of the bands followed by twists of legs with legs and with ends. -/
theorem exists_moves_ends {ℓ n : ℕ} {pairs : Set (ℕ × ℕ)} {E : Set ℕ}
    (hpairs : ∀ p ∈ pairs, p.1 < ℓ ∧ p.2 < ℓ ∧ p.1 ≠ p.2)
    (hconn : ∀ Q : ℕ → Prop, (∀ p ∈ E, Q p) → (∀ q ∈ pairs, (Q q.1 ↔ Q q.2)) → ∀ p < ℓ, Q p)
    (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ) :
    ∃ (x₀ : ↥(PureBraidGroup (ℓ + 2 * n)))
      (l : List (Fin (ℓ + 2 * n) × Fin (ℓ + 2 * n) × Bool)),
      x₀ ∈ Subgroup.closure {z | ∃ a b : Fin (ℓ + 2 * n),
          a.val < ℓ ∧ b.val < ℓ ∧ z = pureA a b} ∧
      (∀ z ∈ l, ℓ ≤ z.2.1.val ∧ (z.1.val ∈ E ∨ ℓ ≤ z.1.val)) ∧
      LeafMoves ℓ pairs x t (x₀ * twists l) t (MonoidHom.id _) id := by
  obtain ⟨r, hr'⟩ := exists_forget ({a : Fin (ℓ + 2 * n) | ℓ ≤ a.val} : Finset _)
  have hr : ∀ a b : Fin (ℓ + 2 * n),
      r (pureA a b) = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else pureA a b := fun a b => by
    simpa using hr' a b (pureA a b) rfl
  have hsame : ∀ {y z : ↥(PureBraidGroup (ℓ + 2 * n))}, y⁻¹ * z ∈ pureLCS _ 1 → r y = r z →
      SameLinking ℓ y z := fun hlink hyz => ⟨hlink, fun r₁ hr₁ => by
    rw [show r₁ = r from hom_ext fun a b => (hr₁ a b (pureA a b) rfl).trans (hr a b).symm]
    exact hyz⟩
  set K : Subgroup ↥(PureBraidGroup (ℓ + 2 * n)) := pureLCS _ 1 ⊓ r.ker
  -- the braids which moves may insert
  let slides : Set ↥(PureBraidGroup (ℓ + 2 * n)) := {z | ∃ u v w : Fin (ℓ + 2 * n),
    IsSlidePair ℓ pairs u v ∧ w ≠ u ∧ w ≠ v ∧ ℓ ≤ w.val ∧ z = pureA u w * pureA v w}
  set M := Subgroup.closure ((K : Set ↥(PureBraidGroup (ℓ + 2 * n))) ∪ slides)
  have hKM : K ≤ M := fun z hz => Subgroup.subset_closure (Or.inl hz)
  have hMker : M ≤ r.ker := by
    rw [Subgroup.closure_le]
    rintro z (hz | ⟨u, v, w, -, -, -, hw, rfl⟩)
    · exact hz.2
    · simp [hr, hw]
  have hmove : ∀ z ∈ M, ∀ y : ↥(PureBraidGroup (ℓ + 2 * n)),
      LeafMoves ℓ pairs y t (y * z) t (MonoidHom.id _) id := by
    intro z hz
    induction hz using Subgroup.closure_induction'' with
    | mem z hz =>
      intro y
      rcases hz with hz | ⟨u, v, w, huv, hu, hv, hw, rfl⟩
      · exact .same (hsame (by simpa using hz.1)
          (by rw [map_mul, MonoidHom.mem_ker.1 hz.2, mul_one]))
      · simpa using LeafMoves.slide (x := y) (t := t) u v w 1 huv hu hv (Or.inl hw)
    | inv_mem z hz =>
      intro y
      rcases hz with hz | ⟨u, v, w, huv, hu, hv, hw, rfl⟩
      · exact .same (hsame (by simpa using inv_mem (Subgroup.mem_inf.1 hz).1)
          (by rw [map_mul, map_inv, MonoidHom.mem_ker.1 hz.2, inv_one, mul_one]))
      · simpa using LeafMoves.slide (x := y) (t := t) u v w (-1) huv hu hv (Or.inl hw)
    | one => exact fun y => .same (hsame (by simp) (by simp))
    | mul a b _ _ iha ihb =>
      intro y
      simpa [mul_assoc] using (iha y).trans (ihb (y * a))
  -- the admissible twists
  let gens : Set ↥(PureBraidGroup (ℓ + 2 * n)) := {z | ∃ a w : Fin (ℓ + 2 * n),
    ℓ ≤ w.val ∧ (a.val ∈ E ∨ ℓ ≤ a.val) ∧ z = pureA a w}
  have hgker : Subgroup.closure gens ≤ r.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, w, hw, -, rfl⟩
    simp [hr, hw]
  have hMn : M.Normal := normal_of_le_ker hKM hMker
  set H := Subgroup.closure gens ⊔ M
  have hHn : H.Normal := normal_of_le_ker (hKM.trans le_sup_right) (sup_le hgker hMker)
  have hleg : ∀ a w : Fin (ℓ + 2 * n), ℓ ≤ w.val → pureA a w ∈ H := by
    intro a w hw
    by_cases ha : ℓ ≤ a.val
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a, w, hw, Or.inr ha, rfl⟩)
    refine hconn (fun p => ∀ a : Fin (ℓ + 2 * n), a.val = p → pureA a w ∈ H) ?_ ?_ a.val
      (by omega) a rfl
    · exact fun p hp b hb => Subgroup.mem_sup_left (Subgroup.subset_closure
        ⟨b, w, hw, Or.inl (hb ▸ hp), rfl⟩)
    intro q hq
    obtain ⟨h1, h2, -⟩ := hpairs q hq
    set u : Fin (ℓ + 2 * n) := ⟨q.1, by omega⟩
    set v : Fin (ℓ + 2 * n) := ⟨q.2, by omega⟩
    have hs : pureA u w * pureA v w ∈ H := Subgroup.mem_sup_right (Subgroup.subset_closure
      (Or.inr ⟨u, v, w, Or.inl hq, by simp [Fin.ext_iff, u]; omega,
        by simp [Fin.ext_iff, v]; omega, hw, rfl⟩))
    constructor <;> intro h b hb
    · rw [show b = v from Fin.ext hb]
      exact (mul_mem_cancel_left (h u rfl)).1 hs
    · rw [show b = u from Fin.ext hb]
      exact (mul_mem_cancel_right (h v rfl)).1 hs
  -- a braid differs from its bands by an admissible braid
  have hdiff : (QuotientGroup.mk' H).comp r = QuotientGroup.mk' H := hom_ext fun a b => by
    change QuotientGroup.mk' H (r (pureA a b)) = QuotientGroup.mk' H (pureA a b)
    rw [hr]
    split_ifs with h
    · rw [map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rcases h with h | h
      · rw [show pureA a b = pureA b a from Subtype.ext (A_symm a b)]
        exact hleg b a h
      · exact hleg a b h
    · rfl
  have hxH : (r x)⁻¹ * x ∈ H := QuotientGroup.eq.1 (DFunLike.congr_fun hdiff x)
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hxH
  obtain ⟨T, hT, m, hm, e⟩ := hxH
  have hlist : ∀ z ∈ Subgroup.closure gens,
      ∃ l : List (Fin (ℓ + 2 * n) × Fin (ℓ + 2 * n) × Bool),
        (∀ c ∈ l, ℓ ≤ c.2.1.val ∧ (c.1.val ∈ E ∨ ℓ ≤ c.1.val)) ∧ twists l = z := by
    intro z hz
    induction hz using Subgroup.closure_induction'' with
    | mem z hz =>
      obtain ⟨a, w, hw, ha, rfl⟩ := hz
      exact ⟨[(a, w, true)], by simp [hw, ha], by simp [twists]⟩
    | inv_mem z hz =>
      obtain ⟨a, w, hw, ha, rfl⟩ := hz
      exact ⟨[(a, w, false)], by simp [hw, ha], by simp [twists]⟩
    | one => exact ⟨[], by simp, by simp [twists]⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨la, hla, rfl⟩ := iha
      obtain ⟨lb, hlb, rfl⟩ := ihb
      exact ⟨la ++ lb, fun z hz => (List.mem_append.1 hz).elim (hla z) (hlb z),
        twists_append la lb⟩
  obtain ⟨l, hl, rfl⟩ := hlist T hT
  refine ⟨r x, l, ?_, hl, ?_⟩
  · have htop : (⊤ : Subgroup ↥(PureBraidGroup (ℓ + 2 * n))) ≤ (Subgroup.closure
        {z | ∃ a b : Fin (ℓ + 2 * n), a.val < ℓ ∧ b.val < ℓ ∧ z = pureA a b}).comap r := by
      rw [← closure_pureA, Subgroup.closure_le]
      rintro _ ⟨a, b, -, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, hr]
      split_ifs with h
      · exact one_mem _
      · rw [not_or, not_le, not_le] at h
        exact Subgroup.subset_closure ⟨a, b, h.1, h.2, rfl⟩
    exact htop (Subgroup.mem_top x)
  · have hx : x * m⁻¹ = r x * twists l := by
      calc x * m⁻¹ = r x * ((r x)⁻¹ * x) * m⁻¹ := by group
        _ = r x * (twists l * m) * m⁻¹ := by rw [← e]
        _ = r x * twists l := by group
    rw [← hx]
    exact hmove _ (inv_mem hm) x

end FiniteTypeFoundations.PureBraid

end
