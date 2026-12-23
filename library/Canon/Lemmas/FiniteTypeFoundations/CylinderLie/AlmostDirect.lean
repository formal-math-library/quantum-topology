/-
The lower central series of an almost direct product.
-/
import Canon.Lemmas.Braid.GammaGroup.LowerCentral

/-!
# Lower central series of almost direct products

Let `r` be an idempotent endomorphism of a group.  The group is then the semidirect product of
the kernel and the range of `r`.  If moreover the range acts trivially on the abelianisation of
the kernel, each term of the lower central series meets the kernel in the same term of the
lower central series of the kernel (M. Falk, R. Randell).  Pure braid groups with the deletion
of a strand are the example in use.

## Main results

* `Subgroup.commutator_lowerCentralSeries_range_le`: `⁅γ_p ker, γ_q range⁆ ≤ γ_(p+q+1) ker`.
* `Subgroup.mem_lowerCentralSeries_ker_of_idempotent`: the Falk-Randell inclusion.
-/

namespace Subgroup

variable {G : Type*} [Group G] {r : G →* G}

/-- If the range of `r` acts trivially on the abelianisation of the kernel, the commutators of
the terms `p` and `q` of their lower central series lie in the term `p + q + 1` of the kernel,
all numbered from `0`. -/
theorem commutator_lowerCentralSeries_range_le (hact : ⁅r.ker, r.range⁆ ≤ ⁅r.ker, r.ker⁆)
    (p q : ℕ) :
    ⁅r.ker.lowerCentralSeries p, r.range.lowerCentralSeries q⁆ ≤
      r.ker.lowerCentralSeries (p + q + 1) := by
  have hone : ∀ p, ⁅r.ker.lowerCentralSeries p, r.range⁆ ≤ r.ker.lowerCentralSeries (p + 1) := by
    intro p
    induction p with
    | zero => exact hact
    | succ p ih =>
      rw [lowerCentralSeries_succ _ p]
      refine commutator_commutator_le_of_rotate ?_ ?_
      · refine (commutator_mono hact le_rfl).trans ?_
        have h := commutator_lowerCentralSeries_le r.ker 1 p
        rwa [show 1 + p + 1 = p + 1 + 1 by omega] at h
      · rw [commutator_comm r.range]
        exact commutator_mono ih le_rfl
  induction q generalizing p with
  | zero => exact hone p
  | succ q ih =>
    rw [lowerCentralSeries_succ _ q, commutator_comm]
    refine commutator_commutator_le_of_rotate ?_ ?_
    · rw [commutator_comm r.range]
      refine (commutator_mono (hone p) le_rfl).trans ?_
      have h := ih (p + 1)
      rwa [show p + 1 + q + 1 = p + (q + 1) + 1 by omega] at h
    · refine (commutator_mono (ih p) le_rfl).trans ?_
      exact (hone _).trans (le_of_eq (by congr 1))

/-- **The lower central series of an almost direct product**: an element of the term `n` of the
whole group that `r` kills lies in the term `n` of the kernel. -/
theorem mem_lowerCentralSeries_ker_of_idempotent (hr : ∀ g, r (r g) = r g)
    (hact : ⁅r.ker, r.range⁆ ≤ ⁅r.ker, r.ker⁆) {n : ℕ} {g : G}
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries n) (h1 : r g = 1) :
    g ∈ r.ker.lowerCentralSeries n := by
  have hgen : r.ker ⊔ r.range = ⊤ := eq_top_iff.2 fun x _ => by
    have hx : x * (r x)⁻¹ ∈ r.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hr, mul_inv_cancel]
    simpa using mul_mem (mem_sup_left (T := r.range) hx) (mem_sup_right (S := r.ker) ⟨x, rfl⟩)
  have hfix : ∀ m, ∀ x ∈ r.range.lowerCentralSeries m, r x = x := fun m x hx => by
    obtain ⟨y, rfl⟩ := lowerCentralSeries_le_self r.range m hx
    exact hr y
  have hle : ∀ m, (⊤ : Subgroup G).lowerCentralSeries m ≤
      r.ker.lowerCentralSeries m ⊔ r.range.lowerCentralSeries m := by
    intro m
    induction m with
    | zero => exact hgen.ge
    | succ m ih =>
      set N := r.ker.lowerCentralSeries (m + 1) ⊔ r.range.lowerCentralSeries (m + 1)
      have hAF : ⁅r.ker.lowerCentralSeries m, r.ker⁆ ≤ N := le_sup_left
      have hAQ : ⁅r.ker.lowerCentralSeries m, r.range⁆ ≤ N :=
        (commutator_lowerCentralSeries_range_le hact m 0).trans le_sup_left
      have hQQ : ⁅r.range.lowerCentralSeries m, r.range⁆ ≤ N := le_sup_right
      have hQF : ∀ k, m ≤ k → ⁅r.range.lowerCentralSeries k, r.ker⁆ ≤ N := fun k hk => by
        rw [commutator_comm]
        refine ((commutator_lowerCentralSeries_range_le hact 0 k).trans ?_).trans le_sup_left
        exact lowerCentralSeries_antitone _ (by omega)
      have hNn : N.Normal := by
        rw [← normalizer_eq_top_iff, eq_top_iff, ← hgen, sup_le_iff, le_normalizer_iff,
          le_normalizer_iff]
        refine ⟨fun h hh k hk => ?_, fun h hh k hk => ?_⟩ <;>
          obtain ⟨a, ha, q, hq, rfl⟩ := mem_sup_of_normal_left.1 hk <;>
          rw [← conj_mul] <;>
          refine mul_mem (mem_sup_left (Normal.conj_mem inferInstance a ha h)) ?_
        · have hc := hQF (m + 1) (Nat.le_succ m) (commutator_mem_commutator hq hh)
          convert mul_mem (inv_mem hc) (mem_sup_right hq : q ∈ N) using 1
          rw [commutatorElement_def]; group
        · exact mem_sup_right
            ((le_normalizer_iff.1 (self_le_normalizer_lowerCentralSeries r.range _)) h hh q hq)
      rw [lowerCentralSeries_succ]
      refine (commutator_mono ih hgen.ge).trans (commutator_le.2 fun x hx y hy => ?_)
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      have key : ∀ {A B : Subgroup G}, ⁅A, B⁆ ≤ N → ∀ u ∈ A, ∀ v ∈ B,
          QuotientGroup.mk' N u * QuotientGroup.mk' N v =
            QuotientGroup.mk' N v * QuotientGroup.mk' N u := fun h u hu v hv => by
        rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact h (commutator_mem_commutator hu hv)
      have hcen : r.ker.lowerCentralSeries m ⊔ r.range.lowerCentralSeries m ≤
          (centralizer ↑((r.ker ⊔ r.range).map (QuotientGroup.mk' N))).comap
            (QuotientGroup.mk' N) := by
        rw [sup_le_iff, ← map_le_iff_le_comap, ← map_le_iff_le_comap]
        constructor <;> rw [le_centralizer_iff, map_sup, sup_le_iff] <;> constructor <;>
          rintro _ ⟨v, hv, rfl⟩ <;>
          refine mem_centralizer_iff.2 ?_ <;>
          rintro _ ⟨u, hu, rfl⟩
        exacts [key hAF u hu v hv, key hAQ u hu v hv, key (hQF m le_rfl) u hu v hv,
          key hQQ u hu v hv]
      exact (mem_centralizer_iff.1 (hcen hx) _ (mem_map_of_mem _ hy)).symm
  obtain ⟨a, ha, q, hq, rfl⟩ := mem_sup_of_normal_left.1 (hle n hg)
  have hka : r a = 1 := lowerCentralSeries_le_self r.ker n ha
  rw [map_mul, hka, one_mul, hfix n q hq] at h1
  rwa [h1, mul_one]

end Subgroup
