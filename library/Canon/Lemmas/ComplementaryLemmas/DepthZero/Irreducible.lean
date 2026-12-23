/-
The representation compactly induced from a cuspidal type is irreducible and admissible.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.CuspidalType
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible

/-!
# Irreducibility and admissibility of a compactly induced representation

## Main results

* `ComplementaryLemmas.CuspidalType.isIrreducible`: the representation compactly induced from a cuspidal
  type is irreducible.
* `ComplementaryLemmas.CuspidalType.isAdmissible`: it is admissible, if the compact open subgroups are a
  basis of neighbourhoods of the identity.
* `ComplementaryLemmas.CuspidalType.mem_span_evaluation`: its smooth linear forms are combinations of
  evaluations.
-/

noncomputable section

open Representation

namespace ComplementaryLemmas.CuspidalType

variable {G : Type*} [Group G] [TopologicalSpace G] (T : CuspidalType G) [IsTopologicalGroup G]

/-- The action of `J`, twisted by the inverse of the character. -/
abbrev twisted : Representation ℂ T.J T.Space := twist (T.rep.comp T.J.subtype) T.χ⁻¹

theorem twisted_apply (j : T.J) (f : T.Space) : T.twisted j f = ((T.χ j)⁻¹ : ℂˣ) • T.rep j f := rfl

theorem finite_orbit (f : T.Space) :
    (Set.range fun k : T.K => T.twisted ⟨k, T.le k.2⟩ f).Finite := by
  have := isCompact_iff_compactSpace.1 T.isCompact_K
  obtain ⟨U, hU, hχ⟩ := T.smooth
  obtain ⟨V, hV, hf⟩ := f.2.2.1
  refine IsLocallyConstant.range_finite ((IsLocallyConstant.iff_exists_open _).2 fun k =>
    ⟨{k' | (k : G)⁻¹ * k' ∈ (U ⊓ V : Subgroup G)}, (hU.inter hV).preimage (by fun_prop),
      by simp [one_mem], fun k' hk' => ?_⟩)
  obtain ⟨h, h'⟩ := hχ _ hk'.1
  have e : (⟨k', T.le k'.2⟩ : T.J) = ⟨k, T.le k.2⟩ * ⟨_, h⟩ :=
    Subtype.ext (mul_inv_cancel_left _ _).symm
  rw [e, map_mul, Module.End.mul_apply]
  congr 1
  rw [twisted_apply, h', inv_one, one_smul]
  ext x
  exact hf x _ hk'.2

theorem point_one_mem (W : Subrepresentation T.rep) {f : T.Space} (hf : f ∈ W) (h : f.1 1 ≠ 0) :
    T.point 1 ∈ W := by
  let O := (T.finite_orbit f).toFinset
  have hO {v : T.Space} : v ∈ O ↔ ∃ k : T.K, T.twisted ⟨k, T.le k.2⟩ f = v := by
    simp only [O, Set.Finite.mem_toFinset, Set.mem_range]
  have hmem (k : T.J) (hk : (k : G) ∈ T.K) {v : T.Space} (hv : v ∈ O) : T.twisted k v ∈ O := by
    obtain ⟨k', rfl⟩ := hO.1 hv
    exact hO.2 ⟨⟨k, hk⟩ * k', by rw [← Module.End.mul_apply, ← map_mul]; rfl⟩
  have hsum (k : T.J) (hk : (k : G) ∈ T.K) : T.twisted k (∑ v ∈ O, v) = ∑ v ∈ O, v := by
    rw [map_sum]
    refine Finset.sum_nbij' (T.twisted k) (T.twisted k⁻¹) (fun v => hmem k hk)
      (fun v => hmem k⁻¹ (inv_mem hk)) (fun v _ => ?_) (fun v _ => ?_) fun _ _ => rfl
    · rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have he := T.eq_smul_point (∑ v ∈ O, v) fun k hk => by
    rw [← Units.smul_def, ← inv_smul_eq_iff]
    exact hsum k hk
  have hval : (∑ v ∈ O, v : T.Space).1 1 = O.card * f.1 1 := by
    have (v : T.Space) (hv : v ∈ O) : v.1 1 = f.1 1 := by
      obtain ⟨k, rfl⟩ := hO.1 hv
      have := T.apply_mul f ⟨k, T.le k.2⟩ 1
      rw [mul_one] at this
      change ((T.χ ⟨k, T.le k.2⟩)⁻¹ : ℂˣ) • f.1 (1 * k) = f.1 1
      rw [one_mul, inv_smul_eq_iff]
      exact this
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_congr rfl this, Finset.sum_const,
      nsmul_eq_mul]
  have hcard : (O.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, hO.2 ⟨1, rfl⟩⟩)
  have hsW : ∑ v ∈ O, v ∈ W.toSubmodule := sum_mem fun v hv => by
    obtain ⟨k, rfl⟩ := hO.1 hv
    exact W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule k hf)
  rw [he, hval] at hsW
  exact (W.toSubmodule.smul_mem_iff (mul_ne_zero hcard h)).1 hsW

/-- **The representation compactly induced from a cuspidal type is irreducible.** -/
theorem isIrreducible : T.rep.IsIrreducible := by
  have h1 : (T.point 1).1 1 = 1 := by rw [point_apply, inv_one, mul_one, T.ext_one]
  have hne : (⊥ : Subrepresentation T.rep) ≠ ⊤ := fun h => by
    have : T.point 1 ∈ (⊥ : Subrepresentation T.rep) := h ▸ trivial
    have h0 : T.point 1 = 0 := this
    rw [h0] at h1
    exact zero_ne_one h1
  refine
    { exists_pair_ne := ⟨_, _, hne⟩
      eq_bot_or_eq_top := fun W => or_iff_not_imp_left.2 fun hW => ?_ }
  obtain ⟨f, hf, h0⟩ : ∃ f ∈ W, f ≠ 0 := by
    by_contra! h
    exact hW (le_bot_iff.1 fun f hf => h f hf)
  obtain ⟨x, hx⟩ : ∃ x, f.1 x ≠ 0 := by
    by_contra! h
    exact h0 (Subtype.ext (funext h))
  have hp := T.point_one_mem W (W.apply_mem_toSubmodule x hf) (by rwa [rep_apply, one_mul])
  refine top_le_iff.1 fun v _ => ?_
  have hv : v ∈ Submodule.span ℂ (Set.range T.point) := T.span_point ▸ trivial
  refine Submodule.span_le.2 ?_ hv
  rintro _ ⟨a, rfl⟩
  have := W.apply_mem_toSubmodule a⁻¹ hp
  rwa [rep_point, one_mul, inv_inv] at this

/-- A vector fixed by an open subgroup is determined by its values at finitely many places. -/
theorem exists_finset_of_isOpen {N : Subgroup G} (hN : IsOpen (N : Set G)) :
    ∃ S : Finset G, ∀ g, (∀ s ∈ S, g * s⁻¹ ∉ T.J) →
      ∃ n ∈ N, ∃ h : g * n * g⁻¹ ∈ T.J, T.χ ⟨_, h⟩ ≠ 1 := by
  obtain ⟨C, hC, h⟩ := T.finite N hN
  obtain ⟨S, hS⟩ := T.exists_finset hC
  refine ⟨S, fun g hg => h g fun j hj c hc e => ?_⟩
  obtain ⟨s, hs, h'⟩ := hS c hc
  exact hg s hs (by rw [e, mul_assoc]; exact mul_mem hj h')

/-- **The representation compactly induced from a cuspidal type is admissible.** -/
theorem isAdmissible (hG : Subgroup.CompactOpenBasis G) : T.rep.IsAdmissible := by
  refine ⟨⟨hG, fun f => ?_⟩, fun N _ hN => ?_⟩
  · obtain ⟨V, hV, hf⟩ := f.2.2.1
    exact ⟨V, hV, fun k hk => Subtype.ext (funext fun x => hf x k hk)⟩
  · obtain ⟨S, hS⟩ := T.exists_finset_of_isOpen hN
    let e : invariants (T.rep.comp N.subtype) →ₗ[ℂ] S → ℂ :=
      { toFun f s := f.1.1 s, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    refine Module.Finite.of_injective e fun f f' hf =>
      Subtype.ext (Subtype.ext (funext fun x => ?_))
    by_cases hx : ∀ s ∈ S, x * s⁻¹ ∉ T.J
    · obtain ⟨n, hn, h, hne⟩ := hS x hx
      have h0 (f : invariants (T.rep.comp N.subtype)) : f.1.1 x = 0 := by
        have h₁ : f.1.1 (x * n) = f.1.1 x := congrFun (congrArg Subtype.val (f.2 ⟨n, hn⟩)) x
        have h₂ := T.apply_mul f.1 ⟨_, h⟩ x
        rw [Subtype.coe_mk, inv_mul_cancel_right, h₁] at h₂
        by_contra h0
        exact hne (Units.ext (mul_right_cancel₀ h0 (h₂.symm.trans (one_mul _).symm)))
      rw [h0, h0]
    · push Not at hx
      obtain ⟨s, hs, h⟩ := hx
      have (f : T.Space) : f.1 x = T.χ ⟨_, h⟩ * f.1 s := by
        simpa only [inv_mul_cancel_right] using T.apply_mul f ⟨_, h⟩ s
      rw [this, this, show f.1.1 s = f'.1.1 s from congrFun hf ⟨s, hs⟩]

/-- The value at a place, as a linear form. -/
def evaluation (a : G) : Module.Dual ℂ T.Space where
  toFun f := f.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] in
theorem evaluation_apply (a : G) (f : T.Space) : T.evaluation a f = f.1 a := rfl

theorem mem_span_evaluation_of_finset (S : Finset G) (l : Module.Dual ℂ T.Space)
    (hl : ∀ a, l (T.point a) ≠ 0 → ∃ s ∈ S, a * s⁻¹ ∈ T.J) :
    l ∈ Submodule.span ℂ (Set.range T.evaluation) := by
  classical
  induction S using Finset.induction_on generalizing l with
  | empty =>
    have : l = 0 := LinearMap.ext_on_range T.span_point fun a => by
      by_contra h
      simpa using hl a h
    exact this ▸ zero_mem _
  | insert b S _ ih =>
    rw [← sub_add_cancel l (l (T.point b) • T.evaluation b)]
    refine add_mem (ih _ fun a ha => ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
    have ha' : l (T.point a) - l (T.point b) * T.ext (b * a⁻¹) ≠ 0 := ha
    by_cases h : a * b⁻¹ ∈ T.J
    · refine absurd ?_ ha'
      have h₁ := T.point_mul ⟨_, h⟩ b
      rw [Subtype.coe_mk, inv_mul_cancel_right] at h₁
      have h₂ : T.ext (b * a⁻¹) = ((T.χ ⟨_, h⟩ : ℂ))⁻¹ := by
        have : b * a⁻¹ = ((⟨_, h⟩⁻¹ : T.J) : G) := by rw [InvMemClass.coe_inv]; group
        rw [this, ext_coe, map_inv, Units.val_inv_eq_inv_val]
      rw [h₁, map_smul, h₂, smul_eq_mul, mul_comm, sub_self]
    · have h' : b * a⁻¹ ∉ T.J := fun h' => h (by simpa using inv_mem h')
      rw [T.ext_of_notMem h', mul_zero, sub_zero] at ha'
      obtain ⟨s, hs, h''⟩ := hl a ha'
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact absurd h'' h
      · exact ⟨s, hs, h''⟩

/-- The smooth linear forms are the combinations of evaluations. -/
theorem mem_span_evaluation (l : T.rep.dual.smoothVectors) :
    (l : Module.Dual ℂ T.Space) ∈ Submodule.span ℂ (Set.range T.evaluation) := by
  obtain ⟨N, hN, hl⟩ := l.2
  obtain ⟨S, hS⟩ := T.exists_finset_of_isOpen hN
  refine T.mem_span_evaluation_of_finset S _ fun a ha => ?_
  by_contra! hx
  obtain ⟨n, hn, h, hne⟩ := hS a hx
  have h₁ : (l : Module.Dual ℂ T.Space) (T.rep n⁻¹ (T.point a)) = l.1 (T.point a) :=
    LinearMap.congr_fun (hl n hn) (T.point a)
  have h₂ := T.point_mul ⟨_, h⟩ a
  rw [Subtype.coe_mk, inv_mul_cancel_right] at h₂
  rw [rep_point, inv_inv, h₂, map_smul, smul_eq_mul] at h₁
  have h₃ := mul_right_cancel₀ ha (h₁.trans (one_mul _).symm)
  exact hne (Units.ext (inv_eq_one.1 h₃))

end ComplementaryLemmas.CuspidalType
