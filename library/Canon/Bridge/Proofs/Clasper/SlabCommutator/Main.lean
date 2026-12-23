/-
Commutation of degrees of slab tangles, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Degree
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug

/-!
# Degrees add under commutation

When a tangle slides through a box into which a pure braid is plugged, their commutator is that of
the braid with what the tangle becomes in the box, so it lies as deep as the two degrees together.
As soon as every two moves on the straight tangle have such representatives, tangles of degrees
`a` and `b` commute up to degree `a + b`.

## Main results

* `Canon.SlabTangle.Crosses.commutator_plug_mem_level`
* `Canon.SlabTangle.commutator_degree_le_of_pairs`
* `Canon.SlabTangle.isCongruent_stackOn_comm_of_pairs`
-/

noncomputable section

open Set
open scoped commutatorElement

namespace Canon.SlabTangle

open BraidGroup (pureBraidGroup)

variable {n h m : ℕ}

/-- Two classes commute up to a level exactly when the tangles commute modulo that weight. -/
theorem commutator_cls_mem_level_iff {N a : ℕ} {X Y : SlabTangle n h} :
    ⁅cls N X, cls N Y⁆ ∈ level n h N a ↔
      IsCongruent (min a N) (X.stackOn Y) (Y.stackOn X) := by
  rw [level, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
    project_cls, project_cls, ← cls_stackOn, ← cls_stackOn, cls_eq_iff]

/-- If a tangle slides through a box with a pure braid of the `a`-th term of the lower central
series plugged in, and becomes of degree `b` in the box, its commutator with the plugged braid
has degree `a + b + 1`. -/
theorem Crosses.commutator_plug_mem_level
    {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Γ : SlabTangle n 0} (hc : Crosses e (∅ : Finset (Fin m)) Γ) {N a b : ℕ}
    {g : pureBraidGroup m} (hg : g ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries a)
    {X D : SlabTangle m 0} (hX : cls N X = braidHom N g) (hD : cls N D ∈ level m 0 N (2 * b))
    {Y : SlabTangle n 0} (hbefore : ((hc.plug X).stackOn Y).IsIsotopic (hc.plug (X.stackOn D)))
    (hafter : (Y.stackOn (hc.plug X)).IsIsotopic (hc.plug (D.stackOn X))) :
    ⁅cls N (hc.plug X), cls N Y⁆ ∈ level n 0 N (2 * (a + b + 1)) := by
  have hbox : ⁅cls N X, cls N D⁆ ∈ level m 0 N (2 * (a + b + 1)) :=
    commutator_map_lowerCentralSeries_degree_le (braidHom N) a b
      (Subgroup.commutator_mem_commutator (hX ▸ Subgroup.mem_map_of_mem _ hg) hD)
  rw [commutator_cls_mem_level_iff] at hbox ⊢
  exact .trans _ _ _ (hbefore.isCongruent _)
    (.trans _ _ _ (hc.plug_isCongruent hbox) (.symm _ _ (hafter.isCongruent _)))

/-- Two degrees commute modulo their sum as soon as every two moves on the straight tangle have,
up to higher degrees, representatives that do. -/
theorem commutator_degree_le_of_pairs {N : ℕ}
    (hpair : ∀ M M' (d : MoveData n 0 M) (d' : MoveData n 0 M') η η',
      IsDataMove d (straight n 0) η → IsDataMove d' (straight n 0) η' →
        ∃ σ τ : SlabTangle n 0, IsCongruent (2 * (M + 2)) η σ ∧
          IsCongruent (2 * (M' + 2)) η' τ ∧
          ⁅cls N σ, cls N τ⁆ ∈ level n 0 N (2 * (M + M' + 2))) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ⁅level n 0 N (2 * a), level n 0 N (2 * b)⁆ ≤ level n 0 N (2 * (a + b)) := by
  suffices hind : ∀ k a b, 1 ≤ a → 1 ≤ b → N ≤ a + b + k →
      ⁅level n 0 N (2 * a), level n 0 N (2 * b)⁆ ≤ level n 0 N (2 * (a + b)) from
    hind N a b ha hb (by omega)
  intro k
  induction k with
  | zero =>
    intro a b _ _ hk
    rcases le_or_gt N (2 * a) with hN | hN
    · simp [level_eq_bot hN]
    · simp [level_eq_bot (show N ≤ 2 * b by omega)]
  | succ k ih =>
    intro a b ha hb hk
    set K := level n 0 N (2 * (a + b))
    set π := QuotientGroup.mk' K
    have hπ : ∀ x y, ⁅x, y⁆ ∈ K ↔ π x * π y = π y * π x := fun x y => by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    -- deeper degrees commute by induction
    have hlo : ∀ a' b', a ≤ a' → b ≤ b' → a + b < a' + b' →
        ∀ x ∈ level n 0 N (2 * a'), ∀ y ∈ level n 0 N (2 * b'), ⁅x, y⁆ ∈ K :=
      fun a' b' ha' hb' hlt x hx y hy => level_antitone N (by omega)
        (ih a' b' (ha.trans ha') (hb.trans hb') (by omega)
          (Subgroup.commutator_mem_commutator hx hy))
    -- a move lies in its degree
    have hmem : ∀ c γ γ', IsCongruent (2 * c) γ γ' →
        (cls N γ)⁻¹ * cls N γ' ∈ level n 0 N (2 * c) := fun c γ γ' hc => by
      rw [level, MonoidHom.mem_ker, map_mul, map_inv, project_cls, project_cls, inv_mul_eq_one,
        cls_eq_iff]
      exact hc.of_le (min_le_left _ _)
    have hmove : ∀ M (d : MoveData n 0 M) η, IsDataMove d (straight n 0) η →
        cls N η ∈ level n 0 N (2 * (M + 1)) := fun M d η hd => by
      have := hmem (M + 1) _ _ (.rel _ _ (.inl (d.weight_eq ▸ hd.isBoxMove)))
      rwa [cls_straight, inv_one, one_mul] at this
    refine Subgroup.commutator_le.2 fun x hx y hy => (hπ x y).2 ?_
    suffices hA : level n 0 N (2 * a) ≤
        (Subgroup.centralizer (π '' (level n 0 N (2 * b) : Set _))).comap π from
      (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 (hA hx)) _ ⟨y, hy, rfl⟩).symm
    refine (level_le_closure_sup N (2 * a)).trans (sup_le ((Subgroup.closure_le _).2 ?_) ?_)
    swap
    · intro u hu
      rw [level_two_mul_succ] at hu
      refine Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact ((hπ u v).1 (hlo (a + 1) b (by omega) le_rfl (by omega) u hu v hv)).symm
    rintro _ ⟨η, ⟨M, d, hw, hd⟩, rfl⟩
    rw [d.weight_eq] at hw
    obtain rfl : a = M + 1 := by omega
    refine Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)
    rintro _ ⟨v, hv, rfl⟩
    suffices hB : level n 0 N (2 * b) ≤ (Subgroup.centralizer {π (cls N η)}).comap π from
      (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 (hB hv)) _ rfl).symm
    refine (level_le_closure_sup N (2 * b)).trans (sup_le ((Subgroup.closure_le _).2 ?_) ?_)
    swap
    · intro u hu
      rw [level_two_mul_succ] at hu
      refine Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)
      rintro _ rfl
      exact (hπ _ u).1
        (hlo (M + 1) (b + 1) le_rfl (by omega) (by omega) _ (hmove M d η hd) u hu)
    rintro _ ⟨η', ⟨M', d', hw', hd'⟩, rfl⟩
    rw [d'.weight_eq] at hw'
    obtain rfl : b = M' + 1 := by omega
    refine Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)
    rintro _ rfl
    -- two moves commute as their representatives do
    obtain ⟨σ, τ, hσ, hτ, hστ⟩ := hpair M M' d d' η η' hd hd'
    have hl := hmem (M + 1 + 1) _ _ hσ
    have hl' := hmem (M' + 1 + 1) _ _ hτ
    have hσm : cls N σ ∈ level n 0 N (2 * (M + 1)) := by
      simpa using mul_mem (hmove M d η hd) (level_antitone N (by omega) hl)
    set l := (cls N η)⁻¹ * cls N σ
    set l' := (cls N η')⁻¹ * cls N τ
    have e1 : cls N η = cls N σ * l⁻¹ := by simp [l]
    have e2 : cls N η' = cls N τ * l'⁻¹ := by simp [l']
    have c0 : Commute (π (cls N σ)) (π (cls N τ)) :=
      (hπ _ _).1 (level_antitone N (by omega) hστ)
    have c1 : Commute (π (cls N σ)) (π l') :=
      (hπ _ _).1 (hlo (M + 1) (M' + 1 + 1) le_rfl (by omega) (by omega) _ hσm _ hl')
    have c2 : Commute (π l) (π (cls N η')) :=
      (hπ _ _).1
        (hlo (M + 1 + 1) (M' + 1) (by omega) le_rfl (by omega) _ hl _ (hmove M' d' η' hd'))
    have c3 : Commute (π (cls N σ)) (π (cls N η')) := by
      rw [e2, map_mul, map_inv]
      exact c0.mul_right c1.inv_right
    rw [e1, map_mul, map_inv]
    exact c3.mul_left c2.inv_left

/-- Tangles of degrees `a` and `b` commute up to degree `a + b` as soon as every two moves on the
straight tangle have, up to higher degrees, representatives that do. -/
theorem isCongruent_stackOn_comm_of_pairs
    (hpair : ∀ N M M' (d : MoveData n 0 M) (d' : MoveData n 0 M') η η',
      IsDataMove d (straight n 0) η → IsDataMove d' (straight n 0) η' →
        ∃ σ τ : SlabTangle n 0, IsCongruent (2 * (M + 2)) η σ ∧
          IsCongruent (2 * (M' + 2)) η' τ ∧
          ⁅cls N σ, cls N τ⁆ ∈ level n 0 N (2 * (M + M' + 2))) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) {X Y : SlabTangle n 0} (hX : IsCongruent (2 * a) X (straight n 0))
    (hY : IsCongruent (2 * b) Y (straight n 0)) :
    IsCongruent (2 * (a + b)) (X.stackOn Y) (Y.stackOn X) := by
  have key := commutator_degree_le_of_pairs (hpair (2 * (a + b))) ha hb
    (Subgroup.commutator_mem_commutator
      ((cls_mem_level_iff (show 2 * a ≤ 2 * (a + b) by omega)).2 hX)
      ((cls_mem_level_iff (show 2 * b ≤ 2 * (a + b) by omega)).2 hY))
  rwa [commutator_cls_mem_level_iff, min_self] at key

end Canon.SlabTangle

end
