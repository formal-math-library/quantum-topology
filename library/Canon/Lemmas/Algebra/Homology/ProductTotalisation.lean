import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# The homology of an acyclic product totalisation

Let an augmented sequence of differential groups `Γ ⟶ G 0 ⟶ G 1 ⟶ ⋯` have an acyclic product
totalisation and let the sequence of the homology groups of the `G s` be exact in positive
degrees.  Then the homology of `Γ` is the kernel of the first map of that sequence: the
corrections to lift a class are made one step at a time, so that their product converges.

## Main results

* `ProductTotalisation.isAcyclic_of_step`: acyclicity along a separated complete filtration;
* `ProductTotalisation.exists_primitive_of_augmentation`: injectivity;
* `ProductTotalisation.exists_cycle_of_augmentation`: surjectivity.
-/

namespace ProductTotalisation

variable {Γ : Type*} [AddCommGroup Γ] {G : ℕ → Type*} [∀ s, AddCommGroup (G s)]
  (dΓ : Γ →+ Γ) (d : ∀ s, G s →+ G s) (δ : ∀ s, G s →+ G (s + 1)) (ε : Γ →+ G 0)

/-- A cycle of the product totalisation. -/
def IsTotalCycle (γ : Γ) (X : ∀ s, G s) : Prop :=
  dΓ γ = 0 ∧ ε γ + d 0 (X 0) = 0 ∧
    ∀ s, (-1 : ℤ) ^ (s + 1) • d (s + 1) (X (s + 1)) + δ s (X s) = 0

/-- The part of the total differential with values in the sequence. -/
def totalD : Γ × (∀ s, G s) →+ ∀ s, G s where
  toFun p s := match s with
    | 0 => ε p.1 + d 0 (p.2 0)
    | s + 1 => (-1 : ℤ) ^ (s + 1) • d (s + 1) (p.2 (s + 1)) + δ s (p.2 s)
  map_zero' := by
    funext s
    cases s <;> simp
  map_add' p q := by
    funext s
    cases s with
    | zero =>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      abel
    | succ s =>
      simp only [Prod.snd_add, Pi.add_apply, map_add, smul_add]
      abel

/-- The product totalisation of the augmented sequence has no homology. -/
def IsAcyclic : Prop :=
  ∀ (γ : Γ) (X : ∀ s, G s), IsTotalCycle dΓ d δ ε γ X →
    ∃ (γ' : Γ) (Y : ∀ s, G s), -dΓ γ' = γ ∧ totalD d δ ε (γ', Y) = X

/-- The sequence of homology groups is exact in positive degrees. -/
def HasExactHomology : Prop :=
  ∀ (s : ℕ) (o : G (s + 1)), d (s + 1) o = 0 → (∃ y, d (s + 2) y = δ (s + 1) o) →
    ∃ w, d s w = 0 ∧ ∃ y, d (s + 1) y = o - δ s w

variable {dΓ d δ ε}

/-- Correcting a cycle by a total differential gives a cycle. -/
theorem IsTotalCycle.sub_totalD {γ : Γ} {X : ∀ s, G s} (h : IsTotalCycle dΓ d δ ε γ X)
    (hdΓ : ∀ x, dΓ (dΓ x) = 0) (hd : ∀ s x, d s (d s x) = 0)
    (hεd : ∀ x, d 0 (ε x) = ε (dΓ x)) (hδε : ∀ x, δ 0 (ε x) = 0)
    (hδ : ∀ s x, δ (s + 1) (δ s x) = 0) (hcomm : ∀ s x, d (s + 1) (δ s x) = δ s (d s x))
    (γ' : Γ) (Y : ∀ s, G s) :
    IsTotalCycle dΓ d δ ε (γ + dΓ γ') (X - totalD d δ ε (γ', Y)) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by rw [map_add, h₁, hdΓ, add_zero], ?_, fun s => ?_⟩
  · change ε (γ + dΓ γ') + d 0 (X 0 - (ε γ' + d 0 (Y 0))) = 0
    rw [map_add, map_sub, map_add, hd, hεd, add_zero]
    exact (by abel : _ = ε γ + d 0 (X 0)).trans h₂
  · cases s with
    | zero =>
      change (-1 : ℤ) ^ 1 • d 1 (X 1 - ((-1 : ℤ) ^ 1 • d 1 (Y 1) + δ 0 (Y 0))) +
        δ 0 (X 0 - (ε γ' + d 0 (Y 0))) = 0
      rw [pow_one, neg_one_smul, neg_one_smul, map_sub, map_add, map_neg, hd, neg_zero,
        map_sub, map_add, hδε, hcomm]
      refine Eq.trans ?_ (h₃ 0)
      rw [pow_one, neg_one_smul]
      abel
    | succ s =>
      change (-1 : ℤ) ^ (s + 2) • d (s + 2) (X (s + 2) -
          ((-1 : ℤ) ^ (s + 2) • d (s + 2) (Y (s + 2)) + δ (s + 1) (Y (s + 1)))) +
        δ (s + 1) (X (s + 1) - ((-1 : ℤ) ^ (s + 1) • d (s + 1) (Y (s + 1)) + δ s (Y s))) = 0
      rw [map_sub, map_add, map_zsmul, hd, smul_zero, zero_add, map_sub, map_add, map_zsmul, hδ,
        add_zero, hcomm]
      refine Eq.trans ?_ (h₃ (s + 1))
      rw [pow_succ' _ (s + 1), neg_one_mul, smul_sub, neg_smul, neg_smul]
      abel

/-- The product totalisation is acyclic if, for a separated and complete filtration, every cycle
of a stage becomes one of the next stage after correction by a total differential. -/
theorem isAcyclic_of_step (F : ℕ → Γ × (∀ s, G s) → Prop)
    (hdΓ : ∀ x, dΓ (dΓ x) = 0) (hd : ∀ s x, d s (d s x) = 0)
    (hεd : ∀ x, d 0 (ε x) = ε (dΓ x)) (hδε : ∀ x, δ 0 (ε x) = 0)
    (hδ : ∀ s x, δ (s + 1) (δ s x) = 0) (hcomm : ∀ s x, d (s + 1) (δ s x) = δ s (d s x))
    (h₀ : ∀ p, F 0 p) (hadd : ∀ k p q, F k p → F k q → F k (p + q))
    (hD : ∀ k p, F k p → F k (dΓ p.1, -totalD d δ ε p)) (hsep : ∀ p, (∀ k, F k p) → p = 0)
    (hlim : ∀ q : ℕ → Γ × (∀ s, G s), (∀ k, F k (q k)) →
      ∃ L, ∀ N, F N (L - ∑ k ∈ Finset.range N, q k))
    (hstep : ∀ k γ X, IsTotalCycle dΓ d δ ε γ X → F k (γ, X) →
      ∃ p, F k p ∧ F (k + 1) (γ + dΓ p.1, X - totalD d δ ε p)) :
    IsAcyclic dΓ d δ ε := by
  intro γ X h
  let Stage (k : ℕ) := {r : Γ × (∀ s, G s) // IsTotalCycle dΓ d δ ε r.1 r.2 ∧ F k r}
  choose q hq₁ hq₂ using fun k (r : Stage k) => hstep k r.1.1 r.1.2 r.2.1 r.2.2
  let next (k : ℕ) (r : Stage k) : Stage (k + 1) :=
    ⟨(r.1.1 + dΓ (q k r).1, r.1.2 - totalD d δ ε (q k r)),
      r.2.1.sub_totalD hdΓ hd hεd hδε hδ hcomm (q k r).1 (q k r).2, hq₂ k r⟩
  let seq : ∀ k, Stage k := fun k =>
    Nat.rec (motive := Stage) ⟨(γ, X), h, h₀ _⟩ (fun k r => next k r) k
  let P : ℕ → Γ × (∀ s, G s) := fun k => q k (seq k)
  obtain ⟨L, hL⟩ := hlim P fun k => hq₁ k (seq k)
  have hseq : ∀ N, (seq N).1 = (γ + dΓ (∑ k ∈ Finset.range N, P k).1,
      X - totalD d δ ε (∑ k ∈ Finset.range N, P k)) := fun N => by
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      change ((seq N).1.1 + dΓ (P N).1, (seq N).1.2 - totalD d δ ε (P N)) = _
      rw [ih, Finset.sum_range_succ, Prod.fst_add, map_add, map_add, add_assoc, sub_sub]
  have hzero : ((γ + dΓ L.1, X - totalD d δ ε L) : Γ × (∀ s, G s)) = 0 := hsep _ fun N => by
    have e : ((γ + dΓ L.1, X - totalD d δ ε L) : Γ × (∀ s, G s)) = (seq N).1 +
        (dΓ (L - ∑ k ∈ Finset.range N, P k).1,
          -totalD d δ ε (L - ∑ k ∈ Finset.range N, P k)) := by
      rw [hseq, Prod.fst_sub, map_sub, map_sub, Prod.mk_add_mk]
      congr 1 <;> abel
    rw [e]
    exact hadd N _ _ (seq N).2.2 (hD N _ (hL N))
  exact ⟨L.1, L.2, (eq_neg_of_add_eq_zero_left (congrArg Prod.fst hzero)).symm,
    (sub_eq_zero.1 (congrArg Prod.snd hzero)).symm⟩

variable (hδ : ∀ s x, δ (s + 1) (δ s x) = 0)
  (hcomm : ∀ s x, d (s + 1) (δ s x) = δ s (d s x)) (hex : HasExactHomology d δ)
include hδ hcomm hex

/-- An element with closed image extends to a sequence with vanishing total differential after
changing it by a cycle, for any signs. -/
theorem exists_sequence (c : ℕ → ℤ) (hc : ∀ s, c s * c s = 1) (x : G 0)
    (hx : d 1 (δ 0 x) = 0) :
    ∃ X : ∀ s, G s, d 0 (X 0) = d 0 x ∧ ∀ s, c s • d (s + 1) (X (s + 1)) + δ s (X s) = 0 := by
  have step : ∀ s (p : {p : G s // d (s + 1) (δ s p) = 0}),
      ∃ (p' : G s) (q : {q : G (s + 1) // d (s + 2) (δ (s + 1) q) = 0}),
        d s p' = d s p ∧ c s • d (s + 1) q.1 + δ s p' = 0 := by
    rintro s ⟨p, hp⟩
    obtain ⟨w, hw, y, hy⟩ := hex s (δ s p) hp ⟨0, by rw [map_zero, hδ]⟩
    have hsum : c s • d (s + 1) (-(c s • y)) + δ s (p - w) = 0 := by
      rw [map_neg, map_zsmul, smul_neg, smul_smul, hc, one_smul, hy, map_sub]
      abel
    refine ⟨p - w, ⟨-(c s • y), ?_⟩, by rw [map_sub, hw, sub_zero], hsum⟩
    rw [hcomm, map_neg (d (s + 1)), map_zsmul (d (s + 1)), hy, map_neg, map_zsmul, map_sub, hδ, hδ,
      sub_zero, smul_zero, neg_zero]
  choose fix next hfix hsum using step
  let seq : ∀ s, {p : G s // d (s + 1) (δ s p) = 0} :=
    fun s => Nat.rec (motive := fun s => {p : G s // d (s + 1) (δ s p) = 0}) ⟨x, hx⟩
      (fun s p => next s p) s
  refine ⟨fun s => fix s (seq s), hfix 0 _, fun s => ?_⟩
  rw [hfix (s + 1)]
  exact hsum s (seq s)

/-- A cycle of the augmentation that becomes a boundary is a boundary. -/
theorem exists_primitive_of_augmentation (hacyc : IsAcyclic dΓ d δ ε)
    (hδε : ∀ γ, δ 0 (ε γ) = 0) {γ : Γ} (hγ : dΓ γ = 0) {y : G 0} (hy : d 0 y = ε γ) :
    ∃ γ', dΓ γ' = γ := by
  obtain ⟨X, hX₀, hX⟩ := exists_sequence hδ hcomm hex (fun s => (-1) ^ (s + 1))
    (fun s => by rw [← pow_add, ← two_mul, pow_mul]; simp) y (by rw [hcomm, hy, hδε])
  obtain ⟨γ', -, hγ', -⟩ := hacyc γ (fun s => -X s) ⟨hγ,
    by rw [map_neg, hX₀, hy, add_neg_cancel],
    fun s => by rw [map_neg, map_neg, smul_neg, ← neg_add, hX s, neg_zero]⟩
  exact ⟨-γ', by rw [map_neg, hγ']⟩

/-- A cycle whose image under the first map is a boundary is homologous to the augmentation of a
cycle. -/
theorem exists_cycle_of_augmentation (hacyc : IsAcyclic dΓ d δ ε) {c : G 0} (hc : d 0 c = 0)
    {y : G 1} (hy : d 1 y = δ 0 c) :
    ∃ γ, dΓ γ = 0 ∧ ∃ z, d 0 z = ε γ - c := by
  obtain ⟨X, hX₀, hX⟩ := exists_sequence (G := fun s => G (s + 1)) (d := fun s => d (s + 1))
    (δ := fun s => δ (s + 1)) (fun s => hδ (s + 1)) (fun s => hcomm (s + 1))
    (fun s => hex (s + 1)) (fun s => (-1) ^ (s + 2))
    (fun s => by rw [← pow_add, ← two_mul, pow_mul]; simp) y (by rw [hcomm, hy, hδ])
  let X' : ∀ s, G s := fun s => match s with
    | 0 => c
    | s + 1 => X s
  obtain ⟨γ, Y, hγ, hY⟩ := hacyc 0 X' ⟨map_zero _, by rw [map_zero, zero_add]; exact hc,
    fun s => by
      cases s with
      | zero =>
        change (-1 : ℤ) ^ 1 • d 1 (X 0) + δ 0 c = 0
        rw [hX₀, hy, pow_one, neg_one_smul, neg_add_cancel]
      | succ s => exact hX s⟩
  have hY₀ : ε γ + d 0 (Y 0) = c := congrFun hY 0
  refine ⟨γ, neg_eq_zero.1 hγ, -Y 0, ?_⟩
  rw [map_neg, show c = ε γ + d 0 (Y 0) from hY₀.symm]
  abel

end ProductTotalisation
