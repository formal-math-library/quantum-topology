import Canon.Lemmas.CategoryTheory.PartitionDiagram.Tensor
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Assoc
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic

/-!
# Perfect matchings compose

A partition diagram all of whose blocks have exactly two points is a perfect matching of its
points.  Stacking two perfect matchings joins the arcs to paths and loops, and each path has two
ends, so the composite is a perfect matching again.
-/

namespace ComplementaryLemmas

open Equiv CategoryTheory

section Dihedral

variable {X : Type*} {a b : Perm X} (ha : a * a = 1) {x : X} (hax : a x = x)

include ha hax

/-- On the path that two involutions `a` and `b` generate from a point fixed by `a`, the
involution `a` reverses the direction. -/
theorem involution_zpow_apply (hb : b * b = 1) (i : ℤ) :
    a (((b * a) ^ i) x) = ((b * a) ^ (-i)) x := by
  have hconj : SemiconjBy a (b * a) (b * a)⁻¹ := by
    rw [SemiconjBy, mul_inv_rev, inv_eq_of_mul_eq_one_left ha, inv_eq_of_mul_eq_one_left hb,
      mul_assoc]
  have h := (hconj.zpow_right i).eq
  rw [inv_zpow'] at h
  rw [← Perm.mul_apply, h, Perm.mul_apply, hax]

/-- On the path that two involutions `a` and `b` generate from a point fixed by `a`, the
involution `b` reverses the direction and moves by one step. -/
theorem involution_zpow_apply' (hb : b * b = 1) (i : ℤ) :
    b (((b * a) ^ i) x) = ((b * a) ^ (1 - i)) x := by
  have h (y : X) : b y = (b * a) (a y) := by
    rw [← Perm.mul_apply, mul_assoc, ha, mul_one]
  rw [h, involution_zpow_apply ha hax hb, ← Perm.mul_apply, ← zpow_one_add, sub_eq_add_neg]

/-- Two involutions `a` and `b` of a finite set generate, from a point `x` fixed by `a` but not by
`b`, a path `x, b x, a (b x), …` with exactly one further end: besides `x` there is exactly one
point on it that `a` or `b` fixes. -/
theorem exists_other_end [Finite X] (hb : b * b = 1) (hbx : b x ≠ x) :
    ∃ i : ℤ, ((b * a) ^ i) x ≠ x ∧
      (a (((b * a) ^ i) x) = ((b * a) ^ i) x ∨ b (((b * a) ^ i) x) = ((b * a) ^ i) x) ∧
      ∀ j : ℤ, (a (((b * a) ^ j) x) = ((b * a) ^ j) x ∨ b (((b * a) ^ j) x) = ((b * a) ^ j) x) →
        ((b * a) ^ j) x = x ∨ ((b * a) ^ j) x = ((b * a) ^ i) x := by
  have heq (i j : ℤ) : ((b * a) ^ i) x = ((b * a) ^ j) x ↔
      (MulAction.period (b * a) x : ℤ) ∣ i - j := by
    rw [← MulAction.zpow_smul_eq_iff_period_dvd, sub_eq_neg_add, zpow_add, mul_smul, zpow_neg,
      inv_smul_eq_iff]
    rfl
  have hN : 0 < MulAction.period (b * a) x :=
    MulAction.period_pos_of_orderOf_pos (orderOf_pos (b * a)) x
  have hx (i : ℤ) : ((b * a) ^ i) x = x ↔ (MulAction.period (b * a) x : ℤ) ∣ i := by
    simpa using heq i 0
  have h1 : ¬ (MulAction.period (b * a) x : ℤ) ∣ 1 := by
    rw [← hx, zpow_one, Perm.mul_apply, hax]
    exact hbx
  simp only [involution_zpow_apply ha hax hb, involution_zpow_apply' ha hax hb, heq, hx, ne_eq]
  generalize MulAction.period (b * a) x = N at *
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩ <;> push_cast at h1 hN ⊢
  · refine ⟨M, fun h => ?_, Or.inl ⟨-1, by ring⟩, fun j hj => ?_⟩
    · have := Int.le_of_dvd (by omega) h
      omega
    · rcases hj with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hj : j = -(M * c) := by linarith
        rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
        · exact Or.inl ⟨-d, by rw [hj]; ring⟩
        · exact Or.inr ⟨-d - 1, by rw [hj]; ring⟩
      · rw [mul_assoc] at hc
        omega
  · refine ⟨M + 1, fun h => ?_, Or.inr ⟨-1, by ring⟩, fun j hj => ?_⟩
    · have h2 : M ≠ 0 := by
        rintro rfl
        exact h1 (by simp)
      have := Int.le_of_dvd (by omega) h
      omega
    · rcases hj with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨j + M * c, by linear_combination (M : ℤ) * hc⟩
      · exact Or.inr ⟨j - 1 + M * c, by linear_combination (M : ℤ) * hc⟩

end Dihedral

/-- An equivalence relation all of whose classes have exactly two elements. -/
def IsMatching {X : Type*} (s : Setoid X) : Prop :=
  ∀ x, ∃ y, y ≠ x ∧ s x y ∧ ∀ z, s x z → z = x ∨ z = y

/-- The map that sends a point to the other element of its class. -/
theorem IsMatching.exists_partner {X : Type*} {s : Setoid X} (hs : IsMatching s) :
    ∃ f : Perm X, f * f = 1 ∧ (∀ x, f x ≠ x) ∧ ∀ x y, s x y ↔ y = x ∨ y = f x := by
  choose f hne hf hall using hs
  have hff (x : X) : f (f x) = x := by
    rcases hall x (f (f x)) (Setoid.trans' s (hf x) (hf (f x))) with h | h
    · exact h
    · exact absurd h (hne (f x))
  refine ⟨⟨f, f, hff, hff⟩, Equiv.ext hff, hne, fun x y => ⟨hall x y, ?_⟩⟩
  rintro (rfl | rfl)
  · exact Setoid.refl' s y
  · exact hf x

/-- Let `a` and `b` be two involutions of a finite set without common fixed point, and `s` the
equivalence relation that they generate.  Restricted to the points that `a` or `b` fixes, it is a
perfect matching. -/
theorem isMatching_comap_of_involutions {X Y : Type*} [Finite X] {a b : Perm X} (ha : a * a = 1)
    (hb : b * b = 1) {s : Setoid X} (hsa : ∀ x, s x (a x)) (hsb : ∀ x, s x (b x))
    (hs : ∀ F : X → Prop, (∀ x, F x ↔ F (a x)) → (∀ x, F x ↔ F (b x)) → ∀ x y, s x y → F x → F y)
    {e : Y → X} (he : Function.Injective e) (hae : ∀ x, (a x = x ∨ b x = x) ↔ x ∈ Set.range e)
    (hab : ∀ x, a x = x → b x ≠ x) : IsMatching (s.comap e) := by
  have key {a b : Perm X} (ha : a * a = 1) (hb : b * b = 1) (hsa : ∀ x, s x (a x))
      (hsb : ∀ x, s x (b x))
      (hs : ∀ F : X → Prop, (∀ x, F x ↔ F (a x)) → (∀ x, F x ↔ F (b x)) →
        ∀ x y, s x y → F x → F y)
      (hae : ∀ x, (a x = x ∨ b x = x) ↔ x ∈ Set.range e) (y : Y) (hay : a (e y) = e y)
      (hby : b (e y) ≠ e y) :
      ∃ z, z ≠ y ∧ s (e y) (e z) ∧ ∀ w, s (e y) (e w) → w = y ∨ w = z := by
    obtain ⟨i, hi, hend, hall⟩ := exists_other_end ha hay hb hby
    have hpath (j : ℤ) : s (e y) (((b * a) ^ j) (e y)) := by
      induction j using Int.induction_on with
      | zero => exact Setoid.refl' s _
      | succ j ih =>
        rw [add_comm, zpow_one_add, Perm.mul_apply]
        exact Setoid.trans' s ih (Setoid.trans' s (hsa _) (hsb _))
      | pred j ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, mul_inv_rev,
          inv_eq_of_mul_eq_one_left ha, inv_eq_of_mul_eq_one_left hb]
        exact Setoid.trans' s ih (Setoid.trans' s (hsb _) (hsa _))
    have hmem (x : X) (hx : s (e y) x) : ∃ j : ℤ, ((b * a) ^ j) (e y) = x := by
      have hinv {c : Perm X} (hc : c * c = 1)
          (h : ∀ j : ℤ, ∃ k : ℤ, ((b * a) ^ k) (e y) = c (((b * a) ^ j) (e y))) (x : X) :
          (∃ j : ℤ, ((b * a) ^ j) (e y) = x) ↔ ∃ j : ℤ, ((b * a) ^ j) (e y) = c x := by
        constructor
        · rintro ⟨j, rfl⟩
          exact h j
        · rintro ⟨j, hj⟩
          obtain ⟨k, hk⟩ := h j
          exact ⟨k, by rw [hk, hj, ← Perm.mul_apply, hc, Perm.one_apply]⟩
      exact hs _ (hinv ha fun j => ⟨-j, (involution_zpow_apply ha hay hb j).symm⟩)
        (hinv hb fun j => ⟨1 - j, (involution_zpow_apply' ha hay hb j).symm⟩) _ _ hx
        ⟨0, by simp⟩
    obtain ⟨z, hz⟩ := (hae _).1 hend
    refine ⟨z, ?_, hz ▸ hpath i, fun w hw => ?_⟩
    · rintro rfl
      exact hi hz.symm
    · obtain ⟨j, hj⟩ := hmem _ hw
      rcases hall j (by rw [hj]; exact (hae _).2 ⟨w, rfl⟩) with h | h
      · exact Or.inl (he (hj.symm.trans h))
      · exact Or.inr (he (hj.symm.trans (h.trans hz.symm)))
  intro y
  by_cases hy : a (e y) = e y
  · exact key ha hb hsa hsb hs hae y hy (hab _ hy)
  · exact key hb ha hsb hsa (fun F h₁ h₂ => hs F h₂ h₁) (fun x => or_comm.trans (hae x)) y
      (((hae (e y)).2 ⟨y, rfl⟩).resolve_left hy) hy

/-- Two bijections onto the same set match the points with the same value. -/
theorem isMatching_ker_elim {X Y Z : Type*} (f : X ≃ Z) (g : Y ≃ Z) :
    IsMatching (Setoid.ker (Sum.elim f g)) := by
  rintro (x | x)
  · refine ⟨Sum.inr (g.symm (f x)), by simp, (g.apply_symm_apply (f x)).symm, ?_⟩
    rintro (z | z) hz
    · exact Or.inl (congrArg _ (f.injective hz).symm)
    · exact Or.inr (congrArg _ (g.eq_symm_apply.2 hz.symm))
  · refine ⟨Sum.inl (f.symm (g x)), by simp, (f.apply_symm_apply (g x)).symm, ?_⟩
    rintro (z | z) hz
    · exact Or.inr (congrArg _ (f.eq_symm_apply.2 hz.symm))
    · exact Or.inl (congrArg _ (g.injective hz).symm)

/-- A relation on two points that relates them is a perfect matching. -/
theorem isMatching_top_of_card {X : Type*} [Fintype X] (h : Fintype.card X = 2) :
    IsMatching (⊤ : Setoid X) := by
  classical
  intro x
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  refine ⟨y, hy, trivial, fun z _ => ?_⟩
  by_contra hz
  rw [not_or] at hz
  have := Finset.card_le_univ {x, y, z}
  rw [Finset.card_eq_three.2 ⟨x, y, z, hy.symm, Ne.symm hz.1, Ne.symm hz.2, rfl⟩] at this
  omega

/-- A bijection carries perfect matchings to perfect matchings. -/
theorem IsMatching.comap_equiv {X Y : Type*} {s : Setoid X} (hs : IsMatching s) (e : Y ≃ X) :
    IsMatching (s.comap e) := fun y => by
  obtain ⟨x, hx, hxy, hall⟩ := hs (e y)
  refine ⟨e.symm x, fun h => hx (by rw [← h, Equiv.apply_symm_apply]), ?_, fun z hz => ?_⟩
  · rw [Setoid.comap_rel, Equiv.apply_symm_apply]
    exact hxy
  · rcases hall (e z) hz with h | h
    · exact Or.inl (e.injective h)
    · exact Or.inr (by rw [← h, Equiv.symm_apply_apply])

/-- The number of points of a perfect matching is even. -/
theorem IsMatching.even_card {X : Type*} [Fintype X] {s : Setoid X} (hs : IsMatching s) :
    Even (Fintype.card X) := by
  classical
  obtain ⟨f, hf, hfne, -⟩ := hs.exists_partner
  have h := Perm.two_dvd_card_support (σ := f) (by rw [sq, hf])
  rw [show f.support = Finset.univ from Finset.eq_univ_of_forall fun x => Perm.mem_support.2 (hfne x),
    Finset.card_univ] at h
  exact even_iff_two_dvd.2 h

variable {n m l : ℕ}

/-- The composite of two perfect matchings is a perfect matching. -/
theorem IsMatching.comp {p : PartitionDiagram n m} {q : PartitionDiagram m l}
    (hp : IsMatching p) (hq : IsMatching q) : IsMatching (p.comp q) := by
  obtain ⟨f, hf, hfne, hpf⟩ := hp.exists_partner
  obtain ⟨g, hg, hgne, hqg⟩ := hq.exists_partner
  let a : Perm (Fin n ⊕ Fin m ⊕ Fin l) :=
    (Equiv.sumAssoc _ _ _).permCongr (Equiv.sumCongr f (Equiv.refl _))
  let b : Perm (Fin n ⊕ Fin m ⊕ Fin l) := Equiv.sumCongr (Equiv.refl _) g
  have ha (u : Fin n ⊕ Fin m) : a (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) u) =
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) (f u) := by
    have h (v : Fin n ⊕ Fin m) : Equiv.sumAssoc (Fin n) (Fin m) (Fin l) (Sum.inl v) =
        Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) v := by
      rcases v with v | v <;> rfl
    rw [← h, ← h, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have ha' (c : Fin l) : a (Sum.inr (Sum.inr c)) = Sum.inr (Sum.inr c) := rfl
  have hb (u : Fin m ⊕ Fin l) : b (Sum.inr u) = Sum.inr (g u) := rfl
  have hb' (c : Fin n) : b (Sum.inl c) = Sum.inl c := rfl
  have hinj : Function.Injective
      (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : Fin n ⊕ Fin m → Fin n ⊕ Fin m ⊕ Fin l) := by
    rintro (u | u) (v | v) h <;> simp_all
  have hcases (x : Fin n ⊕ Fin m ⊕ Fin l) : (∃ u, x = Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) u) ∨
      ∃ c, x = Sum.inr (Sum.inr c) := by
    rcases x with x | x | x
    · exact Or.inl ⟨Sum.inl x, rfl⟩
    · exact Or.inl ⟨Sum.inr x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  have haa (x) : a x = x ↔ ∃ c, x = Sum.inr (Sum.inr c) := by
    rcases hcases x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · rw [ha, hinj.eq_iff]
      refine iff_of_false (hfne u) ?_
      rcases u with u | u <;> simp
    · exact iff_of_true (ha' c) ⟨c, rfl⟩
  have hbb (x) : b x = x ↔ ∃ c, x = Sum.inl c := by
    rcases x with x | x
    · exact iff_of_true (hb' x) ⟨x, rfl⟩
    · rw [hb, Sum.inr.injEq]
      exact iff_of_false (hgne x) (by simp)
  refine isMatching_comap_of_involutions (a := a) (b := b) (Equiv.ext fun x => ?_)
    (Equiv.ext fun x => ?_) (fun x => ?_) (fun x => ?_) (fun F hFa hFb x y hxy => ?_) ?_
    (fun x => ?_) fun x hx hx' => ?_
  · rcases hcases x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · rw [Perm.mul_apply, ha, ha, ← Perm.mul_apply, hf]
      rfl
    · rfl
  · rcases x with x | x
    · rfl
    · rw [Perm.mul_apply, hb, hb, ← Perm.mul_apply, hg]
      rfl
  · rcases hcases x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · rw [ha]
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨u, f u, rfl, rfl, (hpf _ _).2 (Or.inr rfl)⟩)
    · exact Setoid.refl' _ _
  · rcases x with x | x
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨x, g x, rfl, rfl, (hqg _ _).2 (Or.inr rfl)⟩)
  · refine (Relation.EqvGen.iff_of_forall (fun u v h => ?_) hxy).1
    rcases h with ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
    · rcases (hpf _ _).1 h with rfl | rfl
      · rfl
      · rw [← ha]
        exact hFa _
    · rcases (hqg _ _).1 h with rfl | rfl
      · rfl
      · exact hFb _
  · rintro (u | u) (v | v) h <;> simp_all
  · rw [haa, hbb]
    constructor
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨Sum.inr c, rfl⟩
      · exact ⟨Sum.inl c, rfl⟩
    · rintro ⟨c | c, rfl⟩
      · exact Or.inr ⟨c, rfl⟩
      · exact Or.inl ⟨c, rfl⟩
  · obtain ⟨c, rfl⟩ := (haa x).1 hx
    obtain ⟨d, hd⟩ := (hbb _).1 hx'
    cases hd

/-- The identity diagram is a perfect matching. -/
theorem isMatching_identity (n : ℕ) : IsMatching (PartitionDiagram.identity n) :=
  isMatching_ker_elim (Equiv.refl _) (Equiv.refl _)

/-- The crossing of two groups of strands is a perfect matching. -/
theorem isMatching_braid (n m : ℕ) : IsMatching (PartitionDiagram.braid n m) :=
  isMatching_ker_elim finSumFinEquiv.symm (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))

/-- The juxtaposition of two perfect matchings is a perfect matching. -/
theorem IsMatching.tensor {n₁ m₁ n₂ m₂ : ℕ} {p : PartitionDiagram n₁ m₁}
    {q : PartitionDiagram n₂ m₂} (hp : IsMatching p) (hq : IsMatching q) :
    IsMatching (p.tensor q) := by
  have h : IsMatching (Setoid.ker (Sum.map (_root_.Quotient.mk p) (_root_.Quotient.mk q))) := by
    rintro (x | x)
    · obtain ⟨y, hy, hxy, hall⟩ := hp x
      refine ⟨Sum.inl y, by simpa using hy, congrArg Sum.inl (_root_.Quotient.sound hxy), ?_⟩
      rintro (z | z) hz
      · simpa using hall z (_root_.Quotient.exact (Sum.inl.inj hz))
      · cases hz
    · obtain ⟨y, hy, hxy, hall⟩ := hq x
      refine ⟨Sum.inr y, by simpa using hy, congrArg Sum.inr (_root_.Quotient.sound hxy), ?_⟩
      rintro (z | z) hz
      · cases hz
      · simpa using hall z (_root_.Quotient.exact (Sum.inr.inj hz))
  exact h.comap_equiv
    ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _))

/-- A perfect matching has an even number of points. -/
theorem IsMatching.even_add {p : PartitionDiagram n m} (hp : IsMatching p) : Even (n + m) := by
  simpa using hp.even_card

end ComplementaryLemmas
