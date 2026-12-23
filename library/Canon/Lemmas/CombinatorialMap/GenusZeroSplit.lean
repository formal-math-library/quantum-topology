/-
Splitting a map of genus zero at a vertex and a face, and chords of its faces that cannot cross.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Perm.CycleCount

/-!
# Planar separation in a map of genus zero

Let `σ` be the face walk of a map and `σ * τ` its rotation at the vertices.  Two darts of one
face and one vertex cut a map of genus zero in two.  Two closed curves, each made of chords of
two faces through two vertices, cannot cross once: if the darts `a` and `b` of one face are
joined so through another face, their successors are not joined through a third.

## Main results

* `CombinatorialMapB.IsGenusZero.swap_mul_split`: the cut.
* `CombinatorialMapB.IsGenusZero.false_of_crossing`: no crossing.
* `Equiv.Perm.setoid_swap_mul_eq_inf`: cycles that are classes meeting pieces stay so after a cut.
-/

open Equiv Equiv.Perm

namespace Equiv.Perm

variable {D : Type*} [DecidableEq D] [Finite D] {π : Perm D} {p q u v : D}

/-- Splitting a cycle refines the cycles. -/
theorem setoid_swap_mul_le (h : π.SameCycle p q) :
    SameCycle.setoid (swap p q * π) ≤ SameCycle.setoid π := by
  have hback : swap p q * (swap p q * π) = π := by rw [← mul_assoc, swap_mul_self, one_mul]
  have := sameCycle_setoid_le_swap_mul (swap p q * π) (x := p) (y := q) (by rw [hback]; exact h)
  rwa [hback] at this

/-- The old cycle is covered by the two new ones. -/
theorem sameCycle_of_swap_mul (r : Setoid D) (hr : SameCycle.setoid (swap p q * π) ≤ r)
    (h : π.SameCycle u v) : r u v ∨ (r u p ∧ r v q) ∨ (r u q ∧ r v p) :=
  merge_of_sameCycle_swap_mul (swap p q * π) p q r hr
    (by rwa [← mul_assoc, swap_mul_self, one_mul])

/-- A cycle away from a split is kept. -/
theorem sameCycle_swap_mul_of_not (hpq : π.SameCycle p q) (hp : ¬π.SameCycle p u)
    (h : π.SameCycle u v) : (swap p q * π).SameCycle u v := by
  rcases sameCycle_of_swap_mul (p := p) (q := q) _ le_rfl h with h' | ⟨h', -⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd (setoid_swap_mul_le hpq h').symm hp
  · exact absurd (hpq.trans (setoid_swap_mul_le hpq h').symm) hp

/-- If the cycles of `π` are where the classes of `r` meet the pieces `R`, they are where `r`
meets the smaller pieces `R'` after a split that separates two of these. -/
theorem setoid_swap_mul_eq_inf {r R R' : Setoid D} (hπ : SameCycle.setoid π = r ⊓ R)
    (hpq : π.SameCycle p q) (hR : R' ≤ R) (hle : SameCycle.setoid (swap p q * π) ≤ R')
    (hn : ¬R' p q) : SameCycle.setoid (swap p q * π) = r ⊓ R' := by
  refine le_antisymm (le_inf ((setoid_swap_mul_le hpq).trans (hπ.le.trans inf_le_left)) hle)
    fun u v h => ?_
  have h' : π.SameCycle u v := hπ.ge ⟨h.1, hR h.2⟩
  rcases sameCycle_of_swap_mul (p := p) (q := q) _ le_rfl h' with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact e
  · exact absurd (R'.trans (R'.symm (hle e₁)) (R'.trans h.2 (hle e₂))) hn
  · exact absurd (R'.trans (R'.symm (hle e₂)) (R'.trans (R'.symm h.2) (hle e₁))) hn

end Equiv.Perm

namespace CombinatorialMapB

variable {D : Type*} [DecidableEq D] [Finite D] {σ τ : Perm D} {p q : D}

/-- **A cut along a face and a vertex.**  Genus zero is kept, the two darts come to lie in two
pieces, and there is one piece more. -/
theorem IsGenusZero.swap_mul_split (h : IsGenusZero σ τ) (hpq : p ≠ q) (hσ : σ.SameCycle p q)
    (hν : (σ * τ).SameCycle p q) :
    IsGenusZero (swap p q * σ) τ ∧
      ¬(SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ) p q ∧
      Nat.card (Quotient (SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ)) =
        Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid τ)) + 1 := by
  rw [isGenusZero_iff] at h ⊢
  have h₁ := card_cycles_swap_mul_of_sameCycle σ hσ hpq
  have h₂ := card_cycles_swap_mul_of_sameCycle (σ * τ) hν hpq
  rw [← mul_assoc] at h₂
  have hle := card_cycles_add_le (swap p q * σ) τ
  have hss : SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ ≤
      SameCycle.setoid σ ⊔ SameCycle.setoid τ :=
    sup_le_sup_right (setoid_swap_mul_le hσ) _
  have hmerge : SameCycle.setoid σ ⊔ SameCycle.setoid τ ≤
      ⟨_, Setoid.merge_equivalence (SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ) p q⟩ :=
    sup_le (fun u v huv => sameCycle_of_swap_mul _ le_sup_left huv) fun u v huv =>
      Or.inl ((le_sup_right : SameCycle.setoid τ ≤ _) huv)
  have hn : ¬(SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ) p q := by
    intro hr
    have heq : SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ =
        SameCycle.setoid σ ⊔ SameCycle.setoid τ := by
      refine le_antisymm hss fun u v huv => ?_
      rcases hmerge huv with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact e
      · exact Setoid.trans' _ e₁ (Setoid.trans' _ hr (Setoid.symm' _ e₂))
      · exact Setoid.trans' _ e₁ (Setoid.trans' _ (Setoid.symm' _ hr) (Setoid.symm' _ e₂))
    rw [heq] at hle
    omega
  have hk := Setoid.card_quotient_eq_add_one_of_merge _ _ p q hss
    ((le_sup_left : SameCycle.setoid σ ≤ _) hσ) hn fun u v huv => hmerge huv
  exact ⟨by omega, hn, hk⟩

/-- If `R` joins every dart to its successor, and `g` follows the successors from `u` up to `v`
and then turns to `w`, then `R` joins `u` and `w`. -/
theorem rel_of_segment {f g : Perm D} {R : Setoid D} {u v w : D}
    (hg : ∀ x, R x (g x)) (huv : f.SameCycle u v) (hne : u ≠ v)
    (hstep : ∀ x, f.SameCycle u x → f x ≠ u → f x ≠ v → g x = f x)
    (hend : ∀ x, f x = v → g x = w) : R u w := by
  classical
  have hex : ∃ n, (f ^ n) u = v := huv.exists_nat_pow_eq
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine ⟨_, (Nat.succ_pred_eq_of_ne_zero fun h0 => hne ?_).symm⟩
    simpa [h0] using Nat.find_spec hex
  have hv : (f ^ (k + 1)) u = v := hk ▸ Nat.find_spec hex
  have hmin : ∀ j < k + 1, (f ^ j) u ≠ v := fun j hj => Nat.find_min hex (hk ▸ hj)
  have hret : ∀ j, 0 < j → j < k + 1 → (f ^ j) u ≠ u := fun j h0 hj e =>
    hmin (k + 1 - j) (by omega) (by
      conv_rhs => rw [← hv, show k + 1 = (k + 1 - j) + j by omega, pow_add, mul_apply, e])
  have hwalk : ∀ j ≤ k, R u ((f ^ j) u) := by
    intro j hj
    induction j with
    | zero => exact R.refl u
    | succ j ih =>
      refine R.trans (ih (by omega)) ?_
      have e := hstep ((f ^ j) u) ⟨j, by rw [zpow_natCast]⟩
      rw [← mul_apply, ← pow_succ'] at e
      rw [← e (hret _ (by omega) (by omega)) (hmin _ (by omega))]
      exact hg _
  refine R.trans (hwalk k le_rfl) ?_
  rw [← hend ((f ^ k) u) (by rw [← mul_apply, ← pow_succ', hv])]
  exact hg _

/-- **Two closed curves in the sphere do not cross once.**  Let `a`, `b` lie on one face of a map
of genus zero and be joined at their vertices to darts of a second face.  Then their successors,
if they lie at two other vertices, are not joined to darts of a third face. -/
theorem IsGenusZero.false_of_crossing (h : IsGenusZero σ τ) {a b a₁ b₁ a₂ b₂ : D}
    (hab : σ.SameCycle a b) (h₁ : σ.SameCycle a₁ b₁) (h₂ : σ.SameCycle a₂ b₂)
    (h01 : ¬σ.SameCycle a a₁) (h02 : ¬σ.SameCycle a a₂) (h12 : ¬σ.SameCycle a₁ a₂)
    (ha₁ : (σ * τ).SameCycle a a₁) (hb₁ : (σ * τ).SameCycle b b₁)
    (ha₂ : (σ * τ).SameCycle (σ a) a₂) (hb₂ : (σ * τ).SameCycle (σ b) b₂)
    (nab : ¬(σ * τ).SameCycle a b) (naa : ¬(σ * τ).SameCycle a (σ a))
    (nba : ¬(σ * τ).SameCycle b (σ a)) (nab' : ¬(σ * τ).SameCycle a (σ b))
    (nbb : ¬(σ * τ).SameCycle b (σ b)) : False := by
  have hne₁ : a ≠ a₁ := fun e => h01 (e ▸ SameCycle.rfl)
  have hab' : a ≠ b := fun e => nab (e ▸ SameCycle.rfl)
  have hba₁ : b ≠ a₁ := fun e => h01 (e ▸ hab)
  have hne₂ : b ≠ b₁ := fun e => h01 (hab.trans (e ▸ h₁.symm))
  have hab₁ : a ≠ b₁ := fun e => h01 (e ▸ h₁.symm)
  have h₁ne : a₁ ≠ b₁ := fun e => nab (ha₁.trans (e ▸ hb₁.symm))
  -- the two cuts
  have hσ₁ := sameCycle_swap_mul_of_not_sameCycle σ h01
  have hle₁ := sameCycle_setoid_le_swap_mul σ hσ₁
  have hbb : (swap a a₁ * σ).SameCycle b b₁ :=
    ((hle₁ hab).symm.trans hσ₁).trans (hle₁ h₁)
  have hν₁ : ((swap a a₁ * σ) * τ).SameCycle b b₁ := by
    rw [mul_assoc]; exact sameCycle_swap_mul_of_not ha₁ nab hb₁
  have c₁ := card_cycles_swap_mul_of_not_sameCycle σ h01
  have c₂ := card_cycles_swap_mul_of_sameCycle _ hbb hne₂
  have c₃ := card_cycles_swap_mul_of_sameCycle (σ * τ) ha₁ hne₁
  have c₄ := card_cycles_swap_mul_of_sameCycle _ hν₁ hne₂
  rw [← mul_assoc] at c₃ c₄
  have hle := card_cycles_add_le (swap b b₁ * (swap a a₁ * σ)) τ
  rw [isGenusZero_iff] at h
  -- the third face and its two vertices survive the cuts
  set σ₂ := swap b b₁ * (swap a a₁ * σ) with hσ₂
  set R := SameCycle.setoid σ₂ ⊔ SameCycle.setoid τ with hR
  have hσR : ∀ x, R x (σ₂ x) := fun x =>
    (le_sup_left : SameCycle.setoid σ₂ ≤ R) ⟨1, by simp⟩
  have hνR : SameCycle.setoid (σ₂ * τ) ≤ R := sameCycle_setoid_mul_le σ₂ τ
  have hkeep : ∀ {u v}, ¬(σ * τ).SameCycle a u → ¬(σ * τ).SameCycle b u →
      (σ * τ).SameCycle u v → R u v := by
    intro u v na nb huv
    refine hνR ?_
    have := sameCycle_swap_mul_of_not ha₁ na huv
    rw [← mul_assoc] at this
    have hb : ¬((swap a a₁ * σ) * τ).SameCycle b u := by
      rw [mul_assoc]; exact fun e => nb (setoid_swap_mul_le ha₁ e)
    have := sameCycle_swap_mul_of_not hν₁ hb this
    rwa [← mul_assoc] at this
  have hthird : R a₂ b₂ := by
    refine (le_sup_left : SameCycle.setoid σ₂ ≤ R) (sameCycle_swap_mul_of_not hbb ?_ (hle₁ h₂))
    intro e
    rcases merge_of_sameCycle_swap_mul σ a a₁ _ le_rfl e with e | ⟨-, e⟩ | ⟨e, -⟩
    · exact h02 (hab.trans e)
    · exact h12 (SameCycle.symm e)
    · exact h01 (hab.trans e)
  -- the two segments of the first face
  have hstep : ∀ x, σ.SameCycle a x → σ x ≠ a → σ x ≠ b → σ₂ x = σ x := by
    intro x hx ha hb
    have hx' : σ.SameCycle a (σ x) := hx.trans ⟨1, by simp⟩
    rw [hσ₂, mul_apply, mul_apply, swap_apply_of_ne_of_ne ha fun (e : σ x = a₁) => h01 (e ▸ hx'),
      swap_apply_of_ne_of_ne hb fun (e : σ x = b₁) => h01 ((e ▸ hx' : σ.SameCycle a b₁).trans h₁.symm)]
  have hab₁R : R a b₁ := rel_of_segment hσR hab hab' hstep fun x hx => by
    rw [hσ₂, mul_apply, mul_apply, hx, swap_apply_of_ne_of_ne hab'.symm hba₁, swap_apply_left]
  have hba₁R : R b a₁ := rel_of_segment hσR hab.symm hab'.symm
    (fun x hx hb ha => hstep x (hab.trans hx) ha hb) fun x hx => by
    rw [hσ₂, mul_apply, mul_apply, hx, swap_apply_left, swap_apply_of_ne_of_ne hba₁.symm h₁ne]
  have hnext : ∀ u, σ.SameCycle a u → σ u ≠ a → σ u ≠ b → R u (σ u) := fun u hu ha hb =>
    hstep u hu ha hb ▸ hσR u
  have haR : R a (σ a) := hnext a SameCycle.rfl (fun e => naa (by rw [e]))
    fun e => nba (by rw [e])
  have hbR : R b (σ b) := hnext b hab (fun e => nab' (by rw [e])) fun e => nbb (by rw [e])
  have habR : R a b := R.trans haR (R.trans (hkeep naa nba ha₂)
    (R.trans hthird (R.symm (R.trans hbR (hkeep nab' nbb hb₂)))))
  have haa₁ : R a a₁ := R.trans habR hba₁R
  have hbb₁ : R b b₁ := R.trans (R.symm habR) hab₁R
  -- so the cuts separate nothing
  have hswap : ∀ {u v : D}, R u v → ∀ y, R y (swap u v y) := by
    intro u v huv y
    rw [swap_apply_def]
    split_ifs with e₁ e₂
    · exact e₁ ▸ huv
    · exact e₂ ▸ R.symm huv
    · exact R.refl y
  have hle' : SameCycle.setoid σ ⊔ SameCycle.setoid τ ≤ R := by
    refine sup_le (sameCycle_setoid_le_of_step σ R fun x => R.trans (hσR x) (R.symm ?_))
      le_sup_right
    rw [hσ₂, mul_apply, mul_apply]
    exact R.trans (hswap haa₁ _) (hswap hbb₁ _)
  have hcard : Nat.card (Quotient R) ≤
      Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid τ)) :=
    Nat.card_le_card_of_surjective (Quotient.map id fun _ _ e => hle' e) fun y =>
      Quotient.inductionOn y fun d => ⟨Quotient.mk _ d, rfl⟩
  omega

end CombinatorialMapB
