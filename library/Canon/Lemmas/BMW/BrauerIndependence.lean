import Canon.Lemmas.BMW.BrauerModel
import Canon.Lemmas.BMW.NormalWords

/-!
# Independence of the normal words in the model at the Brauer point

In the model of `Canon.Lemmas.BMW.BrauerModel` the normal words in the first `t` letters are
linearly independent as soon as there are at least `t + 1` labels
(`BMWAlgebraB.Brauer.linearIndependent_normalWord`): this is the classical fact that the Brauer
diagrams on `t + 1` strings act independently on a tensor power of a module of rank at least
`t + 1`.

The proof reads off matrix entries (`BMWAlgebraB.Brauer.entry`). A normal word of the first kind,
`u * (G t * ⋯ * G m)`, has its entries at the pairs of labellings in which the label of the row
at the last site is the label of the column at the site `m`; a normal word of the second kind,
`(H j * ⋯ * H (t - 1)) * E t * v`, at the pairs in which the row has the same label at the last
site and at the site `j`. Entries in which a fresh label sits at the last site of the row, and at
exactly one other place, therefore single out one value of `m` or of `j`, and give back the
entries of `u` or of `v` at the labellings that avoid the fresh label
(`BMWAlgebraB.Brauer.EntryIndep.step`). That the words in the first `t` letters do not touch the
other sites is expressed by their commuting with the matrix units there
(`BMWAlgebraB.Brauer.commute_normalWord_unitOp`).
-/

namespace BMWAlgebraB

section Scaled

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- A decreasing product of scaled terms is the scaled decreasing product. -/
theorem descProd_smul (c : k) (S : ℕ → A) (i l : ℕ) :
    descProd (fun j => c • S j) i l = c ^ l • descProd S i l := by
  induction l with
  | zero => simp
  | succ l ih => rw [descProd_succ, ih, descProd_succ, smul_mul_smul_comm, pow_succ']

/-- An increasing product of scaled terms is the scaled increasing product. -/
theorem ascProd_smul (c : k) (S : ℕ → A) (i l : ℕ) :
    ascProd (fun j => c • S j) i l = c ^ l • ascProd S i l := by
  induction l with
  | zero => simp
  | succ l ih => rw [ascProd_succ, ih, ascProd_succ, smul_mul_smul_comm, pow_succ]

end Scaled

namespace Brauer

open Function

variable {k : Type*} [CommRing k] {X Λ : Type*} [DecidableEq X]

section Perm

variable (site : ℕ → X)

/-- The decreasing product of the transpositions of neighbouring sites `k`, …, `k + l` carries
the site `k` to the site `k + l`. -/
theorem descProd_swap_apply (i l : ℕ) :
    descProd (fun j => Equiv.swap (site j) (site (j + 1))) i l (site i) = site (i + l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [descProd_succ, Equiv.Perm.mul_apply, ih, Equiv.swap_apply_left]
    rfl

/-- The increasing product of the transpositions of neighbouring sites `j`, …, `j + l` carries
the site `j + l` to the site `j`. -/
theorem ascProd_swap_apply (i l : ℕ) :
    ascProd (fun j => Equiv.swap (site j) (site (j + 1))) i l (site (i + l)) = site i := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [ascProd_succ, Equiv.Perm.mul_apply]
    rw [← Nat.add_assoc, Equiv.swap_apply_right, ih]

/-- The decreasing product of the transpositions of neighbouring sites `i`, …, `i + l` fixes
every other point. -/
theorem descProd_swap_apply_of_ne (i l : ℕ) {y : X} (hy : ∀ j, i ≤ j → j ≤ i + l → y ≠ site j) :
    descProd (fun j => Equiv.swap (site j) (site (j + 1))) i l y = y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [descProd_succ, Equiv.Perm.mul_apply, ih fun j h1 h2 => hy j h1 (by omega)]
    exact Equiv.swap_apply_of_ne_of_ne (hy _ (by omega) (by omega)) (hy _ (by omega) (by omega))

/-- The increasing product of the transpositions of neighbouring sites `i`, …, `i + l` fixes
every other point. -/
theorem ascProd_swap_apply_of_ne (i l : ℕ) {y : X} (hy : ∀ j, i ≤ j → j ≤ i + l → y ≠ site j) :
    ascProd (fun j => Equiv.swap (site j) (site (j + 1))) i l y = y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [ascProd_succ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hy _ (by omega) (by omega)) (hy _ (by omega) (by omega)),
      ih fun j h1 h2 => hy j h1 (by omega)]

end Perm

omit [DecidableEq X] in
/-- The operator of a decreasing product of permutations. -/
theorem descProd_permOp (τ : ℕ → Equiv.Perm X) (i l : ℕ) :
    descProd (fun j => (permOp k (τ j) : Module.End k ((X → Λ) → k))) i l =
      permOp k (descProd τ i l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [descProd_succ, ih, descProd_succ, permOp_mul]

omit [DecidableEq X] in
/-- The operator of an increasing product of permutations. -/
theorem ascProd_permOp (τ : ℕ → Equiv.Perm X) (i l : ℕ) :
    ascProd (fun j => (permOp k (τ j) : Module.End k ((X → Λ) → k))) i l =
      permOp k (ascProd τ i l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [ascProd_succ, ih, ascProd_succ, permOp_mul]

variable [Fintype Λ] [DecidableEq Λ]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The decreasing products of the crossings of the model. -/
theorem descProd_gOp (site : ℕ → X) (lam : k) (i l : ℕ) :
    descProd (gOp (Λ := Λ) site lam) i l =
      lam ^ l • permOp k (descProd (fun j => Equiv.swap (site j) (site (j + 1))) i l) := by
  rw [← descProd_permOp, ← descProd_smul]
  rfl

omit [Fintype Λ] [DecidableEq Λ] in
/-- The increasing products of the inverse crossings of the model. -/
theorem ascProd_hOp (site : ℕ → X) (lam : k) (i l : ℕ) :
    ascProd (hOp (Λ := Λ) site lam) i l =
      (-lam) ^ l • permOp k (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) i l) := by
  rw [← ascProd_permOp, ← ascProd_smul]
  rfl

/-! ### Matrix entries -/

section Entry

open Classical in
/-- The function on the labellings that is `1` at `r` and `0` elsewhere. -/
noncomputable def basisFn (k : Type*) [CommRing k] {X Λ : Type*} (r : X → Λ) : (X → Λ) → k :=
  fun f => if f = r then 1 else 0

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- A permutation of the sites carries the basis function of `r` to the basis function of the
permuted labelling. -/
theorem permOp_basisFn (σ : Equiv.Perm X) (r : X → Λ) :
    permOp k σ (basisFn k r) = basisFn k (r ∘ ⇑σ⁻¹) := by
  funext f
  have h : f ∘ σ = r ↔ f = r ∘ ⇑σ⁻¹ := by
    constructor
    · rintro rfl
      funext x
      simp
    · rintro rfl
      funext x
      simp
  simp only [permOp_apply, basisFn]
  by_cases h1 : f ∘ σ = r
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.2 h2)]

omit [Fintype Λ] in
/-- A matrix unit at the site `y` carries a basis function to a basis function or to `0`. -/
theorem unitOp_basisFn (y : X) (c d : Λ) (r : X → Λ) :
    unitOp k y c d (basisFn k r) = if r y = d then basisFn k (update r y c) else 0 := by
  funext f
  have h : (f y = c ∧ update f y d = r) ↔ (r y = d ∧ f = update r y c) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨rfl, rfl⟩
      simp
  by_cases h1 : r y = d
  · by_cases h2 : f y = c
    · simp only [unitOp_apply, basisFn, if_pos h1, if_pos h2]
      by_cases h3 : update f y d = r
      · rw [if_pos h3, if_pos (h.1 ⟨h2, h3⟩).2]
      · rw [if_neg h3, if_neg fun h4 => h3 (h.2 ⟨h1, h4⟩).2]
    · simp only [unitOp_apply, basisFn, if_pos h1, if_neg h2]
      rw [if_neg fun h4 => h2 (h.2 ⟨h1, h4⟩).1]
  · simp only [unitOp_apply, basisFn, if_neg h1, Pi.zero_apply]
    by_cases h2 : f y = c
    · rw [if_pos h2, if_neg fun h3 => h1 (h.1 ⟨h2, h3⟩).1]
    · rw [if_neg h2]

/-- The matrix entry of an operator at the labellings `f` (row) and `r` (column): the value at
`f` of the image of the basis function of `r`. It is linear in the operator. -/
noncomputable def entry (f r : X → Λ) : Module.End k ((X → Λ) → k) →ₗ[k] k where
  toFun w := w (basisFn k r) f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- The value of `entry`. -/
theorem entry_apply (f r : X → Λ) (w : Module.End k ((X → Λ) → k)) :
    entry f r w = w (basisFn k r) f := rfl

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- The entries of the identity. -/
theorem entry_one_self (f : X → Λ) : entry f f (1 : Module.End k ((X → Λ) → k)) = 1 := by
  simp [entry_apply, basisFn]

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- The entries of an operator times a scaled permutation of the sites. -/
theorem entry_mul_smul_permOp (f r : X → Λ) (w : Module.End k ((X → Λ) → k)) (c : k)
    (σ : Equiv.Perm X) :
    entry f r (w * c • permOp k σ) = c * entry f (r ∘ ⇑σ⁻¹) w := by
  rw [mul_smul_comm, map_smul, smul_eq_mul, entry_apply, entry_apply, Module.End.mul_apply,
    permOp_basisFn]

/-- The entries of a scaled permutation of the sites times a cup–cap of the model times an
operator. -/
theorem entry_smul_permOp_mul_capOp_mul (f r : X → Λ) (w : Module.End k ((X → Λ) → k)) (c : k)
    (σ : Equiv.Perm X) (p q : X) :
    entry f r (c • permOp k σ * -capOp k p q * w) =
      c * -(if f (σ p) = f (σ q) then
        ∑ e, entry (update (update (f ∘ σ) p e) q e) r w else 0) := rfl

omit [Fintype Λ] in
/-- For an operator that commutes with the matrix units at the site `y`: the rule that moves a
change of the label at `y` from the row to the column of an entry. -/
theorem entry_update_of_commute {w : Module.End k ((X → Λ) → k)} {y : X}
    (hw : ∀ c d, Commute w (unitOp k y c d)) (c d : Λ) (f r : X → Λ) :
    (if f y = c then entry (update f y d) r w else 0) =
      if r y = d then entry f (update r y c) w else 0 := by
  have h := congrFun (LinearMap.congr_fun (hw c d).eq (basisFn k r)) f
  rw [Module.End.mul_apply, Module.End.mul_apply, unitOp_basisFn, unitOp_apply] at h
  rw [entry_apply, entry_apply, ← h]
  by_cases h1 : r y = d
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, map_zero, Pi.zero_apply]

omit [Fintype Λ] in
/-- An operator that commutes with the matrix units at the site `y` has no entries between
labellings that differ at `y`. -/
theorem entry_eq_zero_of_commute {w : Module.End k ((X → Λ) → k)} {y : X}
    (hw : ∀ c d, Commute w (unitOp k y c d)) {f r : X → Λ} (h : f y ≠ r y) : entry f r w = 0 := by
  have h1 := entry_update_of_commute hw (f y) (f y) f r
  rwa [if_pos rfl, update_eq_self, if_neg (Ne.symm h)] at h1

omit [Fintype Λ] in
/-- The entries of an operator that commutes with the matrix units at the site `y` do not change
when the common label of the two labellings at `y` is changed. -/
theorem entry_update_update_of_commute {w : Module.End k ((X → Λ) → k)} {y : X}
    (hw : ∀ c d, Commute w (unitOp k y c d)) {f r : X → Λ} (h : f y = r y) (d : Λ) :
    entry (update f y d) (update r y d) w = entry f r w := by
  have h1 := entry_update_of_commute hw (f y) d f (update r y d)
  rwa [if_pos rfl, update_self, if_pos rfl, update_idem, h, update_eq_self] at h1

end Entry

/-! ### Independence of the normal words -/

section Independence

variable (site : ℕ → X)

/-- A family of operators is independent on the entries at level `t` that avoid the labels of
`F`: a combination of the family vanishes as soon as its entries vanish at all pairs of
labellings that take no label of `F` at the sites `site 0`, …, `site t` and agree at the other
sites. -/
def EntryIndep (t : ℕ) (F : Finset Λ) {ι : Type*} [Fintype ι]
    (W : ι → Module.End k ((X → Λ) → k)) : Prop :=
  ∀ g : ι → k,
    (∀ f r : X → Λ, (∀ i, i ≤ t → f (site i) ∉ F ∧ r (site i) ∉ F) →
      (∀ y, (∀ i, i ≤ t → y ≠ site i) → f y = r y) → ∑ i, g i * entry f r (W i) = 0) →
    ∀ i, g i = 0

/-- The step of the independence of the normal words: if a family `W` of operators that act on
the sites `site 0`, …, `site t` is independent on the entries that avoid any set of labels
leaving `t + 1` labels free, then the products `W u * (G t * ⋯ * G m)` and
`(H j * ⋯ * H (t - 1)) * E t * W v` are independent on the entries at level `t + 1`. -/
theorem EntryIndep.step {t : ℕ}
    (hsite : ∀ i j, i ≤ t + 1 → j ≤ t + 1 → site i = site j → i = j) {lam : k}
    (hlam : lam * lam = -1) {ι : Type*} [Fintype ι] {W : ι → Module.End k ((X → Λ) → k)}
    (hloc : ∀ i y, (∀ j, j ≤ t → y ≠ site j) → ∀ c d, Commute (W i) (unitOp k y c d))
    (hind : ∀ F : Finset Λ, t + 1 + F.card ≤ Fintype.card Λ → EntryIndep site t F W)
    (F : Finset Λ) (hF : t + 2 + F.card ≤ Fintype.card Λ) :
    EntryIndep site (t + 1) F
      (Sum.elim (fun p : Fin (t + 2) × ι => W p.2 * descProd (gOp site lam) p.1 (t + 1 - p.1))
        (fun p : Fin (t + 1) × ι =>
          ascProd (hOp site lam) p.1 (t - p.1) * eOp site t * W p.2)) := by
  classical
  intro g hg
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ∉ F := by
    by_contra h
    have hcard : F.card = Fintype.card Λ := by
      rw [Finset.eq_univ_iff_forall.2 fun c => by_contra fun hc => h ⟨c, hc⟩, Finset.card_univ]
    omega
  have hF' : t + 1 + (insert ℓ F).card ≤ Fintype.card Λ := by
    rw [Finset.card_insert_of_notMem hℓ]
    omega
  have hne : ∀ i j, i ≤ t + 1 → j ≤ t + 1 → i ≠ j → site i ≠ site j :=
    fun i j hi hj hij h => hij (hsite i j hi hj h)
  have hunit : IsUnit lam := IsUnit.of_mul_eq_one (-lam) (by rw [mul_neg, hlam, neg_neg])
  have hunit' : IsUnit (-lam) := hunit.neg
  have hlocq : ∀ i c d, Commute (W i) (unitOp k (site (t + 1)) c d) :=
    fun i => hloc i _ fun j hj => hne _ _ le_rfl (by omega) (by omega)
  have hsum : ∀ f r : X → Λ,
      ∑ i, g i * entry f r (Sum.elim
        (fun p : Fin (t + 2) × ι => W p.2 * descProd (gOp site lam) p.1 (t + 1 - p.1))
        (fun p : Fin (t + 1) × ι =>
          ascProd (hOp site lam) p.1 (t - p.1) * eOp site t * W p.2) i) =
      ∑ m : Fin (t + 2), ∑ u, g (Sum.inl (m, u)) * (lam ^ (t + 1 - (m : ℕ)) *
          entry f (r ∘ ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m
            (t + 1 - m))⁻¹) (W u)) +
        ∑ j : Fin (t + 1), ∑ v, g (Sum.inr (j, v)) * ((-lam) ^ (t - (j : ℕ)) *
          -(if f (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site t)) =
              f (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j)
                (site (t + 1))) then
            ∑ e, entry (update (update
              (f ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j)))
                (site t) e) (site (t + 1)) e) r (W v)
            else 0)) := by
    intro f r
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Sum.elim_inl, descProd_gOp, entry_mul_smul_permOp]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Sum.elim_inr, ascProd_hOp]
      exact congrArg _ (entry_smul_permOp_mul_capOp_mul f r (W v) _ _ _ _)
  -- the increasing products fix the last site and carry the site `t` to the site `j`
  have hρt : ∀ j, j ≤ t →
      ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site t) = site j := by
    intro j hj
    have h := ascProd_swap_apply site j (t - j)
    rwa [Nat.add_sub_cancel' hj] at h
  have hρfix : ∀ j, j ≤ t → ∀ y, (∀ i, i ≤ t → y ≠ site i) →
      ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) y = y :=
    fun j hj y hy => ascProd_swap_apply_of_ne site _ _ fun i _ hi => hy i (by omega)
  have hρq : ∀ j, j ≤ t →
      ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site (t + 1)) =
        site (t + 1) :=
    fun j hj => hρfix j hj _ fun i hi => hne _ _ le_rfl (by omega) (by omega)
  -- the decreasing products carry the site `m` to the last site
  have hσm : ∀ m, m ≤ t + 1 →
      descProd (fun j => Equiv.swap (site j) (site (j + 1))) m (t + 1 - m) (site m) =
        site (t + 1) := by
    intro m hm
    have h := descProd_swap_apply site m (t + 1 - m)
    rwa [Nat.add_sub_cancel' hm] at h
  have hσfix : ∀ m, m ≤ t + 1 → ∀ y, (∀ i, i ≤ t + 1 → y ≠ site i) →
      descProd (fun j => Equiv.swap (site j) (site (j + 1))) m (t + 1 - m) y = y :=
    fun m hm y hy => descProd_swap_apply_of_ne site _ _ fun i _ hi => hy i (by omega)
  have hσmem : ∀ m, m ≤ t + 1 → ∀ i, i ≤ t + 1 → ∃ j, j ≤ t + 1 ∧
      descProd (fun j => Equiv.swap (site j) (site (j + 1))) m (t + 1 - m) (site i) = site j := by
    intro m hm i hi
    by_contra h
    have h' := hσfix m hm _ fun j hj hh => h ⟨j, hj, hh⟩
    exact h ⟨i, hi, (Equiv.injective _ h')⟩
  -- the products of the first kind
  have hL : ∀ (m₀ : Fin (t + 2)) (u : ι), g (Sum.inl (m₀, u)) = 0 := by
    intro m₀
    have hm₀ : (m₀ : ℕ) ≤ t + 1 := by omega
    have key := hind (insert ℓ F) hF'
      (fun u => g (Sum.inl (m₀, u)) * lam ^ (t + 1 - (m₀ : ℕ))) ?_
    · intro u
      exact (hunit.pow _).mul_left_eq_zero.1 (key u)
    intro f₀ r₀ hv1 hv2
    have hfq : f₀ (site (t + 1)) = r₀ (site (t + 1)) :=
      hv2 _ fun j hj => hne _ _ le_rfl (by omega) (by omega)
    have h := hg (update f₀ (site (t + 1)) ℓ)
      (update r₀ (site (t + 1)) ℓ ∘
        ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m₀ (t + 1 - m₀))) ?_ ?_
    rotate_left
    · intro i hi
      have haux : ∀ (f' : X → Λ), (∀ i, i ≤ t → f' (site i) ∉ insert ℓ F) → ∀ j, j ≤ t + 1 →
          update f' (site (t + 1)) ℓ (site j) ∉ F := by
        intro f' hf' j hj
        rcases Nat.lt_or_ge j (t + 1) with hlt | hge
        · rw [update_of_ne (hne _ _ hj le_rfl (by omega))]
          exact fun hmem => hf' j (by omega) (Finset.mem_insert_of_mem hmem)
        · obtain rfl : j = t + 1 := by omega
          rw [update_self]
          exact hℓ
      refine ⟨haux f₀ (fun i hi => (hv1 i hi).1) i hi, ?_⟩
      obtain ⟨j, hj, hj'⟩ := hσmem m₀ hm₀ i hi
      rw [comp_apply, hj']
      exact haux r₀ (fun i hi => (hv1 i hi).2) j hj
    · intro y hy
      rw [comp_apply, hσfix m₀ hm₀ y hy, update_of_ne (hy _ le_rfl), update_of_ne (hy _ le_rfl)]
      exact hv2 y fun j hj => hy j (by omega)
    rw [hsum] at h
    have h2 : ∀ j : Fin (t + 1),
        (update f₀ (site (t + 1)) ℓ
            (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site t)) =
          update f₀ (site (t + 1)) ℓ
            (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site (t + 1)))) =
        False := by
      intro j
      have hj : (j : ℕ) ≤ t := by omega
      rw [hρt j hj, hρq j hj, update_self, update_of_ne (hne _ _ (by omega) le_rfl (by omega))]
      exact eq_false fun hh => (hv1 j hj).1 (hh ▸ Finset.mem_insert_self _ _)
    have h1 : ∀ m : Fin (t + 2), m ≠ m₀ → ∀ u,
        entry (update f₀ (site (t + 1)) ℓ)
          ((update r₀ (site (t + 1)) ℓ ∘
            ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m₀ (t + 1 - m₀))) ∘
            ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m (t + 1 - m))⁻¹)
          (W u) = 0 := by
      intro m hm u
      refine entry_eq_zero_of_commute (hlocq u) ?_
      have hm' : (m : ℕ) ≤ t + 1 := by omega
      have hinv : (descProd (fun j => Equiv.swap (site j) (site (j + 1))) m (t + 1 - m))⁻¹
          (site (t + 1)) = site m := Equiv.Perm.inv_eq_iff_eq.2 (hσm m hm').symm
      obtain ⟨j, hj, hj'⟩ := hσmem m₀ hm₀ m hm'
      have hjt : j ≠ t + 1 := by
        rintro rfl
        exact hm (Fin.ext (hsite _ _ hm' hm₀
          (Equiv.injective _ (hj'.trans (hσm m₀ hm₀).symm))))
      rw [update_self, comp_apply, comp_apply, hinv, hj', update_of_ne (hne _ _ hj le_rfl hjt)]
      exact fun hh => (hv1 j (by omega)).2 (hh ▸ Finset.mem_insert_self _ _)
    have h0 : ∀ u,
        entry (update f₀ (site (t + 1)) ℓ)
          ((update r₀ (site (t + 1)) ℓ ∘
            ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m₀ (t + 1 - m₀))) ∘
            ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m₀ (t + 1 - m₀))⁻¹)
          (W u) = entry f₀ r₀ (W u) := by
      intro u
      have hcomp : (update r₀ (site (t + 1)) ℓ ∘
            ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m₀ (t + 1 - m₀))) ∘
            ⇑(descProd (fun j => Equiv.swap (site j) (site (j + 1))) m₀ (t + 1 - m₀))⁻¹ =
          update r₀ (site (t + 1)) ℓ := by
        funext y
        simp
      rw [hcomp, entry_update_update_of_commute (hlocq u) hfq]
    simp only [h2, if_false, neg_zero, mul_zero, Finset.sum_const_zero, add_zero] at h
    rw [Fintype.sum_eq_single m₀ fun m hm =>
      Finset.sum_eq_zero fun u _ => by rw [h1 m hm u, mul_zero, mul_zero]] at h
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h0 u, mul_assoc]
  -- the products of the second kind
  have hR : ∀ (j₀ : Fin (t + 1)) (v : ι), g (Sum.inr (j₀, v)) = 0 := by
    intro j₀
    have hj₀ : (j₀ : ℕ) ≤ t := by omega
    have key := hind (insert ℓ F) hF'
      (fun v => g (Sum.inr (j₀, v)) * (-lam) ^ (t - (j₀ : ℕ))) ?_
    · intro v
      exact (hunit'.pow _).mul_left_eq_zero.1 (key v)
    intro f₀ r₀ hv1 hv2
    have hfq : f₀ (site (t + 1)) = r₀ (site (t + 1)) :=
      hv2 _ fun j hj => hne _ _ le_rfl (by omega) (by omega)
    have hρinvfix : ∀ y, (∀ i, i ≤ t → y ≠ site i) →
        (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹ y = y :=
      fun y hy => Equiv.Perm.inv_eq_iff_eq.2 (hρfix j₀ hj₀ y hy).symm
    have hρinvmem : ∀ i, i ≤ t → ∃ j, j ≤ t ∧
        (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹ (site i) =
          site j := by
      intro i hi
      by_contra h
      have h' := hρinvfix _ fun j hj hh => h ⟨j, hj, hh⟩
      exact h ⟨i, hi, Equiv.injective _ h'⟩
    have h := hg
      (update (update
        (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
        (site j₀) ℓ) (site (t + 1)) ℓ)
      (update r₀ (site (t + 1)) (f₀ (site t))) ?_ ?_
    rotate_left
    · intro i hi
      refine ⟨?_, ?_⟩
      · rcases Nat.lt_or_ge i (t + 1) with hlt | hge
        · rw [update_of_ne (hne _ _ hi le_rfl (by omega))]
          by_cases hij : i = j₀
          · rw [hij, update_self]
            exact hℓ
          · rw [update_of_ne (hne _ _ hi (by omega) hij), comp_apply]
            obtain ⟨j, hj, hj'⟩ := hρinvmem i (by omega)
            rw [hj']
            exact fun hmem => (hv1 j hj).1 (Finset.mem_insert_of_mem hmem)
        · obtain rfl : i = t + 1 := by omega
          rw [update_self]
          exact hℓ
      · rcases Nat.lt_or_ge i (t + 1) with hlt | hge
        · rw [update_of_ne (hne _ _ hi le_rfl (by omega))]
          exact fun hmem => (hv1 i (by omega)).2 (Finset.mem_insert_of_mem hmem)
        · obtain rfl : i = t + 1 := by omega
          rw [update_self]
          exact fun hmem => (hv1 t le_rfl).1 (Finset.mem_insert_of_mem hmem)
    · intro y hy
      rw [update_of_ne (hy _ le_rfl), update_of_ne (hy _ (by omega)), comp_apply,
        hρinvfix y (fun i hi => hy i (by omega)), update_of_ne (hy _ le_rfl)]
      exact hv2 y fun j hj => hy j (by omega)
    rw [hsum] at h
    simp only [hL, zero_mul, Finset.sum_const_zero, zero_add] at h
    have h2 : ∀ j : Fin (t + 1), j ≠ j₀ →
        (update (update
            (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
            (site j₀) ℓ) (site (t + 1)) ℓ
            (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site t)) =
          update (update
            (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
            (site j₀) ℓ) (site (t + 1)) ℓ
            (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j (t - j) (site (t + 1)))) =
        False := by
      intro j hjj
      have hj : (j : ℕ) ≤ t := by omega
      rw [hρt j hj, hρq j hj, update_self, update_of_ne (hne _ _ (by omega) le_rfl (by omega)),
        update_of_ne (hne _ _ (by omega) (by omega) fun hh => hjj (Fin.ext hh)), comp_apply]
      obtain ⟨i, hi, hi'⟩ := hρinvmem j hj
      rw [hi']
      exact eq_false fun hh => (hv1 i hi).1 (hh ▸ Finset.mem_insert_self _ _)
    have h3 : update (update
            (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
            (site j₀) ℓ) (site (t + 1)) ℓ
            (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀) (site t)) =
          update (update
            (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
            (site j₀) ℓ) (site (t + 1)) ℓ
            (ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀)
              (site (t + 1))) := by
      rw [hρt j₀ hj₀, hρq j₀ hj₀, update_self,
        update_of_ne (hne _ _ (by omega) le_rfl (by omega)), update_self]
    have h4 : ∀ v, ∑ e, entry (update (update
          (update (update
            (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
            (site j₀) ℓ) (site (t + 1)) ℓ ∘
            ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀)))
          (site t) e) (site (t + 1)) e) (update r₀ (site (t + 1)) (f₀ (site t))) (W v) =
        entry f₀ r₀ (W v) := by
      intro v
      rw [Finset.sum_eq_single (f₀ (site t))]
      · have hupd : update (update
            (update (update
              (f₀ ∘ ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀))⁻¹)
              (site j₀) ℓ) (site (t + 1)) ℓ ∘
              ⇑(ascProd (fun j => Equiv.swap (site j) (site (j + 1))) j₀ (t - j₀)))
            (site t) (f₀ (site t))) (site (t + 1)) (f₀ (site t)) =
            update f₀ (site (t + 1)) (f₀ (site t)) := by
          funext y
          by_cases hyq : y = site (t + 1)
          · rw [hyq, update_self, update_self]
          · rw [update_of_ne hyq, update_of_ne hyq]
            by_cases hyt : y = site t
            · rw [hyt, update_self]
            · rw [update_of_ne hyt, comp_apply,
                update_of_ne fun hh => hyq (Equiv.injective _ (hh.trans (hρq j₀ hj₀).symm)),
                update_of_ne fun hh => hyt (Equiv.injective _ (hh.trans (hρt j₀ hj₀).symm)),
                comp_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rw [hupd, entry_update_update_of_commute (hlocq v) hfq]
      · intro e _ he
        refine entry_eq_zero_of_commute (hlocq v) ?_
        rw [update_self, update_self]
        exact he
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    rw [Fintype.sum_eq_single j₀ fun j hj =>
      Finset.sum_eq_zero fun v _ => by
        rw [if_neg (of_eq_false (h2 j hj)), neg_zero, mul_zero, mul_zero]] at h
    simp only [if_pos h3, h4] at h
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  -- conclusion
  rintro (⟨m, u⟩ | ⟨j, v⟩)
  · exact hL m u
  · exact hR j v

/-- The normal words of the model in the first `t` letters commute with the matrix units at
every site other than `site 0`, …, `site t`. -/
theorem commute_normalWord_unitOp (lam : k) :
    ∀ (t : ℕ) (i : NormalIndex t) (y : X), (∀ j, j ≤ t → y ≠ site j) → ∀ c d : Λ,
      Commute (normalWord (gOp (k := k) (Λ := Λ) site lam) (hOp site lam) (eOp site) t i)
        (unitOp k y c d)
  | 0, _, _, _, _, _ => Commute.one_left _
  | t + 1, Sum.inl (m, u), y, hy, c, d => by
    rw [normalWord_inl]
    refine (commute_normalWord_unitOp lam t u y (fun j hj => hy j (by omega)) c d).mul_left ?_
    refine (commute_descProd _ _ _ fun i hi₁ hi₂ => ?_).symm
    have hm := m.2
    exact (unitOp_commute_permOp c d (Equiv.swap_apply_of_ne_of_ne (hy i (by omega))
      (hy (i + 1) (by omega)))).smul_right lam
  | t + 1, Sum.inr (j, v), y, hy, c, d => by
    rw [normalWord_inr]
    refine Commute.mul_left (Commute.mul_left ?_ ?_)
      (commute_normalWord_unitOp lam t v y (fun j hj => hy j (by omega)) c d)
    · refine (commute_ascProd _ _ _ fun i hi₁ hi₂ => ?_).symm
      have hj := j.2
      exact (unitOp_commute_permOp c d (Equiv.swap_apply_of_ne_of_ne (hy i (by omega))
        (hy (i + 1) (by omega)))).smul_right (-lam)
    · exact (Commute.neg_right (unitOp_commute_capOp (k := k) c d (hy t (by omega))
        (hy (t + 1) le_rfl))).symm

/-- The normal words of the model in the first `t` letters are independent on the entries that
avoid a set of labels leaving `t + 1` labels free. -/
theorem entryIndep_normalWord {lam : k} (hlam : lam * lam = -1) :
    ∀ t, (∀ i j, i ≤ t → j ≤ t → site i = site j → i = j) →
      ∀ F : Finset Λ, t + 1 + F.card ≤ Fintype.card Λ →
        EntryIndep site t F
          (normalWord (gOp (k := k) (Λ := Λ) site lam) (hOp site lam) (eOp site) t)
  | 0 => by
    intro _ F hF g hg i
    obtain ⟨c, hc⟩ : ∃ c, c ∉ F := by
      by_contra h
      have hcard : F.card = Fintype.card Λ := by
        rw [Finset.eq_univ_iff_forall.2 fun c => by_contra fun hc => h ⟨c, hc⟩, Finset.card_univ]
      omega
    have h := hg (fun _ => c) (fun _ => c) (fun _ _ => ⟨hc, hc⟩) (fun _ _ => rfl)
    rw [Finset.sum_eq_single i (fun j _ hj => absurd rfl hj)
      (fun h => absurd (Finset.mem_univ _) h), normalWord_zero, entry_one_self, mul_one] at h
    exact h
  | t + 1 => by
    intro hsite F hF g hg
    have ih := entryIndep_normalWord hlam t fun i j hi hj => hsite i j (by omega) (by omega)
    refine EntryIndep.step site hsite hlam (commute_normalWord_unitOp site lam t) ih F
      (by omega) g fun f r h1 h2 => ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hg f r h1 h2)
    rcases i with ⟨m, u⟩ | ⟨j, v⟩ <;> rfl

/-- In the model at the Brauer point the normal words in the first `t` letters are linearly
independent as soon as there are at least `t + 1` labels: the operators of the Brauer diagrams
on `t + 1` strings are independent on a tensor power of a module of rank at least `t + 1`. -/
theorem linearIndependent_normalWord {lam : k} (hlam : lam * lam = -1) {t : ℕ}
    (hsite : ∀ i j, i ≤ t → j ≤ t → site i = site j → i = j)
    (hcard : t + 1 ≤ Fintype.card Λ) :
    LinearIndependent k
      (normalWord (gOp (k := k) (Λ := Λ) site lam) (hOp site lam) (eOp site) t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine entryIndep_normalWord site hlam t hsite ∅ (by simpa using hcard) g fun f r _ _ => ?_
  have h := congrArg (entry f r) hg
  rw [map_sum, map_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

end Independence

end Brauer

end BMWAlgebraB
