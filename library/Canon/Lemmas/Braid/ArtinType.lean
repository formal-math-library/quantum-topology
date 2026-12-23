import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.Dehornoy.Comparison
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI

/-!
# Artin type representations of the braid groups

Let `h` be an element of a group `H`, and write `x_j(g)` for the element `g` of the copy of index
`j` in the free product of `n` copies of `H`. The braid group on `n` strands acts on this free
product: the generator `σ i` maps `x_i(g)` to `x_i(h) x_{i+1}(g) x_i(h)⁻¹` and `x_{i+1}(g)` to
`x_i(g)`, and fixes the other copies.

The action is faithful if `h ≠ 1`. By Dehornoy's Property C it is enough to see that the braid of
a `σ_i`-positive word does not fix `x_i(h)`, and this follows from the first letters of the reduced
words. Two cases are Wada's series `x_i ↦ x_i ^ k * x_{i+1} * x_i ^ (-k)` on the free group and
Artin's representation modulo the `m`-th powers of the free generators.

## Main definitions

* `Monoid.CoprodI.copy`: the copy of an index in the free product.
* `Monoid.CoprodI.twist`: the twist of two copies of `H`.
* `Monoid.CoprodI.headIdx`: the copy of the first letter of an element.
* `Braid.BraidGroup.artinType`: the action of the braid group.

## Main results

* `Braid.BraidGroup.artinType_injective`: the action is faithful if `h ≠ 1`.
* `Braid.BraidGroup.exists_artinPower`: Wada's series on the free group.
* `Braid.BraidGroup.exists_artinQuotient`: the action modulo the `m`-th powers.
-/

variable {H : Type*} [Group H] {h : H}

namespace Monoid.CoprodI

variable {α : Type*}

/-- The copy of index `a` of a group in the free product of copies of this group. -/
abbrev copy (a : α) : H →* CoprodI fun _ : α => H := of (M := fun _ => H) (i := a)

variable [DecidableEq α]

/-- The twist of two copies of a group in the free product of its copies: it maps the element `g`
of the copy `a` to the conjugate by `h` of the element `g` of the copy `b`, where `h` is taken in
the copy `a`, and the element `g` of the copy `b` to the element `g` of the copy `a`. -/
def twist (h : H) (a b : α) : CoprodI (fun _ : α => H) →* CoprodI (fun _ : α => H) :=
  lift fun j =>
    if j = a then (MulAut.conj (copy a h)).toMonoidHom.comp (copy b)
    else if j = b then copy a else copy j

variable {a b c : α}

/-- The twist on the first copy. -/
@[simp]
theorem twist_left (g : H) : twist h a b (copy a g) = copy a h * copy b g * (copy a h)⁻¹ := by
  simp [twist]

/-- The twist on the second copy. -/
theorem twist_right (hab : a ≠ b) (g : H) : twist h a b (copy b g) = copy a g := by
  simp [twist, hab.symm]

/-- The twist on the other copies. -/
theorem twist_of_ne (hca : c ≠ a) (hcb : c ≠ b) (g : H) : twist h a b (copy c g) = copy c g := by
  simp [twist, hca, hcb]

/-- The twist of the reversed pair by the inverse undoes the twist. -/
theorem twist_twist (hab : a ≠ b) (x : CoprodI fun _ : α => H) :
    twist h a b (twist h⁻¹ b a x) = x := by
  refine DFunLike.congr_fun (ext_hom ((twist h a b).comp (twist h⁻¹ b a)) (MonoidHom.id _)
    fun c => MonoidHom.ext fun g => ?_) x
  rcases eq_or_ne c a with rfl | hca
  · simp [twist_right hab, twist_right hab.symm]
  rcases eq_or_ne c b with rfl | hcb
  · simp [twist_right hab, mul_assoc]
  · simp [twist_of_ne hca hcb, twist_of_ne hcb hca]

/-- The twists of disjoint pairs commute. -/
theorem twist_comm {d : α} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (x : CoprodI fun _ : α => H) :
    twist h a b (twist h c d x) = twist h c d (twist h a b x) := by
  refine DFunLike.congr_fun (ext_hom ((twist h a b).comp (twist h c d))
    ((twist h c d).comp (twist h a b)) fun e => MonoidHom.ext fun g => ?_) x
  rcases eq_or_ne e a with rfl | hea
  · simp [twist_of_ne hac had, twist_of_ne hbc hbd]
  rcases eq_or_ne e b with rfl | heb
  · simp [twist_right hab, twist_of_ne hac had, twist_of_ne hbc hbd]
  rcases eq_or_ne e c with rfl | hec
  · simp [twist_of_ne hac.symm hbc.symm, twist_of_ne had.symm hbd.symm]
  rcases eq_or_ne e d with rfl | hed
  · simp [twist_right hcd, twist_of_ne hac.symm hbc.symm, twist_of_ne had.symm hbd.symm]
  · simp [twist_of_ne hea heb, twist_of_ne hec hed]

/-- The braid relation between the twists of neighbouring pairs. -/
theorem twist_braid (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : CoprodI fun _ : α => H) :
    twist h a b (twist h b c (twist h a b x)) = twist h b c (twist h a b (twist h b c x)) := by
  refine DFunLike.congr_fun (ext_hom ((twist h a b).comp ((twist h b c).comp (twist h a b)))
    ((twist h b c).comp ((twist h a b).comp (twist h b c))) fun e => MonoidHom.ext fun g => ?_) x
  rcases eq_or_ne e a with rfl | hea
  · simp [twist_right hab, twist_of_ne hab hac, twist_of_ne hac.symm hbc.symm, mul_assoc]
  rcases eq_or_ne e b with rfl | heb
  · simp [twist_right hab, twist_right hbc, twist_of_ne hab hac, twist_of_ne hac.symm hbc.symm]
  rcases eq_or_ne e c with rfl | hec
  · simp [twist_right hab, twist_right hbc, twist_of_ne hab hac, twist_of_ne hac.symm hbc.symm]
  · simp [twist_of_ne hea heb, twist_of_ne heb hec]

variable [DecidableEq H]

/-- The index of the first letter of the reduced word of an element of the free product. -/
def headIdx (x : CoprodI fun _ : α => H) : Option α :=
  (x • (Word.empty : Word fun _ : α => H)).fstIdx

/-- The trivial element has no first letter. -/
@[simp]
theorem headIdx_one : headIdx (1 : CoprodI fun _ : α => H) = none := by
  simp [headIdx, Word.fstIdx]

/-- A letter in front of a reduced word that starts in another copy is the new first letter. -/
theorem headIdx_of_mul {g : H} (hg : g ≠ 1) {x : CoprodI fun _ : α => H}
    (hx : headIdx x ≠ some a) : headIdx (copy a g * x) = some a := by
  rw [headIdx, mul_smul, ← Word.cons_eq_smul (h1 := hx) (h2 := hg)]
  exact Word.fstIdx_cons ..

/-- Induction on the reduced word. -/
theorem headIdx_induction {motive : CoprodI (fun _ : α => H) → Prop} (one : motive 1)
    (mul : ∀ a g x, g ≠ 1 → headIdx x ≠ some a → motive x → motive (copy a g * x))
    (x : CoprodI fun _ : α => H) : motive x := by
  obtain ⟨w, rfl⟩ := (Word.equiv (M := fun _ : α => H)).symm.surjective x
  change motive w.prod
  induction w using Word.consRecOn with
  | empty => exact one
  | cons i g w h1 h2 ih =>
    rw [Word.prod_cons]
    exact mul i g _ h2 (fun h => h1 ((congrArg Word.fstIdx
      (Word.equiv.apply_symm_apply w)).symm.trans h)) ih

/-- Only the trivial element has no first letter. -/
theorem eq_one_of_headIdx {x : CoprodI fun _ : α => H} (hx : headIdx x = none) : x = 1 := by
  induction x using headIdx_induction with
  | one => rfl
  | mul i g x hg h _ => simp [headIdx_of_mul hg h] at hx

/-- **The first letter after a twist.** If `h ≠ 1`, then a twist keeps the first letters of the
other copies, and the elements that start in the copy `a` are those whose image starts with `h` in
the copy `a` and goes on in the copy `b`. -/
theorem headIdx_twist (hab : a ≠ b) (hh : h ≠ 1) (x : CoprodI fun _ : α => H) :
    (∀ c, c ≠ a → c ≠ b → (headIdx (twist h a b x) = some c ↔ headIdx x = some c)) ∧
      (headIdx (copy a h⁻¹ * twist h a b x) = some b ↔ headIdx x = some a) := by
  have hh' : h⁻¹ ≠ 1 := inv_ne_one.2 hh
  induction x using headIdx_induction with
  | one =>
    refine ⟨by simp, ?_⟩
    rw [map_one, headIdx_of_mul hh' (by simp)]
    simp [hab]
  | mul i g x hg hx ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [headIdx_of_mul hg hx]
    rcases eq_or_ne i a with rfl | hia
    · have h1 := headIdx_of_mul hg fun h => hx (ih2.1 h)
      have h2 : twist h i b (copy i g * x) =
          copy i h * (copy b g * (copy i h⁻¹ * twist h i b x)) := by
        simp [mul_assoc]
      refine ⟨fun c hc _ => ?_, ?_⟩
      · rw [h2, headIdx_of_mul hh (by rw [h1]; simp [hab.symm])]
      · rw [h2, map_inv, inv_mul_cancel_left, ← map_inv, h1]
        simp
    rcases eq_or_ne i b with rfl | hib
    · rw [map_mul, twist_right hab]
      have h1 : (headIdx (copy a g * twist h a i x) = some a ∨
          headIdx (copy a g * twist h a i x) = some i) ∧
          headIdx (copy a h⁻¹ * (copy a g * twist h a i x)) ≠ some i := by
        by_cases hxa : headIdx x = some a
        · have h2 := ih2.2 hxa
          have h3 : twist h a i x = copy a h * (copy a h⁻¹ * twist h a i x) := by simp
          have h4 : headIdx (copy a h⁻¹ * twist h a i x) ≠ some a := by rw [h2]; simp [hab.symm]
          rw [h3, ← mul_assoc (copy a g), ← mul_assoc (copy a h⁻¹), ← map_mul, ← map_mul]
          refine ⟨?_, ?_⟩
          · by_cases hgh : g * h = 1
            · rw [hgh, map_one, one_mul]
              exact Or.inr h2
            · exact Or.inl (headIdx_of_mul hgh h4)
          · rw [headIdx_of_mul (fun h5 => hg (mul_eq_right.1 (inv_mul_eq_one.1 h5).symm)) h4]
            simp [hab]
        · have h2 : headIdx (twist h a i x) ≠ some a ∧ headIdx (twist h a i x) ≠ some i := by
            rcases hc : headIdx x with _ | c
            · simp [eq_one_of_headIdx hc]
            · have hca : c ≠ a := fun h => hxa (h ▸ hc)
              have hci : c ≠ i := fun h => hx (h ▸ hc)
              rw [(ih1 c hca hci).2 hc]
              simp [hca, hci]
          refine ⟨Or.inl (headIdx_of_mul hg h2.1), ?_⟩
          rw [← mul_assoc, ← map_mul]
          by_cases hgh : h⁻¹ * g = 1
          · rw [hgh, map_one, one_mul]
            exact h2.2
          · rw [headIdx_of_mul hgh h2.1]
            simp [hab]
      refine ⟨fun c hca hci => ?_, ?_⟩
      · rcases h1.1 with h2 | h2 <;> simp [h2, hca.symm, hci.symm]
      · exact iff_of_false h1.2 (by simp [hab.symm])
    · rw [map_mul, twist_of_ne hia hib]
      have h1 := headIdx_of_mul hg fun h => hx ((ih1 i hia hib).1 h)
      refine ⟨fun c _ _ => by rw [h1], ?_⟩
      rw [headIdx_of_mul hh' (by simp [h1, hia])]
      simp [hab, hia]

/-- A twist keeps a first letter in the copy `a`, and its image is not a letter of this copy. -/
theorem headIdx_twist_left (hab : a ≠ b) (hh : h ≠ 1) {x : CoprodI fun _ : α => H}
    (hx : headIdx x = some a) :
    headIdx (twist h a b x) = some a ∧ ∀ g, twist h a b x ≠ copy a g := by
  have h1 := (headIdx_twist hab hh x).2.2 hx
  refine ⟨?_, fun g hg => ?_⟩
  · have h2 := headIdx_of_mul hh (a := a) (x := copy a h⁻¹ * twist h a b x)
      (by rw [h1]; simp [hab.symm])
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h2
  · rw [hg, ← map_mul] at h1
    by_cases h2 : h⁻¹ * g = 1
    · simp [h2] at h1
    · rw [← mul_one (copy a _), headIdx_of_mul h2 (by simp)] at h1
      exact hab (Option.some_injective _ h1)

end Monoid.CoprodI

namespace Braid.BraidGroup

open Monoid Monoid.CoprodI

variable {n : ℕ}

/-- The Artin type representation: the braid group on `n` strands acts on the free product of `n`
copies of `H`, the generator `σ i` by the twist of the copies `i` and `i + 1`. -/
def artinType (n : ℕ) (h : H) : BraidGroup n →* MulAut (CoprodI fun _ : Fin n => H) :=
  lift (fun i => MonoidHom.toMulEquiv (twist h ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
      (twist h⁻¹ ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
      (MonoidHom.ext fun x => by simpa using twist_twist (h := h⁻¹) (by simp [Fin.ext_iff]) x)
      (MonoidHom.ext fun x => by simpa using twist_twist (h := h) (by simp [Fin.ext_iff]) x))
    (fun i j hij => MulEquiv.ext fun x => by
      exact twist_comm (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) x)
    (fun i j hij => MulEquiv.ext fun x => by
      have hb : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
      simp only [MulAut.mul_apply, MonoidHom.toMulEquiv_apply, hb]
      exact twist_braid (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) x)

/-- A generator acts by the twist of its two copies. -/
theorem artinType_σ (i : Fin (n - 1)) (x : CoprodI fun _ : Fin n => H) :
    artinType n h (σ i) x = twist h ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ x := by
  simp [artinType]

/-- The inverse of a generator acts by the twist of the reversed pair. -/
theorem artinType_σ_inv (i : Fin (n - 1)) (x : CoprodI fun _ : Fin n => H) :
    artinType n h (σ i)⁻¹ x = twist h⁻¹ ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ x := by
  rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, artinType_σ,
    twist_twist (by simp [Fin.ext_iff])]

/-- Under the braid of a `σ_i`-positive word a letter of the copy `i` keeps its first letter in
this copy and does not stay a single letter. -/
theorem artinType_of_pos [DecidableEq H] (hh : h ≠ 1) {i : Fin (n - 1)}
    {w : List (Fin (n - 1) × Bool)} (hge : ∀ l ∈ w, i ≤ l.1) (hneg : (i, false) ∉ w) {g : H}
    (hg : g ≠ 1) :
    headIdx (artinType n h (mk n (FreeGroup.mk w)) (copy ⟨i.val, by omega⟩ g)) =
        some ⟨i.val, by omega⟩ ∧
      ((i, true) ∈ w → ∀ g', artinType n h (mk n (FreeGroup.mk w)) (copy ⟨i.val, by omega⟩ g) ≠
        copy ⟨i.val, by omega⟩ g') := by
  induction w with
  | nil =>
    refine ⟨?_, by simp⟩
    rw [← FreeGroup.one_eq_mk, map_one, map_one, MulAut.one_apply, ← mul_one (copy _ g)]
    exact headIdx_of_mul hg (by simp)
  | cons l w ih =>
    obtain ⟨j, e⟩ := l
    obtain ⟨ih1, ih2⟩ := ih (fun l hl => hge l (List.mem_cons_of_mem _ hl))
      fun hl => hneg (List.mem_cons_of_mem _ hl)
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, MulAut.mul_apply]
    generalize artinType n h (mk n (FreeGroup.mk w)) (copy ⟨i.val, by omega⟩ g) = y at ih1 ih2 ⊢
    rcases eq_or_ne i j with rfl | hij
    · cases e
      · exact absurd List.mem_cons_self hneg
      rw [show mk n (FreeGroup.mk [(i, true)]) = σ i from rfl, artinType_σ]
      exact (headIdx_twist_left (by simp [Fin.ext_iff]) hh ih1).imp_right fun h1 _ => h1
    · have hlt : i.val < j.val := lt_of_le_of_ne (hge _ List.mem_cons_self) (Fin.val_ne_of_ne hij)
      have h1 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by simp [Fin.ext_iff]; omega
      have h2 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have key : headIdx (artinType n h (mk n (FreeGroup.mk [(j, e)])) y) =
          some ⟨i.val, by omega⟩ ∧ ∀ g', artinType n h (mk n (FreeGroup.mk [(j, e)]))
            (copy ⟨i.val, by omega⟩ g') = copy ⟨i.val, by omega⟩ g' := by
        cases e
        · rw [show mk n (FreeGroup.mk [(j, false)]) = (σ j)⁻¹ from rfl]
          simp only [artinType_σ_inv]
          exact ⟨((headIdx_twist (by simp [Fin.ext_iff]) (inv_ne_one.2 hh) y).1 _ h2 h1).2 ih1,
            fun g' => twist_of_ne h2 h1 g'⟩
        · rw [show mk n (FreeGroup.mk [(j, true)]) = σ j from rfl]
          simp only [artinType_σ]
          exact ⟨((headIdx_twist (by simp [Fin.ext_iff]) hh y).1 _ h1 h2).2 ih1,
            fun g' => twist_of_ne h1 h2 g'⟩
      refine ⟨key.1, fun hi g' hg' => ih2 ?_ g' ((MulEquiv.injective _) (hg'.trans
        (key.2 g').symm))⟩
      simpa [hij] using hi

/-- For `h ≠ 1` a braid that fixes the element `h` of every copy is trivial. -/
theorem eq_one_of_artinType_fixed (hh : h ≠ 1) {β : BraidGroup n}
    (hβ : ∀ j, artinType n h β (copy j h) = copy j h) : β = 1 := by
  classical
  rcases eq_one_or_exists_pos β with h1 | ⟨i, w, h1, h2, h3, rfl⟩ | ⟨i, w, h1, h2, h3, h4⟩
  · exact h1
  · exact absurd (hβ _) ((artinType_of_pos hh h3 h2 hh).2 h1 h)
  · refine absurd ?_ ((artinType_of_pos hh h3 h2 hh).2 h1 h)
    rw [h4, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hβ]

/-- **Artin type representations are faithful** if `h ≠ 1`. -/
theorem artinType_injective (n : ℕ) (hh : h ≠ 1) : Function.Injective (artinType n h) :=
  (injective_iff_map_eq_one _).2 fun _ hβ =>
    eq_one_of_artinType_fixed hh fun _ => by rw [hβ, MulAut.one_apply]

/-- **Wada's series.** For `k ≠ 0` the braid group acts faithfully on the free group such that `σ i`
maps `x_i` to `x_i ^ k * x_{i+1} * x_i ^ (-k)` and `x_{i+1}` to `x_i`, and fixes the other free
generators. -/
theorem exists_artinPower (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    ∃ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)), Function.Injective ρ ∧
      ∀ i : Fin (n - 1),
        ρ (σ i) (.of ⟨i.val, by omega⟩) =
          .of ⟨i.val, by omega⟩ ^ k * .of ⟨i.val + 1, by omega⟩ * .of ⟨i.val, by omega⟩ ^ (-k) ∧
        ρ (σ i) (.of ⟨i.val + 1, by omega⟩) = .of ⟨i.val, by omega⟩ ∧
        ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val + 1 → ρ (σ i) (.of j) = .of j := by
  have hk' : (FreeGroup.of () ^ k : FreeGroup Unit) ≠ 1 := fun h =>
    hk (FreeGroup.freeGroupUnitEquivInt.symm.injective (h.trans (zpow_zero _).symm))
  let e : FreeGroup (Fin n) ≃* CoprodI fun _ : Fin n => FreeGroup Unit := freeGroupEquivCoprodI
  have he (j : Fin n) : e (.of j) = copy j (.of ()) := by
    simp [e, freeGroupEquivCoprodI]
  refine ⟨(MulAut.congr e.symm).toMonoidHom.comp (artinType n (FreeGroup.of () ^ k)),
    (MulAut.congr e.symm).injective.comp (artinType_injective n hk'), fun i => ?_⟩
  have key (x : FreeGroup (Fin n)) : (MulAut.congr e.symm).toMonoidHom.comp
      (artinType n (FreeGroup.of () ^ k)) (σ i) x = e.symm (twist (FreeGroup.of () ^ k)
        ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (e x)) := by
    rw [← artinType_σ]
    rfl
  simp only [key, MulEquiv.symm_apply_eq, he, map_mul, map_zpow]
  refine ⟨by simp, twist_right (by simp [Fin.ext_iff]) _, fun j h1 h2 =>
    twist_of_ne (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2) _⟩

/-- The map of the free group to the free product that sends every free generator to the element
`h` of its copy carries Artin's representation to the Artin type representation. -/
theorem lift_artinRepresentation (β : BraidGroup n) (y : FreeGroup (Fin n)) :
    FreeGroup.lift (fun j => copy j h) (artinRepresentation n β y) =
      artinType n h β (FreeGroup.lift (fun j => copy j h) y) := by
  obtain ⟨w, rfl⟩ := mk_surjective n β
  induction w using FreeGroup.induction_on generalizing y with
  | C1 => simp
  | of i =>
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [mk_of, artinType_σ, artinRepresentation, lift_σ, FreeGroup.artinEquiv_apply]
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift fun j => copy j h).comp (FreeGroup.artinHom _ _))
      ((twist h _ _).comp (FreeGroup.lift fun j => copy j h)) fun j => ?_) y
    rcases eq_or_ne j ⟨i.val, by omega⟩ with rfl | h1
    · simp [FreeGroup.artinHom_of_left]
    rcases eq_or_ne j ⟨i.val + 1, by omega⟩ with rfl | h2
    · simp [FreeGroup.artinHom_of_right hne, twist_right hne]
    · simp [FreeGroup.artinHom_of_ne h1 h2, twist_of_ne h1 h2]
  | inv_of i ih =>
    rw [map_inv, map_inv, map_inv, MulAut.inv_apply, MulAut.inv_apply, eq_comm,
      MulEquiv.symm_apply_eq, ← ih, MulEquiv.apply_symm_apply]
  | mul v w hv hw => simp [map_mul, hv, hw]

/-- Artin's representation maps the normal closure of the `m`-th powers of the free generators
onto itself. -/
theorem map_normalClosure_pow (β : BraidGroup n) (m : ℕ) :
    (Subgroup.normalClosure (Set.range fun j : Fin n => FreeGroup.of j ^ m)).map
        (artinRepresentation n β).toMonoidHom =
      Subgroup.normalClosure (Set.range fun j : Fin n => FreeGroup.of j ^ m) := by
  have hβ : β ∈ Subgroup.closure (Set.range σ) := by rw [closure_range_σ]; trivial
  induction hβ using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hσ : (artinRepresentation n (σ i)).toMonoidHom =
        FreeGroup.artinHom ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
      ext
      simp [artinRepresentation]
    rw [Subgroup.map_normalClosure _ _ (MulEquiv.surjective _), hσ]
    generalize (⟨i.val, by omega⟩ : Fin n) = a, (⟨i.val + 1, by omega⟩ : Fin n) = b at hne
    have h1 (j : Fin n) := Subgroup.subset_normalClosure
      (Set.mem_range_self (f := fun j : Fin n => FreeGroup.of j ^ m) j)
    have h2 (j : Fin n) := Subgroup.subset_normalClosure (Set.mem_image_of_mem
      (FreeGroup.artinHom a b) (Set.mem_range_self (f := fun j : Fin n => FreeGroup.of j ^ m) j))
    simp only [map_pow, SetLike.mem_coe] at h1 h2
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [map_pow, SetLike.mem_coe]
      rcases eq_or_ne j a with rfl | hja
      · rw [FreeGroup.artinHom_of_left, conj_pow]
        exact Subgroup.normalClosure_normal.conj_mem _ (h1 b) _
      rcases eq_or_ne j b with rfl | hjb
      · exact FreeGroup.artinHom_of_right hne ▸ h1 a
      · exact (FreeGroup.artinHom_of_ne hja hjb).symm ▸ h1 j
    · rintro _ ⟨j, rfl⟩
      change FreeGroup.of j ^ m ∈ Subgroup.normalClosure _
      rcases eq_or_ne j a with rfl | hja
      · exact FreeGroup.artinHom_of_right hne ▸ h2 b
      rcases eq_or_ne j b with rfl | hjb
      · have h3 := Subgroup.normalClosure_normal.conj_mem _ (h2 a) (FreeGroup.of a)⁻¹
        rw [FreeGroup.artinHom_of_left, conj_pow] at h3
        simpa only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one] using h3
      · exact FreeGroup.artinHom_of_ne hja hjb ▸ h2 j
  | one =>
    rw [map_one]
    exact Subgroup.map_id _
  | mul β γ _ _ hβ hγ =>
    conv_rhs => rw [← hβ, ← hγ, Subgroup.map_map]
    rw [map_mul]
    rfl
  | inv β _ hβ =>
    conv_lhs => rw [← hβ, Subgroup.map_map, map_inv]
    convert Subgroup.map_id _
    ext x
    simp

/-- **The action modulo powers.** For `m ≠ 1` Artin's representation induces a faithful action on
the quotient of the free group by the normal closure of the `m`-th powers of the free generators. -/
theorem exists_artinQuotient (n : ℕ) {m : ℕ} (hm : m ≠ 1) :
    ∃ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n) ⧸
        Subgroup.normalClosure (Set.range fun j : Fin n => FreeGroup.of j ^ m)),
      Function.Injective ρ ∧ ∀ β (x : FreeGroup (Fin n)), ρ β x = artinRepresentation n β x := by
  refine ⟨{ toFun β := QuotientGroup.congr _ _ (artinRepresentation n β) (map_normalClosure_pow β m)
            map_one' := ?_
            map_mul' β γ := ?_ }, ?_, fun β x => rfl⟩
  · refine MulEquiv.ext fun x => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    simp
  · refine MulEquiv.ext fun x => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [map_mul]
    rfl
  · refine (injective_iff_map_eq_one _).2 fun β hβ => eq_one_of_artinType_fixed
      (h := Multiplicative.ofAdd (1 : ZMod m)) (fun h => hm (ZMod.one_eq_zero_iff.1 h)) fun j => ?_
    set t := Multiplicative.ofAdd (1 : ZMod m)
    have h1 := QuotientGroup.eq.1 (DFunLike.congr_fun hβ (QuotientGroup.mk (FreeGroup.of j))).symm
    have h2 : FreeGroup.lift (fun j => copy j t)
        ((FreeGroup.of j)⁻¹ * artinRepresentation n β (FreeGroup.of j)) = 1 :=
      Subgroup.normalClosure_le_normal (N := MonoidHom.ker _) (by
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of, ← map_pow,
          ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]) h1
    rw [map_mul, map_inv, inv_mul_eq_one, lift_artinRepresentation] at h2
    simpa using h2.symm

end Braid.BraidGroup
