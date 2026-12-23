import Canon.BorderedFloer.StrandsAlgebra
import Canon.Lemmas.BorderedFloer.ChordAlgebra.MovingStrands
import Canon.Lemmas.BorderedFloer.StrandsDifferential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PEquiv

/-!
# Tests for the strands algebra
-/

namespace BorderedFloer.StrandsAlgebraTest

open BorderedFloer Strand StrandsAlgebra Finset

/-- A diagram from its table of values. -/
def diagram {n : ℕ} (f : Fin n → Option (Fin n))
    (h : (∀ i j, f i = some j → i ≤ j) ∧ ∀ i i' j, f i = some j → f i' = some j → i = i') :
    Strand n :=
  ⟨f, h⟩

/-- The source's example of a diagram with two inversions. -/
theorem inv_example :
    (diagram ![some 4, some 2, none, some 3, none] (by decide) : Strand 5).inv = 2 := by
  decide

/-- The example goes from the first, second and fourth points to the third, fourth and fifth. -/
theorem ends_example :
    (diagram ![some 4, some 2, none, some 3, none] (by decide) : Strand 5).source = {0, 1, 3} ∧
      (diagram ![some 4, some 2, none, some 3, none] (by decide) : Strand 5).target =
        {2, 3, 4} := by
  decide

/-- There are five diagrams on two points and fifteen on three. -/
theorem card_small : Fintype.card (Strand 2) = 5 ∧ Fintype.card (Strand 3) = 15 := by
  decide +kernel

/-- On two points a strand may go from the first to the second, but none goes back, and the two
points are never joined to one. -/
theorem up_not_down :
    (∃ f : Strand 2, f.source = {0} ∧ f.target = {1}) ∧
      (¬ ∃ f : Strand 2, f.source = {1} ∧ f.target = {0}) ∧
      ¬ ∃ f : Strand 2, f.source = {0, 1} ∧ f.target = {1} := by
  decide

/-- No strand goes down and two strands never end at one point. -/
theorem not_down_not_join {n : ℕ} (f : Strand n) (i i' j : Fin n) :
    (f.1 i = some j → i ≤ j) ∧ (f.1 i = some j → f.1 i' = some j → i = i') :=
  ⟨f.le, f.inj⟩

/-- The diagrams are Mathlib's partial equivalences of the points that move no point down, and their
composites are Mathlib's. -/
theorem exists_equiv_pequiv (n : ℕ) :
    ∃ e : Strand n ≃ {f : Fin n ≃. Fin n // ∀ i j, f i = some j → i ≤ j},
      (∀ f i, (e f).1 i = f.1 i) ∧ ∀ f g, (e (f.comp g)).1 = (e f).1.trans (e g).1 := by
  classical
  refine ⟨{
    toFun f := ⟨⟨f.1, fun j => if h : ∃ i, f.1 i = some j then some h.choose else none,
      fun i j => ?_⟩, f.2.1⟩
    invFun f := ⟨f.1, f.2, fun i i' j h h' => f.1.inj h h'⟩
    left_inv _ := rfl
    right_inv _ := Subtype.ext (PEquiv.ext fun _ => rfl) },
    fun _ _ => rfl, fun _ _ => PEquiv.ext fun _ => rfl⟩
  by_cases h : ∃ i, f.1 i = some j
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, f.inj h.choose_spec⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun e => (h ⟨i, e⟩).elim⟩

/-- The product of two diagrams is the composite when the inversions add, otherwise zero. -/
theorem single_mul_single {n : ℕ} (f g : Strand n) :
    single f * single g =
      if f.target = g.source ∧ (f.comp g).inv = f.inv + g.inv then single (f.comp g) else 0 := by
  ext h
  rw [mul_apply, Finset.sum_eq_single f, Finset.sum_eq_single g]
  · by_cases hc : f.target = g.source ∧ (f.comp g).inv = f.inv + g.inv
    · have hc' : Composable f g := hc
      simp [single, hc, hc', eq_comm]
    · have hc' : ¬ Composable f g := hc
      simp [hc, hc']
  · intro g' _ hg
    simp [single, hg]
  · simp
  · intro f' _ hf
    refine Finset.sum_eq_zero fun g' _ => ?_
    simp [single, hf]
  · simp

/-- Two strands that would cross twice multiply to zero. -/
theorem double_crossing :
    single (diagram ![some 2, some 1, none, none] (by decide) : Strand 4) *
      single (diagram ![none, some 3, some 2, none] (by decide)) = 0 := by
  rw [single_mul_single, if_neg]
  decide

/-- A composite of strands without a second crossing. -/
theorem product_example :
    single (diagram ![some 1, none, none] (by decide) : Strand 3) *
      single (diagram ![none, some 2, none] (by decide)) =
        single (diagram ![some 2, none, none] (by decide)) := by
  rw [single_mul_single, if_pos (by decide)]
  exact congrArg single (by decide)

/-- The diagram of `inv_example` is a product of two diagrams with one inversion each. -/
theorem factorisation_example :
    single (diagram ![some 2, some 1, none, some 3, none] (by decide) : Strand 5) *
      single (diagram ![none, some 2, some 4, some 3, none] (by decide)) =
        single (diagram ![some 4, some 2, none, some 3, none] (by decide)) := by
  rw [single_mul_single, if_pos (by decide)]
  exact congrArg single (by decide)

/-- The two diagrams of `product_example` do not multiply the other way. -/
theorem product_order :
    single (diagram ![none, some 2, none] (by decide) : Strand 3) *
      single (diagram ![some 1, none, none] (by decide)) = 0 := by
  rw [single_mul_single, if_neg]
  decide

/-- One is not zero. -/
theorem one_ne_zero' (n : ℕ) : (1 : StrandsAlgebra n) ≠ 0 := fun h => by
  have := congrArg (fun a : StrandsAlgebra n => a (idStrand ∅)) h
  simp [one_apply, idStrand_isHorizontal] at this

/-- The differential of a diagram, evaluated at another. -/
theorem differential_single {n : ℕ} (f g : Strand n) :
    differential (single f) g = ((inversions f.value).filter fun σ =>
      (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = g.1 ∧ g.inv + 1 = f.inv).card := by
  rw [differential_apply, Finset.sum_eq_single f]
  · simp [single, Finset.sum_boole]
  · intro f' _ hf
    simp [single, hf]
  · simp

/-- Smoothing the one crossing of two strands. -/
theorem differential_crossing :
    differential (single (diagram ![some 2, some 1, none] (by decide) : Strand 3))
        (diagram ![some 1, some 2, none] (by decide)) = 1 ∧
      differential (single (diagram ![some 2, some 1, none] (by decide) : Strand 3))
        (diagram ![some 2, some 1, none] (by decide)) = 0 := by
  rw [differential_single, differential_single]
  decide +kernel

/-- Of three crossings only the two whose smoothings lose one inversion contribute. -/
theorem differential_three :
    differential (single (diagram ![some 4, some 3, some 2, none, none] (by decide) : Strand 5))
        (diagram ![some 3, some 4, some 2, none, none] (by decide)) = 1 ∧
      differential (single (diagram ![some 4, some 3, some 2, none, none] (by decide) : Strand 5))
        (diagram ![some 4, some 2, some 3, none, none] (by decide)) = 1 ∧
      differential (single (diagram ![some 4, some 3, some 2, none, none] (by decide) : Strand 5))
        (diagram ![some 2, some 3, some 4, none, none] (by decide)) = 0 := by
  rw [differential_single, differential_single, differential_single]
  decide +kernel

/-- The differential squares to zero and is a derivation. -/
theorem differential_laws {n : ℕ} (a b : StrandsAlgebra n) :
    differential (differential a) = 0 ∧
      differential (a * b) = differential a * b + a * differential b :=
  ⟨differential_differential a, differential_mul a b⟩

/-- The element of no chords is one. -/
theorem chordSum_empty (n : ℕ) : chordSum (n := n) ∅ = 1 := by
  ext f
  rw [one_apply, chordSum]
  refine if_congr ?_ rfl rfl
  simp [Finset.eq_empty_iff_forall_notMem, moving, IsHorizontal]

/-- A chord on two points: all other points are ends, so there is no horizontal strand. -/
theorem chordSum_two :
    chordSum ({(0, 1)} : Finset (Fin 2 × Fin 2)) = single (diagram ![some 1, none] (by decide)) := by
  decide +kernel

/-- A chord on three points is completed by a horizontal strand at the free point, or by none. -/
theorem chordSum_three :
    chordSum ({(0, 1)} : Finset (Fin 3 × Fin 3)) =
      single (diagram ![some 1, none, none] (by decide)) +
        single (diagram ![some 1, none, some 2] (by decide)) := by
  decide +kernel

/-- Chords with a common start, and chords going down, give zero. -/
theorem chordSum_zero :
    chordSum ({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)) = 0 ∧
      chordSum ({(2, 1)} : Finset (Fin 3 × Fin 3)) = 0 := by
  decide +kernel

/-- The coefficient of a sum is the sum of the coefficients. -/
theorem sum_coeff {n : ℕ} {γ : Type*} (t : Finset γ) (a : γ → StrandsAlgebra n) (f : Strand n) :
    (∑ i ∈ t, a i) f = ∑ i ∈ t, a i f :=
  map_sum ({ toFun := fun a => a f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    StrandsAlgebra n →+ ZMod 2) a t

/-- The number of inversions counts the pairs of initial points whose images come in the opposite
order. -/
theorem inv_counts_pairs {n : ℕ} (f : Strand n) :
    f.inv = (univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ ∃ a b, f.1 p.1 = some a ∧ f.1 p.2 = some b ∧ b < a).card := by
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  rw [mem_inversions, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, value]
  rcases f.1 p.1 with _ | a <;> rcases f.1 p.2 with _ | b <;> simp

/-- A diagram has as many final points as initial points. -/
theorem card_target {n : ℕ} (f : Strand n) : f.target.card = f.source.card := by
  refine (Finset.card_bij (fun i hi => (f.1 i).get (Finset.mem_filter.1 hi).2) (fun i hi => ?_)
    (fun i hi j hj e => ?_) fun j hj => ?_).symm
  · exact mem_target.2 ⟨i, (Option.some_get _).symm⟩
  · exact f.inj (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some e.symm))
  · obtain ⟨i, hi⟩ := mem_target.1 hj
    exact ⟨i, mem_source.2 ⟨j, hi⟩, by simp [hi]⟩

/-- A diagram with `k` strands gives a generator of `A(n, k)`: two sets of `k` points and a
bijection between them that moves no point down. -/
theorem generator_of_strand {n : ℕ} (f : Strand n) (k : ℕ) (hk : f.source.card = k) :
    f.target.card = k ∧ ∃ φ : ↥f.source ≃ ↥f.target,
      ∀ i : ↥f.source, f.1 i = some (φ i : Fin n) ∧ (i : Fin n) ≤ φ i := by
  refine ⟨(card_target f).trans hk, ?_⟩
  have hm : ∀ i : ↥f.source, ∃ j : ↥f.target, f.1 i = some (j : Fin n) := fun i => by
    obtain ⟨j, hj⟩ := mem_source.1 i.2
    exact ⟨⟨j, mem_target.2 ⟨i, hj⟩⟩, hj⟩
  choose φ hφ using hm
  have hinj : Function.Injective φ := fun i i' e =>
    Subtype.ext (f.inj (hφ i) ((hφ i').trans (congrArg (fun j : ↥f.target => some j.1) e.symm)))
  refine ⟨Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2
    ⟨hinj, by simp [card_target]⟩), fun i => ⟨hφ i, f.le (hφ i)⟩⟩

/-- Every generator of `A(n, k)` is that of exactly one diagram, which has `k` strands. -/
theorem strand_of_generator {n : ℕ} (S T : Finset (Fin n)) (φ : ↥S ≃ ↥T)
    (hφ : ∀ i : ↥S, (i : Fin n) ≤ φ i) :
    ∃! f : Strand n, f.source = S ∧ f.target = T ∧ ∀ i : ↥S, f.1 i = some (φ i : Fin n) := by
  let g : Fin n → Option (Fin n) := fun i => if h : i ∈ S then some (φ ⟨i, h⟩ : Fin n) else none
  have hg : ∀ i j, g i = some j → ∃ h : i ∈ S, (φ ⟨i, h⟩ : Fin n) = j := fun i j e => by
    simp only [g] at e
    split_ifs at e with h
    exact ⟨h, Option.some.inj e⟩
  refine ⟨⟨g, fun i j e => ?_, fun i i' j e e' => ?_⟩, ⟨?_, ?_, fun i => dif_pos i.2⟩, ?_⟩
  · obtain ⟨h, rfl⟩ := hg i j e
    exact hφ ⟨i, h⟩
  · obtain ⟨h, rfl⟩ := hg i j e
    obtain ⟨h', e''⟩ := hg i' _ e'
    exact congrArg Subtype.val (φ.injective (Subtype.ext e'')).symm
  · ext i
    exact mem_source.trans ⟨fun ⟨j, hj⟩ => (hg i j hj).1, fun h => ⟨_, dif_pos h⟩⟩
  · ext j
    refine mem_target.trans ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨(φ.symm ⟨j, h⟩).1, ?_⟩⟩
    · obtain ⟨h, rfl⟩ := hg i j hi
      exact (φ ⟨i, h⟩).2
    · exact (dif_pos (φ.symm ⟨j, h⟩).2).trans (by simp)
  · rintro f ⟨hs, -, hf⟩
    refine Strand.ext fun i => ?_
    by_cases h : i ∈ S
    · exact (hf ⟨i, h⟩).trans (show _ = g i from by simp only [g, dif_pos h])
    · refine Eq.trans ?_ (show none = g i from by simp only [g, dif_neg h])
      exact Option.eq_none_iff_forall_ne_some.2 fun j hj => h (hs ▸ mem_source.2 ⟨j, hj⟩)

/-- On three points `A(3, k)` has dimension `1, 6, 7, 1`. -/
theorem card_by_strands :
    (fun k : Fin 4 => (univ.filter fun f : Strand 3 => f.source.card = (k : ℕ)).card) =
      ![1, 6, 7, 1] := by
  decide +kernel

/-- The summands `A(n, k)` multiply to zero with one another and are closed under the product and
the differential. -/
theorem strand_summands {n : ℕ} (f g : Strand n) :
    (f.source.card ≠ g.source.card → single f * single g = 0) ∧
      ((single f * single g) ≠ 0 → (f.comp g).source.card = f.source.card) ∧
      (differential (single f) g ≠ 0 → g.source.card = f.source.card) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [single_mul_single, if_neg]
    exact fun hc => h (by rw [← card_target f, hc.1])
  · rw [single_mul_single] at h
    split_ifs at h with hc
    · rw [(target_comp hc.1).2]
    · exact absurd rfl h
  · rw [differential_single] at h
    obtain ⟨σ, hσ⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => h (by rw [e, Nat.cast_zero]))
    have he := (Finset.mem_filter.1 hσ).2.1
    refine Finset.card_bij (fun i _ => Equiv.swap σ.1 σ.2 i) (fun i hi => ?_)
      (fun i _ j _ e => (Equiv.swap σ.1 σ.2).injective e) fun j hj =>
        ⟨Equiv.swap σ.1 σ.2 j, ?_, Equiv.swap_apply_self _ _ _⟩
    · obtain ⟨j, hj⟩ := mem_source.1 hi
      exact mem_source.2 ⟨j, (congrFun he i).trans hj⟩
    · obtain ⟨i, hi⟩ := mem_source.1 hj
      exact mem_source.2 ⟨i, (congrFun he _).symm.trans (by simpa using hi)⟩

/-- The diagrams are a basis. -/
theorem basis_strands {n : ℕ} (a : StrandsAlgebra n) :
    a = ∑ f, a f • single f ∧
      ∀ c : Strand n → ZMod 2, ∑ f, c f • single f = 0 → c = 0 := by
  have key : ∀ (c : Strand n → ZMod 2) g, (∑ f, c f • single f) g = c g := fun c g => by
    rw [sum_coeff, Finset.sum_eq_single g]
    · exact (smul_apply _ _ _).trans (by simp [single])
    · exact fun f _ hf => (smul_apply _ _ _).trans (by simp [single, Ne.symm hf])
    · simp
  exact ⟨StrandsAlgebra.ext fun g => (key a g).symm, fun c h => funext fun g =>
    (key c g).symm.trans (congrArg (fun a : StrandsAlgebra n => a g) h)⟩

/-- `I(S)` on the left keeps the diagrams starting at `S`, on the right those ending at `S`. -/
theorem idempotent_coeffs {n : ℕ} (a : StrandsAlgebra n) (S : Finset (Fin n)) (h : Strand n) :
    (single (idStrand S) * a) h = (if h.source = S then a h else 0) ∧
      (a * single (idStrand S)) h = if h.target = S then a h else 0 := by
  constructor
  · rw [mul_apply, Finset.sum_eq_single (idStrand S), Finset.sum_eq_single h]
    · by_cases hs : h.source = S
      · subst hs
        have hc : Composable (idStrand h.source) h :=
          ⟨(target_idStrand _).1, by rw [(idStrand_comp h).1, (target_idStrand _).2.2, zero_add]⟩
        simp [single, hc, (idStrand_comp h).1]
      · rw [if_neg hs, if_neg]
        exact fun hc => hs (hc.1.1 ▸ (target_idStrand S).1)
    · intro g _ hg
      refine if_neg fun hc => hg ?_
      have hs : S = g.source := (target_idStrand S).1.symm.trans hc.1.1
      rw [← hc.2, hs, (idStrand_comp g).1]
    · simp
    · intro f _ hf
      exact Finset.sum_eq_zero fun g _ => by simp [single, hf]
    · simp
  · rw [mul_apply, Finset.sum_eq_single h, Finset.sum_eq_single (idStrand S)]
    · by_cases hs : h.target = S
      · subst hs
        have hc : Composable h (idStrand h.target) :=
          ⟨(target_idStrand _).2.1.symm,
            by rw [(idStrand_comp h).2, (target_idStrand _).2.2, add_zero]⟩
        simp [single, hc, (idStrand_comp h).2]
      · rw [if_neg hs, if_neg]
        exact fun hc => hs (hc.1.1.trans (target_idStrand S).2.1)
    · intro g _ hg
      simp [single, hg]
    · simp
    · intro f _ hf
      refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with hc
      · by_cases hg : g = idStrand S
        · subst hg
          have ht : f.target = S := hc.1.1.trans (target_idStrand S).2.1
          refine absurd ?_ hf
          rw [← hc.2, ← ht, (idStrand_comp f).2]
        · simp [single, hg]
      · rfl
    · simp

/-- Another basis of the source: a diagram is `I(S) a₀(ρ)` for its initial points `S` and its
moving strands `ρ`, and every product `I(S) a₀(ρ)` is a diagram or zero. -/
theorem basis_chords {n : ℕ} :
    (∀ f : Strand n, single (idStrand f.source) * chordSum f.moving = single f) ∧
      ∀ (S : Finset (Fin n)) (ρ : Finset (Fin n × Fin n)), single (idStrand S) * chordSum ρ = 0 ∨
        ∃ f : Strand n, f.source = S ∧ f.moving = ρ ∧
          single (idStrand S) * chordSum ρ = single f := by
  have key : ∀ f : Strand n, single (idStrand f.source) * chordSum f.moving = single f :=
    fun f => StrandsAlgebra.ext fun h => by
      rw [(idempotent_coeffs _ _ h).1]
      simp only [chordSum, single]
      by_cases e : h = f
      · simp [e]
      · rw [if_neg e]
        split_ifs with hs hm
        · exact absurd (ext_of_source_moving hs hm) e
        · rfl
        · rfl
  refine ⟨key, fun S ρ => ?_⟩
  by_cases h : ∃ f : Strand n, f.source = S ∧ f.moving = ρ
  · obtain ⟨f, rfl, rfl⟩ := h
    exact Or.inr ⟨f, rfl, rfl, key f⟩
  · refine Or.inl (StrandsAlgebra.ext fun f => ?_)
    rw [(idempotent_coeffs _ _ f).1]
    simp only [chordSum, zero_apply]
    split_ifs with hs hm
    · exact absurd ⟨f, hs, hm⟩ h
    · rfl
    · rfl

/-- A diagram from a set of points to itself is horizontal: the highest strand that moves would
end where a horizontal one ends. -/
theorem eq_idStrand_of_ends {n : ℕ} (f : Strand n) (h : f.target = f.source) :
    f = idStrand f.source := by
  refine IsHorizontal.eq_idStrand fun i j hij => ?_
  by_contra hne
  let M := univ.filter fun i => ∃ j, f.1 i = some j ∧ i ≠ j
  obtain ⟨m, hm, hmax⟩ := M.exists_max_image id ⟨i, by simp [M, hij, hne]⟩
  simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, id] at hm hmax
  obtain ⟨b, hb, hmb⟩ := hm
  obtain ⟨c, hc⟩ := mem_source.1 (h ▸ mem_target.2 ⟨m, hb⟩)
  by_cases hbc : b = c
  · subst hbc
    exact hmb (f.inj hb hc)
  · have := hmax b ⟨c, hc, hbc⟩
    have := f.le hb
    exact hmb (le_antisymm ‹m ≤ b› ‹b ≤ m›)

/-- The corner of `I(S)` is spanned by `I(S)`. -/
theorem idempotent_corner {n : ℕ} (a : StrandsAlgebra n) (S : Finset (Fin n)) :
    single (idStrand S) * a * single (idStrand S) = a (idStrand S) • single (idStrand S) := by
  ext h
  rw [(idempotent_coeffs _ S h).2, (idempotent_coeffs _ S h).1, smul_apply]
  by_cases e : h = idStrand S
  · subst e
    simp [target_idStrand, single]
  · have hne : ¬ (h.target = S ∧ h.source = S) := fun ⟨ht, hs⟩ =>
      e (hs ▸ eq_idStrand_of_ends h (ht.trans hs.symm))
    simp only [single, e, if_false, mul_zero]
    split_ifs <;> simp_all

/-- The `I(S)` are primitive orthogonal idempotents with sum one: an idempotent under `I(S)` is
zero or `I(S)`. -/
theorem idempotents_primitive (n : ℕ) :
    (∀ S T : Finset (Fin n), single (idStrand S) * single (idStrand T) =
        if S = T then single (idStrand S) else 0) ∧
      ∑ S : Finset (Fin n), single (idStrand S) = 1 ∧
      (∀ S : Finset (Fin n), single (idStrand S) ≠ (0 : StrandsAlgebra n)) ∧
      ∀ (S : Finset (Fin n)) (e : StrandsAlgebra n),
        single (idStrand S) * e * single (idStrand S) = e → e = 0 ∨ e = single (idStrand S) := by
  refine ⟨fun S T => StrandsAlgebra.ext fun h => ?_, ?_, fun S e => ?_, fun S e he => ?_⟩
  · rw [(idempotent_coeffs _ S h).1]
    by_cases hST : S = T
    · subst hST
      simp only [single, if_true]
      by_cases hh : h = idStrand S
      · simp [hh, target_idStrand]
      · simp [hh]
    · simp only [hST, if_false, zero_apply, single]
      by_cases hh : h = idStrand T
      · simp [hh, target_idStrand, Ne.symm hST]
      · simp [hh]
  · ext h
    rw [sum_coeff, one_apply]
    by_cases hh : h.IsHorizontal
    · rw [if_pos hh, Finset.sum_eq_single h.source]
      · exact if_pos hh.eq_idStrand
      · intro S _ hS
        exact if_neg fun e : h = idStrand S => hS (by rw [e, (target_idStrand S).2.1])
      · simp
    · rw [if_neg hh]
      exact Finset.sum_eq_zero fun S _ =>
        if_neg fun e : h = idStrand S => hh (e ▸ idStrand_isHorizontal S)
  · have := congrArg (fun a : StrandsAlgebra n => a (idStrand S)) e
    simp [single] at this
  · rw [idempotent_corner] at he
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (e (idStrand S)) with hc | hc <;>
      rw [hc] at he
    · exact Or.inl (he.symm.trans (zero_smul _ _))
    · exact Or.inr (he.symm.trans (one_smul _ _))

end BorderedFloer.StrandsAlgebraTest
