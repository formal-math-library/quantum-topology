/-
In the additive envelope of the partition category the complement of the trivial summand of the
generating object does not exist.
-/
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Category
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Tensor
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# An idempotent of the partition category that does not split in the additive envelope

For `t ≠ 0` the endomorphism `e = 𝟙 - t⁻¹ • b` of the object `[1]` of the partition category,
`b` the diagram `⊥ : [1] → [1]` of two single points, is an idempotent, since `b ≫ b = t • b`.
It has no image in the additive envelope `Mat_ (DeligneCategory.Pre k t)`
(`CategoryTheory.DeligneCategory.Pre.not_exists_split_single_bot`): the additive envelope of the
partition category is not idempotent complete.

The endomorphisms of `[1]` are the combinations of `𝟙` and `b`, and those fixed by composition
with `e` are the multiples of `e`. If `e` had an image, every member `[n]` of the family of the
image would have only the multiples of the identity as endomorphisms, so `n = 0`; but a composite
`[1] → [0] → [1]` is a multiple of `b`, and `b ≫ e = 0`.
-/

open CategoryTheory

universe u

namespace CategoryTheory.PartitionDiagram

/-- A diagram on one strand consists of two single points or of one block. -/
theorem eq_bot_or_eq_top_one (s : PartitionDiagram 1 1) : s = ⊥ ∨ s = ⊤ := by
  by_cases h : s (Sum.inl 0) (Sum.inr 0)
  · refine Or.inr (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => ?_⟩)
    rcases a with a | a <;> rcases b with b | b <;>
      obtain rfl := Subsingleton.elim a 0 <;> obtain rfl := Subsingleton.elim b 0
    · exact s.refl _
    · exact h
    · exact s.symm h
    · exact s.refl _
  · refine Or.inl (Setoid.ext fun a b => ⟨fun hab => ?_, fun hab => ?_⟩)
    · rcases a with a | a <;> rcases b with b | b <;>
        obtain rfl := Subsingleton.elim a 0 <;> obtain rfl := Subsingleton.elim b 0
      · rfl
      · exact absurd hab h
      · exact absurd (s.symm hab) h
      · rfl
    · rw [show a = b from hab]

/-- The identity diagram on at least one strand is not the diagram of single points. -/
theorem identity_ne_bot {n : ℕ} (hn : n ≠ 0) : identity n ≠ ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro h
  have h0 : (identity (m + 1)) (Sum.inl 0) (Sum.inr 0) := rfl
  rw [h] at h0
  exact Sum.inl_ne_inr h0

/-- There is one diagram from one strand to none. -/
theorem eq_bot_one_zero (s : PartitionDiagram 1 0) : s = ⊥ := by
  refine Setoid.ext fun a b => ?_
  have hab : a = b := by
    rcases a with a | a
    · rcases b with b | b
      · rw [Subsingleton.elim a b]
      · exact b.elim0
    · exact a.elim0
  subst hab
  exact ⟨fun _ => rfl, fun _ => s.refl _⟩

/-- There is one diagram from no strand to one. -/
theorem eq_bot_zero_one (s : PartitionDiagram 0 1) : s = ⊥ := by
  refine Setoid.ext fun a b => ?_
  have hab : a = b := by
    rcases a with a | a
    · exact a.elim0
    · rcases b with b | b
      · exact b.elim0
      · rw [Subsingleton.elim a b]
  subst hab
  exact ⟨fun _ => rfl, fun _ => s.refl _⟩

end CategoryTheory.PartitionDiagram

namespace CategoryTheory.Mat_

variable {C : Type*} [Category* C] [Preadditive C]

/-- If a nonzero endomorphism `e` of an object `Z` has an image in the additive envelope, then a
member `Y` of the family of the image is a retract of `Z` by morphisms `p : Y ⟶ Z`, `q : Z ⟶ Y`
with `p ≫ e = p`. -/
theorem exists_retract_of_split_embedding {Z : C} {e : Z ⟶ Z} (he : e ≠ 0) {X : Mat_ C}
    {i : X ⟶ (Mat_.embedding C).obj Z} {r : (Mat_.embedding C).obj Z ⟶ X} (h1 : i ≫ r = 𝟙 X)
    (h2 : r ≫ i = (Mat_.embedding C).map e) :
    ∃ (Y : C) (p : Y ⟶ Z) (q : Z ⟶ Y), p ≫ q = 𝟙 Y ∧ p ≫ e = p := by
  rcases isEmpty_or_nonempty X.ι with hemp | ⟨⟨a⟩⟩
  · have h := congrFun (congrFun h2 PUnit.unit) PUnit.unit
    have hz : (r ≫ i) PUnit.unit PUnit.unit = 0 :=
      (Mat_.comp_apply r i PUnit.unit PUnit.unit).trans
        (by rw [Finset.univ_eq_empty, Finset.sum_empty])
    exact absurd (h.symm.trans hz) he
  · refine ⟨X.X a, i a PUnit.unit, r PUnit.unit a, ?_, ?_⟩
    · have h := congrFun (congrFun h1 a) a
      rw [Mat_.id_apply_self] at h
      refine Eq.trans ?_ ((Mat_.comp_apply i r a a).symm.trans h)
      exact (Fintype.sum_eq_single (f := fun j => i a j ≫ r j a) PUnit.unit
        fun j hj => (hj rfl).elim).symm
    · have h3 : i ≫ (Mat_.embedding C).map e = i := by
        rw [← h2, ← Category.assoc, h1, Category.id_comp]
      have h := congrFun (congrFun h3 a) PUnit.unit
      refine Eq.trans ?_ ((Mat_.comp_apply i ((Mat_.embedding C).map e) a PUnit.unit).symm.trans h)
      exact (Fintype.sum_eq_single
        (f := fun j => i a j ≫ (Mat_.embedding C).map e j PUnit.unit) PUnit.unit
        fun j hj => (hj rfl).elim).symm

end CategoryTheory.Mat_

namespace CategoryTheory.DeligneCategory.Pre

open PartitionDiagram

variable {k : Type u} [Field k] {t : k}

/-- The diagram of two single points, composed with itself, is `t` times itself. -/
theorem single_bot_comp_single_bot :
    (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) ≫
        (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) =
      (t • Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) := by
  have h : (Finsupp.single ((⊥ : PartitionDiagram 1 1).comp (⊥ : PartitionDiagram 1 1))
      (t ^ (⊥ : PartitionDiagram 1 1).loops (⊥ : PartitionDiagram 1 1) * 1 * 1) :
        PartitionDiagram 1 1 →₀ k) = t • Finsupp.single (⊥ : PartitionDiagram 1 1) (1 : k) := by
    rw [bot_comp_bot, bot_loops_bot, Finsupp.smul_single, pow_one, mul_one, mul_one, smul_eq_mul,
      mul_one]
  exact (single_comp_single (X := ⟨1⟩) (Y := ⟨1⟩) (Z := ⟨1⟩) ⊥ ⊥ 1 1).trans h

/-- The diagram of two single points is annihilated by the idempotent `𝟙 - t⁻¹ • ⊥`. -/
theorem single_bot_comp_sub (ht : t ≠ 0) :
    (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) ≫
        (𝟙 (⟨1⟩ : DeligneCategory.Pre k t) -
          t⁻¹ • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩)) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, Linear.comp_smul, single_bot_comp_single_bot,
    smul_smul, inv_mul_cancel₀ ht, one_smul, sub_self]

/-- An endomorphism of `[1]` is a combination of the identity and of the diagram of two single
points. -/
theorem exists_end_one_eq (x : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) :
    ∃ α β : k, x = α • 𝟙 (⟨1⟩ : DeligneCategory.Pre k t) +
      β • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) := by
  refine ⟨(show PartitionDiagram 1 1 →₀ k from x) ⊤, (show PartitionDiagram 1 1 →₀ k from x) ⊥,
    ?_⟩
  show (x : PartitionDiagram 1 1 →₀ k) =
    (show PartitionDiagram 1 1 →₀ k from x) ⊤ • Finsupp.single (identity 1) (1 : k) +
      (show PartitionDiagram 1 1 →₀ k from x) ⊥ • Finsupp.single (⊥ : PartitionDiagram 1 1) (1 : k)
  rw [identity_one_eq_top]
  refine Finsupp.ext fun s => ?_
  rcases eq_bot_or_eq_top_one s with rfl | rfl
  · simp [bot_ne_top_one]
  · simp [bot_ne_top_one.symm]

/-- The endomorphisms of `[1]` fixed by composition with the idempotent `𝟙 - t⁻¹ • ⊥` are its
multiples. -/
theorem exists_eq_smul_sub (ht : t ≠ 0) (x : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩)
    (hx : x ≫ (𝟙 (⟨1⟩ : DeligneCategory.Pre k t) -
      t⁻¹ • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩)) = x) :
    ∃ α : k, x = α • (𝟙 (⟨1⟩ : DeligneCategory.Pre k t) -
      t⁻¹ • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩)) := by
  obtain ⟨α, β, h⟩ := exists_end_one_eq x
  refine ⟨α, ?_⟩
  rw [← hx]
  conv_lhs => rw [h]
  rw [Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Category.id_comp,
    single_bot_comp_sub ht, smul_zero, add_zero]

/-- The idempotent `𝟙 - t⁻¹ • ⊥` of `[1]` is not zero. -/
theorem id_sub_smul_single_bot_ne_zero :
    𝟙 (⟨1⟩ : DeligneCategory.Pre k t) -
      t⁻¹ • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) ≠ 0 := by
  intro h
  have h' : Finsupp.single (identity 1) (1 : k) -
      t⁻¹ • Finsupp.single (⊥ : PartitionDiagram 1 1) (1 : k) = 0 := h
  rw [identity_one_eq_top] at h'
  have h0 := DFunLike.congr_fun h' ⊤
  simp [bot_ne_top_one] at h0

/-- The identity of an object of the partition category is not zero. -/
theorem id_ne_zero (Y : DeligneCategory.Pre k t) : 𝟙 Y ≠ 0 := fun h =>
  one_ne_zero ((Finsupp.single_eq_zero (a := identity Y.n) (b := (1 : k))).1 h)

/-- A composite `[1] → [0] → [1]` is a multiple of the diagram of two single points. -/
theorem exists_comp_eq_smul_single_bot {Y : DeligneCategory.Pre k t} (hY : Y.n = 0)
    (x : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ Y) (y : Y ⟶ (⟨1⟩ : DeligneCategory.Pre k t)) :
    ∃ c : k, x ≫ y = (c • Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩) := by
  obtain ⟨n⟩ := Y
  obtain rfl : n = 0 := hY
  obtain ⟨ρ, rfl⟩ : ∃ ρ : k, x = Finsupp.single (⊥ : PartitionDiagram 1 0) ρ :=
    ⟨(show PartitionDiagram 1 0 →₀ k from x) ⊥, Finsupp.ext fun s => by
      rw [eq_bot_one_zero s]
      exact Finsupp.single_eq_same.symm⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : k, y = Finsupp.single (⊥ : PartitionDiagram 0 1) σ :=
    ⟨(show PartitionDiagram 0 1 →₀ k from y) ⊥, Finsupp.ext fun s => by
      rw [eq_bot_zero_one s]
      exact Finsupp.single_eq_same.symm⟩
  refine ⟨t ^ (⊥ : PartitionDiagram 1 0).loops (⊥ : PartitionDiagram 0 1) * ρ * σ, ?_⟩
  refine (single_comp_single (X := ⟨1⟩) (Y := ⟨0⟩) (Z := ⟨1⟩) ⊥ ⊥ ρ σ).trans ?_
  rw [bot_comp_bot]
  exact (Finsupp.smul_single_one (R := k) (⊥ : PartitionDiagram 1 1) _).symm

/-- For `t ≠ 0` the idempotent `𝟙 - t⁻¹ • ⊥` of the object `[1]` of the partition category has no
image in the additive envelope. -/
theorem not_exists_split_single_bot (ht : t ≠ 0) :
    ¬ ∃ (X : Mat_ (DeligneCategory.Pre k t))
        (i : X ⟶ (Mat_.embedding (DeligneCategory.Pre k t)).obj ⟨1⟩)
        (r : (Mat_.embedding (DeligneCategory.Pre k t)).obj ⟨1⟩ ⟶ X),
      i ≫ r = 𝟙 X ∧ r ≫ i = (Mat_.embedding (DeligneCategory.Pre k t)).map
        (𝟙 (⟨1⟩ : DeligneCategory.Pre k t) -
          t⁻¹ • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩)) := by
  rintro ⟨X, i, r, h1, h2⟩
  obtain ⟨Y, p, q, hpq, hpe⟩ :=
    Mat_.exists_retract_of_split_embedding id_sub_smul_single_bot_ne_zero h1 h2
  -- every endomorphism of `Y` is a multiple of the identity
  have hscal : ∀ f : Y ⟶ Y, ∃ α : k, f = α • 𝟙 Y := by
    intro f
    obtain ⟨α, hα⟩ := exists_eq_smul_sub ht (q ≫ f ≫ p)
      (by rw [Category.assoc, Category.assoc, hpe])
    refine ⟨α, ?_⟩
    calc f = (p ≫ q) ≫ f ≫ (p ≫ q) := by rw [hpq, Category.id_comp, Category.comp_id]
      _ = p ≫ (q ≫ f ≫ p) ≫ q := by simp only [Category.assoc]
      _ = α • 𝟙 Y := by
        rw [hα, Linear.smul_comp, Linear.comp_smul, ← Category.assoc, hpe, hpq]
  -- so `Y` is the object `[0]`
  have hY : Y.n = 0 := by
    by_contra hn
    obtain ⟨α, hα⟩ := hscal (Finsupp.single ⊥ 1)
    have h' : Finsupp.single (⊥ : PartitionDiagram Y.n Y.n) (1 : k) =
        α • Finsupp.single (identity Y.n) 1 := hα
    have h0 := DFunLike.congr_fun h' ⊥
    simp [identity_ne_bot hn] at h0
  -- a composite through `[0]` is a multiple of `⊥`, which the idempotent annihilates
  obtain ⟨c, hc⟩ := exists_comp_eq_smul_single_bot hY q p
  have hqp : q ≫ p = 0 := by
    have h : (q ≫ p) ≫ (𝟙 (⟨1⟩ : DeligneCategory.Pre k t) -
        t⁻¹ • (Finsupp.single ⊥ 1 : (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩)) = q ≫ p := by
      rw [Category.assoc, hpe]
    rw [← h, hc, Linear.smul_comp, single_bot_comp_sub ht, smul_zero]
  refine id_ne_zero Y ?_
  calc 𝟙 Y = (p ≫ q) ≫ (p ≫ q) := by rw [hpq, Category.comp_id]
    _ = p ≫ (q ≫ p) ≫ q := by simp only [Category.assoc]
    _ = 0 := by rw [hqp, Limits.zero_comp, Limits.comp_zero]

end CategoryTheory.DeligneCategory.Pre
