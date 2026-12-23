import Canon.CategoryTheory.Monoidal.Semisimplification.Deligne
import Canon.CategoryTheory.Monoidal.Semisimplification.Sanity
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Exists
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Universal

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.MonoidalCategory.Sanity

section Deligne

variable {k : Type w} [Field k] {t : k} (R : DeligneCategory.{w, u} k t)

/-- `End(𝟙) = k` in `Rep(S_t)`: it is one-dimensional. -/
theorem DeligneCategory.finrank_end_unit : Module.finrank k (𝟙_ R.D ⟶ 𝟙_ R.D) = 1 :=
  (Module.finrank_eq_nat_card_basis (R.basis 0 0)).trans
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⊥⟩⟩)

/-- The empty diagram is idempotent: stacking it on itself closes no loop (no factor of `t`). -/
theorem DeligneCategory.basis_unit_idem (p : PartitionDiagram 0 0) :
    R.basis 0 0 p ≫ R.basis 0 0 p = R.basis 0 0 p := by
  have hl : p.loops p = 0 := by
    have : IsEmpty (_root_.Quotient (p.stack p)) :=
      ⟨fun c => by rcases c with ⟨x | x | x⟩ <;> exact x.elim0⟩
    exact Nat.card_of_isEmpty
  rw [R.basis_comp, hl, pow_zero, one_smul, Subsingleton.elim (p.comp p) p]

/-- A closed loop evaluates to `t`: stacking a diagram `[0] → [1]` on a diagram `[1] → [0]`
closes exactly one component. -/
theorem DeligneCategory.basis_comp_closed_loop (p : PartitionDiagram 0 1)
    (q : PartitionDiagram 1 0) :
    R.basis 0 1 p ≫ R.basis 1 0 q = t • R.basis 0 0 (p.comp q) := by
  rw [R.basis_comp]
  congr 2
  have : p.loops q = 1 := by
    unfold PartitionDiagram.loops
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl 0)), ?_⟩⟩⟩
    · obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
      induction a using _root_.Quotient.inductionOn with | h x => ?_
      induction b using _root_.Quotient.inductionOn with | h y => ?_
      rcases x with x | x | x
      · exact x.elim0
      · rcases y with y | y | y
        · exact y.elim0
        · obtain rfl := Subsingleton.elim x y; rfl
        · exact y.elim0
      · exact x.elim0
    · rintro (x | x | x) _
      · exact x.elim0
      · exact ⟨x, rfl⟩
      · exact x.elim0
  rw [this, pow_one]

/-- `β_{V,V} ⊗ 1_V`, conjugated into `V^{⊗3}`, is the crossing of strands `0, 1` (a through strand
`2 — 2'`): right whiskering of diagrams is pinned. -/
theorem DeligneCategory.braiding_whiskerRight :
    (R.V ◁ R.V ◁ (ρ_ R.V).hom ≫ (α_ R.V R.V R.V).inv ≫ (β_ R.V R.V).hom ▷ R.V ≫
      (α_ R.V R.V R.V).hom ≫ R.V ◁ R.V ◁ (ρ_ R.V).inv : tensorPow R.V 3 ⟶ tensorPow R.V 3) =
      R.basis 3 3 (Setoid.ker (Sum.elim (Equiv.swap 0 1) id)) := by
  have e₁ : (tensorPowSuccIso R.V 2).hom = (α_ R.V (R.V ⊗ 𝟙_ R.D) R.V).hom ≫
      R.V ◁ ((α_ R.V (𝟙_ R.D) R.V).hom ≫ R.V ◁ ((λ_ R.V).hom ≫ (ρ_ R.V).inv)) := rfl
  have e₂ : (tensorPowSuccIso R.V 2).inv = R.V ◁ (R.V ◁ ((ρ_ R.V).hom ≫ (λ_ R.V).inv) ≫
      (α_ R.V (𝟙_ R.D) R.V).inv) ≫ (α_ R.V (R.V ⊗ 𝟙_ R.D) R.V).inv := rfl
  rw [← PartitionDiagram.swap_whiskerRight, ← R.whiskerRight_basis, ← R.braiding_basis, e₁, e₂]
  monoidal

/-- A model in `Type u` forces `k` to be `u`-small: `c ↦ c • basis 0 0 ⊥` embeds `k` in
`End(𝟙)`, a `Type u`. -/
theorem DeligneCategory.small_field (R : DeligneCategory.{w, u} k t) : Small.{u} k :=
  small_of_injective (smul_left_injective k ((R.basis 0 0).ne_zero ⊥))

/-- The empty diagram `[0] → [0]` is the identity of `𝟙` (its scalar `c` has `c ^ 2 = c ≠ 0`). -/
theorem DeligneCategory.basis_zero_zero (p : PartitionDiagram 0 0) :
    R.basis 0 0 p = 𝟙 (tensorPow R.V 0) := by
  have hb : R.basis 0 0 p ≠ 0 := (R.basis 0 0).ne_zero p
  have hf : Module.finrank k (tensorPow R.V 0 ⟶ tensorPow R.V 0) = 1 :=
    (Module.finrank_eq_nat_card_basis (R.basis 0 0)).trans
      (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⊥⟩⟩)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hb).1 hf (𝟙 (tensorPow R.V 0))
  have h2 : (c * c) • R.basis 0 0 p = c • R.basis 0 0 p := by
    have e : 𝟙 (tensorPow R.V 0) ≫ 𝟙 (tensorPow R.V 0) = 𝟙 (tensorPow R.V 0) :=
      Category.comp_id _
    rw [← hc] at e
    rw [Linear.smul_comp, Linear.comp_smul, DeligneCategory.basis_unit_idem, smul_smul] at e
    exact e
  have hc' : c * c = c := smul_left_injective k hb h2
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hb
    rw [← Category.comp_id (R.basis 0 0 p), ← hc, zero_smul, Limits.comp_zero]
  have hc1 : c = 1 := by
    have := mul_left_cancel₀ hc0 (hc'.trans (mul_one c).symm)
    exact this
  rw [← hc, hc1, one_smul]

/-- Cup then cap closes one loop: `ε ∘ η = t • 𝟙` (at `t = n`, `Σᵢ (eᵢ, eᵢ) = n`). -/
theorem DeligneCategory.coevaluation_comp_evaluation :
    η_ R.V R.V ≫ ε_ R.V R.V = t • 𝟙 (𝟙_ R.D) := by
  have e : η_ R.V R.V ≫ ε_ R.V R.V =
      (R.basis 0 2 ⊤ ≫ R.basis 2 0 ⊤ : tensorPow R.V 0 ⟶ tensorPow R.V 0) :=
    calc η_ R.V R.V ≫ ε_ R.V R.V
        = (η_ R.V R.V ≫ R.V ◁ (ρ_ R.V).inv) ≫ (R.V ◁ (ρ_ R.V).hom ≫ ε_ R.V R.V) := by
          simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
      _ = _ := congrArg₂ (fun f g => f ≫ g) R.coevaluation_basis R.evaluation_basis
  have hl : (⊤ : PartitionDiagram 0 2).loops (⊤ : PartitionDiagram 2 0) = 1 := by
    unfold PartitionDiagram.loops
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl 0)), ?_⟩⟩⟩
    · obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
      induction a using _root_.Quotient.inductionOn with | h x => ?_
      induction b using _root_.Quotient.inductionOn with | h y => ?_
      rcases x with x | x | x
      · exact x.elim0
      · rcases y with y | y | y
        · exact y.elim0
        · exact _root_.Quotient.sound
            (Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inr x, Sum.inr y, rfl, rfl, trivial⟩))
        · exact y.elim0
      · exact x.elim0
    · rintro (x | x | x) _
      · exact x.elim0
      · exact ⟨x, rfl⟩
      · exact x.elim0
  rw [e, R.basis_comp, hl, pow_one, DeligneCategory.basis_zero_zero]
  rfl

/-- Inside the printed range (`k = ℚ`, `t = 3`): cup then cap is `3`, the dimension of `ℚ³`. -/
theorem DeligneCategory.coevaluation_comp_evaluation_three (R : DeligneCategory.{0, u} ℚ 3) :
    η_ R.V R.V ≫ ε_ R.V R.V = (3 : ℚ) • 𝟙 (𝟙_ R.D) :=
  DeligneCategory.coevaluation_comp_evaluation R

/-- At the edge `t = 0` of the printed range (`n = 0`): cup then cap is `0`. -/
theorem DeligneCategory.coevaluation_comp_evaluation_zero (R : DeligneCategory.{0, u} ℚ 0) :
    η_ R.V R.V ≫ ε_ R.V R.V = 0 := by
  rw [DeligneCategory.coevaluation_comp_evaluation, zero_smul]

/-- Stacking `⊥ : [1] → [1]` on itself joins nothing. -/
theorem PartitionDiagram.stack_bot_bot :
    (⊥ : PartitionDiagram 1 1).stack (⊥ : PartitionDiagram 1 1) = ⊥ := by
  refine Setoid.ext fun a b => ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel x y hr =>
      rcases hr with ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩
      · exact congrArg _ (h : a = b)
      · exact congrArg _ (h : a = b)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · exact (h : a = b) ▸ Relation.EqvGen.refl a

/-- The map `V → 𝟙 → V` (the diagram `⊥` of two singletons) composed with itself closes one
loop: `b⊥ ≫ b⊥ = t • b⊥` (at `t = n`: the all-ones matrix squares to `n` times itself). -/
theorem DeligneCategory.basis_bot_comp_basis_bot :
    R.basis 1 1 ⊥ ≫ R.basis 1 1 ⊥ = t • R.basis 1 1 ⊥ := by
  have hc : (⊥ : PartitionDiagram 1 1).comp (⊥ : PartitionDiagram 1 1) = ⊥ := by
    refine Setoid.ext fun a b => ?_
    change (PartitionDiagram.stack ⊥ ⊥) _ _ ↔ _
    rw [PartitionDiagram.stack_bot_bot]
    change Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) a = Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) b ↔
      a = b
    revert a b
    decide
  have hl : (⊥ : PartitionDiagram 1 1).loops (⊥ : PartitionDiagram 1 1) = 1 := by
    unfold PartitionDiagram.loops
    rw [PartitionDiagram.stack_bot_bot, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨c, hc⟩ ⟨d, hd⟩ => ?_⟩,
      ⟨⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl 0)), fun x hx => ⟨0, _root_.Quotient.exact hx⟩⟩⟩⟩
    induction c using _root_.Quotient.inductionOn with | h x => ?_
    induction d using _root_.Quotient.inductionOn with | h y => ?_
    obtain ⟨b, rfl⟩ := hc x rfl
    obtain ⟨b', rfl⟩ := hd y rfl
    obtain rfl : b = b' := Subsingleton.elim b b'
    rfl
  rw [R.basis_comp, hc, hl, pow_one]

/-- For `t ≠ 0` the object `V` splits off its invariants: the idempotent `𝟙 - t⁻¹ • b⊥` has an
image (at `t = n` the standard representation of `S_n`, the complement of the line of constant
vectors in `kⁿ`). This is where idempotent completeness is used. -/
theorem DeligneCategory.exists_split_id_sub_bot (ht : t ≠ 0) :
    ∃ (X : R.D) (i : X ⟶ tensorPow R.V 1) (r : tensorPow R.V 1 ⟶ X),
      i ≫ r = 𝟙 X ∧ r ≫ i = 𝟙 (tensorPow R.V 1) - t⁻¹ • R.basis 1 1 ⊥ := by
  refine R.isIdempotentComplete.idempotents_split _ _ ?_
  have h : t⁻¹ * t⁻¹ * t = t⁻¹ := by field_simp
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
    Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
    DeligneCategory.basis_bot_comp_basis_bot, smul_smul, smul_smul, h, sub_self, sub_zero]

/-- `V` is not the unit object: `End(V)` holds the two independent vectors `b⊥`, `b⊤`, while
`End(𝟙)` is a line. (The one-object category of `𝟙` alone is not a model.) -/
theorem DeligneCategory.not_nonempty_iso_unit :
    ¬ Nonempty (tensorPow R.V 1 ≅ tensorPow R.V 0) := by
  rintro ⟨e⟩
  have hne : (⊥ : PartitionDiagram 1 1) ≠ ⊤ := fun h =>
    Sum.inl_ne_inr ((Setoid.ext_iff.1 h (Sum.inl 0) (Sum.inr 0)).2 trivial)
  have hf : Module.finrank k (tensorPow R.V 0 ⟶ tensorPow R.V 0) = 1 :=
    DeligneCategory.finrank_end_unit R
  have hb : R.basis 0 0 ⊥ ≠ 0 := (R.basis 0 0).ne_zero ⊥
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hb).1 hf (e.inv ≫ R.basis 1 1 ⊥ ≫ e.hom)
  obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_nonzero' _ hb).1 hf (e.inv ≫ R.basis 1 1 ⊤ ≫ e.hom)
  have h1 : R.basis 1 1 ⊥ = c • (e.hom ≫ R.basis 0 0 ⊥ ≫ e.inv) := by
    rw [← Linear.comp_smul, ← Linear.smul_comp, hc]; simp
  have h2 : R.basis 1 1 ⊤ = d • (e.hom ≫ R.basis 0 0 ⊥ ≫ e.inv) := by
    rw [← Linear.comp_smul, ← Linear.smul_comp, hd]; simp
  have h3 : d • R.basis 1 1 ⊥ - c • R.basis 1 1 ⊤ = 0 := by
    rw [h1, h2, smul_smul, smul_smul, mul_comm, sub_self]
  have hd0 : d = 0 := by
    have := congrArg (fun x => (R.basis 1 1).repr x ⊥) h3
    simpa [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm] using this
  exact (R.basis 1 1).ne_zero ⊤ (by rw [h2, hd0, zero_smul])

/-- Two points have two partitions, one block or two. -/
theorem PartitionDiagram.card_one_one : Nat.card (PartitionDiagram 1 1) = 2 := by
  classical
  have hinj : Function.Injective fun r : PartitionDiagram 1 1 =>
      (r (Sum.inl 0) (Sum.inr 0) : Prop) := by
    intro r s h
    have h' : r (Sum.inl 0) (Sum.inr 0) ↔ s (Sum.inl 0) (Sum.inr 0) := iff_of_eq h
    refine Setoid.ext fun a b => ?_
    rcases a with a | a <;> rcases b with b | b <;>
      obtain rfl := Subsingleton.elim a 0 <;> obtain rfl := Subsingleton.elim b 0
    · exact ⟨fun _ => s.refl _, fun _ => r.refl _⟩
    · exact h'
    · exact ⟨fun x => s.symm (h'.1 (r.symm x)), fun x => r.symm (h'.2 (s.symm x))⟩
    · exact ⟨fun _ => s.refl _, fun _ => r.refl _⟩
  have hle : Nat.card (PartitionDiagram 1 1) ≤ 2 := by
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this
  have hne : (⊥ : PartitionDiagram 1 1) ≠ ⊤ := fun h =>
    Sum.inl_ne_inr ((Setoid.ext_iff.1 h (Sum.inl 0) (Sum.inr 0)).2 trivial)
  have hfin : Finite (PartitionDiagram 1 1) := Finite.of_injective _ hinj
  have hge : 1 < Nat.card (PartitionDiagram 1 1) :=
    Finite.one_lt_card_iff_nontrivial.2 ⟨⟨⊥, ⊤, hne⟩⟩
  omega

/-- `End(V)` is two-dimensional, spanned by the identity and by `V → 𝟙 → V` (at `t = n ≥ 2`: the
`S_n`-invariant matrices, constant on and constant off the diagonal). -/
theorem DeligneCategory.finrank_end_V :
    Module.finrank k (tensorPow R.V 1 ⟶ tensorPow R.V 1) = 2 :=
  (Module.finrank_eq_nat_card_basis (R.basis 1 1)).trans PartitionDiagram.card_one_one

/-- The right dual of `V` that the rigid structure picks is `V`: the duality of `V` with itself
and the chosen duals agree, so the choice of duals is harmless. -/
theorem DeligneCategory.nonempty_rightDual_iso : Nonempty ((R.V)ᘁ ≅ R.V) :=
  ⟨rightDualIso (inferInstanceAs (ExactPairing R.V (R.V)ᘁ)) R.selfDual⟩

/-- The tensor powers of `V` separate the morphisms of `Rep(S_t)`: two morphisms `X ⟶ Y` that
agree after every morphism `V^{⊗n} ⟶ X` are equal, since `X` is a summand of a sum of tensor
powers of `V`. An object that receives only zero morphisms from the tensor powers is zero. -/
theorem DeligneCategory.isSeparating_tensorPow :
    (ObjectProperty.ofObj (tensorPow R.V)).IsSeparating := by
  intro X Y f g h
  obtain ⟨r, e, i, π, hiπ⟩ := R.retract X
  have hπ : π ≫ f = π ≫ g := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [← Category.assoc, ← Category.assoc]
    exact h _ ⟨e j⟩ _
  rw [← Category.id_comp f, ← Category.id_comp g, ← hiπ, Category.assoc, Category.assoc, hπ]

/-- The tensor powers of `V` coseparate the morphisms of `Rep(S_t)`: two morphisms `X ⟶ Y` that
agree before every morphism `Y ⟶ V^{⊗n}` are equal. -/
theorem DeligneCategory.isCoseparating_tensorPow :
    (ObjectProperty.ofObj (tensorPow R.V)).IsCoseparating := by
  intro X Y f g h
  obtain ⟨r, e, i, π, hiπ⟩ := R.retract Y
  have hi : f ≫ i = g ≫ i := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Category.assoc, Category.assoc]
    exact h _ ⟨e j⟩ _
  rw [← Category.comp_id f, ← Category.comp_id g, ← hiπ, ← Category.assoc, ← Category.assoc, hi]

/-- There are finitely many partition diagrams `[n] → [m]`. -/
theorem PartitionDiagram.finite (n m : ℕ) : Finite (PartitionDiagram n m) :=
  Finite.of_injective (fun (r : PartitionDiagram n m) a b => (r a b : Prop)) fun _ _ h =>
    Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)

/-- The morphism spaces of `Rep(S_t)` are finite-dimensional: `X` and `Y` are summands of sums
of tensor powers of `V`, between which the morphisms have the finite bases of diagrams. -/
theorem DeligneCategory.finiteDimensional_hom (X Y : R.D) : FiniteDimensional k (X ⟶ Y) := by
  obtain ⟨r, e, i, π, hiπ⟩ := R.retract X
  obtain ⟨r', e', i', π', hiπ'⟩ := R.retract Y
  have hfin : ∀ n m, Module.Finite k (tensorPow R.V n ⟶ tensorPow R.V m) := fun n m =>
    haveI := PartitionDiagram.finite n m
    Module.Finite.of_basis (R.basis n m)
  let φ : (X ⟶ Y) →ₗ[k]
      (∀ (j : Fin r) (l : Fin r'), tensorPow R.V (e j) ⟶ tensorPow R.V (e' l)) :=
    { toFun := fun f j l => biproduct.ι (fun j => tensorPow R.V (e j)) j ≫ π ≫ f ≫ i' ≫
        biproduct.π (fun l => tensorPow R.V (e' l)) l
      map_add' := fun f g => by
        funext j l
        simp only [Preadditive.add_comp, Preadditive.comp_add, Pi.add_apply]
      map_smul' := fun c f => by
        funext j l
        simp only [Linear.smul_comp, Linear.comp_smul, Pi.smul_apply, RingHom.id_apply] }
  refine Module.Finite.of_injective φ ((injective_iff_map_eq_zero φ).2 fun f hf => ?_)
  have h0 : π ≫ f ≫ i' = 0 := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun l => ?_
    have h : biproduct.ι (fun j => tensorPow R.V (e j)) j ≫ π ≫ f ≫ i' ≫
        biproduct.π (fun l => tensorPow R.V (e' l)) l = 0 := congrFun (congrFun hf j) l
    simpa only [Category.assoc, comp_zero, zero_comp] using h
  calc f = (i ≫ π) ≫ f ≫ i' ≫ π' := by rw [hiπ, hiπ', Category.id_comp, Category.comp_id]
    _ = i ≫ (π ≫ f ≫ i') ≫ π' := by simp only [Category.assoc]
    _ = 0 := by rw [h0, zero_comp, comp_zero]

/-- The printed construction is a model: over a field in `Type (max 1 w)`, the Karoubi envelope
of the additive envelope of the partition category `P(t)` (`DeligneCategory.Pre k t`: objects
`[m]`, morphisms the combinations of partition diagrams, a closed component worth `t`) carries a
structure `DeligneCategory k t`. -/
theorem DeligneCategory.exists_D_eq_karoubi_mat_pre (k : Type (max 1 w)) [Field k] (t : k) :
    ∃ R : DeligneCategory.{max 1 w, max 1 w} k t,
      R.D = Idempotents.Karoubi (Mat_ (DeligneCategory.Pre k t)) :=
  ⟨CategoryTheory.DeligneCategory.ofPartitionCategory.{w} k t,
    CategoryTheory.DeligneCategory.ofPartitionCategory_D k t⟩

/-- The identity of `V^{⊗n}` is the basis vector of the identity diagram, the partition into the
pairs `{i, i'}`. -/
theorem DeligneCategory.basis_identity (n : ℕ) :
    R.basis n n (PartitionDiagram.identity n) = 𝟙 (tensorPow R.V n) :=
  CategoryTheory.DeligneCategory.basis_identity R n

/-- Every model is the printed construction: there is an equivalence from the Karoubi envelope of
the additive envelope of the partition category `P(t)` to `R.D`, additive, that sends the object
`[n]` to `V^{⊗n}` and a combination of diagrams to the same combination of the basis vectors, up
to a family of isomorphisms `e`. The objects of a model are thus the summands of sums of tensor
powers of `V`, and no others. -/
theorem DeligneCategory.exists_equivalence_karoubi_mat_pre :
    ∃ (F : Idempotents.Karoubi (Mat_ (DeligneCategory.Pre k t)) ⥤ R.D)
      (e : ∀ n : ℕ, F.obj ((Idempotents.toKaroubi _).obj ((Mat_.embedding _).obj ⟨n⟩)) ≅
        tensorPow R.V n),
      F.IsEquivalence ∧ F.Additive ∧ ∀ (n m : ℕ) (f : PartitionDiagram n m →₀ k),
        F.map ((Idempotents.toKaroubi _).map ((Mat_.embedding _).map
          (f : (⟨n⟩ : DeligneCategory.Pre k t) ⟶ ⟨m⟩))) =
          (e n).hom ≫ Finsupp.linearCombination k (R.basis n m) f ≫ (e m).inv :=
  CategoryTheory.DeligneCategory.exists_equivalence_envelope R

/-- `Rep(S_t)` exists for every field and every `t`: the construction above, carried from
`ULift k` to `k`. -/
theorem DeligneCategory.nonempty_of_field (k : Type w) [Field k] (t : k) :
    Nonempty (DeligneCategory.{w, max 1 w} k t) :=
  CategoryTheory.DeligneCategory.nonempty k t

/-- Inside the printed range: Deligne's category over `ℚ` at `t = 3` (it interpolates the
representations of `S₃`). -/
theorem DeligneCategory.nonempty_rat_three : Nonempty (DeligneCategory.{0, 1} ℚ 3) :=
  CategoryTheory.DeligneCategory.nonempty ℚ 3

/-- Deligne's category over `ℚ` at `t = 2`. -/
theorem DeligneCategory.nonempty_rat_two : Nonempty (DeligneCategory.{0, 1} ℚ 2) :=
  CategoryTheory.DeligneCategory.nonempty ℚ 2

/-- Outside the integers: Deligne's category over `ℚ` at `t = 1/2`, where no symmetric group
stands behind it. -/
theorem DeligneCategory.nonempty_rat_half : Nonempty (DeligneCategory.{0, 1} ℚ (1 / 2)) :=
  CategoryTheory.DeligneCategory.nonempty ℚ (1 / 2)

variable {R} (E : R.AbelianEnvelope)

/-- The embedding into the abelian envelope reflects isomorphisms (it is fully faithful). -/
theorem DeligneCategory.AbelianEnvelope.isIso_of_isIso_map {X Y : R.D} (f : X ⟶ Y)
    [IsIso (E.F.map f)] : IsIso f := by
  have := E.full; have := E.faithful
  exact isIso_of_fully_faithful E.F f

/-- If `F` only hits zero objects, the envelope is zero: every object is a quotient of an image. -/
theorem DeligneCategory.AbelianEnvelope.isZero_of_isZero_image
    (h : ∀ X : R.D, IsZero (E.F.obj X)) (Y : E.A) : IsZero Y := by
  obtain ⟨X, π, _⟩ := E.exists_epi Y
  exact IsZero.of_epi π (h X)

end Deligne

end CategoryTheory.MonoidalCategory.Sanity
