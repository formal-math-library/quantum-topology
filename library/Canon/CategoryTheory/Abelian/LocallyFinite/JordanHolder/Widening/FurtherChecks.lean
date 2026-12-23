import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Mathlib.Order.JordanHolder

universe v u

namespace CategoryTheory

open Limits

namespace JordanHolderTheorem

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- A step of a Jordan–Hölder series is strict: a simple quotient `B / A` forces `A ≠ B`.
Catalogue: qt-def-composition-series-multiplicity. -/
theorem ne_of_simple {A B : Subobject X} (h : A ≤ B)
    (hs : Simple (cokernel (Subobject.ofLE A B h))) : A ≠ B := by
  rintro rfl
  have : Epi (Subobject.ofLE A A h) := by rw [Subobject.ofLE_refl]; infer_instance
  exact @Simple.not_isZero _ _ _ _ hs (isZero_cokernel_of_epi _)

/-- A morphism out of `A ⊔ B` that vanishes on `A` and on `B` is zero.
Catalogue: qt-def-composition-series-multiplicity. -/
theorem eq_zero_of_sup {A B : Subobject X} {K : C} (g : ((A ⊔ B : Subobject X) : C) ⟶ K)
    (hA : Subobject.ofLE A (A ⊔ B) le_sup_left ≫ g = 0)
    (hB : Subobject.ofLE B (A ⊔ B) le_sup_right ≫ g = 0) : g = 0 := by
  have hle : A ⊔ B ≤ Subobject.mk (kernel.ι g ≫ (A ⊔ B).arrow) := by
    refine sup_le (Subobject.le_mk_of_comm (kernel.lift g _ hA) ?_)
      (Subobject.le_mk_of_comm (kernel.lift g _ hB) ?_)
    · simp
    · simp
  have h' : Subobject.ofLEMk _ _ hle ≫ kernel.ι g = 𝟙 _ := by
    rw [← cancel_mono (A ⊔ B).arrow]
    simp
  rw [← Category.id_comp g, ← h', Category.assoc, kernel.condition, comp_zero]

/-- If `A ≤ W ≤ B` and the quotient `B / A` is simple, then `W = A` or `W = B`.
Catalogue: qt-def-composition-series-multiplicity. -/
theorem eq_or_eq_of_simple {A W B : Subobject X} (h₁ : A ≤ W) (h₂ : W ≤ B)
    (hs : Simple (cokernel (Subobject.ofLE A B (h₁.trans h₂)))) : W = A ∨ W = B := by
  by_cases hf : Subobject.ofLE W B h₂ ≫ cokernel.π (Subobject.ofLE A B (h₁.trans h₂)) = 0
  · left
    refine le_antisymm (Subobject.le_of_comm (Abelian.monoLift _ _ hf) ?_) h₁
    rw [← Subobject.ofLE_arrow (h₁.trans h₂), ← Category.assoc, Abelian.monoLift_comp,
      Subobject.ofLE_arrow]
  · right
    have : Epi (Subobject.ofLE W B h₂ ≫ cokernel.π (Subobject.ofLE A B (h₁.trans h₂))) :=
      epi_of_nonzero_to_simple hf
    have hx : Subobject.ofLE A B (h₁.trans h₂) ≫ cokernel.π (Subobject.ofLE W B h₂) = 0 := by
      rw [← Subobject.ofLE_comp_ofLE A W B h₁ h₂, Category.assoc, cokernel.condition, comp_zero]
    have hd : cokernel.desc _ _ hx = 0 := by
      rw [← cancel_epi (Subobject.ofLE W B h₂ ≫ cokernel.π (Subobject.ofLE A B (h₁.trans h₂))),
        Category.assoc, cokernel.π_desc, cokernel.condition, comp_zero]
    have hc : cokernel.π (Subobject.ofLE W B h₂) = 0 := by
      rw [← cokernel.π_desc _ _ hx, hd, comp_zero]
    have : Epi (Subobject.ofLE W B h₂) := Abelian.epi_of_cokernel_π_eq_zero _ hc
    have : IsIso (Subobject.ofLE W B h₂) := isIso_of_mono_of_epi _
    refine le_antisymm h₂ (Subobject.le_of_comm (inv (Subobject.ofLE W B h₂)) ?_)
    rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow]

/-- The second isomorphism theorem for subobjects: `B / (A ⊓ B) ≅ (A ⊔ B) / A`.
Catalogue: qt-def-composition-series-multiplicity. -/
noncomputable def secondIso (A B : Subobject X) :
    cokernel (Subobject.ofLE (A ⊓ B) B inf_le_right) ≅
      cokernel (Subobject.ofLE A (A ⊔ B) le_sup_left) := by
  let π := cokernel.π (Subobject.ofLE A (A ⊔ B) le_sup_left)
  let φ := Subobject.ofLE B (A ⊔ B) le_sup_right ≫ π
  have : Epi φ := Preadditive.epi_of_cancel_zero _ fun {R} g hg => by
    have h0 : π ≫ g = 0 := eq_zero_of_sup (π ≫ g) (by simp [π]) (by simpa [φ] using hg)
    rw [← cancel_epi π, h0, comp_zero]
  have w : Subobject.ofLE (A ⊓ B) B inf_le_right ≫ φ = 0 := by
    simp only [φ, π]
    rw [← Category.assoc, Subobject.ofLE_comp_ofLE,
      ← Subobject.ofLE_comp_ofLE (A ⊓ B) A (A ⊔ B) inf_le_left le_sup_left, Category.assoc,
      cokernel.condition, comp_zero]
  have hl : IsLimit (KernelFork.ofι (Subobject.ofLE (A ⊓ B) B inf_le_right) w) :=
    KernelFork.IsLimit.ofι' _ w fun {T} k hk => by
      have hk' : (k ≫ Subobject.ofLE B (A ⊔ B) le_sup_right) ≫ π = 0 := by
        simpa [φ] using hk
      have hm := Abelian.monoLift_comp _ _ hk'
      have hA : k ≫ B.arrow = Abelian.monoLift _ _ hk' ≫ A.arrow := by
        rw [← Subobject.ofLE_arrow (le_sup_left : A ≤ A ⊔ B), ← Category.assoc, hm,
          Category.assoc, Subobject.ofLE_arrow]
      have hf : (A ⊓ B).Factors (k ≫ B.arrow) := (Subobject.inf_factors _).2
        ⟨hA ▸ Subobject.factors_comp_arrow _, Subobject.factors_comp_arrow _⟩
      refine ⟨(A ⊓ B).factorThru (k ≫ B.arrow) hf, ?_⟩
      rw [← cancel_mono B.arrow, Category.assoc, Subobject.ofLE_arrow,
        Subobject.factorThru_arrow]
  exact (cokernelIsCokernel _).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel (f := φ) _ hl)

/-- The second isomorphism theorem as a transfer of simplicity, with `A ⊓ B` and `A ⊔ B` given
up to equality. Catalogue: qt-def-composition-series-multiplicity. -/
theorem simple_of_simple_sup (A B M S : Subobject X) (hM : M = A ⊓ B) (hS : S = A ⊔ B)
    (h₁ : M ≤ B) (h₂ : A ≤ S) (hs : Simple (cokernel (Subobject.ofLE A S h₂))) :
    Simple (cokernel (Subobject.ofLE M B h₁)) := by
  subst hM hS
  exact Simple.of_iso (secondIso A B)

variable (X) in
/-- The subobjects of `X`, with `A ⋖ B` read as `A ≤ B` with simple quotient `B / A`, form a
Jordan–Hölder lattice. Catalogue: qt-def-composition-series-multiplicity. -/
@[instance_reducible]
noncomputable def jordanHolderLattice : JordanHolderLattice (Subobject X) where
  IsMaximal A B := (A, B) ∈ Subobject.simpleQuotientRel X
  lt_of_isMaximal := by
    rintro A B ⟨h, hs⟩
    exact lt_of_le_of_ne h (ne_of_simple h hs)
  sup_eq_of_isMaximal := by
    rintro A B D ⟨hA, hsA⟩ ⟨hB, hsB⟩ hne
    rcases eq_or_eq_of_simple (le_sup_left : A ≤ A ⊔ B) (sup_le hA hB) hsA with h | h
    · have hBA : B ≤ A := le_sup_right.trans h.le
      rcases eq_or_eq_of_simple hBA hA hsB with h' | h'
      · exact absurd h' hne
      · exact absurd h' (ne_of_simple hA hsA)
    · exact h
  isMaximal_inf_left_of_isMaximal_sup := by
    rintro A B - ⟨hB, hsB⟩
    exact ⟨inf_le_left,
      simple_of_simple_sup B A (A ⊓ B) (A ⊔ B) (inf_comm A B) (sup_comm A B) _ hB hsB⟩

/-- Jordan–Hölder (EGNO Theorem 1.5.4): any two Jordan–Hölder series of `X` have the same
multiplicity of every object `Y`. Catalogue: qt-def-composition-series-multiplicity. -/
theorem multiplicity_eq (s t : JordanHolderSeries X) (Y : C) :
    s.multiplicity Y = t.multiplicity Y := by
  let := jordanHolderLattice X
  let s' : CompositionSeries (Subobject X) := ⟨s.length, s.toFun, fun i => s.step i⟩
  let t' : CompositionSeries (Subobject X) := ⟨t.length, t.toFun, fun i => t.step i⟩
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s' t'
    (s.head_eq_bot.trans t.head_eq_bot.symm) (s.last_eq_top.trans t.last_eq_top.symm)
  let r : Subobject X × Subobject X → Subobject X × Subobject X → Prop := fun p q =>
    ∀ Z : C, (∃ h : p.1 ≤ p.2, Nonempty (cokernel (Subobject.ofLE _ _ h) ≅ Z)) ↔
      (∃ h : q.1 ≤ q.2, Nonempty (cokernel (Subobject.ofLE _ _ h) ≅ Z))
  have key : ∀ i, Nonempty (s.factor i ≅ Y) ↔ Nonempty (t.factor (e i) ≅ Y) := fun i => by
    have hr := JordanHolderLattice.Iso.rel r (fun _ => Iff.rfl) (fun h Z => (h Z).symm)
      (fun h h' Z => (h Z).trans (h' Z))
      (fun {A B} _ Z => ⟨fun ⟨_, ⟨f⟩⟩ => ⟨inf_le_right, ⟨secondIso A B ≪≫ f⟩⟩,
        fun ⟨_, ⟨f⟩⟩ => ⟨le_sup_left, ⟨(secondIso A B).symm ≪≫ f⟩⟩⟩) (he i) Y
    constructor
    · rintro ⟨f⟩
      obtain ⟨_, ⟨g⟩⟩ := hr.1 ⟨(s.step i).fst, ⟨f⟩⟩
      exact ⟨g⟩
    · rintro ⟨g⟩
      obtain ⟨_, ⟨f⟩⟩ := hr.2 ⟨(t.step (e i)).fst, ⟨g⟩⟩
      exact ⟨f⟩
  exact Nat.card_congr (e.subtypeEquiv key)

end JordanHolderTheorem

/-- `[X:Y]` does not depend on the series (EGNO Theorem 1.5.4): for every Jordan–Hölder series
`s` of `X`, `compositionMultiplicity X Y = s.multiplicity Y`.
Catalogue: qt-def-composition-series-multiplicity. -/
theorem compositionMultiplicity_eq_multiplicity {C : Type u} [Category.{v} C] [Abelian C]
    {X : C} (s : JordanHolderSeries X) (Y : C) :
    compositionMultiplicity X Y = s.multiplicity Y :=
  le_antisymm (iInf_le (fun t : JordanHolderSeries X => (t.multiplicity Y : ℕ∞)) s)
    (le_iInf fun t => by rw [JordanHolderTheorem.multiplicity_eq t s Y])

end CategoryTheory
