import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Operation

/-!
# Units of operations in two variables over the simplex category

The unit of a monoidal infinity-category comes from an object over `[0]`.  Every object has exactly
one arrow to that object over each vertex, so the unit can be put between any two variables; the
unit constraints are the arrows through which the values with the unit factor.

## Main results

* `ComplementaryLemmas.CoherentModules.Operation.exists_isLeftUnit`,
  `ComplementaryLemmas.CoherentModules.Operation.exists_isRightUnit`: the unit constraints.
* `ComplementaryLemmas.CoherentModules.Operation.triangle`: the triangle.
-/

universe v w v' w' u

open CategoryTheory InfinityCat InfinityCat.HomotopyAction

namespace ComplementaryLemmas

namespace CoherentModules

variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒳 : Type w'} [Category.{v'} 𝒳]

/-- Segal's condition for the empty family: objects over `[0]` are terminal over each vertex. -/
structure HasEmpty (q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ) : Prop where
  exists_hom : ∀ {n : ℕ} {V z : 𝒜}, q.obj V = ordinal n → q.obj z = ordinal 0 →
    ∀ i : Fin (n + 1), ∃ k : V ⟶ z, IsCoOver q ![i] k
  hom_ext : ∀ {n : ℕ} {V z : 𝒜} {i : Fin (n + 1)} {k k' : V ⟶ z}, IsOver q ![i] k →
    IsOver q ![i] k' → k = k'

namespace Operation

variable {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} {R : 𝒳 ⥤ 𝒜} {a : 𝒜} {m y : 𝒳} {j : ℕ}

section Unit

variable {z e : 𝒜} (ν : z ⟶ e)

variable (q j) in
/-- The arrow from `e m` to `m`, for `e` the unit. -/
structure IsLeftUnit (E : Operation R e m y) (l : y ⟶ m) : Prop where
  isOver : IsOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) l
  comp_eq : ∀ {V : 𝒳} {n : ℕ} {μ : Fin (j + 1) → Fin (n + 1)} {k : R.obj V ⟶ z} {g : V ⟶ m}
    {u : V ⟶ y}, IsOver q ![μ 0] k → IsOver (R ⋙ q) μ g → E.Value (k ≫ ν) g u → u ≫ l = g

variable (q) in
/-- The arrow from `a e` to `a`, for `e` the unit. -/
structure IsRightUnit {ae : 𝒜} (P : Operation (𝟭 𝒜) a e ae) (ρ : ae ⟶ a) : Prop where
  isOver : IsOver q (id : Fin 2 → Fin 2) ρ
  comp_eq : ∀ {V : 𝒜} {n : ℕ} {i₀ i₁ : Fin (n + 1)} {k : V ⟶ z} {f : V ⟶ a}
    {u : V ⟶ ae}, IsOver q ![i₀, i₁] f → IsOver q ![i₁] k → P.Value f (k ≫ ν) u → u ≫ ρ = f

variable {ν}

/-- The left unit exists. -/
theorem exists_isLeftUnit (hz : HasEmpty q) (hR : HasPairs q R j)
    (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν)
    {E : Operation R e m y} (hE : E.IsTensor q j) (hm : (R ⋙ q).obj m = ordinal j) :
    ∃ l : y ⟶ m, IsIso l ∧ IsLeftUnit q j ν E l := by
  obtain ⟨k, hk⟩ := hz.exists_hom hm hν.isOver.source 0
  have hkν : IsCoOver q (![0, 0] : Fin 2 → Fin (j + 1)) (k ≫ ν) :=
    hk.comp hν (by intro i; fin_cases i <;> rfl)
  have hid : IsCoOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) (𝟙 m) := (isOver_id hm).isCoOver
  obtain ⟨u, hu⟩ := hE.exists_value hR hkν.isOver hid.isOver
  have hu' := (hE.isCoOver_value hR hkν hid hu).congr (θ₁ := id) (Fin.cases rfl fun _ => rfl)
  have := hu'.isIso
  refine ⟨inv u, inferInstance, ?_, fun {V n μ k' g u'} hk' hg hu'' => ?_⟩
  · obtain ⟨l, hl, e⟩ := hu'.exists_fac hid.isOver monotone_id fun _ => rfl
    rwa [← IsIso.eq_inv_of_hom_inv_id e]
  · have e : k' = R.map g ≫ k := hz.hom_ext hk' ((isOver_map hg).comp hk.isOver (by
      intro i; fin_cases i; rfl))
    have e' := hu.comp g
    rw [← Category.assoc, ← e, Category.comp_id] at e'
    rw [hE.value_unique hR hu'' e', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- An arrow through which the values at some object with a cocartesian arrow factor is a left
unit. -/
theorem isLeftUnit_of_comp_eq (hz : HasEmpty q) (hR : HasPairs q R j)
    (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν) {E : Operation R e m y} (hE : E.IsTensor q j)
    {V : 𝒳} {n : ℕ} {μ : Fin (j + 1) → Fin (n + 1)} {k : R.obj V ⟶ z} {g : V ⟶ m} {u : V ⟶ y}
    (hk : IsCoOver q ![μ 0] k) (hg : IsCoOver (R ⋙ q) μ g) (hu : E.Value (k ≫ ν) g u) {l : y ⟶ m}
    (hl : IsOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) l) (e : u ≫ l = g) :
    IsLeftUnit q j ν E l := by
  obtain ⟨l', -, hl'⟩ := exists_isLeftUnit hz hR hν hE hg.isOver.target
  have hkν : IsCoOver q ![μ 0, μ 0] (k ≫ ν) := hk.comp hν (by intro i; fin_cases i <;> rfl)
  rwa [(hE.isCoOver_value hR hkν hg hu).hom_ext hl hl'.isOver
    (e.trans (hl'.comp_eq hk.isOver hg.isOver hu).symm)]

/-- The right unit exists. -/
theorem exists_isRightUnit (hz : HasEmpty q) (hA : HasPairs q (𝟭 𝒜) 1)
    (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν) {ae : 𝒜} {P : Operation (𝟭 𝒜) a e ae}
    (hP : P.IsTensor q 1) :
    ∃ ρ : ae ⟶ a, IsIso ρ ∧ IsRightUnit q ν P ρ := by
  have ha : q.obj a = ordinal 1 := hP.left.isOver.target
  obtain ⟨k, hk⟩ := hz.exists_hom ha hν.isOver.source 1
  have hkν : IsCoOver q (![1, 1] : Fin 2 → Fin 2) (k ≫ ν) :=
    hk.comp hν (by intro i; fin_cases i <;> rfl)
  have hid : IsCoOver q (id : Fin 2 → Fin 2) (𝟙 a) := (isOver_id ha).isCoOver
  have hid' : IsCoOver q (![0, 1] : Fin 2 → Fin 2) (𝟙 a) :=
    hid.congr (by intro i; fin_cases i <;> rfl)
  obtain ⟨u, hu⟩ := hP.exists_value hA (μ := ![1, 1]) hid'.isOver hkν.isOver
  have hu' := (hP.isCoOver_value hA (μ := ![1, 1]) hid' hkν hu).congr (θ₁ := id)
    (by intro i; fin_cases i <;> rfl)
  have := hu'.isIso
  refine ⟨inv u, inferInstance, ?_, fun {V n i₀ i₁ k' f u'} hf hk' hu'' => ?_⟩
  · obtain ⟨l, hl, e⟩ := hu'.exists_fac hid.isOver monotone_id fun _ => rfl
    rwa [← IsIso.eq_inv_of_hom_inv_id e]
  · have e : k' = f ≫ k := hz.hom_ext hk' (hf.comp hk.isOver (by intro i; fin_cases i; rfl))
    have e' : P.Value (f ≫ 𝟙 a) (f ≫ k ≫ ν) (f ≫ u) := hu.comp f
    rw [← Category.assoc, ← e, Category.comp_id] at e'
    rw [hP.value_unique hA hu'' e', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- An arrow through which the values at some object with a cocartesian arrow factor is a right
unit. -/
theorem isRightUnit_of_comp_eq (hz : HasEmpty q) (hA : HasPairs q (𝟭 𝒜) 1)
    (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν) {ae : 𝒜} {P : Operation (𝟭 𝒜) a e ae}
    (hP : P.IsTensor q 1) {V : 𝒜} {n : ℕ} {i₀ i₁ : Fin (n + 1)} {k : V ⟶ z} {f : V ⟶ a}
    {u : V ⟶ ae} (hf : IsCoOver q ![i₀, i₁] f) (hk : IsCoOver q ![i₁] k)
    (hu : P.Value f (k ≫ ν) u) {ρ : ae ⟶ a} (hρ : IsOver q (id : Fin 2 → Fin 2) ρ)
    (e : u ≫ ρ = f) : IsRightUnit q ν P ρ := by
  obtain ⟨ρ', -, hρ'⟩ := exists_isRightUnit hz hA hν hP
  have hkν : IsCoOver q ![i₁, i₁] (k ≫ ν) := hk.comp hν (by intro i; fin_cases i <;> rfl)
  rwa [(hP.isCoOver_value hA (μ := ![i₁, i₁]) hf hkν hu).hom_ext hρ hρ'.isOver
    (e.trans (hρ'.comp_eq hf.isOver hk.isOver hu).symm)]

/-- The triangle. -/
theorem triangle (hz : HasEmpty q) (hA : HasPairs q (𝟭 𝒜) 1) (hR : HasPairs q R j)
    (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν) {ae : 𝒜} {em x am : 𝒳}
    {P : Operation (𝟭 𝒜) a e ae} {E₁ : Operation R ae m x} {E₂ : Operation R e m em}
    {E₃ : Operation R a em y} {E : Operation R a m am} (hP : P.IsTensor q 1)
    (h₁ : E₁.IsTensor q j) (h₂ : E₂.IsTensor q j) (h₃ : E₃.IsTensor q j) (hE : E.IsTensor q j)
    {β : x ⟶ y} {ρ : ae ⟶ a} {l : em ⟶ m} {γ : x ⟶ am} {δ : y ⟶ am}
    (hβ : IsAssociator q j P E₁ E₂ E₃ β) (hρ : IsRightUnit q ν P ρ) (hl : IsLeftUnit q j ν E₂ l)
    (hγ : IsMap q j E₁ E ρ (𝟙 m) γ) (hδ : IsMap q j E₃ E (𝟙 a) l δ) : γ = β ≫ δ := by
  obtain ⟨V, fa, fm, hfa, hfm⟩ := hR.exists_pair (n := 1) a m hP.left.isOver.target
    h₁.right.isOver.target
  have hfa' : IsCoOver q ![0, 1] fa := hfa.congr (by intro i; fin_cases i <;> rfl)
  obtain ⟨k, hk⟩ := hz.exists_hom hfa.isOver.source hν.isOver.source (inr 1 j 0)
  have hkν : IsCoOver q ![inr 1 j 0, inr 1 j 0] (k ≫ ν) :=
    hk.comp hν (by intro i; fin_cases i <;> rfl)
  obtain ⟨fae, hae⟩ := hP.exists_value hA (μ := ![inr 1 j 0, inr 1 j 0]) hfa'.isOver hkν.isOver
  have hae' : IsCoOver q ![0, inr 1 j 0] fae :=
    (hP.isCoOver_value hA (μ := ![inr 1 j 0, inr 1 j 0]) hfa' hkν hae).congr
      (by intro i; fin_cases i <;> rfl)
  obtain ⟨u, hu⟩ := h₁.exists_value hR hae'.isOver hfm.isOver
  obtain ⟨v, hv⟩ := h₂.exists_value hR hkν.isOver hfm.isOver
  have hv' := h₂.isCoOver_value hR hkν hfm hv
  obtain ⟨w, hw⟩ := h₃.exists_value hR (μ := Fin.cons (inr 1 j 0) fun k => inr 1 j k.succ)
    hfa'.isOver hv'.isOver
  have e₁ := hβ.comp_eq hfa'.isOver hkν.isOver hfm.isOver hae hu hv hw
  have e₂ := hρ.comp_eq hfa'.isOver hk.isOver hae
  have e₃ := hl.comp_eq hk.isOver hfm.isOver hv
  have hu' := hu.map hγ
  have hw' := hw.map hδ
  rw [e₂, Category.comp_id] at hu'
  rw [e₃, Category.comp_id] at hw'
  refine (h₁.isCoOver_value hR hae' hfm hu).hom_ext hγ.isOver
    (hβ.isOver.comp hδ.isOver fun _ => rfl) ?_
  rw [← Category.assoc, e₁, hE.value_unique hR hu' hw']

end Unit


end Operation

end CoherentModules

end ComplementaryLemmas
