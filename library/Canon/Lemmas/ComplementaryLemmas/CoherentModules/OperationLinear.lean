import Canon.Lemmas.ComplementaryLemmas.CoherentModules.OperationUnit

/-!
# Functors that commute with operations in two variables

A functor over `𝒜` that preserves cocartesian arrows carries the pair of two variables to such a
pair, so it commutes with the tensor product; the comparison respects the associators and the units.

## Main results

* `ComplementaryLemmas.CoherentModules.Operation.exists_isLinear`: the comparison.
* `ComplementaryLemmas.CoherentModules.Operation.isLinear_associator`,
  `ComplementaryLemmas.CoherentModules.Operation.isLinear_unit`: its two laws.
-/

universe v w v' w' u

open CategoryTheory InfinityCat InfinityCat.HomotopyAction

namespace ComplementaryLemmas

namespace CoherentModules

variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒳 : Type w'} [Category.{v'} 𝒳]

namespace Operation

variable {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} {a : 𝒜} {m y : 𝒳} {j : ℕ}

section Linear

variable {𝒩 : Type w'} [Category.{v'} 𝒩] {R' : 𝒩 ⥤ 𝒜} (F : 𝒳 ⥤ 𝒩)

variable (q j) in
/-- The comparison of the image of a value with the value at the image. -/
structure IsLinear {y' : 𝒩} (E : Operation (F ⋙ R') a m y) (E' : Operation R' a (F.obj m) y')
    (η : F.obj y ⟶ y') : Prop where
  isOver : IsOver (R' ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) η
  comp_eq : ∀ {V : 𝒳} {n : ℕ} {i : Fin (n + 1)} {μ : Fin (j + 1) → Fin (n + 1)}
    {f : R'.obj (F.obj V) ⟶ a} {g : V ⟶ m} {h : V ⟶ y} {h' : F.obj V ⟶ y'},
      IsOver q ![i, μ 0] f → IsOver ((F ⋙ R') ⋙ q) μ g → E.Value f g h →
        E'.Value f (F.map g) h' → F.map h ≫ η = h'

variable {F}

/-- The image of an arrow over a map lies over it. -/
theorem isOver_functor_map {V W : 𝒳} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W}
    (h : IsOver ((F ⋙ R') ⋙ q) θ φ) : IsOver (R' ⋙ q) θ (F.map φ) :=
  isOver_map (q := R' ⋙ q) (R := F) h

variable (hF : ∀ {V W : 𝒳} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W},
  IsCoOver ((F ⋙ R') ⋙ q) θ φ → IsCoOver (R' ⋙ q) θ (F.map φ))
include hF

/-- The comparison exists. -/
theorem exists_isLinear (hR' : HasPairs q R' j) {y' : 𝒩}
    {E : Operation (F ⋙ R') a m y} {E' : Operation R' a (F.obj m) y'} (hE : E.IsTensor q j)
    (hE' : E'.IsTensor q j) : ∃ η : F.obj y ⟶ y', IsIso η ∧ IsLinear q j F E E' η := by
  have hl : IsCoOver q ![0, inr 1 j 0] E.left := hE.left.congr (by intro i; fin_cases i <;> rfl)
  obtain ⟨h', hh'⟩ := hE'.exists_value hR' hl.isOver (hF hE.right).isOver
  have hc := hE'.isCoOver_value hR' hl (hF hE.right) hh'
  have hc' := (hF hE.value).congr (θ₁ := Fin.cons 0 fun k => inr 1 j k.succ)
    (Fin.cases rfl fun i => Fin.ext (by simp [inr]; omega))
  obtain ⟨η, hη, e⟩ := hc'.exists_fac hc.isOver (monotone_id (α := Fin (j + 1))) fun _ => rfl
  have hη' : IsCoOver (R' ⋙ q) id η := hc'.of_comp (by rwa [e]) hη fun _ => rfl
  refine ⟨η, hη'.isIso, hη, fun {V n i μ f g h h''} hf hg hh hh'' => ?_⟩
  obtain ⟨k, rfl, rfl, rfl⟩ := hh
  rw [F.map_comp, Category.assoc, e]
  refine hE'.value_unique hR' (hh'.comp (F.map k)) ?_
  rwa [← F.map_comp]

/-- An arrow through which the values at some object with cocartesian arrows factor is the
comparison. -/
theorem isLinear_of_comp_eq (hR : HasPairs q (F ⋙ R') j) (hR' : HasPairs q R' j) {y' : 𝒩}
    {E : Operation (F ⋙ R') a m y} {E' : Operation R' a (F.obj m) y'} (hE : E.IsTensor q j)
    (hE' : E'.IsTensor q j) {V : 𝒳} {n : ℕ} {i : Fin (n + 1)} {μ : Fin (j + 1) → Fin (n + 1)}
    {f : R'.obj (F.obj V) ⟶ a} {g : V ⟶ m} {h : V ⟶ y} {h' : F.obj V ⟶ y'}
    (hf : IsCoOver q ![i, μ 0] f) (hg : IsCoOver ((F ⋙ R') ⋙ q) μ g) (hh : E.Value f g h)
    (hh' : E'.Value f (F.map g) h') {η : F.obj y ⟶ y'}
    (hη : IsOver (R' ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) η) (e : F.map h ≫ η = h') :
    IsLinear q j F E E' η := by
  obtain ⟨η', -, hη'⟩ := exists_isLinear hF hR' hE hE'
  rwa [(hF (hE.isCoOver_value hR hf hg hh)).hom_ext hη hη'.isOver
    (e.trans (hη'.comp_eq hf.isOver hg.isOver hh hh').symm)]

/-- The comparison respects the associators. -/
theorem isLinear_associator {b ab : 𝒜} {x z : 𝒳} {x' y' z' z'' : 𝒩} (hR : HasPairs q (F ⋙ R') j)
    (hR' : HasPairs q R' j) {P : Operation (𝟭 𝒜) a b ab}
    {E₁ : Operation (F ⋙ R') ab m x} {E₂ : Operation (F ⋙ R') b m y}
    {E₃ : Operation (F ⋙ R') a y z} {E₁' : Operation R' ab (F.obj m) x'}
    {E₂' : Operation R' b (F.obj m) y'} {E₃' : Operation R' a y' z'}
    {E₃'' : Operation R' a (F.obj y) z''} (hP : P.IsTensor q 1) (h₁ : E₁.IsTensor q j)
    (h₂ : E₂.IsTensor q j) (h₃ : E₃.IsTensor q j) (h₁' : E₁'.IsTensor q j) (h₂' : E₂'.IsTensor q j)
    (h₃' : E₃'.IsTensor q j) (h₃'' : E₃''.IsTensor q j) {β : x ⟶ z} {β' : x' ⟶ z'}
    {η₁ : F.obj x ⟶ x'} {η₂ : F.obj y ⟶ y'} {η₃ : F.obj z ⟶ z''} {γ : z'' ⟶ z'}
    (hβ : IsAssociator q j P E₁ E₂ E₃ β) (hβ' : IsAssociator q j P E₁' E₂' E₃' β')
    (hη₁ : IsLinear q j F E₁ E₁' η₁) (hη₂ : IsLinear q j F E₂ E₂' η₂)
    (hη₃ : IsLinear q j F E₃ E₃'' η₃) (hγ : IsMap q j E₃'' E₃' (𝟙 a) η₂ γ) :
    F.map β ≫ η₃ ≫ γ = η₁ ≫ β' := by
  obtain ⟨V, l, ρ, u, v, w, hl, hρ, hu, hv, hw, hu', hw'⟩ :=
    exists_triple hR hP h₁ h₂ h₃ h₁.right.isOver.target
  have ha : IsCoOver q ![0, 1] (l ≫ P.left) := hl.comp hP.left (by intro i; fin_cases i <;> rfl)
  have hb : IsCoOver q ![1, inr 2 j 0] (l ≫ P.right) :=
    hl.comp hP.right (by intro i; fin_cases i <;> rfl)
  have hab : IsCoOver q ![0, inr 2 j 0] (l ≫ P.value) :=
    hl.comp hP.value (by intro i; fin_cases i <;> rfl)
  have hPv : P.Value (l ≫ P.left) (l ≫ P.right) (l ≫ P.value) := ⟨l, rfl, rfl, rfl⟩
  have hvC := h₂.isCoOver_value hR hb hρ hv
  obtain ⟨u₁, hu₁⟩ := h₁'.exists_value hR' hab.isOver (hF hρ).isOver
  obtain ⟨v₁, hv₁⟩ := h₂'.exists_value hR' hb.isOver (hF hρ).isOver
  have hv₁C := h₂'.isCoOver_value hR' hb (hF hρ) hv₁
  obtain ⟨w₁, hw₁⟩ := h₃'.exists_value hR' (μ := Fin.cons 1 fun k => inr 2 j k.succ) ha.isOver
    hv₁C.isOver
  obtain ⟨w₂, hw₂⟩ := h₃''.exists_value hR' (μ := Fin.cons 1 fun k => inr 2 j k.succ) ha.isOver
    (hF hvC).isOver
  have e₁ := hη₁.comp_eq hab.isOver hρ.isOver hu hu₁
  have e₂ := hη₂.comp_eq hb.isOver hρ.isOver hv hv₁
  have e₃ := hη₃.comp_eq (μ := Fin.cons 1 fun k => inr 2 j k.succ) ha.isOver hvC.isOver hw hw₂
  have e₄ := hβ.comp_eq ha.isOver hb.isOver hρ.isOver hPv hu hv hw
  have e₅ := hβ'.comp_eq ha.isOver hb.isOver (hF hρ).isOver hPv hu₁ hv₁ hw₁
  have hw₂' := hw₂.map hγ
  rw [e₂, Category.comp_id] at hw₂'
  refine (hF hu').hom_ext ((isOver_functor_map hβ.isOver).comp
    (hη₃.isOver.comp hγ.isOver fun _ => rfl) fun _ => rfl)
    (hη₁.isOver.comp hβ'.isOver fun _ => rfl) ?_
  rw [← Category.assoc, ← F.map_comp, e₄, ← Category.assoc, e₃, ← Category.assoc, e₁, e₅,
    h₃'.value_unique hR' hw₂' hw₁]

/-- The comparison respects the units. -/
theorem isLinear_unit {z e : 𝒜} {ν : z ⟶ e} (hz : HasEmpty q) (hR : HasPairs q (F ⋙ R') j)
    (hR' : HasPairs q R' j) (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν) {y' : 𝒩}
    {E : Operation (F ⋙ R') e m y} {E' : Operation R' e (F.obj m) y'} (hE : E.IsTensor q j)
    (hE' : E'.IsTensor q j) {l : y ⟶ m} {l' : y' ⟶ F.obj m} {η : F.obj y ⟶ y'}
    (hl : IsLeftUnit q j ν E l) (hl' : IsLeftUnit q j ν E' l') (hη : IsLinear q j F E E' η) :
    F.map l = η ≫ l' := by
  have hm := hE.right.isOver.target
  obtain ⟨k, hk⟩ := hz.exists_hom hm hν.isOver.source 0
  have hkν : IsCoOver q (![0, 0] : Fin 2 → Fin (j + 1)) (k ≫ ν) :=
    hk.comp hν (by intro i; fin_cases i <;> rfl)
  have hid : IsCoOver ((F ⋙ R') ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) (𝟙 m) :=
    (isOver_id hm).isCoOver
  obtain ⟨u, hu⟩ := hE.exists_value hR hkν.isOver hid.isOver
  obtain ⟨u', hu'⟩ := hE'.exists_value hR' hkν.isOver (hF hid).isOver
  have e₁ := hl.comp_eq hk.isOver hid.isOver hu
  have e₂ := hl'.comp_eq hk.isOver (hF hid).isOver hu'
  have e₃ := hη.comp_eq hkν.isOver hid.isOver hu hu'
  refine (hF (hE.isCoOver_value hR hkν hid hu)).hom_ext (isOver_functor_map hl.isOver)
    (hη.isOver.comp hl'.isOver fun _ => rfl) ?_
  rw [← F.map_comp, e₁, ← Category.assoc, e₃, e₂]

end Linear

end Operation

end CoherentModules

end ComplementaryLemmas
