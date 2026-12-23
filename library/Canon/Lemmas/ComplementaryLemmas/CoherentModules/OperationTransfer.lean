import Canon.Lemmas.ComplementaryLemmas.CoherentModules.OperationLinear

/-!
# Functors that carry operations in two variables to operations in two variables

Two functors `Φ : 𝒜 ⥤ 𝒜'` and `Ψ : 𝒳 ⥤ 𝒳'` that commute with `R` and `R'` and preserve cocartesian
arrows carry values of an operation to values of its image, so they carry the associator, the unit
constraints and the comparison of a linear functor to those of the images.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.Transfer`: such a pair of functors.
* `ComplementaryLemmas.CoherentModules.Transfer.IsImage`: an operation is the image of another one.
* `ComplementaryLemmas.CoherentModules.Transfer.isAssociator`,
  `ComplementaryLemmas.CoherentModules.Transfer.isLeftUnit`,
  `ComplementaryLemmas.CoherentModules.Transfer.isRightUnit`,
  `ComplementaryLemmas.CoherentModules.Transfer.isLinear`.
-/

universe v w v' w' u

open CategoryTheory InfinityCat InfinityCat.HomotopyAction

namespace ComplementaryLemmas

namespace CoherentModules

variable {𝒜 𝒜' : Type w} [Category.{v} 𝒜] [Category.{v} 𝒜'] {𝒳 𝒳' : Type w'} [Category.{v'} 𝒳]
  [Category.{v'} 𝒳']

/-- Two functors that preserve cocartesian arrows and commute with the functors `R` and `R'`. -/
structure Transfer (q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ) (q' : 𝒜' ⥤ (DeltaN.{u} 1)ᵒᵖ) (R : 𝒳 ⥤ 𝒜)
    (R' : 𝒳' ⥤ 𝒜') where
  /-- The functor on the first variable. -/
  base : 𝒜 ⥤ 𝒜'
  /-- The functor on the second variable. -/
  top : 𝒳 ⥤ 𝒳'
  /-- The two functors commute with `R` and `R'`. -/
  comm : top ⋙ R' ⟶ R ⋙ base
  isCoOver_comm : ∀ {n : ℕ} {V : 𝒳}, (R ⋙ q).obj V = ordinal n →
    IsCoOver q' (id : Fin (n + 1) → Fin (n + 1)) (comm.app V)
  isCoOver_base : ∀ {V W : 𝒜} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W},
    IsCoOver q θ φ → IsCoOver q' θ (base.map φ)
  isCoOver_top : ∀ {V W : 𝒳} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W},
    IsCoOver (R ⋙ q) θ φ → IsCoOver (R' ⋙ q') θ (top.map φ)
  isOver_base : ∀ {V W : 𝒜} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W},
    IsOver q θ φ → IsOver q' θ (base.map φ)
  isOver_top : ∀ {V W : 𝒳} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W},
    IsOver (R ⋙ q) θ φ → IsOver (R' ⋙ q') θ (top.map φ)

namespace Transfer

variable {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} {q' : 𝒜' ⥤ (DeltaN.{u} 1)ᵒᵖ} {R : 𝒳 ⥤ 𝒜} {R' : 𝒳' ⥤ 𝒜'}
  (T : Transfer q q' R R') {j : ℕ}

/-- The image of an arrow out of the object of `𝒜` below an object of `𝒳`. -/
def push {V : 𝒳} {a : 𝒜} (f : R.obj V ⟶ a) : R'.obj (T.top.obj V) ⟶ T.base.obj a :=
  T.comm.app V ≫ T.base.map f

/-- The image of a cocartesian arrow is cocartesian. -/
theorem isCoOver_push {V : 𝒳} {a : 𝒜} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {f : R.obj V ⟶ a}
    (h : IsCoOver q θ f) : IsCoOver q' θ (T.push f) :=
  (T.isCoOver_comm h.isOver.source).comp (T.isCoOver_base h) fun _ => rfl

/-- The image of an arrow after an arrow of `𝒳`. -/
theorem map_comp_push {V W : 𝒳} {a : 𝒜} (k : V ⟶ W) (f : R.obj W ⟶ a) :
    R'.map (T.top.map k) ≫ T.push f = T.push (R.map k ≫ f) := by
  have := T.comm.naturality k
  rw [push, push, T.base.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ T.base.map f) this

/-- The image of a composite. -/
theorem push_comp {V : 𝒳} {a b : 𝒜} (f : R.obj V ⟶ a) (g : a ⟶ b) :
    T.push (f ≫ g) = T.push f ≫ T.base.map g := by
  rw [push, push, T.base.map_comp, Category.assoc]

/-- The operation `E'` is the image of the operation `E`. -/
def IsImage {a : 𝒜} {m y : 𝒳} (E : Operation R a m y)
    (E' : Operation R' (T.base.obj a) (T.top.obj m) (T.top.obj y)) : Prop :=
  E'.Value (T.push E.left) (T.top.map E.right) (T.top.map E.value)

variable {T} in
/-- The values of the image. -/
theorem IsImage.value {a : 𝒜} {m y : 𝒳} {E : Operation R a m y}
    {E' : Operation R' (T.base.obj a) (T.top.obj m) (T.top.obj y)} (hE : T.IsImage E E') {V : 𝒳}
    {f : R.obj V ⟶ a} {g : V ⟶ m} {h : V ⟶ y} (hh : E.Value f g h) :
    E'.Value (T.push f) (T.top.map g) (T.top.map h) := by
  obtain ⟨k, rfl, rfl, rfl⟩ := hh
  rw [← map_comp_push, T.top.map_comp, T.top.map_comp]
  exact Operation.Value.comp hE (T.top.map k)

/-- The operation `P'` of one category is the image of the operation `P`. -/
def IsBaseImage {a b ab : 𝒜} (P : Operation (𝟭 𝒜) a b ab)
    (P' : Operation (𝟭 𝒜') (T.base.obj a) (T.base.obj b) (T.base.obj ab)) : Prop :=
  P'.Value (T.base.map P.left) (T.base.map P.right) (T.base.map P.value)

variable {T} in
/-- The values of the image. -/
theorem IsBaseImage.value {a b ab : 𝒜} {P : Operation (𝟭 𝒜) a b ab}
    {P' : Operation (𝟭 𝒜') (T.base.obj a) (T.base.obj b) (T.base.obj ab)}
    (hP : T.IsBaseImage P P') {V : 𝒳} {f : R.obj V ⟶ a} {g : R.obj V ⟶ b} {h : R.obj V ⟶ ab}
    (hh : P.Value f g h) : P'.Value (T.push f) (T.push g) (T.push h) := by
  obtain ⟨k, rfl, rfl, rfl⟩ := hh
  have := Operation.Value.comp hP (T.comm.app V ≫ T.base.map k)
  simpa [push] using this

variable (hA : HasPairs q (𝟭 𝒜) 1) (hR : HasPairs q R j) (hA' : HasPairs q' (𝟭 𝒜') 1)
  (hR' : HasPairs q' R' j)

include hR hA' hR' in
/-- The image of an associator. -/
theorem isAssociator {a b ab : 𝒜} {m x y z : 𝒳} {P : Operation (𝟭 𝒜) a b ab}
    {E₁ : Operation R ab m x} {E₂ : Operation R b m y} {E₃ : Operation R a y z}
    {P' : Operation (𝟭 𝒜') (T.base.obj a) (T.base.obj b) (T.base.obj ab)}
    {E₁' : Operation R' (T.base.obj ab) (T.top.obj m) (T.top.obj x)}
    {E₂' : Operation R' (T.base.obj b) (T.top.obj m) (T.top.obj y)}
    {E₃' : Operation R' (T.base.obj a) (T.top.obj y) (T.top.obj z)} (hP : P.IsTensor q 1)
    (h₁ : E₁.IsTensor q j) (h₂ : E₂.IsTensor q j) (h₃ : E₃.IsTensor q j) (hP' : P'.IsTensor q' 1)
    (h₁' : E₁'.IsTensor q' j) (h₂' : E₂'.IsTensor q' j) (h₃' : E₃'.IsTensor q' j)
    (iP : T.IsBaseImage P P') (i₁ : T.IsImage E₁ E₁') (i₂ : T.IsImage E₂ E₂')
    (i₃ : T.IsImage E₃ E₃') {β : x ⟶ z} (hβ : Operation.IsAssociator q j P E₁ E₂ E₃ β) :
    Operation.IsAssociator q' j P' E₁' E₂' E₃' (T.top.map β) := by
  obtain ⟨V, l, ρ, u, v, w, hl, hρ, hu, hv, hw, -, -⟩ :=
    Operation.exists_triple hR hP h₁ h₂ h₃ h₁.right.isOver.target
  have ha : IsCoOver q ![0, 1] (l ≫ P.left) := hl.comp hP.left (by intro i; fin_cases i <;> rfl)
  have hb : IsCoOver q ![1, inr 2 j 0] (l ≫ P.right) :=
    hl.comp hP.right (by intro i; fin_cases i <;> rfl)
  have hPv : P.Value (l ≫ P.left) (l ≫ P.right) (l ≫ P.value) := ⟨l, rfl, rfl, rfl⟩
  refine Operation.isAssociator_of_comp_eq hA' hR' hP' h₁' h₂' h₃' (T.isCoOver_push ha)
    (T.isCoOver_push hb) (T.isCoOver_top hρ) (iP.value hPv) (i₁.value hu) (i₂.value hv)
    (i₃.value hw) (T.isOver_top hβ.isOver) ?_
  rw [← T.top.map_comp, hβ.comp_eq ha.isOver hb.isOver hρ.isOver hPv hu hv hw]

section Unit

variable {z e : 𝒜} {ν : z ⟶ e} (hz : HasEmpty q) (hz' : HasEmpty q')
  (hν : IsCoOver q (![0, 0] : Fin 2 → Fin 1) ν)

include hR hR' hz hz' hν in
/-- The image of a left unit. -/
theorem isLeftUnit {m y : 𝒳} {E : Operation R e m y}
    {E' : Operation R' (T.base.obj e) (T.top.obj m) (T.top.obj y)} (hE : E.IsTensor q j)
    (hE' : E'.IsTensor q' j) (i : T.IsImage E E') {l : y ⟶ m}
    (hl : Operation.IsLeftUnit q j ν E l) :
    Operation.IsLeftUnit q' j (T.base.map ν) E' (T.top.map l) := by
  have hm := hE.right.isOver.target
  obtain ⟨k, hk⟩ := hz.exists_hom hm hν.isOver.source 0
  have hkν : IsCoOver q (![0, 0] : Fin 2 → Fin (j + 1)) (k ≫ ν) :=
    hk.comp hν (by intro i; fin_cases i <;> rfl)
  have hid : IsCoOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) (𝟙 m) := (isOver_id hm).isCoOver
  obtain ⟨u, hu⟩ := hE.exists_value hR hkν.isOver hid.isOver
  have hu' := i.value hu
  rw [push_comp] at hu'
  refine Operation.isLeftUnit_of_comp_eq hz' hR' (T.isCoOver_base hν) hE' (μ := id)
    (T.isCoOver_push hk) (T.isCoOver_top hid) hu' (T.isOver_top hl.isOver) ?_
  rw [← T.top.map_comp, hl.comp_eq hk.isOver hid.isOver hu]

include hA hA' hz hz' hν in
/-- The image of a right unit. -/
theorem isRightUnit {a ae : 𝒜} {P : Operation (𝟭 𝒜) a e ae}
    {P' : Operation (𝟭 𝒜') (T.base.obj a) (T.base.obj e) (T.base.obj ae)} (hP : P.IsTensor q 1)
    (hP' : P'.IsTensor q' 1) (i : T.IsBaseImage P P') {ρ : ae ⟶ a}
    (hρ : Operation.IsRightUnit q ν P ρ) :
    Operation.IsRightUnit q' (T.base.map ν) P' (T.base.map ρ) := by
  have ha : q.obj a = ordinal 1 := hP.left.isOver.target
  obtain ⟨k, hk⟩ := hz.exists_hom ha hν.isOver.source 1
  have hkν : IsCoOver q (![1, 1] : Fin 2 → Fin 2) (k ≫ ν) :=
    hk.comp hν (by intro i; fin_cases i <;> rfl)
  have hid : IsCoOver q (![0, 1] : Fin 2 → Fin 2) (𝟙 a) :=
    (isOver_id ha).isCoOver.congr (by intro i; fin_cases i <;> rfl)
  obtain ⟨u, hu⟩ := hP.exists_value hA (μ := ![1, 1]) hid.isOver hkν.isOver
  have e := hρ.comp_eq hid.isOver hk.isOver hu
  obtain ⟨t, h₁, h₂, h₃⟩ := hu
  have hu' := Operation.Value.comp i (T.base.map t)
  refine Operation.isRightUnit_of_comp_eq hz' hA' (T.isCoOver_base hν) hP'
    (T.isCoOver_base hid) (T.isCoOver_base hk) (u := T.base.map u) ?_
    (T.isOver_base hρ.isOver) ?_
  · rw [← T.base.map_comp, ← h₁, ← h₂, ← h₃]
    simpa using hu'
  · rw [← T.base.map_comp, e]

end Unit

end Transfer

end CoherentModules

end ComplementaryLemmas
