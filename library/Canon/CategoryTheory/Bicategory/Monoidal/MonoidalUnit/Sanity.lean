import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalUnit
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal

/-!
# Tests for the monoidal unit of a monoidal bicategory

* In the bicategory `DiscDeloop G A` (objects an additive monoid `G`, only endomorphism 1-cells,
  2-cells an abelian group `A`) a monoidal unit over the unit object `0` is a triple of functions
  `G → G → A` subject to four families of equations, one for each position of the unit among four
  objects.  When the pentagonator is a 4-cocycle the equations for the two outer positions follow
  from those for the inner ones, as the source records; for a pentagonator that is not a cocycle
  each of the four equations is independent of the other three.
* In the double delooping `B²A` of an abelian group the four equations fix `λ = -(p + 3c)` and
  `ρ = -(p + c)` and leave `μ` free.
* A monoidal unit for a pentagonator that satisfies the associahedron axiom gives a monoidal
  bicategory of the library with the same unit object, unitors and 2-unitors.
* The locally discrete bicategory of a monoidal category and the 2-category of categories with
  the cartesian product have monoidal units.
-/

namespace CategoryTheory.Bicategory.MonoidalUnitSanity

universe w v u

open CategoryTheory Bicategory

section Disc

open DiscDeloop

variable {G : Type u} {A : Type w} [AddMonoid G] [AddCommGroup A]

/-- The 2-unitors of `DiscDeloop G A` whose components `λ_{a,b}`, `μ_{a,b}`, `ρ_{a,b}` are the
values `L a b`, `N a b`, `R a b` of three arbitrary functions: all modification laws hold,
because every 1-cell of `DiscDeloop G A` is an endomorphism. -/
def disc (L N R : G → G → A) : TwoUnitors (DiscDeloop.tensorUnit G A) where
  lambda a b := isoOf (L a.pt b.pt)
  lambda_naturality := by
    intro a b a' b' p q
    obtain ⟨rfl⟩ := p
    obtain ⟨rfl⟩ := q
    apply val_injective
    simp
  mu a b := isoOf (N a.pt b.pt)
  mu_naturality := by
    intro a b a' b' p q
    obtain ⟨rfl⟩ := p
    obtain ⟨rfl⟩ := q
    apply val_injective
    simp
  rho a b := isoOf (R a.pt b.pt)
  rho_naturality := by
    intro a b a' b' p q
    obtain ⟨rfl⟩ := p
    obtain ⟨rfl⟩ := q
    apply val_injective
    simp

variable (L N R : G → G → A) (f : G → G → G → G → A)

/-- The unit equation for `I, B, C, D` in `DiscDeloop G A`. -/
theorem unitPrism₁_disc_iff :
    (disc L N R).UnitPrism₁ (pentagonator A f) ↔
      ∀ b c d : G, L b c + L (b + c) d + f 0 b c d = L b (c + d) := by
  constructor
  · intro h b c d
    have h' := congrArg (val A) (h ⟨b⟩ ⟨c⟩ ⟨d⟩)
    simp [bicategoricalComp, disc] at h'
    rw [h']
    abel
  · intro h b c d
    apply val_injective
    simp [bicategoricalComp, disc]
    rw [← h b.pt c.pt d.pt]
    abel

/-- The unit equation for `A, I, C, D` in `DiscDeloop G A`. -/
theorem unitPrism₂_disc_iff :
    (disc L N R).UnitPrism₂ (pentagonator A f) ↔
      ∀ a c d : G, f a 0 c d + L c d + N a c = N a (c + d) := by
  constructor
  · intro h a c d
    have h' := congrArg (val A) (h ⟨a⟩ ⟨c⟩ ⟨d⟩)
    simp [bicategoricalComp, disc, TwoUnitors.leftApp, TwoUnitors.middleApp,
      TwoUnitors.rightApp] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h a c d
    apply val_injective
    simp [bicategoricalComp, disc, TwoUnitors.leftApp, TwoUnitors.middleApp,
      TwoUnitors.rightApp]
    have h' := h a.pt c.pt d.pt
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel

/-- The unit equation for `A, B, I, D` in `DiscDeloop G A`. -/
theorem unitPrism₃_disc_iff :
    (disc L N R).UnitPrism₃ (pentagonator A f) ↔
      ∀ a b d : G, f a b 0 d + R a b + N b d = N (a + b) d := by
  constructor
  · intro h a b d
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp [bicategoricalComp, disc, TwoUnitors.leftApp, TwoUnitors.middleApp,
      TwoUnitors.rightApp] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h a b d
    apply val_injective
    simp [bicategoricalComp, disc, TwoUnitors.leftApp, TwoUnitors.middleApp,
      TwoUnitors.rightApp]
    have h' := h a.pt b.pt d.pt
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel

/-- The unit equation for `A, B, C, I` in `DiscDeloop G A`. -/
theorem unitPrism₄_disc_iff :
    (disc L N R).UnitPrism₄ (pentagonator A f) ↔
      ∀ a b c : G, R a (b + c) + R b c + f a b c 0 = R (a + b) c := by
  constructor
  · intro h a b c
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩)
    simp [bicategoricalComp, disc] at h'
    rw [h']
    abel
  · intro h a b c
    apply val_injective
    simp [bicategoricalComp, disc]
    rw [← h a.pt b.pt c.pt]
    abel

/-- Every triple of 2-unitors of the unit of `DiscDeloop G A` is `disc L N R` for the values
`L`, `N`, `R` of its components. -/
theorem eq_disc (ν : TwoUnitors (DiscDeloop.tensorUnit G A)) :
    ν = disc (fun a b => val A (ν.lambda ⟨a⟩ ⟨b⟩).hom) (fun a b => val A (ν.mu ⟨a⟩ ⟨b⟩).hom)
      (fun a b => val A (ν.rho ⟨a⟩ ⟨b⟩).hom) := by
  cases ν
  simp only [disc]
  congr <;> funext a b <;> exact Iso.ext rfl

/-- Over the unit object `0` of `DiscDeloop G A` with its unitors, a monoidal unit for the
pentagonator with components `f a b c d` is a triple of functions `L`, `N`, `R` (the components
of `λ`, `μ`, `ρ`) that satisfies four families of equations, one for each position of the
unit among four objects. -/
theorem exists_monoidalUnit_disc_iff :
    (∃ U : TensorUnit (DiscDeloop.tensorAssociator G A) (pentagonator A f),
        U.toTensorUnit = DiscDeloop.tensorUnit G A) ↔
      ∃ L N R : G → G → A,
        (∀ b c d : G, L b c + L (b + c) d + f 0 b c d = L b (c + d)) ∧
        (∀ a c d : G, f a 0 c d + L c d + N a c = N a (c + d)) ∧
        (∀ a b d : G, f a b 0 d + R a b + N b d = N (a + b) d) ∧
        ∀ a b c : G, R a (b + c) + R b c + f a b c 0 = R (a + b) c := by
  constructor
  · rintro ⟨⟨T, ν, h₁, h₂, h₃, h₄⟩, rfl⟩
    rw [eq_disc ν] at h₁ h₂ h₃ h₄
    exact ⟨_, _, _, (unitPrism₁_disc_iff _ _ _ f).1 h₁, (unitPrism₂_disc_iff _ _ _ f).1 h₂,
      (unitPrism₃_disc_iff _ _ _ f).1 h₃, (unitPrism₄_disc_iff _ _ _ f).1 h₄⟩
  · rintro ⟨L, N, R, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨DiscDeloop.tensorUnit G A, disc L N R, (unitPrism₁_disc_iff L N R f).2 h₁,
      (unitPrism₂_disc_iff L N R f).2 h₂, (unitPrism₃_disc_iff L N R f).2 h₃,
      (unitPrism₄_disc_iff L N R f).2 h₄⟩, rfl⟩

/-- When the pentagonator of `DiscDeloop G A` satisfies the associahedron axiom, the unit equation
for `I, B, C, D` follows from the one for `A, I, C, D`: the first of the two redundancies that the
source records for monoidal bicategories. -/
theorem unitPrism₁_disc_of_associahedron (hf : (pentagonator A f).Associahedron)
    (h₂ : (disc L N R).UnitPrism₂ (pentagonator A f)) :
    (disc L N R).UnitPrism₁ (pentagonator A f) := by
  rw [associahedron_iff] at hf
  rw [unitPrism₂_disc_iff] at h₂
  rw [unitPrism₁_disc_iff]
  intro b c d
  have e₁ := h₂ 0 b c
  have e₂ := h₂ 0 (b + c) d
  have e₃ := h₂ 0 b (c + d)
  have e₄ := hf 0 0 b c d
  rw [zero_add, zero_add] at e₄
  rw [← add_assoc] at e₃
  rw [← sub_eq_zero] at e₁ e₂ e₃ e₄ ⊢
  have h := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) e₁ e₂) e₃) e₄
  simp only [add_zero, sub_zero] at h
  exact Eq.trans (by abel) h

/-- When the pentagonator of `DiscDeloop G A` satisfies the associahedron axiom, the unit equation
for `A, B, C, I` follows from the one for `A, B, I, D`: the second redundancy. -/
theorem unitPrism₄_disc_of_associahedron (hf : (pentagonator A f).Associahedron)
    (h₃ : (disc L N R).UnitPrism₃ (pentagonator A f)) :
    (disc L N R).UnitPrism₄ (pentagonator A f) := by
  rw [associahedron_iff] at hf
  rw [unitPrism₃_disc_iff] at h₃
  rw [unitPrism₄_disc_iff]
  intro a b c
  have e₁ := h₃ a (b + c) 0
  have e₂ := h₃ b c 0
  have e₃ := h₃ (a + b) c 0
  have e₄ := hf a b c 0 0
  rw [add_zero, add_zero] at e₄
  rw [← add_assoc] at e₁
  rw [← sub_eq_zero] at e₁ e₂ e₃ e₄ ⊢
  have h := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) e₁ e₂) e₃) e₄
  simp only [add_zero, sub_zero] at h
  exact Eq.trans (by abel) h

end Disc

section Independence

open DiscDeloop

/-! Each of the four unit equations is independent of the other three.  Over the integers, for
the pentagonator whose only non-zero component sits at a quadruple with `0` in the `k`-th place,
the zero 2-unitors satisfy the three other equations, and no 2-unitors satisfy all four. -/

/-- The zero 2-unitors fail the unit equation for `I, B, C, D` and satisfy the three others, for
the pentagonator with the single non-zero component `π_{0,1,1,1} = 1`. -/
theorem unitPrisms_defect₁ :
    ¬ (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₁ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₂ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₃ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₄ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) := by
  rw [unitPrism₁_disc_iff, unitPrism₂_disc_iff, unitPrism₃_disc_iff, unitPrism₄_disc_iff]
  refine ⟨fun h => ?_, fun a c d => ?_, fun a b d => ?_, fun a b c => ?_⟩
  · simpa using h 1 1 1
  · simp
  · simp
  · simp

/-- No 2-unitors of the unit of `DiscDeloop ℤ ℤ` form a monoidal unit for the pentagonator with
the single non-zero component `π_{0,1,1,1} = 1`: the unit equation for `I, B, C, D` at `1, 1, 1`
contradicts three instances of the equation for `A, I, C, D`. -/
theorem not_exists_monoidalUnit_defect₁ :
    ¬ ∃ U : TensorUnit (DiscDeloop.tensorAssociator ℤ ℤ)
        (DiscDeloop.pentagonator ℤ fun a b c d : ℤ =>
          if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0),
      U.toTensorUnit = DiscDeloop.tensorUnit ℤ ℤ := by
  rw [exists_monoidalUnit_disc_iff]
  rintro ⟨L, N, R, h₁, h₂, -, -⟩
  have e₁ := h₁ 1 1 1
  have e₂ := h₂ 0 1 1
  have e₃ := h₂ 0 2 1
  have e₄ := h₂ 0 1 2
  norm_num at e₁ e₂ e₃ e₄
  omega

/-- The zero 2-unitors fail the unit equation for `A, I, C, D` and satisfy the three others, for
the pentagonator with the single non-zero component `π_{1,0,1,1} = 1`. -/
theorem unitPrisms_defect₂ :
    (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₁ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) ∧
      ¬ (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₂ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₃ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₄ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0) := by
  rw [unitPrism₁_disc_iff, unitPrism₂_disc_iff, unitPrism₃_disc_iff, unitPrism₄_disc_iff]
  refine ⟨fun b c d => ?_, fun h => ?_, fun a b d => ?_, fun a b c => ?_⟩
  · simp
  · simpa using h 1 1 1
  · simp
  · simp

/-- No 2-unitors of the unit of `DiscDeloop ℤ ℤ` form a monoidal unit for the pentagonator with
the single non-zero component `π_{1,0,1,1} = 1`: the unit equation for `A, I, C, D` at `1, 1, 1`
and `0, 1, 1` contradicts two instances of the equation for `A, B, I, D`. -/
theorem not_exists_monoidalUnit_defect₂ :
    ¬ ∃ U : TensorUnit (DiscDeloop.tensorAssociator ℤ ℤ)
        (DiscDeloop.pentagonator ℤ fun a b c d : ℤ =>
          if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then (1 : ℤ) else 0),
      U.toTensorUnit = DiscDeloop.tensorUnit ℤ ℤ := by
  rw [exists_monoidalUnit_disc_iff]
  rintro ⟨L, N, R, -, h₂, h₃, -⟩
  have e₁ := h₂ 1 1 1
  have e₂ := h₂ 0 1 1
  have e₃ := h₃ 1 0 1
  have e₄ := h₃ 1 0 2
  norm_num at e₁ e₂ e₃ e₄
  omega

/-- The zero 2-unitors fail the unit equation for `A, B, I, D` and satisfy the three others, for
the pentagonator with the single non-zero component `π_{1,1,0,1} = 1`. -/
theorem unitPrisms_defect₃ :
    (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₁ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₂ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then (1 : ℤ) else 0) ∧
      ¬ (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₃ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₄ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then (1 : ℤ) else 0) := by
  rw [unitPrism₁_disc_iff, unitPrism₂_disc_iff, unitPrism₃_disc_iff, unitPrism₄_disc_iff]
  refine ⟨fun b c d => ?_, fun a c d => ?_, fun h => ?_, fun a b c => ?_⟩
  · simp
  · simp
  · simpa using h 1 1 1
  · simp

/-- No 2-unitors of the unit of `DiscDeloop ℤ ℤ` form a monoidal unit for the pentagonator with
the single non-zero component `π_{1,1,0,1} = 1`: the unit equation for `A, B, I, D` at `1, 1, 1`
and `1, 1, 0` contradicts two instances of the equation for `A, I, C, D`. -/
theorem not_exists_monoidalUnit_defect₃ :
    ¬ ∃ U : TensorUnit (DiscDeloop.tensorAssociator ℤ ℤ)
        (DiscDeloop.pentagonator ℤ fun a b c d : ℤ =>
          if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then (1 : ℤ) else 0),
      U.toTensorUnit = DiscDeloop.tensorUnit ℤ ℤ := by
  rw [exists_monoidalUnit_disc_iff]
  rintro ⟨L, N, R, -, h₂, h₃, -⟩
  have e₁ := h₃ 1 1 1
  have e₂ := h₃ 1 1 0
  have e₃ := h₂ 1 0 1
  have e₄ := h₂ 2 0 1
  norm_num at e₁ e₂ e₃ e₄
  omega

/-- The zero 2-unitors fail the unit equation for `A, B, C, I` and satisfy the three others, for
the pentagonator with the single non-zero component `π_{1,1,1,0} = 1`. -/
theorem unitPrisms_defect₄ :
    (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₁ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₂ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then (1 : ℤ) else 0) ∧
      (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₃ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then (1 : ℤ) else 0) ∧
      ¬ (disc (0 : ℤ → ℤ → ℤ) 0 0).UnitPrism₄ (pentagonator ℤ fun a b c d : ℤ =>
        if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then (1 : ℤ) else 0) := by
  rw [unitPrism₁_disc_iff, unitPrism₂_disc_iff, unitPrism₃_disc_iff, unitPrism₄_disc_iff]
  refine ⟨fun b c d => ?_, fun a c d => ?_, fun a b d => ?_, fun h => ?_⟩
  · simp
  · simp
  · simp
  · simpa using h 1 1 1

/-- No 2-unitors of the unit of `DiscDeloop ℤ ℤ` form a monoidal unit for the pentagonator with
the single non-zero component `π_{1,1,1,0} = 1`: the unit equation for `A, B, C, I` at `1, 1, 1`
contradicts three instances of the equation for `A, B, I, D`. -/
theorem not_exists_monoidalUnit_defect₄ :
    ¬ ∃ U : TensorUnit (DiscDeloop.tensorAssociator ℤ ℤ)
        (DiscDeloop.pentagonator ℤ fun a b c d : ℤ =>
          if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then (1 : ℤ) else 0),
      U.toTensorUnit = DiscDeloop.tensorUnit ℤ ℤ := by
  rw [exists_monoidalUnit_disc_iff]
  rintro ⟨L, N, R, -, -, h₃, h₄⟩
  have e₁ := h₄ 1 1 1
  have e₂ := h₃ 1 1 0
  have e₃ := h₃ 1 2 0
  have e₄ := h₃ 2 1 0
  norm_num at e₁ e₂ e₃ e₄
  omega

/-- The equation for `I, B, C, D` is asked for three different objects as well: no 2-unitors form
a monoidal unit for the pentagonator with the single non-zero component `π_{0,1,2,3} = 1`, by the
equations for `I, 1, 2, 3` and for `0, I, C, D`. -/
theorem not_exists_monoidalUnit_defect₁_distinct :
    ¬ ∃ U : TensorUnit (DiscDeloop.tensorAssociator ℤ ℤ)
        (DiscDeloop.pentagonator ℤ fun a b c d : ℤ =>
          if a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 then (1 : ℤ) else 0),
      U.toTensorUnit = DiscDeloop.tensorUnit ℤ ℤ := by
  rw [exists_monoidalUnit_disc_iff]
  rintro ⟨L, N, R, h₁, h₂, -, -⟩
  have e₁ := h₁ 1 2 3
  have e₂ := h₂ 0 1 2
  have e₃ := h₂ 0 3 3
  have e₄ := h₂ 0 1 5
  norm_num at e₁ e₂ e₃ e₄
  omega

/-- The equation for `A, B, C, I` is asked for three different objects as well: no 2-unitors form
a monoidal unit for the pentagonator with the single non-zero component `π_{1,2,3,0} = 1`, by the
equations for `1, 2, 3, I` and for `A, B, I, 0`. -/
theorem not_exists_monoidalUnit_defect₄_distinct :
    ¬ ∃ U : TensorUnit (DiscDeloop.tensorAssociator ℤ ℤ)
        (DiscDeloop.pentagonator ℤ fun a b c d : ℤ =>
          if a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0 then (1 : ℤ) else 0),
      U.toTensorUnit = DiscDeloop.tensorUnit ℤ ℤ := by
  rw [exists_monoidalUnit_disc_iff]
  rintro ⟨L, N, R, -, -, h₃, h₄⟩
  have e₁ := h₄ 1 2 3
  have e₂ := h₃ 1 5 0
  have e₃ := h₃ 2 3 0
  have e₄ := h₃ 3 3 0
  norm_num at e₁ e₂ e₃ e₄
  omega

end Independence

section DoubleDeloop

open DoubleDeloop

variable {A : Type u} [AddCommGroup A] (c e eₗ eᵣ l m r p : A)

/-- The 2-unitors of the unit of `B²A` (for the tensor product with composition constraint `c`)
whose components `λ`, `μ`, `ρ` are the elements `l`, `m`, `r` of `A`. -/
def deloop : TwoUnitors (DoubleDeloop.tensorUnit c e eₗ eᵣ) where
  lambda _ _ := isoOf l
  lambda_naturality f g := val_injective (by simpa using add_comm _ _)
  mu _ _ := isoOf m
  mu_naturality f g := val_injective (by simpa using add_comm _ _)
  rho _ _ := isoOf r
  rho_naturality f g := val_injective (by simpa using add_comm _ _)

/-- Every triple of 2-unitors of the unit of `B²A` is `deloop c e eₗ eᵣ l m r` for the values
`l`, `m`, `r` of its three components. -/
theorem eq_deloop (ν : TwoUnitors (DoubleDeloop.tensorUnit c e eₗ eᵣ)) :
    ν = deloop c e eₗ eᵣ (val A (ν.lambda ⟨⟩ ⟨⟩).hom) (val A (ν.mu ⟨⟩ ⟨⟩).hom)
      (val A (ν.rho ⟨⟩ ⟨⟩).hom) := by
  cases ν
  simp only [deloop]
  congr <;> funext X Y <;> exact Iso.ext rfl

/-- The 2-unitors of `B²A` with components `l`, `m`, `r` have inverse components `-l`, `-m`, `-r`. -/
theorem deloop_eq_twoUnitors :
    deloop c e eₗ eᵣ l m r = DoubleDeloop.twoUnitors c e eₗ eᵣ (-l) (-m) (-r) := by
  simp only [TwoUnitors.ofInverse, deloop, DoubleDeloop.twoUnitors]
  congr <;> funext X Y <;> exact Iso.ext (val_injective (by simp))

/-- In `B²A` with pentagonator `p`, the unit equation for `I, B, C, D` holds exactly when
`λ = -(p + 3c)`. -/
theorem unitPrism₁_deloop_iff :
    (deloop c e eₗ eᵣ l m r).UnitPrism₁
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ l = -(p + (c + c + c)) := by
  constructor
  · intro h
    have h' := congrArg (val A) (h ⟨⟩ ⟨⟩ ⟨⟩)
    simp [bicategoricalComp, deloop] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h X Y Z
    apply val_injective
    simp [bicategoricalComp, deloop]
    rw [h]
    abel

/-- In `B²A` with pentagonator `p`, the unit equation for `A, I, C, D` holds exactly when
`λ = -(p + 3c)`: the same condition as for `I, B, C, D`. -/
theorem unitPrism₂_deloop_iff :
    (deloop c e eₗ eᵣ l m r).UnitPrism₂
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ l = -(p + (c + c + c)) := by
  rw [deloop_eq_twoUnitors, unitPrism₂_iff, eq_comm, neg_eq_iff_eq_neg]

/-- In `B²A` with pentagonator `p`, the unit equation for `A, B, I, D` holds exactly when
`ρ = -(p + c)`. -/
theorem unitPrism₃_deloop_iff :
    (deloop c e eₗ eᵣ l m r).UnitPrism₃
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ r = -(p + c) := by
  rw [deloop_eq_twoUnitors, unitPrism₃_iff, eq_comm, neg_eq_iff_eq_neg]

/-- In `B²A` with pentagonator `p`, the unit equation for `A, B, C, I` holds exactly when
`ρ = -(p + c)`: the same condition as for `A, B, I, D`. -/
theorem unitPrism₄_deloop_iff :
    (deloop c e eₗ eᵣ l m r).UnitPrism₄
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ r = -(p + c) := by
  constructor
  · intro h
    have h' := congrArg (val A) (h ⟨⟩ ⟨⟩ ⟨⟩)
    simp [bicategoricalComp, deloop] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h X Y Z
    apply val_injective
    simp [bicategoricalComp, deloop]
    rw [h]
    abel

/-- The monoidal unit of `B²A` with tensorator `c` and pentagonator `p`: the components of the
2-unitors are `λ = -(p + 3c)`, an arbitrary `μ = m`, and `ρ = -(p + c)`. -/
def deloopUnit : TensorUnit (DoubleDeloop.tensorAssociator c (AddMonoidHom.id A) (fun _ => rfl) e)
    (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) where
  toTensorUnit := DoubleDeloop.tensorUnit c e eₗ eᵣ
  twoUnitors := deloop c e eₗ eᵣ (-(p + (c + c + c))) m (-(p + c))
  unitPrism₁ := (unitPrism₁_deloop_iff c e eₗ eᵣ _ m _ p).2 rfl
  unitPrism₂ := (unitPrism₂_deloop_iff c e eₗ eᵣ _ m _ p).2 rfl
  unitPrism₃ := (unitPrism₃_deloop_iff c e eₗ eᵣ _ m _ p).2 rfl
  unitPrism₄ := (unitPrism₄_deloop_iff c e eₗ eᵣ _ m _ p).2 rfl

/-- The monoidal units of `B²A` over its unit object and unitors are exactly the units
`deloopUnit c e eₗ eᵣ m p`: the four equations fix `λ` and `ρ` and leave `μ` free. -/
theorem eq_deloopUnit (U : TensorUnit
      (DoubleDeloop.tensorAssociator c (AddMonoidHom.id A) (fun _ => rfl) e)
      (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p))
    (hU : U.toTensorUnit = DoubleDeloop.tensorUnit c e eₗ eᵣ) :
    ∃ m : A, U = deloopUnit c e eₗ eᵣ m p := by
  obtain ⟨T, ν, h₁, h₂, h₃, h₄⟩ := U
  subst hU
  rw [eq_deloop c e eₗ eᵣ ν] at h₁ h₄
  have hl := (unitPrism₁_deloop_iff c e eₗ eᵣ _ _ _ p).1 h₁
  have hr := (unitPrism₄_deloop_iff c e eₗ eᵣ _ _ _ p).1 h₄
  refine ⟨val A (ν.mu ⟨⟩ ⟨⟩).hom, ?_⟩
  simp only [deloopUnit]
  congr
  exact (eq_deloop c e eₗ eᵣ ν).trans (by rw [hl, hr])

/-- Over the integers with trivial tensorator and pentagonator `1`, every monoidal unit of `B²ℤ`
has `λ = ρ = -1`, not `1`: the equations see the direction of the 2-unitors. -/
theorem deloop_int (U : TensorUnit
      (DoubleDeloop.tensorAssociator (0 : ℤ) (AddMonoidHom.id ℤ) (fun _ => rfl) 0)
      (pentagonator 0 (AddMonoidHom.id ℤ) (fun _ => rfl) 0 1))
    (hU : U.toTensorUnit = DoubleDeloop.tensorUnit 0 0 0 0) :
    val ℤ (U.twoUnitors.lambda ⟨⟩ ⟨⟩).hom = -1 ∧ val ℤ (U.twoUnitors.rho ⟨⟩ ⟨⟩).hom = -1 := by
  obtain ⟨m, rfl⟩ := eq_deloopUnit 0 0 0 0 1 U hU
  exact ⟨rfl, rfl⟩

end DoubleDeloop

section Link

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {π : Pentagonator S}

/-- A monoidal unit for a pentagonator that satisfies the associahedron axiom completes the
tensor product to a monoidal bicategory of the library, which keeps the 2-unitors
and the two unit equations with `I` in an inner position. -/
def toMonoidalBicategory (U : TensorUnit S π) (h : π.Associahedron) : MonoidalBicategory M where
  toTensorAssociator := S
  pentagonator := π
  associahedron := h
  tensorUnit := U.toTensorUnit
  twoUnitors := U.twoUnitors
  unitPrism₂ := U.unitPrism₂
  unitPrism₃ := U.unitPrism₃

/-- The unit of a monoidal bicategory of the library, whose 2-unitors satisfy the
two unit equations with `I` in an outer position, is a monoidal unit. -/
def ofMonoidalBicategory (B : MonoidalBicategory M)
    (h₁ : B.twoUnitors.UnitPrism₁ B.pentagonator)
    (h₄ : B.twoUnitors.UnitPrism₄ B.pentagonator) :
    TensorUnit B.toTensorAssociator B.pentagonator where
  toTensorUnit := B.tensorUnit
  twoUnitors := B.twoUnitors
  unitPrism₁ := h₁
  unitPrism₂ := B.unitPrism₂
  unitPrism₃ := B.unitPrism₃
  unitPrism₄ := h₄

/-- The monoidal bicategory of the monoidal unit of a monoidal bicategory is the one started
from. -/
theorem toMonoidalBicategory_ofMonoidalBicategory (B : MonoidalBicategory M)
    (h₁ : B.twoUnitors.UnitPrism₁ B.pentagonator)
    (h₄ : B.twoUnitors.UnitPrism₄ B.pentagonator) :
    toMonoidalBicategory (ofMonoidalBicategory B h₁ h₄) B.associahedron = B :=
  rfl

/-- The unit object, the unitors and the components of the 2-unitors of a monoidal unit are
those of its monoidal bicategory. -/
theorem toMonoidalBicategory_components (U : TensorUnit S π) (h : π.Associahedron) (A B : M) :
    (toMonoidalBicategory U h).tensorUnit = U.toTensorUnit ∧
      ((toMonoidalBicategory U h).twoUnitors.leftApp A B).inv = (U.twoUnitors.lambda A B).hom ∧
      ((toMonoidalBicategory U h).twoUnitors.middleApp A B).inv = (U.twoUnitors.mu A B).hom ∧
      ((toMonoidalBicategory U h).twoUnitors.rightApp A B).inv = (U.twoUnitors.rho A B).hom :=
  ⟨rfl, rfl, rfl, rfl⟩

end Link

section LocallyDiscrete

open MonoidalCategory LocallyDiscrete

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The monoidal unit of the locally discrete bicategory of a monoidal category `C`: the unit
object of `C` with its unitors; the 2-unitors are the triangle identities of `C`, and the four
equations hold because parallel 2-cells are equal. -/
def discreteUnit :
    TensorUnit (LocallyDiscrete.tensorAssociator C) (LocallyDiscrete.pentagonator C) :=
  ofMonoidalBicategory (LocallyDiscrete.monoidalBicategory C)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)

/-- The unit object of `discreteUnit C` is the unit object of `C`, and its unitors at an object
`X` are the unitors `λ_ X` and `ρ_ X` of `C`. -/
theorem discreteUnit_components (X : C) :
    (discreteUnit C).unit.as = 𝟙_ C ∧ ((discreteUnit C).lApp ⟨X⟩).as = (λ_ X).hom ∧
      ((discreteUnit C).rApp ⟨X⟩).as = (ρ_ X).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Over a locally discrete bicategory a monoidal unit is determined by its unit object and
unitors. -/
theorem eq_of_locallyDiscrete
    {U U' : TensorUnit (LocallyDiscrete.tensorAssociator C) (LocallyDiscrete.pentagonator C)}
    (h : U.toTensorUnit = U'.toTensorUnit) : U = U' := by
  obtain ⟨T, ν, h₁, h₂, h₃, h₄⟩ := U
  obtain ⟨T', ν', h₁', h₂', h₃', h₄'⟩ := U'
  obtain rfl : T = T' := h
  obtain rfl : ν = ν' := by
    cases ν
    cases ν'
    congr <;> funext X Y <;> exact Iso.ext (Subsingleton.elim _ _)
  rfl

/-- A monoidal unit of the locally discrete bicategory of `C` makes the three triangles of
unitors and associators of `C` commute at its unit object. -/
theorem triangles_of_monoidalUnit
    (U : TensorUnit (LocallyDiscrete.tensorAssociator C) (LocallyDiscrete.pentagonator C))
    (X Y : LocallyDiscrete C) :
    (LocallyDiscrete.tensorAssociator C).tensorHom (U.lApp X) (𝟙 Y) =
        (LocallyDiscrete.tensorAssociator C).assocApp U.unit X Y ≫
          U.lApp ((LocallyDiscrete.tensorAssociator C).tensorObj X Y) ∧
      (LocallyDiscrete.tensorAssociator C).tensorHom (U.rApp X) (𝟙 Y) =
        (LocallyDiscrete.tensorAssociator C).assocApp X U.unit Y ≫
          (LocallyDiscrete.tensorAssociator C).tensorHom (𝟙 X) (U.lApp Y) ∧
      U.rApp ((LocallyDiscrete.tensorAssociator C).tensorObj X Y) =
        (LocallyDiscrete.tensorAssociator C).assocApp X Y U.unit ≫
          (LocallyDiscrete.tensorAssociator C).tensorHom (𝟙 X) (U.rApp Y) :=
  ⟨LocallyDiscrete.eq_of_hom (U.twoUnitors.lambda X Y).hom,
    LocallyDiscrete.eq_of_hom (U.twoUnitors.mu X Y).hom,
    LocallyDiscrete.eq_of_hom (U.twoUnitors.rho X Y).hom⟩

end LocallyDiscrete

section Cartesian

open Cat Cat.Cartesian

/-- The components of the 2-unitors of the cartesian product of categories have
identity components. -/
theorem isEqToHom_twoUnitors (A B : Cat.{u, u}) :
    ((twoUnitors.{u}).lambda A B).hom.IsEqToHom ∧
      ((twoUnitors.{u}).mu A B).hom.IsEqToHom ∧
      ((twoUnitors.{u}).rho A B).hom.IsEqToHom :=
  ⟨inferInstanceAs (twoUnitors.leftApp A B).symm.hom.IsEqToHom,
    inferInstanceAs (twoUnitors.middleApp A B).symm.hom.IsEqToHom,
    inferInstanceAs (twoUnitors.rightApp A B).symm.hom.IsEqToHom⟩

/-- The monoidal unit of the 2-category of categories with the cartesian product: the one-object
discrete category with the two projections as unitors; the four equations hold because both
sides are pasted from natural transformations with identity components. -/
def cartesianUnit : TensorUnit tensorAssociator.{u} pentagonator.{u} where
  toTensorUnit := tensorUnit
  twoUnitors := twoUnitors
  unitPrism₁ := by
    intro B C D
    have h₁ := fun A B => (isEqToHom_twoUnitors A B).1
    exact Hom₂.eq_of_isEqToHom _ _
  unitPrism₂ :=
    show twoUnitors.UnitPrism₂ pentagonator from fun _ _ _ => Hom₂.eq_of_isEqToHom _ _
  unitPrism₃ :=
    show twoUnitors.UnitPrism₃ pentagonator from fun _ _ _ => Hom₂.eq_of_isEqToHom _ _
  unitPrism₄ := by
    intro A B C
    have h₃ := fun A B => (isEqToHom_twoUnitors A B).2.2
    exact Hom₂.eq_of_isEqToHom _ _

/-- The unit object of `cartesianUnit` is the discrete category with one object, and its unitors
at a category `A` are the projections `I × A ⥤ A` and `A × I ⥤ A`. -/
theorem cartesianUnit_components (A : Cat.{u, u}) :
    (cartesianUnit.{u}).unit = Cat.of (Discrete PUnit.{u + 1}) ∧
      ((cartesianUnit.{u}).lApp A).toFunctor = CategoryTheory.Prod.snd _ _ ∧
      ((cartesianUnit.{u}).rApp A).toFunctor = CategoryTheory.Prod.fst _ _ :=
  ⟨rfl, rfl, rfl⟩

end Cartesian

end CategoryTheory.Bicategory.MonoidalUnitSanity
