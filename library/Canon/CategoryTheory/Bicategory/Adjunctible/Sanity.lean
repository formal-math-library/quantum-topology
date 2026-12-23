/-
Tests for the adjunctible part of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Adjunctible
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.Lemmas.CategoryTheory.Bicategory.GaloisChain

/-!
# Tests for `CategoryTheory.Bicategory.AdjunctiblePart.bicategory`

* `B^adj` is the largest subbicategory in which every 1-cell has both adjoints: every 1-cell of
  `B^adj` has a left adjoint and a right adjoint in `B^adj`, and every class of 1-cells of `B`
  in which each 1-cell has both adjoints in the class consists of 1-cells of `B^adj`.
* The 1-cells of `B^adj` are those with a chain of adjoints which is infinite in both
  directions; this is the class of 1-cells of `MaxAdjointSubbicategory`.
* The 1-cells of an equivalence are 1-cells of `B^adj`.
* In `Cat`: the functor `n ↦ 2 n` of the ordered set `ℤ` is a 1-cell of `B^adj` and is not an
  equivalence; the predecessor of `ℕ` has a left adjoint and a right adjoint, so it lies in the
  auxiliary subbicategory `B^(1)`, and it is not a 1-cell of `B^adj`, since its right adjoint,
  the successor, has no right adjoint; there are 2-cells of `B^adj` which are not invertible.
-/

namespace CategoryTheory.Bicategory.AdjunctibleSanity

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-! ### The largest subbicategory in which every 1-cell has both adjoints -/

/-- A 1-cell with all adjoints has a left adjoint with all adjoints. -/
theorem exists_hasAllAdjoints_leftAdjoint {f : a ⟶ b} (hf : HasAllAdjoints f) :
    ∃ l : b ⟶ a, HasAllAdjoints l ∧ Nonempty (l ⊣ f) := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨⟨l, hl, adj⟩, -⟩ := hP f hPf
  exact ⟨l, ⟨P, hP, hl⟩, adj⟩

/-- A 1-cell with all adjoints has a right adjoint with all adjoints. -/
theorem exists_hasAllAdjoints_rightAdjoint {f : a ⟶ b} (hf : HasAllAdjoints f) :
    ∃ r : b ⟶ a, HasAllAdjoints r ∧ Nonempty (f ⊣ r) := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨-, ⟨r, hr, adj⟩⟩ := hP f hPf
  exact ⟨r, ⟨P, hP, hr⟩, adj⟩

/-- Maximality: a class of 1-cells of `B` in which every 1-cell has a left adjoint and a right
adjoint in the class consists of 1-cells of `B^adj`. -/
theorem exists_hom_of_mem (P : ∀ ⦃x y : B⦄, (x ⟶ y) → Prop)
    (hP : ∀ ⦃x y : B⦄ (g : x ⟶ y), P g →
      (∃ l : y ⟶ x, P l ∧ Nonempty (l ⊣ g)) ∧ ∃ r : y ⟶ x, P r ∧ Nonempty (g ⊣ r))
    {f : a ⟶ b} (hf : P f) : ∃ f' : AdjunctiblePart.of a ⟶ AdjunctiblePart.of b, f'.1 = f :=
  ⟨⟨f, P, hP, hf⟩, rfl⟩

/-- An adjunction of `B` between 1-cells of `B^adj` is an adjunction of `B^adj`. -/
def liftAdjunction {x y : AdjunctiblePart B} {f : x ⟶ y} {g : y ⟶ x} (adj : f.1 ⊣ g.1) :
    f ⊣ g where
  unit := adj.unit
  counit := adj.counit
  left_triangle := adj.left_triangle
  right_triangle := adj.right_triangle

/-- The subbicategory `B^adj` keeps all 2-cells, so two 1-cells of `B^adj` are adjoint in
`B^adj` exactly when they are adjoint in `B`. -/
theorem nonempty_adjunction_iff {x y : AdjunctiblePart B} (f : x ⟶ y) (g : y ⟶ x) :
    Nonempty (f ⊣ g) ↔ Nonempty (f.1 ⊣ g.1) :=
  ⟨fun ⟨adj⟩ => ⟨⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩⟩,
    fun ⟨adj⟩ => ⟨liftAdjunction adj⟩⟩

/-- In the bicategory `B^adj` every 1-cell has a right adjoint and a left adjoint. -/
theorem isLeftAdjoint_and_isRightAdjoint_hom {x y : AdjunctiblePart B} (f : x ⟶ y) :
    IsLeftAdjoint f ∧ IsRightAdjoint f := by
  obtain ⟨l, hl, ⟨adjl⟩⟩ := exists_hasAllAdjoints_leftAdjoint f.2
  obtain ⟨r, hr, ⟨adjr⟩⟩ := exists_hasAllAdjoints_rightAdjoint f.2
  exact ⟨.mk (liftAdjunction (g := ⟨r, hr⟩) adjr), .mk (liftAdjunction (f := ⟨l, hl⟩) adjl)⟩

/-- The adjunctible part lies in the auxiliary subbicategory `B^(1)`: a 1-cell of `B^adj` has a
right adjoint and a left adjoint in `B`. -/
theorem isLeftAdjoint_and_isRightAdjoint_val {x y : AdjunctiblePart B} (f : x ⟶ y) :
    IsLeftAdjoint f.1 ∧ IsRightAdjoint f.1 := by
  obtain ⟨l, -, ⟨adjl⟩⟩ := exists_hasAllAdjoints_leftAdjoint f.2
  obtain ⟨r, -, ⟨adjr⟩⟩ := exists_hasAllAdjoints_rightAdjoint f.2
  exact ⟨.mk adjr, .mk adjl⟩

/-! ### Equivalences -/

/-- The adjunction `e.hom ⊣ e.inv` of an adjoint equivalence. -/
def adjunctionOfEquivalence (e : a ≌ b) : e.hom ⊣ e.inv where
  unit := e.unit.hom
  counit := e.counit.hom
  left_triangle := e.left_triangle_hom
  right_triangle := e.right_triangle_hom

/-- The adjunction `e.inv ⊣ e.hom` of an adjoint equivalence, by the inverses of the counit and
of the unit. -/
def adjunctionOfEquivalenceInv (e : a ≌ b) : e.inv ⊣ e.hom where
  unit := e.counit.inv
  counit := e.unit.inv
  left_triangle := by
    have h := congrArg Iso.inv e.right_triangle
    rwa [rightZigzagIso_inv] at h
  right_triangle := by
    have h := congrArg Iso.inv e.left_triangle
    rwa [leftZigzagIso_inv] at h

/-- The two 1-cells of an equivalence of `B` are 1-cells of `B^adj`: each is left and right
adjoint to the other. -/
theorem exists_hom_of_equivalence (e : a ≌ b) :
    ∃ (f : AdjunctiblePart.of a ⟶ AdjunctiblePart.of b)
      (g : AdjunctiblePart.of b ⟶ AdjunctiblePart.of a), f.1 = e.hom ∧ g.1 = e.inv := by
  have key : ∀ ⦃x y : B⦄ (g : x ⟶ y),
      ((∃ e : x ≌ y, g = e.hom) ∨ ∃ e : y ≌ x, g = e.inv) →
        (∃ l : y ⟶ x, ((∃ e : y ≌ x, l = e.hom) ∨ ∃ e : x ≌ y, l = e.inv) ∧ Nonempty (l ⊣ g)) ∧
          ∃ r : y ⟶ x, ((∃ e : y ≌ x, r = e.hom) ∨ ∃ e : x ≌ y, r = e.inv) ∧
            Nonempty (g ⊣ r) := by
    rintro x y g (⟨e, rfl⟩ | ⟨e, rfl⟩)
    · exact ⟨⟨e.inv, Or.inr ⟨e, rfl⟩, ⟨adjunctionOfEquivalenceInv e⟩⟩,
        ⟨e.inv, Or.inr ⟨e, rfl⟩, ⟨adjunctionOfEquivalence e⟩⟩⟩
    · exact ⟨⟨e.hom, Or.inl ⟨e, rfl⟩, ⟨adjunctionOfEquivalence e⟩⟩,
        ⟨e.hom, Or.inl ⟨e, rfl⟩, ⟨adjunctionOfEquivalenceInv e⟩⟩⟩
  exact ⟨⟨e.hom, _, key, Or.inl ⟨e, rfl⟩⟩, ⟨e.inv, _, key, Or.inr ⟨e, rfl⟩⟩, rfl, rfl⟩

/-! ### Chains of adjoints -/

/-- A 1-cell of `B` is a 1-cell of `B^adj` exactly when it sits in a chain of adjoints
`… ⊣ t 0 ⊣ s 0 ⊣ t 1 ⊣ s 1 ⊣ …` which is infinite in both directions: the 1-cells of `B^adj`
are the 1-cells of `MaxAdjointSubbicategory`. -/
theorem exists_hom_iff_mem_adjointChainClass {f : a ⟶ b} :
    (∃ f' : AdjunctiblePart.of a ⟶ AdjunctiblePart.of b, f'.1 = f) ↔
      (adjointChainClass B).mem f := by
  constructor
  · rintro ⟨⟨f, P, hP, hPf⟩, rfl⟩
    have hL₀ : ∀ (x y : B) (g : {g : x ⟶ y // P g}), ∃ l : y ⟶ x, P l ∧ Nonempty (l ⊣ g.1) :=
      fun x y g => (hP g.1 g.2).1
    have hR₀ : ∀ (x y : B) (g : {g : x ⟶ y // P g}), ∃ r : y ⟶ x, P r ∧ Nonempty (g.1 ⊣ r) :=
      fun x y g => (hP g.1 g.2).2
    choose L hL hL₂ using hL₀
    choose R hR hR₂ using hR₀
    let L' : ∀ {x y : B}, {g : x ⟶ y // P g} → {g : y ⟶ x // P g} :=
      fun {x y} g => ⟨L x y g, hL x y g⟩
    let R' : ∀ {x y : B}, {g : x ⟶ y // P g} → {g : y ⟶ x // P g} :=
      fun {x y} g => ⟨R x y g, hR x y g⟩
    have hL' : ∀ {x y : B} (g : {g : x ⟶ y // P g}), Nonempty ((L' g).1 ⊣ g.1) :=
      fun {x y} g => hL₂ x y g
    have hR' : ∀ {x y : B} (g : {g : x ⟶ y // P g}), Nonempty (g.1 ⊣ (R' g).1) :=
      fun {x y} g => hR₂ x y g
    let f₀ : {g : a ⟶ b // P g} := ⟨f, hPf⟩
    let sp : ℕ → {g : a ⟶ b // P g} := fun k => (fun g => R' (R' g))^[k] f₀
    let sm : ℕ → {g : a ⟶ b // P g} := fun k => (fun g => L' (L' g))^[k] f₀
    let s : ℤ → (a ⟶ b) := fun n =>
      match n with
      | Int.ofNat k => (sp k).1
      | Int.negSucc k => (sm (k + 1)).1
    let t : ℤ → (b ⟶ a) := fun n =>
      match n with
      | Int.ofNat 0 => (L' f₀).1
      | Int.ofNat (k + 1) => (R' (sp k)).1
      | Int.negSucc k => (L' (sm (k + 1))).1
    have hsp : ∀ k, sp (k + 1) = R' (R' (sp k)) := fun k =>
      Function.iterate_succ_apply' _ _ _
    have hsm : ∀ k, sm (k + 1) = L' (L' (sm k)) := fun k =>
      Function.iterate_succ_apply' _ _ _
    refine ⟨s, t, rfl, fun n => ?_⟩
    rcases n with k | k
    · rcases k with _ | k
      · exact ⟨hL' f₀, hR' f₀⟩
      · refine ⟨?_, hR' (sp (k + 1))⟩
        show Nonempty ((R' (sp k)).1 ⊣ (sp (k + 1)).1)
        rw [hsp]
        exact hR' _
    · refine ⟨hL' (sm (k + 1)), ?_⟩
      rcases k with _ | k
      · show Nonempty ((sm 1).1 ⊣ (L' f₀).1)
        rw [hsm]
        exact hL' _
      · show Nonempty ((sm (k + 1 + 1)).1 ⊣ (L' (sm (k + 1))).1)
        rw [hsm (k + 1)]
        exact hL' _
  · intro hf
    refine exists_hom_of_mem (fun x y g => (adjointChainClass B).mem g) ?_ hf
    rintro x y g ⟨s, t, rfl, h⟩
    refine ⟨⟨t 0, ⟨fun n => t n, fun n => s (n - 1), rfl, fun n => ⟨?_, ?_⟩⟩, (h 0).1⟩,
      ⟨t 1, ⟨fun n => t (n + 1), fun n => s n, by simp, fun n => ⟨(h n).2, (h (n + 1)).1⟩⟩,
        by simpa using (h 0).2⟩⟩
    · have h1 := (h (n - 1)).2
      rwa [sub_add_cancel] at h1
    · show Nonempty (t n ⊣ s (n + 1 - 1))
      rw [add_sub_cancel_right]
      exact (h n).1

/-! ### Examples in the bicategory of categories -/

/-- The functor `n ↦ 2 n + k` of the ordered set `ℤ` is a 1-cell of the adjunctible part of
`Cat`: it sits in the chain `… ⊣ 2 n + k ⊣ ⌊(n - k) / 2⌋ ⊣ 2 n + k + 1 ⊣ …`. -/
theorem exists_hom_intDouble (k : ℤ) :
    ∃ f : AdjunctiblePart.of (Cat.of ℤ) ⟶ AdjunctiblePart.of (Cat.of ℤ), f.1 = Cat.intDouble k :=
  exists_hom_of_mem Cat.IsIntChain Cat.IsIntChain.exists_adjoints (.double k)

/-- A 1-cell of `B^adj` need not be an equivalence: the functor `n ↦ 2 n` of the ordered set
`ℤ` is a 1-cell of the adjunctible part of `Cat` with no inverse up to isomorphism. -/
theorem exists_hom_intDouble_zero_and_not_equivalence :
    ∃ f : AdjunctiblePart.of (Cat.of ℤ) ⟶ AdjunctiblePart.of (Cat.of ℤ), f.1 = Cat.intDouble 0 ∧
      ¬ ∃ g : AdjunctiblePart.of (Cat.of ℤ) ⟶ AdjunctiblePart.of (Cat.of ℤ),
        Nonempty (𝟙 (AdjunctiblePart.of (Cat.of ℤ)) ≅ f ≫ g) ∧
          Nonempty (g ≫ f ≅ 𝟙 (AdjunctiblePart.of (Cat.of ℤ))) := by
  obtain ⟨f, hf⟩ := exists_hom_intDouble 0
  refine ⟨f, hf, ?_⟩
  rintro ⟨g, -, ⟨e⟩⟩
  obtain ⟨f, hf'⟩ := f
  cases hf
  exact (Cat.isEmpty_comp_intDouble_iso 0 g.1).false ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The successor of `ℕ` is not a 1-cell of the adjunctible part of `Cat`: it has no right
adjoint. -/
theorem not_exists_hom_natShift_zero :
    ¬ ∃ f : AdjunctiblePart.of (Cat.of ℕ) ⟶ AdjunctiblePart.of (Cat.of ℕ),
      f.1 = Cat.natShift 0 := by
  rintro ⟨f, hf⟩
  obtain ⟨r, -, ⟨adj⟩⟩ := exists_hasAllAdjoints_rightAdjoint f.2
  rw [hf] at adj
  exact (Cat.isEmpty_adjunction_natShift_zero r).false adj

/-- The adjunctible part is smaller than the auxiliary subbicategory `B^(1)`: the predecessor
of `ℕ` has a right adjoint and a left adjoint in `Cat`, and it is not a 1-cell of the
adjunctible part of `Cat`, since its right adjoint has no right adjoint. -/
theorem isLeftAdjoint_isRightAdjoint_and_not_exists_hom_natShift_one :
    IsLeftAdjoint (Cat.natShift 1) ∧ IsRightAdjoint (Cat.natShift 1) ∧
      ¬ ∃ f : AdjunctiblePart.of (Cat.of ℕ) ⟶ AdjunctiblePart.of (Cat.of ℕ),
        f.1 = Cat.natShift 1 := by
  refine ⟨.mk (Cat.natShiftAdjunction 0), .mk (Cat.natShiftAdjunction 1), ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨r, hr, ⟨adj⟩⟩ := exists_hasAllAdjoints_rightAdjoint f.2
  obtain ⟨r', -, ⟨adj'⟩⟩ := exists_hasAllAdjoints_rightAdjoint hr
  rw [hf] at adj
  exact (Cat.isEmpty_adjunction_of_adjunction_natShift_one adj).false adj'

/-- The bicategory `B^adj` keeps all the 2-cells between its 1-cells, not only the invertible
ones: between the 1-cells `n ↦ 2 n` and `n ↦ 2 n + 1` of the adjunctible part of `Cat` there is
a 2-cell in one direction and none in the other. -/
theorem exists_hom_and_isEmpty_hom :
    ∃ (f g : AdjunctiblePart.of (Cat.of ℤ) ⟶ AdjunctiblePart.of (Cat.of ℤ)),
      f.1 = Cat.intDouble 0 ∧ g.1 = Cat.intDouble (0 + 1) ∧ Nonempty (f ⟶ g) ∧ IsEmpty (g ⟶ f) := by
  obtain ⟨⟨f, hf'⟩, hf⟩ := exists_hom_intDouble 0
  obtain ⟨⟨g, hg'⟩, hg⟩ := exists_hom_intDouble (0 + 1)
  cases hf
  cases hg
  exact ⟨⟨_, hf'⟩, ⟨_, hg'⟩, rfl, rfl, ⟨Cat.intDoubleHom 0⟩, Cat.isEmpty_intDouble_succ_hom 0⟩

end CategoryTheory.Bicategory.AdjunctibleSanity
