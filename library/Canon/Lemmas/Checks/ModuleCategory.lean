/-
Module categories and module functors given by their associativity constraints alone.
-/
import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.CStarModule
import Canon.TensorCat.ModuleEnd
import Canon.TensorCat.ModuleEquivalent
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Module categories given by their associativity constraints alone

Etingof, Gelaki, Nikshych and Ostrik define a module category over a monoidal category (Definition
7.1.1) by a product and an associativity constraint with the pentagon law (7.2), where the unit
object acts by an autoequivalence, and leave to the reader that this is the same as having a unit
constraint with the triangle law (7.4), as in Mathlib's actions.  In the same way the compatibility
of a module functor with the unit constraints (7.7) follows from the one with the associativity
constraints (7.6), and the unit constraint of a unitary module category is unitary, which Reutter's
definition does not ask.

* `Checks.ModuleCategory.existsUnique_unit`: the unit constraint exists and is unique.
* `Checks.ModuleCategory.action`: the action in the sense of Mathlib, which is the one of
  `TensorCat.IsModuleCategory`.
* `Checks.ModuleCategory.existsUnique_leftLinear`: module functors, which are the objects of
  `TensorCat.ModuleEnd`, without the law (7.7).
* `Checks.ModuleCategory.isModuleEquivalent_iff`: equivalent module categories in this form.
* `Checks.ModuleCategory.isCStarModuleCategory_iff`: unitary module categories without a condition
  on the unit constraint.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace Checks.ModuleCategory

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

section Action

variable {T : C ⥤ M ⥤ M}
  (m : ∀ (X Y : C) (N : M), (T.obj (X ⊗ Y)).obj N ≅ (T.obj X).obj ((T.obj Y).obj N))
  (natural : ∀ {X X' Y Y' : C} {N N' : M} (f : X ⟶ X') (g : Y ⟶ Y') (h : N ⟶ N'),
    (T.map (f ⊗ₘ g)).app N ≫ (T.obj (X' ⊗ Y')).map h ≫ (m X' Y' N').hom =
      (m X Y N).hom ≫ (T.map f).app _ ≫ (T.obj X').map ((T.map g).app N ≫ (T.obj Y').map h))
  (pentagon : ∀ (X Y Z : C) (N : M),
    (T.map (α_ X Y Z).hom).app N ≫ (m X (Y ⊗ Z) N).hom ≫ (T.obj X).map (m Y Z N).hom =
      (m (X ⊗ Y) Z N).hom ≫ (m X Y _).hom)

include natural

/-- The associativity constraint is natural in the object acted on. -/
theorem natural_right {X Y : C} {N N' : M} (h : N ⟶ N') :
    (T.obj (X ⊗ Y)).map h ≫ (m X Y N').hom = (m X Y N).hom ≫ (T.obj X).map ((T.obj Y).map h) := by
  simpa using natural (𝟙 X) (𝟙 Y) h

/-- The associativity constraint is natural in the first acting object. -/
theorem natural_left {X X' Y : C} {N : M} (f : X ⟶ X') :
    (T.map (f ▷ Y)).app N ≫ (m X' Y N).hom = (m X Y N).hom ≫ (T.map f).app _ := by
  simpa using natural f (𝟙 Y) (𝟙 N)

/-- The associativity constraint is natural in the second acting object. -/
theorem natural_middle {X Y Y' : C} {N : M} (g : Y ⟶ Y') :
    (T.map (X ◁ g)).app N ≫ (m X Y' N).hom = (m X Y N).hom ≫ (T.obj X).map ((T.map g).app N) := by
  simpa using natural (𝟙 X) g (𝟙 N)

include pentagon

/-- A unit constraint that satisfies the triangle law (7.4) for the unit object of the acting
category satisfies it for every object. -/
theorem triangle_of_unit {l : T.obj (𝟙_ C) ≅ 𝟭 M}
    (hl : ∀ N, (T.map (λ_ (𝟙_ C)).hom).app N = (m _ _ N).hom ≫ (T.obj (𝟙_ C)).map (l.hom.app N))
    (X : C) (N : M) :
    (T.map (ρ_ X).hom).app N = (m X (𝟙_ C) N).hom ≫ (T.obj X).map (l.hom.app N) := by
  have h := pentagon X (𝟙_ C) (𝟙_ C) N =≫ (T.obj X).map ((T.obj (𝟙_ C)).map (l.hom.app N))
  simp only [Category.assoc, ← Functor.map_comp] at h
  rw [← hl, ← natural_middle m natural, ← natural_right m natural, ← Category.assoc,
    ← Category.assoc] at h
  replace h := (cancel_mono _).1 h
  rw [← NatTrans.comp_app, ← T.map_comp, triangle] at h
  rw [← cancel_epi ((T.map ((ρ_ X).hom ▷ 𝟙_ C)).app N),
    reassoc_of% natural_left m natural (Y := 𝟙_ C) (N := N) (ρ_ X).hom,
    ← NatTrans.naturality, reassoc_of% h]
  rfl

/-- Such a unit constraint is compatible with the left unit constraint of the acting category. -/
theorem left_triangle_of_unit [(T.obj (𝟙_ C)).Faithful] {l : T.obj (𝟙_ C) ≅ 𝟭 M}
    (hl : ∀ N, (T.map (λ_ (𝟙_ C)).hom).app N = (m _ _ N).hom ≫ (T.obj (𝟙_ C)).map (l.hom.app N))
    (X : C) (N : M) :
    (T.map (λ_ X).hom).app N = (m (𝟙_ C) X N).hom ≫ l.hom.app _ := by
  apply (T.obj (𝟙_ C)).map_injective
  have h := pentagon (𝟙_ C) (𝟙_ C) X N =≫ (T.obj (𝟙_ C)).map (l.hom.app _)
  have h' := triangle_of_unit m natural pentagon hl (𝟙_ C) ((T.obj X).obj N)
  rw [Category.assoc, Category.assoc, Category.assoc, ← h', ← natural_left m natural] at h
  rw [← triangle, T.map_comp, NatTrans.comp_app, Category.assoc, cancel_epi,
    natural_middle m natural, cancel_epi] at h
  rw [← h, Functor.map_comp]

/-- A module category given by its product and its associativity constraint, on which the unit
object acts by an autoequivalence, has exactly one unit constraint. -/
theorem existsUnique_unit [(T.obj (𝟙_ C)).IsEquivalence] :
    ∃! l : T.obj (𝟙_ C) ≅ 𝟭 M, ∀ (X : C) (N : M),
      (T.map (ρ_ X).hom).app N = (m X (𝟙_ C) N).hom ≫ (T.obj X).map (l.hom.app N) := by
  let U := T.obj (𝟙_ C)
  let l : U ≅ 𝟭 M := NatIso.ofComponents
    (fun N ↦ U.preimageIso ((m (𝟙_ C) (𝟙_ C) N).symm ≪≫ (T.mapIso (λ_ (𝟙_ C))).app N)) (by
      intro N N' h
      apply U.map_injective
      rw [← cancel_epi (m (𝟙_ C) (𝟙_ C) N).hom]
      have h₁ := natural_right m natural (X := 𝟙_ C) (Y := 𝟙_ C) h
      simp [U, ← reassoc_of% h₁])
  refine ⟨l, triangle_of_unit m natural pentagon fun N ↦ ?_, fun l' h ↦ ?_⟩
  · simp [l, U]
  · ext N
    apply U.map_injective
    rw [← cancel_epi (m (𝟙_ C) (𝟙_ C) N).hom]
    refine (h (𝟙_ C) N).symm.trans ?_
    simp [l, U, unitors_equal]

/-- The action of a monoidal category, in the sense of Mathlib, given by a product and an
associativity constraint for which the unit object acts by an autoequivalence. -/
@[instance_reducible]
noncomputable def action [(T.obj (𝟙_ C)).IsEquivalence] : MonoidalLeftAction C M :=
  have h := (existsUnique_unit m natural pentagon).exists.choose_spec
  { actionObj X N := (T.obj X).obj N
    actionHomLeft f N := (T.map f).app N
    actionHomRight X _ _ f := (T.obj X).map f
    actionAssocIso := m
    actionUnitIso := (existsUnique_unit m natural pentagon).exists.choose.app
    actionHom_comp := by simp
    actionAssocIso_hom_naturality f g h := by simpa using natural f g h
    actionUnitIso_hom_naturality f := by simp
    whiskerLeft_actionHomLeft X _ _ f N := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact natural_middle m natural f
    whiskerRight_actionHomLeft Y f N := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact natural_left m natural f
    associator_actionHom := pentagon
    leftUnitor_actionHom X N := left_triangle_of_unit m natural pentagon
      (fun N ↦ by rw [unitors_equal]; exact h _ N) X N
    rightUnitor_actionHom := h }

end Action

section Functor

open MonoidalLeftAction

variable [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The unit object of the acting category acts faithfully. -/
theorem eq_of_unit_actionHomRight_eq {m m' : M} {f g : m ⟶ m'} (h : 𝟙_ C ⊴ₗ f = 𝟙_ C ⊴ₗ g) :
    f = g := by
  simpa using h

/-- A module functor is determined by its comparisons `F (c ⊙ m) ≅ c ⊙ F m`. -/
theorem leftLinear_ext {F : M ⥤ N} {L L' : F.LeftLinear C}
    (h : ∀ (c : C) (m : M), L.δₗ c m = L'.δₗ c m) : L = L' := by
  have h' (c : C) (m : M) : L.μₗ c m = L'.μₗ c m :=
    calc L.μₗ c m = L.μₗ c m ≫ L'.δₗ c m ≫ L'.μₗ c m := by rw [L'.δₗ_comp_μₗ, Category.comp_id]
      _ = L'.μₗ c m := by rw [← h, ← Category.assoc, L.μₗ_comp_δₗ, Category.id_comp]
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := L
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := L'
  obtain rfl : μ = μ' := funext₂ h'
  obtain rfl : δ = δ' := funext₂ h
  rfl

/-- A functor `F` with natural isomorphisms `s : F (c ⊙ m) ≅ c ⊙ F m` compatible with the
associativity constraints is a module functor in exactly one way. -/
theorem existsUnique_leftLinear {F : M ⥤ N} (s : ∀ (c : C) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m)
    (natural : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      F.map (f ⊙ₗₘ g) ≫ (s c' m').hom = (s c m).hom ≫ (f ⊙ₗₘ F.map g))
    (assoc : ∀ (c c' : C) (m : M),
      F.map (αₗ c c' m).hom ≫ (s c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (s c' m).hom =
        (s (c ⊗ c') m).hom ≫ (αₗ c c' (F.obj m)).hom) :
    ∃! L : F.LeftLinear C, ∀ (c : C) (m : M), L.δₗ c m = (s c m).hom := by
  have left {c c' : C} (f : c ⟶ c') (m : M) :
      F.map (f ⊵ₗ m) ≫ (s c' m).hom = (s c m).hom ≫ f ⊵ₗ F.obj m := by
    simpa using natural f (𝟙 m)
  have right (c : C) {m m' : M} (g : m ⟶ m') :
      F.map (c ⊴ₗ g) ≫ (s c m').hom = (s c m).hom ≫ c ⊴ₗ F.map g := by
    simpa using natural (𝟙 c) g
  have unit (m : M) : (s (𝟙_ C) m).hom ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom := by
    apply eq_of_unit_actionHomRight_eq (C := C)
    have h := assoc (𝟙_ C) (𝟙_ C) m =≫ 𝟙_ C ⊴ₗ (λₗ (F.obj m)).hom
    rw [Category.assoc, Category.assoc, Category.assoc, ← rightUnitor_actionHom, ← left,
      rightUnitor_actionHom, F.map_comp, Category.assoc, cancel_epi, right, cancel_epi,
      ← actionHomRight_comp] at h
    exact h
  refine ⟨{ μₗ c m := (s c m).inv
            δₗ c m := (s c m).hom
            μₗ_naturality_left f m := by rw [Iso.eq_inv_comp, ← Category.assoc, ← left]; simp
            μₗ_naturality_right c _ _ f := by
              rw [Iso.eq_inv_comp, ← Category.assoc, ← right]
              simp
            μₗ_associativity c c' m := by
              rw [Iso.inv_comp_eq, ← cancel_mono (s c (c' ⊙ₗ m)).hom,
                ← cancel_mono (c ⊴ₗ (s c' m).hom)]
              simpa using assoc c c' m
            μₗ_unitality m := by rw [Iso.eq_inv_comp, unit]
            δₗ_naturality_left := left
            δₗ_naturality_right := right
            δₗ_associativity c c' m := (assoc c c' m).symm
            δₗ_unitality_inv m := by
              rw [← cancel_mono (λₗ (F.obj m)).hom, Category.assoc, unit]
              simp
            μₗ_comp_δₗ := by simp
            δₗ_comp_μₗ := by simp }, fun _ _ ↦ rfl, fun L hL ↦ leftLinear_ext hL⟩

/-- Two module categories are equivalent exactly when there is a linear equivalence with natural
isomorphisms `F (c ⊙ m) ≅ c ⊙ F m` compatible with the associativity constraints. -/
theorem isModuleEquivalent_iff (k : Type w) [Semiring k] [Preadditive M] [Linear k M]
    [Preadditive N] [Linear k N] :
    IsModuleEquivalent k C M N ↔
      ∃ (F : M ⥤ N) (s : ∀ (c : C) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m),
        F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
        (∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
          F.map (f ⊙ₗₘ g) ≫ (s c' m').hom = (s c m).hom ≫ (f ⊙ₗₘ F.map g)) ∧
        ∀ (c c' : C) (m : M), F.map (αₗ c c' m).hom ≫ (s c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (s c' m).hom =
          (s (c ⊗ c') m).hom ≫ (αₗ c c' (F.obj m)).hom := by
  constructor
  · rintro ⟨F, _, hA, hL, hE⟩
    exact ⟨F, fun c m ↦ (Functor.LeftLinear.μₗIso F c m).symm, hE, hA, hL,
      by simp [actionHom_def], by simp⟩
  · rintro ⟨F, s, hE, hA, hL, natural, assoc⟩
    obtain ⟨L, -⟩ := existsUnique_leftLinear s natural assoc
    exact ⟨F, L, hA, hL, hE⟩

end Functor

section Unitary

open MonoidalLeftAction DaggerCategory

/-- The unit constraint of a unitary module category need not be asked to be unitary: it is
determined by the unitary associativity constraint. -/
theorem isCStarModuleCategory_iff [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
    [IsCStarFusion C] [MonoidalLeftAction C M] [Preadditive M] [Linear ℂ M] [DaggerCategory M] :
    IsCStarModuleCategory C M ↔
      IsModuleCategory ℂ C M ∧ (IsFiniteAbelian ℂ M ∧ IsSemisimple M) ∧
      (∀ {m m' : M} (f : m ⟶ m'), dagger f ≫ f = 0 → f = 0) ∧ IsCStarPositive M ∧
      (∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
        dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
      ∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv := by
  constructor
  · intro h
    exact ⟨inferInstance, h.finite_semisimple, h.eq_zero_of_dagger_comp_self, h.cstarPositive,
      h.dagger_actionHom, h.dagger_actionAssocIso⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine { h₁ with
      finite_semisimple := h₂
      eq_zero_of_dagger_comp_self := h₃
      cstarPositive := h₄
      dagger_actionHom := h₅
      dagger_actionAssocIso := h₆
      dagger_actionUnitIso m := ?_ }
    have left {c c' : C} (f : c ⟶ c') (m : M) : dagger (f ⊵ₗ m) = dagger f ⊵ₗ m := by
      simpa [dagger_id] using h₅ f (𝟙 m)
    have right (c : C) {m m' : M} (g : m ⟶ m') : dagger (c ⊴ₗ g) = c ⊴ₗ dagger g := by
      simpa [dagger_id] using h₅ (𝟙 c) g
    have h := congr(dagger $(rightUnitor_actionHom (𝟙_ C) m))
    rw [left, IsUnitaryFusion.dagger_rightUnitor, dagger_comp, right, h₆] at h
    apply eq_of_unit_actionHomRight_eq (C := C)
    rw [← cancel_mono (αₗ (𝟙_ C) (𝟙_ C) m).inv, ← h, ← cancel_epi ((ρ_ (𝟙_ C)).hom ⊵ₗ m),
      hom_inv_actionHomLeft, rightUnitor_actionHom]
    simp

end Unitary

end Checks.ModuleCategory
