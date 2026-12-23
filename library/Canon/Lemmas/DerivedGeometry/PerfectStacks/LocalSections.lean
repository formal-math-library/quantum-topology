import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentJoin
import Canon.Lemmas.DerivedGeometry.PerfectStacks.SectionLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.SectionRing

/-!
# Inverting a section computes restriction to an open

In a symmetric monoidal triangulated category let idempotent objects play the structure sheaves of
opens, pushed forward, and fix one, `x₀ : 𝟙 ⟶ X₀`.  A section `z` of a commutative monoid `Q`
localises at `N` if the maps `Hom (𝟙, Q ⊗ N) ⟶ Hom (𝟙, Q ⊗ (N ⊗ X₀))` are bijective up to powers
of `z`.  This is preserved by maps of monoids that are invertible at `N` and by multiplying `z`,
and it says that a section of `Q` that vanishes on `X₀` is killed by a power of `z`.

## Main results

* `DerivedGeometry.PerfectStacks.localisesAt_iff_of_isMonHom`: change of the open.
* `DerivedGeometry.PerfectStacks.localisesAt_pow_of_factor`: sections `g * t` with `g` of degree
  zero.
* `DerivedGeometry.PerfectStacks.exists_pow_mul_eq_zero_of_localisesAt`: torsion.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open scoped MonObj

universe v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map of objects under the unit is invertible on the objects local for both. -/
lemma isIso_whiskerRight_of_comp_eq {A B N : C} {a : 𝟙_ C ⟶ A} {b : 𝟙_ C ⟶ B} (r : A ⟶ B)
    (hr : a ≫ r = b) [IsIso (a ▷ N)] [IsIso (b ▷ N)] : IsIso (r ▷ N) := by
  have : IsIso (a ▷ N ≫ r ▷ N) := by
    rw [← comp_whiskerRight, hr]
    infer_instance
  exact IsIso.of_isIso_comp_left (a ▷ N) (r ▷ N)

/-- An object tensored on the right with a local object is local. -/
lemma isIso_whiskerRight_tensor_of_isIso {E M : C} {e : 𝟙_ C ⟶ E} (h : IsIso (e ▷ M)) (N : C) :
    IsIso (e ▷ (M ⊗ N)) := by
  rw [whiskerRight_tensor]
  infer_instance

/-- Tensoring the map on the left keeps it invertible. -/
lemma isIso_whiskerLeft_whiskerRight' (P : C) {A B N : C} (r : A ⟶ B) [IsIso (r ▷ N)] :
    IsIso ((P ◁ r) ▷ N) := by
  have h : (P ◁ r) ▷ N = (α_ P A N).hom ≫ P ◁ (r ▷ N) ≫ (α_ P B N).inv := by simp
  rw [h]
  infer_instance

variable [Preadditive C] [MonoidalPreadditive C] [SymmetricCategory C] {X₀ : C}
  (x₀ : 𝟙_ C ⟶ X₀)

/-- Restriction of the maps to `Q ⊗ N` to the open `x₀`. -/
def restrictTo (Q : C) : tensorLeft Q ⟶ tensorRight X₀ ⋙ tensorLeft Q where
  app N := Q ◁ ((ρ_ N).inv ≫ N ◁ x₀)
  naturality M N g := by
    change Q ◁ g ≫ Q ◁ ((ρ_ N).inv ≫ N ◁ x₀) = Q ◁ ((ρ_ M).inv ≫ M ◁ x₀) ≫ Q ◁ (g ▷ X₀)
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      rightUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]

/-- An endomorphism of `Q`, on `Q ⊗ -`. -/
abbrev onTensor {Q : C} (φ : Q ⟶ Q) : tensorLeft Q ⟶ tensorLeft Q := (curriedTensor C).map φ

/-- An endomorphism of `Q`, on `Q ⊗ (- ⊗ X₀)`. -/
abbrev onTensorOpen {Q : C} (φ : Q ⟶ Q) :
    tensorRight X₀ ⋙ tensorLeft Q ⟶ tensorRight X₀ ⋙ tensorLeft Q :=
  Functor.whiskerLeft (tensorRight X₀) (onTensor φ)

omit [Preadditive C] [MonoidalPreadditive C] [SymmetricCategory C] in
/-- Restriction commutes with endomorphisms of `Q`. -/
lemma onTensor_restrictTo {Q : C} (φ : Q ⟶ Q) :
    onTensor φ ≫ restrictTo x₀ Q = restrictTo x₀ Q ≫ onTensorOpen φ := by
  ext N
  exact (whisker_exchange φ ((ρ_ N).inv ≫ N ◁ x₀)).symm

variable {P Q Q' U : C} [MonObj P] [IsCommMonObj P] [MonObj Q] [IsCommMonObj Q] [MonObj Q']
  [IsCommMonObj Q'] [MonObj U] [IsCommMonObj U]

/-- The section `z` of `Q` computes restriction to `x₀` at `N`. -/
def LocalisesAt (z : Sections Q) (N : C) : Prop :=
  IsLocalisedAt (𝟙_ C) (onTensor (mulBy (show 𝟙_ C ⟶ Q from z)))
    (onTensorOpen (mulBy (show 𝟙_ C ⟶ Q from z))) (restrictTo x₀ Q) N

/-- Change of the open along a map of monoids that is invertible at `N`. -/
theorem localisesAt_iff_of_isMonHom (r : Q ⟶ Q') [IsMonHom r] (z : Sections Q) (N : C)
    [IsIso (r ▷ N)] : LocalisesAt x₀ z N ↔ LocalisesAt x₀ (Sections.map r z) N := by
  have hz : mulBy (show 𝟙_ C ⟶ Q from z) ≫ r =
      r ≫ mulBy (show 𝟙_ C ⟶ Q' from Sections.map r z) := mulBy_comp r _
  have : IsIso (((curriedTensor C).map r).app N) := ‹IsIso (r ▷ N)›
  have : IsIso ((Functor.whiskerLeft (tensorRight X₀) ((curriedTensor C).map r)).app N) := by
    change IsIso (r ▷ (N ⊗ X₀))
    rw [whiskerRight_tensor]
    infer_instance
  have h : onTensor (mulBy (show 𝟙_ C ⟶ Q from z)) ≫ (curriedTensor C).map r =
      (curriedTensor C).map r ≫ onTensor (mulBy (show 𝟙_ C ⟶ Q' from Sections.map r z)) := by
    rw [← Functor.map_comp, hz, Functor.map_comp]
  refine isLocalisedAt_iff_of_natTrans ((curriedTensor C).map r)
    (Functor.whiskerLeft (tensorRight X₀) ((curriedTensor C).map r)) h ?_ ?_ N
  · exact (Functor.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (Functor.whiskerLeft (tensorRight X₀)) h).trans (Functor.whiskerLeft_comp _ _ _))
  · ext M
    exact whisker_exchange r ((ρ_ M).inv ≫ M ◁ x₀)

/-- Multiplying a localising section leaves it localising. -/
theorem localisesAt_mul {a : Sections Q} {N : C} (h : LocalisesAt x₀ a N) (b : Sections Q) :
    LocalisesAt x₀ (a * b) N := by
  have key : ∀ {φ ψ : Q ⟶ Q}, onTensor (φ ≫ ψ) = onTensor φ ≫ onTensor ψ := fun {φ ψ} =>
    (curriedTensor C).map_comp φ ψ
  have hab : mulBy (show 𝟙_ C ⟶ Q from a) ≫ mulBy (show 𝟙_ C ⟶ Q from b) =
      mulBy (show 𝟙_ C ⟶ Q from b) ≫ mulBy (show 𝟙_ C ⟶ Q from a) := by
    rw [← mulBy_mul, ← mulBy_mul, mul_comm]
  unfold LocalisesAt
  rw [mul_comm a b, mulBy_mul, onTensorOpen, key, Functor.whiskerLeft_comp]
  refine h.comp (onTensor_restrictTo x₀ _) ?_ ?_
  · rw [← key, ← key, hab]
  · rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, ← key, ← key, hab]

/-- The sections of degree zero of `P ⊗ U`. -/
def degreeZero (P U : C) [MonObj P] : U ⟶ P ⊗ U := (λ_ U).inv ≫ η[P] ▷ U

omit [Preadditive C] [MonoidalPreadditive C] [IsCommMonObj P] [IsCommMonObj U] in
instance : IsMonHom (degreeZero P U) := by
  have h : degreeZero P U = (λ_ U).inv ≫ (η[P] ⊗ₘ 𝟙 U) := by rw [tensorHom_id]; rfl
  have : IsMonHom η[P] :=
    ⟨Category.id_comp _, by
      change (λ_ (𝟙_ C)).hom ≫ η[P] = (η[P] ⊗ₘ η[P]) ≫ μ
      rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]⟩
  rw [h]
  infer_instance

/-- A section of `U` localises on `P ⊗ N` exactly as on `N` after base change to `P ⊗ U`. -/
theorem localisesAt_degreeZero (g : Sections U) (N : C) (h : LocalisesAt x₀ g (P ⊗ N)) :
    LocalisesAt x₀ (Sections.map (degreeZero P U) g) N := by
  let φ := mulBy (show 𝟙_ C ⟶ U from g)
  have hg : mulBy (show 𝟙_ C ⟶ P ⊗ U from Sections.map (degreeZero P U) g) = P ◁ φ :=
    mulBy_tensor (show 𝟙_ C ⟶ U from g)
  let β : tensorLeft (P ⊗ U) ⟶ tensorLeft P ⋙ tensorLeft U :=
    { app := fun M => (β_ P U).hom ▷ M ≫ (α_ U P M).hom
      naturality := fun M M' f => by
        change (P ⊗ U) ◁ f ≫ (β_ P U).hom ▷ M' ≫ (α_ U P M').hom =
          ((β_ P U).hom ▷ M ≫ (α_ U P M).hom) ≫ U ◁ (P ◁ f)
        rw [whisker_exchange_assoc, Category.assoc, associator_naturality_right] }
  let ψ : tensorLeft P ⋙ tensorLeft U ⟶ tensorLeft P ⋙ tensorLeft U :=
    Functor.whiskerLeft (tensorLeft P) (onTensor φ)
  let ψ' := Functor.whiskerLeft (tensorLeft P) (onTensorOpen (X₀ := X₀) φ)
  let res := Functor.whiskerLeft (tensorLeft P) (restrictTo x₀ U)
  let β' : tensorRight X₀ ⋙ tensorLeft (P ⊗ U) ⟶ tensorLeft P ⋙ tensorRight X₀ ⋙ tensorLeft U :=
    { app := fun M => (β_ P U).hom ▷ (M ⊗ X₀) ≫ (α_ U P (M ⊗ X₀)).hom ≫ U ◁ (α_ P M X₀).inv
      naturality := fun M M' f => by
        change (P ⊗ U) ◁ (f ▷ X₀) ≫ _ = _ ≫ U ◁ ((P ◁ f) ▷ X₀)
        rw [whisker_exchange_assoc, associator_naturality_right_assoc]
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          associator_inv_naturality_middle] }
  have : IsIso (β.app N) := by dsimp [β]; infer_instance
  have : IsIso (β'.app N) := by dsimp [β']; infer_instance
  have e : ∀ M : C, (P ◁ φ) ▷ M ≫ (β_ P U).hom ▷ M ≫ (α_ U P M).hom =
      ((β_ P U).hom ▷ M ≫ (α_ U P M).hom) ≫ φ ▷ (P ⊗ M) := fun M => by
    rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
      comp_whiskerRight_assoc, associator_naturality_left, Category.assoc]
  have hl : IsLocalisedAt (𝟙_ C) ψ ψ' res N :=
    ⟨fun y => by
      obtain ⟨k, x, hx⟩ := h.exists_preimage y
      exact ⟨k, x, hx⟩, fun x hx => h.exists_eq_zero x hx⟩
  refine (isLocalisedAt_iff_of_natTrans β β' ?_ ?_ ?_ N).2 hl <;> ext M
  · rw [hg]
    exact e M
  · rw [hg]
    change (P ◁ φ) ▷ (M ⊗ X₀) ≫ _ = _ ≫ φ ▷ ((P ⊗ M) ⊗ X₀)
    dsimp [β']
    rw [reassoc_of% (e (M ⊗ X₀))]
    simp only [Category.assoc, whisker_exchange]
  · change (P ⊗ U) ◁ ((ρ_ M).inv ≫ M ◁ x₀) ≫ _ = _ ≫ U ◁ ((ρ_ (P ⊗ M)).inv ≫ (P ⊗ M) ◁ x₀)
    dsimp [β, β']
    rw [whisker_exchange_assoc, associator_naturality_right_assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    congr 3
    simp

/-- A positive power of a product `g * t`, with `g` of degree zero and localising, localises. -/
theorem localisesAt_pow_of_factor {f : Sections (P ⊗ U)} {g : Sections U} {t : Sections (P ⊗ U)}
    (hf : f = Sections.map (degreeZero P U) g * t) (hg : ∀ N, LocalisesAt x₀ g N) {n : ℕ}
    (hn : 0 < n) (N : C) : LocalisesAt x₀ (f ^ n) N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [hf, mul_pow, pow_add, pow_one, mul_assoc]
  exact localisesAt_mul x₀ (localisesAt_degreeZero x₀ g N (hg _)) _

/-- Iterating the multiplication by `z` is multiplication by a power of `z`. -/
lemma iterateHom_onTensor (z : Sections Q) {N : C} (k : ℕ) (x : 𝟙_ C ⟶ Q ⊗ N) :
    iterateHom (𝟙_ C) (onTensor (mulBy (show 𝟙_ C ⟶ Q from z))) k x =
      x ≫ mulBy (show 𝟙_ C ⟶ Q from z ^ k) ▷ N := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, show (show 𝟙_ C ⟶ Q from (1 : Sections Q)) = η[Q] from rfl, mulBy_one,
      id_whiskerRight, Category.comp_id]
    rfl
  | succ k ih =>
    refine (ih (x ≫ mulBy (show 𝟙_ C ⟶ Q from z) ▷ N)).trans ?_
    rw [Category.assoc, ← comp_whiskerRight, ← mulBy_mul, ← pow_succ]

/-- A section of `Q` that vanishes on `x₀` is killed by a power of a section localising at an
idempotent `s : 𝟙 ⟶ S` that acts invertibly on `Q`. -/
theorem exists_pow_mul_eq_zero_of_localisesAt {S : C} {s : 𝟙_ C ⟶ S} (hs : IsIso (Q ◁ s))
    (z x : Sections Q) (h : LocalisesAt x₀ z S)
    (hx : (show 𝟙_ C ⟶ Q from x) ≫ (ρ_ Q).inv ≫ Q ◁ x₀ = 0) : ∃ r : ℕ, z ^ r * x = 0 := by
  have : IsIso ((tensorLeft Q).map s) := hs
  have : IsIso ((tensorRight X₀ ⋙ tensorLeft Q).map s) := by
    have h' : Q ◁ (s ▷ X₀) = (α_ Q (𝟙_ C) X₀).inv ≫ (Q ◁ s) ▷ X₀ ≫ (α_ Q S X₀).hom := by simp
    change IsIso (Q ◁ (s ▷ X₀))
    rw [h']
    infer_instance
  obtain ⟨r, hr⟩ := (h.of_map s).exists_eq_zero
    ((show 𝟙_ C ⟶ Q from x) ≫ (ρ_ Q).inv) (by
      change ((show 𝟙_ C ⟶ Q from x) ≫ (ρ_ Q).inv) ≫ Q ◁ ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ x₀) = 0
      rw [show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ x₀ = x₀ ≫ (λ_ X₀).inv by
          rw [← unitors_inv_equal, leftUnitor_inv_naturality],
        MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (ρ_ Q).inv,
        ← Category.assoc, hx, zero_comp])
  refine ⟨r, ?_⟩
  rw [iterateHom_onTensor, Category.assoc, ← rightUnitor_inv_naturality, ← Category.assoc] at hr
  have hr' := (cancel_mono (ρ_ Q).inv).1 (hr.trans zero_comp.symm)
  rw [comp_mulBy] at hr'
  exact hr'

section Torsion

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]

/-- A section localises if it kills, after enough multiplications, the sections of the objects that
vanish on the open. -/
theorem localisesAt_of_torsion
    (hx₀ : IsIdempotentObject x₀) (z : Sections Q)
    (h : ∀ F : C, IsZero (F ⊗ X₀) → ∀ x : 𝟙_ C ⟶ Q ⊗ F,
      ∃ k, iterateHom (𝟙_ C) (onTensor (mulBy (show 𝟙_ C ⟶ Q from z))) k x = 0) (N : C) :
    LocalisesAt x₀ z N := by
  let res : N ⟶ N ⊗ X₀ := (ρ_ N).inv ≫ N ◁ x₀
  obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ res
  have hF : IsZero (F ⊗ X₀) := by
    refine Triangle.isZero₁_of_isIso₂ _ ((tensorRight X₀).map_distinguished _ hT) ?_
    change IsIso (res ▷ X₀)
    have h' : res ▷ X₀ = (ρ_ N).inv ▷ X₀ ≫ (α_ N (𝟙_ C) X₀).hom ≫ N ◁ (x₀ ▷ X₀) ≫
        (α_ N X₀ X₀).inv := by simp [res]
    have := hx₀.1
    rw [h']
    infer_instance
  have hF₁ : IsZero (F⟦(1 : ℤ)⟧ ⊗ X₀) := ((shiftFunctor C (1 : ℤ)).map_isZero hF).of_iso
    (((tensorRight X₀).commShiftIso (1 : ℤ)).app F)
  have hQ := (tensorLeft Q).map_distinguished _ hT
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := h _ hF₁ ((show 𝟙_ C ⟶ Q ⊗ (N ⊗ X₀) from y) ≫ Q ◁ δ)
    rw [iterateHom_onTensor, Category.assoc, whisker_exchange, ← Category.assoc] at hk
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hQ
      ((show 𝟙_ C ⟶ Q ⊗ (N ⊗ X₀) from y) ≫
        mulBy (show 𝟙_ C ⟶ Q from z ^ k) ▷ (N ⊗ X₀)) (by
          change _ ≫ (Q ◁ δ ≫ ((tensorLeft Q).commShiftIso (1 : ℤ)).hom.app F) = 0
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hk).trans zero_comp))
    exact ⟨k, x, hx.symm.trans (iterateHom_onTensor z k (N := N ⊗ X₀) y).symm⟩
  · obtain ⟨x', hx'⟩ : ∃ x' : 𝟙_ C ⟶ Q ⊗ F, (show 𝟙_ C ⟶ Q ⊗ N from x) = x' ≫ Q ◁ a :=
      Triangle.coyoneda_exact₂ _ hQ x hx
    obtain ⟨k, hk⟩ := h F hF x'
    refine ⟨k, ?_⟩
    rw [iterateHom_onTensor] at hk
    refine (iterateHom_onTensor z k x).trans ?_
    rw [hx', Category.assoc, whisker_exchange, ← Category.assoc, hk, zero_comp]

end Torsion

end DerivedGeometry.PerfectStacks
