/-
Tests for global symmetry groups of topological field theories.
-/
import Canon.Bordism.GlobalSymmetry
import Canon.Bordism.TwoDim
import Canon.Lemmas.ComplementaryLemmas.TQFT.ScalarAction
import Canon.Lemmas.Bordism.ColouringSymmetry
import Canon.Lemmas.Bordism.TwoDim
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tests for `BordismB.TQFT.GlobalSymmetry`

* Examples: every group is a global symmetry group of every theory through the trivial actions
  (`trivialSymmetry`).  The symmetric group of the colours is a global symmetry group of the
  colouring theory, a permutation `σ` sending a function `f` on colourings to
  `c ↦ f (σ⁻¹ ∘ c)` (`renameSymmetry`, `renameSymmetry_action_apply`,
  `exists_globalSymmetry_rename`); on the module of the circle, the functions on the set of
  colours, this action is not trivial and an element and its inverse act differently
  (`renameAction_swap_ne`, `renameAction_ne_inv`).
* Properties: the unit of the group acts as the identity and products act as composites
  (`action_one`, `action_one_colouring`, `action_mul`); the maps of bordisms send invariant
  vectors to invariant vectors (`map_invariant`); the group fixes the vacuum vector in the module of
  the empty manifold (`action_vacuum`); a global symmetry restricts along a homomorphism of groups
  (`comap`).
* Symmetries are automorphisms: the global symmetries of a theory by `G` are the homomorphisms from
  `G` to the group of automorphisms of the theory in the category of theories, whose morphisms are
  the monoidal natural transformations (`globalSymmetryEquiv`).
* What fails: multiplying every module by the same number is no global symmetry, of any theory,
  unless the number is `1` (`eq_one_of_action_eq_smul`, `not_exists_globalSymmetry_scalar`),
  although it commutes with all maps of bordisms (`map_scalarAction`).  Multiplying the module of
  `S` by the number of colourings of `S` respects disjoint unions, but it is no global symmetry of
  the colouring theory of circles, since the map of the disc does not commute with it
  (`not_exists_globalSymmetry_colouringNumber`).  The group `ℤˣ` acting by signs on the modules of
  the non-empty manifolds and trivially on the module of the empty manifold is no global symmetry
  of this theory either (`not_exists_globalSymmetry_sign`).
-/

namespace BordismB.GlobalSymmetrySanity

open CategoryTheory MonoidalCategory ClosedOrientedManifold TQFT Functor.LaxMonoidal ComplementaryLemmas
open scoped TensorProduct

universe u

variable {m : ℕ} {k : Type u} [CommRing k]

/-! ### Examples -/

/-- Every group is a global symmetry group of every theory through the trivial actions. -/
noncomputable def trivialSymmetry (G : Type*) [Group G] (Z : TQFT m (ModuleCat.{u} k)) :
    GlobalSymmetry G Z where
  action _ := 1
  map_action _ _ _ := rfl
  action_tensor _ _ _ _ _ := rfl

/-- The symmetric group of the colours is a global symmetry group of the colouring theory: it
acts by renaming the colours. -/
noncomputable def renameSymmetry (k : Type u) [CommRing k] (κ : Type) [Finite κ] (m : ℕ) :
    GlobalSymmetry (Equiv.Perm κ) (colouringTQFT k κ m) where
  action S := Colouring.renameAction k κ m S
  map_action W σ v := Colouring.map_renameAction W σ v
  action_tensor _ _ _ _ _ := rfl

/-- The renaming symmetry on values: `(σ · f) c = f (σ⁻¹ ∘ c)`. -/
theorem renameSymmetry_action_apply {κ : Type} [Finite κ] (S : ClosedOrientedManifold m)
    (σ : Equiv.Perm κ) (f : (colouringTQFT k κ m).obj S) (c : LocallyConstant S.carrier κ) :
    ((renameSymmetry k κ m).action S σ f : LocallyConstant S.carrier κ → k) c =
      (f : LocallyConstant S.carrier κ → k) (c.map σ.symm) :=
  rfl

/-- The renaming of three colours is a global symmetry of the colouring theory of circles. -/
theorem exists_globalSymmetry_rename :
    ∃ s : GlobalSymmetry (Equiv.Perm (Fin 3)) (colouringTQFT ℚ (Fin 3) 1),
      ∀ S : ClosedOrientedManifold 1, s.action S = Colouring.renameAction ℚ (Fin 3) 1 S :=
  ⟨renameSymmetry ℚ (Fin 3) 1, fun _ => rfl⟩

/-- The function on the colourings of the circle which is `1` at the constant colouring of colour
`0` and `0` at the other colourings. -/
noncomputable def indicatorZero : (colouringTQFT ℚ (Fin 3) 1).obj circle :=
  open Classical in
  fun c : LocallyConstant circle.carrier (Fin 3) =>
    if c = LocallyConstant.const circle.carrier 0 then 1 else 0

/-- The values of the indicator function at the constant colourings. -/
theorem indicatorZero_const (a : Fin 3) :
    (indicatorZero : LocallyConstant circle.carrier (Fin 3) → ℚ)
      (LocallyConstant.const circle.carrier a) = if a = 0 then 1 else 0 := by
  classical
  have hne : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  unfold indicatorZero
  by_cases ha : a = 0
  · rw [if_pos ha, if_pos (by rw [ha])]
  · rw [if_neg ha, if_neg fun h => ha (Colouring.const_injective circle h)]

/-- The renaming action on the module of the circle is not trivial: the exchange of two colours
moves a function. -/
theorem renameAction_swap_ne :
    Colouring.renameAction ℚ (Fin 3) 1 circle (Equiv.swap 0 1) indicatorZero ≠ indicatorZero := by
  intro h
  have h₁ := congrFun h (LocallyConstant.const circle.carrier 1)
  rw [Colouring.renameAction_apply] at h₁
  have h₂ : (LocallyConstant.const circle.carrier (1 : Fin 3)).map (Equiv.swap (0 : Fin 3) 1).symm =
      LocallyConstant.const circle.carrier 0 :=
    LocallyConstant.ext fun _ => (by decide : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0)
  rw [h₂, indicatorZero_const, indicatorZero_const, if_pos rfl, if_neg (by decide)] at h₁
  exact one_ne_zero h₁

/-- On the module of the circle an element of the symmetric group of the colours and its inverse
act differently: the law of a global symmetry distinguishes `g` from `g⁻¹`. -/
theorem renameAction_ne_inv :
    Colouring.renameAction ℚ (Fin 3) 1 circle (Equiv.swap 0 1 * Equiv.swap 1 2) indicatorZero ≠
      Colouring.renameAction ℚ (Fin 3) 1 circle (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹
        indicatorZero := by
  intro h
  have h₁ := congrFun h (LocallyConstant.const circle.carrier 1)
  rw [Colouring.renameAction_apply, Colouring.renameAction_apply] at h₁
  have h₂ : (LocallyConstant.const circle.carrier (1 : Fin 3)).map
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm =
      LocallyConstant.const circle.carrier 0 :=
    LocallyConstant.ext fun _ =>
      (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm (1 : Fin 3) = (0 : Fin 3))
  have h₃ : (LocallyConstant.const circle.carrier (1 : Fin 3)).map
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹.symm =
      LocallyConstant.const circle.carrier 2 :=
    LocallyConstant.ext fun _ =>
      (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹.symm (1 : Fin 3) = (2 : Fin 3))
  rw [h₂, h₃, indicatorZero_const, indicatorZero_const, if_pos rfl, if_neg (by decide)] at h₁
  exact one_ne_zero h₁

/-! ### Properties -/

section Properties

variable {G : Type*} [Group G] {Z : TQFT m (ModuleCat.{u} k)}

/-- The unit of the group acts as the identity. -/
theorem action_one (s : GlobalSymmetry G Z) (S : ClosedOrientedManifold m) :
    s.action S 1 = 1 :=
  map_one _

/-- A product of two elements of the group acts as the composite of their actions. -/
theorem action_mul (s : GlobalSymmetry G Z) (S : ClosedOrientedManifold m) (g h : G)
    (v : Z.obj S) : s.action S (g * h) v = s.action S g (s.action S h v) := by
  rw [map_mul]
  rfl

/-- The inverse of an element of the group acts as the inverse. -/
theorem action_inv_action (s : GlobalSymmetry G Z) (S : ClosedOrientedManifold m) (g : G)
    (v : Z.obj S) : s.action S g⁻¹ (s.action S g v) = v := by
  rw [← action_mul, inv_mul_cancel, action_one]
  rfl

/-- The maps of bordisms send invariant vectors to invariant vectors. -/
theorem map_invariant (s : GlobalSymmetry G Z) {S T : ClosedOrientedManifold m} (W : S ⟶ T)
    {v : Z.obj S} (hv : ∀ g : G, s.action S g v = v) (g : G) :
    s.action T g ((Z.map W).hom v) = (Z.map W).hom v := by
  rw [← s.map_action, hv]

/-- In a theory the vacuum vector is a unit on the left: for `v` in the module of `S`, the vector
`1 ⊗ v` in the module of `∅ ⊔ S` is sent to `v` by the diffeomorphism from `∅ ⊔ S` to `S`. -/
theorem map_leftUnitor_apply (Z : TQFT m (ModuleCat.{u} k)) (S : ClosedOrientedManifold m)
    (v : Z.obj S) :
    (Z.map (λ_ S).hom).hom ((μ Z.toFunctor (𝟙_ _) S).hom ((ε Z.toFunctor).hom (1 : k) ⊗ₜ[k] v)) =
      v := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (left_unitality Z.toFunctor S))
    ((1 : k) ⊗ₜ[k] v)
  exact h.symm.trans (one_smul k v)

/-- In a theory the vacuum vector is a unit on the right. -/
theorem map_rightUnitor_apply (Z : TQFT m (ModuleCat.{u} k)) (S : ClosedOrientedManifold m)
    (v : Z.obj S) :
    (Z.map (ρ_ S).hom).hom ((μ Z.toFunctor S (𝟙_ _)).hom (v ⊗ₜ[k] (ε Z.toFunctor).hom (1 : k))) =
      v := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (right_unitality Z.toFunctor S))
    (v ⊗ₜ[k] (1 : k))
  exact h.symm.trans (one_smul k v)

/-- A global symmetry group fixes the vacuum vector, the image of the scalar `1` in the module of
the empty manifold. -/
theorem action_vacuum (s : GlobalSymmetry G Z) (g : G) :
    s.action (𝟙_ (ClosedOrientedManifold m)) g ((ε Z.toFunctor).hom (1 : k)) =
      (ε Z.toFunctor).hom (1 : k) := by
  set e : Z.obj (𝟙_ (ClosedOrientedManifold m)) := (ε Z.toFunctor).hom (1 : k)
  -- `g · e` is a unit on the left for the vector `e`, which is `g · (g⁻¹ · e)`
  have h := s.map_action (λ_ (𝟙_ (ClosedOrientedManifold m))).hom g
    ((μ Z.toFunctor (𝟙_ _) (𝟙_ _)).hom (e ⊗ₜ[k] s.action _ g⁻¹ e))
  rw [s.action_tensor, ← action_mul, mul_inv_cancel, action_one, map_leftUnitor_apply,
    ← action_mul, mul_inv_cancel, action_one, unitors_equal] at h
  exact (map_rightUnitor_apply Z _ _).symm.trans h

/-- A global symmetry by `G` restricts along a homomorphism of groups to `G`. -/
noncomputable def comap {H : Type*} [Group H] (φ : H →* G) (s : GlobalSymmetry G Z) :
    GlobalSymmetry H Z where
  action S := (s.action S).comp φ
  map_action W h v := s.map_action W (φ h) v
  action_tensor S T h v w := s.action_tensor S T (φ h) v w

/-- The endomorphism of the theory by which an element of a global symmetry group acts, a monoidal
natural transformation. -/
noncomputable def actionHom (s : GlobalSymmetry G Z) (g : G) : Z ⟶ Z :=
  InducedCategory.homMk (LaxMonoidalFunctor.Hom.mk
    { app := fun S => ModuleCat.ofHom (s.action S g)
      naturality := fun _ _ W =>
        ModuleCat.hom_ext (LinearMap.ext fun v => (s.map_action W g v).symm) }
    { unit := ModuleCat.hom_ext (LinearMap.ext_ring (action_vacuum s g))
      tensor := fun S T =>
        ModuleCat.hom_ext (TensorProduct.ext' fun v w => s.action_tensor S T g v w) })

/-- The linear maps of the endomorphism by which an element of the group acts. -/
theorem actionHom_app (s : GlobalSymmetry G Z) (g : G) (S : ClosedOrientedManifold m) :
    (actionHom s g).hom.hom.app S = ModuleCat.ofHom (s.action S g) :=
  rfl

/-- Two endomorphisms of a theory with the same linear maps are equal. -/
theorem hom_ext_app {f f' : Z ⟶ Z}
    (h : ∀ S, f.hom.hom.app S = f'.hom.hom.app S) : f = f' :=
  InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h)))

/-- **Symmetries are automorphisms.**  The global symmetries of a theory by a group `G` are the
homomorphisms from `G` to the group of automorphisms of the theory in the category of topological
field theories, whose morphisms are the monoidal natural transformations. -/
noncomputable def globalSymmetryEquiv : GlobalSymmetry G Z ≃ (G →* Aut Z) where
  toFun s :=
    { toFun := fun g =>
        { hom := actionHom s g
          inv := actionHom s g⁻¹
          hom_inv_id := hom_ext_app fun S =>
            ModuleCat.hom_ext (LinearMap.ext fun v => action_inv_action s S g v)
          inv_hom_id := hom_ext_app fun S => ModuleCat.hom_ext (LinearMap.ext fun v => by
            have h := action_inv_action s S g⁻¹ v
            rw [inv_inv] at h
            exact h) }
      map_one' := Aut.ext (hom_ext_app fun S => ModuleCat.hom_ext (action_one s S))
      map_mul' := fun g h => Aut.ext (hom_ext_app fun S =>
        ModuleCat.hom_ext (LinearMap.ext fun v => action_mul s S g h v)) }
  invFun φ :=
    { action := fun S =>
        { toFun := fun g => ((φ g).hom.hom.hom.app S).hom
          map_one' := by rw [map_one]; rfl
          map_mul' := fun g h => by rw [map_mul]; rfl }
      map_action := fun W g v => LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((φ g).hom.hom.hom.naturality W).symm) v
      action_tensor := fun S T g v w => LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((φ g).hom.hom.isMonoidal.tensor S T)) (v ⊗ₜ[k] w) }
  left_inv _ := rfl
  right_inv _ := MonoidHom.ext fun _ => Aut.ext (hom_ext_app fun _ => rfl)

end Properties

/-- In a global symmetry of the colouring theory the unit acts as the identity. -/
theorem action_one_colouring (s : GlobalSymmetry ℤˣ (colouringTQFT ℚ (Fin 2) 1))
    (S : ClosedOrientedManifold 1) : s.action S 1 = 1 :=
  action_one s S

/-! ### What fails -/

/-- If an element of a global symmetry group multiplies the modules of all manifolds by one number,
then this number is `1`. -/
theorem eq_one_of_action_eq_smul {G : Type*} [Group G] {Z : TQFT m (ModuleCat.{u} k)}
    (s : GlobalSymmetry G Z) (g : G) (c : k)
    (h : ∀ (S : ClosedOrientedManifold m) (v : Z.obj S), s.action S g v = c • v) : c = 1 := by
  have h₁ := action_vacuum s g
  rw [h, ← map_smul] at h₁
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsIso.hom_inv_id (ε Z.toFunctor)))
  have h₃ := (h₂ (c • (1 : k))).symm.trans
    ((congrArg (inv (ε Z.toFunctor)).hom h₁).trans (h₂ (1 : k)))
  exact (mul_one c).symm.trans h₃

/-- Multiplication by the powers of one number commutes with the maps of all bordisms, in every
theory. -/
theorem map_scalarAction (Z : TQFT m (ModuleCat.{u} k)) (c : kˣ) {S T : ClosedOrientedManifold m}
    (W : S ⟶ T) (n : Multiplicative ℤ) (v : Z.obj S) :
    (Z.map W).hom (scalarAction c (Z.obj S) n v) =
      scalarAction c (Z.obj T) n ((Z.map W).hom v) :=
  apply_scalarAction c (Z.map W).hom n v

/-- Multiplication of the modules of all manifolds by `-1` is not a global symmetry, although it
commutes with the maps of all bordisms: it moves the vacuum vector. -/
theorem not_exists_globalSymmetry_scalar :
    ¬ ∃ s : GlobalSymmetry (Multiplicative ℤ) (colouringTQFT ℚ (Fin 2) 1),
      ∀ S : ClosedOrientedManifold 1,
        s.action S = scalarAction (-1) ((colouringTQFT ℚ (Fin 2) 1).obj S) := by
  rintro ⟨s, hs⟩
  have h := eq_one_of_action_eq_smul s (Multiplicative.ofAdd 1) (-1 : ℚ) fun S v => by
    rw [hs, scalarAction_ofAdd_one, Units.val_neg, Units.val_one]
  norm_num at h

/-- Multiplication of the module of `S` by the number of colourings of `S` is not a global symmetry
of the colouring theory of circles, although it respects disjoint unions: the empty manifold has
one colouring and the circle has two, and the map of the disc, which is not zero, goes from the
module of the first to that of the second. -/
theorem not_exists_globalSymmetry_colouringNumber :
    ¬ ∃ s : GlobalSymmetry (Multiplicative ℤ) (colouringTQFT ℚ (Fin 2) 1),
      ∀ S : ClosedOrientedManifold 1,
        s.action S = scalarAction (colouringNumber S) ((colouringTQFT ℚ (Fin 2) 1).obj S) := by
  rintro ⟨s, hs⟩
  have hc := connectedSpace_disc
  have hcircle : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  let one : (colouringTQFT ℚ (Fin 2) 1).obj (empty 1) := fun _ => 1
  have key := s.map_action (Hom.mk disc : empty 1 ⟶ circle) (Multiplicative.ofAdd 1) one
  rw [hs, hs, scalarAction_ofAdd_one, scalarAction_ofAdd_one, colouringNumber_empty,
    colouringNumber_of_connectedSpace, Units.val_one, one_smul] at key
  have h₁ := congrFun key (LocallyConstant.const circle.carrier (0 : Fin 2))
  have h₂ : (((colouringTQFT ℚ (Fin 2) 1).map (Hom.mk disc : empty 1 ⟶ circle)).hom one :
      LocallyConstant circle.carrier (Fin 2) → ℚ) (LocallyConstant.const circle.carrier 0) = 1 :=
    Colouring.colourMap_apply_const disc (fun _ => 1) 0
  change _ = (2 : ℚ) * _ at h₁
  rw [h₂] at h₁
  norm_num at h₁

/-- The sign action of `ℤˣ` is not a global symmetry of the colouring theory of circles: the
element `-1` fixes the module of the empty manifold and acts as `-1` on the module of the circle,
and the map of the disc, which is not zero, goes from the first to the second. -/
theorem not_exists_globalSymmetry_sign :
    ¬ ∃ s : GlobalSymmetry ℤˣ (colouringTQFT ℚ (Fin 2) 1),
      ∀ S : ClosedOrientedManifold 1, s.action S = Colouring.signAction ℚ (Fin 2) 1 S := by
  rintro ⟨s, hs⟩
  have hc := connectedSpace_disc
  have hne : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  let one : (colouringTQFT ℚ (Fin 2) 1).obj (empty 1) := fun _ => 1
  have key := s.map_action (Hom.mk disc : empty 1 ⟶ circle) (-1) one
  rw [hs, hs, Colouring.signAction_empty, Colouring.signAction_of_nonempty] at key
  have h₁ := congrFun key (LocallyConstant.const circle.carrier (0 : Fin 2))
  have h₂ : (((colouringTQFT ℚ (Fin 2) 1).map (Hom.mk disc : empty 1 ⟶ circle)).hom one :
      LocallyConstant circle.carrier (Fin 2) → ℚ) (LocallyConstant.const circle.carrier 0) = 1 :=
    Colouring.colourMap_apply_const disc (fun _ => 1) 0
  change _ = ((((-1 : ℤˣ) : ℤ) : ℚ)) * _ at h₁
  rw [h₂] at h₁
  norm_num at h₁

end BordismB.GlobalSymmetrySanity
