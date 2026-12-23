import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor Limits

namespace DerivedSumOnNatWidening

section Kan

variable {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} H] {i : D ⥤ C} {L : C ⥤ D} (adj : i ⊣ L) (F : C ⥤ H)

/-- The counit `L ⋙ (i ⋙ F) ⟶ F` of the right Kan extension along a right adjoint: `F` applied
to the counit of the adjunction. -/
def kanCounit : L ⋙ (i ⋙ F) ⟶ F := whiskerRight adj.counit F

/-- The lift into `i ⋙ F` of a right extension `β : L ⋙ G ⟶ F`: `G.map η ≫ β_i`. -/
def kanLift {G : D ⥤ H} (β : L ⋙ G ⟶ F) : G ⟶ i ⋙ F where
  app Y := G.map (adj.unit.app Y) ≫ β.app (i.obj Y)
  naturality Y Y' f := by
    have h := β.naturality (i.map f)
    dsimp at h ⊢
    rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp]
    congr 2
    exact adj.unit.naturality f

/-- The lift factors `β` through the counit. -/
theorem kanLift_fac {G : D ⥤ H} (β : L ⋙ G ⟶ F) :
    whiskerLeft L (kanLift adj F β) ≫ kanCounit adj F = β := by
  ext X
  have h := β.naturality (adj.counit.app X)
  dsimp [kanLift, kanCounit] at h ⊢
  rw [Category.assoc, ← h, ← Category.assoc, ← G.map_comp, Adjunction.right_triangle_components,
    G.map_id, Category.id_comp]

/-- Any map into `i ⋙ F` that factors `β` through the counit is the lift. -/
theorem kanLift_unique {G : D ⥤ H} (β : L ⋙ G ⟶ F) (δ : G ⟶ i ⋙ F)
    (hδ : whiskerLeft L δ ≫ kanCounit adj F = β) : δ = kanLift adj F β := by
  ext Y
  have h := congrArg (fun τ => τ.app (i.obj Y)) hδ
  have n := δ.naturality (adj.unit.app Y)
  dsimp [kanLift, kanCounit] at h n ⊢
  rw [← h, ← Category.assoc, n, Category.assoc, ← F.map_comp,
    Adjunction.left_triangle_components, F.map_id, Category.comp_id]

/-- Along a right adjoint `L` with left adjoint `i`, `i ⋙ F` with counit `F ∘ ε` is a right Kan
extension of `F`. -/
theorem isRightKanExtension_of_adjunction : (i ⋙ F).IsRightKanExtension (kanCounit adj F) :=
  ⟨⟨IsTerminal.ofUniqueHom
    (fun E => CostructuredArrow.homMk (kanLift adj F E.hom) (kanLift_fac adj F E.hom))
    (fun E m => CostructuredArrow.hom_ext _ _
      (kanLift_unique adj F E.hom m.left (CostructuredArrow.w m)))⟩⟩

end Kan

section Sum

/-- `n ↦ 2n` and `c ↦ c / 2` form a Galois connection on `ℕ`: `2n ≤ c ↔ n ≤ c / 2`. -/
theorem double_half_gc : GaloisConnection (fun n : ℕ => 2 * n) (fun c : ℕ => c / 2) :=
  fun n c => by
    show 2 * n ≤ c ↔ n ≤ c / 2
    omega

/-- The inclusion of the ⸢cofibrant⸣ (even) numbers, `n ↦ 2n`, as a functor of posets. -/
def double : ℕ ⥤ ℕ := double_half_gc.monotone_l.functor

/-- The class of a number, `c ↦ c / 2`, as a functor of posets. -/
def half : ℕ ⥤ ℕ := double_half_gc.monotone_u.functor

/-- `double ⊣ half`. -/
def doubleHalfAdj : double ⊣ half := double_half_gc.adjunction

/-- `double` is full: `2n ≤ 2n'` gives `n ≤ n'`. -/
theorem double_full : double.Full :=
  ⟨fun {n n'} f => ⟨homOfLE (by have := leOfHom f; change 2 * n ≤ 2 * n' at this; omega),
    Subsingleton.elim _ _⟩⟩

/-- `double` is faithful (the poset `ℕ` is thin). -/
theorem double_faithful : double.Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

/-- The weak equivalences: the maps `c ≤ c'` with `c / 2 = c' / 2`, those inverted by `half`. -/
abbrev halfW : MorphismProperty ℕ := (MorphismProperty.isomorphisms ℕ).inverseImage half

/-- `half` is the localization of `ℕ` at `halfW`. -/
theorem half_isLocalization : half.IsLocalization halfW := by
  have := double_full
  have := double_faithful
  exact doubleHalfAdj.isLocalization'

/-- Addition on the poset `ℕ`, as a functor of two variables. -/
def addFunctor : ℕ ⥤ ℕ ⥤ ℕ where
  obj a :=
    { obj := fun b => a + b
      map := fun f => homOfLE (Nat.add_le_add_left (leOfHom f) a) }
  map f := { app := fun b => homOfLE (Nat.add_le_add_right (leOfHom f) b) }

/-- `double × double ⊣ half × half`. -/
def doubleHalfAdjProd : double.prod double ⊣ half.prod half :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => (doubleHalfAdj.homEquiv _ _ f.1, doubleHalfAdj.homEquiv _ _ f.2)
          invFun := fun g =>
            ((doubleHalfAdj.homEquiv _ _).symm g.1, (doubleHalfAdj.homEquiv _ _).symm g.2)
          left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
      homEquiv_naturality_left_symm := fun _ _ =>
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ =>
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }

end Sum

section Witness

open HomotopicalAlgebra

attribute [local instance] half_isLocalization

/-- The instance: the left derived functor of addition on the poset `ℕ`, localized by
`c ↦ c / 2`, is a derived smash product: functor `(m, n) ↦ (2m + 2n) / 2`, counit
`(2 (c / 2) + 2 (c' / 2)) / 2 ≤ (c + c') / 2`, and the derived-functor clause proved as a right
Kan extension along the localization. Not degenerate: addition does not invert the weak
equivalences (`addFunctor_not_inverts`) and the counit is not invertible
(`evenDerivedSum_counit_not_isIso`). -/
noncomputable def evenDerivedSum : DerivedSmashProduct half halfW addFunctor where
  functor := double.prod double ⋙ Functor.uncurry.obj addFunctor ⋙ half
  counit := kanCounit doubleHalfAdjProd (Functor.uncurry.obj addFunctor ⋙ half)
  isLeftDerivedFunctor := (Functor.isLeftDerivedFunctor_iff_isRightKanExtension _ _
    (halfW.prod halfW)).mpr (isRightKanExtension_of_adjunction doubleHalfAdjProd _)

/-- The instance's value: on the homotopy category `ℕ` (classes `c / 2`), the derived sum is the
sum of classes, `(m, n) ↦ m + n`. -/
theorem evenDerivedSum_functor_obj (m n : ℕ) : evenDerivedSum.functor.obj (m, n) = m + n := by
  show (2 * m + 2 * n) / 2 = m + n
  omega

/-- The instance is a derived functor in earnest: its counit at `(1, 1)` (that is,
`0 ≤ 1`) is not invertible. -/
theorem evenDerivedSum_counit_not_isIso : ¬ IsIso (evenDerivedSum.counit.app (1, 1)) := by
  intro h
  have := leOfHom (inv (evenDerivedSum.counit.app (1, 1)))
  change (1 + 1) / 2 ≤ (2 * (1 / 2) + 2 * (1 / 2)) / 2 at this
  omega

/-- Addition does not invert `halfW × halfW`: `(0, 0) ≤ (1, 1)` is a weak equivalence, but
`0 + 0` and `1 + 1` have different classes. -/
theorem addFunctor_not_inverts :
    ¬ (halfW.prod halfW).IsInvertedBy (Functor.uncurry.obj addFunctor ⋙ half) := by
  intro h
  have hw : halfW.prod halfW ((homOfLE (Nat.zero_le 1), homOfLE (Nat.zero_le 1)) :
      ((0 : ℕ), (0 : ℕ)) ⟶ ((1 : ℕ), (1 : ℕ))) :=
    ⟨⟨⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
      ⟨⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  have := h _ hw
  have := leOfHom (inv ((Functor.uncurry.obj addFunctor ⋙ half).map
    ((homOfLE (Nat.zero_le 1), homOfLE (Nat.zero_le 1)) :
      ((0 : ℕ), (0 : ℕ)) ⟶ ((1 : ℕ), (1 : ℕ)))))
  change (1 + 1) / 2 ≤ (0 + 0) / 2 at this
  omega

/-- The source's assumption fails: the poset `ℕ` (here both the category `C` of the smash product
and its localization `D`) has no zero object: a zero object `z` would have maps `1 ⟶ z` and
`z ⟶ 0`, that is `1 ≤ z ≤ 0`. The source's orthogonal spectra and their homotopy category have
one (the trivial spectrum). -/
theorem nat_not_hasZeroObject : ¬ HasZeroObject ℕ := by
  rintro ⟨⟨z, hz⟩⟩
  have h1 := leOfHom (hz.from_ (1 : ℕ))
  have h0 := leOfHom (hz.to_ (0 : ℕ))
  omega

end Witness

end DerivedSumOnNatWidening
