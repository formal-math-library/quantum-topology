import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.GradedFold

/-!
# Graded lines with folds as a semistrict monoidal pivotal 2-category

The strict 2-category `GradedFold.Ob` has the elements of `ℤ/4` as objects, the elements of
`ℤ/4` as 1-morphisms between objects of the same parity, and scalars of `𝔽₅` as 2-morphisms.
This file makes it a semistrict monoidal 2-category with a pivotal structure: the tensor
product adds objects and keeps 1-morphisms and 2-morphisms, the interchange 2-isomorphisms are
`1`, the chosen adjoint of a 1-morphism `g` is `-g` with unit `χ(g)` and counit `χ(g)⁻¹` for
the character `χ(g) = 2 ^ g`, every object is its own dual, the folds of the object `x` are the
1-morphisms `-x` and `x`, and the cusps are `1`. The folds of the odd objects are not
identities, and the right-over twist of a 1-morphism `f : a ⟶ x` is the scalar
`χ(-f) χ(a - f - x)`.

## Main definitions

* `CategoryTheory.Bicategory.GradedFold.semistrict`: the semistrict monoidal structure;
* `CategoryTheory.Bicategory.GradedFold.semistrictPlanar`: its monoidal planar pivotal
  structure;
* `CategoryTheory.Bicategory.GradedFold.semistrictPivotal`: its pivotal structure;
* `CategoryTheory.Bicategory.GradedFold.val_piv_rightTrace`, `val_piv_leftTrace`: the planar
  traces of a 2-endomorphism of a 1-morphism `g` multiply its scalar by `χ(g)²`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.GradedFold

open DRCopairingExample SemistrictMonoidal

/-- Functors into categories of 1-morphisms between equal objects, with the same elements of
`ℤ/4` on objects and the same scalars on morphisms, are equal. -/
theorem functor_heq {C : Type*} [Category C] {x y x' y' : Ob} (hx : x = x') (hy : y = y')
    (F : C ⥤ (x ⟶ y)) (G : C ⥤ (x' ⟶ y'))
    (hobj : ∀ c : C, Hom₁.c (F.obj c) = Hom₁.c (G.obj c))
    (hmap : ∀ {c c' : C} (α : c ⟶ c'), Cell2.val (F.map α) = Cell2.val (G.map α)) :
    HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun c => Hom₁.ext (hobj c))
    (fun c c' α => Cell2.ext (by
      rw [val_comp, val_comp, val_eqToHom, val_eqToHom, hmap α, one_mul, mul_one])))

/-- 2-morphisms with the same scalar, between 1-morphisms with the same elements of `ℤ/4`
between equal objects, are equal. -/
theorem heq_of_val_eq {x y x' y' : Ob} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : Hom₁.c f = Hom₁.c f') (hg : Hom₁.c g = Hom₁.c g') {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : Cell2.val η = Cell2.val θ) : HEq η θ := by
  subst hx hy
  obtain rfl : f = f' := Hom₁.ext hf
  obtain rfl : g = g' := Hom₁.ext hg
  exact heq_of_eq (Cell2.ext h)

/-- The left tensor product by an object `A`: it keeps the element of `ℤ/4` of a 1-morphism and
the scalar of a 2-morphism. -/
def tensorL (A : Ob) {X Y : Ob} :
    (X ⟶ Y) ⥤ ((⟨A.pt + X.pt⟩ : Ob) ⟶ (⟨A.pt + Y.pt⟩ : Ob)) where
  obj f := ⟨f.c, by rw [map_add, map_add, f.par]⟩
  map η := η
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The right tensor product by an object `A`: it keeps the element of `ℤ/4` of a 1-morphism
and the scalar of a 2-morphism. -/
def tensorR (A : Ob) {X Y : Ob} :
    (X ⟶ Y) ⥤ ((⟨X.pt + A.pt⟩ : Ob) ⟶ (⟨Y.pt + A.pt⟩ : Ob)) where
  obj f := ⟨f.c, by rw [map_add, map_add, f.par]⟩
  map η := η
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The semistrict monoidal structure on the 2-category of graded lines with folds: the tensor
product of objects is the sum of `ℤ/4`, the left and right tensor products by an object keep
1-morphisms and 2-morphisms, and the interchange 2-isomorphisms are `1`. -/
def semistrict : SemistrictMonoidal Ob where
  tensorObj A X := ⟨A.pt + X.pt⟩
  tensorUnit := ⟨0⟩
  tensorLeft A _ _ := tensorL A
  tensorRight A _ _ := tensorR A
  tensorLeft_id _ _ := Hom₁.ext rfl
  tensorLeft_comp _ _ _ _ _ _ := Hom₁.ext rfl
  tensorLeft_whiskerLeft _ _ _ _ _ _ _ β := Cell2.ext (by
    rw [val_comp, val_comp, val_eqToHom, val_eqToHom]
    exact eq_one_mul_mul_one (Cell2.val β))
  tensorLeft_whiskerRight _ _ _ _ _ _ α _ := Cell2.ext (by
    rw [val_comp, val_comp, val_eqToHom, val_eqToHom]
    exact eq_one_mul_mul_one (Cell2.val α))
  tensorRight_id _ _ := Hom₁.ext rfl
  tensorRight_comp _ _ _ _ _ _ := Hom₁.ext rfl
  tensorRight_whiskerLeft _ _ _ _ _ _ _ β := Cell2.ext (by
    rw [val_comp, val_comp, val_eqToHom, val_eqToHom]
    exact eq_one_mul_mul_one (Cell2.val β))
  tensorRight_whiskerRight _ _ _ _ _ _ α _ := Cell2.ext (by
    rw [val_comp, val_comp, val_eqToHom, val_eqToHom]
    exact eq_one_mul_mul_one (Cell2.val α))
  tensorObj_unit_left _ := Ob.ext (zero_add _)
  tensorObj_unit_right _ := Ob.ext (add_zero _)
  tensorObj_assoc _ _ _ := Ob.ext (add_assoc _ _ _)
  tensorLeft_unit _ _ := functor_heq (Ob.ext (zero_add _)) (Ob.ext (zero_add _)) _ _
    (fun _ => rfl) (fun _ => rfl)
  tensorRight_unit _ _ := functor_heq (Ob.ext (add_zero _)) (Ob.ext (add_zero _)) _ _
    (fun _ => rfl) (fun _ => rfl)
  tensorLeft_tensorLeft _ _ _ _ := functor_heq (Ob.ext (add_assoc _ _ _).symm)
    (Ob.ext (add_assoc _ _ _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  tensorRight_tensorRight _ _ _ _ := functor_heq (Ob.ext (add_assoc _ _ _))
    (Ob.ext (add_assoc _ _ _)) _ _ (fun _ => rfl) (fun _ => rfl)
  tensorLeft_tensorRight _ _ _ _ := functor_heq (Ob.ext (add_assoc _ _ _).symm)
    (Ob.ext (add_assoc _ _ _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  interchange f g := oneIso₁ (add_comm g.c f.c)
  interchange_id_left _ _ _ _ := Cell2.ext (by rw [val_eqToHom]; rfl)
  interchange_id_right _ _ := Cell2.ext (by rw [val_eqToHom]; rfl)
  interchange_comp_left _ _ _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, val_whiskerLeft, val_whiskerRight, val_associator_hom,
      val_associator_inv, mul_one]
    exact (by decide : (1 : ZMod 5) = 1 * (1 * (1 * (1 * 1)))))
  interchange_comp_right _ _ _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, val_whiskerLeft, val_whiskerRight, val_associator_hom,
      val_associator_inv, mul_one]
    exact (by decide : (1 : ZMod 5) = 1 * (1 * (1 * (1 * 1)))))
  interchange_naturality_left := by
    intro _ _ _ _ _ _ α _
    refine Cell2.ext ?_
    rw [val_comp, val_comp, val_whiskerLeft, val_whiskerRight]
    exact (mul_one (Cell2.val α)).trans (one_mul (Cell2.val α)).symm
  interchange_naturality_right := by
    intro _ _ _ _ _ _ _ β
    refine Cell2.ext ?_
    rw [val_comp, val_comp, val_whiskerLeft, val_whiskerRight]
    exact (mul_one (Cell2.val β)).trans (one_mul (Cell2.val β)).symm
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_val_eq (Ob.ext (add_assoc _ _ _))
    (Ob.ext (add_assoc _ _ _)) rfl rfl rfl
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_val_eq (Ob.ext (add_assoc _ _ _))
    (Ob.ext (add_assoc _ _ _)) rfl rfl rfl
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_val_eq (Ob.ext (add_assoc _ _ _).symm)
    (Ob.ext (add_assoc _ _ _).symm) rfl rfl rfl

/-- The left tensor product by an object keeps the element of `ℤ/4` of a 1-morphism. -/
theorem c_tensorLeft_obj (A : Ob) {X Y : Ob} (f : X ⟶ Y) :
    Hom₁.c ((semistrict.tensorLeft A).obj f) = Hom₁.c f :=
  rfl

/-- The right tensor product by an object keeps the element of `ℤ/4` of a 1-morphism. -/
theorem c_tensorRight_obj (A : Ob) {X Y : Ob} (f : X ⟶ Y) :
    Hom₁.c ((semistrict.tensorRight A).obj f) = Hom₁.c f :=
  rfl

/-- The left tensor product by an object keeps the scalar of a 2-morphism. -/
theorem val_tensorLeft_map (A : Ob) {X Y : Ob} {f g : X ⟶ Y} (η : f ⟶ g) :
    Cell2.val ((semistrict.tensorLeft A).map η) = Cell2.val η :=
  rfl

/-- The right tensor product by an object keeps the scalar of a 2-morphism. -/
theorem val_tensorRight_map (A : Ob) {X Y : Ob} {f g : X ⟶ Y} (η : f ⟶ g) :
    Cell2.val ((semistrict.tensorRight A).map η) = Cell2.val η :=
  rfl

/-- The interchange 2-isomorphisms have the scalar `1`. -/
theorem val_interchange_hom {A A' X X' : Ob} (f : A ⟶ A') (g : X ⟶ X') :
    Cell2.val (semistrict.interchange f g).hom = 1 :=
  rfl

/-- The inverses of the interchange 2-isomorphisms have the scalar `1`. -/
theorem val_interchange_inv {A A' X X' : Ob} (f : A ⟶ A') (g : X ⟶ X') :
    Cell2.val (semistrict.interchange f g).inv = 1 :=
  rfl

/-- The monoidal planar pivotal structure on `semistrict`: the chosen adjunctions are those of
`GradedFold.piv`, with `g* = -g`, `η_g = χ(g)` and `ε_g = χ(g)⁻¹`. -/
def semistrictPlanar : semistrict.PlanarPivotal where
  toPlanarPivotal := piv
  dual_tensorLeft _ _ _ _ := Hom₁.ext rfl
  dual_tensorRight _ _ _ _ := Hom₁.ext rfl
  unit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_comp, val_comp, val_eqToHom, val_eqToHom, val_eqToHom]
    exact (mul_one _).trans (eq_one_mul_mul_one _))
  counit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_comp, val_comp, val_eqToHom, val_eqToHom, val_eqToHom]
    exact (one_mul _).trans (eq_one_mul_mul_one _))
  unit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_comp, val_comp, val_eqToHom, val_eqToHom, val_eqToHom]
    exact (mul_one _).trans (eq_one_mul_mul_one _))
  counit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_comp, val_comp, val_eqToHom, val_eqToHom, val_eqToHom]
    exact (one_mul _).trans (eq_one_mul_mul_one _))

/-- The fold `i_A` from the unit object to `A ⊠ A`: the 1-morphism `-A`. -/
def coevS (A : Ob) : semistrict.tensorUnit ⟶ semistrict.tensorObj A A :=
  ⟨-A.pt, (parity_add_self A.pt).symm⟩

/-- The fold `e_A` from `A ⊠ A` to the unit object: the 1-morphism `A`. -/
def evS (A : Ob) : semistrict.tensorObj A A ⟶ semistrict.tensorUnit :=
  ⟨A.pt, parity_add_self A.pt⟩

/-- The snake composite of the folds of `x` is the 1-morphism `0`. -/
theorem c_snake : ∀ x : ZMod 4,
    Hom₁.c (snake semistrict (fun A => A) coevS evS ⟨x⟩) = Hom₁.c (𝟙 (⟨x⟩ : Ob)) := by
  decide

/-- The dual snake composite of the folds of `x` is the 1-morphism `0`. -/
theorem c_dualSnake : ∀ x : ZMod 4,
    Hom₁.c (𝟙 (⟨x⟩ : Ob)) = Hom₁.c (dualSnake semistrict (fun A => A) coevS evS ⟨x⟩) := by
  decide

/-- Equality of 2-morphisms is decidable. -/
instance {a b : Ob} (f g : a ⟶ b) : DecidableEq (f ⟶ g) := fun η θ =>
  decidable_of_iff (Cell2.val η = Cell2.val θ) Cell2.ext_iff.symm

/-- The left mate and the right mate of a 1-morphism are the same element of `ℤ/4`. -/
theorem c_leftMate : ∀ (x y : ZMod 4) (f : (⟨x⟩ : Ob) ⟶ ⟨y⟩),
    Hom₁.c (leftMate semistrict (fun A => A) coevS evS (fun _ => rfl) f) =
      Hom₁.c (rightMate semistrict (fun A => A) coevS evS f) := by
  decide

/-- The right-over twist of a 1-morphism `f : a ⟶ x`: the scalar `χ(-f) χ(a - f - x)`. -/
def twistS {A X : Ob} (f : A ⟶ X) :
    leftMate semistrict (fun A => A) coevS evS (fun _ => rfl) f ⟶
      rightMate semistrict (fun A => A) coevS evS f :=
  Cell2.mk (chi (-f.c) * chi ((show Cell1 from A.pt) - f.c - (show Cell1 from X.pt)))
    (fun h => absurd (c_leftMate A.pt X.pt f) h)

set_option maxRecDepth 100000 in
-- the kernel evaluates the composite of the six 2-morphisms for every 1-morphism
/-- `twistS f` is the right-over twist of `f`, for the cusps `1`. -/
theorem isRightOverTwist_twistS : ∀ (x y : ZMod 4) (f : (⟨x⟩ : Ob) ⟶ ⟨y⟩),
    IsRightOverTwist semistrict (fun A => A) coevS evS (fun _ => rfl) semistrictPlanar
      (fun A => oneIso₁ (c_snake A.pt)) (fun A => oneIso₁ (c_dualSnake A.pt)) f (twistS f) := by
  unfold IsRightOverTwist
  decide

set_option maxRecDepth 100000 in
-- the kernel evaluates the mate for every 1-morphism
/-- The right-over twist of `f` is the mate of the right-over twist of `f* = -f`. -/
theorem twistS_eq_mate : ∀ (x y : ZMod 4) (f : (⟨x⟩ : Ob) ⟶ ⟨y⟩),
    ∃ (h₁ : _ = _) (h₂ : _ = _), twistS f = eqToHom h₁ ≫
        conjugateEquiv (semistrictPlanar.adj (rightMate semistrict (fun A => A) coevS evS
            (semistrictPlanar.dual f)))
          (semistrictPlanar.adj (leftMate semistrict (fun A => A) coevS evS (fun _ => rfl)
            (semistrictPlanar.dual f))) (twistS (semistrictPlanar.dual f)) ≫ eqToHom h₂ := by
  decide

/-- The pivotal structure on `semistrictPlanar`: every object is its own dual, the folds of
the object `x` are the 1-morphisms `-x` and `x`, and the cusps are `1`. -/
def semistrictPivotal : Pivotal semistrictPlanar where
  dualObj A := A
  coev := coevS
  ev := evS
  cuspC A := oneIso₁ (c_snake A.pt)
  cuspD A := oneIso₁ (c_dualSnake A.pt)
  swallowtail_ev A := by
    rcases A with ⟨x⟩
    fin_cases x <;> exact ⟨rfl, rfl, rfl, rfl, Cell2.ext (by decide)⟩
  swallowtail_coev A := by
    rcases A with ⟨x⟩
    fin_cases x <;> exact ⟨rfl, rfl, rfl, rfl, Cell2.ext (by decide)⟩
  dualObj_unit := rfl
  dualObj_tensorObj _ _ := Ob.ext (add_comm _ _)
  coev_unit := by decide
  ev_unit := by decide
  coev_tensorObj A X := by
    rcases A with ⟨x⟩; rcases X with ⟨y⟩
    revert x y
    decide
  ev_tensorObj A X := by
    rcases A with ⟨x⟩; rcases X with ⟨y⟩
    revert x y
    decide
  cuspC_unit := ⟨by decide, Cell2.ext (by decide)⟩
  cuspD_unit := ⟨by decide, Cell2.ext (by decide)⟩
  cuspC_tensorObj A X := by
    rcases A with ⟨x⟩; rcases X with ⟨y⟩
    fin_cases x <;> fin_cases y <;> exact ⟨rfl, rfl, rfl, Cell2.ext (by decide)⟩
  cuspD_tensorObj A X := by
    rcases A with ⟨x⟩; rcases X with ⟨y⟩
    fin_cases x <;> fin_cases y <;> exact ⟨rfl, rfl, rfl, Cell2.ext (by decide)⟩
  dualObj_dualObj _ := rfl
  dual_ev A := Hom₁.ext (by
    rw [c_comp, c_eqToHom]
    exact (add_zero _).symm)
  mate_cuspD A := by
    rcases A with ⟨x⟩
    fin_cases x <;> exact ⟨rfl, rfl, Cell2.ext (by decide)⟩
  twist_eq {A X} f := by
    rcases A with ⟨x⟩; rcases X with ⟨y⟩
    obtain ⟨h₁, h₂, h⟩ := twistS_eq_mate x y f
    exact ⟨twistS f, twistS (semistrictPlanar.dual f), h₁, h₂, isRightOverTwist_twistS x y f,
      isRightOverTwist_twistS y x _, h⟩

/-- The square of the character is even: `χ(-g)² = χ(g)²`. -/
theorem chi_neg_sq : ∀ g : Cell1, chi (-g) ^ 2 = chi g ^ 2 := by
  decide

/-- The right planar trace of a 2-endomorphism of a 1-morphism `g` multiplies its scalar by
`χ(g)²`. -/
theorem val_piv_rightTrace {a b : Ob} {f : a ⟶ b} (α : f ⟶ f) :
    Cell2.val (piv.rightTrace α) = chi f.c ^ 2 * Cell2.val α := by
  rw [← chi_neg_sq]
  simp only [PlanarPivotal.rightTrace, val_comp, val_eqToHom, val_whiskerLeft]
  change chi (-f.c) * (1 * (Cell2.val α * chi (-f.c))) = _
  ring

/-- The left planar trace of a 2-endomorphism of a 1-morphism `g` multiplies its scalar by
`χ(g)²`. -/
theorem val_piv_leftTrace {a b : Ob} {f : a ⟶ b} (α : f ⟶ f) :
    Cell2.val (piv.leftTrace α) = chi f.c ^ 2 * Cell2.val α := by
  simp only [PlanarPivotal.leftTrace, val_comp, val_eqToHom, val_whiskerRight]
  change chi f.c * (Cell2.val α * (1 * chi (- -f.c))) = _
  rw [neg_neg]
  ring

/-- For a 1-morphism `f : a ⟶ x`, the squares of the character at `f + e_x` and at `i_a + f`
agree: the objects `a` and `x` have the same parity. -/
theorem chi_sq_add_evS : ∀ (a x : ZMod 4) (f : (⟨a⟩ : Ob) ⟶ ⟨x⟩),
    chi (f.c + Hom₁.c (evS ⟨x⟩)) ^ 2 = chi (Hom₁.c (coevS ⟨a⟩) + f.c) ^ 2 := by
  decide

end CategoryTheory.Bicategory.GradedFold
