import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ActionGroupoids
import Canon.Lemmas.SatakeTheory.DerivedFoundations.EquivariantMaps
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests of quotient prestacks

The arrows over an identity are the group elements carrying one point to the other, the
automorphisms of the point of the classifying prestack are the group, and quotients by free and
by trivial actions.  The quotient is the Grothendieck construction of the action groupoids.  The
points of the multiplicative and the special linear groups are units and matrices; the actions of
affine groups on affine schemes are coactions, and the quotient of the line by the multiplicative
group has two points over a field.
-/

noncomputable section

universe u

open CategoryTheory WithConv HopfAlgebra SatakeTheory.DerivedFoundations

namespace DerivedGeometry.QuotientPrestackSanity

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)

/-- An `R`-point of the quotient. -/
abbrev point {R : CommAlgCat.{u} k} (x : A.space.obj R) : (ClassicalPrestack.quotient A).obj :=
  ActedFunctor.QuotientPoint.mk R x

/-- The isomorphisms over the identity from `x` to `y` are the group elements carrying `x` to
`y`. -/
theorem exists_hom_over_id_iff {R : CommAlgCat.{u} k} (x y : A.space.obj R) :
    (∃ φ : point A x ⟶ point A y, (ClassicalPrestack.quotient A).p.map φ = 𝟙 R) ↔
      ∃ g : G.obj R, A.act R g x = y := by
  constructor
  · rintro ⟨⟨f, g, h⟩, rfl : f = 𝟙 R⟩
    exact ⟨g, by simpa using h⟩
  · rintro ⟨g, h⟩
    exact ⟨⟨𝟙 R, g, by simpa using h⟩, rfl⟩

/-- The points of the quotient over an algebra are the points of the functor, and two of them are
isomorphic over the identity exactly when the group carries one to the other. -/
theorem exists_points_equiv (R : CommAlgCat.{u} k) :
    ∃ e : A.space.obj R → {a : (ClassicalPrestack.quotient A).obj //
        (ClassicalPrestack.quotient A).p.obj a = R},
      Function.Bijective e ∧ ∀ x y : A.space.obj R,
        ((∃ φ : (e x).1 ⟶ (e y).1, (ClassicalPrestack.quotient A).p.IsHomLift (𝟙 R) φ) ↔
          ∃ g : G.obj R, A.act R g x = y) := by
  refine ⟨fun x => ⟨point A x, rfl⟩, ⟨fun x y h => ?_, ?_⟩, fun x y => ?_⟩
  · exact eq_of_heq (ActedFunctor.QuotientPoint.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨S, x⟩, rfl : S = R⟩
    exact ⟨x, rfl⟩
  · refine Iff.trans ⟨fun ⟨φ, hφ⟩ => ⟨φ, ?_⟩, fun ⟨φ, hφ⟩ => ⟨φ, ?_⟩⟩ (exists_hom_over_id_iff A x y)
    · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (ClassicalPrestack.quotient A).p (point A x) (point A y) (𝟙 R) φ hφ).symm
    · exact hφ ▸ IsHomLift.map _ φ

/-- The points of the quotient prestack with their morphisms are the Grothendieck construction of
the functor that takes an algebra `R` to the action groupoid of `G(R)` on `F(R)`. -/
theorem exists_equivalence_actionGroupoids :
    ∃ e : (ClassicalPrestack.quotient A).obj ⥤ Grothendieck (actionGroupoids A),
      e.IsEquivalence ∧ Function.Bijective e.obj ∧
        e ⋙ Grothendieck.forget _ = (ClassicalPrestack.quotient A).p :=
  exists_equivalence_grothendieck A

/-- The points of the quotient prestack over one algebra `R` are the action groupoid of `G(R)` on
`F(R)`. -/
theorem exists_equivalence_actionCategory (R : CommAlgCat.{u} k) :
    let _ := pointsAction A R
    ∃ e : ActionCategory (G.obj R) (A.space.obj R) ⥤ (ClassicalPrestack.quotient A).p.Fiber R,
      e.IsEquivalence ∧ ∀ x, (e.obj x).1 = point A x.back :=
  exists_equivalence_fiber A R

/-- Every functor with an action has exactly one equivariant map to the point. -/
theorem nonempty_unique_hom_point : Nonempty (Unique (A.Hom (ActedFunctor.point G))) :=
  ⟨{ default := ⟨{ app := fun _ => ↾fun _ => PUnit.unit }, fun _ _ _ => rfl⟩
     uniq := fun _ => actedFunctor_hom_ext (NatTrans.ext (funext fun _ => rfl)) }⟩

section Affine

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Every algebra map `H → R` is exactly one point of `Spec H` over `R`. -/
theorem bijective_points_ofAlgHom (R : CommAlgCat.{u} k) :
    Function.Bijective fun f : H →ₐ[k] R =>
      (show (affineGroupFunctor k H).obj R from Points.ofAlgHom k H f) :=
  bijective_ofAlgHom

/-- The points of `Spec k[t, t⁻¹]` over `R` are the units of `R`, by their values at `t`. -/
theorem exists_multiplicativeGroup_equiv (R : CommAlgCat.{u} k) :
    ∃ e : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R ≃* Rˣ,
      ∀ p : Points k (AddMonoidAlgebra k ℤ) R,
        (e p : R) = p.1.ofConv (AddMonoidAlgebra.single 1 1) :=
  (exists_multiplicativePoints k).elim fun e h => ⟨e R, h.1 R⟩

/-- The points of `SL_n` over `R` are the matrices over `R` of determinant one, by their values at
the entries, and they are multiplied as matrices. -/
theorem exists_specialLinearGroup_equiv (n : ℕ) (R : CommAlgCat.{u} k) :
    ∃ e : (affineGroupFunctor k (SpecialLinearFunctions k n)).obj R ≃*
        Matrix.SpecialLinearGroup (Fin n) R,
      ∀ (p : Points k (SpecialLinearFunctions k n) R) (i j : Fin n),
        e p i j = p.1.ofConv (SpecialLinearFunctions.entry k n i j) :=
  (exists_specialLinearPoints k n).elim fun e h => ⟨e R, h.1 R⟩

variable {H} {B : Type u} [CommRing B] [Algebra k B]

/-- The actions of the affine group `Spec H` on the affine scheme `Spec B` are the coactions of `H`
on `B` by maps of algebras: a point `g` takes `x` to `b ↦ g (b₁) x (b₂)`. -/
theorem existsUnique_coaction (F : ActedFunctor (affineGroupFunctor k H))
    (hF : F.space = coyoneda.obj (.op (CommAlgCat.of k B))) :
    ∃! c : AffineCoaction k H B, affineAction c = F :=
  existsUnique_affineAction_eq F hF

/-- The equivariant maps of affine schemes are the maps of algebras that commute with the
coactions. -/
theorem exists_hom_equiv_coaction {C : Type u} [CommRing C] [Algebra k C]
    (c : AffineCoaction k H B) (d : AffineCoaction k H C) :
    ∃ e : (affineAction c).Hom (affineAction d) ≃ {φ : C →ₐ[k] B //
        c.coact.comp φ = (Algebra.TensorProduct.map (AlgHom.id k H) φ).comp d.coact},
      ∀ (f : (affineAction c).Hom (affineAction d)) (R : CommAlgCat.{u} k)
        (x : CommAlgCat.of k B ⟶ R),
        (f.toNatTrans.app R x : CommAlgCat.of k C ⟶ R).hom = x.hom.comp (e f).1 :=
  exists_hom_affineAction_equiv c d

open Polynomial

/-- The quotient of the line by the multiplicative group has over a field two points up to
isomorphism, zero and the rest. -/
theorem exists_hom_line_quotient_iff {K : Type u} [Field K] [Algebra k K]
    (x y : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k K) :
    (∃ φ : point (affineAction (lineCoaction k)) (R := .of k K) x ⟶
          point (affineAction (lineCoaction k)) (R := .of k K) y,
        (ClassicalPrestack.quotient (affineAction (lineCoaction k))).p.map φ = 𝟙 _) ↔
      (x.hom X = 0 ↔ y.hom X = 0) :=
  (exists_hom_over_id_iff (affineAction (lineCoaction k)) (R := .of k K) x y).trans
    (exists_lineAction_eq_iff x y)

/-- The translation of the line by one does not commute with the multiplicative group. -/
theorem not_exists_hom_translation :
    ¬ ∃ f : (affineAction (lineCoaction ℚ)).Hom (affineAction (lineCoaction ℚ)),
      ∀ x : CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ,
        (f.toNatTrans.app _ x : CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ).hom X = x.hom X + 1 := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := bijective_unitOfPoint (k := ℚ) (R := ℚ) |>.2 (Units.mk0 2 two_ne_zero)
  have act (x : CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ) :
      ((affineAction (lineCoaction ℚ)).act (CommAlgCat.of ℚ ℚ) g x :
        CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ).hom X = 2 * x.hom X :=
    (translate_lineCoaction (algHom g) x.hom).trans
      (congrArg (· * x.hom X) (congrArg Units.val hg))
  let x₀ : CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ := CommAlgCat.ofHom (aeval 0)
  have h := congrArg (fun z : CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ => z.hom X)
    (f.equivariant (CommAlgCat.of ℚ ℚ) g x₀)
  have h' := (hf _).symm.trans (h.trans (act _))
  have h₀ : x₀.hom X = 0 := aeval_X 0
  rw [act, hf, h₀] at h'
  norm_num at h'

end Affine

/-- A morphism over the identity is determined by its group element. -/
theorem hom_over_id_ext {R : CommAlgCat.{u} k} {x y : A.space.obj R}
    (φ ψ : point A x ⟶ point A y) (hφ : φ.base = 𝟙 R) (hψ : ψ.base = 𝟙 R)
    (h : φ.elem = ψ.elem) : φ = ψ :=
  ActedFunctor.QuotientPoint.Hom.ext (hφ.trans hψ.symm) h

/-- Composition of isomorphisms over the identity multiplies in the order of composition of
maps. -/
theorem comp_elem {R : CommAlgCat.{u} k} {x y z : A.space.obj R}
    (φ : point A x ⟶ point A y) (ψ : point A y ⟶ point A z) (hψ : ψ.base = 𝟙 R) :
    (φ ≫ ψ).elem = ψ.elem * φ.elem := by
  change ψ.elem * G.map ψ.base φ.elem = _
  rw [hψ]
  simp

/-- The classifying prestack has exactly one point over each algebra. -/
theorem classifying_point_unique (a b : (ClassicalPrestack.classifying G).obj)
    (h : (ClassicalPrestack.classifying G).p.obj a = (ClassicalPrestack.classifying G).p.obj b) :
    a = b := by
  obtain ⟨R, x⟩ := a
  obtain ⟨S, y⟩ := b
  obtain rfl : R = S := h
  rfl

/-- The automorphisms over the identity of the point of the classifying prestack are the group,
multiplication being composition. -/
theorem classifying_aut (R : CommAlgCat.{u} k) :
    ∃ e : {φ : point (ActedFunctor.point G) (R := R) PUnit.unit ⟶
        point (ActedFunctor.point G) (R := R) PUnit.unit // φ.base = 𝟙 R} ≃ G.obj R,
      ∀ (φ ψ : {φ : point (ActedFunctor.point G) (R := R) PUnit.unit ⟶
        point (ActedFunctor.point G) (R := R) PUnit.unit // φ.base = 𝟙 R}),
        (φ.1 ≫ ψ.1).elem = e ψ * e φ :=
  ⟨{ toFun := fun φ => φ.1.elem
     invFun := fun g => ⟨⟨𝟙 R, g, rfl⟩, rfl⟩
     left_inv := fun φ => Subtype.ext (ActedFunctor.QuotientPoint.Hom.ext φ.2.symm rfl)
     right_inv := fun _ => rfl },
    fun φ ψ => comp_elem _ φ.1 ψ.1 ψ.2⟩

/-- An action need not be transitive: two points fixed by the whole group are two orbits, so the
quotient is more than a classifying prestack. -/
theorem exists_two_orbits (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (R : CommAlgCat.{u} k) :
    ∃ (A : ActedFunctor G) (x y : A.space.obj R), ∀ g : G.obj R, A.act R g x ≠ y :=
  ⟨{ space := (Functor.const _).obj (ULift.{u} Bool)
     act := fun _ => 1
     natural := fun _ _ _ => rfl }, ⟨false⟩, ⟨true⟩,
    fun _ h => Bool.false_ne_true (congrArg ULift.down h)⟩

/-- The group acting on itself by left translation. -/
def regular (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : ActedFunctor G where
  space := G ⋙ forget GrpCat
  act R :=
    { toFun := fun g (x : G.obj R) => g * x
      map_one' := funext fun (x : G.obj R) => one_mul x
      map_mul' := fun g h => funext fun (x : G.obj R) => mul_assoc g h x }
  natural f g x := map_mul (G.map f).hom g x

/-- A free transitive action gives the point: any two points over an algebra are joined by
exactly one isomorphism. -/
theorem regular_unique_iso (R : CommAlgCat.{u} k) (x y : G.obj R) :
    ∃! g : G.obj R, (regular G).act R g x = y :=
  ⟨y * x⁻¹, inv_mul_cancel_right y x, fun _ h => eq_mul_inv_of_mul_eq h⟩

/-- The map of quotients of an equivariant map is the map on points and keeps group elements. -/
theorem quotientMap_apply {B : ActedFunctor G} (φ : A.Hom B) {R : CommAlgCat.{u} k}
    {x y : A.space.obj R} (f : point A x ⟶ point A y) :
    (ClassicalPrestack.quotientMap φ).obj (point A x) = point B (φ.toNatTrans.app R x) ∧
      ((ClassicalPrestack.quotientMap φ).map f).elem = f.elem :=
  ⟨rfl, rfl⟩

/-- The functor of groups of `Spec H` sends an algebra map to composition with it. -/
theorem affineGroupFunctor_map_apply (H : Type u) [CommRing H] [HopfAlgebra k H]
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : HopfAlgebra.Points k H R) (a : H) :
    (@id (HopfAlgebra.Points k H S) ((affineGroupFunctor k H).map f p)).val.ofConv a =
      f.hom ((p : WithConv (H →ₐ[k] R)).ofConv a) :=
  rfl

/-- Over the zero algebra every affine group has a single point. -/
theorem affineGroupFunctor_zero_subsingleton (k H : Type u) [CommRing k] [CommRing H]
    [HopfAlgebra k H] (R : CommAlgCat.{u} k) [Subsingleton R] :
    Subsingleton ((affineGroupFunctor k H).obj R) :=
  ⟨fun p q => Units.ext (WithConv.ext (AlgHom.ext fun _ => Subsingleton.elim (α := R) _ _))⟩

/-- The points of the multiplicative group over a field with more than two elements are not all
trivial: the classifying prestack of `G_m` over `ℚ` is not the point. -/
theorem affineGroupFunctor_torus_nontrivial :
    ∃ p : (affineGroupFunctor ℚ (AddMonoidAlgebra ℚ ℤ)).obj (CommAlgCat.of ℚ ℚ), p ≠ 1 := by
  refine ⟨HopfAlgebra.Points.ofAlgHom ℚ _
    (AddMonoidAlgebra.lift ℚ ℚ ℤ
      ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))), fun h => ?_⟩
  have h1 := congrArg (fun p : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ =>
    (p : WithConv (AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ)).ofConv (AddMonoidAlgebra.single 1 1)) h
  change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) =
    algebraMap ℚ ℚ (Coalgebra.counit (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ))) at h1
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.counit_single] at h1
  simp at h1

end DerivedGeometry.QuotientPrestackSanity

end
