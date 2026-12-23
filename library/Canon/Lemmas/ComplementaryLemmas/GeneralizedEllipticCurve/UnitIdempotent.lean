import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.Solutions
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.Data.ZMod.Basic

/-!
# The product of the multiplicative group and the constant group of order two

The points of this group scheme with values in a ring are the pairs of a unit `t` and an idempotent
`e`; where `e` is `0` or `1` the point lies on the first or the second component.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MvPolynomial

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas

/-- A unit and an idempotent of a commutative ring. -/
@[ext]
structure UnitIdempotent (A : Type u) [CommRing A] where
  /-- The unit. -/
  unit : Aˣ
  /-- The idempotent. -/
  idem : A
  /-- The second element is an idempotent. -/
  isIdem : idem * idem = idem

namespace UnitIdempotent

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Units are multiplied, idempotents are added modulo two. -/
instance : CommGroup (UnitIdempotent A) where
  mul x y := ⟨x.unit * y.unit, x.idem + y.idem - 2 * x.idem * y.idem, by
    linear_combination (1 + 4 * y.idem * y.idem - 4 * y.idem) * x.isIdem + y.isIdem⟩
  one := ⟨1, 0, mul_zero 0⟩
  inv x := ⟨x.unit⁻¹, x.idem, x.isIdem⟩
  mul_assoc x y z := UnitIdempotent.ext (mul_assoc _ _ _) (by
    change (x.idem + y.idem - 2 * x.idem * y.idem) + z.idem -
      2 * (x.idem + y.idem - 2 * x.idem * y.idem) * z.idem =
        x.idem + (y.idem + z.idem - 2 * y.idem * z.idem) -
          2 * x.idem * (y.idem + z.idem - 2 * y.idem * z.idem)
    ring)
  one_mul x := UnitIdempotent.ext (one_mul _) (by
    change 0 + x.idem - 2 * 0 * x.idem = x.idem
    ring)
  mul_one x := UnitIdempotent.ext (mul_one _) (by
    change x.idem + 0 - 2 * x.idem * 0 = x.idem
    ring)
  inv_mul_cancel x := UnitIdempotent.ext (inv_mul_cancel _) (by
    change x.idem + x.idem - 2 * x.idem * x.idem = 0
    linear_combination -2 * x.isIdem)
  mul_comm x y := UnitIdempotent.ext (mul_comm _ _) (by
    change x.idem + y.idem - 2 * x.idem * y.idem = y.idem + x.idem - 2 * y.idem * x.idem
    ring)

theorem unit_mul (x y : UnitIdempotent A) : (x * y).unit = x.unit * y.unit := rfl

theorem idem_mul (x y : UnitIdempotent A) :
    (x * y).idem = x.idem + y.idem - 2 * x.idem * y.idem := rfl

theorem unit_one : (1 : UnitIdempotent A).unit = 1 := rfl

/-- A ring homomorphism applied to units and idempotents. -/
def map (f : A →+* B) : UnitIdempotent A →* UnitIdempotent B where
  toFun x := ⟨Units.map f x.unit, f x.idem, by rw [← map_mul, x.isIdem]⟩
  map_one' := UnitIdempotent.ext (map_one _) (map_zero f)
  map_mul' x y := UnitIdempotent.ext (map_mul _ _ _) (by
    simp only [idem_mul, map_sub, map_add, map_mul, map_ofNat])

variable (K : Type u) [CommRing K]

/-- The functor of the groups of units and idempotents of the functions on schemes over `K`. -/
def functor : (Over (Spec (.of K)))ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := .of (UnitIdempotent Γ(T.unop.left, ⊤))
  map f := CommGrpCat.ofHom (map f.unop.left.appTop.hom)
  map_id T := by
    refine CommGrpCat.hom_ext (MonoidHom.ext fun x => UnitIdempotent.ext (Units.ext ?_) ?_)
    · change (𝟙 T.unop.left : T.unop.left ⟶ _).appTop.hom _ = _
      rw [Scheme.Hom.id_appTop]; rfl
    · change (𝟙 T.unop.left : T.unop.left ⟶ _).appTop.hom _ = _
      rw [Scheme.Hom.id_appTop]; rfl
  map_comp f g := by
    refine CommGrpCat.hom_ext (MonoidHom.ext fun x => UnitIdempotent.ext (Units.ext ?_) ?_)
    · change (g.unop.left ≫ f.unop.left).appTop.hom _ = _
      rw [Scheme.Hom.comp_appTop]; rfl
    · change (g.unop.left ≫ f.unop.left).appTop.hom _ = _
      rw [Scheme.Hom.comp_appTop]; rfl

/-- The equations `t t' = 1` and `e² = e`. -/
def equations : Set (MvPolynomial (Fin 3) ℤ) :=
  {X 0 * X 1 - 1, X 2 * X 2 - X 2}

/-- The scheme of units and idempotents. -/
abbrev scheme : Over (Spec (.of K)) := solutions K equations

variable {K}

/-- The unit and the idempotent of a point. -/
def ofPoint {T : Over (Spec (.of K))} (f : T ⟶ scheme K) : UnitIdempotent Γ(T.left, ⊤) where
  unit := .mkOfMulEqOne (solutions.coord f 0) (solutions.coord f 1) (by
    have h := solutions.aeval_coord f (p := X 0 * X 1 - 1) (Or.inl rfl)
    simpa [sub_eq_zero] using h)
  idem := solutions.coord f 2
  isIdem := by
    have h := solutions.aeval_coord f (p := X 2 * X 2 - X 2) (Or.inr rfl)
    simpa [sub_eq_zero] using h

/-- The point of a unit and an idempotent. -/
def toPoint {T : Over (Spec (.of K))} (x : UnitIdempotent Γ(T.left, ⊤)) : T ⟶ scheme K :=
  solutions.mk ![x.unit, ↑x.unit⁻¹, x.idem] (by
    rintro _ (rfl | rfl)
    · simp
    · simp [x.isIdem])

variable (K) in
/-- The scheme of units and idempotents represents its functor. -/
def representableBy : (functor K ⋙ forget _).RepresentableBy (scheme K) where
  homEquiv :=
    { toFun f := ofPoint f
      invFun x := toPoint x
      left_inv f := solutions.hom_ext fun i => by
        fin_cases i
        exacts [solutions.coord_mk _ _ 0, solutions.coord_mk _ _ 1, solutions.coord_mk _ _ 2]
      right_inv x := UnitIdempotent.ext (Units.ext (solutions.coord_mk _ _ 0))
        (solutions.coord_mk _ _ 2) }
  homEquiv_comp f g := UnitIdempotent.ext (Units.ext (solutions.coord_comp f g 0))
    (solutions.coord_comp f g 2)

/-- The commutative group scheme of units and idempotents. -/
instance : CommGrpObj (scheme K) :=
  .ofRepresentableBy _ (functor K) (representableBy K)

/-- The points of the scheme of units and idempotents, as a group. -/
def pointsEquiv (T : Over (Spec (.of K))) : (T ⟶ scheme K) ≃* UnitIdempotent Γ(T.left, ⊤) where
  toEquiv := (representableBy K).homEquiv
  map_mul' x y := ((yonedaGrpObjIsoOfRepresentableBy _ (functor K ⋙ forget₂ CommGrpCat GrpCat)
    (representableBy K)).hom.app (op T)).hom.map_mul x y

theorem pointsEquiv_comp {T T' : Over (Spec (.of K))} (f : T' ⟶ T) (g : T ⟶ scheme K) :
    pointsEquiv T' (f ≫ g) = map f.left.appTop.hom (pointsEquiv T g) :=
  (representableBy K).homEquiv_comp f g

end UnitIdempotent

end ComplementaryLemmas
