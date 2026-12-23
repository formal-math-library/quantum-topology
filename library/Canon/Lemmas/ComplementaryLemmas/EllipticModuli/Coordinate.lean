import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.FormalGroupOfPoints
import Canon.Lemmas.FurtherNotions.EllipticCurve.FormalGroup
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass

/-!
# The coordinate of an elliptic curve in Weierstrass form

Near the zero section an elliptic curve in Weierstrass form has the coordinate `t = x / y`.  It
identifies the points of the formal group with the nilpotent elements of the ring, so the formal
group is given by a formal group law.
-/

universe u

open CategoryTheory hiding Projective
open Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.EllipticModuli

variable {R : Type u} [CommRing R] {W : Projective R} {E : EllipticCurve (.of R)}
  (e : E.obj ≅ Under.mk (zeroSection W)) {B : Type u} [CommRing B] [Algebra R B]

theorem hasCoord_one :
    letI := E.grpObj
    HasCoord W ((1 : specOver R B ⟶ E.obj.right) ≫ e.hom.right).left ![0, 1, 0] := by
  let := E.grpObj
  have h₁ : η[E.obj.right] = E.obj.hom := Classical.choose_spec E.property.2.2.2
  have h₂ : (1 : specOver R B ⟶ E.obj.right) ≫ e.hom.right = toUnit _ ≫ zeroSection W := by
    rw [Hom.one_def, h₁, Category.assoc]
    exact congrArg _ (Under.w e.hom)
  have h₃ : (toUnit (specOver R B)).left = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
    (Category.comp_id _).symm.trans (Over.w (toUnit (specOver R B)))
  rw [h₂, Over.comp_left, h₃]
  exact ((hasCoord_zeroSection W).map (Algebra.ofId R B)).congr_coord (by
    rw [WeierstrassCurve.Projective.comp_fin3, map_zero, map_one])

theorem eq_one_iff_hasCoord (x : specOver R B ⟶ E.obj.right) :
    letI := E.grpObj
    x = 1 ↔ HasCoord W (x ≫ e.hom.right).left ![0, 1, 0] := by
  let := E.grpObj
  refine ⟨fun h => h ▸ hasCoord_one e, fun h => ?_⟩
  have : IsIso e.hom.right := inferInstanceAs (IsIso ((Under.forget _).map e.hom))
  refine (cancel_mono e.hom.right).1 ?_
  ext1
  exact h.unique (hasCoord_one e)

/-- The points of the formal group of an elliptic curve in Weierstrass form are those with nilpotent
coordinates `x / y` and `z / y`. -/
theorem mem_formalPoints_iff_hasCoord (x : specOver R B ⟶ E.obj.right) :
    x ∈ E.formalPoints (specOver R B) ↔
      ∃ t z, IsNilpotent t ∧ IsNilpotent z ∧ HasCoord W (x ≫ e.hom.right).left ![t, 1, z] := by
  rw [exists_hasCoord_isNilpotent_iff W (Over.w (x ≫ e.hom.right))]
  refine ⟨fun h K _ _ θ => ?_, fun h K _ s k => ?_⟩
  · exact (eq_one_iff_hasCoord e _).1 (h K _ (specOverMap θ))
  · obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    obtain ⟨θ, rfl⟩ := exists_specOverMap_eq (R := R) (C := K) k
    exact (eq_one_iff_hasCoord e _).2 (h K θ)

/-- The coordinate `x / y` of a point is determined by the point. -/
theorem eq_of_hasCoord {p : Spec (.of B) ⟶ scheme W} {t t' z z' : B} (h : HasCoord W p ![t, 1, z])
    (h' : HasCoord W p ![t', 1, z']) : t = t' ∧ z = z' := by
  obtain ⟨b, -, hb⟩ := h.exists_smul h'
  have h₁ : 1 = b := (congrFun hb 1).trans (mul_one b)
  rw [← h₁, one_smul] at hb
  exact ⟨(congrFun hb 0).symm, (congrFun hb 2).symm⟩

/-- The coordinate `x / y` of a point of the formal group. -/
def coordValue (x : E.formalPoints (specOver R B)) : {b : B // IsNilpotent b} :=
  ⟨((mem_formalPoints_iff_hasCoord e x.1).1 x.2).choose,
    ((mem_formalPoints_iff_hasCoord e x.1).1 x.2).choose_spec.choose_spec.1⟩

theorem exists_hasCoord_coordValue (x : E.formalPoints (specOver R B)) :
    ∃ z, IsNilpotent z ∧ HasCoord W (x.1 ≫ e.hom.right).left ![coordValue e x, 1, z] :=
  ⟨_, ((mem_formalPoints_iff_hasCoord e x.1).1 x.2).choose_spec.choose_spec.2⟩

theorem coordValue_eq {x : E.formalPoints (specOver R B)} {t z : B}
    (h : HasCoord W (x.1 ≫ e.hom.right).left ![t, 1, z]) : (coordValue e x : B) = t := by
  obtain ⟨z', -, h'⟩ := exists_hasCoord_coordValue e x
  exact (eq_of_hasCoord h' h).1

/-- The points of the formal group correspond to the nilpotent elements. -/
theorem bijective_coordValue : Function.Bijective (coordValue e (B := B)) := by
  have : IsIso e.hom.right := inferInstanceAs (IsIso ((Under.forget _).map e.hom))
  refine ⟨fun x y hxy => ?_, fun t => ?_⟩
  · obtain ⟨z, hz, h⟩ := exists_hasCoord_coordValue e x
    obtain ⟨z', hz', h'⟩ := exists_hasCoord_coordValue e y
    rw [← hxy] at h'
    obtain rfl := (existsUnique_equation_of_isNilpotent W (coordValue e x).2).unique
      ⟨hz, h.equation⟩ ⟨hz', h'.equation⟩
    refine Subtype.ext ((cancel_mono e.hom.right).1 ?_)
    ext1
    exact h.unique h'
  · obtain ⟨z, ⟨hz, h⟩, -⟩ := existsUnique_equation_of_isNilpotent W t.2
    obtain ⟨p, hp⟩ := exists_hasCoord (i := 0) h isUnit_one
    let q : specOver R B ⟶ curve W := Over.homMk p hp.comp_structureMap
    let x : specOver R B ⟶ E.obj.right := q ≫ inv e.hom.right
    have hx : HasCoord W (x ≫ e.hom.right).left ![t.1, 1, z] := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact hp
    exact ⟨⟨x, (mem_formalPoints_iff_hasCoord e x).2 ⟨t, z, t.2, hz, hx⟩⟩,
      Subtype.ext (coordValue_eq e hx)⟩

/-- The bijection of the points of the formal group with the nilpotent elements. -/
def formalCoord : E.formalPoints (specOver R B) ≃ {b : B // IsNilpotent b} :=
  Equiv.ofBijective _ (bijective_coordValue e)

/-- The map of points of the formal group given by a homomorphism of algebras. -/
def pointsMap {C : Type u} [CommRing C] [Algebra R C] (f : B →ₐ[R] C) :
    letI := E.grpObj
    E.formalPoints (specOver R B) →* E.formalPoints (specOver R C) :=
  (E.formalGroup.map (specOverMap f).op).hom

theorem formalCoord_map {C : Type u} [CommRing C] [Algebra R C] (f : B →ₐ[R] C)
    (x : E.formalPoints (specOver R B)) :
    (formalCoord e (pointsMap f x) : C) = f (formalCoord e x) := by
  obtain ⟨z, -, h⟩ := exists_hasCoord_coordValue e x
  exact coordValue_eq e (z := f z) ((h.map f).congr_coord (by
    rw [WeierstrassCurve.Projective.comp_fin3, map_one]; rfl))

theorem formalCoord_one :
    letI := E.grpObj
    (formalCoord e (1 : E.formalPoints (specOver R B)) : B) = 0 := by
  let := E.grpObj
  refine coordValue_eq e (z := 0) ?_
  rw [OneMemClass.coe_one]
  exact hasCoord_one e

/-- The group law in the coordinate `x / y`. -/
def operation (B : Type u) [CommRing B] [Algebra R B] (x y : {b : B // IsNilpotent b}) :
    {b : B // IsNilpotent b} :=
  letI := E.grpObj
  formalCoord e ((formalCoord e).symm x * (formalCoord e).symm y)

theorem exists_law : ∃ F : FormalGroup R, ∀ (B : Type u) [CommRing B] [Algebra R B]
    (x y : {b : B // IsNilpotent b}) (n : ℕ), x.1 ^ n = 0 → y.1 ^ n = 0 →
      (operation e B x y : B) = FormalGroupOfPoints.value F.toPowerSeries n x.1 y.1 := by
  let := E.grpObj
  have h0 (B : Type u) [CommRing B] [Algebra R B] :
      (formalCoord e).symm ⟨0, .zero⟩ = (1 : E.formalPoints (specOver R B)) := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (formalCoord_one e).symm
  refine FormalGroupOfPoints.exists_formalGroup (fun B C _ _ _ _ f x y => ?_) (fun B _ _ x => ?_)
    (fun B _ _ x => ?_) fun B _ _ x y z => ?_
  · have h (x : {b : B // IsNilpotent b}) : (formalCoord e).symm ⟨f x.1, x.2.map f⟩ =
        pointsMap f ((formalCoord e).symm x) := by
      rw [Equiv.symm_apply_eq]
      refine Subtype.ext ?_
      rw [formalCoord_map, Equiv.apply_symm_apply]
    rw [operation, operation, h, h, ← map_mul, formalCoord_map]
  · rw [operation, h0, one_mul, Equiv.apply_symm_apply]
  · rw [operation, h0, mul_one, Equiv.apply_symm_apply]
  · rw [operation, operation, operation, operation, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, mul_assoc]

/-- The formal group law of an elliptic curve in Weierstrass form, in the coordinate `x / y`. -/
def law : FormalGroup R := (exists_law e).choose

theorem formalCoord_mul (x y : E.formalPoints (specOver R B)) (n : ℕ)
    (hx : (formalCoord e x : B) ^ n = 0) (hy : (formalCoord e y : B) ^ n = 0) :
    letI := E.grpObj
    (formalCoord e (x * y) : B) = FormalGroupOfPoints.value (law e).toPowerSeries n
      (formalCoord e x).1 (formalCoord e y).1 := by
  let := E.grpObj
  have h := (exists_law e).choose_spec B (formalCoord e x) (formalCoord e y) n hx hy
  rwa [operation, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

/-- The coordinate `x / y` on an elliptic curve in Weierstrass form. -/
def coordinate : E.Coordinate where
  law := law e
  coord B φ :=
    letI := φ.hom.toAlgebra
    formalCoord e
  natural {B B'} φ ψ x := by
    let := φ.hom.toAlgebra
    let := (φ ≫ ψ).hom.toAlgebra
    exact formalCoord_map e ({ ψ.hom with commutes' := fun _ => rfl } : B →ₐ[R] B') x
  mul B φ x y n hx hy := by
    let := φ.hom.toAlgebra
    exact formalCoord_mul e x y n hx hy

end ComplementaryLemmas.EllipticModuli
