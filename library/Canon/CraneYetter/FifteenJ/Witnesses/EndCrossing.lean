/-
The crossings at the ends of the dumbbells of the generalised 15j symbol may be reversed.
-/
import Canon.CraneYetter.FifteenJ
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.CraneYetter.TwistScalar
import Canon.Lemmas.CraneYetter.Unit

/-!
# Reversing the crossings at the ends of the dumbbells

The dumbbells of `CraneYetter.fifteenJ` join their two upper legs, and their two lower
legs, to a basis vector through the braiding of the two legs. The other crossing of the
same two strands is the inverse of the braiding in the opposite order. This file shows
that the choice between the two, made at the upper ends of all dumbbells and at the lower
ends of all dumbbells, does not change the product of the 15j symbols of the 4-simplices of
an oriented triangulation, when the twist is a scalar on the object of every label: a
dumbbell changes by a unit of the ground field, the left mate of the outward dumbbell of
the same tetrahedron by the inverse unit, and these cancel because the signed sum of the
4-simplices is a cycle.

* `CraneYetter.endCrossing rev X Y`: the braiding of `X` and `Y`, or for `rev` the inverse of
  the braiding of `Y` and `X`.
* `CraneYetter.inwardOf`, `CraneYetter.outwardOf`, `CraneYetter.symbolOf`: the dumbbells and
  the symbol with a chosen crossing at the upper ends and at the lower ends.
* `CraneYetter.finprod_symbolOf`: the product of the symbols over an oriented triangulation
  does not depend on the two choices.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex fifteenJ

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

section Crossing

/-- The crossing of two objects at an end of a dumbbell: the braiding of `X` and `Y`, or,
when `rev` holds, the inverse of the braiding of `Y` and `X`, the other crossing of the same
two strands. -/
def endCrossing : Bool → ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X
  | false, X, Y => β_ X Y
  | true, X, Y => (β_ Y X).symm

/-- The unit by which reversing a crossing multiplies a morphism between the two crossed
objects, with twist scalars `tX`, `tY`, and an object with twist scalar `tZ`: `tZ / (tX tY)`
when the crossing is reversed, and `1` when it is not. -/
def crossingUnit : Bool → kˣ → kˣ → kˣ → kˣ
  | false, _, _, _ => 1
  | true, tX, tY, tZ => tZ * tX⁻¹ * tY⁻¹

variable [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A morphism out of `Y ⊗ X` preceded by a chosen crossing of `X` and `Y` is a unit multiple
of the morphism preceded by the braiding. -/
theorem endCrossing_hom_comp (hθ : IsTwist θ) (rev : Bool) {X Y Z : C} {tX tY tZ : kˣ}
    (hX : θ.hom.app X = (tX : k) • 𝟙 X) (hY : θ.hom.app Y = (tY : k) • 𝟙 Y)
    (hZ : θ.hom.app Z = (tZ : k) • 𝟙 Z) (f : Y ⊗ X ⟶ Z) :
    (endCrossing rev X Y).hom ≫ f =
      (((crossingUnit rev tX tY tZ)⁻¹ : kˣ) : k) • ((β_ X Y).hom ≫ f) := by
  cases rev
  · simp [endCrossing, crossingUnit]
  · have h := doubleBraiding_comp_of_twist hθ hX hY hZ ((β_ Y X).inv ≫ f)
    rw [Iso.hom_inv_id_assoc] at h
    change (β_ Y X).inv ≫ f = (((tZ * tX⁻¹ * tY⁻¹)⁻¹ : kˣ) : k) • ((β_ X Y).hom ≫ f)
    rw [h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- A morphism into `X ⊗ Y` followed by a chosen crossing of `X` and `Y` is a unit multiple
of the morphism followed by the braiding. -/
theorem comp_endCrossing_hom (hθ : IsTwist θ) (rev : Bool) {X Y Z : C} {tX tY tZ : kˣ}
    (hX : θ.hom.app X = (tX : k) • 𝟙 X) (hY : θ.hom.app Y = (tY : k) • 𝟙 Y)
    (hZ : θ.hom.app Z = (tZ : k) • 𝟙 Z) (g : Z ⟶ X ⊗ Y) :
    g ≫ (endCrossing rev X Y).hom =
      (((crossingUnit rev tX tY tZ)⁻¹ : kˣ) : k) • (g ≫ (β_ X Y).hom) := by
  cases rev
  · simp [endCrossing, crossingUnit]
  · have h := comp_doubleBraiding_of_twist hθ hX hY hZ g
    have h' : g ≫ (β_ X Y).hom =
        (((tZ * tX⁻¹ * tY⁻¹ : kˣ) : k) • g) ≫ (β_ Y X).inv := by
      rw [← h]
      simp
    change g ≫ (β_ Y X).inv = (((tZ * tX⁻¹ * tY⁻¹)⁻¹ : kˣ) : k) • (g ≫ (β_ X Y).hom)
    rw [h', Linear.smul_comp, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]

/-- A morphism out of `X ⊗ Y` preceded by the inverse of a chosen crossing of `X` and `Y` is
a unit multiple of the morphism preceded by the inverse of the braiding. -/
theorem endCrossing_inv_comp (hθ : IsTwist θ) (rev : Bool) {X Y Z : C} {tX tY tZ : kˣ}
    (hX : θ.hom.app X = (tX : k) • 𝟙 X) (hY : θ.hom.app Y = (tY : k) • 𝟙 Y)
    (hZ : θ.hom.app Z = (tZ : k) • 𝟙 Z) (f : X ⊗ Y ⟶ Z) :
    (endCrossing rev X Y).inv ≫ f =
      ((crossingUnit rev tX tY tZ : kˣ) : k) • ((β_ X Y).inv ≫ f) := by
  cases rev
  · simp [endCrossing, crossingUnit]
  · have h := doubleBraiding_comp_of_twist hθ hX hY hZ f
    change (β_ Y X).hom ≫ f = ((tZ * tX⁻¹ * tY⁻¹ : kˣ) : k) • ((β_ X Y).inv ≫ f)
    rw [← Linear.comp_smul, ← h, Iso.inv_hom_id_assoc]

/-- A morphism into `Y ⊗ X` followed by the inverse of a chosen crossing of `X` and `Y` is a
unit multiple of the morphism followed by the inverse of the braiding. -/
theorem comp_endCrossing_inv (hθ : IsTwist θ) (rev : Bool) {X Y Z : C} {tX tY tZ : kˣ}
    (hX : θ.hom.app X = (tX : k) • 𝟙 X) (hY : θ.hom.app Y = (tY : k) • 𝟙 Y)
    (hZ : θ.hom.app Z = (tZ : k) • 𝟙 Z) (g : Z ⟶ Y ⊗ X) :
    g ≫ (endCrossing rev X Y).inv =
      ((crossingUnit rev tX tY tZ : kˣ) : k) • (g ≫ (β_ X Y).inv) := by
  cases rev
  · simp [endCrossing, crossingUnit]
  · have h := comp_doubleBraiding_of_twist hθ hY hX hZ g
    have e : tZ * tY⁻¹ * tX⁻¹ = tZ * tX⁻¹ * tY⁻¹ := by
      rw [mul_assoc, mul_comm tY⁻¹, ← mul_assoc]
    rw [e] at h
    change g ≫ (β_ Y X).hom = ((tZ * tX⁻¹ * tY⁻¹ : kˣ) : k) • (g ≫ (β_ X Y).inv)
    rw [← Linear.smul_comp, ← h]
    simp

end Crossing

section Dumbbell

variable [RightRigidCategory C]

variable (k) {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)

/-- The inward dumbbell of a coloured tetrahedron with chosen crossings at its two ends: the
inward dumbbell of `CraneYetter.fifteenJ.inward`, with the braiding of its upper legs
replaced, when `up` holds, by the inverse of the braiding of the same legs in the opposite
order, and likewise the braiding of its lower legs when `lo` holds. -/
noncomputable def inwardOf (up lo : Bool) (τ : K.OrdTetrahedron) :
    S (c.face τ.face3) ⊗ S (c.face τ.face1) ⟶ S (c.face τ.face2) ⊗ S (c.face τ.face0) :=
  (endCrossing up (S (c.face τ.face3)) (S (c.face τ.face1))).hom ≫ B _ _ _ (c.minus τ) ≫
    splitting k (B _ _ _) (c.plus τ) ≫
    (endCrossing lo (S (c.face τ.face0)) (S (c.face τ.face2))).hom

/-- The outward dumbbell of a coloured tetrahedron with chosen crossings at its two ends:
the outward dumbbell of `CraneYetter.fifteenJ.outward`, made of the duals of the inverses of
the same two crossings as the inward dumbbell `CraneYetter.inwardOf`. -/
noncomputable def outwardOf (up lo : Bool) (τ : K.OrdTetrahedron) :
    (S (c.face τ.face3) ⊗ S (c.face τ.face1))ᘁ ⟶ (S (c.face τ.face2) ⊗ S (c.face τ.face0))ᘁ :=
  ((endCrossing up (S (c.face τ.face3)) (S (c.face τ.face1))).inv)ᘁ ≫
    (splitting k (B _ _ _) (c.minus τ))ᘁ ≫ (B _ _ _ (c.plus τ))ᘁ ≫
    ((endCrossing lo (S (c.face τ.face0)) (S (c.face τ.face2))).inv)ᘁ

omit [RightRigidCategory C] in
/-- With the braidings at both ends the inward dumbbell with chosen crossings is the inward
dumbbell of the 15j symbol. -/
theorem inwardOf_false_false (τ : K.OrdTetrahedron) :
    inwardOf k S B c false false τ = inward k S B c τ :=
  rfl

/-- With the braidings at both ends the outward dumbbell with chosen crossings is the
outward dumbbell of the 15j symbol. -/
theorem outwardOf_false_false (τ : K.OrdTetrahedron) :
    outwardOf k S B c false false τ = outward k S B c τ :=
  rfl

/-- The left mate of the outward dumbbell with chosen crossings: the inverse of the crossing
of the lower legs, the basis vector `plus τ`, the splitting of the basis vector `minus τ`
and the inverse of the crossing of the upper legs. -/
theorem leftAdjointMate_outwardOf (up lo : Bool) (τ : K.OrdTetrahedron) :
    (ᘁ(outwardOf k S B c up lo τ) :
        S (c.face τ.face2) ⊗ S (c.face τ.face0) ⟶ S (c.face τ.face3) ⊗ S (c.face τ.face1)) =
      ((endCrossing lo (S (c.face τ.face0)) (S (c.face τ.face2))).inv ≫ B _ _ _ (c.plus τ)) ≫
        splitting k (B _ _ _) (c.minus τ) ≫
        (endCrossing up (S (c.face τ.face3)) (S (c.face τ.face1))).inv := by
  unfold outwardOf
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    leftAdjointMate_rightAdjointMate]
  simp only [Category.assoc]

variable {k}

/-- The unit by which the chosen crossings multiply the inward dumbbell of a tetrahedron,
for twist scalars `t` on the labels: a factor `t(abc) t(acd) / t(τ)` when the crossing of
the upper legs is reversed and a factor `t(bcd) t(abd) / t(τ)` when the crossing of the
lower legs is reversed. -/
def dumbbellUnit (t : I → kˣ) (up lo : Bool) (τ : K.OrdTetrahedron) : kˣ :=
  (crossingUnit up (t (c.face τ.face3)) (t (c.face τ.face1)) (t (c.tet τ)))⁻¹ *
    (crossingUnit lo (t (c.face τ.face0)) (t (c.face τ.face2)) (t (c.tet τ)))⁻¹

variable [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [RightRigidCategory C] in
/-- For a twist that is a scalar on the object of every label, the inward dumbbell with
chosen crossings is a unit multiple of the inward dumbbell of the 15j symbol. -/
theorem inwardOf_eq (hθ : IsTwist θ) (t : I → kˣ)
    (ht : ∀ a, θ.hom.app (S a) = (t a : k) • 𝟙 (S a)) (up lo : Bool) (τ : K.OrdTetrahedron) :
    inwardOf k S B c up lo τ = (dumbbellUnit c t up lo τ : k) • inward k S B c τ := by
  have h1 := endCrossing_hom_comp hθ up (ht (c.face τ.face3)) (ht (c.face τ.face1))
    (ht (c.tet τ)) (B _ _ _ (c.minus τ))
  have h2 := comp_endCrossing_hom hθ lo (ht (c.face τ.face0)) (ht (c.face τ.face2))
    (ht (c.tet τ)) (splitting k (B _ _ _) (c.plus τ))
  unfold inwardOf inward dumbbellUnit
  rw [← Category.assoc, h1, h2, Linear.smul_comp, Linear.comp_smul, smul_smul, Units.val_mul]
  simp only [Category.assoc]

/-- For a twist that is a scalar on the object of every label, the left mate of the outward
dumbbell with chosen crossings is the inverse unit multiple of the left mate of the outward
dumbbell of the 15j symbol. -/
theorem leftAdjointMate_outwardOf_eq (hθ : IsTwist θ) (t : I → kˣ)
    (ht : ∀ a, θ.hom.app (S a) = (t a : k) • 𝟙 (S a)) (up lo : Bool) (τ : K.OrdTetrahedron) :
    (ᘁ(outwardOf k S B c up lo τ) :
        S (c.face τ.face2) ⊗ S (c.face τ.face0) ⟶ S (c.face τ.face3) ⊗ S (c.face τ.face1)) =
      (((dumbbellUnit c t up lo τ)⁻¹ : kˣ) : k) • (ᘁ(outward k S B c τ)) := by
  have h1 := endCrossing_inv_comp hθ lo (ht (c.face τ.face0)) (ht (c.face τ.face2))
    (ht (c.tet τ)) (B _ _ _ (c.plus τ))
  have h2 := comp_endCrossing_inv hθ up (ht (c.face τ.face3)) (ht (c.face τ.face1))
    (ht (c.tet τ)) (splitting k (B _ _ _) (c.minus τ))
  rw [leftAdjointMate_outwardOf, leftAdjointMate_outward, h1, h2]
  unfold dumbbellUnit
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv, inv_inv, inv_inv, Units.val_mul,
    mul_comm]
  simp only [Category.assoc]

end Dumbbell

section Symbol

variable [RightRigidCategory C] (k) (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
  {ι : I → I → I → Type*} (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)

open Classical in
/-- The symbol of a 4-simplex of a coloured complex with chosen crossings at the ends of the
dumbbells: `CraneYetter.fifteenJ.symbol` with the dumbbells `CraneYetter.inwardOf` and
`CraneYetter.outwardOf` in place of the inward and outward dumbbells. -/
noncomputable def symbolOf (up lo : Bool) (ξ : K.OrdFourSimplex) (positive : Prop) : k :=
  if positive then
    endScalar k (network θ (inwardOf k S B c up lo ξ.face4) (inwardOf k S B c up lo ξ.face2)
      (inwardOf k S B c up lo ξ.face0) (outwardOf k S B c up lo ξ.face3)
      (outwardOf k S B c up lo ξ.face1))
  else
    endScalar k (networkMirror θ (inwardOf k S B c up lo ξ.face1)
      (inwardOf k S B c up lo ξ.face3) (outwardOf k S B c up lo ξ.face0)
      (outwardOf k S B c up lo ξ.face2) (outwardOf k S B c up lo ξ.face4))

variable {k θ} [MonoidalPreadditive C] [MonoidalLinear k C]

open Classical in
/-- For a ribbon structure that is a scalar on the object of every label, the symbol of a
4-simplex with chosen crossings is the symbol with the braidings times the units of its
five dumbbells: those of the faces `ξ̂₄`, `ξ̂₂`, `ξ̂₀` and the inverses of those of `ξ̂₃`,
`ξ̂₁` for a positive 4-simplex, and the inverse of this product otherwise. -/
theorem symbolOf_eq (hθ : IsRibbon θ) (t : I → kˣ)
    (ht : ∀ a, θ.hom.app (S a) = (t a : k) • 𝟙 (S a)) (up lo : Bool) (ξ : K.OrdFourSimplex)
    (positive : Prop) :
    symbolOf k θ S B c up lo ξ positive =
      ((if positive then
          dumbbellUnit c t up lo ξ.face4 * dumbbellUnit c t up lo ξ.face2 *
            dumbbellUnit c t up lo ξ.face0 * (dumbbellUnit c t up lo ξ.face3)⁻¹ *
            (dumbbellUnit c t up lo ξ.face1)⁻¹
        else (dumbbellUnit c t up lo ξ.face4 * dumbbellUnit c t up lo ξ.face2 *
            dumbbellUnit c t up lo ξ.face0 * (dumbbellUnit c t up lo ξ.face3)⁻¹ *
            (dumbbellUnit c t up lo ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        fifteenJ.symbol k θ S B c ξ positive := by
  unfold symbolOf fifteenJ.symbol
  split_ifs with h
  · have hn := network_smul k θ (dumbbellUnit c t up lo ξ.face4 : k)
      (dumbbellUnit c t up lo ξ.face2 : k) (dumbbellUnit c t up lo ξ.face0 : k)
      (((dumbbellUnit c t up lo ξ.face3)⁻¹ : kˣ) : k)
      (((dumbbellUnit c t up lo ξ.face1)⁻¹ : kˣ) : k)
      (inwardOf_eq S B c hθ.1 t ht up lo ξ.face4) (inwardOf_eq S B c hθ.1 t ht up lo ξ.face2)
      (inwardOf_eq S B c hθ.1 t ht up lo ξ.face0)
      (leftAdjointMate_outwardOf_eq S B c hθ.1 t ht up lo ξ.face3)
      (leftAdjointMate_outwardOf_eq S B c hθ.1 t ht up lo ξ.face1)
    refine (congrArg (endScalar k) hn).trans ?_
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      endScalar_units_smul]
  · have hn := networkMirror_smul k hθ (dumbbellUnit c t up lo ξ.face1 : k)
      (dumbbellUnit c t up lo ξ.face3 : k) (((dumbbellUnit c t up lo ξ.face0)⁻¹ : kˣ) : k)
      (((dumbbellUnit c t up lo ξ.face2)⁻¹ : kˣ) : k)
      (((dumbbellUnit c t up lo ξ.face4)⁻¹ : kˣ) : k)
      (inwardOf_eq S B c hθ.1 t ht up lo ξ.face1) (inwardOf_eq S B c hθ.1 t ht up lo ξ.face3)
      (leftAdjointMate_outwardOf_eq S B c hθ.1 t ht up lo ξ.face0)
      (leftAdjointMate_outwardOf_eq S B c hθ.1 t ht up lo ξ.face2)
      (leftAdjointMate_outwardOf_eq S B c hθ.1 t ht up lo ξ.face4)
    refine (congrArg (endScalar k) hn).trans ?_
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      endScalar_units_smul]
    congr 2
    simp only [mul_inv, inv_inv]
    rw [mul_comm (dumbbellUnit c t up lo ξ.face1) (dumbbellUnit c t up lo ξ.face3)]
    simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The choice of the crossings at the ends of the dumbbells is harmless. Over an oriented
triangulation of dimension four, with `P` the set of the 4-simplices of sign `1`, for a
ribbon structure that is a scalar on the object of every label: the product of the symbols
of the 4-simplices, taken as positive on `P`, is the same with the braiding or with the
inverse of the opposite braiding at the upper ends of all dumbbells, and at their lower
ends. Every tetrahedron is as often an inward dumbbell as an outward one, and the units by
which its two dumbbells change are inverse to each other. -/
theorem finprod_symbolOf {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (oT : T.Orientation 4) (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι) (hθ : IsRibbon θ)
    (t : I → kˣ) (ht : ∀ a, θ.hom.app (S a) = (t a : k) • 𝟙 (S a)) (up lo : Bool) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbolOf k θ S B c up lo ξ (ξ ∈ P) =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        fifteenJ.symbol k θ S B c ξ (ξ ∈ P) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  simp_rw [symbolOf_eq S B c hθ t ht]
  have h := congrArg (Units.coeHom k)
    (finprod_dumbbell_eq_one oT P hP (dumbbellUnit c t up lo))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  change (∏ᶠ ξ, Units.coeHom k _) * _ = _
  rw [h, one_mul]

/-- The choice of the crossings at the ends of the dumbbells is harmless for the 15j symbols
of an oriented triangulation of dimension four: for a ribbon structure of a semisimple
category that is a scalar on the object of every label, the product of the 15j symbols of
the 4-simplices is the product of the symbols with the braiding or the inverse of the
opposite braiding at the upper ends of all dumbbells, and at their lower ends. -/
theorem finprod_fifteenJ_eq_finprod_symbolOf [IsSemisimple C] {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} (oT : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι) (hθ : IsRibbon θ)
    (t : I → kˣ) (ht : ∀ a, θ.hom.app (S a) = (t a : k) • 𝟙 (S a)) (up lo : Bool) :
    ∏ᶠ ξ, fifteenJ k θ S B oT c ξ =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbolOf k θ S B c up lo ξ
          (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1) := by
  simp_rw [fifteenJ_eq_symbol S B hθ]
  exact (finprod_symbolOf S B oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl) c
    hθ t ht up lo).symm

end Symbol

end CraneYetter
