/-
The generalised 15j symbol in the pointed category of a bicharacter.
-/
import Canon.Lemmas.CraneYetter.PointedBasis
import Canon.Lemmas.CraneYetter.Unit
import Canon.Lemmas.TensorCat.PointedExamples

/-!
# The 15j symbol of a pointed category

In the pointed category of a bicharacter `b` on an abelian group `G` over a field, with the
object of degree `g` on the label `g`, every morphism is a scalar. A basis of a coupling
space has one member when the degrees add up and none otherwise, a colouring is a 2-cocycle
on the triangles, the inward dumbbell of a tetrahedron and the left mate of the outward one
are inverse scalars, and the 15j symbol of a positive 4-simplex `0 < 1 < 2 < 3 < 4` is the
product of the scalars of its dumbbells, of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` of
the strand of the triangle `123` with the right legs of the dumbbell of `0134`, and of a
dimension; for a negative 4-simplex and a ribbon structure the dumbbells and the crossings
are inverted.

* `CraneYetter.scalar_network`, `CraneYetter.scalar_networkMirror`: the scalars of the
  closed network and of its mirror image.
* `CraneYetter.fifteenJ_pointed`: the 15j symbol.
* `CraneYetter.finprod_symbol_pointed`: the product of the 15j symbols over an oriented
  triangulation, in which the dumbbells cancel.
* `CraneYetter.crossing_eq_pointed`, `CraneYetter.finprod_crossing_pointed`: the crossing
  `b(g₀₁₂, g₂₃₄)` and the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` differ by crossings of the
  upper legs of the tetrahedra, which cancel over an oriented triangulation.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex fifteenJ

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

section Network

variable (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : Pointed b}

/-- The scalar of the closed network in the pointed category: the product of the scalars of
the three morphisms and of the left mates of the two morphisms of dual objects, the
crossings `b(X₁₂₃, X₀₃₄)` and `b(X₁₂₃, X₁₃₄)⁻¹` and the dimension of the object traced. -/
theorem scalar_network (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ)
    (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) :
    endScalar k (network θ u₄ u₂ u₀ d₃ d₁) =
      Pointed.scalar u₄ * Pointed.scalar u₂ * Pointed.scalar u₀ *
        Pointed.scalar (ᘁd₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) *
        Pointed.scalar (ᘁd₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) *
        ((b.toFun X₁₂₃.deg X₀₃₄.deg * (b.toFun X₁₂₃.deg X₁₃₄.deg)⁻¹ : kˣ) : k) *
        ribbonScalarDim k θ (X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄) := by
  unfold ribbonScalarDim network
  rw [Pointed.endScalar_eq_scalar, Pointed.endScalar_ribbonDim, Pointed.scalar_ribbonTrace]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight,
    Pointed.scalar_associator_hom, Pointed.scalar_associator_inv, Pointed.scalar_braiding_hom,
    Pointed.scalar_braiding_inv, Units.val_mul]
  ring

/-- The scalar of the mirror image of the closed network in the pointed category, for a
ribbon structure: the product of the scalars of the two morphisms and of the left mates of
the three morphisms of dual objects, the inverses `b(X₁₂₃, X₁₃₄)` and `b(X₁₂₃, X₀₃₄)⁻¹` of
the crossings of the network and the dimension of the object `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`. -/
theorem scalar_networkMirror (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) :
    endScalar k (networkMirror θ u₁ u₃ d₀ d₂ d₄) =
      Pointed.scalar u₁ * Pointed.scalar u₃ *
        Pointed.scalar (ᘁd₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) *
        Pointed.scalar (ᘁd₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) *
        Pointed.scalar (ᘁd₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) *
        (((b.toFun X₁₂₃.deg X₀₃₄.deg * (b.toFun X₁₂₃.deg X₁₃₄.deg)⁻¹)⁻¹ : kˣ) : k) *
        ribbonScalarDim k θ (X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄) := by
  rw [networkMirror_eq θ hθ]
  unfold ribbonScalarDim
  rw [Pointed.endScalar_eq_scalar, Pointed.endScalar_ribbonDim, Pointed.scalar_ribbonTrace]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight,
    Pointed.scalar_associator_hom, Pointed.scalar_associator_inv, Pointed.scalar_braiding_hom,
    Pointed.scalar_braiding_inv, mul_one, Units.val_mul, mul_inv, inv_inv]
  ring

end Network

section Family

variable {ι : G → G → G → Type*}
  (B : ∀ x y z : G, Module.Basis (ι x y z) k
    ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K G ι)

/-- The inward dumbbell followed by the left mate of the outward dumbbell of a tetrahedron
has scalar `1`. -/
theorem scalar_inward_mul_scalar_outward (τ : K.OrdTetrahedron) :
    Pointed.scalar (inward k Pointed.mk B c τ) *
        Pointed.scalar (ᘁ(outward k Pointed.mk B c τ) :
          (Pointed.mk (c.face τ.face2) : Pointed b) ⊗ Pointed.mk (c.face τ.face0) ⟶
            Pointed.mk (c.face τ.face3) ⊗ Pointed.mk (c.face τ.face1)) =
      1 := by
  have := fun x y z => subsingleton_index_pointed (B x y z)
  exact congrArg Pointed.scalar (inward_comp_outward k Pointed.mk B c
    (fun x y z i => isIso_of_ne_zero_pointed ((B x y z).ne_zero i)) τ)

/-- The scalar of the inward dumbbell of a tetrahedron, a unit of the field. -/
noncomputable def pointedRatio (τ : K.OrdTetrahedron) : kˣ :=
  Units.mk0 (Pointed.scalar (inward k Pointed.mk B c τ))
    (left_ne_zero_of_mul_eq_one (scalar_inward_mul_scalar_outward B c τ))

/-- The scalar of the inward dumbbell. -/
theorem scalar_inward (τ : K.OrdTetrahedron) :
    Pointed.scalar (inward k Pointed.mk B c τ) = (pointedRatio B c τ : k) :=
  rfl

/-- The scalar of the left mate of the outward dumbbell is the inverse of the scalar of the
inward one. -/
theorem scalar_outward (τ : K.OrdTetrahedron) :
    Pointed.scalar (ᘁ(outward k Pointed.mk B c τ) :
        (Pointed.mk (c.face τ.face2) : Pointed b) ⊗ Pointed.mk (c.face τ.face0) ⟶
          Pointed.mk (c.face τ.face3) ⊗ Pointed.mk (c.face τ.face1)) =
      (((pointedRatio B c τ)⁻¹ : kˣ) : k) := by
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right (scalar_inward_mul_scalar_outward B c τ)

/-- The crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` of a 4-simplex `0 < 1 < 2 < 3 < 4`: the
strand of the triangle `123` passes over the right legs of the dumbbell of the tetrahedron
`0134`. -/
def strandCrossing (b : Bicharacter G k) (c : Colouring K G ι) (ξ : K.OrdFourSimplex) : kˣ :=
  b.toFun (c.face ξ.face0.face3) (c.face ξ.face2.face1) *
    (b.toFun (c.face ξ.face0.face3) (c.face ξ.face0.face1))⁻¹

open Classical in
/-- The 15j symbol of the pointed category with a ribbon structure, for a 4-simplex
`0 < 1 < 2 < 3 < 4`: the product of the scalars of the inward dumbbells of the tetrahedra
`0123`, `0134`, `1234`, of the inverse scalars of those of `0124`, `0234`, of the crossings
`b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` and of the dimension of the object of degree
`g₀₁₂ + g₀₂₃ + g₀₃₄`; for a 4-simplex that is not positive the dumbbells and the crossings
are inverted. -/
theorem fifteenJ_pointed {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hθ : IsRibbon θ)
    (ξ : K.OrdFourSimplex) (positive : Prop) :
    fifteenJ.symbol k θ Pointed.mk B c ξ positive =
      ((if positive then
          pointedRatio B c ξ.face4 * pointedRatio B c ξ.face2 * pointedRatio B c ξ.face0 *
            (pointedRatio B c ξ.face3)⁻¹ * (pointedRatio B c ξ.face1)⁻¹
        else (pointedRatio B c ξ.face4 * pointedRatio B c ξ.face2 * pointedRatio B c ξ.face0 *
            (pointedRatio B c ξ.face3)⁻¹ * (pointedRatio B c ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        (((if positive then strandCrossing b c ξ else (strandCrossing b c ξ)⁻¹ : kˣ) : k) *
        ribbonScalarDim k θ ((Pointed.mk (c.face ξ.face4.face3) : Pointed b) ⊗
          Pointed.mk (c.face ξ.face4.face1) ⊗ Pointed.mk (c.face ξ.face2.face1))) := by
  unfold fifteenJ.symbol
  split_ifs with h
  · refine (scalar_network θ _ _ _ _ _).trans ?_
    change (pointedRatio B c ξ.face4 : k) * (pointedRatio B c ξ.face2 : k) *
        (pointedRatio B c ξ.face0 : k) *
        Pointed.scalar (ᘁ(outward k Pointed.mk B c ξ.face3) :
          (Pointed.mk (c.face ξ.face3.face2) : Pointed b) ⊗ Pointed.mk (c.face ξ.face3.face0) ⟶
            Pointed.mk (c.face ξ.face3.face3) ⊗ Pointed.mk (c.face ξ.face3.face1)) *
        Pointed.scalar (ᘁ(outward k Pointed.mk B c ξ.face1) :
          (Pointed.mk (c.face ξ.face1.face2) : Pointed b) ⊗ Pointed.mk (c.face ξ.face1.face0) ⟶
            Pointed.mk (c.face ξ.face1.face3) ⊗ Pointed.mk (c.face ξ.face1.face1)) *
        ((strandCrossing b c ξ : kˣ) : k) *
        ribbonScalarDim k θ ((Pointed.mk (c.face ξ.face4.face3) : Pointed b) ⊗
          Pointed.mk (c.face ξ.face4.face1) ⊗ Pointed.mk (c.face ξ.face2.face1)) = _
    rw [scalar_outward, scalar_outward]
    push_cast
    ring
  · refine (scalar_networkMirror θ hθ _ _ _ _ _).trans ?_
    change (pointedRatio B c ξ.face1 : k) * (pointedRatio B c ξ.face3 : k) *
        Pointed.scalar (ᘁ(outward k Pointed.mk B c ξ.face0) :
          (Pointed.mk (c.face ξ.face0.face2) : Pointed b) ⊗ Pointed.mk (c.face ξ.face0.face0) ⟶
            Pointed.mk (c.face ξ.face0.face3) ⊗ Pointed.mk (c.face ξ.face0.face1)) *
        Pointed.scalar (ᘁ(outward k Pointed.mk B c ξ.face2) :
          (Pointed.mk (c.face ξ.face2.face2) : Pointed b) ⊗ Pointed.mk (c.face ξ.face2.face0) ⟶
            Pointed.mk (c.face ξ.face2.face3) ⊗ Pointed.mk (c.face ξ.face2.face1)) *
        Pointed.scalar (ᘁ(outward k Pointed.mk B c ξ.face4) :
          (Pointed.mk (c.face ξ.face4.face2) : Pointed b) ⊗ Pointed.mk (c.face ξ.face4.face0) ⟶
            Pointed.mk (c.face ξ.face4.face3) ⊗ Pointed.mk (c.face ξ.face4.face1)) *
        (((strandCrossing b c ξ)⁻¹ : kˣ) : k) *
        ribbonScalarDim k θ ((Pointed.mk (c.face ξ.face4.face3) : Pointed b) ⊗
          Pointed.mk (c.face ξ.face4.face1) ⊗ Pointed.mk (c.face ξ.face2.face1)) = _
    rw [scalar_outward, scalar_outward, scalar_outward]
    push_cast
    simp only [mul_inv, inv_inv]
    ring

/-- Over an oriented triangulation of dimension four, with `P` the set of the 4-simplices of
sign `1`, the dumbbells cancel in the product of the symbols of the pointed category with a
ribbon structure, taken as positive on `P`: what remains is the product of the crossings
`b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹`, inverted on the 4-simplices outside `P`, and of the
dimensions. -/
theorem finprod_symbol_pointed {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (oT : T.Orientation 4) (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex G ι)
    {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hθ : IsRibbon θ) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        fifteenJ.symbol k θ Pointed.mk B c ξ (ξ ∈ P) =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        (((open Classical in
            if ξ ∈ P then strandCrossing b c ξ else (strandCrossing b c ξ)⁻¹ : kˣ) : k) *
          ribbonScalarDim k θ ((Pointed.mk (c.face ξ.face4.face3) : Pointed b) ⊗
            Pointed.mk (c.face ξ.face4.face1) ⊗ Pointed.mk (c.face ξ.face2.face1))) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  simp_rw [fifteenJ_pointed B c hθ]
  have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT P hP (pointedRatio B c))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  change (∏ᶠ ξ, Units.coeHom k _) * _ = _
  rw [h, one_mul]

/-- The crossing `b(g{a,b,c}, g{a,c,d})` of the two upper legs of the inward dumbbell of a
tetrahedron `a < b < c < d`. -/
def upperCrossing (b : Bicharacter G k) (c : Colouring K G ι) (τ : K.OrdTetrahedron) : kˣ :=
  b.toFun (c.face τ.face3) (c.face τ.face1)

/-- A product of six factors in a commutative group, rearranged. -/
theorem mul_rearrange_six {A : Type*} [CommGroup A] (x y z p q r : A) :
    x * y * z⁻¹ * (p * q⁻¹) = p * y * r * q⁻¹ * z⁻¹ * (x * r⁻¹) := by
  have h : p * y * r * q⁻¹ * z⁻¹ * (x * r⁻¹) = r * r⁻¹ * (x * y * z⁻¹ * (p * q⁻¹)) := by
    ac_rfl
  rw [h, mul_inv_cancel, one_mul]

include B in
/-- The crossing `b(g₀₁₂, g₂₃₄)` of a 4-simplex `0 < 1 < 2 < 3 < 4`, for the 2-cocycle `g`
of a colouring, is the product of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` and of the
crossings of the upper legs of the tetrahedra `0123`, `0134`, `1234`, divided by those of
`0124`, `0234`. -/
theorem crossing_eq_pointed (ξ : K.OrdFourSimplex) :
    b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0) =
      upperCrossing b c ξ.face4 * upperCrossing b c ξ.face2 * upperCrossing b c ξ.face0 *
        (upperCrossing b c ξ.face3)⁻¹ * (upperCrossing b c ξ.face1)⁻¹ *
        strandCrossing b c ξ := by
  have h1 : c.face ξ.face0.face0 + c.face ξ.face3.face1 =
      c.face ξ.face2.face1 + c.face ξ.face4.face1 := face_add_face_pointed B c ξ.face1
  have h4 : c.face ξ.face0.face3 + c.face ξ.face2.face3 =
      c.face ξ.face4.face1 + c.face ξ.face4.face3 := face_add_face_pointed B c ξ.face4
  have e234 : c.face ξ.face0.face0 =
      c.face ξ.face2.face1 + c.face ξ.face4.face1 + -c.face ξ.face3.face1 := by
    rw [← h1]; abel
  have e012 : c.face ξ.face4.face3 =
      c.face ξ.face0.face3 + c.face ξ.face2.face3 + -c.face ξ.face4.face1 := by
    rw [h4]; abel
  have key : b.toFun (c.face ξ.face4.face3) (c.face ξ.face2.face1) =
      b.toFun (c.face ξ.face0.face3) (c.face ξ.face2.face1) *
        b.toFun (c.face ξ.face2.face3) (c.face ξ.face2.face1) *
        (b.toFun (c.face ξ.face4.face1) (c.face ξ.face2.face1))⁻¹ := by
    conv_lhs => rw [e012]
    rw [b.map_add_left, b.map_add_left, b.neg_left]
  conv_lhs => rw [e234]
  rw [b.map_add_right, b.map_add_right, b.neg_right, key, mul_assoc]
  exact mul_rearrange_six _ _ _ _ _ _

open Classical in
include B in
/-- Over an oriented triangulation of dimension four, with `P` the set of the 4-simplices of
sign `1`, the product of the crossings `b(g₀₁₂, g₂₃₄)`, inverted on the 4-simplices outside
`P`, is the product of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹`, inverted outside `P`:
the crossings of the upper legs of the tetrahedra cancel. -/
theorem finprod_crossing_pointed {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (oT : T.Orientation 4) (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex G ι) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        (if ξ ∈ P then b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0)
          else (b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0))⁻¹) =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        (if ξ ∈ P then strandCrossing b c ξ else (strandCrossing b c ξ)⁻¹) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  have h := finprod_dumbbell_eq_one oT P hP (upperCrossing b c)
  conv_rhs => rw [← one_mul (finprod _), ← h]
  rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finprod_congr fun ξ => ?_
  rw [crossing_eq_pointed B c ξ]
  split_ifs
  · rfl
  · rw [mul_inv]

end Family

end CraneYetter
