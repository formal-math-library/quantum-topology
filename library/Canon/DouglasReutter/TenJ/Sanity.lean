import Canon.DouglasReutter.TenJ
import Canon.Lemmas.Bicategory.GradedWords.Pentagon
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.RootBichar
import Canon.Lemmas.Bicategory.GradedWords.SignBichar
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.DouglasReutter.ConstLinePentagon
import Canon.Lemmas.DouglasReutter.LineState
import Canon.Lemmas.DouglasReutter.PentagonLinear
import Canon.Lemmas.DouglasReutter.QuarterChar
import Canon.Lemmas.DouglasReutter.SimplexBoundary
import Canon.Lemmas.DouglasReutter.TwistedLineState
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the 10j symbol

The 10j symbol `DouglasReutter.State.tenJOfSign` of a state at a 4-simplex is tested as follows, for
both signs of the 4-simplex.

* Values and linearity.  In every prefusion 2-category with a pivotal structure the symbol of
  either sign is the trace of the pentagonator endomorphism of its five 2-morphisms; scalars
  come out of the five arguments as their product, sums split, and the symbol vanishes on a
  zero 2-morphism.  In a spherical 2-category the front 2-spherical trace gives the same
  symbol as the back one.
* The 2-category of words of finite sets graded by a finite abelian group `G`, with the
  interchangers of a bicharacter `c` (`GradedWords.semistrict c`) and its pivotal structure
  (`GradedWords.pivotal c`): the delooping of the braided category of `G`-graded vector spaces.
  For a state whose 1-morphisms have exactly one multi-index each, such as the lines of the
  elements of `G`, every associator state space has at most one entry, and the 10j symbol is
  the product of the entries of its five 2-morphisms and of the scalar
  `c (deg [234]) (deg [012])` of the interchanger, for a 4-simplex whose orientation agrees
  with the order of its vertices, and of the inverse of this scalar for the other orientation.
* The state that labels every triangle with the line of one element `g`: its associator state
  spaces contain the identity matrices, and on these the 10j symbols of the two signs are
  `c g g` and `(c g g)⁻¹`.  For the sign bicharacter of the group of order two, the braiding of
  fermions, both are `-1`; for a bicharacter with `c g g` of order four they differ.  So the
  symbol sees the interchanger and tells the two signs apart.  On the identity matrices of
  whichever associator state space the sign assigns to a face, the symbol of sign `+1` is `i`
  and that of sign `-1` is `-i`: this fixes which sign goes with the interchanger and which
  with its inverse.
* The spherical pivotal structures twisted by a character `χ` with `χ ^ 4 = 1`, in which the
  line of `g` has the dimension `χ g ^ 2`: the symbol is then the product of the dimensions of
  the three lines of the source word and of `c g g`, so it is the 2-spherical trace and not
  the scalar by which the pentagonator endomorphism acts.
-/

namespace DouglasReutter.TenJSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe w' w v u u₁

section Linear

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (Γ : State M K)
  (ξ : K.OrdFourSimplex)

/-- The value of the 10j symbol of a 4-simplex of sign `+1` on five 2-morphisms: the
2-spherical trace, as a scalar, of their pentagonator endomorphism. -/
theorem tenJ_true_apply (a₀ : Γ.AssocSpace true ξ.face0) (b₁ : Γ.AssocSpace false ξ.face1)
    (a₂ : Γ.AssocSpace true ξ.face2) (b₃ : Γ.AssocSpace false ξ.face3)
    (a₄ : Γ.AssocSpace true ξ.face4) :
    Γ.tenJOfSign h S ξ true a₀ b₁ a₂ b₃ a₄ =
      h.endUnitEquiv (S.backTrace (pentagonPos M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0)
        (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2)
        (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
        (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).hom
        a₄ a₂ a₀ b₃ b₁)) :=
  rfl

/-- The value of the 10j symbol of a 4-simplex of sign `-1` on five 2-morphisms: the
2-spherical trace, as a scalar, of their pentagonator endomorphism. -/
theorem tenJ_false_apply (b₀ : Γ.AssocSpace false ξ.face0) (a₁ : Γ.AssocSpace true ξ.face1)
    (b₂ : Γ.AssocSpace false ξ.face2) (a₃ : Γ.AssocSpace true ξ.face3)
    (b₄ : Γ.AssocSpace false ξ.face4) :
    Γ.tenJOfSign h S ξ false b₀ a₁ b₂ a₃ b₄ =
      h.endUnitEquiv (S.backTrace (pentagonNeg M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0)
        (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2)
        (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
        (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).inv
        a₁ a₃ b₀ b₂ b₄)) :=
  rfl

/-- In a spherical 2-category the 10j symbol of a 4-simplex of sign `+1` is also the front
2-spherical trace, as a scalar, of the pentagonator endomorphism: the choice of the back trace
in the definition does not matter. -/
theorem tenJ_true_eq_frontTrace (hS : S.IsSpherical) (a₀ : Γ.AssocSpace true ξ.face0)
    (b₁ : Γ.AssocSpace false ξ.face1) (a₂ : Γ.AssocSpace true ξ.face2)
    (b₃ : Γ.AssocSpace false ξ.face3)
    (a₄ : Γ.AssocSpace true ξ.face4) :
    Γ.tenJOfSign h S ξ true a₀ b₁ a₂ b₃ a₄ =
      h.endUnitEquiv (S.frontTrace (pentagonPos M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0)
        (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2)
        (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
        (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).hom
        a₄ a₂ a₀ b₃ b₁)) := by
  rw [hS.frontTrace_eq_backTrace]
  rfl

/-- In a spherical 2-category the 10j symbol of a 4-simplex of sign `-1` is also the front
2-spherical trace, as a scalar, of the pentagonator endomorphism. -/
theorem tenJ_false_eq_frontTrace (hS : S.IsSpherical) (b₀ : Γ.AssocSpace false ξ.face0)
    (a₁ : Γ.AssocSpace true ξ.face1) (b₂ : Γ.AssocSpace false ξ.face2)
    (a₃ : Γ.AssocSpace true ξ.face3)
    (b₄ : Γ.AssocSpace false ξ.face4) :
    Γ.tenJOfSign h S ξ false b₀ a₁ b₂ a₃ b₄ =
      h.endUnitEquiv (S.frontTrace (pentagonNeg M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0)
        (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2)
        (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
        (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).inv
        a₁ a₃ b₀ b₂ b₄)) := by
  rw [hS.frontTrace_eq_backTrace]
  rfl

/-- The 10j symbol is homogeneous in each of its five 2-morphisms: scalars come out as their
product. -/
theorem tenJ_smul (ε : Bool) (r₀ r₁ r₂ r₃ r₄ : k) (x₀ : Γ.AssocSpace ε ξ.face0)
    (x₁ : Γ.AssocSpace (!ε) ξ.face1) (x₂ : Γ.AssocSpace ε ξ.face2)
    (x₃ : Γ.AssocSpace (!ε) ξ.face3) (x₄ : Γ.AssocSpace ε ξ.face4) :
    Γ.tenJOfSign h S ξ ε (r₀ • x₀) (r₁ • x₁) (r₂ • x₂) (r₃ • x₃) (r₄ • x₄) =
      r₀ * r₁ * r₂ * r₃ * r₄ * Γ.tenJOfSign h S ξ ε x₀ x₁ x₂ x₃ x₄ := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The 10j symbol is additive in the 2-morphism of the face `1234`. -/
theorem tenJ_add₀ (ε : Bool) (x₀ y₀ : Γ.AssocSpace ε ξ.face0)
    (x₁ : Γ.AssocSpace (!ε) ξ.face1) (x₂ : Γ.AssocSpace ε ξ.face2)
    (x₃ : Γ.AssocSpace (!ε) ξ.face3) (x₄ : Γ.AssocSpace ε ξ.face4) :
    Γ.tenJOfSign h S ξ ε (x₀ + y₀) x₁ x₂ x₃ x₄ =
      Γ.tenJOfSign h S ξ ε x₀ x₁ x₂ x₃ x₄ + Γ.tenJOfSign h S ξ ε y₀ x₁ x₂ x₃ x₄ := by
  simp only [map_add, LinearMap.add_apply]

/-- The 10j symbol is additive in the 2-morphism of the face `0123`. -/
theorem tenJ_add₄ (ε : Bool) (x₀ : Γ.AssocSpace ε ξ.face0)
    (x₁ : Γ.AssocSpace (!ε) ξ.face1) (x₂ : Γ.AssocSpace ε ξ.face2)
    (x₃ : Γ.AssocSpace (!ε) ξ.face3) (x₄ y₄ : Γ.AssocSpace ε ξ.face4) :
    Γ.tenJOfSign h S ξ ε x₀ x₁ x₂ x₃ (x₄ + y₄) =
      Γ.tenJOfSign h S ξ ε x₀ x₁ x₂ x₃ x₄ + Γ.tenJOfSign h S ξ ε x₀ x₁ x₂ x₃ y₄ :=
  map_add _ _ _

/-- The 10j symbol vanishes when the 2-morphism of the face `0234` is zero. -/
theorem tenJ_zero₁ (ε : Bool) (x₀ : Γ.AssocSpace ε ξ.face0) (x₂ : Γ.AssocSpace ε ξ.face2)
    (x₃ : Γ.AssocSpace (!ε) ξ.face3) (x₄ : Γ.AssocSpace ε ξ.face4) :
    Γ.tenJOfSign h S ξ ε x₀ 0 x₂ x₃ x₄ = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

end Linear

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (c : Bichar G k) {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- In the 2-category of words, for a state whose 1-morphisms have exactly one multi-index
each, the multi-index `x t` at the triangle `t`, the 10j symbol of a positive 4-simplex is the
product of the entries of its five 2-morphisms and of the value of the bicharacter at the
degrees of the multi-indices of the triangles `234` and `012`. -/
theorem tenJ_true_of_Ix_eq_singleton (Γ : State (semistrict c) K) (ξ : K.OrdFourSimplex)
    {x : K.OrdTriangle → List (G × ℕ)} (hx : ∀ t, Ix (Word.letters (Γ.hom t)) = {x t})
    (a₄ : Γ.AssocSpace true ξ.face4) (a₂ : Γ.AssocSpace true ξ.face2)
    (a₀ : Γ.AssocSpace true ξ.face0)
    (b₃ : Γ.AssocSpace false ξ.face3) (b₁ : Γ.AssocSpace false ξ.face1) :
    Γ.tenJOfSign h (pivotal c) ξ true a₀ b₁ a₂ b₃ a₄ =
      Hom.toFun a₄ (x ξ.face4.face3 ++ x ξ.face4.face1) (x ξ.face4.face0 ++ x ξ.face4.face2) *
        Hom.toFun a₂ (x ξ.face2.face3 ++ x ξ.face2.face1) (x ξ.face2.face0 ++ x ξ.face2.face2) *
        Hom.toFun a₀ (x ξ.face0.face3 ++ x ξ.face0.face1) (x ξ.face0.face0 ++ x ξ.face0.face2) *
        Hom.toFun b₃ (x ξ.face3.face0 ++ x ξ.face3.face2) (x ξ.face3.face3 ++ x ξ.face3.face1) *
        c (deg (x ξ.face0.face0)) (deg (x ξ.face4.face3)) *
        Hom.toFun b₁ (x ξ.face1.face0 ++ x ξ.face1.face2) (x ξ.face1.face3 ++ x ξ.face1.face1) :=
  endUnitEquiv_backTrace_pentagonPos c
    (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom
    ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom
    ξ.face3.face1) (Γ.hom ξ.face1.face1) (hx ξ.face4.face3) (hx ξ.face4.face0) (hx ξ.face0.face0)
    (hx ξ.face4.face2) (hx ξ.face4.face1) (hx ξ.face0.face2) (hx ξ.face0.face1) (hx ξ.face2.face2)
    (hx ξ.face3.face1) (hx ξ.face1.face1)
    h a₄ a₂ a₀ b₃ b₁

/-- In the 2-category of words, for a state whose 1-morphisms have exactly one multi-index
each, the multi-index `x t` at the triangle `t`, the 10j symbol of a negative 4-simplex is the
product of the entries of its five 2-morphisms and of the inverse of the value of the
bicharacter at the degrees of the multi-indices of the triangles `234` and `012`. -/
theorem tenJ_false_of_Ix_eq_singleton (Γ : State (semistrict c) K) (ξ : K.OrdFourSimplex)
    {x : K.OrdTriangle → List (G × ℕ)} (hx : ∀ t, Ix (Word.letters (Γ.hom t)) = {x t})
    (a₁ : Γ.AssocSpace true ξ.face1) (a₃ : Γ.AssocSpace true ξ.face3)
    (b₀ : Γ.AssocSpace false ξ.face0)
    (b₂ : Γ.AssocSpace false ξ.face2) (b₄ : Γ.AssocSpace false ξ.face4) :
    Γ.tenJOfSign h (pivotal c) ξ false b₀ a₁ b₂ a₃ b₄ =
      Hom.toFun a₁ (x ξ.face1.face3 ++ x ξ.face1.face1) (x ξ.face1.face0 ++ x ξ.face1.face2) *
        (c (deg (x ξ.face0.face0)) (deg (x ξ.face4.face3)))⁻¹ *
        Hom.toFun a₃ (x ξ.face3.face3 ++ x ξ.face3.face1) (x ξ.face3.face0 ++ x ξ.face3.face2) *
        Hom.toFun b₀ (x ξ.face0.face0 ++ x ξ.face0.face2) (x ξ.face0.face3 ++ x ξ.face0.face1) *
        Hom.toFun b₂ (x ξ.face2.face0 ++ x ξ.face2.face2) (x ξ.face2.face3 ++ x ξ.face2.face1) *
        Hom.toFun b₄ (x ξ.face4.face0 ++ x ξ.face4.face2) (x ξ.face4.face3 ++ x ξ.face4.face1) :=
  endUnitEquiv_backTrace_pentagonNeg c
    (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom
    ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom
    ξ.face3.face1) (Γ.hom ξ.face1.face1) (hx ξ.face4.face3) (hx ξ.face4.face0) (hx ξ.face0.face0)
    (hx ξ.face4.face2) (hx ξ.face4.face1) (hx ξ.face0.face2) (hx ξ.face0.face1) (hx ξ.face2.face2)
    (hx ξ.face3.face1) (hx ξ.face1.face1)
    h a₁ a₃ b₀ b₂ b₄

/-- The 10j symbol of a line state at a positive 4-simplex: the product of the entries of the
five 2-morphisms and of the value of the bicharacter at the labels of the triangles `234` and
`012`. -/
theorem tenJ_true_lineState (g : K.OrdTriangle → G) (ξ : K.OrdFourSimplex)
    (a₄ : (lineState c K g).AssocSpace true ξ.face4)
    (a₂ : (lineState c K g).AssocSpace true ξ.face2)
    (a₀ : (lineState c K g).AssocSpace true ξ.face0)
    (b₃ : (lineState c K g).AssocSpace false ξ.face3)
    (b₁ : (lineState c K g).AssocSpace false ξ.face1) :
    (lineState c K g).tenJOfSign h (pivotal c) ξ true a₀ b₁ a₂ b₃ a₄ =
      Hom.toFun a₄ [(g ξ.face4.face3, 0), (g ξ.face4.face1, 0)]
          [(g ξ.face4.face0, 0), (g ξ.face4.face2, 0)] *
        Hom.toFun a₂ [(g ξ.face2.face3, 0), (g ξ.face2.face1, 0)]
          [(g ξ.face2.face0, 0), (g ξ.face2.face2, 0)] *
        Hom.toFun a₀ [(g ξ.face0.face3, 0), (g ξ.face0.face1, 0)]
          [(g ξ.face0.face0, 0), (g ξ.face0.face2, 0)] *
        Hom.toFun b₃ [(g ξ.face3.face0, 0), (g ξ.face3.face2, 0)]
          [(g ξ.face3.face3, 0), (g ξ.face3.face1, 0)] *
        c (g ξ.face0.face0) (g ξ.face4.face3) *
        Hom.toFun b₁ [(g ξ.face1.face0, 0), (g ξ.face1.face2, 0)]
          [(g ξ.face1.face3, 0), (g ξ.face1.face1, 0)] := by
  rw [tenJ_true_of_Ix_eq_singleton c h (lineState c K g) ξ (Ix_lineState_hom c g), deg_singleton,
    deg_singleton]
  rfl

/-- The 10j symbol of a line state at a negative 4-simplex: the product of the entries of the
five 2-morphisms and of the inverse of the value of the bicharacter at the labels of the
triangles `234` and `012`. -/
theorem tenJ_false_lineState (g : K.OrdTriangle → G) (ξ : K.OrdFourSimplex)
    (a₁ : (lineState c K g).AssocSpace true ξ.face1)
    (a₃ : (lineState c K g).AssocSpace true ξ.face3)
    (b₀ : (lineState c K g).AssocSpace false ξ.face0)
    (b₂ : (lineState c K g).AssocSpace false ξ.face2)
    (b₄ : (lineState c K g).AssocSpace false ξ.face4) :
    (lineState c K g).tenJOfSign h (pivotal c) ξ false b₀ a₁ b₂ a₃ b₄ =
      Hom.toFun a₁ [(g ξ.face1.face3, 0), (g ξ.face1.face1, 0)]
          [(g ξ.face1.face0, 0), (g ξ.face1.face2, 0)] *
        (c (g ξ.face0.face0) (g ξ.face4.face3))⁻¹ *
        Hom.toFun a₃ [(g ξ.face3.face3, 0), (g ξ.face3.face1, 0)]
          [(g ξ.face3.face0, 0), (g ξ.face3.face2, 0)] *
        Hom.toFun b₀ [(g ξ.face0.face0, 0), (g ξ.face0.face2, 0)]
          [(g ξ.face0.face3, 0), (g ξ.face0.face1, 0)] *
        Hom.toFun b₂ [(g ξ.face2.face0, 0), (g ξ.face2.face2, 0)]
          [(g ξ.face2.face3, 0), (g ξ.face2.face1, 0)] *
        Hom.toFun b₄ [(g ξ.face4.face0, 0), (g ξ.face4.face2, 0)]
          [(g ξ.face4.face3, 0), (g ξ.face4.face1, 0)] := by
  rw [tenJ_false_of_Ix_eq_singleton c h (lineState c K g) ξ (Ix_lineState_hom c g), deg_singleton,
    deg_singleton]
  rfl

/-- The 10j symbol of a positive 4-simplex, for the state that labels every triangle with the
line of one element `g` and for the identity matrices in its associator state spaces, is the
value `c g g` of the bicharacter. -/
theorem tenJ_true_lineState_const (g : G) (ξ : K.OrdFourSimplex) :
    (lineState c K fun _ => g).tenJOfSign h (pivotal c) ξ true
      (eqToHom (leftAssoc_lineState_const c g ξ.face0))
      (eqToHom (leftAssoc_lineState_const c g ξ.face1).symm)
      (eqToHom (leftAssoc_lineState_const c g ξ.face2))
      (eqToHom (leftAssoc_lineState_const c g ξ.face3).symm)
      (eqToHom (leftAssoc_lineState_const c g ξ.face4)) = c g g := by
  erw [tenJ_true_lineState,
    toFun_eqToHom_self _ (mem_Ix_leftAssoc_lineState_const c g _)]
  simp

/-- The 10j symbol of a negative 4-simplex, for the state that labels every triangle with the
line of one element `g` and for the identity matrices in its associator state spaces, is the
inverse `(c g g)⁻¹` of the value of the bicharacter. -/
theorem tenJ_false_lineState_const (g : G) (ξ : K.OrdFourSimplex) :
    (lineState c K fun _ => g).tenJOfSign h (pivotal c) ξ false
      (eqToHom (leftAssoc_lineState_const c g ξ.face0).symm)
      (eqToHom (leftAssoc_lineState_const c g ξ.face1))
      (eqToHom (leftAssoc_lineState_const c g ξ.face2).symm)
      (eqToHom (leftAssoc_lineState_const c g ξ.face3))
      (eqToHom (leftAssoc_lineState_const c g ξ.face4).symm) = (c g g)⁻¹ := by
  erw [tenJ_false_lineState,
    toFun_eqToHom_self _ (mem_Ix_leftAssoc_lineState_const c g _)]
  simp

/-- For the state that labels every triangle with the line of one element and for the identity
matrices, the 10j symbols of the two orientations of a 4-simplex are inverse to each other. -/
theorem tenJ_true_mul_tenJ_false_lineState_const (g : G) (ξ : K.OrdFourSimplex) :
    (lineState c K fun _ => g).tenJOfSign h (pivotal c) ξ true
      (eqToHom (leftAssoc_lineState_const c g ξ.face0))
      (eqToHom (leftAssoc_lineState_const c g ξ.face1).symm)
      (eqToHom (leftAssoc_lineState_const c g ξ.face2))
      (eqToHom (leftAssoc_lineState_const c g ξ.face3).symm)
      (eqToHom (leftAssoc_lineState_const c g ξ.face4)) *
      (lineState c K fun _ => g).tenJOfSign h (pivotal c) ξ false
        (eqToHom (leftAssoc_lineState_const c g ξ.face0).symm)
        (eqToHom (leftAssoc_lineState_const c g ξ.face1))
        (eqToHom (leftAssoc_lineState_const c g ξ.face2).symm)
        (eqToHom (leftAssoc_lineState_const c g ξ.face3))
        (eqToHom (leftAssoc_lineState_const c g ξ.face4).symm) = 1 := by
  rw [tenJ_true_lineState_const, tenJ_false_lineState_const, mul_inv_cancel₀ (c.ne_zero g g)]

end Words

section Fermion

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable (k : Type v) [Field k] [IsAlgClosed k]

/-- The 10j symbol of the 4-simplex for the sign bicharacter of the group of order two, the
state that labels every triangle with the line of the non-zero element, and the identity
matrices: the sign `-1` of the interchanger of two fermions. -/
theorem tenJ_true_fermion :
    (lineState (signBichar k) ⊤ fun _ => 1).tenJOfSign (isPrefusion (signBichar k))
      (pivotal (signBichar k)) fourSimplex true
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face0))
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face1).symm)
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face2))
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face3).symm)
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face4)) = -1 := by
  rw [tenJ_true_lineState_const, signBichar_one_one]

/-- The 10j symbol of the 4-simplex with the other orientation for the sign bicharacter of the
group of order two, the state that labels every triangle with the line of the non-zero
element, and the identity matrices: again the sign `-1`. -/
theorem tenJ_false_fermion :
    (lineState (signBichar k) ⊤ fun _ => 1).tenJOfSign (isPrefusion (signBichar k))
      (pivotal (signBichar k)) fourSimplex false
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face0).symm)
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face1))
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face2).symm)
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face3))
      (eqToHom (leftAssoc_lineState_const (signBichar k) 1 fourSimplex.face4).symm) = -1 := by
  rw [tenJ_false_lineState_const, signBichar_one_one, inv_neg, inv_one]

/-- The 10j symbol of the 4-simplex for the state that labels every triangle with the line of
the zero element and the identity matrices is `1`. -/
theorem tenJ_true_boson :
    (lineState (signBichar k) ⊤ fun _ => 0).tenJOfSign (isPrefusion (signBichar k))
      (pivotal (signBichar k)) fourSimplex true
      (eqToHom (leftAssoc_lineState_const (signBichar k) 0 fourSimplex.face0))
      (eqToHom (leftAssoc_lineState_const (signBichar k) 0 fourSimplex.face1).symm)
      (eqToHom (leftAssoc_lineState_const (signBichar k) 0 fourSimplex.face2))
      (eqToHom (leftAssoc_lineState_const (signBichar k) 0 fourSimplex.face3).symm)
      (eqToHom (leftAssoc_lineState_const (signBichar k) 0 fourSimplex.face4)) = 1 := by
  rw [tenJ_true_lineState_const, signBichar_zero_zero]

end Fermion

section Quarter

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The bicharacter of the cyclic group of order four over the complex numbers with the value
`i` at `(1, 1)`. -/
noncomputable abbrev quarter : Bichar (ZMod 4) ℂ :=
  rootBichar 4 Complex.I Complex.I_pow_four

/-- The 10j symbol of the 4-simplex of sign `+1` for the bicharacter `quarter`, the state that
labels every triangle with the line of the generator, and the identity matrices: the value
`i` of the interchanger. -/
theorem tenJ_true_quarter :
    (lineState quarter ⊤ fun _ => 1).tenJOfSign (isPrefusion quarter) (pivotal quarter) fourSimplex
      true
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face0))
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face1).symm)
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face2))
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face3).symm)
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face4)) = Complex.I := by
  rw [tenJ_true_lineState_const, rootBichar_one_one]

/-- The 10j symbol of the same 4-simplex with the sign `-1`, for the same state and the
identity matrices: the value `-i` of the inverse of the interchanger.  The symbols of the two
signs are different. -/
theorem tenJ_false_quarter :
    (lineState quarter ⊤ fun _ => 1).tenJOfSign (isPrefusion quarter) (pivotal quarter) fourSimplex
      false
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face0).symm)
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face1))
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face2).symm)
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face3))
      (eqToHom (leftAssoc_lineState_const quarter 1 fourSimplex.face4).symm) = -Complex.I := by
  rw [tenJ_false_lineState_const, rootBichar_one_one, Complex.inv_I]

end Quarter

section ConstVec

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] [IsAlgClosed k]
  (c : Bichar G k) (h : (semistrict c).IsPrefusion k) {V : Type u₁} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V} (ξ : K.OrdFourSimplex)

/-- With the sign `+1` the interchanger enters directly: on identity matrices the symbol is
`c g g`. -/
theorem tenJ_true_constVec (g : G) :
    (lineState c K fun _ => g).tenJOfSign h (pivotal c) ξ true (constVec c g _ _) (constVec c g _ _)
      (constVec c g _ _) (constVec c g _ _) (constVec c g _ _) = c g g :=
  backTrace_pentagonPos_constVec c g ξ h

/-- With the sign `-1` the inverse of the interchanger enters: on identity matrices the symbol
is `(c g g)⁻¹`. -/
theorem tenJ_false_constVec (g : G) :
    (lineState c K fun _ => g).tenJOfSign h (pivotal c) ξ false (constVec c g _ _) (constVec c g _ _)
      (constVec c g _ _) (constVec c g _ _) (constVec c g _ _) = (c g g)⁻¹ :=
  backTrace_pentagonNeg_constVec c g ξ h

variable (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1)

/-- In the spherical structure twisted by `χ` the symbol of sign `+1` on identity matrices is
the product of the dimensions of the lines on the triangles `012`, `023`, `034` and of
`c g g`. -/
theorem tenJ_true_twisted (g : G) :
    (lineState c K fun _ => g).tenJOfSign h (pivotalT c χ hχ) ξ true (constVec c g _ _)
      (constVec c g _ _) (constVec c g _ _) (constVec c g _ _) (constVec c g _ _) =
      h.dim (pivotalT c χ hχ) ((lineState c K fun _ => g).hom ξ.face4.face3) *
        h.dim (pivotalT c χ hχ) ((lineState c K fun _ => g).hom ξ.face4.face1) *
        h.dim (pivotalT c χ hχ) ((lineState c K fun _ => g).hom ξ.face1.face1) * c g g := by
  refine (backTraceT_pentagonPos_constVec c g ξ h χ hχ).trans ?_
  rw [dimT_hom_lineState, dimT_hom_lineState, dimT_hom_lineState]
  ring

/-- In the spherical structure twisted by `χ` the symbol of sign `-1` on identity matrices is
the product of the dimensions of the lines on the triangles `012`, `023`, `034` and of
`(c g g)⁻¹`. -/
theorem tenJ_false_twisted (g : G) :
    (lineState c K fun _ => g).tenJOfSign h (pivotalT c χ hχ) ξ false (constVec c g _ _)
      (constVec c g _ _) (constVec c g _ _) (constVec c g _ _) (constVec c g _ _) =
      h.dim (pivotalT c χ hχ) ((lineState c K fun _ => g).hom ξ.face4.face3) *
        h.dim (pivotalT c χ hχ) ((lineState c K fun _ => g).hom ξ.face4.face1) *
        h.dim (pivotalT c χ hχ) ((lineState c K fun _ => g).hom ξ.face1.face1) * (c g g)⁻¹ := by
  refine (backTraceT_pentagonNeg_constVec c g ξ h χ hχ).trans ?_
  rw [dimT_hom_lineState, dimT_hom_lineState, dimT_hom_lineState]
  ring

end ConstVec

section QuarterSigns

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- Sign `+1` and the bicharacter with the value `i`: the symbol of identity matrices is `i`. -/
theorem tenJ_true_quarter_constVec :
    (lineState quarter ⊤ fun _ => 1).tenJOfSign (isPrefusion quarter) (pivotal quarter) fourSimplex
      true (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) = Complex.I := by
  rw [tenJ_true_constVec, rootBichar_one_one]

/-- Sign `-1` and the bicharacter with the value `i`: the symbol of identity matrices is
`-i`. -/
theorem tenJ_false_quarter_constVec :
    (lineState quarter ⊤ fun _ => 1).tenJOfSign (isPrefusion quarter) (pivotal quarter) fourSimplex
      false (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) = -Complex.I := by
  rw [tenJ_false_constVec, rootBichar_one_one, Complex.inv_I]

/-- In the spherical structure twisted by `j ↦ i ^ j` each of the three lines has the dimension
`-1`, so the symbol of sign `+1` is `-i` although the pentagonator endomorphism acts by `i`. -/
theorem tenJ_true_quarter_twisted :
    (lineState quarter ⊤ fun _ => 1).tenJOfSign (isPrefusion quarter)
      (pivotalT quarter ZMod.stdAddChar stdAddChar_pow_four) fourSimplex true
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) = -Complex.I := by
  rw [tenJ_true_twisted, dimT_hom_lineState, dimT_hom_lineState, dimT_hom_lineState,
    rootBichar_one_one, stdAddChar_one_sq]
  norm_num

/-- In the same twisted structure the symbol of sign `-1` is `i`. -/
theorem tenJ_false_quarter_twisted :
    (lineState quarter ⊤ fun _ => 1).tenJOfSign (isPrefusion quarter)
      (pivotalT quarter ZMod.stdAddChar stdAddChar_pow_four) fourSimplex false
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) = Complex.I := by
  rw [tenJ_false_twisted, dimT_hom_lineState, dimT_hom_lineState, dimT_hom_lineState,
    rootBichar_one_one, stdAddChar_one_sq, Complex.inv_I]
  norm_num

end QuarterSigns

section Oriented

open CraneYetter TriangulationB.simplexBoundaryB

variable {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The sign of the ordered 4-simplex of a simplex is the sign that the orientation gives to
that simplex. -/
theorem agreesWithOrder_ordFourSimplexEquiv (oT : T.Orientation 4) (s : T.Simplex 4) :
    agreesWithOrder oT (ordFourSimplexEquiv s) = decide (oT.sign s = 1) := by
  simp only [agreesWithOrder, decide_eq_decide]
  exact exists_vertex_eq_toFun_and_sign_iff oT s

/-- Reversing the orientation reverses the sign of every 4-simplex relative to the order. -/
theorem agreesWithOrder_reverse (oT oT' : T.Orientation 4)
    (hneg : ∀ s, oT'.sign s = -oT.sign s)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    agreesWithOrder oT' ξ = !agreesWithOrder oT ξ := by
  obtain ⟨s, rfl⟩ := ordFourSimplexEquiv.surjective ξ
  rw [agreesWithOrder_ordFourSimplexEquiv, agreesWithOrder_ordFourSimplexEquiv, hneg s]
  rcases Int.units_eq_one_or (oT.sign s) with h | h <;> simp [h]

section Branches

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)
  (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)

/-- Where the orientation agrees with the order, the symbol is the branch of sign `+1`: its
domain is `V⁺` at the faces omitting `0`, `2`, `4` and `V⁻` at the others. -/
theorem tenJ_heq_true (hξ : agreesWithOrder oT ξ = true) :
    HEq (Γ.tenJ h S oT ξ) (Γ.tenJOfSign h S ξ true) := by
  unfold State.tenJ
  rw [hξ]

/-- Where the orientation disagrees with the order, the symbol is the branch of sign `-1`. -/
theorem tenJ_heq_false (hξ : agreesWithOrder oT ξ = false) :
    HEq (Γ.tenJ h S oT ξ) (Γ.tenJOfSign h S ξ false) := by
  unfold State.tenJ
  rw [hξ]

/-- The symbol of an oriented triangulation is the back and the front 2-spherical trace
alike: the choice in the definition is harmless. -/
theorem tenJ_eq_frontTrace_of_agrees (hS : S.IsSpherical) (hξ : agreesWithOrder oT ξ = true)
    (a₀ : Γ.AssocSpace true ξ.face0) (b₁ : Γ.AssocSpace false ξ.face1)
    (a₂ : Γ.AssocSpace true ξ.face2) (b₃ : Γ.AssocSpace false ξ.face3)
    (a₄ : Γ.AssocSpace true ξ.face4)
    (z : Γ.AssocSpace true ξ.face0 →ₗ[k] Γ.AssocSpace false ξ.face1 →ₗ[k]
      Γ.AssocSpace true ξ.face2 →ₗ[k] Γ.AssocSpace false ξ.face3 →ₗ[k]
      Γ.AssocSpace true ξ.face4 →ₗ[k] k)
    (hz : HEq (Γ.tenJ h S oT ξ) z) :
    z a₀ b₁ a₂ b₃ a₄ =
      h.endUnitEquiv (S.frontTrace (pentagonPos M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0)
        (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2)
        (Γ.hom ξ.face0.face1) (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
        (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).hom
        a₄ a₂ a₀ b₃ b₁)) := by
  rw [← eq_of_heq ((tenJ_heq_true h S Γ oT ξ hξ).symm.trans hz)]
  exact tenJ_true_eq_frontTrace h S Γ ξ hS a₀ b₁ a₂ b₃ a₄

end Branches

section Values

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- For a bicharacter `c` and the lines of one element `g`, the symbol on identity matrices is
`c g g` at a 4-simplex whose orientation agrees with the order and `(c g g)⁻¹` at the others. -/
theorem tenJ_constVec {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
    [IsAlgClosed k] (c : Bichar G k) (h : (semistrict c).IsPrefusion k) (g : G)
    (oT : T.Orientation 4) (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    (lineState c T.complex.toPreAbstractSimplicialComplex fun _ => g).tenJ h
      (pivotal c) oT ξ (constVec c g _ _) (constVec c g _ _) (constVec c g _ _)
      (constVec c g _ _) (constVec c g _ _) =
      if agreesWithOrder oT ξ then c g g else (c g g)⁻¹ := by
  unfold State.tenJ
  generalize agreesWithOrder oT ξ = ε
  cases ε
  · exact tenJ_false_constVec c h ξ g
  · exact tenJ_true_constVec c h ξ g

/-- On the boundary of the 5-simplex with the signs `(-1) ^ a`, the 4-simplex omitting the
vertex `a` agrees with the order exactly for even `a`. -/
theorem agreesWithOrder_simplexBoundary (a : Fin 6) :
    agreesWithOrder (orientation 4) (CraneYetter.simplexBoundaryB.fourSimplexEquiv a) =
      decide (Even (a : ℕ)) := by
  refine (agreesWithOrder_ordFourSimplexEquiv (orientation 4) (facet (n := 4) a)).trans ?_
  simp only [decide_eq_decide]
  rw [orientation_sign_facet, neg_one_pow_eq_one_iff_even (by decide)]

/-- For the bicharacter with the value `i`, the symbols at the six 4-simplices of the boundary
of the 5-simplex are `i` and `-i` in alternation. -/
theorem tenJ_simplexBoundary_quarter (a : Fin 6) :
    (lineState quarter
        (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex
        fun _ => 1).tenJ (isPrefusion quarter) (pivotal quarter) (orientation 4)
      (CraneYetter.simplexBoundaryB.fourSimplexEquiv a) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) = if Even (a : ℕ) then Complex.I else -Complex.I := by
  refine (tenJ_constVec quarter (isPrefusion quarter) 1 (orientation 4)
    (CraneYetter.simplexBoundaryB.fourSimplexEquiv a)).trans ?_
  rw [agreesWithOrder_simplexBoundary, rootBichar_one_one, Complex.inv_I]
  simp only [decide_eq_true_eq]

/-- In the spherical structure twisted by `j ↦ i ^ j` each line has dimension `-1`, so the symbol
on identity matrices is `-i` at a 4-simplex whose orientation agrees with the order and `i` at
the others. -/
theorem tenJ_twisted_quarter {Y : Type u₁} [TopologicalSpace Y] {T : TriangulationB Y}
    (oT : T.Orientation 4) (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    (lineState quarter T.complex.toPreAbstractSimplicialComplex fun _ => 1).tenJ
      (isPrefusion quarter) (pivotalT quarter ZMod.stdAddChar stdAddChar_pow_four) oT ξ
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) =
      if agreesWithOrder oT ξ then -Complex.I else Complex.I := by
  unfold State.tenJ
  generalize agreesWithOrder oT ξ = ε
  cases ε
  · refine (tenJ_false_twisted quarter (isPrefusion quarter) ξ ZMod.stdAddChar
      stdAddChar_pow_four 1).trans ?_
    rw [dimT_hom_lineState, dimT_hom_lineState, dimT_hom_lineState, rootBichar_one_one,
      stdAddChar_one_sq, Complex.inv_I]
    norm_num
  · refine (tenJ_true_twisted quarter (isPrefusion quarter) ξ ZMod.stdAddChar
      stdAddChar_pow_four 1).trans ?_
    rw [dimT_hom_lineState, dimT_hom_lineState, dimT_hom_lineState, rootBichar_one_one,
      stdAddChar_one_sq]
    norm_num

/-- In the twisted structure the symbols at the six 4-simplices of the boundary of the 5-simplex
are `-i` and `i` in alternation. -/
theorem tenJ_simplexBoundary_twisted (a : Fin 6) :
    (lineState quarter
        (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex
        fun _ => 1).tenJ (isPrefusion quarter)
      (pivotalT quarter ZMod.stdAddChar stdAddChar_pow_four) (orientation 4)
      (CraneYetter.simplexBoundaryB.fourSimplexEquiv a) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) (constVec quarter 1 _ _) (constVec quarter 1 _ _)
      (constVec quarter 1 _ _) = if Even (a : ℕ) then -Complex.I else Complex.I := by
  refine (tenJ_twisted_quarter (orientation 4)
    (CraneYetter.simplexBoundaryB.fourSimplexEquiv a)).trans ?_
  rw [agreesWithOrder_simplexBoundary]
  simp only [decide_eq_true_eq]

end Values

end Oriented

end DouglasReutter.TenJSanity
