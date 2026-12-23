import Canon.Lemmas.DouglasReutter.PentagonLinear
import Canon.Lemmas.LinearAlgebra.MkFive
import Canon.Triangulation.Simplex

/-!
# The 10j symbol of a spherical prefusion 2-category

For a state of an ordered complex and a 4-simplex with vertices `0 < 1 < 2 < 3 < 4`, five
2-morphisms, one from an associator state space of each of the five tetrahedra of the
4-simplex, compose with an interchanger to a 2-endomorphism of the 1-morphism
`[034] ∘ ([023] □ [34]) ∘ ([012] □ [23] □ [34])`: the pentagonator endomorphism
(`DouglasReutter.pentagonPos`, `DouglasReutter.pentagonNeg`).  Its 2-spherical trace is the
10j symbol, a 5-linear map.  The sign of the 4-simplex decides which of the two associator
state spaces of each tetrahedron is used, and which of the two pentagonator endomorphisms.

## Main definitions

* `DouglasReutter.State.tenJ`: the 10j symbol of a state at a 4-simplex of an oriented
  triangulation with ordered vertices.
* `DouglasReutter.State.tenJOfSign`: its two branches, for each value of the sign.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

namespace State

variable [∀ a b : B, Preadditive (a ⟶ b)] {V : Type u₁} [LinearOrder V]
  {M : SemistrictMonoidal B} {K : PreAbstractSimplicialComplex V} (Γ : State M K)
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) (ξ : K.OrdFourSimplex)

/-- The two composites of which the 10j symbol is made, one for each value `ε` of the sign of
the 4-simplex `ξ` relative to the order of its vertices (`true` for `+1`): a map that is linear
in each of five 2-morphisms `x₀, …, x₄`, where `x_i` lies in the associator state space of the
face of `ξ` that omits the vertex `i`, the positive one if `ε (-1)^i = +1` and the negative one
if not.  Its value is the back 2-spherical trace, as a scalar, of the pentagonator endomorphism
of the five 2-morphisms and of the interchanger of the 1-morphisms on the triangles `012` and
`234`, inverted for `ε = -1`.

For `ε = +1` the arguments lie in `V⁺` at the faces `1234`, `0134`, `0123` and in `V⁻` at the
faces `0234`, `0124`, and compose to `DouglasReutter.pentagonPos`; for `ε = -1` they lie in
`V⁺` at the faces `0234`, `0124` and in `V⁻` at the faces `1234`, `0134`, `0123`, and compose
to `DouglasReutter.pentagonNeg`. -/
noncomputable def tenJOfSign : (ε : Bool) → Γ.AssocSpace ε ξ.face0 →ₗ[k]
    Γ.AssocSpace (!ε) ξ.face1 →ₗ[k] Γ.AssocSpace ε ξ.face2 →ₗ[k]
    Γ.AssocSpace (!ε) ξ.face3 →ₗ[k] Γ.AssocSpace ε ξ.face4 →ₗ[k] k
  | true =>
    LinearMap.mk₅ k
      (fun (a₀ : Γ.AssocSpace true ξ.face0) (b₁ : Γ.AssocSpace false ξ.face1)
          (a₂ : Γ.AssocSpace true ξ.face2)
          (b₃ : Γ.AssocSpace false ξ.face3) (a₄ : Γ.AssocSpace true ξ.face4) =>
        h.endUnitEquiv (S.backTrace (pentagonPos M (Γ.hom ξ.face4.face3)
          (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2)
          (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
          (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
          (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).hom
          a₄ a₂ a₀ b₃ b₁)))
      (fun b₁ a₂ b₃ a₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonPos_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ a₄ a₂ b₃ b₁))
      (fun a₀ a₂ b₃ a₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonPos_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ a₄ a₂ a₀ b₃))
      (fun a₀ b₁ b₃ a₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonPos_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ a₄ a₀ b₃ b₁))
      (fun a₀ b₁ a₂ a₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ a₄ a₂ a₀ b₁))
      (fun a₀ b₁ a₂ b₃ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonPos_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ a₂ a₀ b₃ b₁))
  | false =>
    LinearMap.mk₅ k
      (fun (b₀ : Γ.AssocSpace false ξ.face0) (a₁ : Γ.AssocSpace true ξ.face1)
          (b₂ : Γ.AssocSpace false ξ.face2)
          (a₃ : Γ.AssocSpace true ξ.face3) (b₄ : Γ.AssocSpace false ξ.face4) =>
        h.endUnitEquiv (S.backTrace (pentagonNeg M (Γ.hom ξ.face4.face3)
          (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0) (Γ.hom ξ.face4.face2)
          (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
          (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
          (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).inv
          a₁ a₃ b₀ b₂ b₄)))
      (fun a₁ b₂ a₃ b₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonNeg_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ a₁ a₃ b₂ b₄))
      (fun b₀ b₂ a₃ b₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonNeg_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ a₃ b₀ b₂ b₄))
      (fun b₀ a₁ a₃ b₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonNeg_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ a₁ a₃ b₀ b₄))
      (fun b₀ a₁ b₂ b₄ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonNeg_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ a₁ b₀ b₂ b₄))
      (fun b₀ a₁ b₂ a₃ => isLinearMap_endUnitEquiv_backTrace h S
        (pentagonNeg_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ a₁ a₃ b₀ b₂))

end State

section Oriented

variable {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

open scoped Classical in
/-- The sign `ε_o(ξ)` of an ordered 4-simplex `ξ` of an oriented triangulation, as a Boolean:
`true` when the orientation gives the simplex with the vertices of `ξ` the sign `1`, that is
when it agrees with the increasing order of the vertices. -/
noncomputable def agreesWithOrder (oT : T.Orientation 4)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) : Bool :=
  decide (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)

variable [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)
  (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)

/-- The *10j symbol* `z(Γ, ξ)` of a state `Γ` of a spherical prefusion 2-category on an
oriented triangulation `(T, oT)` with its vertices in increasing order, at a 4-simplex `ξ`: the
5-linear map on the associator state spaces of the five faces of `ξ`, the face that omits the
vertex `i` contributing the positive space if `ε_o(ξ) (-1)^i = +1` and the negative one if not.
Five 2-morphisms go to the 2-spherical trace of their pentagonator endomorphism, formed for the
sign `ε_o(ξ)` that `oT` gives to `ξ` (`DouglasReutter.agreesWithOrder`).

See more: douglas-reutter-fusion-2-categories-4-manifolds p.65
See more: douglas-reutter-fusion-2-categories-4-manifolds p.66
Convention: the formula is kept for every pivotal structure, with the back trace (the front one if spherical); combinatorial manifolds are oriented triangulations, signed 4-simplices summing to a cycle, ordered by the vertex numbers; the map on the tensor product of the five spaces is given as 5-linear. -/
noncomputable def State.tenJ :
    Γ.AssocSpace (agreesWithOrder oT ξ) ξ.face0 →ₗ[k]
      Γ.AssocSpace (!agreesWithOrder oT ξ) ξ.face1 →ₗ[k]
      Γ.AssocSpace (agreesWithOrder oT ξ) ξ.face2 →ₗ[k]
      Γ.AssocSpace (!agreesWithOrder oT ξ) ξ.face3 →ₗ[k]
      Γ.AssocSpace (agreesWithOrder oT ξ) ξ.face4 →ₗ[k] k :=
  Γ.tenJOfSign h S ξ (agreesWithOrder oT ξ)

/-- The vector in the associator state space of a given sign at a tetrahedron, out of a choice
`x` of vectors of the positive spaces and `y` of the negative ones. -/
noncomputable def State.assocVector (x : ∀ κ, Γ.AssocSpace true κ)
    (y : ∀ κ, Γ.AssocSpace false κ) (s : Bool) :
    ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, Γ.AssocSpace s κ :=
  Bool.rec y x s

open scoped Classical in
/-- On the vectors chosen by `DouglasReutter.State.assocVector` the symbol is its branch of sign
`+1` where the orientation agrees with the order and that of sign `-1` elsewhere. -/
theorem State.tenJ_assocVector (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) :
    Γ.tenJ h S oT ξ (Γ.assocVector x y _ ξ.face0) (Γ.assocVector x y _ ξ.face1)
        (Γ.assocVector x y _ ξ.face2) (Γ.assocVector x y _ ξ.face3)
        (Γ.assocVector x y _ ξ.face4) =
      if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
        Γ.tenJOfSign h S ξ true (x ξ.face0) (y ξ.face1) (x ξ.face2) (y ξ.face3) (x ξ.face4)
      else
        Γ.tenJOfSign h S ξ false (y ξ.face0) (x ξ.face1) (y ξ.face2) (x ξ.face3)
          (y ξ.face4) := by
  unfold State.tenJ
  split_ifs with hp
  · rw [show agreesWithOrder oT ξ = true from decide_eq_true hp]
    rfl
  · rw [show agreesWithOrder oT ξ = false from decide_eq_false hp]
    rfl

end Oriented

end DouglasReutter
