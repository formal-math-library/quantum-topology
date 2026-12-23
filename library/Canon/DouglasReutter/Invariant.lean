import Canon.DouglasReutter.TenJ
import Canon.Lemmas.Bicategory.Semistrict.TraceNondegenerate
import Canon.Triangulation.Simplex

/-!
# The state sum of Douglas and Reutter

For a spherical prefusion 2-category with a simplicial skeleton and an oriented triangulation
with ordered vertices, Douglas and Reutter sum, over the states `Γ` with values in the
skeleton, the product of a scalar for every vertex, edge and triangle with the 10j action
`Z(Γ)` of the canonical associated state of `Γ`.

The canonical associated state is the tensor product over the tetrahedra `κ` of the copairings
`∑ᵢ eᵢ ⊗ eⁱ`, for a basis `eᵢ` of `V⁺(Γ, κ)` and the family `eⁱ` of `V⁻(Γ, κ)` dual to it under
the pairing, and the 10j action is the tensor product of the 10j symbols of the 4-simplices.
So `Z(Γ)` is the sum, over the choices of an index `c κ` at every tetrahedron `κ`, of the
product over the 4-simplices `ξ` of the 10j symbol of `ξ` on the vectors `e_{c κ}` and
`e^{c κ}` of its five faces `κ`.

The pairing is perfect, so every basis has exactly one dual family.  In an oriented
triangulation in which no tetrahedron lies on more than two 4-simplices, a tetrahedron gets
`e_{c κ}` in one symbol and `e^{c κ}` in the other, or enters no symbol, and `Z(Γ)` does not
depend on the bases (`DouglasReutter.State.action_eq_of_dual`).  The state sum is then a number
that is formed with any bases.

## Main definitions

* `DouglasReutter.stateSum`: the state sum `Z_C(K)_{o,ω}`.
* `DouglasReutter.IsStateSum`: the scalar `z` is the state sum of an oriented triangulation.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The 10j action `Z(Γ)` of the canonical associated state of a state `Γ` of an oriented
triangulation with ordered vertices, for families `e κ` in `V⁺(Γ, κ)` and `e' κ` in
`V⁻(Γ, κ)` indexed by `ι κ`: the sum over the choices `c` of an index at every tetrahedron of
the product over the 4-simplices `ξ` of the 10j symbol of `ξ` in the orientation `oT`, on the
vectors of its five faces: `e κ (c κ)` at the faces `κ` whose associator state space is the
positive one and `e' κ (c κ)` at the others. -/
noncomputable def State.action (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (oT : T.Orientation 4) {ι : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (e : ∀ κ, ι κ → Γ.AssocSpace true κ) (e' : ∀ κ, ι κ → Γ.AssocSpace false κ) : k :=
  ∑ᶠ c : ∀ κ, ι κ, ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
    Γ.tenJ h S oT ξ (Γ.assocVector (fun κ => e κ (c κ)) (fun κ => e' κ (c κ)) _ ξ.face0)
      (Γ.assocVector (fun κ => e κ (c κ)) (fun κ => e' κ (c κ)) _ ξ.face1)
      (Γ.assocVector (fun κ => e κ (c κ)) (fun κ => e' κ (c κ)) _ ξ.face2)
      (Γ.assocVector (fun κ => e κ (c κ)) (fun κ => e' κ (c κ)) _ ξ.face3)
      (Γ.assocVector (fun κ => e κ (c κ)) (fun κ => e' κ (c κ)) _ ξ.face4)

open scoped Classical in
/-- The 10j action, with the symbol of every 4-simplex written out by its sign. -/
theorem State.action_eq_finsum_ite (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (oT : T.Orientation 4) {ι : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (e : ∀ κ, ι κ → Γ.AssocSpace true κ) (e' : ∀ κ, ι κ → Γ.AssocSpace false κ) :
    Γ.action h S oT e e' =
      ∑ᶠ c : ∀ κ, ι κ, ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
          Γ.tenJOfSign h S ξ true (e ξ.face0 (c ξ.face0)) (e' ξ.face1 (c ξ.face1))
            (e ξ.face2 (c ξ.face2)) (e' ξ.face3 (c ξ.face3)) (e ξ.face4 (c ξ.face4))
        else
          Γ.tenJOfSign h S ξ false (e' ξ.face0 (c ξ.face0)) (e ξ.face1 (c ξ.face1))
            (e' ξ.face2 (c ξ.face2)) (e ξ.face3 (c ξ.face3)) (e' ξ.face4 (c ξ.face4)) :=
  finsum_congr fun _ => finprod_congr fun ξ => Γ.tenJ_assocVector h S oT ξ _ _

/-- The pairing `⟨·,·⟩_{Γ,κ}` of the associator state spaces is perfect. -/
theorem State.isPerfPair_pairing (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    (Γ.pairing h S κ).IsPerfPair :=
  h.isPerfPair_tracePairing S _ _

/-- A basis of the finite-dimensional space `V⁺(Γ, κ)`. -/
noncomputable def State.posBasis (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ) :=
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  Module.finBasis k (Γ.AssocSpace true κ)

/-- The dual family `eⁱ` in `V⁻(Γ, κ)` of a basis `eᵢ` of `V⁺(Γ, κ)`: the vector that pairs
with a vector of `V⁺(Γ, κ)` to its coordinate at `i`. -/
noncomputable def State.dualFamily (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) {ι : Type*}
    (e : Module.Basis ι k (Γ.AssocSpace true κ)) (i : ι) : Γ.AssocSpace false κ :=
  have := Γ.isPerfPair_pairing h S κ
  (Γ.pairing h S κ).toPerfPair.symm (e.coord i)

/-- The dual family pairs with its basis by the Kronecker delta. -/
theorem State.pairing_dualFamily (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    {ι : Type*} [DecidableEq ι] (e : Module.Basis ι k (Γ.AssocSpace true κ)) (i j : ι) :
    Γ.pairing h S κ (Γ.dualFamily h S κ e i) (e j) = if i = j then 1 else 0 := by
  have := Γ.isPerfPair_pairing h S κ
  refine (LinearMap.congr_fun ((Γ.pairing h S κ).apply_symm_toPerfPair_self (e.coord i))
    (e j)).trans ((e.coord_apply i (e j)).trans ?_)
  rw [e.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The sum
`∑_Γ ∏_v dim(C)⁻¹ ∏_e (dim Γ(e) · dim End(Γ(e)) · n(Γ(e)))⁻¹ ∏_s dim Γ(s) · Z(Γ)`
over the states `Γ` with values in the skeleton `ω`, with `Z(Γ)` the action
`DouglasReutter.State.action` of the vectors `e Γ κ` of `V⁺(Γ, κ)` and `e' Γ κ` of `V⁻(Γ, κ)`.
Here `v`, `e` and `s` run over the vertices, edges and triangles of the complex of `T`,
`dim(C)` is the dimension of the presemisimple 2-category, `dim Γ(e)` and `dim Γ(s)` are the
dimensions of the object and of the 1-morphism, `dim End(Γ(e))` is the dimension of the
category of 1-endomorphisms, and `n(Γ(e))` counts up to equivalence the simple objects that lie
in the same component as `Γ(e)`. -/
noncomputable def stateSumWith (ω : Skeleton M) (oT : T.Orientation 4)
    (e : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ) : k :=
  ∑ᶠ Γ : {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω},
    ((Bicategory.dim B k)⁻¹) ^ T.numVertices *
      (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
        (h.simpleDim S ⟨Γ.1.obj a, Γ.1.isSimple_obj a⟩)⁻¹) *
      (∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle, h.dim S (Γ.1.hom t)) *
      Γ.1.action h S oT (fun κ i => e Γ.1 κ i) (e' Γ.1)

/-- The *state sum* `Z_C(K)_{o,ω}` of Douglas and Reutter of an oriented triangulation
`(T, oT)`, for a spherical prefusion 2-category `C` with pivotal structure `S`, over an
algebraically closed field `k` of characteristic zero, and a simplicial skeleton `ω`: the number

`∑_Γ ∏_v dim(C)⁻¹ ∏_e (dim Γ(e) · dim End(Γ(e)) · n(Γ(e)))⁻¹ ∏_s dim Γ(s) · Z(Γ)`.

The complex `K` is the complex of `T`, its vertices ordered by their numbering, with the
orientation `oT`: signs `ε(Δ) = ±1` on the 4-simplices whose signed sum is a cycle, and no
tetrahedron lies on more than two 4-simplices.  `Γ` runs over the states with values in `ω`,
and `Z(Γ)` is the 10j action of the canonical associated state of `Γ`: the canonical associated
state is the tensor product over the tetrahedra of `∑ᵢ eᵢ ⊗ eⁱ`, for any basis `eᵢ` of
`V⁺(Γ, κ)` and its dual family `eⁱ` in `V⁻(Γ, κ)` under the pairing, and the value does not
depend on the bases (`DouglasReutter.stateSumWith_eq_stateSum`).  The sum has finitely many
terms.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.68
Convention: wider than singular combinatorial 4-manifolds: any triangulated space with signs on 4-simplices summing to a cycle, ≤ 2 on each tetrahedron, ordered by numbering; characteristic zero, the source's standing assumption, so Prop. 1.2.29 and Cor. 2.3.12 make inverted dimensions non-zero. -/
noncomputable def stateSum [CharZero k] (_hS : S.IsSpherical)
    (_hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (ω : Skeleton M)
    (oT : T.Orientation 4) : k :=
  stateSumWith h S ω oT (fun Γ κ => Γ.posBasis h κ)
    fun Γ κ => Γ.dualFamily h S κ (Γ.posBasis h κ)

/-- The scalar `z` is the state sum `Z_C(K)_{o,ω}` of Douglas and Reutter of the oriented
triangulation `(T, oT)`, for the spherical prefusion 2-category `C` with pivotal structure `S`
and the simplicial skeleton `ω`: the pivotal structure is spherical, no tetrahedron lies on
more than two 4-simplices, and `z` is the number

`∑_Γ ∏_v dim(C)⁻¹ ∏_e (dim Γ(e) · dim End(Γ(e)) · n(Γ(e)))⁻¹ ∏_s dim Γ(s) · Z(Γ)`

(`DouglasReutter.stateSum`), where `Γ` runs over the states with values in `ω` and `Z(Γ)` is
the 10j action of the canonical associated state of `Γ`.  So on such a triangulation there is
exactly one such `z`.

That for a triangulation of a closed oriented 4-manifold with the signs of its orientation the
value depends on the manifold alone is a theorem of the source and not part of this definition.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.68
Convention: no `z` outside the domain of `DouglasReutter.stateSum`, that is unless `S` is spherical and at most two 4-simplices lie on every tetrahedron. -/
def IsStateSum [CharZero k] (ω : Skeleton M) (oT : T.Orientation 4) (z : k) : Prop :=
  ∃ (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2),
    z = stateSum h S hS hT ω oT

end DouglasReutter
