import Canon.Lemmas.DouglasReutter.StateSumIndependence
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The 10j action of a state

On an oriented triangulation the product of the 10j symbols of all 4-simplices takes a vector of
each of the two associator state spaces of every tetrahedron.  Where two 4-simplices lie on every
tetrahedron each vector enters one symbol, so the product is multilinear and defines the 10j
action, a linear map on the tensor product of these spaces.

## Main definitions

* `DouglasReutter.State.tenJProduct`: the product of the 10j symbols.
* `DouglasReutter.State.tenJAction`: the 10j action `z(Γ)`.

## Main statements

* `DouglasReutter.State.existsUnique_tenJAction`: one linear map takes the product as its
  values on pure tensors.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open Function (update)
open scoped TensorProduct

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The product over the 4-simplices `ξ` of the 10j symbol of `Γ` at `ξ`, with the sign of `ξ` in
the orientation `oT`, on a vector `x κ` of `V⁺(Γ, κ)` and a vector `y κ` of `V⁻(Γ, κ)` for every
tetrahedron `κ`: at the five faces of `ξ` it takes `x` where the symbol takes the positive space
and `y` where it takes the negative one. -/
noncomputable def State.tenJProduct (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (oT : T.Orientation 4) (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) : k :=
  ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
    Γ.tenJ h S oT ξ (Γ.assocVector x y _ ξ.face0) (Γ.assocVector x y _ ξ.face1)
      (Γ.assocVector x y _ ξ.face2) (Γ.assocVector x y _ ξ.face3) (Γ.assocVector x y _ ξ.face4)

open scoped Classical in
/-- The 10j action, with the symbol of every 4-simplex written out by its sign. -/
theorem State.tenJProduct_eq_finprod_ite (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (oT : T.Orientation 4) (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) :
    Γ.tenJProduct h S oT x y =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
          Γ.tenJOfSign h S ξ true (x ξ.face0) (y ξ.face1) (x ξ.face2) (y ξ.face3) (x ξ.face4)
        else
          Γ.tenJOfSign h S ξ false (y ξ.face0) (x ξ.face1) (y ξ.face2) (x ξ.face3) (y ξ.face4) :=
  finprod_congr fun ξ => Γ.tenJ_assocVector h S oT ξ x y

namespace State

variable (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)

omit [IsAlgClosed k] in
open scoped Classical in
/-- Changing one of the vectors changes the value linearly. -/
private theorem exists_linearMap_update
    {F : (∀ κ, Γ.AssocSpace true κ) → (∀ κ, Γ.AssocSpace false κ) → k}
    (hF : ∀ x y κ₀, ∃ β : Γ.AssocSpace true κ₀ →ₗ[k] Γ.AssocSpace false κ₀ →ₗ[k] k,
      ∀ v w, F (update x κ₀ v) (update y κ₀ w) = β v w)
    [hd : DecidableEq (T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Bool)]
    (v : ∀ i : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Bool, Γ.AssocSpace i.2 i.1)
    (i : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Bool) :
    ∃ L : Γ.AssocSpace i.2 i.1 →ₗ[k] k, ∀ c,
      F (fun κ => update v i c (κ, true)) (fun κ => update v i c (κ, false)) = L c := by
  obtain ⟨κ₀, _ | _⟩ := i <;>
    obtain ⟨β, hβ⟩ := hF (fun κ => v (κ, true)) (fun κ => v (κ, false)) κ₀
  · refine ⟨β (v (κ₀, true)), fun c => ?_⟩
    rw [← hβ]
    congr <;> funext κ <;> rcases eq_or_ne κ κ₀ with rfl | hκ <;> simp [*]
  · refine ⟨β.flip (v (κ₀, false)), fun c => ?_⟩
    rw [LinearMap.flip_apply, ← hβ]
    congr <;> funext κ <;> rcases eq_or_ne κ κ₀ with rfl | hκ <;> simp [*]

open scoped Classical in
/-- A function of two families of vectors that is at every tetrahedron a bilinear function of the
two vectors there is multilinear in all the vectors. -/
private noncomputable def pairMultilinear
    (F : (∀ κ, Γ.AssocSpace true κ) → (∀ κ, Γ.AssocSpace false κ) → k)
    (hF : ∀ x y κ₀, ∃ β : Γ.AssocSpace true κ₀ →ₗ[k] Γ.AssocSpace false κ₀ →ₗ[k] k,
      ∀ v w, F (update x κ₀ v) (update y κ₀ w) = β v w) :
    MultilinearMap k
      (fun i : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Bool =>
        Γ.AssocSpace i.2 i.1) k where
  toFun v := F (fun κ => v (κ, true)) fun κ => v (κ, false)
  map_update_add' {hd} v i a b := by
    obtain ⟨L, hL⟩ := exists_linearMap_update Γ hF (hd := hd) v i
    rw [hL, hL, hL, map_add]
  map_update_smul' {hd} v i r a := by
    obtain ⟨L, hL⟩ := exists_linearMap_update Γ hF (hd := hd) v i
    rw [hL, hL, map_smul]

open scoped Classical in
/-- Where two 4-simplices lie on every tetrahedron, exactly one linear map on the tensor product
over the tetrahedra of the `V⁺(Γ, κ) ⊗ V⁻(Γ, κ)` has the products of the 10j symbols as its values
on pure tensors. -/
theorem existsUnique_tenJAction
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2) :
    ∃! L : (⨂[k] κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ) →ₗ[k] k,
      ∀ x y, L (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ y κ) = Γ.tenJProduct h S oT x y := by
  have := CraneYetter.finite_ordTetrahedron_of_finite T.complex.toPreAbstractSimplicialComplex
  have := fun (s : Bool) κ => (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom
    (Γ.signLabel s κ) (Γ.signLabel (!s) κ)
  let e := fun (s : Bool) κ => Module.finBasis k (Γ.AssocSpace s κ)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis _ k (⨂[k] κ, Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ),
      ∀ c, b c = PiTensorProduct.tprod k fun κ => e true κ (c κ).1 ⊗ₜ e false κ (c κ).2 :=
    ⟨Basis.piTensorProduct fun κ => (e true κ).tensorProduct (e false κ), fun c => by
      simp [Module.Basis.tensorProduct_apply']⟩
  obtain ⟨L, hL⟩ : ∃ L, ∀ c, L (b c) =
      Γ.tenJProduct h S oT (fun κ => e true κ (c κ).1) fun κ => e false κ (c κ).2 :=
    ⟨b.constr k _, fun c => b.constr_basis k _ c⟩
  refine ⟨L, ?_, fun L' hL' => b.ext fun c => ?_⟩
  · let f := pairMultilinear Γ (fun x y => L (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ y κ))
      fun x y κ₀ => ⟨(TensorProduct.mk k _ _).compr₂ (L ∘ₗ (PiTensorProduct.tprod k).toLinearMap
        (fun κ => x κ ⊗ₜ y κ) κ₀), fun v w => by
          simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
            MultilinearMap.toLinearMap_apply]
          congr 2
          funext κ
          rcases eq_or_ne κ κ₀ with rfl | hκ <;> simp [*]⟩
    let g := pairMultilinear Γ (Γ.tenJProduct h S oT) fun x y κ₀ => by
      obtain ⟨L₁, L₂, hF⟩ := exists_linearMap_finprod_tenJ_update h S Γ oT x y hT κ₀
      exact ⟨(LinearMap.mul k k).compl₁₂ L₁ L₂, hF⟩
    have hfg : f = g := Module.Basis.ext_multilinear (fun i => e i.2 i.1) fun c => by
      change L (PiTensorProduct.tprod k fun κ => e true κ (c (κ, true)) ⊗ₜ
        e false κ (c (κ, false))) = _
      rw [← hb fun κ => (c (κ, true), c (κ, false)), hL]
      rfl
    intro x y
    let v : ∀ i : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Bool,
        Γ.AssocSpace i.2 i.1 := fun i =>
      Bool.rec (motive := fun s => Γ.AssocSpace s i.1) (y i.1) (x i.1) i.2
    exact DFunLike.congr_fun hfg v
  · rw [hb, hL', ← hb, hL]

/-- The *10j action* `z(Γ)` of a state `Γ` of an oriented triangulation with two 4-simplices on
every tetrahedron: the linear map on the tensor product over the tetrahedra `κ` of
`V⁺(Γ, κ) ⊗ V⁻(Γ, κ)` whose value on a pure tensor is the product over the 4-simplices of their 10j
symbols, each taking its five vectors by the orientations that it induces on its faces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.66
See more: douglas-reutter-fusion-2-categories-4-manifolds p.66
Convention: `k` is algebraically closed, the standing field of the source (p.59), so that traces are scalars; a combinatorial manifold enters only as an oriented triangulation with two 4-simplices on each tetrahedron, vertices in number order; sphericality is not assumed (back trace). -/
noncomputable def tenJAction
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2) :
    (⨂[k] κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ) →ₗ[k] k :=
  Classical.choose
    (p := fun L : (⨂[k] κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ) →ₗ[k] k =>
      ∀ x y, L (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ y κ) = Γ.tenJProduct h S oT x y)
    (existsUnique_tenJAction h S Γ oT hT).exists

/-- The value of the 10j action on a pure tensor. -/
theorem tenJAction_tprod
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2)
    (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) :
    tenJAction h S Γ oT hT (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ y κ) =
      Γ.tenJProduct h S oT x y :=
  (existsUnique_tenJAction h S Γ oT hT).exists.choose_spec x y

end State

end DouglasReutter
