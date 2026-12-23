/-
The 10j symbol as a linear map on the tensor product over the faces of a 4-simplex.
-/
import Canon.DouglasReutter.TenJ
import Canon.Lemmas.CraneYetter.CofaceRoles
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The 10j symbol on the tensor product over the faces

The 10j symbol `DouglasReutter.State.tenJ` is given as a map of five arguments.  On the page it is
a linear map on a tensor product, with one factor for every tetrahedron `κ` in the 4-simplex `μ`:
the positive associator state space of `κ` when the orientation that `μ` induces on `κ` is that of
the vertex order, and the negative one when it is not.  This file writes down these signs and this
tensor product, and proves that exactly one linear map on it has the values of `tenJ`.

## Main statements

* `Checks.TenJSymbol.existsUnique_linearMap`: the 10j symbol is one linear map on the tensor
  product over the faces, with the signs of the induced orientations.
* `Checks.TenJSymbol.inducedSign_ne`: the two 4-simplices on a tetrahedron induce opposite signs on
  it, so that its positive and its negative space enter one symbol each.
-/

namespace Checks.TenJSymbol

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex DouglasReutter
open CraneYetter TriangulationB
open scoped TensorProduct

universe w' w v u u₁

variable {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The coefficient of the tetrahedron `κ` in the boundary of the 4-simplex `μ` with its
orientation: the face without the `i`-th vertex has the coefficient `(-1) ^ i`, times the sign of
the vertex order of `μ`. -/
def boundaryCoefficient (o : T.Orientation 4) (μ : T.Simplex 4) (κ : T.Simplex 3) : ℤ :=
  ∑ i : Fin 5, if μ.face i = κ then (-1) ^ (i : ℕ) * (o.sign μ : ℤ) else 0

/-- The sign of a tetrahedron `κ` in `μ`: `true` when `μ` induces on `κ` the orientation of the
vertex order. -/
def inducedSign (o : T.Orientation 4) (μ : T.Simplex 4) (κ : T.Simplex 3) : Bool :=
  decide (boundaryCoefficient o μ κ = 1)

/-- The five faces of a 4-simplex are different tetrahedra. -/
theorem face_injective (μ : T.Simplex 4) : Function.Injective μ.face := fun _ _ hij =>
  eq_of_erase_vertex_eq μ (congrArg Subtype.val hij)

/-- Every tetrahedron in a 4-simplex is one of its five faces. -/
theorem exists_face_eq (μ : T.Simplex 4) {κ : T.Simplex 3} (hκ : κ.1 ⊆ μ.1) :
    ∃ i, μ.face i = κ := by
  obtain ⟨a, ha⟩ : ∃ a, μ.1 \ κ.1 = {a} := by
    rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset hκ, μ.2.2, κ.2.2]
  have haμ : a ∈ μ.1 := (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).1
  obtain ⟨i, hi⟩ : a ∈ Set.range μ.vertex := by
    rw [show Set.range μ.vertex = μ.1 from Finset.range_orderEmbOfFin _ _]
    exact haμ
  refine ⟨i, Subtype.ext ?_⟩
  change μ.1.erase (μ.vertex i) = κ.1
  rw [hi, Finset.erase_eq, ← ha, Finset.sdiff_sdiff_eq_self hκ]

/-- The `i`-th face has the coefficient `(-1) ^ i` in the boundary of a 4-simplex, times the sign of
the vertex order. -/
theorem boundaryCoefficient_face (o : T.Orientation 4) (μ : T.Simplex 4) (i : Fin 5) :
    boundaryCoefficient o μ (μ.face i) = (-1) ^ (i : ℕ) * (o.sign μ : ℤ) := by
  rw [boundaryCoefficient, Finset.sum_eq_single i]
  · exact if_pos rfl
  · exact fun j _ hj => if_neg fun he => hj (face_injective μ he)
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- The orientation agrees with the vertex order of a 4-simplex exactly when the simplex has the
sign one. -/
theorem agreesWithOrder_eq (o : T.Orientation 4) (μ : T.Simplex 4) :
    agreesWithOrder o (ordFourSimplexEquiv μ) = decide (o.sign μ = 1) := by
  rw [agreesWithOrder]
  exact decide_eq_decide.2 (exists_vertex_eq_toFun_and_sign_iff o μ)

/-- The faces without a vertex of even number have the sign of the 4-simplex. -/
theorem inducedSign_face_of_even (o : T.Orientation 4) (μ : T.Simplex 4) {i : Fin 5}
    (hi : Even (i : ℕ)) :
    inducedSign o μ (μ.face i) = agreesWithOrder o (ordFourSimplexEquiv μ) := by
  rw [inducedSign, boundaryCoefficient_face, agreesWithOrder_eq, hi.neg_one_pow, one_mul]
  exact decide_eq_decide.2 Units.val_eq_one

/-- The faces without a vertex of odd number have the opposite sign. -/
theorem inducedSign_face_of_odd (o : T.Orientation 4) (μ : T.Simplex 4) {i : Fin 5}
    (hi : Odd (i : ℕ)) :
    inducedSign o μ (μ.face i) = !agreesWithOrder o (ordFourSimplexEquiv μ) := by
  rw [inducedSign, boundaryCoefficient_face, agreesWithOrder_eq, hi.neg_one_pow]
  rcases Int.units_eq_one_or (o.sign μ) with hμ | hμ <;> rw [hμ] <;> decide

/-- Two 4-simplices on a tetrahedron that lies on no other one induce opposite signs on it: one of
their 10j symbols takes a vector of its positive space and the other one a vector of its negative
space. -/
theorem inducedSign_ne (o : T.Orientation 4) {κ : T.Simplex 3}
    (hκ : Nat.card {μ : T.Simplex 4 // κ.1 ⊆ μ.1} = 2) {μ ν : T.Simplex 4} (hμ : κ.1 ⊆ μ.1)
    (hν : κ.1 ⊆ ν.1) (hμν : μ ≠ ν) : inducedSign o μ κ ≠ inducedSign o ν κ := by
  have hsum : ∑ ξ : T.Simplex 4, boundaryCoefficient o ξ κ = 0 := by
    have h := o.boundary_eq_zero κ.1 κ.2.1
    rw [finsum_eq_sum_of_fintype] at h
    refine Eq.trans (Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => ?_) h
    exact if_congr Subtype.ext_iff rfl rfl
  have hpair : (Finset.univ.filter fun ξ : T.Simplex 4 => κ.1 ⊆ ξ.1) = {μ, ν} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro ξ hξ
      rcases Finset.mem_insert.1 hξ with rfl | hξ
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton.1 hξ ▸ hν⟩
    · rw [Finset.card_pair hμν, ← hκ, Nat.subtype_card (Finset.univ.filter fun ξ : T.Simplex 4 =>
        κ.1 ⊆ ξ.1) fun ξ => by simp]
  have hzero : ∑ ξ ∈ {μ, ν}, boundaryCoefficient o ξ κ = 0 := by
    rw [← hpair, ← hsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun ξ _ hξ => Finset.sum_eq_zero fun i _ => ?_
    refine if_neg fun hi => hξ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [← hi]
    exact Finset.erase_subset _ _
  rw [Finset.sum_pair hμν] at hzero
  obtain ⟨i, rfl⟩ := exists_face_eq μ hμ
  obtain ⟨j, hj⟩ := exists_face_eq ν hν
  have hν1 : boundaryCoefficient o ν (μ.face i) = 1 ∨ boundaryCoefficient o ν (μ.face i) = -1 := by
    rw [← hj, boundaryCoefficient_face]
    rcases Int.units_eq_one_or (o.sign ν) with h | h <;>
      rcases neg_one_pow_eq_or ℤ (j : ℕ) with h' | h' <;> rw [h, h'] <;> simp
  rw [inducedSign, inducedSign, Ne, decide_eq_decide]
  omega

/-- A map that is linear in each of five arguments, as a multilinear map of a family with five
members. -/
private def multilinearOfFive {k ι A₀ A₁ A₂ A₃ A₄ : Type*} [CommSemiring k] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)] [AddCommMonoid A₀] [AddCommMonoid A₁]
    [AddCommMonoid A₂] [AddCommMonoid A₃] [AddCommMonoid A₄] [Module k A₀] [Module k A₁]
    [Module k A₂] [Module k A₃] [Module k A₄] {e : Fin 5 → ι} (he : Function.Bijective e)
    (f : A₀ →ₗ[k] A₁ →ₗ[k] A₂ →ₗ[k] A₃ →ₗ[k] A₄ →ₗ[k] k) (c₀ : W (e 0) →ₗ[k] A₀)
    (c₁ : W (e 1) →ₗ[k] A₁) (c₂ : W (e 2) →ₗ[k] A₂) (c₃ : W (e 3) →ₗ[k] A₃)
    (c₄ : W (e 4) →ₗ[k] A₄) : MultilinearMap k W k where
  toFun v := f (c₀ (v (e 0))) (c₁ (v (e 1))) (c₂ (v (e 2))) (c₃ (v (e 3))) (c₄ (v (e 4)))
  map_update_add' v i a b := by
    obtain ⟨j, rfl⟩ := he.2 i
    fin_cases j <;> simp [he.1.eq_iff]
  map_update_smul' v i r a := by
    obtain ⟨j, rfl⟩ := he.2 i
    fin_cases j <;> simp [he.1.eq_iff]

/-- A map that is linear in each of five arguments is one linear map on the tensor product of a
family with five members. -/
private theorem existsUnique_of_five {k ι A₀ A₁ A₂ A₃ A₄ : Type*} [CommSemiring k] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)] [AddCommMonoid A₀] [AddCommMonoid A₁]
    [AddCommMonoid A₂] [AddCommMonoid A₃] [AddCommMonoid A₄] [Module k A₀] [Module k A₁]
    [Module k A₂] [Module k A₃] [Module k A₄] {e : Fin 5 → ι} (he : Function.Bijective e)
    (f : A₀ →ₗ[k] A₁ →ₗ[k] A₂ →ₗ[k] A₃ →ₗ[k] A₄ →ₗ[k] k) (c₀ : W (e 0) →ₗ[k] A₀)
    (c₁ : W (e 1) →ₗ[k] A₁) (c₂ : W (e 2) →ₗ[k] A₂) (c₃ : W (e 3) →ₗ[k] A₃)
    (c₄ : W (e 4) →ₗ[k] A₄) :
    ∃! z : (⨂[k] i, W i) →ₗ[k] k, ∀ v a₀ a₁ a₂ a₃ a₄, c₀ (v (e 0)) = a₀ → c₁ (v (e 1)) = a₁ →
      c₂ (v (e 2)) = a₂ → c₃ (v (e 3)) = a₃ → c₄ (v (e 4)) = a₄ →
        z (PiTensorProduct.tprod k v) = f a₀ a₁ a₂ a₃ a₄ := by
  have hL := PiTensorProduct.lift.tprod (R := k) (φ := multilinearOfFive he f c₀ c₁ c₂ c₃ c₄)
  refine ⟨PiTensorProduct.lift (multilinearOfFive he f c₀ c₁ c₂ c₃ c₄), ?_,
    fun _ hz => PiTensorProduct.ext (MultilinearMap.ext fun v =>
    (hz v _ _ _ _ _ rfl rfl rfl rfl rfl).trans (hL v).symm)⟩
  rintro v _ _ _ _ _ rfl rfl rfl rfl rfl
  exact hL v

/-- A choice of a vector for some of the indices of a family of spaces extends to all of them. -/
private theorem exists_extension {I J K : Type*} {F : J → K → Type*} (d : ∀ j k, F j k)
    {g : I → J} {g' : I → K} (hg : Function.Injective g') (v : ∀ i, F (g i) (g' i)) :
    ∃ u : ∀ j k, F j k, (fun i => u (g i) (g' i)) = v := by
  have hu : ∀ j k, ∃ a : F j k, ∀ i (hi : g i = j) (hi' : g' i = k), hi ▸ hi' ▸ v i = a := by
    intro j k
    by_cases hj : ∃ i, g i = j ∧ g' i = k
    · obtain ⟨i, rfl, rfl⟩ := hj
      refine ⟨v i, fun i' hi hi' => ?_⟩
      obtain rfl := hg hi'
      rfl
    · exact ⟨d j k, fun i hi hi' => absurd ⟨i, hi, hi'⟩ hj⟩
  choose u hu using hu
  exact ⟨u, funext fun i => (hu (g i) (g' i) i rfl rfl).symm⟩

section Symbol

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  (Γ : State M T.complex.toPreAbstractSimplicialComplex) (o : T.Orientation 4) (μ : T.Simplex 4)

/-- Exchange of the sign and of the tetrahedron of an associator state space for equal ones. -/
private def castSpace {s s' : Bool}
    {τ τ' : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron} (hs : s = s') (hτ : τ = τ') :
    Γ.AssocSpace s τ →ₗ[k] Γ.AssocSpace s' τ' :=
  (LinearEquiv.cast (R := k)
    (M := fun p : Bool × T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Γ.AssocSpace p.1 p.2) (Prod.ext hs hτ : (s, τ) = (s', τ'))).toLinearMap

omit [IsAlgClosed k] in
private theorem castSpace_apply {s s' : Bool}
    {τ τ' : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron} (hs : s = s') (hτ : τ = τ')
    (u : ∀ s τ, Γ.AssocSpace s τ) : castSpace (k := k) Γ hs hτ (u s τ) = u s' τ' := by
  subst hs hτ
  rfl

/-- A face of the 4-simplex as a tetrahedron in it. -/
private def faceIn (i : Fin 5) : {κ : T.Simplex 3 // κ.1 ⊆ μ.1} :=
  ⟨μ.face i, Finset.erase_subset _ _⟩

private theorem faceIn_bijective : Function.Bijective (faceIn μ) :=
  ⟨fun _ _ hij => face_injective μ (congrArg Subtype.val hij), fun κ =>
    (exists_face_eq μ κ.2).imp fun _ hi => Subtype.ext hi⟩

/-- The 10j symbol `z(Γ, μ)` on the tensor product over the tetrahedra `κ` in the 4-simplex `μ`,
with the factor `V⁺(Γ, κ)` when `μ` induces on `κ` the orientation of the vertex order and the
factor `V⁻(Γ, κ)` when it does not: exactly one linear map has the values of
`DouglasReutter.State.tenJ` on the pure tensors.  Here `u` is a choice of a vector in both spaces
of every tetrahedron. -/
theorem existsUnique_linearMap :
    ∃! z : (⨂[k] κ : {κ : T.Simplex 3 // κ.1 ⊆ μ.1},
        Γ.AssocSpace (inducedSign o μ κ.1) (ordTetrahedronEquiv κ.1)) →ₗ[k] k,
      ∀ u : ∀ s τ, Γ.AssocSpace s τ,
        z (⨂ₜ[k] κ, u (inducedSign o μ κ.1) (ordTetrahedronEquiv κ.1)) =
          Γ.tenJ h S o (ordFourSimplexEquiv μ) (u _ (ordFourSimplexEquiv μ).face0)
            (u _ (ordFourSimplexEquiv μ).face1) (u _ (ordFourSimplexEquiv μ).face2)
            (u _ (ordFourSimplexEquiv μ).face3) (u _ (ordFourSimplexEquiv μ).face4) := by
  have he : ∀ i : Fin 5, Even (i : ℕ) →
      inducedSign o μ (faceIn μ i).1 = agreesWithOrder o (ordFourSimplexEquiv μ) := fun i hi =>
    inducedSign_face_of_even o μ hi
  have ho : ∀ i : Fin 5, Odd (i : ℕ) →
      inducedSign o μ (faceIn μ i).1 = !agreesWithOrder o (ordFourSimplexEquiv μ) := fun i hi =>
    inducedSign_face_of_odd o μ hi
  have hf := face_ordFourSimplexEquiv μ
  have h0 : ordTetrahedronEquiv (faceIn μ 0).1 = (ordFourSimplexEquiv μ).face0 := hf.1.symm
  have h1 : ordTetrahedronEquiv (faceIn μ 1).1 = (ordFourSimplexEquiv μ).face1 := hf.2.1.symm
  have h2 : ordTetrahedronEquiv (faceIn μ 2).1 = (ordFourSimplexEquiv μ).face2 := hf.2.2.1.symm
  have h3 : ordTetrahedronEquiv (faceIn μ 3).1 = (ordFourSimplexEquiv μ).face3 := hf.2.2.2.1.symm
  have h4 : ordTetrahedronEquiv (faceIn μ 4).1 = (ordFourSimplexEquiv μ).face4 := hf.2.2.2.2.symm
  obtain ⟨z, hz, huniq⟩ := existsUnique_of_five (k := k)
    (W := fun κ : {κ : T.Simplex 3 // κ.1 ⊆ μ.1} =>
      Γ.AssocSpace (inducedSign o μ κ.1) (ordTetrahedronEquiv κ.1)) (faceIn_bijective μ)
    (Γ.tenJ h S o (ordFourSimplexEquiv μ)) (castSpace Γ (he 0 (by decide)) h0)
    (castSpace Γ (ho 1 (by decide)) h1) (castSpace Γ (he 2 (by decide)) h2)
    (castSpace Γ (ho 3 (by decide)) h3) (castSpace Γ (he 4 (by decide)) h4)
  have hval : ∀ u : ∀ s τ, Γ.AssocSpace s τ, _ := fun u =>
    hz (fun κ => u (inducedSign o μ κ.1) (ordTetrahedronEquiv κ.1)) _ _ _ _ _
      (castSpace_apply Γ _ _ u) (castSpace_apply Γ _ _ u) (castSpace_apply Γ _ _ u)
      (castSpace_apply Γ _ _ u) (castSpace_apply Γ _ _ u)
  refine ⟨z, hval, fun z' hz' => huniq z' fun v a₀ a₁ a₂ a₃ a₄ e₀ e₁ e₂ e₃ e₄ => ?_⟩
  have hinj : Function.Injective fun κ : {κ : T.Simplex 3 // κ.1 ⊆ μ.1} =>
    ordTetrahedronEquiv κ.1 := fun _ _ hκ => Subtype.ext (ordTetrahedronEquiv.injective hκ)
  obtain ⟨u, hu⟩ := exists_extension (F := fun s τ => Γ.AssocSpace s τ) (fun _ _ => 0)
    (g := fun κ : {κ : T.Simplex 3 // κ.1 ⊆ μ.1} => inducedSign o μ κ.1) hinj v
  rw [← hz v a₀ a₁ a₂ a₃ a₄ e₀ e₁ e₂ e₃ e₄, ← hu]
  exact (hz' u).trans (hval u).symm

end Symbol

end Checks.TenJSymbol
