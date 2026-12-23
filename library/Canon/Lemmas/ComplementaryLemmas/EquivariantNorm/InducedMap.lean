import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.RationalAlgebra

/-!
# The norm as a composite of maps of tuples of vector spaces

The norm `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ εⱼ(rⱼ)` of a commutative algebra `R` over `ℚ` with an action of a group
is the equivariant map `(R, …, R) ⟶ (R, …, R)` whose component at one place is the identity,
followed by the multiplication.

## Main results

* `ComplementaryLemmas.EquivariantNorm.normMap`: the norm.
* `ComplementaryLemmas.EquivariantNorm.eq_normMap`: its description by maps of tuples.
-/

open CategoryTheory PiTensorProduct
open InfinityCat FoundationalLemmas.TensorPresentable RatVect
open InfinityCat.FurtherTheory.RationalAlgebra
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

/-- The values of a morphism of families on a tuple of elements. -/
def values {X Y : Fam} (f : X ⟶ Y) (x : ∀ i, X.mem i) (j : Fin Y.card) : Y.mem j :=
  f.map j fun i => x i

variable {G : Type 1} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n)) (R : Type) [CommRing R]
  [Algebra ℚ R]

/-- The permutation of the places of `(R, …, R)` that an element of the group gives. -/
abbrev permute (g : G) : power R n ⟶ power R n :=
  (copies ρ).map (X := (SingleObj.star G, ModuleCat.of ℚ R))
    (Y := (SingleObj.star G, ModuleCat.of ℚ R)) (g, 𝟙 _)

variable [MulSemiringAction G R] {k l : ℕ}

/-- The products over the fibres of a map of pointed finite sets, with the action of an element of
the group. -/
abbrev multiply (α : FinPtd.of.{1} k ⟶ FinPtd.of l) (g : G) : power R k ⟶ power R l :=
  (actionPowers G R).map (X := (FinPtd.of k, SingleObj.star G))
    (Y := (FinPtd.of l, SingleObj.star G)) (α, g)

variable (α : FinPtd.of.{1} k ⟶ FinPtd.of l) (g : G) (x : Fin k → R)

theorem values_multiply_of_unique {α : FinPtd.of.{1} k ⟶ FinPtd.of l} {i : Fin k} {j : Fin l}
    (hi : α i = some j) (hα : ∀ i', α i' = some j → i' = i) :
    values (multiply R α g) x j = g • x i :=
  congrArg (g • ·) (Fintype.prod_eq_single (f := fun i' : Over α j => x i') ⟨i, hi⟩ fun i' h =>
    absurd (Subtype.ext (hα _ i'.2)) h)

variable {ρ R}

/-- An equivariant map `(R, …, R) ⟶ (R, …, R)` whose component at the place `i` is the identity has
the action of `g` as component at the place `ρ(g) i`. -/
theorem values_of_equivariant {i : Fin n} {u : power R n ⟶ power R n}
    (h₁ : u ≫ multiply R (FinPtd.rho.{1} n i) (1 : G) = evalHom i fun _ => ModuleCat.of ℚ R)
    (h₂ : ∀ g : G, permute ρ R g ≫ u = u ≫ multiply R (fun k : Fin n => some (ρ g k)) g)
    (x : Fin n → R) : values u x (ρ g i) = g • x (ρ g i) := by
  have h (y : Fin n → R) : values u y i = y i := by
    refine Eq.trans ?_ (congrFun (congrArg (fun f => values f y) h₁) (0 : Fin 1))
    refine ((values_multiply_of_unique (α := FinPtd.rho.{1} n i) (j := (0 : Fin 1)) R (1 : G)
      (values u y) (if_pos rfl) fun i' h => ?_).trans (one_smul G _)).symm
    exact eq_of_rho (⟨i', h⟩ : Over (FinPtd.rho.{1} n i) 0)
  have h' := congrFun (congrArg (fun f => values f (x ∘ ρ g)) (h₂ g)) (ρ g i)
  refine Eq.trans ?_ (h'.trans ?_)
  · exact congrArg (fun y => values u y (ρ g i)) (funext fun j =>
      congrArg x ((ρ g).apply_symm_apply j).symm)
  · refine (values_multiply_of_unique (α := fun k : Fin n => some (ρ g k)) (j := ρ g i) R g
      (values u _) rfl fun i' h => ?_).trans (congrArg (g • ·) (h _))
    exact (ρ g).injective (Option.some.inj h)

variable (R) in
/-- The linear map `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ εⱼ(rⱼ)`. -/
def normMap (ε : Fin n → G) : (⨂[ℚ] _ : Fin n, R) →ₗ[ℚ] R :=
  lift ((MultilinearMap.mkPiAlgebra ℚ (Fin n) R).compLinearMap fun j => act R (ε j))

theorem normMap_tprod (ε : Fin n → G) (x : Fin n → R) :
    normMap R ε (tprod ℚ x) = ∏ j, ε j • x j :=
  lift.tprod x

/-- An equivariant map `(R, …, R) ⟶ (R, …, R)` whose component at the place `i` is the identity,
followed by the multiplication, is the norm. -/
theorem eq_normMap {i : Fin n} {u : power R n ⟶ power R n}
    (h₁ : u ≫ multiply R (FinPtd.rho.{1} n i) (1 : G) = evalHom i fun _ => ModuleCat.of ℚ R)
    (h₂ : ∀ g : G, permute ρ R g ≫ u = u ≫ multiply R (fun k : Fin n => some (ρ g k)) g)
    {ν : ModuleCat.of ℚ (⨂[ℚ] _ : Fin n, R) ⟶ ModuleCat.of ℚ R}
    (h : (toTensorPower ρ).app (SingleObj.star G, ModuleCat.of ℚ R) ≫ single.map ν =
      u ≫ multiply R (FinPtd.fold.{1} n) (1 : G)) {ε : Fin n → G} (hε : ∀ j, ρ (ε j) i = j) :
    ν = ModuleCat.ofHom (normMap R ε) := by
  refine ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
  have h' := congrFun (congrArg (fun f => values f x) h) (0 : Fin 1)
  refine (h'.trans (one_smul G (_ : R))).trans (Eq.trans ?_ (normMap_tprod ε x).symm)
  refine (Equiv.prod_comp (foldPlaces n) fun j => values u x j.1).symm.trans
    (Finset.prod_congr rfl fun j _ => ?_)
  have h := values_of_equivariant (ε j) h₁ h₂ x
  rwa [hε] at h

end ComplementaryLemmas.EquivariantNorm
