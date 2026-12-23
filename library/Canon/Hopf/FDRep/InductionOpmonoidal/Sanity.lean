import Canon.Hopf.FDRep.Induce.Sanity
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.Hopf.DoubleCenter.InductionBraiding
import Canon.Lemmas.Hopf.DoubleCenter.InductionHopf
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.SweedlerRep

/-!
# Tests for the opmonoidal monad of induction

The comonoidal maps of the monad and the family of an R-matrix are computed on classes. The monad
is a bimonad that is not strong monoidal, and the family is an R-matrix, which for a group algebra
with `R = 1` is the flip and for the double of Sweedler's algebra is not.
-/

namespace Hopf.FDRep.InductionOpmonoidalSanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory

section Monad

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [Bialgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- Value. Induction is comonoidal by `b ⊗ (x ⊗ y) ↦ ∑ (b₁ ⊗ x) ⊗ (b₂ ⊗ y)`. -/
theorem induce_δ_mk (X Y : FDRep k A) (b : B) {ι : Type*} (s : Finset ι) (l r : ι → B)
    (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = Coalgebra.comul (R := k) b) (x : X.V) (y : Y.V) :
    underlyingMap (Functor.OplaxMonoidal.δ (induce (φ : A →ₐ[k] B)) X Y)
        (inducedMk (φ : A →ₐ[k] B) (X ⊗ Y) b (x ⊗ₜ[k] y)) =
      ∑ i ∈ s, inducedMk (φ : A →ₐ[k] B) X (l i) x ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) Y (r i) y := by
  change tensorRep (inducedObj (φ : A →ₐ[k] B) X).ρ (inducedObj (φ : A →ₐ[k] B) Y).ρ b
    (inducedMk (φ : A →ₐ[k] B) X 1 x ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) Y 1 y) = _
  rw [tensorRep_apply, ← hs]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (inducedObj (φ : A →ₐ[k] B) X).ρ (l i) (inducedMk (φ : A →ₐ[k] B) X 1 x) ⊗ₜ[k]
    (inducedObj (φ : A →ₐ[k] B) Y).ρ (r i) (inducedMk (φ : A →ₐ[k] B) Y 1 y) = _
  rw [inducedObj_ρ_inducedMk, inducedObj_ρ_inducedMk, mul_one, mul_one]

/-- Value. The counit of induction is `b ⊗ c ↦ ε(b) c`. -/
theorem induce_counit_mk (b : B) (c : k) :
    underlyingMap (Functor.OplaxMonoidal.η (induce (φ : A →ₐ[k] B)))
        (inducedMk (φ : A →ₐ[k] B) (𝟙_ (FDRep k A)) b c) = Coalgebra.counit (R := k) b * c :=
  rfl

/-- Value. The comonoidal maps of the monad have the same values. -/
theorem inductionMonad_δ_mk (X Y : FDRep k A) (b : B) {ι : Type*} (s : Finset ι) (l r : ι → B)
    (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = Coalgebra.comul (R := k) b) (x : X.V) (y : Y.V) :
    underlyingMap (Functor.OplaxMonoidal.δ (inductionMonad φ).toFunctor X Y)
        (inducedMk (φ : A →ₐ[k] B) (X ⊗ Y) b (x ⊗ₜ[k] y)) =
      ∑ i ∈ s, inducedMk (φ : A →ₐ[k] B) X (l i) x ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) Y (r i) y :=
  induce_δ_mk φ X Y b s l r hs x y

/-- Value. The counit of the monad is `b ⊗ c ↦ ε(b) c`. -/
theorem inductionMonad_counit_mk (b : B) (c : k) :
    underlyingMap (Functor.OplaxMonoidal.η (inductionMonad φ).toFunctor)
        (inducedMk (φ : A →ₐ[k] B) (𝟙_ (FDRep k A)) b c) = Coalgebra.counit (R := k) b * c :=
  induce_counit_mk φ b c

/-- Property. The monad is a bimonad: its unit and multiplication respect the comonoidal maps. -/
theorem inductionMonad_isBimonad : (inductionMonad φ).IsBimonad :=
  (induceAdjunction (φ : A →ₐ[k] B)).isBimonad_toMonad

omit [FiniteDimensional k B] in
/-- Value. Restriction is monoidal by identity maps, in both directions. -/
theorem restrict_μ_δ_apply (M N : FDRep k B) (z : M.V ⊗[k] N.V) :
    underlyingMap (Functor.LaxMonoidal.μ (restrict (φ : A →ₐ[k] B)) M N) z = z ∧
      underlyingMap (Functor.OplaxMonoidal.δ (restrict (φ : A →ₐ[k] B)) M N) z = z :=
  ⟨rfl, rfl⟩

omit [FiniteDimensional k B] in
/-- Value. On units restriction is the identity of `k`, in both directions. -/
theorem restrict_ε_η_apply (c : k) :
    underlyingMap (Functor.LaxMonoidal.ε (restrict (φ : A →ₐ[k] B))) c = c ∧
      underlyingMap (Functor.OplaxMonoidal.η (restrict (φ : A →ₐ[k] B))) c = c :=
  ⟨rfl, rfl⟩

/-- Property. The adjunction of induction and restriction is monoidal: the unit `x ↦ 1 ⊗ x` and
the counit `b ⊗ m ↦ b m` respect the two structures. -/
theorem induceAdjunction_isMonoidal : (induceAdjunction (φ : A →ₐ[k] B)).IsMonoidal :=
  { leftAdjoint_ε := Adjunction.IsMonoidal.leftAdjoint_ε
      (adj := induceAdjunction (φ : A →ₐ[k] B))
    leftAdjoint_μ := Adjunction.IsMonoidal.leftAdjoint_μ }

/-- Property. The structure is the only one for which that adjunction is monoidal. -/
theorem induce_opmonoidal_unique (S : (induce (φ : A →ₐ[k] B)).OplaxMonoidal)
    (hS : letI := S; (induceAdjunction (φ : A →ₐ[k] B)).IsMonoidal) :
    S = induceOplaxMonoidal φ := by
  ext X Y
  · refine ((induceAdjunction (φ : A →ₐ[k] B)).homEquiv _ _).injective ?_
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact hS.leftAdjoint_ε.symm.trans (induceAdjunction_isMonoidal φ).leftAdjoint_ε
  · refine ((induceAdjunction (φ : A →ₐ[k] B)).homEquiv _ _).injective ?_
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have h := (letI := induceOplaxMonoidal φ
      haveI := induceAdjunction_isMonoidal φ
      Adjunction.unit_app_tensor_comp_map_δ (adj := induceAdjunction (φ : A →ₐ[k] B)) X Y)
    refine Eq.trans ?_ h.symm
    let := S
    have := hS
    exact Adjunction.unit_app_tensor_comp_map_δ (adj := induceAdjunction (φ : A →ₐ[k] B)) X Y

/-- Property. The monad is a Hopf monad as soon as `B` has an antipode. -/
theorem inductionMonad_isHopf {A' : Type v} {B' : Type u} [Ring A'] [Bialgebra k A'] [Ring B']
    [HopfAlgebra k B'] [FiniteDimensional k B'] (φ' : A' →ₐc[k] B') :
    (inductionMonad φ').IsHopfMonad :=
  inductionMonad_isHopfMonad φ'

/-- Property. The comparison functor carries induced modules to free ones and restriction is the
forgetful functor on it. -/
theorem comparison_induce (X : FDRep k A) (M : FDRep k B) :
    (Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj ((induce (φ : A →ₐ[k] B)).obj X) =
        (inductionMonad φ).free.obj X ∧
      ((Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj M).A =
        (restrict (φ : A →ₐ[k] B)).obj M :=
  ⟨rfl, rfl⟩

/-- Value. The action of `B` on tensor products of modules over it is read through the comonoidal
map of the monad: the restriction of `M ⊗ N` acts by `δ` followed by the two actions. -/
theorem comparison_tensor (M N : FDRep k B) :
    (inductionMonad φ).map (Functor.LaxMonoidal.μ (restrict (φ : A →ₐ[k] B)) M N) ≫
        ((Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj (M ⊗ N)).a =
      Functor.OplaxMonoidal.δ (inductionMonad φ).toFunctor
          ((restrict (φ : A →ₐ[k] B)).obj M) ((restrict (φ : A →ₐ[k] B)).obj N) ≫
        (((Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj M).a ⊗ₘ
          ((Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj N).a) ≫
        Functor.LaxMonoidal.μ (restrict (φ : A →ₐ[k] B)) M N := by
  let adj := induceAdjunction (φ : A →ₐ[k] B)
  let R := restrict (φ : A →ₐ[k] B)
  have e := congrArg R.map (Adjunction.map_μ_comp_counit_app_tensor (adj := adj) M N)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e.trans (hom_ext rfl)

/-- Non-example. From the ground field the monad is not strong monoidal once `B` has dimension
above one: `B` and `B ⊗ B` differ in dimension. -/
theorem inductionMonad_ofId_δ_not_isIso (hB : 1 < Module.finrank k B) :
    ¬ IsIso (Functor.OplaxMonoidal.δ (inductionMonad (Bialgebra.unitBialgHom k B)).toFunctor
      (trivial k k) (trivial k k)) := by
  intro h
  let e := asIso (Functor.OplaxMonoidal.δ (inductionMonad (Bialgebra.unitBialgHom k B)).toFunctor
      (trivial k k) (trivial k k))
  let l : ((induce (Algebra.ofId k B)).obj (tensor (trivial k k) (trivial k k))).V ≃ₗ[k]
      ((induce (Algebra.ofId k B)).obj (trivial k k)).V ⊗[k]
        ((induce (Algebra.ofId k B)).obj (trivial k k)).V :=
    LinearEquiv.ofLinearMap (underlyingMap e.hom) (underlyingMap e.inv)
      (congrArg underlyingMap e.inv_hom_id) (congrArg underlyingMap e.hom_inv_id)
  have h1 := l.finrank_eq
  rw [Module.finrank_tensorProduct, InduceSanity.finrank_induce_ofId,
    InduceSanity.finrank_induce_ofId] at h1
  change Module.finrank k B * Module.finrank k (k ⊗[k] k) =
    Module.finrank k B * Module.finrank k k * (Module.finrank k B * Module.finrank k k) at h1
  rw [Module.finrank_tensorProduct, Module.finrank_self] at h1
  nlinarith

end Monad

section Coproduct

/-- Value. Along the identity, on the regular representation and with each class `b ⊗ 1` read as
`b`, the comonoidal map at `b ⊗ (1 ⊗ 1)` is the coproduct of `b`. -/
theorem induce_δ_id_one {k B : Type u} [Field k] [Ring B] [Bialgebra k B] [FiniteDimensional k B]
    (b : B) :
    let M : FDRep k B := ⟨B, Algebra.lmul k B⟩
    let g := (inducedRelations (AlgHom.id k B) M).liftQ
      (TensorProduct.lift M.ρ.toLinearMap) (InduceSanity.inducedRelations_id_le_ker M)
    TensorProduct.map g g
      (underlyingMap (Functor.OplaxMonoidal.δ (induce (BialgHom.id k B : B →ₐ[k] B)) M M)
        (inducedMk (BialgHom.id k B : B →ₐ[k] B) (M ⊗ M) b ((1 : B) ⊗ₜ[k] (1 : B)))) =
      Coalgebra.comul (R := k) b := by
  intro M g
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) b)
  refine (congrArg (TensorProduct.map g g)
    (induce_δ_mk (BialgHom.id k B) M M b s Prod.fst Prod.snd hs.symm (1 : B) (1 : B))).trans
      ((map_sum _ _ _).trans ?_)
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (i.1 * (1 : B)) ⊗ₜ[k] (i.2 * (1 : B)) = i.1 ⊗ₜ[k] i.2
  rw [mul_one, mul_one]

/-- Non-example. So for the skew-primitive `x` of Sweedler's algebra the comonoidal map is not
given by the reversed coproduct. -/
theorem induce_δ_sweedler_ne_reversed :
    let H := Sweedler ℚ
    let M : FDRep ℚ H := ⟨H, Algebra.lmul ℚ H⟩
    let g := (inducedRelations (AlgHom.id ℚ H) M).liftQ
      (TensorProduct.lift M.ρ.toLinearMap) (InduceSanity.inducedRelations_id_le_ker M)
    TensorProduct.map g g
      (underlyingMap (Functor.OplaxMonoidal.δ (induce (BialgHom.id ℚ H : H →ₐ[ℚ] H)) M M)
        (inducedMk (BialgHom.id ℚ H : H →ₐ[ℚ] H) (M ⊗ M) Sweedler.x
          ((1 : H) ⊗ₜ[ℚ] (1 : H)))) ≠
      TensorProduct.comm ℚ H H (Coalgebra.comul (R := ℚ) Sweedler.x) := fun h =>
  Sweedler.comm_comul_x_ne one_ne_zero ((induce_δ_id_one Sweedler.x).symm.trans h).symm

end Coproduct

section RMatrix

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- Value. For `R = ∑ α ⊗ β` the family is `x ⊗ y ↦ ∑ (β ⊗ y) ⊗ (α ⊗ x)`. -/
theorem inducedRMatrix_tmul {ι : Type*} (s : Finset ι) (α β : ι → B)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i)) (X Y : FDRep k A) (x : X.V) (y : Y.V) :
    underlyingMap (inducedRMatrix φ hR X Y) (x ⊗ₜ[k] y) =
      ∑ i ∈ s, inducedMk (φ : A →ₐ[k] B) Y (β i) y ⊗ₜ[k]
        inducedMk (φ : A →ₐ[k] B) X (α i) x := by
  change (TensorProduct.comm k _ _).toLinearMap
      (tensorAction (inducedObj (φ : A →ₐ[k] B) X) (inducedObj (φ : A →ₐ[k] B) Y)
        (∑ i ∈ s, α i ⊗ₜ[k] β i)
        (inducedMk (φ : A →ₐ[k] B) X 1 x ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) Y 1 y)) = _
  rw [map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (inducedObj (φ : A →ₐ[k] B) Y).ρ (β i) (inducedMk (φ : A →ₐ[k] B) Y 1 y) ⊗ₜ[k]
    (inducedObj (φ : A →ₐ[k] B) X).ρ (α i) (inducedMk (φ : A →ₐ[k] B) X 1 x) = _
  rw [inducedObj_ρ_inducedMk, inducedObj_ρ_inducedMk, mul_one, mul_one]

/-- Property. For a Hopf algebra `A`, whose representations have duals, the family is an R-matrix
of the Hopf monad: it is natural, and satisfies the conditions at tensor products and units and
against the comonoidal maps. -/
theorem inducedRMatrix_isRMatrix {A : Type v} [Ring A] [HopfAlgebra k A] (φ : A →ₐc[k] B)
    {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) :
    ∃ _ : (inductionMonad φ).IsHopfMonad,
      (inductionMonad φ).IsRMatrix fun X Y => inducedRMatrix φ hR X Y :=
  ⟨inductionMonad_isHopfMonad φ, isRMatrix_inducedRMatrix φ hR⟩

/-- Property. For modules the family followed by the two actions is the braiding of the
representations of `B`. -/
theorem inducedRMatrix_comparison {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R)
    (M N : FDRep k B) :
    letI K := Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))
    underlyingMap (inducedRMatrix φ hR (K.obj M).A (K.obj N).A ≫
        ((K.obj N).a ⊗ₘ (K.obj M).a)) =
      underlyingMap ((braidedCategory hR).braiding M N).hom :=
  inducedRMatrix_action hR _ _

end RMatrix

section GroupAlgebra

/-- The R-matrix `1` of a group algebra, which is cocommutative. -/
theorem isUniversalRMatrix_one_groupAlgebra (k G : Type u) [Field k] [Group G] [Finite G] :
    IsUniversalRMatrix k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) :=
  isUniversalRMatrix_one_iff.mpr fun x => Coalgebra.comm_comul k x

/-- Example. For the group algebra of a finite group, any subgroup or other morphism into it,
and `R = 1`, the family is the flip into the units: `x ⊗ y ↦ (1 ⊗ y) ⊗ (1 ⊗ x)`. -/
theorem inducedRMatrix_groupAlgebra_tmul {k G : Type u} {A : Type v} [Field k] [Group G]
    [Finite G] [Ring A] [Bialgebra k A] (φ : A →ₐc[k] MonoidAlgebra k G) (X Y : FDRep k A)
    (x : X.V) (y : Y.V) :
    underlyingMap (inducedRMatrix φ (isUniversalRMatrix_one_groupAlgebra k G) X Y) (x ⊗ₜ[k] y) =
      inducedMk (φ : A →ₐ[k] MonoidAlgebra k G) Y 1 y ⊗ₜ[k]
        inducedMk (φ : A →ₐ[k] MonoidAlgebra k G) X 1 x := by
  change (TensorProduct.comm k _ _).toLinearMap
      (tensorAction (inducedObj (φ : A →ₐ[k] MonoidAlgebra k G) X)
        (inducedObj (φ : A →ₐ[k] MonoidAlgebra k G) Y) 1
        (inducedMk (φ : A →ₐ[k] MonoidAlgebra k G) X 1 x ⊗ₜ[k]
          inducedMk (φ : A →ₐ[k] MonoidAlgebra k G) Y 1 y)) = _
  rw [map_one]
  rfl

end GroupAlgebra

section Double

/-- Value. Along the identity, on the regular representation and with each class `b ⊗ 1` read as
`b`, the family at `1 ⊗ 1` is `R₂₁ = ∑ β ⊗ α`. -/
theorem inducedRMatrix_id_one {k : Type u} {B : Type u} [Field k] [Ring B] [HopfAlgebra k B]
    [FiniteDimensional k B] {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) :
    let M : FDRep k B := ⟨B, Algebra.lmul k B⟩
    let g := (inducedRelations (AlgHom.id k B) M).liftQ
      (TensorProduct.lift M.ρ.toLinearMap) (InduceSanity.inducedRelations_id_le_ker M)
    TensorProduct.map g g
      (underlyingMap (inducedRMatrix (BialgHom.id k B) hR M M) ((1 : B) ⊗ₜ[k] (1 : B))) =
        TensorProduct.comm k B B R := by
  intro M g
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  refine (congrArg (TensorProduct.map g g)
    (inducedRMatrix_tmul (BialgHom.id k B) s Prod.fst Prod.snd hR M M (1 : B) (1 : B))).trans
      ((map_sum _ _ _).trans ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (i.2 * (1 : B)) ⊗ₜ[k] (i.1 * (1 : B)) = i.2 ⊗ₜ[k] i.1
  rw [mul_one, mul_one]

/-- Property. So along the identity the family is the flip into the units only for `R = 1`. -/
theorem eq_one_of_inducedRMatrix_id_eq_flip {k : Type u} {B : Type u} [Field k] [Ring B]
    [HopfAlgebra k B] [FiniteDimensional k B] {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R)
    (h : let M : FDRep k B := ⟨B, Algebra.lmul k B⟩
      underlyingMap (inducedRMatrix (BialgHom.id k B) hR M M) ((1 : B) ⊗ₜ[k] (1 : B)) =
        inducedMk (AlgHom.id k B) M 1 (1 : B) ⊗ₜ[k] inducedMk (AlgHom.id k B) M 1 (1 : B)) :
    R = 1 := by
  refine (TensorProduct.comm k B B).injective ?_
  refine (inducedRMatrix_id_one hR).symm.trans ((congrArg _ h).trans ?_)
  change ((1 : B) * 1) ⊗ₜ[k] ((1 : B) * 1) = TensorProduct.comm k B B ((1 : B) ⊗ₜ[k] (1 : B))
  rw [mul_one, TensorProduct.comm_tmul]

/-- Example. For the double of Sweedler's algebra with its canonical R-matrix the family is not
the flip into the units: that would make the R-matrix `1 ⊗ 1`, which is triangular. -/
theorem inducedRMatrix_double_sweedler_ne_flip :
    let D := DrinfeldDouble ℚ (Sweedler ℚ)
    let M : FDRep ℚ D := ⟨D, Algebra.lmul ℚ D⟩
    underlyingMap (inducedRMatrix (BialgHom.id ℚ D)
        (DrinfeldDouble.isUniversalRMatrix_rMatrix ℚ (Sweedler ℚ)) M M)
        ((1 : D) ⊗ₜ[ℚ] (1 : D)) ≠
      inducedMk (AlgHom.id ℚ D) M 1 (1 : D) ⊗ₜ[ℚ] inducedMk (AlgHom.id ℚ D) M 1 (1 : D) := by
  intro D M h
  refine DrinfeldDouble.not_isTriangular_rMatrix ℚ (Sweedler ℚ) ?_
    ⟨DrinfeldDouble.isUniversalRMatrix_rMatrix ℚ (Sweedler ℚ), ?_⟩
  · rw [Module.finrank_eq_card_basis (Sweedler.basis (R := ℚ))]
    simp
  · rw [eq_one_of_inducedRMatrix_id_eq_flip _ h, mul_one, Algebra.TensorProduct.one_def,
      TensorProduct.comm_tmul]

end Double

end Hopf.FDRep.InductionOpmonoidalSanity
