/-
The bent cylinders with their two ends exchanged, and their values under the colouring theory.
-/
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The bent cylinders with exchanged ends

The cylinder over `M`, bent to a bordism from `M.reverse ⊔ M` to the empty manifold or from the
empty manifold to `M ⊔ M.reverse`, can be read through the exchange of the two summands, as a
bordism from `M ⊔ M.reverse` to the empty manifold or from the empty manifold to
`M.reverse ⊔ M`.  In the bordism category these are the evaluation and the coevaluation of the
duality between `M` and `M.reverse` composed with the symmetry; a theory sends them to an exact
pairing of its values on `M.reverse` and on `M`.

## Main results

* `BordismB.Hom.mk_bendOut_relabelIn_sumComm`, `BordismB.Hom.mk_bendIn_relabelOut_sumComm`: the
  classes of the two bordisms.
* `BordismB.TQFT.exists_exactPairing_swap`: their values under a theory form an exact pairing.
* `BordismB.TQFT.coev_braiding_ev`: the coevaluation, the symmetry and the evaluation compose to
  the value of the theory on the composite of the bordism classes.
* `BordismB.colouringTQFT_swappedEvaluation_tmul`,
  `BordismB.colouringTQFT_swappedCoevaluation_one`, `BordismB.colouringTQFT_loop`: the values of
  the colouring theory, for a connected manifold `M`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

universe v u

namespace BordismB

open ClosedOrientedManifold Colouring

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The class of the cylinder over `M` with its outgoing end bent to the incoming side, read
as a bordism from `M ⊔ M.reverse`, is the symmetry followed by the evaluation of the duality
between `M` and `M.reverse`. -/
theorem Hom.mk_bendOut_relabelIn_sumComm :
    (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      (β_ M M.reverse).hom ≫ ε_ M M.reverse :=
  (Hom.ofDiffeo_comp_mk _ _ _).symm

/-- The class of the cylinder over `M` with its incoming end bent to the outgoing side, read
as a bordism to `M.reverse ⊔ M`, is the coevaluation of the duality between `M` and `M.reverse`
followed by the symmetry. -/
theorem Hom.mk_bendIn_relabelOut_sumComm :
    (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) =
      η_ M M.reverse ≫ (β_ M M.reverse).hom :=
  (Hom.mk_comp_ofDiffeo _ _ _).symm

/-- The cylinder over a connected manifold is connected. -/
theorem connectedSpace_cylinder [ConnectedSpace M.carrier] :
    ConnectedSpace (cylinder M).carrier :=
  (cylinderDiffeomorph M).toHomeomorph.symm.surjective.connectedSpace
    (cylinderDiffeomorph M).toHomeomorph.symm.continuous

namespace TQFT

section General

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The values of a theory on the two bent cylinders over `M` with exchanged ends are the
evaluation and the coevaluation of an exact pairing of its values on `M.reverse` and on `M`. -/
theorem exists_exactPairing_swap (Z : TQFT m D) :
    ∃ e : ExactPairing (Z.obj M.reverse) (Z.obj M),
      e.evaluation' = μ Z.toFunctor M M.reverse ≫
        Z.map (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
        η Z.toFunctor ∧
      e.coevaluation' = ε Z.toFunctor ≫
        Z.map (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
        δ Z.toFunctor M.reverse M := by
  let _ := BraidedCategory.exactPairing_swap M M.reverse
  refine ⟨Functor.Monoidal.mapExactPairing Z.toFunctor M.reverse M, ?_, ?_⟩
  · rw [Hom.mk_bendOut_relabelIn_sumComm]
    rfl
  · rw [Hom.mk_bendIn_relabelOut_sumComm,
      SymmetricCategory.braiding_swap_eq_inv_braiding M.reverse M]
    rfl

/-- A theory sends a copairing, the symmetry and a pairing of the bordism category to the
copairing, the symmetry and the pairing of its values: their composite is the value of the
theory on the composite closed bordism class, between the unit comparisons. -/
theorem coev_braiding_ev (Z : TQFT m D) {X Y : ClosedOrientedManifold m}
    (c : 𝟙_ (ClosedOrientedManifold m) ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ (ClosedOrientedManifold m)) :
    (ε Z.toFunctor ≫ Z.map c ≫ δ Z.toFunctor Y X) ≫ (β_ (Z.obj Y) (Z.obj X)).hom ≫
        μ Z.toFunctor X Y ≫ Z.map e ≫ η Z.toFunctor =
      ε Z.toFunctor ≫ Z.map (c ≫ (β_ Y X).hom ≫ e) ≫ η Z.toFunctor := by
  simp only [Functor.map_comp, Functor.map_braiding, Category.assoc]

end General

section Module

variable {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))

/-- The unit comparisons of a theory with values in modules are inverse to each other, on
scalars. -/
theorem η_hom_ε_hom (r : k) : (η Z.toFunctor).hom ((ε Z.toFunctor).hom r) = r :=
  congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => φ.hom r)
    (Functor.Monoidal.ε_η Z.toFunctor)

/-- The unit comparisons of a theory with values in modules are inverse to each other, on the
value of the theory on the empty manifold. -/
theorem ε_hom_η_hom (x : Z.obj (𝟙_ (ClosedOrientedManifold m))) :
    (ε Z.toFunctor).hom ((η Z.toFunctor).hom x) = x :=
  congrArg (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold m)) ⟶
      Z.obj (𝟙_ (ClosedOrientedManifold m)) => φ.hom x)
    (Functor.Monoidal.η_ε Z.toFunctor)

/-- The tensor comparisons of a theory with values in modules are inverse to each other, on
tensors. -/
theorem δ_hom_μ_hom (X Y : ClosedOrientedManifold m)
    (x : (Z.obj X ⊗ Z.obj Y : ModuleCat.{u} k)) :
    (δ Z.toFunctor X Y).hom ((μ Z.toFunctor X Y).hom x) = x :=
  congrArg (fun φ : Z.obj X ⊗ Z.obj Y ⟶ Z.obj X ⊗ Z.obj Y => φ.hom x)
    (Functor.Monoidal.μ_δ Z.toFunctor X Y)

/-- The scalar of a composite of two closed bordism classes, under a theory with values in
modules, is the product of their scalars. -/
theorem η_map_comp_ε
    (l l' : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) :
    (η Z.toFunctor).hom ((Z.map (l ≫ l')).hom ((ε Z.toFunctor).hom (1 : k))) =
      (η Z.toFunctor).hom ((Z.map l).hom ((ε Z.toFunctor).hom (1 : k))) *
        (η Z.toFunctor).hom ((Z.map l').hom ((ε Z.toFunctor).hom (1 : k))) := by
  have h1 : (Z.map l).hom ((ε Z.toFunctor).hom (1 : k)) =
      (ε Z.toFunctor).hom ((η Z.toFunctor).hom ((Z.map l).hom ((ε Z.toFunctor).hom (1 : k)))) :=
    (ε_hom_η_hom Z _).symm
  have h2 : ∀ r : k, (ε Z.toFunctor).hom r = r • (ε Z.toFunctor).hom (1 : k) := fun r => by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  conv_lhs => rw [h1, h2, map_smul, map_smul, smul_eq_mul]

/-- The copairing, the symmetry and the pairing of the values of a theory with values in
modules, on the scalar one: the scalar of the composite closed bordism class. -/
theorem ev_braiding_coev_apply {X Y : ClosedOrientedManifold m}
    (c : 𝟙_ (ClosedOrientedManifold m) ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ (ClosedOrientedManifold m)) :
    (μ Z.toFunctor X Y ≫ Z.map e ≫ η Z.toFunctor).hom
        ((β_ (Z.obj Y) (Z.obj X)).hom.hom
          ((ε Z.toFunctor ≫ Z.map c ≫ δ Z.toFunctor Y X).hom (1 : k))) =
      (η Z.toFunctor).hom ((Z.map (c ≫ (β_ Y X).hom ≫ e)).hom ((ε Z.toFunctor).hom (1 : k))) :=
  congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => φ.hom 1)
    (coev_braiding_ev Z c e)

/-- With the pairing followed by the closed loop made of the copairing, the symmetry and the
pairing, the scalar of the closed bordism class is squared. -/
theorem ev_loop_braiding_coev_apply {X Y : ClosedOrientedManifold m}
    (c : 𝟙_ (ClosedOrientedManifold m) ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ (ClosedOrientedManifold m)) :
    (μ Z.toFunctor X Y ≫ Z.map (e ≫ c ≫ (β_ Y X).hom ≫ e) ≫ η Z.toFunctor).hom
        ((β_ (Z.obj Y) (Z.obj X)).hom.hom
          ((ε Z.toFunctor ≫ Z.map c ≫ δ Z.toFunctor Y X).hom (1 : k))) =
      (η Z.toFunctor).hom ((Z.map (c ≫ (β_ Y X).hom ≫ e)).hom ((ε Z.toFunctor).hom (1 : k))) *
        (η Z.toFunctor).hom ((Z.map (c ≫ (β_ Y X).hom ≫ e)).hom ((ε Z.toFunctor).hom (1 : k))) := by
  have h : c ≫ (β_ Y X).hom ≫ e ≫ c ≫ (β_ Y X).hom ≫ e =
      (c ≫ (β_ Y X).hom ≫ e) ≫ c ≫ (β_ Y X).hom ≫ e := by
    simp only [Category.assoc]
  rw [ev_braiding_coev_apply, h, η_map_comp_ε]

/-- With the copairing preceded by the closed loop made of the copairing, the symmetry and the
pairing, the scalar of the closed bordism class is squared. -/
theorem ev_braiding_loop_coev_apply {X Y : ClosedOrientedManifold m}
    (c : 𝟙_ (ClosedOrientedManifold m) ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ (ClosedOrientedManifold m)) :
    (μ Z.toFunctor X Y ≫ Z.map e ≫ η Z.toFunctor).hom
        ((β_ (Z.obj Y) (Z.obj X)).hom.hom
          ((ε Z.toFunctor ≫ Z.map (c ≫ (β_ Y X).hom ≫ e ≫ c) ≫ δ Z.toFunctor Y X).hom
            (1 : k))) =
      (η Z.toFunctor).hom ((Z.map (c ≫ (β_ Y X).hom ≫ e)).hom ((ε Z.toFunctor).hom (1 : k))) *
        (η Z.toFunctor).hom ((Z.map (c ≫ (β_ Y X).hom ≫ e)).hom ((ε Z.toFunctor).hom (1 : k))) := by
  have h : (c ≫ (β_ Y X).hom ≫ e ≫ c) ≫ (β_ Y X).hom ≫ e =
      (c ≫ (β_ Y X).hom ≫ e) ≫ c ≫ (β_ Y X).hom ≫ e := by
    simp only [Category.assoc]
  rw [ev_braiding_coev_apply, h, η_map_comp_ε]

end Module

end TQFT

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The colouring theory on the cylinder over a connected manifold `M`, read as a bordism from
`M ⊔ M.reverse` to the empty manifold: the pairing of two functions is the sum over the colours
of the products of their values at the constant colourings. -/
theorem colouringTQFT_swappedEvaluation_tmul [ConnectedSpace M.carrier] [Fintype κ]
    (f : LocallyConstant M.carrier κ → k) (g : LocallyConstant M.reverse.carrier κ → k) :
    (η (colouringTQFT k κ m).toFunctor).hom
        (((colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m))).hom
          ((μ (colouringTQFT k κ m).toFunctor M M.reverse).hom (f ⊗ₜ[k] g))) =
      ∑ a : κ, f (LocallyConstant.const M.carrier a) *
        g (LocallyConstant.const M.reverse.carrier a) := by
  have hconn : ConnectedSpace ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
      (preserves_sumComm M M.reverse)).carrier := connectedSpace_cylinder M
  have key : ((colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendOut.relabelIn
        (sumComm M M.reverse) (preserves_sumComm M M.reverse)) :
          M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m))).hom
        ((μ (colouringTQFT k κ m).toFunctor M M.reverse).hom (f ⊗ₜ[k] g)) =
      (ε (colouringTQFT k κ m).toFunctor).hom
        (∑ a : κ, f (LocallyConstant.const M.carrier a) *
          g (LocallyConstant.const M.reverse.carrier a)) := by
    change colourMap k κ ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) (tensorMap k κ M M.reverse (f ⊗ₜ[k] g)) =
      unitMap k κ m _
    funext ψ
    rw [colourMap_apply_of_isEmpty, unitMap_apply]
    rfl
  rw [key]
  exact TQFT.η_hom_ε_hom (colouringTQFT k κ m) _

/-- The colouring map of the cylinder over a connected manifold `M`, read as a bordism from the
empty manifold to `M.reverse ⊔ M`, sends the unit to the sum over the colours of the indicator
functions of the constant colourings. -/
theorem colourMap_bendIn_relabelOut_unitMap [ConnectedSpace M.carrier] [Fintype κ]
    [DecidableEq (LocallyConstant M.carrier κ)]
    [DecidableEq (LocallyConstant M.reverse.carrier κ)] :
    colourMap k κ ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) (unitMap k κ m 1) =
      tensorMap k κ M.reverse M
        (∑ a : κ, (Pi.single (LocallyConstant.const M.reverse.carrier a) (1 : k) :
            LocallyConstant M.reverse.carrier κ → k) ⊗ₜ[k]
          (Pi.single (LocallyConstant.const M.carrier a) (1 : k) :
            LocallyConstant M.carrier κ → k)) := by
  classical
  have hconn : ConnectedSpace ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
      (preserves_sumComm M M.reverse)).carrier := connectedSpace_cylinder M
  rw [map_sum]
  funext ψ
  rw [colourMap_eq_spanMap_const, LinearMap.spanMap_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorMap_single, sumEquiv_symm_const, Pi.single_apply, unitMap_apply]
  exact if_congr eq_comm rfl rfl

/-- The colouring theory on the cylinder over a connected manifold `M`, read as a bordism from
the empty manifold to `M.reverse ⊔ M`: the copairing is the sum over the colours of the tensors
of the indicator functions of the two constant colourings. -/
theorem colouringTQFT_swappedCoevaluation_one [ConnectedSpace M.carrier] [Fintype κ]
    [DecidableEq (LocallyConstant M.carrier κ)]
    [DecidableEq (LocallyConstant M.reverse.carrier κ)] :
    (δ (colouringTQFT k κ m).toFunctor M.reverse M).hom
        (((colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M)).hom
          ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k))) =
      ∑ a : κ, (Pi.single (LocallyConstant.const M.reverse.carrier a) (1 : k) :
          LocallyConstant M.reverse.carrier κ → k) ⊗ₜ[k]
        (Pi.single (LocallyConstant.const M.carrier a) (1 : k) :
          LocallyConstant M.carrier κ → k) := by
  have key : ((colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendIn.relabelOut
        (sumComm M M.reverse) (preserves_sumComm M M.reverse)) :
          𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M)).hom
        ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k)) =
      (μ (colouringTQFT k κ m).toFunctor M.reverse M).hom
        (∑ a : κ, (Pi.single (LocallyConstant.const M.reverse.carrier a) (1 : k) :
            LocallyConstant M.reverse.carrier κ → k) ⊗ₜ[k]
          (Pi.single (LocallyConstant.const M.carrier a) (1 : k) :
            LocallyConstant M.carrier κ → k)) :=
    colourMap_bendIn_relabelOut_unitMap M k κ
  rw [key]
  exact TQFT.δ_hom_μ_hom (colouringTQFT k κ m) M.reverse M _

/-- The colouring theory on the closed bordism class made of the two bent cylinders over a
connected manifold `M`, joined through the symmetry: the scalar is the number of colours. -/
theorem colouringTQFT_loop [ConnectedSpace M.carrier] [Fintype κ] :
    (η (colouringTQFT k κ m).toFunctor).hom
        (((colouringTQFT k κ m).map
          ((Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
              (preserves_sumComm M M.reverse)) :
              𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
            (β_ M.reverse M).hom ≫
            (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
              (preserves_sumComm M M.reverse)) :
              M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)))).hom
          ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k))) = (Fintype.card κ : k) := by
  classical
  rw [← TQFT.ev_braiding_coev_apply]
  have h1 : (ε (colouringTQFT k κ m).toFunctor ≫
      (colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
      δ (colouringTQFT k κ m).toFunctor M.reverse M).hom (1 : k) =
      ∑ a : κ, (Pi.single (LocallyConstant.const M.reverse.carrier a) (1 : k) :
          LocallyConstant M.reverse.carrier κ → k) ⊗ₜ[k]
        (Pi.single (LocallyConstant.const M.carrier a) (1 : k) :
          LocallyConstant M.carrier κ → k) :=
    colouringTQFT_swappedCoevaluation_one M k κ
  have h3 : ∀ a : κ, (μ (colouringTQFT k κ m).toFunctor M M.reverse ≫
      (colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
      η (colouringTQFT k κ m).toFunctor).hom
        ((Pi.single (LocallyConstant.const M.carrier a) (1 : k) :
            LocallyConstant M.carrier κ → k) ⊗ₜ[k]
          (Pi.single (LocallyConstant.const M.reverse.carrier a) (1 : k) :
            LocallyConstant M.reverse.carrier κ → k)) = (1 : k) := fun a => by
    refine (colouringTQFT_swappedEvaluation_tmul M k κ _ _).trans ?_
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne fun h => hb (const_injective M h), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h
  let L : (LocallyConstant M.reverse.carrier κ → k) ⊗[k] (LocallyConstant M.carrier κ → k) →ₗ[k]
      k :=
    (μ (colouringTQFT k κ m).toFunctor M M.reverse ≫
      (colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
      η (colouringTQFT k κ m).toFunctor).hom ∘ₗ
    (β_ ((colouringTQFT k κ m).obj M.reverse) ((colouringTQFT k κ m).obj M)).hom.hom
  have hL : ∀ a : κ, L ((Pi.single (LocallyConstant.const M.reverse.carrier a) (1 : k) :
          LocallyConstant M.reverse.carrier κ → k) ⊗ₜ[k]
        (Pi.single (LocallyConstant.const M.carrier a) (1 : k) :
          LocallyConstant M.carrier κ → k)) = 1 := fun a =>
    (congrArg _ (ModuleCat.MonoidalCategory.braiding_hom_apply _ _)).trans (h3 a)
  rw [h1]
  change L _ = _
  rw [map_sum, Finset.sum_congr rfl fun a _ => hL a, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- The colouring theory, with the pairing taken on the bent cylinder over a connected manifold
`M` together with a closed loop: the copairing, the exchange of the two factors and this
pairing send `1` to the square of the number of colours. -/
theorem colouringTQFT_ev_loop_braiding_coev [ConnectedSpace M.carrier] [Fintype κ] :
    (μ (colouringTQFT k κ m).toFunctor M M.reverse ≫
        (colouringTQFT k κ m).map
          ((Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
              (preserves_sumComm M M.reverse)) :
              M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
            (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
              (preserves_sumComm M M.reverse)) :
              𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
            (β_ M.reverse M).hom ≫
            (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
              (preserves_sumComm M M.reverse)) :
              M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
        η (colouringTQFT k κ m).toFunctor).hom
      ((β_ ((colouringTQFT k κ m).obj M.reverse) ((colouringTQFT k κ m).obj M)).hom.hom
        ((ε (colouringTQFT k κ m).toFunctor ≫
          (colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendIn.relabelOut
            (sumComm M M.reverse) (preserves_sumComm M M.reverse)) :
              𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
          δ (colouringTQFT k κ m).toFunctor M.reverse M).hom (1 : k))) =
      (Fintype.card κ : k) * (Fintype.card κ : k) := by
  rw [TQFT.ev_loop_braiding_coev_apply, colouringTQFT_loop]

/-- The colouring theory, with the copairing taken on the bent cylinder over a connected
manifold `M` together with a closed loop: this copairing, the exchange of the two factors and
the pairing send `1` to the square of the number of colours. -/
theorem colouringTQFT_ev_braiding_coev_loop [ConnectedSpace M.carrier] [Fintype κ] :
    (μ (colouringTQFT k κ m).toFunctor M M.reverse ≫
        (colouringTQFT k κ m).map (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
        η (colouringTQFT k κ m).toFunctor).hom
      ((β_ ((colouringTQFT k κ m).obj M.reverse) ((colouringTQFT k κ m).obj M)).hom.hom
        ((ε (colouringTQFT k κ m).toFunctor ≫
          (colouringTQFT k κ m).map
            ((Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
                (preserves_sumComm M M.reverse)) :
                𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
              (β_ M.reverse M).hom ≫
              (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
                (preserves_sumComm M M.reverse)) :
                M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
              (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
                (preserves_sumComm M M.reverse)) :
                𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M)) ≫
          δ (colouringTQFT k κ m).toFunctor M.reverse M).hom (1 : k))) =
      (Fintype.card κ : k) * (Fintype.card κ : k) := by
  rw [TQFT.ev_braiding_loop_coev_apply, colouringTQFT_loop]

end BordismB
