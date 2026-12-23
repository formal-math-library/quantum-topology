import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Homological.Representation
import Canon.Lemmas.Braid.Homological.Leray.OrdCover
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# From an equivariant isomorphism to freeness of the homology of the Lawrence–Krammer cover

The homology `Braid.coverHomology P k` of the cover `Braid.LKCover P` is a module over the group
ring `Λ = ℤ[ℤ × ℤ]` of the covering group.  When the punctures are real, the cover is homeomorphic
to the space `Braid.Leray.OrdCover p` of ordered coordinates, on which the covering
transformations `q` and `t` are the maps `OrdCover.shiftQ` and `OrdCover.shiftT`.  So an additive
isomorphism from the singular homology of `OrdCover p` to a `Λ`-module `M` that carries the maps
induced by `shiftQ` and `shiftT` to the multiplications by `q` and `t` is the same as an
isomorphism of `Λ`-modules from `coverHomology P k` to `M`.

## Main results

* `Braid.Leray.nonempty_linearEquiv_coverHomology_of_addEquiv`: the isomorphism of `Λ`-modules.
* `Braid.Leray.free_rank_coverHomology_of_equiv`: for `M = Λ^r`, the module `coverHomology P k`
  is free of rank `r`.
* `Braid.Leray.enumerates_standardPunctures`: the coordinates `Braid.standardCoord n j` enumerate
  the standard punctures, so that the results apply to `Braid.standardPunctures n`.
-/

open CategoryTheory

namespace Braid

namespace Leray

variable {n : ℕ} {P : Finset (Metric.ball (0 : ℂ) 1)} {p : Fin n → ℝ}

/-- The isomorphism on singular homology with integer coefficients induced by the homeomorphism
between the ordered coordinates and the cover `LKCover P`. -/
noncomputable def homologyEquivLKCover (h : Enumerates P p) (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (OrdCover p)) ≃ₗ[ℤ]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (LKCover P)) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).mapIso
    (TopCat.isoOfHomeo (OrdCover.homeomorphLKCover h))).toLinearEquiv

/-- The isomorphism `homologyEquivLKCover` carries the map induced by a self-map `f` of the
ordered coordinates to the map induced by a self-map `g` of the cover, when the homeomorphism
carries `f` to `g`. -/
theorem homologyEquivLKCover_map (h : Enumerates P p) (k : ℕ) (f : C(OrdCover p, OrdCover p))
    (g : C(LKCover P, LKCover P))
    (hfg : ∀ z, OrdCover.homeomorphLKCover h (f z) = g (OrdCover.homeomorphLKCover h z))
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (OrdCover p))) :
    homologyEquivLKCover h k
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom z) =
      coverHomologyMap P ℤ k g (homologyEquivLKCover h k z) := by
  have hcomm : TopCat.ofHom f ≫ (TopCat.isoOfHomeo (OrdCover.homeomorphLKCover h)).hom =
      (TopCat.isoOfHomeo (OrdCover.homeomorphLKCover h)).hom ≫ TopCat.ofHom g := by
    ext z
    exact hfg z
  have h2 := congrArg (fun φ => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
    k).obj (ModuleCat.of ℤ ℤ)).map φ).hom z) hcomm
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

/-- The inverse of `homologyEquivLKCover` carries the map induced by a covering transformation
`g` of the cover to the map induced by a self-map `f` of the ordered coordinates, when the
homeomorphism carries `f` to the covering transformation. -/
theorem homologyEquivLKCover_symm_deck (h : Enumerates P p) (k : ℕ)
    (f : C(OrdCover p, OrdCover p)) (g : Multiplicative (ℤ × ℤ))
    (hfg : ∀ z, OrdCover.homeomorphLKCover h (f z) =
      LKCover.deck P g (OrdCover.homeomorphLKCover h z))
    (v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P))) :
    (homologyEquivLKCover h k).symm
        (coverHomologyMap P ℤ k (LKCover.deck P g : LKCover P ≃ₜ LKCover P) v) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom ((homologyEquivLKCover h k).symm v) := by
  rw [LinearEquiv.symm_apply_eq, homologyEquivLKCover_map h k f
    ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) hfg,
    LinearEquiv.apply_symm_apply]

/-- An additive isomorphism from the homology of the ordered coordinates to a module `M` over
the group ring `Λ = ℤ[ℤ × ℤ]` that carries the maps induced by `shiftQ` and `shiftT` to the
multiplications by `q` and `t` gives an isomorphism of `Λ`-modules from the homology
`coverHomology P k` of the cover to `M`. -/
theorem nonempty_linearEquiv_coverHomology_of_addEquiv (h : Enumerates P p) (k : ℕ)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) M]
    (Ψ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (OrdCover p)) ≃+ M)
    (hq : ∀ z, Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩)).hom z) =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • Ψ z)
    (ht : ∀ z, Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩)).hom z) =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • Ψ z) :
    Nonempty (coverHomology P k ≃ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] M) := by
  -- the additive isomorphism
  let Φ : coverHomology P k ≃+ M := (homologyEquivLKCover h k).symm.toAddEquiv.trans Ψ
  -- the action of a group element on the homology of the cover
  have hsmul : ∀ (g : Multiplicative (ℤ × ℤ)) (v : coverHomology P k),
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v =
        coverHomologyMap P ℤ k (LKCover.deck P g : LKCover P ≃ₜ LKCover P) v := by
    intro g v
    have h1 := Representation.single_smul (ρ := deckRep P ℤ k) (t := 1) (g := g) (v := v)
    exact h1.trans (@one_smul ℤ _ _ (ModuleCat.isModule _).toMulAction _)
  -- `Φ` commutes with the two generators of the covering group
  have hΦq : ∀ v : coverHomology P k,
      Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • v) =
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • Φ v :=
    fun v =>
      calc Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • v)
          = Ψ ((homologyEquivLKCover h k).symm (coverHomologyMap P ℤ k
              (LKCover.deck P (Multiplicative.ofAdd (1, 0)) : LKCover P ≃ₜ LKCover P) v)) :=
            congrArg Φ (hsmul _ v)
        _ = Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
              (ModuleCat.of ℤ ℤ)).map
                (TopCat.ofHom ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩)).hom
                  ((homologyEquivLKCover h k).symm v)) :=
            congrArg Ψ (homologyEquivLKCover_symm_deck h k
              ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩ _
              (fun z => OrdCover.homeomorphLKCover_shiftQ h z) v)
        _ = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • Φ v :=
            hq _
  have hΦt : ∀ v : coverHomology P k,
      Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • v) =
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • Φ v :=
    fun v =>
      calc Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • v)
          = Ψ ((homologyEquivLKCover h k).symm (coverHomologyMap P ℤ k
              (LKCover.deck P (Multiplicative.ofAdd (0, 1)) : LKCover P ≃ₜ LKCover P) v)) :=
            congrArg Φ (hsmul _ v)
        _ = Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
              (ModuleCat.of ℤ ℤ)).map
                (TopCat.ofHom ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩)).hom
                  ((homologyEquivLKCover h k).symm v)) :=
            congrArg Ψ (homologyEquivLKCover_symm_deck h k
              ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ _
              (fun z => OrdCover.homeomorphLKCover_shiftT h z) v)
        _ = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • Φ v :=
            ht _
  -- the group elements that commute with `Φ` form a subgroup
  let S : Subgroup (Multiplicative (ℤ × ℤ)) :=
    { carrier := {g | ∀ v : coverHomology P k,
        Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v) =
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • Φ v}
      mul_mem' := fun {a b} ha hb v => by
        rw [map_mul, mul_smul, ha, hb, mul_smul]
      one_mem' := fun v => by rw [map_one, one_smul, one_smul]
      inv_mem' := fun {a} ha v => by
        have h1 := ha (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) a⁻¹ • v)
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h1
        rw [h1, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] }
  have hS : ∀ g : Multiplicative (ℤ × ℤ), g ∈ S := by
    intro g
    have hg : g = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ (Multiplicative.toAdd g).1 *
        Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ (Multiplicative.toAdd g).2 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      apply Multiplicative.toAdd.injective
      simp
    rw [hg]
    exact S.mul_mem (S.zpow_mem hΦq _) (S.zpow_mem hΦt _)
  -- hence `Φ` is linear over the group ring
  have key : ∀ (c : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (v : coverHomology P k),
      Φ (c • v) = c • Φ v := by
    intro c
    induction c using MonoidAlgebra.induction_on with
    | of g => exact hS g
    | add a b ha hb =>
      intro v
      rw [add_smul, map_add, ha, hb, add_smul]
    | smul r a ha =>
      intro v
      rw [smul_assoc, map_zsmul, ha, smul_assoc]
  exact ⟨{ Φ with map_smul' := key }⟩

/-- An additive isomorphism from the homology of the ordered coordinates to `Λ^r` that carries
the maps induced by `shiftQ` and `shiftT` to the multiplications by `q` and `t` shows that the
homology `coverHomology P k` of the cover is a free module of rank `r` over the group ring
`Λ = ℤ[ℤ × ℤ]`. -/
theorem free_rank_coverHomology_of_equiv {r : ℕ} (h : Enumerates P p) (k : ℕ)
    (Ψ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (OrdCover p)) ≃+
        (Fin r → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
    (hq : ∀ z, Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩)).hom z) =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • Ψ z)
    (ht : ∀ z, Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩)).hom z) =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • Ψ z) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P k) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P k) = r := by
  obtain ⟨e⟩ := nonempty_linearEquiv_coverHomology_of_addEquiv h k Ψ hq ht
  exact ⟨Module.Free.of_equiv e.symm, by rw [e.rank_eq, rank_fin_fun]⟩

/-- The coordinates `standardCoord n j`, `j < n`, enumerate the standard punctures without
repetition. -/
theorem enumerates_standardPunctures (n : ℕ) :
    Enumerates (standardPunctures n) fun j : Fin n => standardCoord n j := by
  refine ⟨fun j k hjk => ?_, fun w => mem_punctures_standardPunctures⟩
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (2 * ((j : ℕ) : ℝ) + 1 - n) / (n + 1) = (2 * ((k : ℕ) : ℝ) + 1 - n) / (n + 1) := hjk
  rw [div_left_inj' hn] at h1
  have h2 : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast h2)

end Leray

end Braid
