/-
The local modules of the charge algebra of the toric code are the vector spaces.
-/
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.DefectTQFT.Walls.LocalRibbonEquivalence
import Canon.Lemmas.DefectTQFT.Walls.ToricLabels
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.TensorCat.SurfaceDefects.PhaseAlgebra

/-!
# Lagrangian algebras of the toric code and their local modules

The algebra `𝟙 ⊕ g` of a boson `g` of the toric code has dimension `2`, the square root of `4`,
so its local modules have dimension `1`: they are the graded vector spaces of the trivial group,
as a ribbon category.

* `DefectTQFT.Walls.exists_lagrangian_localModules`: the phase algebra with that equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat groupCohomology

noncomputable section

namespace DefectTQFT.Walls

open TensorCat.VecG

/-- The vector spaces, as those graded by the trivial group. -/
abbrev TrivialVec : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))

/-- The toric code has coequalisers. -/
instance hasCoequalizers_toricVec : HasCoequalizers ToricVec :=
  VecG.hasCoequalizers _

/-- The product of the toric code preserves colimits in its second argument. -/
instance preservesColimits_tensorLeft_toricVec (X : ToricVec) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  VecG.preservesColimits_tensorLeft X

/-- The product of the toric code preserves colimits in its first argument. -/
instance preservesColimits_tensorRight_toricVec (X : ToricVec) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  VecG.preservesColimits_tensorRight X

/-- The algebra of a boson of the toric code is a phase algebra of dimension `2` whose local
modules are the vector spaces, as a ribbon category. -/
theorem exists_lagrangian_localModules (g : Multiplicative (ZMod 2 × ZMod 2)) (hg : g * g = 1)
    (hne : g ≠ 1) (hb : g.toAdd ≠ (1, 1)) :
    ∃ (A : ToricVec) (_ : FrobeniusObj A) (_ : IsCommMonObj A)
      (_ : RightRigidCategory (LocalMod A)) (θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)),
      IsPhaseAlgebra ℂ (twist (toricCocycle ℂ)) (isTwist_twist (toricCocycle ℂ)) A ∧
        FPdim A = 2 ∧
        (∀ N : LocalMod A, (θA.hom.app N).1 = (twist (toricCocycle ℂ)).hom.app N.X) ∧
        IsRibbonEquivalent ℂ (twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) θA := by
  have : IsFusion ℂ ToricVec := VecG.isFusion
  have : IsFusion ℂ TrivialVec := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := ToricVec)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := ToricVec)
  obtain ⟨A, F, c, hs, hA, hθA, h2, -⟩ := exists_boson_frobenius g hg hne hb
  have hE : IsModular ℂ (twist (toricCocycle ℂ)) := isModular_twist_toric two_ne_zero
  obtain ⟨r⟩ := nonempty_rightRigid_localMod hE hA
  let φ := AbelianCocycleHom.ofSubsingleton (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ) (toricCocycle ℂ)
  have hG : ∀ x, Centralize ((pushforward φ.toCocycleHom).obj x) A := fun x => by
    refine (VecG.centralize_iff _ _).2 fun i j => ?_
    change (toricCocycle ℂ).1.2 1 (A.deg j) * (toricCocycle ℂ).1.2 (A.deg j) 1 = 1
    rw [toricCocycle_braid, toricCocycle_braid]
    simp [zsign_zero]
  refine ⟨A, F, c, r, _, ⟨hA.2.2, hs⟩, h2, fun _ => rfl,
    isRibbonEquivalent_twistIso_of_centralize (isModular_twist_of_subsingleton _) hE hA hθA
      (pushforward φ.toCocycleHom) hG
      (fun x => preservesTwist_pushforward φ x) ?_⟩
  rw [VecG.FPdimCat_eq, VecG.FPdimCat_eq, h2, Nat.card_unique, Nat.card_eq_fintype_card]
  norm_num [Fintype.card_multiplicative, ZMod.card]

end DefectTQFT.Walls
