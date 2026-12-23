/-
The modular functor of SU(N) at level K for the other root of the dimension.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Laws
import Canon.Lemmas.Checks.Proofs.RadicalQuotient

/-!
# The other root of the dimension

The construction of the skein modular functor of `SU(N)` at level `K` can be carried out with the
negative square root of the dimension of the category.  The result is a modular functor with the
labels of the skein functor, on which the morphism of weight `1` of the empty surface acts by the
opposite scalar, so that it is no skein modular functor.

## Main results

* `Checks.SkeinFunctorRoot.map_of_isEmpty`: a field theory on cobordisms without points.
* `Checks.SkeinFunctorRoot.map_raise`: the morphism of weight `1` of the empty surface.
* `Checks.SkeinFunctorRoot.exists_not_isSkeinModularFunctor`: a modular functor that is no skein
  modular functor.
-/

noncomputable section

universe v u

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR FarTopology.ConformalBlocks
open MonoidalCategory QuantisationTheory.SkeinFunctor
open ModularFunctor (LabelSet)

namespace Checks.SkeinFunctorRoot

section FieldTheory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A field theory gives a cobordism without points of weight `n` the scalar `(D / Δ) ^ n`. -/
theorem map_of_isEmpty (Z : DefectTQFT.RTTheory k θ D) {S : DecoratedSurface C}
    (hS : S = DecoratedSurface.empty) (M : DecoratedCobordism S S)
    (hM : IsEmpty M.toBordismB.carrier) :
    Z.map M = (D / TensorCat.gaussSum k θ (-1)) ^ M.weight • 𝟙 (Z.obj S) := by
  subst hS
  rw [← cancel_epi Z.unit.hom, ← cancel_mono Z.unit.inv, Category.assoc, Z.closed_of_isEmpty M hM]
  simp [ReshetikhinTuraev.anomalyFactor]

end FieldTheory

/-- The empty surface with its one labelling. -/
def void (Λ : Type) [LabelSet Λ] : Labeled Λ :=
  Labeled.mk MarkedSurface.empty fun _ => LabelSet.one

/-- The morphism of weight `1` of the empty surface. -/
def raise (Λ : Type) [LabelSet Λ] : void Λ ⟶ void Λ :=
  ⟨⟨Morphism.oneClass MarkedSurface.empty, 1⟩, (𝟙 (void Λ) :).2⟩

/-- In Turaev's construction the morphism of weight `1` of the empty surface acts as `Δ / D`. -/
theorem map_raise {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {Λ : Type} [LabelSet Λ]
    [Finite Λ] {col : Λ → C} {V : BordismB.ModularFunctor Λ}
    (h : IsTuraevModularFunctor θ D col V) (x : V.obj (void Λ)) :
    V.map (raise Λ) x = (TensorCat.gaussSum ℂ θ (-1) / D) • x := by
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, hmor, -⟩ := h
  obtain ⟨M, ⟨hw, g, -, ψ, -⟩, hact⟩ := hmor _ _ (raise Λ)
  let S := decorationOf δ col (void Λ)
  have : IsEmpty S.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hM : map M = (D / TensorCat.gaussSum ℂ θ (-1)) ^ M.weight • 𝟙 (obj S) :=
    map_of_isEmpty ⟨obj, map, m, η, hZ⟩ (DecoratedSurface.ext_of_isEmpty S _ rfl) M
      (Function.isEmpty fun v => (ψ v).2)
  apply (e _).injective
  rw [hact, hM, map_smul, show M.weight = -1 from hw, zpow_neg_one, inv_div]
  rfl

/-- **The root of the dimension counts**: with the negative root in place of the positive one the
construction gives a modular functor that is no skein modular functor. -/
theorem exists_not_isSkeinModularFunctor {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K),
      IsTuraevModularFunctor (levelTwist N K)
          (-(positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) : ℂ)) levelColour V ∧
        ¬ IsSkeinModularFunctor hN K V := by
  obtain ⟨σ, hσ⟩ := exists_simpleClassEquiv_levelColour hN hK
  obtain ⟨hpos, hsq⟩ := sq_positiveRoot_levelTwist hN hK
  have hsq' := (neg_sq (positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) : ℂ)).trans hsq
  obtain ⟨V, hV⟩ := exists_isTuraevModularFunctor (isModular_levelTwist hN hK) hsq'
    (nonempty_levelColour_iso_dual hK) (finrank_unit_levelColour hK)
    (finrank_unit_levelColour_pair hK) fun δ obj map μ ε hZ φ hfin =>
      Skein.handleLaws (isModular_levelTwist hN hK) hsq' hZ σ (fun a => (hσ a).some.symm) φ hfin
  refine ⟨V, hV, fun h => ?_⟩
  have hX : IsEmpty (void (LevelLabel hN K)).toMarkedSurface.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have := Module.nontrivial_of_finrank_pos (R := ℂ) ((V.finrank_empty _ hX).symm ▸ one_pos)
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (void (LevelLabel hN K)))
  obtain ⟨R, hR, -, hg⟩ := exists_gaussSums_levelTwist hN hK
  have h' : TensorCat.gaussSum ℂ (levelTwist N K) (-1) /
      -(positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) : ℂ) =
      TensorCat.gaussSum ℂ (levelTwist N K) (-1) /
        (positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) : ℂ) :=
    smul_left_injective ℂ hx ((map_raise hV x).symm.trans (map_raise h x))
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.2 hpos.ne')
    (self_eq_neg.1 (h'.symm.trans (div_neg _)))
  rw [hg]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _)

end Checks.SkeinFunctorRoot

end
