/-
The action of loops keeps the scalars of the unit.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ActionMultiples
import Canon.Lemmas.FurtherProofs.TVRT.Proofs.CircleMultifusion

/-!
# The action of loops at the units

For comparisons of the endomorphisms of `f` and of the loops at its target that preserve scalar
multiples, the action carries the scalars of the unit of the loops to scalars.

* `HigherFusion.loopAction_map_smul_unit`: for any relation standing for the multiples.
* `HigherFusion.FusEmbedding.loopAction_map_smul_unit`: in the fully dualizable part.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

noncomputable section

namespace HigherFusion

section Action

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {u x : X.Obj}
  {f : (X.homSpace u x).Obj} {Φ : Type 1} [Category.{0} Φ] [MonoidalCategory Φ] [Preadditive Φ]
  [Linear ℂ Φ] (EC : EndComparisons (X.homSpace u x) f Φ)
  {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] (LC : GridComparisons X x B) (h : (ArrowOver u x).Obj)
  (hh : objMap (arrowOverFst u x) h = f)

/-- When the identities of loops have `z`-multiples and composites of witnesses keep them, the
action carries `z` at the unit to `z`. -/
theorem loopAction_map_smul_unit
    (rel : ∀ {p q : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))},
      (p ⟶ q) → (p ⟶ q) → Prop)
    (hrel : ∀ {p q p' q'} {η θ : p ⟶ q}, rel η θ → ∀ (l : p' ⟶ p) (r : q ⟶ q'),
      rel (l ≫ η ≫ r) (l ≫ θ ≫ r))
    {z : ℂ} (hcomp : ∀ {P Q} (w w' : P ⟶ Q),
      (pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh)).map w =
          (pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh)).map w' →
        rel ((pushArrow (witnessSecond u x) (objMap_witnessSecond_base h)).map w)
            ((pushArrow (witnessSecond u x) (objMap_witnessSecond_base h)).map w') →
          EC.realize.map ((pushArrow (witnessComposite u x)
              (objMap_witnessComposite_base h hh)).map w') =
            z • EC.realize.map ((pushArrow (witnessComposite u x)
              (objMap_witnessComposite_base h hh)).map w))
    (hid : ∀ p, ∃ θ : p ⟶ p, rel (𝟙 p) θ ∧ LC.realize.map θ = z • 𝟙 (LC.realize.obj p)) :
    (loopAction EC LC h hh hX).map (Prod.mkHom (𝟙 (𝟙_ Φ)) (z • 𝟙 (𝟙_ B))) =
      z • 𝟙 ((loopAction EC LC h hh hX).obj (𝟙_ Φ, 𝟙_ B)) := by
  obtain ⟨α, -⟩ := isReadingFactor_loopAction EC LC h hh hX
  have := LC.isEquivalence
  let p := LC.realize.objPreimage (𝟙_ B)
  let i : LC.realize.obj p ≅ 𝟙_ B := LC.realize.objObjPreimageIso _
  obtain ⟨θ, hθ, hθz⟩ := hid p
  let N := loopAction EC LC h hh hX
  have key := map_eq_smul_of_realize_iso hX EC LC h hh N α rel hrel hcomp hθ (𝟙 (𝟙_ Φ))
  rw [hθz, LC.realize.map_id] at key
  have e : Prod.mkHom (𝟙 (𝟙_ Φ)) (z • 𝟙 (𝟙_ B)) = Prod.mkHom (𝟙 _) i.inv ≫
      Prod.mkHom (𝟙 (𝟙_ Φ)) (z • 𝟙 (LC.realize.obj p)) ≫ Prod.mkHom (𝟙 _) i.hom := by
    refine Prod.ext ?_ ?_
    · exact ((Category.id_comp _).trans (Category.id_comp _)).symm
    · exact (by simp : z • 𝟙 (𝟙_ B) = i.inv ≫ (z • 𝟙 (LC.realize.obj p)) ≫ i.hom)
  change N.map _ = z • 𝟙 _
  rw [e, N.map_comp, N.map_comp, key, Linear.smul_comp, Linear.comp_smul, ← N.map_comp,
    ← N.map_comp]
  refine congrArg (z • ·) ((congrArg N.map ?_).trans (N.map_id _))
  exact Prod.ext ((Category.id_comp _).trans (Category.id_comp _))
    (by simp [Prod.mkHom])

end Action

section Multiples

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  (S : ∀ {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
  {u x : (D.obj (1 : ℕ)).Obj} {f : ((D.obj (1 : ℕ)).homSpace u x).Obj}

include hD

/-- Multiples are stable under composition on both sides. -/
theorem IsMultipleBy.comp {y y' : (D.obj (1 : ℕ)).Obj}
    {k k' : ((D.obj (1 : ℕ)).homSpace y y').Obj}
    {p q p' q' : hoCat (((D.obj (1 : ℕ)).homSpace y y').homSpace k k')} {η θ : p ⟶ q}
    (H : IsMultipleBy S η θ) (l : p' ⟶ p) (r : q ⟶ q') :
    IsMultipleBy S (l ≫ η ≫ r) (l ≫ θ ≫ r) :=
  let ⟨a, φ, hφ, hm⟩ := H
  ⟨a, φ, hφ, hm.comp hD l r⟩

/-- Where the first sides agree, multiples on the second side give multiples on the composite. -/
theorem isMultipleBy_witnessComposite {s s' : (WitnessSpace u x).Obj}
    {f f' k k' : ((D.obj (1 : ℕ)).homSpace u x).Obj} {g g' : ((D.obj (1 : ℕ)).homSpace x x).Obj}
    (hf : objMap (witnessFirst u x) s = f) (hf' : objMap (witnessFirst u x) s' = f')
    (hg : objMap (witnessSecond u x) s = g) (hg' : objMap (witnessSecond u x) s' = g')
    (hk : objMap (witnessComposite u x) s = k) (hk' : objMap (witnessComposite u x) s' = k')
    {p q : hoCat ((WitnessSpace u x).homSpace s s')} (w w' : p ⟶ q)
    (h₁ : (hoCat.map (homSpaceMapOfEq (witnessFirst u x) hf hf')).map w =
      (hoCat.map (homSpaceMapOfEq (witnessFirst u x) hf hf')).map w')
    (h₂ : IsMultipleBy S ((hoCat.map (homSpaceMapOfEq (witnessSecond u x) hg hg')).map w)
      ((hoCat.map (homSpaceMapOfEq (witnessSecond u x) hg hg')).map w')) :
    IsMultipleBy S ((hoCat.map (homSpaceMapOfEq (witnessComposite u x) hk hk')).map w)
      ((hoCat.map (homSpaceMapOfEq (witnessComposite u x) hk hk')).map w') :=
  let ⟨a, φ, hφ, hm⟩ := h₂
  ⟨a, φ, hφ, isUnitMultiple_witnessComposite hD hf hf' hg hg' hk hk' w w' h₁ hm⟩

end Multiples

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
  {Φ : Type 1} [Category.{0} Φ] [Preadditive Φ] [Linear ℂ Φ] [MonoidalCategory Φ]
  {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] (EC : EndComparisons ((E.part.obj (1 : ℕ)).homSpace a b) f Φ)
  (LC : GridComparisons (E.part.obj (1 : ℕ)) b B)

/-- **The action keeps the scalars of the unit.** -/
theorem loopAction_map_smul_unit (hEC : E.PreservesScalarMultiples EC.realize)
    (hLC : E.PreservesScalarMultiples LC.realize) (h : (ArrowOver (n := 0 + 1) a b).Obj)
    (hh : objMap (arrowOverFst (n := 0 + 1) a b) h = f) (z : ℂ) :
    (loopAction (n := 0) EC LC h hh (E.part_complete.2 (1 : ℕ))).map
        (Prod.mkHom (𝟙 (𝟙_ Φ)) (z • 𝟙 (𝟙_ B))) =
      z • 𝟙 ((loopAction (n := 0) EC LC h hh (E.part_complete.2 (1 : ℕ))).obj (𝟙_ Φ, 𝟙_ B)) := by
  have hC := E.part_complete
  refine HigherFusion.loopAction_map_smul_unit (n := 0) (hC.2 (1 : ℕ)) EC LC h hh
    (fun {p q} η θ => E.IsScalarMultiple z η θ) ?_ ?_ ?_
  · intro p q p' q' η θ H l r
    exact IsMultipleBy.comp hC (fun {_} φ => E.IsUnitScalar z φ) H l r
  · intro P Q w w' h₁ h₂
    refine hEC z _ _ ?_
    dsimp only [FusEmbedding.IsScalarMultiple] at h₂ ⊢
    have e₁ := objMap_witnessFirst_base (n := 0) h hh
    have e₂ := objMap_witnessSecond_base (n := 0) h
    have e₀ := objMap_witnessComposite_base (n := 0) h hh
    with_reducible
      exact isMultipleBy_witnessComposite hC (fun {_} φ => E.IsUnitScalar z φ)
        e₁ e₁ e₂ e₂ e₀ e₀ w w' h₁ h₂
  · intro p
    obtain ⟨θ, hθ⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z (𝟙 p)
    exact ⟨θ, hθ, (hLC z _ _ hθ).trans (congrArg (z • ·) (LC.realize.map_id p))⟩

end FusEmbedding

end HigherFusion

end
