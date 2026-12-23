/-
Tests for the 2-morphisms and 3-morphisms of Alg₁(Cat_k).
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells.Sanity
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Cells
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableAdjoints
import Canon.Lemmas.TensorCat.FiniteModules.NoAdjointChain
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Canon.TensorCat.TC.Bicategory.Sanity
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests for the bicategories of 1-morphisms of `Alg₁(Cat_k)`

* Composition is composition of functors, in diagrammatic order; a 2-morphism is right exact
  and linear, a 3-morphism commutes with both actions.
* An adjunction gives an adjunction of underlying functors, in the same direction; over vector
  spaces the two notions agree.
* Identities and the exchange of the two factors of `k × k` have adjoint chains; a chain gives
  adjoints on both sides, whose functors are then exact.
* The left and the right adjoint in a chain may differ, as for the two vertices of a cyclic quiver.
* Non-examples: extension of scalars from the dual numbers to `k` has a right adjoint and no
  left adjoint, restriction of scalars a left adjoint and no infinite chain. Forgetting the action
  of `k[x, y] / (x, y)²` has adjoints on both sides and no infinite chain.
* On the regular bimodule category of graded vector spaces some natural transformation is
  not a 3-morphism.
* On finite bimodule categories the 2-morphisms, the 3-morphisms and the chains of adjunctions are
  those of the 3-category of finite tensor categories.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w

namespace BimodCatC

variable {k : Type w} [Field k] {A B : TensorCatC k}

/-- The identity is the identity functor and composition is composition of functors. -/
theorem comp_toFunctor {M N P : BimodCatC k A B} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toFunctor = f.toFunctor ⋙ g.toFunctor ∧ (𝟙 M : M ⟶ M).toFunctor = 𝟭 M.carrier :=
  ⟨rfl, rfl⟩

/-- Composition is written in diagrammatic order, also where both orders have the same type. -/
theorem comp_toFunctor_obj_endo {M : BimodCatC k A B} (f g : M ⟶ M) (m : M.carrier) :
    (f ≫ g).toFunctor.obj m = g.toFunctor.obj (f.toFunctor.obj m) :=
  rfl

/-- A 2-morphism is right exact and linear. -/
theorem isRightExactLinear_toFunctor {M N : BimodCatC k A B} (f : M ⟶ N) :
    IsRightExactLinear k f.toFunctor :=
  f.isRightExactLinear

/-- A 3-morphism is a natural transformation that commutes with both actions. -/
theorem isBimoduleTransformation_val {M N : BimodCatC k A B} {f g : M ⟶ N} (η : f ⟶ g) :
    IsBimoduleTransformation B.carrier A.carrier η.1 :=
  η.2

open scoped MonoidalLeftAction in
/-- Non-example: on the regular bimodule category of the vector spaces graded by `{1, -1}`, the
natural transformation that is `0` in degree `1` and the identity in degree `-1` is no
3-morphism, since it does not commute with tensoring. -/
theorem exists_natTrans_not_isThreeMorphism :
    ∃ (A : TensorCatC ℚ) (M : BimodCatC ℚ A A) (f : M ⟶ M) (η : f.toFunctor ⟶ f.toFunctor),
      ∀ θ : f ⟶ f, θ.1 ≠ η := by
  let χ : ℤˣ → ℚ := fun g => if g = 1 then 0 else 1
  refine ⟨TensorCatC.gradedTwo, regular TensorCatC.gradedTwo, 𝟙 _,
    { app := fun X => VecG.degreeHom χ X
      naturality := fun X Y f => VecG.degreeHom_natural χ f }, fun θ hθ => ?_⟩
  let c : VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) := VecG.single ℚ 1 (-1)
  let u : VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) := 𝟙_ _
  have h : 𝟙 (c ⊗ u) ≫ c ◁ VecG.degreeHom χ u = VecG.degreeHom χ (c ⊗ u) ≫ 𝟙 (c ⊗ u) := by
    have h := θ.2.1 c u
    rw [hθ] at h
    exact h
  rw [Category.id_comp, Category.comp_id] at h
  have h1 : VecG.mat (c ◁ VecG.degreeHom χ u) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
      VecG.mat (VecG.degreeHom χ (c ⊗ u)) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) :=
    congrFun (congrFun (congrArg VecG.mat h) _) _
  rw [VecG.mat_whiskerLeft, VecG.mat_degreeHom, VecG.mat_degreeHom_tensor] at h1
  have h2 : χ (c.deg PUnit.unit * u.deg PUnit.unit) = 1 := if_neg (by decide)
  have h3 : χ (u.deg PUnit.unit) = 0 := if_pos rfl
  simp [h2, h3] at h1

/-- The lineators are part of a 2-morphism and 3-morphisms respect them: on the regular bimodule
category of the vector spaces graded by `{1, -1}`, the identity and the identity with left lineator
twisted by the sign character have the same functor and are not isomorphic. -/
theorem exists_iso_toFunctor_not_iso :
    ∃ (A : TensorCatC ℚ) (M : BimodCatC ℚ A A) (f g : M ⟶ M),
      Nonempty (f.toFunctor ≅ g.toFunctor) ∧ IsEmpty (f ≅ g) :=
  ⟨TensorCatC.gradedTwo, regular TensorCatC.gradedTwo, 𝟙 _,
    VecG.twistedId (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) PointedSkel.signChar,
    ⟨Iso.refl _⟩, ⟨fun η => VecG.not_nonempty_iso_twistedId
      (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) PointedSkel.signChar
      PointedSkel.signChar_ne_one ⟨η⟩⟩⟩

/-- An adjunction of 2-morphisms gives an adjunction of the underlying functors, with the same
unit and counit. -/
def adjunctionToFunctor {M N : BimodCatC k A B} {f : M ⟶ N} {g : N ⟶ M}
    (adj : Bicategory.Adjunction f g) : f.toFunctor ⊣ g.toFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle := by
        ext m
        have h := congrArg (fun t => t.1.app m) adj.left_triangle
        simp [-Bicategory.Adjunction.left_triangle, Bicategory.leftZigzag,
          bicategoricalComp] at h
        erw [Category.id_comp, Category.id_comp] at h
        simp
        exact h
      right_triangle := by
        ext n
        have h := congrArg (fun t => t.1.app n) adj.right_triangle
        simp [-Bicategory.Adjunction.right_triangle, Bicategory.rightZigzag,
          bicategoricalComp] at h
        erw [Category.id_comp, Category.id_comp] at h
        simp
        exact h }

/-- The identity is part of an infinite chain of adjunctions. -/
theorem hasAdjointChain_id (M : BimodCatC k A B) : HasAdjointChain (𝟙 M) :=
  ⟨fun _ => 𝟙 M, fun _ => 𝟙 M, rfl, fun _ => ⟨⟨Bicategory.Adjunction.id M⟩,
    ⟨Bicategory.Adjunction.id M⟩⟩⟩

/-- The identity has both adjoints. -/
theorem hasBothAdjoints_id (M : BimodCatC k A B) : HasBothAdjoints (𝟙 M) :=
  (hasAdjointChain_id M).hasBothAdjoints

/-- An adjoint inside a chain is part of a chain. -/
theorem HasAdjointChain.exists_rightAdjoint_hasAdjointChain {M N : BimodCatC k A B} {f : M ⟶ N}
    (h : HasAdjointChain f) :
    ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g) ∧ HasAdjointChain g := by
  obtain ⟨F, G, rfl, hFG⟩ := h
  exact ⟨G 0, (hFG 0).1, G, fun n => F (n + 1), rfl, fun n => ⟨(hFG n).2, (hFG (n + 1)).1⟩⟩

/-- A 2-morphism with both adjoints preserves finite limits. -/
theorem HasBothAdjoints.preservesFiniteLimits {M N : BimodCatC k A B} {f : M ⟶ N}
    (h : HasBothAdjoints f) : PreservesFiniteLimits f.toFunctor := by
  obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := h
  have : PreservesLimitsOfSize.{0, 0} f.toFunctor :=
    (adjunctionToFunctor adj).rightAdjoint_preservesLimits
  exact PreservesFiniteLimits.mk fun J _ _ => inferInstance

/-- A 2-morphism in a chain is exact on both sides: it preserves finite limits. -/
theorem HasAdjointChain.preservesFiniteLimits {M N : BimodCatC k A B} {f : M ⟶ N}
    (h : HasAdjointChain f) : PreservesFiniteLimits f.toFunctor :=
  h.hasBothAdjoints.preservesFiniteLimits

section Vect

variable (k)

/-- Between 1-morphisms from `vect k` to itself every natural transformation is a 3-morphism. -/
theorem isBimoduleTransformation_of_vect
    {M N : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)} {f g : M ⟶ N}
    (η : f.toFunctor ⟶ g.toFunctor) :
    IsBimoduleTransformation (TensorCatC.vect k).carrier (TensorCatC.vect k).carrier η := by
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  let _ : f.toFunctor.LeftLinear (FGModuleCat.{w} k) := f.leftLinear
  let _ : f.toFunctor.RightLinear (FGModuleCat.{w} k) := f.rightLinear
  let _ : g.toFunctor.LeftLinear (FGModuleCat.{w} k) := g.leftLinear
  let _ : g.toFunctor.RightLinear (FGModuleCat.{w} k) := g.rightLinear
  exact FiniteModules.isBimoduleTransformation_of_natTrans M.leftAction_bilinear
    M.rightAction_bilinear f.isRightExactLinear η

/-- Between 1-morphisms from `vect k` to itself an adjunction of underlying functors is an
adjunction of 2-morphisms. -/
def adjunctionOfFunctor {M N : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)}
    {f : M ⟶ N} {g : N ⟶ M} (adj : f.toFunctor ⊣ g.toFunctor) : Bicategory.Adjunction f g where
  unit := ⟨adj.unit, isBimoduleTransformation_of_vect k (f := 𝟙 _) (g := f ≫ g) _⟩
  counit := ⟨adj.counit, isBimoduleTransformation_of_vect k (f := g ≫ f) (g := 𝟙 _) _⟩
  left_triangle := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp [Bicategory.leftZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact adj.left_triangle_components m
  right_triangle := by
    apply BimoduleFunctor.hom_ext
    ext n
    simp [Bicategory.rightZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact adj.right_triangle_components n

attribute [local instance] FiniteModules.finite_dualNumber

/-- Extension of scalars along the augmentation of the dual numbers, as a 2-morphism. -/
noncomputable def extendAugmentation : modules k (DualNumber k) ⟶ modules k k :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.extendAugmentation k)
    (FiniteModules.isRightExactLinear_extendAugmentation k)

/-- Restriction of scalars along the augmentation of the dual numbers, as a 2-morphism. -/
noncomputable def restrictAugmentation : modules k k ⟶ modules k (DualNumber k) :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.restrictAugmentation k)
    (FiniteModules.isRightExactLinear_restrictAugmentation k)

/-- Extension of scalars is left adjoint to restriction. -/
noncomputable def augmentationAdjunction :
    Bicategory.Adjunction (extendAugmentation k) (restrictAugmentation k) :=
  adjunctionOfFunctor k (FiniteModules.augmentationAdjunction k)

/-- A right adjoint alone is not enough: extension of scalars does not have both adjoints. -/
theorem not_hasBothAdjoints_extendAugmentation : ¬ HasBothAdjoints (extendAugmentation k) :=
  fun h => FiniteModules.not_preservesFiniteLimits_extendAugmentation k h.preservesFiniteLimits

/-- A right adjoint does not give a chain. -/
theorem not_hasAdjointChain_extendAugmentation : ¬ HasAdjointChain (extendAugmentation k) :=
  fun h => not_hasBothAdjoints_extendAugmentation k h.hasBothAdjoints

/-- A left adjoint does not give a chain: the left adjoint of restriction of scalars has no
further left adjoint. -/
theorem not_hasAdjointChain_restrictAugmentation :
    ¬ HasAdjointChain (restrictAugmentation k) := by
  rintro ⟨F, G, h0, hFG⟩
  obtain ⟨adj₁⟩ := (hFG (-1)).2
  obtain ⟨adj₂⟩ := (hFG (-1)).1
  have e : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [e, h0] at adj₁
  have i : (G (-1)).toFunctor ≅ (extendAugmentation k).toFunctor :=
    (adjunctionToFunctor adj₁).leftAdjointUniq (adjunctionToFunctor (augmentationAdjunction k))
  have : PreservesLimitsOfSize.{0, 0} (G (-1)).toFunctor :=
    (adjunctionToFunctor adj₂).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (G (-1)).toFunctor :=
    PreservesFiniteLimits.mk fun J _ _ => inferInstance
  have h : PreservesFiniteLimits (extendAugmentation k).toFunctor :=
    preservesFiniteLimits_of_natIso i
  exact FiniteModules.not_preservesFiniteLimits_extendAugmentation k h

/-- Adjoints on both sides do not give a chain: the right adjoint of the functor that forgets the
action of `k[x, y] / (x, y)²` has no right exact right adjoint. -/
theorem exists_adjunctions_not_hasAdjointChain :
    ∃ (M N : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)) (f : M ⟶ N) (g h : N ⟶ M),
      Nonempty (Bicategory.Adjunction g f) ∧ Nonempty (Bicategory.Adjunction f h) ∧
        ¬ HasAdjointChain f := by
  have := FiniteModules.finite_trivSqZeroExt k
  obtain ⟨L, R, hL, hR, ⟨a⟩, ⟨b⟩⟩ := FiniteModules.exists_adjunction_restrictFunctor k
  let f : modules k (TrivSqZeroExt k (k × k)) ⟶ modules k k :=
    FiniteModules.vectBimoduleFunctor k (FiniteModules.restrictFunctor k (Algebra.ofId k _))
      (FiniteModules.isRightExactLinear_restrictFunctor k _)
  refine ⟨_, _, f, FiniteModules.vectBimoduleFunctor k L hL,
    FiniteModules.vectBimoduleFunctor k R hR, ⟨adjunctionOfFunctor k a⟩,
    ⟨adjunctionOfFunctor k b⟩, ?_⟩
  rintro ⟨F, G, h0, hFG⟩
  obtain ⟨⟨a₀⟩, ⟨a₁⟩⟩ := hFG 0
  rw [h0] at a₀
  exact (FiniteModules.isEmpty_adjunction_of_adjunction_restrictFunctor (adjunctionToFunctor a₀)
    (F (0 + 1)).isRightExactLinear.2.2).false (adjunctionToFunctor a₁)

/-- The exchange of the two factors of `k × k`, as a 2-morphism. -/
noncomputable def swap : modules k (k × k) ⟶ modules k (k × k) :=
  FiniteModules.vectBimoduleFunctor k
    (FiniteModules.restrictFunctor k (AlgHom.prod (AlgHom.snd k k k) (AlgHom.fst k k k)))
    (FiniteModules.isRightExactLinear_restrictFunctor k _)

/-- A chain that does not consist of identities: the exchange is adjoint to itself, and it is
not isomorphic to the identity functor. -/
theorem hasAdjointChain_swap :
    HasAdjointChain (swap k) ∧ IsEmpty ((swap k).toFunctor ≅ 𝟭 (FGModuleCat.{w} (k × k))) := by
  have adj : Bicategory.Adjunction (swap k) (swap k) := adjunctionOfFunctor k
    (CategoryTheory.Equivalence.mk (swap k).toFunctor (swap k).toFunctor
      (FiniteModules.restrictFunctorCompIso k _ _ fun _ => rfl).symm
      (FiniteModules.restrictFunctorCompIso k _ _ fun _ => rfl)).toAdjunction
  exact ⟨⟨fun _ => swap k, fun _ => swap k, rfl, fun _ => ⟨⟨adj⟩, ⟨adj⟩⟩⟩,
    TensorCat.FinBimodCat.isEmpty_iso_swap_toFunctor_id k⟩

end Vect

section CyclicQuiver

variable (k : Type w) [Field k]

/-- The functor `M ↦ eᵢ M` from the modules over the algebra of the cyclic quiver with two
vertices and radical square zero to vector spaces, for the idempotent `eᵢ` of the vertex `i`,
as a 2-morphism. -/
noncomputable def corner (i : Bool) :
    modules k (FiniteModules.CyclicQuiverAlgebra k) ⟶ modules k k :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.cornerFunctor k i)
    (FiniteModules.isRightExactLinear_cornerFunctor k i)

/-- The functor `V ↦ P ⊗ V` in the other direction, for the projective module `P` generated by
the idempotent of the vertex `i`, as a 2-morphism. -/
noncomputable def induced (i : Bool) :
    modules k k ⟶ modules k (FiniteModules.CyclicQuiverAlgebra k) :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.inducedFunctor k i)
    (FiniteModules.isRightExactLinear_inducedFunctor k i)

/-- The 2-morphism `M ↦ eᵢ M` is part of an infinite chain of adjunctions of period four: its left
adjoint is the induced module at `i`, its right adjoint the induced module at the other vertex. -/
theorem hasAdjointChain_corner (i : Bool) : HasAdjointChain (corner k i) := by
  refine ⟨fun n => corner k (xor i n.bodd), fun n => induced k (!xor i n.bodd), by simp, fun n =>
    ⟨⟨adjunctionOfFunctor k (FiniteModules.cornerInducedAdjunction k _)⟩, ?_⟩⟩
  have e : xor i (n + 1).bodd = !xor i n.bodd := by
    rw [Int.bodd_add, Int.bodd_one]
    cases i <;> cases n.bodd <;> rfl
  change Nonempty (Bicategory.Adjunction (induced k (!xor i n.bodd)) (corner k (xor i (n + 1).bodd)))
  rw [e]
  exact ⟨adjunctionOfFunctor k (FiniteModules.inducedCornerAdjunction k _)⟩

/-- The left and the right adjoint of a 2-morphism with an infinite chain may differ: no right
adjoint of `M ↦ eᵢ M` is also left adjoint to it. -/
theorem exists_hasAdjointChain_forall_isEmpty_adjunction :
    ∃ (A B : TensorCatC k) (M N : BimodCatC k A B) (f : M ⟶ N), HasAdjointChain f ∧
      ∀ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g) → IsEmpty (Bicategory.Adjunction g f) :=
  ⟨_, _, _, _, corner k false, hasAdjointChain_corner k false, fun _ ⟨adj⟩ => ⟨fun adj' =>
    (FiniteModules.isEmpty_adjunction_of_adjunction_cornerFunctor k false
      (adjunctionToFunctor adj)).false (adjunctionToFunctor adj')⟩⟩

end CyclicQuiver

attribute [local instance] FiniteModules.finite_dualNumber in
/-- The field of the source: over `ℂ` some 2-morphisms have infinite chains of adjoints and
others do not. -/
theorem exists_hasAdjointChain_complex :
    ∃ L M N : BimodCatC ℂ (TensorCatC.vect ℂ) (TensorCatC.vect ℂ),
      (∃ f : L ⟶ L, HasAdjointChain f ∧ IsEmpty (f.toFunctor ≅ 𝟭 L.carrier)) ∧
        ∃ g : M ⟶ N, ¬ HasAdjointChain g :=
  ⟨modules ℂ (ℂ × ℂ), modules ℂ (DualNumber ℂ), modules ℂ ℂ,
    ⟨swap ℂ, hasAdjointChain_swap ℂ⟩, _, not_hasAdjointChain_extendAugmentation ℂ⟩

end BimodCatC

/-- Between finite bimodule categories a 2-morphism is part of an infinite chain of adjunctions
here exactly when it is one in the 3-category of finite tensor categories. -/
theorem BimodCatC.hasAdjointChain_finHomToCatC_iff {k : Type w} [Field k]
    {A B : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k A B} (f : M ⟶ N) :
    BimodCatC.HasAdjointChain (finHomToCatC f) ↔ FinBimodCat.HasAdjointChain f := by
  refine ⟨fun ⟨F, G, h0, hFG⟩ => ?_, hasAdjointChain_finHomToCatC⟩
  exact ⟨F, G, h0, fun n =>
    ⟨(hFG n).1.map fun a => ⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩,
      (hFG n).2.map fun a => ⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩⟩⟩

/-- The link with the bicategory of finite bimodule categories: these are objects here, with the
same 1-morphisms and 2-morphisms and the same compositions. -/
theorem BimodCatC.exists_pseudofunctor_finBimodCat {k : Type w} [Field k]
    (A B : FinTensorCat.{w, w, w + 1} k) :
    ∃ F : Pseudofunctor (FinBimodCat k A B) (BimodCatC k (finToCatC B) (finToCatC A)),
      (∀ M, F.obj M = finBimodToCatC M) ∧ ∀ M N, (F.mapFunctor M N).IsEquivalence := by
  refine ⟨
    { obj := finBimodToCatC
      map := finHomToCatC
      map₂ := fun η => η
      mapId := fun _ => Iso.refl _
      mapComp := fun _ _ => Iso.refl _
      map₂_whisker_left := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_associator := fun f g h => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
      map₂_left_unitor := fun f => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
      map₂_right_unitor := fun f => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_)) },
    fun _ => rfl, fun M N => ?_⟩
  · exact (by simp : 𝟙 (h.toFunctor.obj (g.toFunctor.obj (f.toFunctor.obj m))) =
      𝟙 _ ≫ h.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
  · exact (by simp : 𝟙 (f.toFunctor.obj m) = 𝟙 _ ≫ f.toFunctor.map (𝟙 _) ≫ 𝟙 _)
  · exact (by simp : 𝟙 (f.toFunctor.obj m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
  · exact inferInstanceAs (𝟭 (M ⟶ N)).IsEquivalence

end HigherFusion
