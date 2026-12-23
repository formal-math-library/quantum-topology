import Canon.CategoryTheory.Presentable.DGCategory.Rigid.Algebra
import Canon.CategoryTheory.Presentable.DGCategory.Rigid.Algebra.Witnesses.PowerSets
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Invariance
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Pushforward
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.TrivialAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# Tests for rigid algebras

* Every section of a coCartesian fibration has a family of pushforwards, and the family is unique up to
  natural equivalence.
* So rigidity does not depend on the choice of the family, and equivalent algebras are rigid together.
* The base is a rigid monoidal DG category over itself.
* The power set of a monoid, an algebra in the partial orders with unions, is rigid exactly for groups.
-/

namespace ComplementaryLemmas.RigidTests

universe w u

open CategoryTheory SSet Simplicial InfinityCat Limits SimplexCategory

section Families

variable {P : Type u} [Category.{0} P] {X : SSet.{u}} {p : X ⟶ nerve P}

/-- Every section has a family of pushforwards. -/
theorem exists_isPushforwardFamily (hp : IsCoCartesianFibration p) {s : nerve P ⟶ X}
    (hs : s ≫ p = 𝟙 _) : ∃ B, IsPushforwardFamily p s B :=
  have ⟨B, h₁, h₂, h₃⟩ := exists_pushforwards hp hs
  ⟨B, h₁, h₂, h₃⟩

/-- Equivalent sections have equivalent families of pushforwards. -/
theorem areNaturallyEquivalentOver_of_isPushforwardFamily (hp : IsCoCartesianFibration p)
    {s s' : nerve P ⟶ X} {B B' : nerve (Arrow P) ⟶ X} (hB : IsPushforwardFamily p s B)
    (hB' : IsPushforwardFamily p s' B') (h : AreNaturallyEquivalentOver p s s') :
    AreNaturallyEquivalentOver p B B' :=
  areNaturallyEquivalentOver_pushforwards hp hB.1 hB'.1 hB.3 hB'.3
    (by convert h using 1; exacts [hB.2, hB'.2])

/-- Only sections have a family of pushforwards. -/
theorem comp_eq_id_of_isPushforwardFamily {s : nerve P ⟶ X} {B : nerve (Arrow P) ⟶ X}
    (hB : IsPushforwardFamily p s B) : s ≫ p = 𝟙 _ := by
  rw [← hB.onIdentities, Category.assoc, hB.comp_proj]
  rfl

end Families

/-- Rigidity passes along equivalences of families. -/
theorem isRigidFamily_of_isEquivalenceOver {X Y : SSet.{u}}
    {p : X ⟶ nerve (Arrow (DeltaN.{u} 1)ᵒᵖ)} {q : Y ⟶ nerve (Arrow (DeltaN.{u} 1)ᵒᵖ)} {e : X ⟶ Y}
    [InnerFibration p] [InnerFibration q] (hp : IsCoCartesianFibration p)
    (he : IsEquivalenceOver p q e) (h : IsRigidFamily.{w} q) : IsRigidFamily.{w} p := by
  have cont {a b : Arrow (DeltaN.{u} 1)ᵒᵖ} {f : a ⟶ b}
      (h : ∃ t : Transport q f, HasContinuousRightAdjoint.{w} t.functor.hom) :
      ∃ t : Transport p f, HasContinuousRightAdjoint.{w} t.functor.hom := by
    obtain ⟨t, hX, hY, G, ⟨adj⟩, hG⟩ := h
    obtain ⟨s⟩ := Transport.exists_transport hp f
    obtain ⟨R, ⟨a⟩, hR⟩ := exists_rightAdjoint_of_isEquivalenceOver.{w} hp he (t := t)
      (R := ObjectProperty.homMk G) adj s
    exact ⟨s, _, _, R.hom, ⟨a⟩, hR hG⟩
  exact ⟨cont h.unit_continuous, cont h.mul_continuous,
    isRightAdjointableAlong_of_isEquivalenceOver hp he (tensorPower_map_comp (by simp) (by simp))
      h.unit_linear,
    isRightAdjointableAlong_of_isEquivalenceOver hp he (tensorPower_map_comp (by decide) (by simp))
      h.mul_left,
    isRightAdjointableAlong_of_isEquivalenceOver hp he (tensorPower_map_comp (by decide) (by simp))
      h.mul_right⟩

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
  (U : V ⟶ PrLTensor.{w, u})

/-- Rigidity can be seen from any family of tensor products of the algebra or of an equivalent one. -/
theorem isRigidAlgebra_iff {A A' : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q}
    {B : nerve (Arrow (DeltaN.{u + 1} 1)ᵒᵖ) ⟶ associativeMonoidalTotal q}
    (hB : IsPushforwardFamily (associativeMonoidal q) A' B)
    (h : AreNaturallyEquivalentOver (associativeMonoidal q) A A') :
    IsRigidAlgebra q U A ↔
      have := innerFibration_catElementsProj (familyDiagram q U B)
      IsRigidFamily.{w} (catElements.proj (familyDiagram q U B)) := by
  have hp := (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration
  have key {A A' : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q}
      {B B' : nerve (Arrow (DeltaN.{u + 1} 1)ᵒᵖ) ⟶ associativeMonoidalTotal q}
      (hB : IsPushforwardFamily (associativeMonoidal q) A B)
      (hB' : IsPushforwardFamily (associativeMonoidal q) A' B')
      (h : AreNaturallyEquivalentOver (associativeMonoidal q) A A')
      (hr : have := innerFibration_catElementsProj (familyDiagram q U B)
        IsRigidFamily.{w} (catElements.proj (familyDiagram q U B))) :
      have := innerFibration_catElementsProj (familyDiagram q U B')
      IsRigidFamily.{w} (catElements.proj (familyDiagram q U B')) := by
    have := innerFibration_catElementsProj (familyDiagram q U B)
    have := innerFibration_catElementsProj (familyDiagram q U B')
    have hd : AreNaturallyEquivalent (familyDiagram q U B) (familyDiagram q U B') :=
      ((areNaturallyEquivalentOver_of_isPushforwardFamily hp hB hB'
        h).areNaturallyEquivalent.comp_right _).comp_left _
    obtain ⟨f, hf⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hd
    exact isRigidFamily_of_isEquivalenceOver (isCoCartesianFibration_catElementsProj _) hf hr
  refine ⟨fun ⟨B₀, hB₀, hr⟩ => key hB₀ hB h hr, fun hr => ?_⟩
  have h' := CatTransfer.areNaturallyEquivalentOver_symm hp h
  obtain ⟨B₀, hB₀⟩ := exists_isPushforwardFamily hp (s := A)
    ((CatTransfer.comp_eq_of_areNaturallyEquivalentOver h').trans
      (comp_eq_id_of_isPushforwardFamily hB))
  exact ⟨B₀, hB₀, key hB hB₀ h' hr⟩

/-- The base is a rigid monoidal DG category over itself. -/
theorem exists_isRigid_base (R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌)
    [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj R)] :
    ∃ C : MonoidalDGCatCont.{w} R, C.IsRigid :=
  have ⟨C, _, hC⟩ := exists_isRigid R
  ⟨C, hC⟩

section PowerSets

open FoundationalLemmas.MonoidAction

/-- **The power set of a monoid is a rigid algebra exactly for groups.**  The right adjoint of the
multiplication sends a set of products to the set of the pairs, and it is linear only for groups. -/
theorem isRigidAlgebra_monoidAlg_iff (M : Type) [Monoid M] :
    IsRigidAlgebra.{0} TypeProd.proj PowerSets.map (monoidAlg M) ↔ ∀ a : M, IsUnit a := by
  have hD (B) := innerFibration_catElementsProj (familyDiagram TypeProd.proj PowerSets.map B)
  constructor
  · rintro ⟨B, hB, h⟩
    exact (PowerSetFamily.isRightAdjointableAlong_mul_left_iff
      (D := familyDiagram TypeProd.proj PowerSets.map B) hB.comp_proj hB.onIdentities
        hB.isCoCartesianEdge rfl).1 h.mul_left
  · intro h
    obtain ⟨B, hB, hB', hBc⟩ := exists_pushforwards
      (isDeltaMonoidal_prodTypes.isCoCartesianFibration) (monoidAlg_snd M)
    let D := familyDiagram TypeProd.proj PowerSets.map B
    have key {a b a' : SimplexCategory} {f : b ⟶ a} {f' : b ⟶ a'} (g : a' ⟶ a)
        (w : 𝟙 b ≫ f = f' ≫ g) : ∃ t : Transport (catElements.proj D) (TensorPower.map g (𝟙 b) w),
        HasContinuousRightAdjoint.{0} t.functor.hom := by
      obtain ⟨t, R, adj, hR⟩ := PowerSetFamily.exists_rightAdjoint_powerMap (D := D) hB rfl g w
      exact ⟨t, (fibreQCat _ _).property, (fibreQCat _ _).property, R.hom, adj, hR⟩
    exact ⟨B, ⟨hB, hB', hBc⟩, key _ _, key _ _,
      PowerSetFamily.isRightAdjointableAlong_unit (D := D) hB hB' hBc rfl,
      (PowerSetFamily.isRightAdjointableAlong_mul_left_iff (D := D) hB hB' hBc rfl).2 h,
      PowerSetFamily.isRightAdjointableAlong_mul_right (D := D) hB hB' hBc rfl h⟩

end PowerSets

end ComplementaryLemmas.RigidTests
