/-
Categories over `⟨0⟩` and `⟨1⟩` read as objects of `Cat_ℂ`.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexReadings
import Canon.Lemmas.FurtherProofs.CatC.SemisimpleFunctors

/-!
# Readings of categories over `⟨0⟩` and `⟨1⟩`

The categories of a displayed category that comes from finitely cocomplete linear categories are
objects of `Cat_ℂ`; over `⟨0⟩`, where the product has no factors, this is the category of
finite-dimensional vector spaces.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexFamily.exists_isReading_unit`: the category over `⟨0⟩`.
* `FurtherProofs.CatC.Displayed.IsRexFamily.exists_isReading`: the category over `⟨1⟩`.
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion

namespace FurtherProofs.CatC

/-- Linear functors on a semisimple category are isomorphic if they are so at the simple objects. -/
private theorem IsSimpleBasis.nonempty_iso {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℂ D] {σ : Type*} {s : σ → C}
    (hs : IsSimpleBasis s) {F F' : C ⥤ D} [F.Additive] [F.Linear ℂ] [F'.Additive] [F'.Linear ℂ]
    (θ : ∀ r, F.obj (s r) ≅ F'.obj (s r)) : Nonempty (F ≅ F') := by
  obtain ⟨α, hα, -⟩ := hs.existsUnique_natTrans fun r => (θ r).hom
  obtain ⟨β, hβ, -⟩ := hs.existsUnique_natTrans fun r => (θ r).inv
  exact ⟨⟨α, β, (hs.existsUnique_natTrans fun r => 𝟙 _).unique (fun r => by simp [hα, hβ])
    fun _ => rfl, (hs.existsUnique_natTrans fun r => 𝟙 _).unique (fun r => by simp [hα, hβ])
    fun _ => rfl⟩⟩

/-- Small finitely cocomplete linear categories are objects of `Cat_ℂ`. -/
private theorem exists_catCObj (K : Type) [SmallCategory K] [Preadditive K] [Linear ℂ K]
    [HasFiniteColimits K] :
    ∃ (A : CatCObj) (ε : K ⥤ A), ε.IsEquivalence ∧ IsRex ε := by
  let L := InducedCategory K (ULift.down : ULift.{1} K → K)
  let F : L ⥤ K := inducedFunctor _
  have : F.EssSurj := ⟨fun x => ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  have : F.asEquivalence.functor.Additive := ⟨rfl⟩
  have : F.asEquivalence.functor.Linear ℂ := ⟨fun _ _ => rfl⟩
  have : F.inv.Additive := F.asEquivalence.inverse_additive
  have : HasFiniteColimits L := ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence F⟩
  exact ⟨{ carrier := L, essentiallySmall := .mk' F.asEquivalence }, F.inv, inferInstance,
    inferInstance, F.asEquivalence.inverseLinear ℂ,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩

/-- The category of finite-dimensional vector spaces is semisimple with one simple object. -/
private theorem isSimpleBasis_unit :
    IsSimpleBasis fun _ : Unit => FGModuleCat.of ℂ ℂ where
  id_ne_zero _ h := one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom (1 : ℂ)) h)
  exists_smul _ f := ⟨f.hom.hom (1 : ℂ), by
    ext
    exact (mul_one _).symm⟩
  eq_zero _ _ h := (h rfl).elim
  exists_sum x := by
    let b := Module.finBasis ℂ x
    refine ⟨_, fun _ => (), fun k => FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ x (b k)),
      fun k => FGModuleCat.ofHom (b.coord k), fun k => ?_, fun k l h => ?_, ?_⟩
    · ext
      change b.coord k ((1 : ℂ) • b k) = 1
      simp
    · ext
      change b.coord l ((1 : ℂ) • b k) = 0
      simp [h]
    · ext v
      rw [show (∑ k, _ : x ⟶ x).hom = _ from (forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)).map_sum ..]
      rw [ModuleCat.hom_sum, LinearMap.sum_apply]
      exact b.sum_repr v

/-- **The Kelly product of no categories** is the category of finite-dimensional vector spaces. -/
private theorem IsKelly.exists_isEquivalence {ι : Type} [IsEmpty ι] {A : ι → Type}
    [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] {S : Set ι} {K : Type}
    [SmallCategory K] [Preadditive K] [Linear ℂ K] [HasFiniteColimits K] {q : (∀ i, A i) ⥤ K}
    (hq : IsKelly S q) : ∃ ε : K ⥤ FGModuleCat.{0} ℂ, ε.IsEquivalence ∧ IsRex ε := by
  obtain ⟨G, hG, ⟨e⟩⟩ := hq.exists_extension (T := (Functor.const _).obj (FGModuleCat.of ℂ ℂ))
    ⟨isEmptyElim, fun _ _ => inferInstanceAs (IsIso (𝟙 _))⟩
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := K)
  obtain ⟨H, _, _, hH⟩ := isSimpleBasis_unit.exists_functor fun _ => q.obj isEmptyElim
  have hH' := isSimpleBasis_unit.isRex H
  obtain ⟨A, u, hu, hu'⟩ := exists_catCObj K
  have := hG.additive
  have := hG.linear
  have := hG.preservesFiniteColimits
  have := hu'.additive
  have := hu'.linear
  have := hu'.preservesFiniteColimits
  have := hH'.preservesFiniteColimits
  have := comp_preservesFiniteColimits H u
  have h1 : IsRex (G ⋙ H ⋙ u) := ⟨inferInstance, inferInstance, comp_preservesFiniteColimits ..⟩
  have i1 : q ⋙ G ⋙ H ⋙ u ≅ q ⋙ u := NatIso.ofComponents
    (fun x => u.mapIso (H.mapIso (e.app x) ≪≫ (hH ()).some ≪≫ q.mapIso (eqToIso (by
      ext i
      exact isEmptyElim i)))) fun {x y} f => by
    obtain rfl : x = y := funext isEmptyElim
    obtain rfl : f = 𝟙 x := funext isEmptyElim
    simp
  obtain ⟨α, hα, -⟩ := hq.existsUnique h1 hu' i1.hom
  obtain ⟨β, hβ, -⟩ := hq.existsUnique hu' h1 i1.inv
  have i2 : G ⋙ H ≅ 𝟭 K := Functor.fullyFaithfulCancelRight u ⟨α, β,
    (hq.existsUnique h1 h1 (𝟙 _)).unique
      ((Functor.whiskerLeft_comp ..).trans (by rw [hα, hβ, i1.hom_inv_id])) rfl,
    (hq.existsUnique hu' hu' (𝟙 _)).unique
      ((Functor.whiskerLeft_comp ..).trans (by rw [hα, hβ, i1.inv_hom_id])) rfl⟩
  exact ⟨G, .mk' H i2.symm (isSimpleBasis_unit.nonempty_iso fun _ =>
    G.mapIso (hH ()).some ≪≫ e.app isEmptyElim).some, hG⟩

namespace Displayed

/-- The category of a displayed category over `⟨0⟩` is that of finite-dimensional vector spaces. -/
theorem IsRexFamily.exists_isReading_unit {V : Displayed (0 : ℕ) (Fin 1)} (hV : V.IsRexFamily) :
    ∃ ε : V.Fib 0 (SegalGamma.unitHom (1 : ℕ)) ⥤ catCVect, IsReading ε := by
  obtain ⟨_, _, hs, h⟩ := hV.exists_isKelly
  have := hV.hasFiniteColimits (𝟙 _ ≫ SegalGamma.unitHom (1 : ℕ))
  obtain ⟨-, -, q, -, hq⟩ := h (𝟙 _) (SegalGamma.unitHom (1 : ℕ))
  obtain ⟨ε, he, hε⟩ := hq.exists_isEquivalence
  have := hε.additive
  have := hε.linear
  exact ⟨ε, he, fun x z => (congrArg ε.map (hs x z).symm).trans
    ((ε.map_smul ..).trans (congrArg _ (ε.map_id x)))⟩

/-- The category of a displayed category over `⟨1⟩` is an object of `Cat_ℂ`. -/
theorem IsRexFamily.exists_isReading {V : Displayed (1 : ℕ) (Fin 1)} (hV : V.IsRexFamily) :
    ∃ (A : CatCObj) (ε : V.cat ⥤ A), IsReading ε := by
  obtain ⟨_, _, hs, -⟩ := hV.exists_isKelly
  have := hV.hasFiniteColimits (𝟙 _)
  obtain ⟨A, ε, he, hε⟩ := exists_catCObj V.cat
  have := hε.additive
  have := hε.linear
  exact ⟨A, ε, he, fun x z => by rw [← hs, ε.map_smul, ε.map_id]⟩

end Displayed

end FurtherProofs.CatC
